import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 113260167282716) (lf 141838208024582) (lf 141838208024582)) (lf 4094009387) (lf 44535523139655) (lf 64329148424243)) (node (node (lf 96216999387275) (lf 126458467762266) (lf 96216999387275) (lf 96216999387275)) (lf 102816619602099) (lf 1744981) (lf 8658067569)) (node (lf 48932092846101) (lf 101717107875993) (lf 15101239453) (lf 3391803)) (node (lf 160532187676712) (lf 47834057990151) (lf 136905372803273) (lf 3441009))) (node (node (node (lf 11208351879) (lf 1835104) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488486540) (lf 53331750412305) (lf 68727597867123)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 3557187605) (lf 52232641470535) (lf 3326211)) (node (lf 50031738724379) (lf 103916399648923) (lf 6376087631) (lf 3342661)) (node (lf 127005875314855) (lf 1646665) (lf 130307900334251) (lf 3424633))) (node (node (node (lf 900812294652502150) (lf 128655075131446) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688749) (lf 132505178579089) (lf 1117027414004367540)) (node (lf 14161436819) (lf 31339772796967) (lf 53332287348761) (lf 3490077)) (node (lf 10478020867438799962124) (lf 8389107765) (lf 194621209395299) (lf 3391835)) (node (lf 11342766217) (lf 58829979623499) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 13624369291) (lf 123159127523406) (lf 13624369291) (lf 13624369291)) (lf 797232803100295312) (lf 12470404365078758055954) (lf 136905574121656)) (node (lf 47832446984211) (lf 1515577) (lf 12765570287405265141786) (lf 3408175)) (node (lf 53328528777241) (lf 4094042145) (lf 127008828350631) (lf 3457383)) (node (lf 10994520702001000833034) (lf 1053955576194228362) (lf 1080992568866095278) (lf 1245208)))) (node (node (node (node (lf 9799024774) (lf 126454307012636) (lf 9799024774) (lf 9799024774)) (lf 7315267629) (lf 12322848423588720623630) (lf 1666395641519685682)) (node (node (lf 113811198697611) (lf 136354072559706) (lf 113811198697611) (lf 113811198697611)) (lf 133603213615283) (lf 5973385237) (lf 8658034785)) (node (lf 101715631349911) (lf 136901614182553) (lf 16980287645) (lf 3277117)) (node (lf 12081004712) (lf 118211393167559) (lf 1117024664621465768) (lf 3539313))) (node (node (node (lf 13356032135) (lf 1982578) (lf 13356032135) (lf 13356032135)) (lf 26941189316623) (lf 62128917192721) (lf 68727597867093)) (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 12617996333166656798742) (lf 3514795)) (node (lf 102814874558611) (lf 103366643826842) (lf 53332287299617) (lf 3342667)) (node (lf 1035923583082487942) (lf 7047094345) (lf 1941613) (lf 3219847))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 7583703087) (lf 132506252353681) (lf 66528306077785)) (node (lf 46731190542357) (lf 1396146674501730326) (lf 53332287332377) (lf 3326241)) (node (lf 103914386186381) (lf 95509714816837451367415836) (lf 16242262243) (lf 3539291)) (node (lf 12416524425) (lf 58829979607051) (lf 1135037413930401964) (lf 95667175669776))) (node (node (node (lf 95117487743115) (lf 133054732320846) (lf 95117487743115) (lf 95117487743115)) (lf 1466419) (lf 133605092925651) (lf 1711438235534524524)) (node (lf 118207768879251) (lf 3825655833) (lf 120410684874907) (lf 3522863)) (node (lf 2214797329) (lf 1441222253529661472) (lf 62129454243913) (lf 3342697)) (node (lf 96218878664843) (lf 7315497035) (lf 62129722499121) (lf 117657945423896)))) (node (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (lf 11611234445) (lf 13893198023) (lf 134706483585203)) (node (node (lf 82209907429036952849072136) (lf 131956428636256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133602945163411) (lf 2007253) (lf 1056865)) (node (lf 828750302635278484) (lf 1531963) (lf 1135030266031145116) (lf 3440961)) (node (lf 56628540153895) (lf 127007083520135) (lf 59930565173323) (lf 3506547))) (node (node (node (lf 110510650499207) (lf 113261375242286) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899384334) (lf 123709085573321) (lf 13724936103172250435636)) (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 12148170901) (lf 118211594469526) (lf 3490065)) (node (lf 120409073885339) (lf 1548349) (lf 106390194929471083827036192) (lf 3490127)) (node (lf 3825541159) (lf 13490512009) (lf 68726792478797) (lf 3441021))) (node (node (node (lf 9597722763) (lf 123157785346106) (lf 9597722763) (lf 9597722763)) (lf 7583703081) (lf 50033618231379) (lf 13872528070710125199448)) (node (lf 99516339658901) (lf 101717107859607) (lf 66526963769369) (lf 3260709)) (node (lf 12684894365) (lf 139100906021037) (lf 1612345848116297766) (lf 3490145)) (node (lf 1400875) (lf 129207314784459) (lf 1974479) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 63225475784723) (lf 120410953375891) (lf 16980549869)) (node (lf 118209782145171) (lf 3825639449) (lf 16980386011) (lf 3326259)) (node (lf 10625756950164750401552) (lf 1745097) (lf 66528037642313) (lf 3457387)) (node (lf 102816082649227) (lf 14027432139) (lf 13577380161132188794928) (lf 128653061865496)))) (node (node (node (node (lf 9597689991) (lf 1523770) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 62127843434573) (lf 134156727763122)) (node (node (lf 7674638247921714299016) (lf 128658296356966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1089973376486105234) (lf 52232775721043) (lf 3227907)) (node (lf 1269787) (lf 1414163272303001626) (lf 6510338139) (lf 3547567)) (node (lf 10847144912192706764806) (lf 127008023044231) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 113261912113206) (lf 92919001391241) (lf 92919001391241)) (lf 11745452175) (lf 123709085573265) (lf 139104664576213)) (node (lf 12013723795) (lf 16443187381) (lf 53332287348821) (lf 3211543)) (node (lf 981870491076804746) (lf 8389107771) (lf 1859683) (lf 3424599)) (node (lf 7046897705) (lf 1044949476249747592) (lf 13429788191944845393964) (lf 3383707))) (node (node (node (lf 10403045515) (lf 136351925076026) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 63228026216531) (lf 136905641238713)) (node (lf 1237015) (lf 101167352135830) (lf 1558297154224275530) (lf 3162411)) (node (lf 6936696433977169445004) (lf 1135011022429913260) (lf 128108608643271) (lf 3342691)) (node (lf 32438747488267) (lf 129206509461643) (lf 1925295) (lf 133050571571216))) (node (node (node (lf 43433863553039) (lf 133055269191766) (lf 43433863553039) (lf 43433863553039)) (lf 63225878437907) (lf 981902380739747986) (lf 139104597409980)) (node (lf 963870386017198226) (lf 8120639513) (lf 16980336845) (lf 3473719)) (node (lf 123705863905425) (lf 47834058006599) (lf 13282196226605859799080) (lf 3342701)) (node (lf 1053937981860438154) (lf 15906513101) (lf 132507057856689) (lf 138548666662936))))) (node (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 44535523106831) (lf 63228563054643)) (node (node (lf 113809185431691) (lf 128657491050586) (lf 113809185431691) (lf 113809185431691)) (lf 100617462112403) (lf 5973385299) (lf 8658067553)) (node (lf 48932092846089) (lf 136901614297257) (lf 16980385997) (lf 3473723)) (node (lf 1417385) (lf 56630151012359) (lf 136905372803241) (lf 3457393))) (node (node (node (lf 13355835527) (lf 1884262) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 62127843434513) (lf 66528306159701)) (node (node (lf 5570207763) (lf 131957099724906) (lf 5570207763) (lf 5570207763)) (lf 7852171315) (lf 47834326425623) (lf 3350935)) (node (lf 50031738707987) (lf 103916399583387) (lf 6376054863) (lf 3162439)) (node (lf 100617059360903) (lf 5436416071) (lf 15772442795) (lf 3449251))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 3288719401) (lf 132506252353737) (lf 1135041812513849524)) (node (lf 7748434236364146507923) (lf 31339772796951) (lf 66526426882121) (lf 3522845)) (node (lf 10478020867438799912972) (lf 4094009373) (lf 133606435250403) (lf 3440987)) (node (lf 15637749927) (lf 58829979639883) (lf 1135039063399416012) (lf 3539327))) (node (node (node (lf 13624500363) (lf 126457662455886) (lf 13624500363) (lf 13624500363)) (lf 1080961229026328744) (lf 12470512451469814947858) (lf 16712007864)) (node (lf 47832446984199) (lf 3825655861) (lf 14698569931) (lf 3440943)) (node (lf 2214830097) (lf 3825606689) (lf 1044962122311188646) (lf 3539303)) (node (lf 10994736874783114616842) (lf 1053962173263995018) (lf 1974385) (lf 100065759117336)))) (node (node (node (node (lf 1105927) (lf 128653330300956) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 12322848423588720590862) (lf 1666395090623021106)) (node (node (lf 783705509597364358) (lf 138553095848026) (lf 783705509597364358) (lf 783705509597364358)) (lf 133602810945683) (lf 1745107) (lf 1056889)) (node (lf 101715094462601) (lf 833265998702641304) (lf 16980222109) (lf 3350935)) (node (lf 1368103) (lf 113812943986823) (lf 1080992019110232232) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 2031736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 25841409253391) (lf 101553310987325458780586000) (lf 68727597867061)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 12617996332616565440534) (lf 3547567)) (node (lf 120407060603027) (lf 103366643761306) (lf 12987084341976450662480) (lf 3359055)) (node (lf 1035927981128999046) (lf 7047159881) (lf 68727060930667) (lf 3375485))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 8855446076609906966728) (lf 66528306077753)) (node (lf 10182981059645284720658) (lf 1396146124410372118) (lf 66526426865689) (lf 3178789)) (node (lf 10537361549) (lf 103916399665309) (lf 1892455) (lf 3318163)) (node (lf 15637881001) (lf 12175256455500821782538) (lf 1135039063399170220) (lf 100065222246416))) (node (node (node (lf 112709673787531) (lf 136353267253326) (lf 112709673787531) (lf 112709673787531)) (lf 32439284441139) (lf 118211795902611) (lf 14020102025498824900668)) (node (lf 100615582834823) (lf 8120639543) (lf 120410617757850) (lf 3162419)) (node (lf 53328528744465) (lf 1441222253261226016) (lf 62129454243881) (lf 3359083)) (node (lf 102815948431499) (lf 5167996941) (lf 62129454063665) (lf 119856968712216)))) (node (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 936862535504150670) (lf 133605898215603)) (node (node (lf 82209907429036952849055752) (lf 133055940280416) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 133603213598867) (lf 1745045) (lf 3162371)) (node (lf 828746454143238280) (lf 33539064487979) (lf 1135030266031079580) (lf 3473729)) (node (lf 30239724199943) (lf 127008023109831) (lf 59930565173291) (lf 3539315))) (node (node (node (lf 92919001325703) (lf 131953073193006) (lf 92919001325703) (lf 92919001325703)) (lf 1360112928808026126) (lf 132505178595529) (lf 139104933028083)) (node (node (lf 10403094675) (lf 138554706460786) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 14430126230) (lf 3522833)) (node (lf 120409073868947) (lf 4094124085) (lf 12987084341976047943712) (lf 3244369)) (node (lf 3825606697) (lf 15638077641) (lf 68726792478765) (lf 3473789))) (node (node (node (lf 10403029131) (lf 126456320278586) (lf 10403029131) (lf 10403029131)) (lf 7583703057) (lf 63227757764691) (lf 13872528070710125199416)) (node (lf 117108525703317) (lf 100617327796375) (lf 66526426767385) (lf 3309861)) (node (lf 10537312397) (lf 139100906021021) (lf 1612345848116068390) (lf 3514795)) (node (lf 32438747504683) (lf 120410282221707) (lf 1974447) (lf 126453501706256))) (node (node (node (lf 918828892453707914) (lf 126458199326806) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 133605092909203) (lf 139104664527037)) (node (lf 118209782145159) (lf 8120639541) (lf 15101288605) (lf 3359031)) (node (lf 88521223381137) (lf 1745101) (lf 66528037642281) (lf 3539307)) (node (lf 129205167055019) (lf 1679563) (lf 13577380161131920359472) (lf 131951596797976)))) (node (node (node (node (lf 10134560903) (lf 1687630) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 53331750412361) (lf 1099011914909499570)) (node (node (lf 7674638256168252850316) (lf 131956831289446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 48934106587159) (lf 3260675)) (node (lf 32437539397651) (lf 1414163272302936090) (lf 6510338135) (lf 3178821)) (node (lf 100617059377319) (lf 963883583378350214) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 132505178595473) (lf 139104664576181)) (node (lf 14161207443) (lf 12685058197) (lf 66526426882133) (lf 3277079)) (node (lf 981886983751221386) (lf 68723570860085) (lf 63229100089443) (lf 3490135)) (node (lf 7046766601) (lf 1663051) (lf 13429788193594314162220) (lf 3408255))) (node (node (node (lf 11476787339) (lf 138550948364346) (lf 11476787339) (lf 11476787339)) (lf 132503030849681) (lf 50033618214931) (lf 16712106216)) (node (lf 30238247673875) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3244331)) (node (lf 1318945) (lf 1135011022027194524) (lf 15638257831) (lf 3359079)) (node (lf 58827831894059) (lf 129207314768011) (lf 1892559) (lf 136349106503696))) (node (node (node (lf 43433863536651) (lf 136353804124246) (lf 43433863536651) (lf 43433863536651)) (lf 11289668611578937106450) (lf 1089988771796639890) (lf 1056863)) (node (lf 963870386017198214) (lf 94300641405253634983526424) (lf 14698520733) (lf 3522871)) (node (lf 88521156264080) (lf 56630151028807) (lf 136905372803303) (lf 3285391)) (node (lf 1053944578930204810) (lf 1941709) (lf 1085497268139327664) (lf 1277980))))) (node (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 43435743043599) (lf 1666395641519816786)) (node (node (lf 96216999387271) (lf 131956025983066) (lf 96216999387271) (lf 96216999387271)) (lf 133602945179827) (lf 7852433491) (lf 1056893)) (node (lf 101715094462613) (lf 136901614297241) (lf 15101173917) (lf 3506491)) (node (lf 1482921) (lf 56630687883271) (lf 132506789159081) (lf 3482023))) (node (node (node (lf 11208417415) (lf 1917034) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 62128917192781) (lf 66528306159669)) (node (node (lf 1812127763) (lf 133056611369066) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 12617996333166656897094) (lf 3449251)) (node (lf 50031738707979) (lf 102816351084699) (lf 1843297) (lf 3342663)) (node (lf 127005875364007) (lf 7047028807) (lf 15772246187) (lf 3539321))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 123709085524113) (lf 1135043461982617780)) (node (lf 15944596496403) (lf 1396146674501828646) (lf 66526426882073) (lf 3178785)) (node (lf 103914654638235) (lf 8389107757) (lf 15705358563) (lf 3473755)) (node (lf 12416589993) (lf 50033081278475) (lf 1135039063399415980) (lf 85771570872336))) (node (node (node (lf 7453250302387237781643) (lf 128656685744206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961229026328720) (lf 12470512453668838203410) (lf 2072701)) (node (lf 10256632912558071889926) (lf 66524279136309) (lf 14698569883) (lf 3457327)) (node (lf 53328528777233) (lf 1441222253529727024) (lf 1908841) (lf 3211625)) (node (lf 10994736881380184383498) (lf 1679437) (lf 62129722695761) (lf 102264782405656)))) (node (node (node (node (lf 1543626759) (lf 131951865233436) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 12322848423038629232654) (lf 134706483716307)) (node (node (lf 927837190347636870) (lf 126458870415456) (lf 927837190347636870) (lf 927837190347636870)) (lf 102816619585683) (lf 16443416787) (lf 8657969249)) (node (lf 6789122479188201341064) (lf 1116994424628740264) (lf 1135030266031145164) (lf 3375425)) (node (lf 30239724216359) (lf 127008023060679) (lf 1117020816129196200) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 2064508) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 123709085573325) (lf 13724918087124272185396)) (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 118211661586583) (lf 3383707)) (node (lf 102814874558603) (lf 846779546229620890) (lf 12987084341976450662432) (lf 3408207)) (node (lf 1384489) (lf 14027399367) (lf 62129722712141) (lf 3391869))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 7583703085) (lf 8855378520966094717072) (lf 66528305946681)) (node (lf 86321931657363) (lf 101717107957927) (lf 66526963769417) (lf 3195173)) (node (lf 12684861595) (lf 139100906021045) (lf 57731273252903) (lf 3375457)) (node (lf 15637749897) (lf 120410416455883) (lf 1974507) (lf 113259361976336))) (node (node (node (lf 112710479093899) (lf 138552290541646) (lf 112710479093899) (lf 112710479093899)) (lf 63225610018867) (lf 133605361361107) (lf 1711438235534524476)) (node (lf 118207768879239) (lf 66524279136297) (lf 15101288661) (lf 3277107)) (node (lf 6509830169) (lf 178126521466952) (lf 66527500755017) (lf 3391851)) (node (lf 129205167038635) (lf 7315529805) (lf 13577380161132188991568) (lf 123155503644696)))) (node (node (node (node (lf 4764917767) (lf 1425454) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 1712209) (lf 134156727894226)) (node (node (lf 6493974569610265067656) (lf 136354475212896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 837769598330101906) (lf 16443416725) (lf 3187075)) (node (lf 828750302635278472) (lf 33539064422427) (lf 1135026967093543068) (lf 3506497)) (node (lf 56628540203047) (lf 118211393151111) (lf 59930564976683) (lf 3277173))) (node (node (node (lf 110511187370119) (lf 136351119769646) (lf 110511187370119) (lf 110511187370119)) (lf 11879702699) (lf 114912858284177) (lf 136905641320661)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 14430027926) (lf 3490067)) (node (lf 120409073868939) (lf 4094124077) (lf 15101206689) (lf 3162451)) (node (lf 7046832169) (lf 14027399305) (lf 68727060930637) (lf 3539325))) (node (node (node (lf 11476770955) (lf 128655343566906) (lf 11476770955) (lf 11476770955)) (lf 97318524526737) (lf 63228026200147) (lf 13872528070710125068344)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 1794139) (lf 3326245)) (node (lf 12684861589) (lf 139100905906333) (lf 1612345298024710182) (lf 3539297)) (node (lf 58827026571307) (lf 129207314800843) (lf 1925351) (lf 128652524994576))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 133605361344659) (lf 16980549821)) (node (lf 819738705199775878) (lf 3825541145) (lf 16980336853) (lf 3408183)) (node (lf 123705863938201) (lf 14228750536) (lf 13282160193960348811304) (lf 3178861)) (node (lf 129205167022219) (lf 13758980237) (lf 16175145169) (lf 133051108442136)))) (node (node (node (node (lf 11208302727) (lf 1753174) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 62127843434569) (lf 133605831098546)) (node (node (lf 7674638256168252850312) (lf 133056342933606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639475) (lf 52232775721031) (lf 3285391)) (node (lf 50029725442067) (lf 1414162721943142426) (lf 6510338127) (lf 3227973)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 132506252353741) (lf 139104933028053)) (node (lf 12013756563) (lf 16443220149) (lf 53332287348809) (lf 3244315)) (node (lf 1286173) (lf 68723570860061) (lf 194620672491619) (lf 3539287)) (node (lf 11879653543) (lf 50033081294923) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 13624270987) (lf 117661569302606) (lf 13624270987) (lf 13624270987)) (lf 132503030833297) (lf 63227757748243) (lf 136905574121656)) (node (lf 30238247673863) (lf 101167352037526) (lf 1558297154224275482) (lf 3309867)) (node (lf 18143888220177) (lf 4094107697) (lf 128108608413863) (lf 3408231)) (node (lf 58827026554891) (lf 1053962173398221003) (lf 1892527) (lf 138548129792016))) (node (node (node (lf 43433863536647) (lf 138552827412566) (lf 43433863536647) (lf 43433863536647)) (lf 11289920813158069854226) (lf 1089990970819895442) (lf 25636634718)) (node (lf 963870385950048390) (lf 101717107974297) (lf 16980336797) (lf 3211577)) (node (lf 123156108116120) (lf 56630687899719) (lf 136904835915977) (lf 3375473)) (node (lf 1417261) (lf 1679501) (lf 1990771) (lf 100066027552796))))) (node (node (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (lf 3288702989) (lf 12322848423588720623686) (lf 1666395641519816754)) (node (node (lf 113809185431687) (lf 133055537627226) (lf 113809185431687) (lf 113809185431687)) (lf 102816485367955) (lf 7852466261) (lf 8658034801)) (node (lf 88520954929289) (lf 136901614280857) (lf 16980385949) (lf 3522875)) (node (lf 1482925) (lf 12027664488512367419398) (lf 136904835670185) (lf 3506545))) (node (node (node (lf 13355901063) (lf 1966192) (lf 13355901063) (lf 13355901063)) (lf 26941189349391) (lf 62128917192777) (lf 68727329415221)) (node (node (lf 3422740499) (lf 136355146301546) (lf 3422740499) (lf 3422740499)) (lf 3825639445) (lf 12617996333166656897046) (lf 3482023)) (node (lf 10404224881745549475850) (lf 103366643826858) (lf 53332690018385) (lf 3244363)) (node (lf 127005875298439) (lf 5973352521) (lf 1062978719843958954) (lf 3187075))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 3288719377) (lf 132505178546321) (lf 2039929)) (node (lf 46731190509587) (lf 1396146674501828630) (lf 66526963769429) (lf 3244321)) (node (lf 10805813403) (lf 8389107741) (lf 16242229475) (lf 3490139)) (node (lf 15637815465) (lf 58829174300683) (lf 1080994218401956012) (lf 1179664))) (node (node (node (lf 86321394720907) (lf 131955220676686) (lf 86321394720907) (lf 86321394720907)) (lf 1080961229026295952) (lf 120410953392339) (lf 68727329366077)) (node (lf 100615582834835) (lf 3825655849) (lf 14698504347) (lf 3506479)) (node (lf 6509830173) (lf 1441222253529727008) (lf 66528037642343) (lf 3309929)) (node (lf 102816082665643) (lf 5436448843) (lf 62129722695729) (lf 113259898847256)))) (node (node (node (node (lf 2617368583) (lf 133051376877596) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 14027448519) (lf 134706483716275)) (node (node (lf 1187857) (lf 128657893703776) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 14295916693) (lf 1056881)) (node (lf 720660063086346376) (lf 1116994424494424216) (lf 1008926177527169180) (lf 3408193)) (node (lf 56628003282983) (lf 118210990497927) (lf 1925227) (lf 3424627))) (node (node (node (lf 92918464454791) (lf 100067235512366) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899417102) (lf 114912858316945) (lf 13724936101522781667380)) (node (node (lf 82814444134824463330082835) (lf 138554572243056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685058227) (lf 14430126278) (lf 3244303)) (node (lf 120407060603019) (lf 102816283967642) (lf 12987084341976450596896) (lf 3457359)) (node (lf 3288670247) (lf 15638012103) (lf 62129722712109) (lf 3416479))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 3288670225) (lf 1728595) (lf 66527500640313)) (node (lf 117108257235091) (lf 101717107957911) (lf 53332287234073) (lf 3227941)) (node (lf 10805813397) (lf 103916399599773) (lf 1612345848116297798) (lf 3440993)) (node (lf 8560118009301034123400) (lf 113813212455051) (lf 1974503) (lf 119856431841296))) (node (node (node (lf 95118293082253) (lf 119861129461846) (lf 95118293082253) (lf 95118293082253)) (lf 63225878454323) (lf 133605361377491) (lf 1711438235534458940)) (node (lf 118209782161559) (lf 66524279136281) (lf 15101288653) (lf 3309875)) (node (lf 6509830161) (lf 1679561) (lf 66527500754985) (lf 3441003)) (node (lf 129204227498123) (lf 5436448781) (lf 13577380161132188991536) (lf 126454038577176)))) (node (node (node (node (lf 4765048839) (lf 1490998) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 53331750412365) (lf 134156727894194)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1089971177462849682) (lf 1761367) (lf 3195139)) (node (lf 828750302635262088) (lf 1414163272303001642) (lf 1135030265628426396) (lf 3522881)) (node (lf 56628003266567) (lf 127007486173319) (lf 58830516477995) (lf 3309941))) (node (node (node (lf 110512261111943) (lf 102266795671606) (lf 110512261111943) (lf 110512261111943)) (lf 11745452199) (lf 132506252353743) (lf 136905641320629)) (node (lf 10403111059) (lf 12416622741) (lf 118211594469526) (lf 3277077)) (node (lf 837755303000948874) (lf 4094124061) (lf 15101198496) (lf 3359063)) (node (lf 3825541129) (lf 15638012041) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (lf 132503030849709) (lf 63227623530515) (lf 13872528070709319761976)) (node (lf 954862087519248530) (lf 101167352135846) (lf 50033349713947) (lf 3162407)) (node (lf 12684861581) (lf 851282596235411612) (lf 15638257891) (lf 3162467)) (node (lf 58827831877675) (lf 120410416439435) (lf 1925327) (lf 131951059927056))) (node (node (node (lf 25839664226311) (lf 131955757547606) (lf 25839664226311) (lf 25839664226311)) (lf 63225610002451) (lf 1089990970954121427) (lf 16980484285)) (node (lf 963853893275631750) (lf 8120639529) (lf 14698586269) (lf 3424567)) (node (lf 123705863938193) (lf 1630279) (lf 13282196222757367775272) (lf 3244397)) (node (lf 1053944579064430763) (lf 1712333) (lf 132507057856721) (lf 136349643374616)))) (node (node (node (node (lf 10134610055) (lf 1785946) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 62128917192783) (lf 2007157)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074931) (lf 48934106488855) (lf 3293443)) (node (lf 32437539397643) (lf 103916399648939) (lf 6376087639) (lf 3293509)) (node (lf 100616656707719) (lf 1035945575462789254) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 900812294115631238) (lf 126456051843126) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288719405) (lf 123709085556881) (lf 139104933028021)) (node (lf 14161240211) (lf 1499191) (lf 66526963769431) (lf 3391773)) (node (lf 10478020867438799962132) (lf 4094074909) (lf 194621209362531) (lf 3359067)) (node (lf 12416524455) (lf 58829174317131) (lf 139104127639725) (lf 3473791))) (node (node (node (lf 11476885643) (lf 119860592590926) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 63228026183699) (lf 16712106168)) (node (lf 47832447000599) (lf 100617260679318) (lf 1558297154224209946) (lf 3359023)) (node (lf 2214830105) (lf 4094107681) (lf 15504007335) (lf 3424615)) (node (lf 58827831861259) (lf 981897982156300426) (lf 1695919) (lf 85772107743256))) (node (node (node (lf 9961593089371192508422) (lf 123159932829786) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11289920815357093109778) (lf 1089990970954113170) (lf 8658067577)) (node (lf 1253401) (lf 136901614297269) (lf 16980386005) (lf 3359035)) (node (lf 123156108116112) (lf 56630687948871) (lf 136904835915945) (lf 3408241)) (node (lf 3288703019) (lf 1695823) (lf 64329148555347) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2245bc46f095d 0x101a3e4c2530492 0x1d6a45cc41f0a3a 0x13443f748bb8f72) (w 0x1c3245fc567117b 0x13443f948c18f72 0x22a461c8ad1122 0x1aac38b408b80b6)) (q (w 0x231626887e08e2f 0x22f444648c79056 0x46419448bd913e 0x232e3d187a09193) (w 0x1e8c3c048cd8e22 0x1ee436f48cf8f42 0x1e843d1874e91a3 0x19423d0c5310e9f))) (q (q (w 0x7c00448d38ace 0x1ab43db867c91ab 0x23663dc879c91af 0x1d3446dc7b90f6d) (w 0x237e29888dd8cfa 0x153c470c8bb0f39 0x1bfa471c56711a6 0x10a43e346ff8f72)) (q (w 0x1d2c36948e5904e 0xdb4473c1810e3e 0x23ae353876091d3 0x236c3ce48ed8aaa) (w 0x23be469867d11b7 0x1bca478c8c10dbd 0xb8416c48d991b2 0x23d63dc877c91e7)))) (q (q (q (w 0x10d41ba48f78f6e 0x1e6c3bb48f9885e 0x16e60c085b90d9e 0x8b2358c7530d61) (w 0x9241b548fb832a 0x23fe3e0867c91fb 0x12d2480c3371019 0x99c110490381da)) (q (w 0x16c044808300a2 0x146440f40518312 0x76c11749059042 0x242640a8819120f) (w 0x14c4485c64f0be5 0x1c343a6877d06d6 0x243e1498008921b 0x1b2c375c7a70dd5))) (q (q (w 0xb12488c18104fa 0xce41b2491385d6 0x245e15c8644922b 0x12d248cc01d0081) (w 0x23d43ad491b875a 0x232619888c88eb7 0x19e248ec2ad0529 0x1c3248fc20f0426)) (q (w 0x1e6c38e49218dfe 0x249631986189247 0xca2493c4370a6d 0x1ab43d5492986a6) (w 0x24b63a987509257 0x1e14397492f8e2a 0x24c622185368e5f 0x1cc2499c6911041))))) (q (q (q (q (w 0x24d637387318ea6 0x1c3a49bc6a50ded 0x207a49cc7ad0f5e 0x4bc004493b8a3e) (w 0x4b4004412b8256 0x1cfa49fc129127b 0x25063a6873f8f72 0x1c02382c6a90e09)) (q (w 0x1c143a349438f5e 0x251634288968e0b 0x251e49f812b109d 0x60435b877b0da1) (w 0x1a8c39040cb8196 0xdd235bc6d506da 0x140c27f89498862 0x13bc4a4494b8a6e))) (q (q (w 0x1ef63de867c9293 0x253628184ff06e9 0x8c44a7c6a70dc9 0x1b7c11849518e26) (w 0x10b41ba46df8d5a 0x206c291881c885b 0x25563dc86f292a7 0x1c324abc8cd0ca9)) (q (w 0x256e164895992aa 0x1cda39cc7a30e71 0x1e143df47378f72 0x8c4372c67d0dca) (w 0x1ba635586e892bb 0xdd24afc1a505bd 0x1cdc3a6496189f2 0x258e3d787ac8e6f)))) (q (q (q (w 0x22524b2c1c30311 0x1b324b3c83d05d6 0x1bf60c086fd0f52 0x1aa635487510a5d) (w 0x1b4413f869d0dd9 0x1bb638d836c8d3b 0x1a8e0c086a30da9 0x1b561b682a711cd)) (q (w 0x2082473c6330cbd 0x18dc4b249698a36 0xda24b2c65f0cc6 0x7c4004496b925e) (w 0x25be23884b292db 0x224b8c6330c2d 0x25441b4497380be 0x25d6221894c92a3))) (q (q (w 0x209a3a0c7af0e81 0x20aa4bbc82d12ea 0x16044a649798d16 0x154a4bec66312f7) (w 0x18cc32d497f8ebe 0x25fe352897e9303 0x260e341867f1129 0x261641086891055)) (q (w 0x35a4c3c459103d 0x55615d849302aa 0x207215dc4a91039 0x1164440493b9276) (w 0xcdc4094989913a 0x23043db498b8672 0xd1c3dbc67d06d2 0x214c19b88089183)))))) (q (q (q (q (q (w 0x263e2b38552931b 0x207217dc6fd05f5 0x14ec41246fd92d2 0x223a4c9c8291323) (w 0xac406b49958a76 0x266623584b2932f 0xb623e0c7530f81 0x1e0a4cdc0e7051a)) (q (w 0x1ee43b5499d8d4e 0xcf40ed831a933f 0x268e123836a9343 0xc9c19580bd052d) (w 0x269e3d1878e934b 0x26a602a805b0129 0x1dae2f788f50ed5 0x1e4a3dcc7b90f15))) (q (q (w 0x71413049ab8d56 0x26b649c836684c3 0x20ee41d81951101 0x21c4d7c0830011) (w 0x26ce3dc877c9363 0x26d63c687af0de9 0x19b43c5c92b0f15 0x26de0e583b89257)) (q (w 0xca24dcc79d0cad 0x6224ddc2ad056a 0x83c0fc49bd841a 0x2706194832f137f) (w 0x1b2c4e1c7a70d25 0x7744e2c1810002 0x188441549c783aa 0x272e3d7878c9393)))) (q (q (q (w 0x1d724e6c1db0465 0x229a3aec78d0f5e 0x2724416478d85d6 0x8bc47883689393) (w 0x19ec1238339139f 0x1a54349800093a3 0x1a564b1877e8d27 0x1b823bfc6210c11)) (q (w 0x145a380c7010f5e 0xbac3fb49d38916 0x76c41a49d585d2 0x65416449d790b2) (w 0x276e2d5882693b3 0x1c1a4eec0b70011 0x6542aa46ab8d56 0x277e37f87aa8e0f))) (q (q (w 0x18224f0c6a70df1 0xbac1b549e3936a 0x10a412585f293cb 0x195a4f4c67b13cf) (w 0x23d439549eb8ace 0x23d635387128e57 0x27b6410851d1035 0x1e0a1eac90507aa)) (q (w 0x23d61b5878391ea 0x25824f7c2eb1055 0x256416349f189ea 0x27ce3c2877092b3) (w 0x27843b047038e06 0x27d613a831893c3 0x1db24fbc1db0b39 0x27e637a876d8f5e))))) (q (q (q (q (w 0x166a4fdc61f0cf1 0x1dba381c31b0e06 0x18142cf878f0f46 0x27f635583168f1f) (w 0x1c6c39ac7a70e69 0x2526276894893ff 0x91c3eb4a018a6e 0x88c1248a039066)) (q (w 0x280e3e48a02940b 0x19ba4f5c67b13d5 0x7441974a078b56 0x282e1c484b49413) (w 0x17c2506c46f09d5 0x1e8c3af4a0f8b56 0x1e8e1c483748ebf 0x104a508c4ef06e9))) (q (q (w 0x182a509c0210052 0x17ba4d5c6fb1356 0x164e11685510b26 0xb7a50ac395096d) (w 0x60c1874a1784d2 0x286e24583749433 0x196c33182b90c85 0x287e2768a10943b)) (q (w 0x996133818304c9 0x1822133c269065d 0x19ec13a833d1256 0x159430f865a9443) (w 0x1eac2f786691447 0x198a512c67b0efa 0x164a513c2e10aca 0x1a9c3be86e30ec2)))) (q (q (q (w 0x1bdc37c86ad0d4a 0xbbc2b382c90de6 0xc2a2c9c1950cf6 0x72c2c546a5855a) (w 0x164a353c65b0cbe 0x27cc2ce45938496 0x10b6218842c8d5b 0x6a2371c94f045d)) (q (w 0x1bde16c86f3837e 0x103c257476185be 0x44e1871a881f 0x17642a2471b86da) (w 0x9cc4e249c38bba 0xaf43224a2984d6 0x185a516c6751457 0x122c2594a2f9386))) (q (q (w 0x28ce22183749463 0x1c0a51ac3b306e9 0x14e430b470383b6 0x28e614782de946f) (w 0xcba51dc3f70a6d 0x91c4184a3d851e 0x20c650185d10f9a 0x14b251fc5870cb5)) (q (w 0xdcc2894a4192d6 0x1d4c3c345118a22 0x1e1e0df81888a27 0x1852521c46f0965) (w 0x291e2368a458922 0x72e32d81cb0cbd 0x26234ec69d0301 0x22524c3f707fa))))))) (q (q (q (q (q (q (w 0x13aa525c0f101e6 0xa3c30e4a4d87e6 0x19f446d8654949f 0x14b2528c62111b7) (w 0x1d043dd48dd91ba 0x295633e84d914a7 0x1c6a52bc5190d06 0xd9a1dec3bd078a)) (q (w 0xd9a1e2c685068e 0x17224abc68b12ae 0x16ac2cc45c987f6 0xdb4491873294b3) (w 0x114438d442b8856 0x10f4519473388b6 0x1dc43c28744887b 0x1dc61e1859f09b2))) (q (q (w 0x1e1615982bd064d 0x159c26887a10cad 0x26c00c80408f43 0x144c3a84019813e) (w 0x1d4614786168a27 0x248e2b484270bd9 0x1ade0c084870d6d 0x28ce30f82690c31)) (q (w 0x17b252dc3310655 0x19c0324a5d883e 0x29860fa8a3c94bf 0x6a2531c41b0a61) (w 0x1f0439d4a65837a 0x1eec33e47c18cfa 0x29a618082dc94cf 0x1ebc3dd4a6b833e)))) (q (q (q (w 0x19a43d6c67d0f5a 0x1c86390836c8f77 0x153a536c7ab0cd5 0x1cea537c5ed0eb6) (w 0x7d4487473b8ea6 0x29ce35587c294e3 0x1bea18ec67d063a 0xb1c3e186fb8e32)) (q (w 0x9c2594a758cfa 0x5b446e4a77895e 0x29ee19e831894f3 0x12ba017c02f0131) (w 0x17c253eca77073a 0x940d44a7f883e 0x2a0e16b82d91503 0xb5c16c81851501))) (q (q (w 0x2a163af854e9503 0x19f2154c2a90c5d 0xc0c0c448f791ee 0x2a262b3854e950f) (w 0xdb2545c1c505b9 0x1a54334471d8e3a 0x2a3e2bd865a951b 0x19b2548c1c30b15)) (q (w 0x1c7c1b64a938c3e 0x2a5629c86148e3f 0x185430e82b30c89 0x245c5408644952f) (w 0xdb64ff836c9503 0x13aa3a3c7530e8d 0x29cc33e49ff826a 0x2a662b2854e94e7))))) (q (q (q (q (w 0x1372539ca730631 0x22e2529c67d14a6 0xe4c2574a9b86fe 0x2a7e37982de953b) (w 0xb5a550c2e906d5 0xf7a551c2d9004a 0x70448c4aa580c2 0x2d605a89969233)) (q (w 0x234a4cbc4911459 0x3a44cc48d38d0e 0x28b60758a6a9333 0x238a535c51909bd) (w 0x1a4452048e38d0e 0x2a9e28c88dc9483 0x1e82460c6851181 0x1a2c48647a18d12))) (q (q (w 0x1a7e34f8000921b 0x2350c6a10001 0x1a6400046978d2e 0x634d80008d33) (w 0x602057c6b5015d 0x1b340c0469b8d96 0x1b2e36781808d6b 0x602366c6d10301)) (q (w 0x1f0c33e41818da6 0x19f63df867c8d9f 0x1b0235fc7af0d7d 0x1d4c05746c18ea6) (w 0x1ace38c86b2815f 0x1d5a361c7190d85 0x1e9c39146d18f4e 0x1b5e3d386d68da7)))) (q (q (q (w 0x1a5a36cc7a70db1 0x1ea435a46978f52 0x1a663cd86988d6b 0x1c72365c79b0d95) (w 0x1dec00047198f36 0x1b363bd86cc8003 0x1c7a34fc74b0d3d 0x1c2c364471d8e96)) (q (w 0x1bc638586f08d93 0x2452350c70b0d41 0x1a0c553470b8d0a 0x17d62fa865a8e3f) (w 0x29ea391c7410e59 0xb3c48e474b8242 0x19ac1ae86528ea7 0x26744b1879d0bde))) (q (q (w 0x1d5e33e8a6711ae 0xb7a3bdc01d0351 0xcdc1b3479b8042 0x15b42b788e88f4f) (w 0x1ea602f81f88adb 0x1ebe00280bb0ec1 0xca23dfc05f0271 0x2fc4e047c3937e)) (q (w 0x235c3864915800e 0x19b446484dc937f 0x29ee47b85f09193 0xb1a553c69f0ddd) (w 0x122c5224aa98df6 0x185c246861c948b 0x2ab61a286a29557 0x2a52557c74114cd)))))) (q (q (q (q (q (w 0x30423c4a95889e 0x2ace35087589563 0x195a55ac9bf06d5 0x186255bc36b119a) (w 0x2aee1348ab9889e 0x2251bc269146d 0x16ac53d4abd834e 0xa3c3e18a3c94f7)) (q (w 0x2afe4b1866c8f87 0xd9a560c71706cd 0x1cbc2064ac3937e 0x1d2c30084dc958b) (w 0x36425a46018cda 0x1d9e38e87668e97 0x2b1e35a87650ae9 0x2b262598a7713b9))) (q (q (w 0x16de2db85b511d1 0x17b2565c8f70bd9 0x187c32f4acd8b56 0x18060908600959f) (w 0x2b461b587830be5 0xca23d7c0c10f5d 0x1d0a569c11904d2 0xdb42314743934e)) (q (w 0x118e1e184d886db 0xdd252ac3c314a9 0x1de256ac5090a16 0x9740c44ad78d46) (w 0x258c3344ad984be 0x17cc0d9865295b7 0x16ac3344add8ae6 0x2b8622784ae95bf)))) (q (q (q (w 0x2ec23e4ae386ee 0x1032572c4b5095e 0xe061c084a9001a 0x1852154c2a90cad) (w 0x1942573c63908d2 0x3bc25a42a98552 0x18ee31d861695d3 0x9ea575c1bd0311)) (q (w 0x2b423042c38586 0x12d2230c6070c0a 0x1a8c3b44aed86ee 0x2bc61c684ae95df) (w 0x2b7a579ca45152d 0x2d40894adf8c42 0xcbc1a881f895eb 0xe661cc84b495ef))) (q (q (w 0xcac57cc2af052d 0x9a41634afb865e 0x2bfe386836a95fb 0x7d4580c12d0655) (w 0x3b407480089607 0x2c1e06680c2960b 0x2c2612882f70e15 0x1292585c3390f6d)) (q (w 0x30448a4b0d86fe 0xbdc1288364922b 0x19b431586290b6e 0x16d42f64b0f8cde) (w 0xdc41d68ae49623 0xdc41c68ae49627 0x2c5e2278608962b 0xa3c16b4b1984d2))))) (q (q (q (q (w 0x45c05880d69637 0xd440c440b1822a 0x13ec27b8374963b 0x1b2c36d81e2963f) (w 0x1b6e1c784b483c7 0x15da354c6a911fd 0xab414c4b218ece 0xdaa591c2df05ba)) (q (w 0x3cc1cc4b2585c2 0x2c9e25c852a8733 0x2872594c4911439 0x622595c3710b02) (w 0xce41b34b2d8612 0x12d42ae82dc965f 0x18fc17f865c8abb 0x2cce2ea85469663))) (q (q (w 0x2cd61b883b31439 0x78634d86d903c1 0x2cde3de89a70c09 0xa3416f4b398a76) (w 0x2cf617f865e9677 0x198a59fc2bd0c85 0x15fe2bf8b418606 0x190a5a1c0390229)) (q (w 0x169a5a2c58b030a 0xa040c44b478776 0xb7416c81a11693 0x1f0422c8b0c9697) (w 0x2cf631b8b3c961b 0x19b25a6c1cb0311 0x9742fd49ad935a 0x2d461fb8374969f)))) (q (q (q (w 0x2b325a9c28f0651 0xa2430c4acd883e 0x1bc04a4b558c6e 0x19e41a9850e96af) (w 0x170433c4b598c66 0x1854558861696b7 0x2d761478a829563 0x2d7e2a086d10d35)) (q (w 0x23a2300c33d0c01 0x18f43534b61835e 0x15ec0d44b6386e2 0x38c4e24b658b06) (w 0x2da615e832896cf 0x181a596c3071659 0x2b925b5c62704da 0x30a5b6c3710712))) (q (q (w 0x188433640cf819e 0x1d3e3a7852c96df 0x1a8a5b8c3710a1d 0x15425b9c24d04a2) (w 0x24420c8c56f0322 0x4d4004456f853a 0x1e5c31649118266 0x2dd615584870e3a)) (q (w 0x2dde23980f10965 0x19a25bcc6350c29 0xcba5bac66f16ea 0xfcc50d4b7b8526) (w 0x2df6134860a9437 0x167a3cbc71d0f2d 0xdcc2e341df83be 0x195c2f5836a96ff)))))))) (q (q (q (q (q (q (q (w 0x24b4465870d0a62 0x2e0647f87bd11ae 0x129a5c1c5130be5 0x11642524b8588b2) (w 0xe2423984ae970f 0x1c16382831a9713 0xc6a5c5c63f0cbd 0x14e42a84b8d8d56)) (q (w 0x18a42db4b8f8316 0x48426e4b918c56 0x2e561ca84b49727 0x2e5e34d86d903c9) (w 0x32a5ccc1f10655 0x40424482a70146 0x4fc26e81b3040e 0x1cfc1b383690282))) (q (q (w 0x1d543a687170d86 0x122436a40a3866e 0x4fc0d9820707de 0xd1c52040cb8282) (w 0x81e17c88468203 0x2122153c1f3065d 0xcf43374489868e 0x1d5626888468dab)) (q (w 0x29061a7834b0311 0x2e6e179834106cd 0x2e7611f82430d35 0x2e7e282850106e9) (w 0x2e8619982f106cd 0x2e8e11f82430301 0x2e9619582af065d 0x141428184890ff9)))) (q (q (q (w 0xaa63cb82a88913 0x2ada3cbc2930651 0x154a55bc2490ace 0x62470c65711c2) (w 0x6604f81cd076e 0x2e9e14486370c2d 0xc9a54aca9514b1 0x225d4c32b017a)) (q (w 0x20525d5c0b700b2 0x176c4114bad8bbe 0x2ec62ed89ec975f 0x2ece37e8b9513d9) (w 0x24141ba8467081d 0x10bc21a86fd13da 0x149c537440f93da 0x19ec29d89c911c6))) (q (q (w 0x2772217c82b0ace 0x2092293c4eb0106 0xcf438149dd8bae 0x285400f84128e07) (w 0x264c3814a15872a 0x4cc05e88190c3a 0x1c0e2c78119120a 0xcf44d089df140d)) (q (w 0x2409a8819176b 0x163c2d585450e06 0x46441189050cf6 0x1fec27589dd0e07) (w 0x20b42ef8815163e 0x209c2ed890513e2 0x1bf44f6840f142a 0x12dc293841293bb))))) (q (q (q (q (w 0x1bf450a89dd0712 0x149e207890513da 0x28743b785651509 0x20b42d5842f0b36) (w 0x139403284f903a2 0xdd4412899300d6 0x104c1bb83890bae 0x176c41188210106)) (q (w 0x119c413840f13da 0x2414293846f1052 0x21c209406b8dfa 0x1744293442f872a) (w 0x1bf44f6890508e2 0x242e8806a89f3 0x27b437e842f09f2 0x17444f6406b881e))) (q (q (w 0x13e630e8828885f 0x12ba293ca4b0df9 0x1bf44f689dd8712 0x292e2b283b8942b) (w 0x1ac48284e31429 0x2a1625786fc942b 0x28564828a1513e1 0x2ede035841113d9)) (q (w 0x15425dcc471095d 0x29640ca876f0ebe 0x264c1ba88171496 0x22dc23385270036) (w 0x177c40a84af096a 0x103c37e8bb90012 0x24141eb83cd0776 0x1ac1ea882513da)))) (q (q (q (w 0x2854416842f104e 0x1ae5d88823176e 0x1fea1eacb290cb5 0x209c40a8b1f0e06) (w 0x24142e885df09d6 0xe54412882d0a96 0x1bf44f68a850712 0x103e4f68a850822)) (q (w 0x104650e8b450d4d 0x159c30289b30bd9 0x149e33d882b1392 0x1982381c75d0c09) (w 0xdbc208475d8c3e 0x1bf4233846f0a96 0x754351476f920a 0x1c942ef8815031e))) (q (q (w 0x181400b8627070e 0x267c3dc85510b36 0x29bc2f6877d1176 0x27b41ff89690cf6) (w 0x208403587c70852 0x159450e40178b56 0x1dbc1ba83a1002e 0x1f1c214852708ce)) (q (w 0x20b42d5882100d6 0x264c2178827104a 0x1bf4482846f1052 0x27b42eb840f089e) (w 0x103e2eb89ec802f 0x1ada217c2b3052d 0x16b42d782a30376 0x182c048853313d2)))))) (q (q (q (q (q (w 0x24b43be859b0c0a 0x23443b689cb0d62 0x19ec48486e10dce 0x20640ed824b0852) (w 0x46c13c80ae8377 0x1c9c34c8719018e 0x18143c787910796 0x16b4415865b0c3e)) (q (w 0x19ec4f485f10ace 0x2be0ed824b0852 0xa8c063c6cb0e4d 0x63c2d685af0796) (w 0x166c2cf86050c16 0x1ba44cf87b9045a 0x246a293c7890efa 0x149c1d980af01b2))) (q (q (w 0x6ec03a80770826 0x92c1ff881903b6 0xa5a03bc1650742 0x19d431f8329059e) (w 0x20ac32d8663096a 0x182a057c5650ace 0x149c3dc81d104ce 0x20a405789e90efa)) (q (w 0x13f43fd80770496 0x13541ff84e513e2 0x11bc4148471089e 0x26d416440778086) (w 0x198c30f82e10c0a 0x1d6c2a840af8cb6 0x20ac057856513d2 0x1f8440b81950b26)))) (q (q (q (w 0x2ecc07680f301b2 0x209c40a80770012 0x20844f685d10bbe 0x113c412806b0f8e) (w 0x11bc4c9882908e2 0x5c20786fd120a 0xe244f8801680d7 0x241437e89ed00d6)) (q (w 0x27c2035c90509c6 0x24144f686fd13ba 0x27b45d7806b002e 0xb244f08554802f) (w 0x1544112859a80d7 0x267447589f30bde 0x296444b40778cf6 0x99e03b87b28377))) (q (q (w 0x854207c2af06b5 0x14ce169832e8a4f 0x2d422c9c95b06d5 0xa5235bc4eb0916) (w 0x1b2e30e86150566 0x1872373c46f0c39 0x1bf623786150566 0x1872392c2011389)) (q (w 0x1bf623786fd052a 0x164a3b7c1f115f5 0x58c1b4459385d2 0x1c0418b478f866e) (w 0xe341ba4701845e 0x6fc14c82d88f23 0x1ece59181a9030a 0x24160cb818f1389))))) (q (q (q (q (w 0x256e33c83fb0a1d 0x18224b4c53b0c09 0x1b6434d49b384ea 0x26d64e586088db3) (w 0xb124eec6e90459 0x92455049e184ea 0x23c6478822c93d3 0xc2a4f6c3af0969)) (q (w 0x285632f81cb056a 0x192525c675167d 0x169a537c213043e 0x172a1e8c3d107f6) (w 0x845914a85843a 0x18843294aa18f66 0x22bc0ed89d09653 0x215c3eb88331146))) (q (q (w 0x274657b83289067 0x27fc57bc48b08f5 0x2ebe0ca888c968b 0x2ec6135833b062d) (w 0x220a50bc18b142d 0xebc1cf4bb38a76 0x2ee629d8886976f 0x13141b588cd13d5)) (q (w 0x4fa466c67b05f2 0x181a062c11d018a 0x18cc3a8411d8a76 0x16fc1a8867893d7) (w 0x72c48e82ad0312 0x185c30a80c10cbe 0x1e43e34bbb8c66 0x102a5dfc81b177b)))) (q (q (q (w 0x108c2f94bc186fe 0x2ebe5d7883c9787 0x29d25e2c68f115d 0x209c40b882d0d02) (w 0x2f1e06c82e1002e 0x2f2629b81470a29 0xcac5e48269178d 0x14525e3c91d043a)) (q (w 0x2eec5e38221069e 0x11bc1d9837106de 0x17342ea86a713da 0xab40c4891d03da) (w 0x185406081cb0cbe 0xcaa5e3c65b0c2e 0x86410a85a7154a 0x15c1ef4aa583da))) (q (q (w 0x2a945e3821f0b4e 0x1a9c1b785d708de 0x24740f685cd0baa 0x72c32f82ad0312) (w 0x2a9630b86150182 0x1fea5e3c2490bdd 0x1fea5e5c82d078a 0x1a3452e4bcd82ce)) (q (w 0x874272832a94bb 0x2a9455884e30b4e 0x17342ea86a706e2 0x2474156818903da) (w 0x1854060865f0396 0x2a141954aa58c2e 0x27f64fe86ce979f 0x1a7c36e4bd18672))))))) (q (q (q (q (q (q (w 0x8ec2ee81aa8dbb 0x1c8e39184088357 0x2f4e272848b08f9 0x10225eac1e70311) (w 0x12443204bd78e56 0x20a25edc67917b3 0x2aac48b4bdd8c2e 0x1d3c32a49178c2e)) (q (w 0xe5e1cb802a8e9f 0x26925efc2b5064d 0x122c23c49a586a2 0x2f8e01a810e97c3) (w 0x7e41fd85d30b8d 0x2f96248891f0cf2 0x8ea5efc2ad17bd 0x219a5f3c1c5037e))) (q (q (w 0x1f7a5f4c4210852 0x1e823efc81109a2 0x14fa3d0c16b0852 0x101a5f5c6a30eb2) (w 0x11cc25944078786 0x13ac52683e097db 0xddc562874487c3 0x68c16f474589b2)) (q (w 0x26ec14b8328958b 0x2fc631088a497df 0x2fce2e685cf0a89 0x19e25faca3b0a29) (w 0x14ec41f4bf78c66 0x2fee1fd85c697f3 0x145255cc61f1571 0x20925fec36f06e2)))) (q (q (q (w 0x2fec33c4bff8b56 0x300620a853697f7 0x300e2598a7701e9 0x214602c0810011) (w 0x30262ea8824980f 0x21411d4c0b9046 0x303e12c819d181b 0x10fe21f844506e9)) (q (w 0xfe41d985f70895 0x20844ba882c8897 0x143a2fbc6910d0a 0x2b541fb894d13e2) (w 0x2a4433149758922 0x304632f864306e2 0x14ba609c6810cd1 0x159c2f74c15883e))) (q (q (w 0x151a60cc249182f 0xec0874c1b8c1e 0xa7405382c2983b 0x1b4e369869a8587) (w 0x19e260fc5810bf5 0x116440e497592ea 0x113c5fb84af1052 0x1d0433e84d9130a)) (q (w 0xf0c204872d0e5e 0x173440a8825177e 0x111c1d684150ba6 0x10cc40d8443002e) (w 0x24cc354472d8b82 0x1f1c3fd8165002e 0x1cb440f84fd1042 0x1cb62238443082a))))) (q (q (q (q (w 0x2efc12381db139d 0x17343488815104a 0x20643fd81650ba6 0x1cb4198835106aa) (w 0x1f1c22188210866 0x17344124165888e 0x1a444e781db0867 0xd4440c83311042)) (q (w 0x2efc1aa87fb02c6 0x5944ba87c7048e 0x1cb60b2894d0b82 0x1cb44e7c5d31029) (w 0x14bc05188dc8e5b 0x174439640a38242 0x1a440b380a28e5b 0x28c27a881e8147))) (q (q (w 0x110400b882106ea 0x20643fd872d0892 0x5944ba835106aa 0x1632051c5c1082a) (w 0x19e20b2c5fb0b9e 0x2d82396c63f069a 0x15442cc820507ce 0x27cc1b583670a5e)) (q (w 0x133c38b874d11d6 0x237436788d70cfa 0xc1c3f081670d22 0x2e9c32f899305c2) (w 0x209429280170536 0x208c2a2865b0aca 0x13542878481151e 0x26ea240c13d0a4a)))) (q (q (q (w 0x174c32e8bdf0f52 0x12044a6882092eb 0x27c456a881f0ff6 0xfec31f89750b02) (w 0x120639685bd0b52 0x198c33881c50bf5 0x19944a68977147e 0x1aa24bac5830bc6)) (q (w 0x17ec2fb816d082a 0x19c418481c50fc2 0x5c2c181cb0cc6 0x1f1a2fbc9751042) (w 0x17dc0c44975848e 0x18fc32d44818902 0xe9c260836c96c3 0x14b413a83ef0192))) (q (q (w 0x3140a0813f0a5e 0x1afc49683191726 0x1c3c38a86ff0e7e 0xcdc09083670e1a) (w 0x27c456a881f0ff6 0x5c410869102da 0xbfc3f08817129a 0x197c2c082e1060e)) (q (w 0x17dc0c4863f16c2 0x20a2062c4811032 0xf0c40f40c98c2a 0x5064c98822827f) (w 0xdd21b6c3c309bd 0x1eb433643ef888e 0x17de2eb881a8903 0x205235fc7030a9d)))))) (q (q (q (q (q (w 0x141ce47038bb2 0x2b2a5b0c47d15ca 0x2094565c6810b56 0x30860ed859a97bf) (w 0x8c2611c7c10949 0x198c4154935926a 0x225c34488b4984b 0x1a444a249839306)) (q (w 0x17442ed858a928b 0x1a441748ab4984f 0x23b433e4c2982da 0x13143f648ed8a76) (w 0x130444a4c2b897e 0x1fa23fbcc2b0fee 0xa62615c87109a2 0x30b615986110182))) (q (q (w 0x11361b883730899 0x21ea617c44f0c39 0x223fbc7f71856 0x177c40d4c2b81e2) (w 0x12bc1d78a7c9863 0xb5c05c82989867 0x66c0c44c3585ba 0x30e6259881c986f)) (q (w 0x3bc40e4c3b897e 0xcc0768114987b 0x10dc2248bbe987f 0x12bc1d786628893) (w 0x310e33187f69883 0xfa1bcc3791641 0x5bc410403f8762 0x15c0394b218f8e)))) (q (q (q (w 0x311e0688116988b 0x12445254c49860e 0x2f4e05f8bd29497 0x2dba507c681141d) (w 0x1a045034b6f8cfe 0x2e1628f8b84940f 0x2c9a562c0f31589 0x19fc5cd4b278a36)) (q (w 0x30563468c149737 0x2b3260cc6871831 0x14845864acd8d1a 0x2ed63408bb4961b) (w 0xde2080c1670201 0x1a1c477437986fe 0x294633f8a5091df 0xe023b8c5210ee1))) (q (q (w 0x1a1c56e43818a46 0x26b634289ac95bb 0x29e2625c68d178d 0x19fc3ab4a798d22) (w 0x3e400280fa8eaf 0x3ee346892281f3 0x2e1a491c683164d 0x147460a451f8a3e)) (q (w 0x2b7e3438ade964f 0x27a23b7c0070edd 0x148452a49e98d1e 0x2c2e3428b0a94ab) (w 0x2ada5c3c68517a1 0xcdc3db4ab78d1e 0x305610985c697a3 0xdfc21080790815))))) (q (q (q (q (w 0x139c1f1451b8a36 0x191430b4c4d80c2 0x1409b4c4f9556 0xd1c4d641378006) (w 0x23a2629c85b18a3 0x14ec2a84c558416 0x31661bf855298af 0x316e14c80050351)) (q (w 0xb7262ec39d0969 0x258c5034c5f803e 0x22842b388b498c3 0x31965228ab098c7) (w 0x185a2bbcaef0aed 0x108c4304c678abe 0x2a342f74c698fa2 0xa0e14182d6951b))) (q (q (w 0x22c644e85671161 0x31ae44c8567114d 0x31b643c862110f9 0x20a2637c3c30b3d) (w 0x4c440f4c71989e 0x31d60cd82d498e7 0xca263bc0b70651 0x3bc16c47a98f52)) (q (w 0x31ee61e87e098f3 0x206a63ec28f122d 0x6842a24c7f8ba2 0x32061478b1b189e) (w 0x2d6a504c1191411 0x138c2574bd997b2 0x13bc2e585a69907 0xb3419345cb87b6)))) (q (q (q (w 0x18844554c858476 0x14ec4114c87915e 0x1c2636687089913 0x4e2645c621108d) (w 0x32365d4832b00c2 0x300a208c4910821 0x159c3294c8f8c22 0x324e14488289923)) (q (w 0x185264ac0bf0c39 0x11bc53b4c9788de 0x27401c81889933 0x327630c88289937) (w 0x1a5e34b86b901c9 0x197a35cc3db13fd 0xd3c1954c9f9526 0x1a545074ca19692))) (q (q (w 0x3286650832e8d2b 0xc9a599cb330b4d 0x32964148ca3851e 0xb72653c0b7065d) (w 0x9416c4ca9804e 0xb62655c28f1636 0x32b6012819f1692 0x22657cb730e41)) (q (w 0x7c5d54cb1810a 0x32ce15c86169757 0x206a65ac5651785 0x2b146154cb78bb6) (w 0x32e627284789857 0x2fec5ed8b7f0c81 0x2dfe2738c8c8c83 0x181a65dc63d0cbd))))))))) (q (q (q (q (q (q (q (q (w 0x8462f41418282 0x32f61d9866298bf 0x32fe14782810c85 0x1f1a660c34d1639) (w 0x1f82661c23b0102 0x13ac40f4cc581de 0x241468328998f 0x332e1dd84ea9993)) (q (w 0x2dba666c0f105b1 0x19b2667c67f0f5a 0x1eac55cc4dd1572 0x334647f88d70e8e) (w 0x1f0640f87c11709 0x2372669c37f1035 0x99c3354cd5897e 0x16ac34086210ace))) (q (q (w 0x335e13a82c684cf 0xca2543c2ff150d 0x2da43a84cd9869a 0x17c0318a0c96d3) (w 0x3376185865e99b7 0x20e266fc1e71751 0x1972670c863032a 0x1d9c2bc465d8c66)) (q (w 0x339629d888099c7 0x65461089f90589 0x1d9a4fcc2750a76 0x6d42bc83e9090a) (w 0x167c3058607074a 0x27e411685510aaa 0x23ac4a7853b03b6 0x1bd44e586f913e6)))) (q (q (q (w 0x1bd60ca8275058a 0x1aa237cc65916b5 0x134446e47678d12 0x5c44987f50d12) (w 0x339e34488de93f3 0x206a674c1210ff5 0x27743674ceb8a42 0x211c0ca889e93bb)) (q (w 0x33be1d788b699db 0x19f2678c3ad116d 0x11c3924cf38d02 0x2052392c231045a) (w 0x23d460c4cf5832a 0x187c51b48f58492 0x1d7c32989130aa2 0x328a51bc8cb126e))) (q (q (w 0x9241b44cf783da 0x33ee13982ca99f3 0xc18382ff01e9 0x11644d94cfd800e) (w 0x18b437887989367 0x98a316c2a304fa 0x1a2c45646f1838a 0x16ac6104cff8d1e)) (q (w 0x2ad61758ab49a03 0x7e2681c28f0c31 0x2862682c9c30b46 0x1c1426f4a19830e) (w 0x87c10c809a89bf 0x2ab61a08aac8e0b 0x1e62588c4251621 0x11c0f24d0796e6))))) (q (q (q (q (w 0x342e3d784789a13 0x96612a82590311 0x34261168d090461 0x622531c4cd14c5) (w 0x3ac16e41ad835a 0x30d2687c1a71a1b 0x18ac5f54d118bfa 0x6e42bb4beb8c42)) (q (w 0x8bc00781988aef 0xb943514199845a 0x4a40044d1385da 0x17bc325866a9a2b) (w 0x346603381589a2f 0x66268dc1290651 0x6220ccc69b0dae 0x16da36bc2fd0602))) (q (q (w 0x27cc2cd4d1d85ee 0x2e365c686ce9a3f 0x10fa690c4390a6d 0x2f0a691c5370a02) (w 0x2aac23c4d2584a6 0x1d0455c4d278c3a 0x62c11d4ab992c6 0x34ae21f85369a53)) (q (w 0x1c82696c425195d 0x12143184d2f898e 0x2c5e30f8b168c63 0x34c600b84f11275) (w 0x15e2699c6710cb5 0x34d62a88555074a 0x34de176818d0589 0x14aa69cc5ab0bdd)))) (q (q (q (w 0x76c4fe4d3b899a 0x181c318860a93fb 0x1b443cc853d0c63 0x2eea29ec69b0d46) (w 0x74c11645438a86 0xa5606082949a7b 0x34fe2ea85490ac5 0xc5a1f7c44107dd)) (q (w 0x2ac2b74d4183b6 0x26a18dc31b062e 0xacc608456f80de 0xad433c4d438cbe) (w 0x14ec3054d458572 0x352607380089a8f 0x18ba31dc2850c75 0x121e3298657090e))) (q (q (w 0x16ea317cad70b75 0xeec2094ad787d2 0x9e43cc86309a97 0x1fa6a6c9050d46) (w 0x198a03fc6990d5e 0x167a357c3050afa 0x353e29d8a670eda 0x354635187691a69)) (q (w 0x354e15782b505ad 0x19aa6aac2491615 0xf0c4fb4a239446 0x355e17e8c4693ef) (w 0x207a4f2c24713c9 0x7c45804d598e3e 0xcbc107835a9603 0x93c1b54d5b8652)))))) (q (q (q (q (q (w 0x1c241a4424f85ce 0x1c261bf87068693 0x2afa6aec0390225 0x184c5524abf8c3e) (w 0x161c3314d5f8c22 0x1f3420f87d69ac3 0x124465f47cd97d2 0x292e525865e8faf)) (q (w 0x81e4ea82070fc5 0x1eda06fc0df0fc1 0xc1c32f4be98492 0x18cc5584d638c7e) (w 0x359e12488269acb 0x17ca6b4c6331699 0x6544ae4d6b91ee 0x35b60758d4892bb))) (q (q (w 0x35be0ca837f11d9 0x1f2a3d4c7a9064d 0x91c6b8c7db05d6 0x2b0a6b9c36906ce) (w 0x92453f4d7585d6 0x35de656800894ff 0x144e53f8513164d 0x2e0e20f8b83164d)) (q (w 0x35e64068347115d 0x35ee593892f11f9 0x1a8a6bec71d1745 0x35d44154d7f867e) (w 0xb843314d75902e 0x360e31988289b03 0x24d60ca89351781 0x20a25e0c26914e5)))) (q (q (q (w 0xb8416e4d8591ce 0x361e118836b0316 0x15ba6c4c57b0cc5 0x7ac195456f84ba) (w 0x21c0d383969b17 0x25a1cbc02d01d6 0x1409c4d8d80de 0x23f46bc4d8f8006)) (q (w 0x2d2466c4d9186ce 0xd1c45a4d938312 0x1409d4d959022 0x10ec2b7413b8006) (w 0x366619882209b2f 0x366e1ba85810cc5 0xb726cec0d10219 0x275c4534d9f8382))) (q (q (w 0x2d0e1808b4293af 0x36862df835517ed 0x368e34582491569 0x25a68dc28d1a35) (w 0x1a3c5f44da580ce 0x32fe65f865e97d3 0x1fa6d3c27514e5 0x49a6d4c0e301c2)) (q (w 0x1f12093c6990d7a 0x20a235ec16702de 0x2af42a24dab851e 0x36b60ca8822957b) (w 0x106c69d4daf858a 0x29605281268837 0x34ee18386370cbd 0x195a62cc19518b1))))) (q (q (q (q (w 0x36c634882eb097e 0x219a54cca990cc5 0xfba6d9c8650b56 0x34c0884db589ee) (w 0x2f460b38bd09b6f 0x182a6dcc1671001 0x2f426ddc27508b2 0xec6d24bd18d22)) (q (w 0x1dee0e0877a9b7b 0x226dfcaab1051 0x370e04a8dc180ce 0x185430b80c11239) (w 0x496092869e923b 0x4926cfcd9f0229 0x1d420941258246 0x129405486969b8b))) (q (q (w 0x65462b46978952 0x6544f088189b8f 0x228c64888a69b93 0xaf430b4dcb9132) (w 0x242648488249b9b 0x373e42b81db1145 0x2bd60778af518f1 0x1f826e8c41f104d)) (q (w 0x5843fd4dd382da 0xdfc44d41618fc2 0x1f9c268886a9bab 0x375e26888588fcf) (w 0x22d25c5c2ff1715 0x1f926ecc7f909a2 0x107c4614dd79bae 0x1494296852f0fce)))) (q (q (q (w 0x1f1c0b587e08fcf 0x376e6a98c3482d7 0x36ce4368db30cdd 0x3560ac849301a9) (w 0x28e24edc9db1049 0xfcc0324ddd803e 0x12de2b084b69bbf 0x158643484210fb1)) (q (w 0x22b44578a511155 0xe4e1c984b48fb3 0x159c4dcc8d71371 0x378e15982989bc3) (w 0x2f0a6f2c46f1051 0x279a47bc24b11ee 0xa40d449e78ace 0x35ae2b38d6a9bcf))) (q (q (w 0x316e5418c5b1869 0x22ac4518c870239 0x2fc62d58bf09bd3 0x1eea6f5c90513b9) (w 0x130443b47bb8b56 0x13044264ded8fe6 0xfe4382484d8fca 0x21aa1fcc5c50b86)) (q (w 0x31322e2c7db00f2 0x1484203470587e6 0x31363478d24880f 0x2da263bc0b918ed) (w 0x1a3c47e4b698502 0x2c463408b1091fb 0x305a531c51d14c5 0x1a2420d4c178d0e))))))) (q (q (q (q (q (q (w 0x279e34389e68837 0x348a5ecc18717b1 0x1a3c47a4d2582e6 0x37be341848091eb) (w 0x35ba6bdc6911af5 0x2dfc19545238a46 0x32060c28c8096ff 0x2372133c53b04cd)) (q (w 0x1a3c5874d6f8d06 0x298e3448a62961f 0x19b220dc51d0835 0x14841b6451d8d06) (w 0x14863468b8286db 0x279253fc68f14fd 0x1a2c55a49e58d16 0x29ee3408a7a956b))) (q (q (w 0x144a28cc5191bdd 0x37a444d45138d1e 0x2bdc1f04b83915a 0x37be60b88849bd3) (w 0x7e26f8c62311d1 0x16ac4474df3841a 0x37de2b285fa9beb 0x16cc229826f0ad9)) (q (w 0x308459b86070b62 0x19f44f986210a76 0x1f822b6c7bd134e 0x334c41145b1898a) (w 0x1a5634a8ade99a7 0x37e659985d707bd 0x37ee4dc8a5118c5 0x22026fec1211769)))) (q (q (q (w 0x20526ffc8090242 0x233c4694e018bba 0xa3400448cf982e 0x26e46fd88b09c07) (w 0x20b431088289bf7 0x381e41188ef1c0b 0x1f6235ec6bd1041 0x12fc43e47d99bf6)) (q (w 0x40c3284dfb912e 0x1acc46580910ca6 0x108c5e187890f02 0xddc3a540918ace) (w 0x1ace29d88a88207 0x201a3a5c18f11d1 0x2aec5c947df8fbe 0x2aee37f873f0632))) (q (q (w 0x38265fe8cf10a6d 0x2bae0778aeb05b9 0x20943fd8dfd103d 0x28c421f4dfd9032) (w 0x2bc657883749463 0x2222579c46f15e5 0x206a6f7c8811bde 0x208c3f087c70122)) (q (w 0x2efc50288271056 0x1fec0ae87c68123 0x12fc448415d8fc2 0x20aa705c8ad10ee) (w 0x18946f845b18b62 0xddc0c5898e9be3 0x182c50b85549c1b 0x12cc25a844f06ee))))) (q (q (q (q (w 0x2c9c4a0836c942f 0x33a440f49418242 0x241468ccc9c1f 0x384629d8a16999b) (w 0x1e743fa85671651 0x134445e8dd91186 0x25ba3ecc7d911ae 0x7040d4496f81e2)) (q (w 0x2ca6124822c8383 0x1fbc3fa862111a5 0xbe43ce87f30ff2 0x1e12709c7d911ae) (w 0x31f46278b1b046e 0x1e1614789c3145e 0x29842a28b69189d 0x1bdc51c4b69851e))) (q (q (w 0xf5c2f04e15851e 0x1fdc46e4e1787b6 0x384a70ccdd30a4a 0xf445e74e138a4a) (w 0x4d470b81f51666 0x3c43b04bcf8a8e 0xa9468e4e17851a 0x18845f487d90eae)) (q (w 0x376446188bf0fea 0x384c26884c7099a 0x304a3fac525102a 0x230c3f888bf8b56) (w 0x1eac32684d11bb2 0x149446b87d91c26 0x17646e987f48fb3 0x356441647d98fb2)))) (q (q (q (w 0x23140048b69026a 0x38643ec8dd316ee 0x1fd66e988dc8fb3 0x1c34462c7ab161d) (w 0x3764461833911ae 0x1f643fa84cd1bae 0x1bcc59d47d98a4a 0x209a379c0e71336)) (q (w 0x2c643b047f59c0e 0x17ba461c0ef0966 0x109432782f718aa 0x2fa448688fd054a) (w 0x133426382491633 0x235c3be870d102a 0x333c55687209827 0x22c463185730b6a))) (q (q (w 0x14a412485f30be2 0x205426684c71826 0x382a609c8d70efa 0x304c64388ab1186) (w 0x1f642928a671396 0x32bc60b48c38fea 0x18845f88b11113a 0x304e26684c70c92)) (q (w 0x159c3abc5ab0ead 0x2292631c87310ea 0x372a3abc8b10eae 0x9a463c82e115be) (w 0x12cc22787570c12 0x2e6c6098c6301de 0x1e743be870d097e 0x299c4e588d70f56)))))) (q (q (q (q (q (w 0x22a40778e108eaf 0x1d5c45088b31bf6 0x299c4e585250bb2 0x304a3abc7bd0ebe) (w 0xa942db4c138c56 0x19a456e866d1b96 0x13342638c130f76 0x235c3d5879d0efa)) (q (w 0x1d5c2ec8529105a 0x228c2278b388eaf 0x382c2ec80ef0966 0x1d5c44d8c871156) (w 0x1f6429287f51186 0x1fec0968b688eaf 0x30f23fac1670012 0x385437987f519aa))) (q (q (w 0x1e163ec87570f0a 0x235c3be870d1631 0x230e12484cd098e 0xaee06c80ef0575) (w 0x2b7616f80c11645 0x305c2f984271721 0x235c3be856711de 0xd8c6f082f7105a)) (q (w 0x209c46e88231bc2 0x2ce66b588229633 0x205446182490a52 0x2dcc59248c39632) (w 0x2c440c5872105ba 0x2c465cd8567131e 0x214c44c8339140d 0x2c442948bde964b)))) (q (q (q (w 0x1eac3af8b250ace 0x235c3de870d0efa 0x12d41bb84cd098e 0x2c4625f881d01de) (w 0x177c436841f080d 0x22a444588ff0e62 0xddc46185d91622 0x3bc259846f096a)) (q (w 0x1d5c58c84bf103a 0x1d2a436c7d90f0a 0x154c385820907d2 0x1924326862b0cde) (w 0x146438687ab0ebe 0x205452b88d70f7a 0xce444d84cd098e 0x16442a7474b90ae))) (q (q (w 0x1eac3af86490cde 0x295c46b87bd0a32 0xce43a585d91146 0x22bc44d8857110a) (w 0x113c237837710da 0x207407784b3096a 0x1e143ab8b19097e 0x1bdc59d46498fb2)) (q (w 0x151433a87508def 0x364a3a5ca610652 0x223abc32b06a2 0x1e161a98b011a36) (w 0x6240cd8be71635 0xcbc1a6835100b2 0x1f6614781f11946 0x35723a5c28f0e95))))) (q (q (q (q (w 0x7ac6c9486d8602 0xe244b047578eae 0x20a43e0881c9187 0xc0401e8af48f83) (w 0x5fa01ec75713e2 0x5fe1808d9f10da 0xda2436c12d0ff5 0x1c5c47e48f191e2)) (q (w 0xbdc1798c5492c3 0x243447e8c19084a 0x235c5f4870d0efa 0x237426384cd0492) (w 0x2c6601d8ad49623 0x2c444114b25812e 0x10d456a4b11902a 0x2c960338083164a))) (q (q (w 0x2c9440d841f1671 0x59c6e98b210ff6 0x56c40a85250492 0x432592c6491622) (w 0x2c6459dc0cd02e6 0x2c843fd80e716e7 0x26e417080091ba6 0x35ac29485670a4a)) (q (w 0x92458881671046 0x2c4640a8649164a 0x2c9653281c10131 0x330a588cb11104d) (w 0x2c9c42e4bdf85a6 0xb8461b82dc9827 0x94c3868bdf06ce 0x7c43db88d7047a)))) (q (q (q (w 0xcbc198834d06a2 0x121a5efc1f10656 0xd9c1b582ab1a0e 0xb742fe82e10ca6) (w 0x159c4c7818b1646 0x12d41bb8823186f 0x12fc268881d198a 0x1e74386800711ba)) (q (w 0x19943de875f11ae 0x2f7e588864917be 0x1c343ce875f186d 0x304a61bc8d70f7a) (w 0x2ee44414c138bbe 0x62c26e85d91472 0x113c1bb898f1512 0x31ec60984b3096a))) (q (q (w 0x1d7c46e84bf09a2 0x23fc3de874d0e8e 0x177c4314bb991ae 0x4d45dc8767083e) (w 0xddc61b4bb98232 0x134440e8c7b096a 0x2ee441188dd097e 0x1c58886490cca)) (q (w 0x11a430c4bb997be 0x6241708c7497bf 0x3364198835106ce 0x1fa41468cc91a92) (w 0xb846664c138012 0x304c664833106ce 0x1c3446e84bf09a2 0x383456e4c1391ae)))))))) (q (q (q (q (q (q (q (w 0x3c45bb8c3b096a 0x237425f881d0012 0x56261bc7bd0ebe 0x30dc4114c3d82e6) (w 0x2ee458886491826 0x2dc61d88dc9827 0x304c5dc8009017e 0x1e163c28bcc9773)) (q (w 0xac40ad8d191799 0x1f02609c299055e 0x36427e87c1897e 0x14945908c1305b2) (w 0x14aa61bc81d179a 0xdf424282a9084a 0x159c06c82bb094e 0x2ac2154c5fd097e))) (q (q (w 0x14e427e82bb9b6e 0xaa416e818b0aa2 0x2f346e98665186e 0x235c3ce874d02b6) (w 0x1ef43af88ff0e76 0x187c6f082e10ace 0x121640e84bf11de 0x3bc0c58aed0aa5)) (q (w 0x246c1ce4c379ba6 0x17cc11e809b0bbe 0xb846f08529096a 0x12140778c3705ba) (w 0x235c3de877d0ebe 0x2046e987850ace 0x56c5908bcd00ce 0x121600488230a4a)))) (q (q (q (w 0x2dca3c2c3531991 0x207425f8de105c2 0x39c61b82dc96e7 0x2ddc56e4c559ba6) (w 0xb846f08c371876 0x1ef43af8b7318aa 0x2f342928b210ace 0x1e144118dd301ce)) (q (w 0x19242428007179a 0x2f32242cbb91622 0xaa43e04b73825a 0x1d346e9866501b2) (w 0x23fc39d88d70f3a 0xaa640e84bf11de 0xb6414c82b10221 0xac66e9800702b6))) (q (q (w 0xac416e8b8f0575 0x23bc170861f0552 0x56c40e84bf1bc2 0x1d7c2b38bcd1ba6) (w 0x29cc40c42a98f7a 0xb8463c826906be 0x34a42a942b19ba6 0x12d42f98377047a)) (q (w 0x3bc1588de10a52 0x1ef43be875f0552 0x208c6e9856711ae 0x17c5b98bcd025e) (w 0x2f32154c11900b2 0x23cc6f042b19a2a 0x2dc05f8c3b1046 0x12141548009017a))))) (q (q (q (q (w 0xaa65dc8b110c92 0x209a15dc03b012d 0x268a154c82b0552 0x2c3463f4485937e) (w 0x207c40e8829097e 0xdc462e45299046 0x17344c9464988fa 0x13443f080ef142e)) (q (w 0x1ef446e875f134e 0x1f0641488230552 0x2237bc28d0ded 0x11646a348ef9c2e) (w 0x26fe66287b291e7 0xaa2324c6490965 0x335440e4a178b9a 0x206c52a88249623))) (q (q (w 0x30ec22785d116e7 0xaa458884d1198a 0x12ca5c7ca1711ba 0x1ebc30e4bb98f5e) (w 0x2e3c40f47af8522 0x2d160038b44971f 0x2e646644c3780c6 0x332461b832a9733)) (q (w 0x31b4198866c986f 0x12fc2928dfb186e 0x23743e088d70f56 0x173443a4c55971e) (w 0x2e7439a84610a76 0x269c1b3864d05e6 0x1edc46b87bd0e1a 0x30dc43988790662)))) (q (q (q (w 0x118626384bf09aa 0x14ec3f880ef02fd 0x9a405a8b490c16 0x1fc205ac32917b2) (w 0x182429d826918f2 0xd9c170864d166e 0x235c38680b50662 0x2bd205ac7bd134e)) (q (w 0x1d5c4f883010076 0x13f429289f90ac2 0x2d401e88bc82ff 0x122c27e86a902fe) (w 0x134429284eb089e 0x17ea01ec5d10b9a 0x19dc3548c33082a 0xcc43db823d09c6))) (q (q (w 0x174401e80630656 0x237440a846111de 0x174c1548c55171e 0x25bc4df403d8552) (w 0x13446628c3a816b 0x20720bfc4bf103a 0x237425f84d1016a 0xaa42e98b8f007a)) (q (w 0x2d65b48008807b 0x20742378cc50965 0xf446e84bf09a2 0x5fc46e403d971e) (w 0x11843e0847e88c3 0x15862e8864888c3 0x118405b80bf1871 0x118646e84bf007a)))))) (q (q (q (q (q (w 0x1d8233bc03d1222 0x174c3d947c18ba6 0x174c63d87b290e7 0x12fc268881d12de) (w 0x118433b82a911ba 0x19de05e8c9488c3 0x23746eb8bd10fbd 0x33c42fd80ef047a)) (q (w 0x27c433884b319de 0x293c004812f15e6 0x1494588846f192e 0x15145c786770552) (w 0xf650b803d08c2 0x1186412836d1035 0x1462294c5290551 0x20b440c89c90672))) (q (q (w 0x15823efc81f1052 0x43a2b0cdd301de 0x1f7c06680ef1632 0x2f3429485611c2e) (w 0xaa42928dd31642 0xac2294c03d02b6 0x1fd2158cbcd025a 0x374c14786f31252)) (q (w 0xdfc63f4561979a 0xcd41998dea8fbf 0xc744fe812306c2 0x209469381db04d2) (w 0x20642e6881f0a8a 0x2952091c0431046 0x12cc40d87f5889e 0x173440f88250ba2)))) (q (q (q (w 0xaa4004812301de 0x21e601e81239ba6 0x21e414880e70f81 0xaa440a8dd30ac2) (w 0x48a2b0c529007a 0x432091c03d0562 0x2cc54f82db0382 0x205409180bd016e)) (q (w 0x56c29485611ba6 0x7ac65040b3807a 0x1d841408b430312 0x333c41640bd81de) (w 0x20a461b833106a6 0x14945908009017a 0x2f65e6815b1ba6 0x15541b185ff0ca9))) (q (q (w 0x1a5c00681970462 0x12fc3ef84a9094a 0x3bc3b0410d8086 0x1d7c374810d103a) (w 0x1ef4367879d0e72 0x2f4609882911ae 0x2c8415482bf0012 0x208c6e980ff0a4a)) (q (w 0x2f601e80b3102a 0x10ca086c6f31ba5 0x272441686510ada 0x206440a88d70f3a) (w 0x25bc40e4123897e 0x43441484fd0246 0x208c5e682a9017a 0x2a5a05ec03d0166))))) (q (q (q (q (w 0x13ac27e83db0a8a 0x12fc3ef8c22821b 0x434227846f103a 0x4364118bcd09ee) (w 0x11d414880e7160d 0xaa405e810d0012 0xf40598bcd1ba6 0xf40598bcd0256)) (q (w 0x30ba01ec2a90ba6 0x176c4a940b384d2 0x4da086c399017b 0x284a091c01709e6) (w 0xb7c55584e9085a 0x5c2eb85450c3a 0x10b4209412b821a 0x2aac274801f004e))) (q (q (w 0x15141478a4f0256 0x48c4a980170bae 0x288c03b412b821a 0xda4387871312c6) (w 0x92433d83470b56 0x2094413899300ef 0x1da09bc8230ff6 0x280400b40778a76)) (q (w 0x65c0ad8136832f 0x17440958d31105a 0x254c2ef85d7102a 0x43608681230262) (w 0x43407984e50965 0x2f4a091c93b021b 0x12d4014813b1472 0x43409180f30966)))) (q (q (q (w 0x1bfc1348d40821b 0xda40c5870d05be 0x48e0ed867b11e2 0xf2c15083eb0285) (w 0x1c9c6a0859d04fa 0x1b0c355899f0dde 0x1ed43d5869f0d32 0x16ac503811b023e)) (q (w 0x209c19e8bb503b6 0x65c0ad87fb1032 0x17f427884f3105a 0xffc26a80170016) (w 0x13cc09b411b92a6 0x65c416815b023f 0x209408d812b9a62 0x205415f85d70ba2))) (q (q (w 0x46e00b89530bbe 0x19ec68085ab0ed5 0x254c2ed811a8277 0x20b408f88148237) (w 0x5c4a9819702b6 0x20543e1812a823f 0x176c2ef85d70ba2 0x5c001811b12a6)) (q (w 0xe3c508410d821a 0x46e25984b508ce 0x43600b810d01e6 0x33ac40f412b9276) (w 0x3cc25a83950287 0x1f82086c10d0256 0x5c0ad8175119a 0x254c12481970257))))))) (q (q (q (q (q (q (w 0x233407587e08383 0x98a091c2490246 0x28b404e8097042e 0x1f1c3f0827d805a) (w 0x48c0ad816302be 0x20942a28a47085a 0x5c3fd83370bae 0x206440a810d1056)) (q (w 0x208c4a985d1104e 0x20ac41181c1103a 0x254c2e88827021a 0x254c2ed8815103a) (w 0x99c278882c8247 0x20a4086882b002e 0x4ac4a541c1866e 0x70409d87fb105a))) (q (q (w 0x174441382490ace 0x254c00b88230a76 0x2094414810d1056 0x206409185d70bb6) (w 0x48e40a8953103a 0xcdc095c4f30ff5 0x20940ed80170e02 0x174450288190bae)) (q (w 0x21c00f82df04d2 0x205409180750042 0x48e4a985df12a6 0x4ee24c849d0d7d) (w 0xc52784e50f85 0x4ec46741238246 0x34c441689c90b56 0x9242b388291326)))) (q (q (q (w 0x43441588271046 0x20544a985d1104a 0x4362a28123103a 0x432091cc7d1955) (w 0x175c4a985db0bbe 0x3cc5ca410d92a6 0x99e27880168383 0x434079811b002d)) (q (w 0x46e01484b4821b 0x50c0e0810d1275 0x175c0a1410d821a 0xb6e2e881428543) (w 0xcdc3c78921062d 0x1f1c40c87fb03b6 0x19ec0ba8179140a 0xb5c1348197002e))) (q (q (w 0x65e08680f71636 0xb3c084894b122d 0x13c46274395860a 0x6140e180170cc6) (w 0xe540cb81a905a6 0x43400b87af01ee 0x151441285df102a 0x70e62987fe832f)) (q (w 0xcf436a89df062d 0x20643fd85ab03b6 0x13c4279882d104e 0x205470a876104d2) (w 0x177c08680170cf6 0xcba0cbc197104a 0x65c4a9439583e2 0xdd20cbc9530bae))))) (q (q (q (q (w 0x13bc2768af31882 0x187425982cf09e2 0x26b224cc46f002e 0x56c0e1c1c31316) (w 0x5c6208e0905c2 0x12742ec8a80893b 0x4bc35c86190c3e 0x13b41ba882d141a)) (q (w 0x2ddc00483db09e2 0x12642a284ef021a 0x12760cb846f002e 0x46440c898b0631) (w 0x1aac00b84f1141a 0x19844158a890ec6 0x1274134860f059e 0x4bc35c83770a72))) (q (q (w 0x209c4118cef141a 0x241ed84ed06ea 0x12cc45b810d16ee 0x5c24c854509de) (w 0x2620cbc19708de 0x286418786f10392 0x15c0bd8b2505ae 0x20c0bd449d80ba)) (q (w 0x141c24e85298826 0x5c4b8863b1296 0x3c4004814301de 0x127608681971276) (w 0x6242b0c5871681 0x5440bb82650442 0x15c50d85c30a2a 0x1422b6c3f300c6)))) (q (q (q (w 0x5445cf85c30ac2 0x104c041817b0a0a 0x2a0459e85370ada 0x2aac256842d093a) (w 0x3bc00b86170c3a 0x24ec07880090286 0x1462a2810d032e 0x132c24ec3ed0855)) (q (w 0x23c55b88f515a2 0x56c0bd82f90492 0x1f844a683a11296 0x239c41585670a0e) (w 0x177c0288815059e 0x3bc292867b0bae 0x209c0a183ff1046 0x132e00b81971276))) (q (q (w 0x20b22b0c63917bd 0xa842a2456d9bfa 0xbe45ff88f48bff 0xb3c308865f1056) (w 0x14dc40a805102b6 0x1f8441388230bbe 0x175c265882d01de 0x50c00b8a45085a)) (q (w 0x2052028c1971276 0x2e7c2ef856d8ada 0x14452784af0712 0x209c0a180170bae) (w 0x17fc0cb893b0996 0x18d43534051832e 0x17fe4a680168997 0x4342ef8e150ad9)))))) (q (q (q (q (q (w 0x282c2ff8827173e 0x65c49d8051002e 0x11a425940518bae 0x1872307c42d0adb) (w 0x2fea30cc29108e6 0x1440a1435786ae 0x16ac47a4051832e 0x12843dc8968832f)) (q (w 0x4ec46988e30f3a 0x159c41489931392 0xa344e8413b9056 0x47c09d88248943) (w 0x209c4118d31103a 0x254c028893b0bbe 0x2208fc9530bae 0x4ee08f896f021a))) (q (q (w 0x2ee2328c15b11e9 0x47c0a180f10bbe 0x4ee086813b0012 0x1ee45448ae312d1) (w 0x1a5e29d87ab1176 0xdd429b83890a51 0x3bc09d8017085a 0x1a5c56f4529823e)) (q (w 0x4ec1eb85288d2f 0x5c27984ed09de 0x14a450583748a53 0x47c00b84ef09da) (w 0x1a662338a7c8a53 0x25a234bc6210d2d 0x1afe33d86690f16 0x62403481e900c9)))) (q (q (q (w 0x197c0bd8cfd0102 0x3bc2f086bf0c3e 0x14dc2278bd309c6 0x2cd461989ed0b0e) (w 0xdd427985ab07aa 0x5c276813b09de 0x14441486971056 0x209c133882d104a)) (q (w 0x1a6294811f1046 0x56c0e1c2f90385 0x1f8400b84f30a6e 0x1c5e787b301de) (w 0x20ac310810d0bb2 0x99c41680511052 0x7a608f813b00d2 0x7a421f815d0121))) (q (q (w 0x20a433d882b0c42 0x5c27984ed105a 0x1ecc07785d7102a 0x4ec2ec8007179e) (w 0x434034805104ce 0x19ec5464091823e 0x7bc131809882bb 0x258202ac05500b6)) (q (w 0x17bc62d878905c2 0x2ccc2e585a9030e 0x56c0bd824900aa 0x15942c383b70a6e) (w 0x3bc04883d5166a 0x176440a8bcf0f66 0x13bc27684f306ea 0x1a41ed882704ce))))) (q (q (q (q (w 0x151c08680170cf6 0x4ec003811f00a2 0x50c5b6894c80ab 0x5c028811f00aa) (w 0x1a434b882c80d3 0x209c411811f1056 0x1a641280511052 0x1a435385ff0821)) (q (w 0x15408f814316da 0x1540a185d700a2 0x198a02ac5d100a3 0x1544a9406985a2) (w 0x3bc0e187e08123 0x56c086896f10e6 0x1264414882d0c42 0x2440a1805117e6))) (q (q (w 0x24ac08e411f80aa 0xcbc19582690662 0x2bac0bd413b8cf6 0x16142fd825f04c2) (w 0xcc419482810312 0x25a43dc87ab16de 0x7ac27585c9089e 0x47c09a813b00c6)) (q (w 0x14dc595882b0c42 0x13b4279882d06ea 0x126441484f109de 0x17342e98bf3104a) (w 0x24411801700a2 0x154048814312de 0xebc1ce410d821a 0x50c34c843c823f)))) (q (q (q (w 0x434221809100aa 0x176c028c01700a2 0x2062048c95300ab 0xbe447e410d9316) (w 0x1f8456f87b50e2e 0x12d445b80ef1052 0x1440ad8375071a 0x13bc41288270122)) (q (w 0x5c278882d09da 0x70e19c88188277 0x175429b813b1029 0x20ac00b80510bba) (w 0x15f445b83d48277 0x13bc2768375071a 0x14400b813b09e2 0x24602a81430122))) (q (q (w 0x24409dc5cf00a1 0x92c34a8c088123 0x1774414882b102a 0xdd43e38cf1166a) (w 0x13bc276882d087e 0x254c0a1882709e2 0x24420a8051002e 0x205c028c0550276)) (q (w 0x15940c5856280ab 0x4ee0f988148123 0x2d120f4c2eb00a9 0x4dc40a41ef87ae) (w 0x7ce12987c6826f 0x1942125c1951759 0x2072130c82703d2 0x17444a940df81be)))))))))) (q (q (q (q (w 0x255438688fc84cf 0x176c35342d18592 0x16ac35f88228933 0x209c227861f0afa) (w 0x2cac620865f0cc6 0x20b441481e91056 0x244329452985c2 0x1ec437d88cb0592)) (q (w 0x12d456f80d90f6a 0x19ec2e7838d104e 0x20b4310882500aa 0x1ac2e98cf48123) (w 0x12cc25780d906ee 0xdaa2c2c82300aa 0x194c2b285fb047a 0x1ee42d487170f3a))) (q (q (w 0x113c4b486bf0f26 0x19ec34b88270b0a 0x20b4310853702b6 0x208c29d801709e2) (w 0xdd42788091104a 0x161600b84ef09da 0x206413a89ab19ad 0x197c0848a1517de)) (q (w 0x36429d86bf0c3e 0x208c227847109ca 0x15f461989ed0b56 0x20ac5958a1d104e) (w 0x20a402885370b0a 0x14a42a4882d00aa 0x13bc2768375104a 0x208a294c01709e2)))) (q (q (q (w 0x278c16545858d2e 0x205440c819504ea 0x208c06c85d90652 0x190c2be89ed0566) (w 0x113c272861f167e 0x20ac620865f0cc6 0x15441484f103d2 0x5c27684ef06ea)) (q (w 0x263a2e4c2e10a52 0x40e0ca82c90206 0x1bec45d85d9102a 0x159c32987a50f3a) (w 0x175441185cd104e 0x172429480550cf6 0x5c278882d0c42 0x65416845cb9052))) (q (q (w 0x208c06c85d9102a 0x2874413857d13da 0x56c2e5882b1656 0xdd427880550a6e) (w 0x14a400b84ed09de 0x1a5c42045298b92 0x210c4248845107e 0x17442ed85d705d6)) (w 0x14a400b84f100a2 0xb93 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,1835103),(12,70427603630808318149271692),(23,62870636635062723996123271),(30,614087779472288341232139903070),(31,896308694488260742),(40,1499231),(42,778294),(52,1121523862846365847),(53,31133455732197912253612054),(59,41374756954766328141042719424040402973),(63,2877773149089082458118),(69,783720353071489158),(72,41875428523068714879008281355778515000),(81,139104395862189),(82,2139948428184824922118),(87,616564261504849560192244039702),(88,64079857652130375701569672),(89,133605830058035),(90,5111781311830436381587432015020166),(94,15503900767),(98,139104932995244),(99,181972664418344),(100,134155586912370),(101,47189399185387287729603570768208437274),(103,64383048328715367900954771),(106,465519862336850895076083253388),(111,117657945169943),(124,117659959230615),(125,13577312604388663763017),(128,4612122919274195320861),(129,7261870225915882372859095769604143),(134,138550948626493),(141,118208708395143),(142,13651113095330943262770),(143,1049465170840576134),(145,76171477315281164759916679),(146,1824007880823758854),(147,2139948428184489377798),(149,15101288476),(155,41377130306211539752089563756189442080),(157,129205167022126),(159,119853948723275),(160,111834567592453638510764082),(161,14631419999),(170,12684796050),(174,37783212016548400826409008),(176,85772108308513),(178,74962293209714411527602344),(181,83572548182049),(191,945856535182712921),(192,222104838832168),(200,13208413748962376736809),(203,309521583996834513704410538016),(204,6125540256393235927987932551790632),(213,55012618834602977764950150),(214,12081004585),(221,896344759033901351275193958474),(224,118211393020039),(225,12483272765),(229,16712106153),(239,13355924648406880313355),(240,17531343052985563827470346),(241,32038452888361113923944458),(244,8120950841),(247,8929210537655454359691),(249,9664602161),(259,136351656902713),(293,113806366138407),(295,11806492698165737947153),(300,98967926202513),(304,72541489573464420410712111),(306,131953275027600),(307,16174989407),(318,4868293343247520054908696761843847),(321,828762948898177171),(330,950361788171845811),(336,15772368991),(339,1058448728716075162),(340,614090803521052000414520320094),(344,842258351462817825),(349,62871558931738411075223692),(353,1378133375638200343),(360,34154220687173350234259478),(365,16175022175),(381,36269877760486248263516184),(397,6368958884011645846577117779017768),(398,4722789853673566847002),(420,37478951172067865624117276),(427,626471413208890011438665793692),(438,1558304301049831450),(444,297137346941367964621597106216),(448,103375480398456633684475911),(457,127008023109782),(458,842270998598467723),(459,8523328107792261324935),(460,127008022913159),(478,27506161805062804009533446),(482,1441220603993653277),(488,1058470171944525994),(490,138555177189608),(496,8634062630277010899082),(503,132505379938449),(508,76171182140358783877128334),(515,12322906976431257542726),(519,1135011021960085660),(520,76171514217785311083937992),(525,1585333595798102089),(533,29017319088589939268976656),(534,123709286916303),(535,1103514961828012178),(537,1974378),(542,132506252378321),(543,123709286916241),(548,1085491219280551951),(549,1067481219825541326),(550,1080981022584717456),(560,1558374127755812890),(561,12765628835850292445263),(576,576529479565557820),(578,4722789852024097996817),(579,7627107077052457967525339045756980),(580,1013422628314521654),(588,1121530463741665480),(590,32946770737707701399781392),(592,626468388938756412872705859722),(603,8523418197380820164758),(613,9187573055373639852232),(623,28413114401664562478006298),(636,124258908258418),(648,138553499271324),(649,4169450602749730611232),(652,563013731606028348),(653,100949106403997718168330257),(654,1711436585662947388),(655,12618090910408166268998),(656,4169432588351221137440),(657,316947410622438421332469669935),(659,1135011021960126620),(660,8929210538205277438047),(665,6899906535768877908119),(670,61479310120983581885907971940762877992),(673,9335174031210683621558),(686,8597223188072423153814),(688,1139544310817661106),(694,133605092925590),(695,72845455256526777952116878),(699,36271648864101102483046444),(703,136904701305001),(706,69521167290809354246037611),(713,38687655585709916623675414),(728,136349643120727),(731,37783101318056363772248104),(732,37480722275684918531293224),(738,9150512881256066572303),(740,73148092728977627068227641),(762,136905574195409),(763,1925198),(768,63145348290971402350547985950191345693),(775,8966131047950527881366),(780,1094498968694874259),(790,36272091640008663909163026),(791,37480832969660159670714408),(792,921139219441970303187357696050),(797,1139544311555612853),(800,626472622208523650349258932396),(804,599232500292500697545736077446),(814,1139547611231748280),(827,133605830647955),(830,28455207006),(841,213856219643910),(843,64984375035303529942966375),(845,213308745809960),(846,34456525915544702910005266),(847,222652312666118),(848,224851335921670),(849,224853617901608),(850,833265998635532440),(851,1121530463741853896),(852,576514084926259232),(853,3547451),(854,1914089222441615402),(855,1121523314298642585),(856,3514641),(857,9298212923639857995875),(858,216057524879400),(859,986403230916870298),(860,1058466323049701515),(862,123155772473377),(864,3514653),(868,3350817),(869,8966135548799832473746),(870,220455571390504),(871,28992077918),(872,3187043),(873,179773641162792),(875,101717107900569),(876,164380478373928),(877,118210990096519),(878,164378196393990),(879,1860013037537509390),(881,1914056233065988110),(882,20335034462),(883,1094498968963571890),(884,3547439),(885,3186995),(886,213310893555784),(888,1080965627274182828),(890,2434173912501107104681488659439663),(891,69520134534379144305860742),(892,76473745654669618575777965),(893,3547447),(894,73450582456316567458594962),(895,3383611),(897,1925166),(898,15705137307),(899,13208332681418425950255),(900,108202661326189092844003375),(901,1441220604195176496),(907,3547457),(908,218258695880776),(909,3099395317538511470598),(910,222656742391880),(911,563003285842886688),(912,224306009833544),(913,12802463769505168965646),(914,6125438744705404038538038238920710),(917,3023183),(918,1139547610761617589),(919,3481935),(920,3514703),(921,27506272503542194532073478),(922,3187027),(923,2892119),(924,3449175),(925,3514711),(927,3383643),(928,3416411),(929,3039579),(930,60147527923586310206996494),(931,3514715),(933,76473524244175849056845963),(935,316949224343182218854134120480),(936,1099011914909311159),(937,837771247530205330),(938,9150404769024406110233),(939,9334894775043940892811),(941,3023207),(942,136904768422005),(943,3449191),(944,8486326530506415587462),(947,544988887534665760),(950,3416427),(951,8929066404873044705419),(952,3948044634570608992298),(957,126455515504777),(959,13651153631026661179442),(961,3023169),(962,76471457997153916479946886),(963,101716906573991),(966,1117021357562339383),(968,1040449725651321031),(971,1094478076094660755),(973,824256598411174023),(976,299615645461932319828600889361),(977,968390482010407111),(979,11806492700365767835677),(980,8633923006042299809964),(982,25569525854),(985,599232499111764944048062873734),(987,576512433376854048),(989,4722929496602325114974),(990,28186771550),(991,981878737481195666),(993,73450877460088965743984778),(996,95667176218673),(998,1080977169931051089),(1003,1135041808822624435),(1004,9335146978823103701131),(1011,7140022271288023457899419850752032),(1018,950329897300746319),(1019,1117015867252736089),(1048,95667175931953),(1049,41875550224941886253657236224845545486),(1053,8486484158686758821927),(1062,7896044216647773003834),(1078,102814740209692),(1112,9150675058121249792105),(1115,133605361377478),(1116,12322934001327489499206),(1117,3383655),(1119,1711436585663078507),(1120,563001633689305117),(1121,9335038907827156017351),(1122,124531165899530460566454332),(1123,136349643186265),(1124,63145347976549744055532091523858128978),(1125,3449209),(1128,3383599),(1129,13872496542763753201752),(1130,83022926962826),(1131,27717009502),(1132,3088695),(1133,4722911482202540408888),(1134,576514084926324768),(1135,4722803383716452892704),(1136,316949223900487379383126261798),(1138,131951059804241),(1139,139104933011640),(1140,3099395317540793450536),(1141,3481959),(1142,38689869460746878073749542),(1144,38687840053155602192711712),(1145,111829881547431942942285874),(1147,38689795660254835544285201),(1148,116562259992721),(1149,11142297321521979711530),(1150,1441214006924009504),(1151,28723642462),(1152,1080949679992578107),(1153,118210788794503),(1154,31131758528153741401669642),(1155,11142315338119512449038),(1156,11142887365099632590862),(1157,911162559004888571988586995760),(1158,1020099166546597750554042433568),(1159,1094477525801844870),(1161,1396182408629731366),(1162,1053958323832209555),(1163,9298276039463032791218),(1164,109962371203209),(1165,118211527385238),(1166,9003105606937009922230),(1167,139104596893867),(1169,12987070831177098764368),(1170,1139547611231568050),(1171,132506252337312),(1174,3514721),(1175,2892097),(1176,132506252288160),(1177,1835137),(1178,2089320948200596116642836349575182),(1179,3449143),(1180,3121473),(1181,14631485535),(1182,842259452384133254),(1183,102814874558598),(1184,279806791223248854758038175773),(1185,3416379),(1186,16913268865),(1187,707150362641645626),(1188,123709756678351),(1189,139103322103968),(1190,16980385992),(1191,3481903),(1192,38687840053155601924227086),(1193,14362984543),(1194,3383607),(1195,4464634531777025081376),(1196,1445686270402904086),(1197,76473561110659443088392348),(1198,38689426680315922522431502),(1199,1040432131183337622),(1201,3416445),(1202,1121529910227468455),(1203,1117015865104793657),(1205,1589841041232887840),(1206,842269349062525062),(1207,120410953146515),(1208,1139547611231699122),(1209,94018647244934),(1210,9664077871),(1211,123709084893296),(1212,2031745),(1213,1139547611097538785),(1214,1139547611097473208),(1215,1896072624640409638),(1216,139104933011688),(1217,138555109933185),(1218,16644833409),(1219,119854485659731),(1220,8929260079443331440723),(1222,1035930179346415677),(1223,13208413754460270542886),(1224,128650578813027),(1225,133056611278947),(1226,8634085096041432768608),(1227,16645005501),(1228,118211795427475),(1229,842274297670213779),(1230,3481969),(1231,3383659),(1232,94905289007684416478355482),(1233,11806492698715896414225),(1234,76473487157030168680571050),(1235,3449203),(1236,6494024117452704669832),(1239,932325396946477190),(1240,113809252556943),(1241,111829918476942290041921591),(1242,1878064824006098994),(1243,7674750867052342616200),(1244,4722911475605470642232),(1245,102816753819802),(1246,98967926169768),(1248,8633918497494601515146),(1249,1859759),(1250,1918659564040838266886),(1251,32340684347767820887670790),(1252,138555109056627),(1253,3416435),(1254,11142315338119445266446),(1255,1974318),(1257,1135030265561317532),(1258,136349642858551),(1259,9150639005139001606187),(1260,11437445227251558113302),(1261,131957099831405),(1262,4722789847626051567654),(1264,11437499272096421175334),(1266,11806461172968749006865),(1267,111225640025575111036100625),(1268,11806425144171730042905),(1269,9335174031210079281335),(1270,128107534688406),(1271,16643465271),(1272,16980336840),(1273,3481963),(1274,11585073225236054728730),(1275,109411771653779054783848495),(1277,139104060145781),(1278,38689574254271261716135983),(1279,986403780672577675),(1281,131953073455153),(1282,131951059410991),(1283,1711436585461702716),(1284,102816282927131),(1285,118211393167510),(1286,1094495120404332698),(1287,13577366650333239574576),(1289,936862535503896711),(1290,1121530460318908568),(1292,136351858401432),(1293,14161633480),(1294,1135044011537268948),(1295,15101288648),(1296,309520072913292916972581216285),(1298,124528546461867595428257840),(1299,16710967353),(1300,17833685210871661313736710),(1301,1135043461982617789),(1302,100616656593031),(1303,134156727500975),(1304,1013428127685329041),(1305,133604756594739),(1306,128107333427404),(1307,8539496120686536751460354921783334),(1308,1094477526070509718),(1309,15101173920),(1310,1094477526070542490),(1311,136905573867689),(1312,103916399558813),(1313,133605361377430),(1314,16309305557),(1316,923334690366144648),(1317,136905439551672),(1318,120410617782426),(1319,1094498968359362743),(1320,4612231017210527285304),(1321,576512435457507354),(1322,576519582283087951),(1323,563003285842837578),(1324,13356005721448725102666),(1325,102815746965565),(1326,13577312604388730871887),(1327,61057026490673648194666635),(1328,8966176068551893532811),(1329,12987052816778052313120),(1330,1035925232752582790),(1331,27918336094),(1332,824251651682672790),(1333,1558298803491651610),(1334,15200693646216236204092),(1335,8744666513181148037259),(1336,8966176068551625236614),(1337,4722789854223926706202),(1338,4722789852024635015190),(1339,14430126215),(1340,53332622901273),(1341,4612194984015461744688),(1342,1035946125889749192),(1343,13577312604388260962351),(1344,623996742240588306150480822446),(1345,8486331036855090659496),(1346,1135039063399170237),(1347,136901614297260),(1348,13208413754460270772294),(1349,824256049930616982),(1351,136905574195431),(1352,1080992019110232231),(1353,1711502557166149692),(1354,896342341883292443312474710090),(1355,9298276039463033012434),(1356,13208990254245236981830),(1357,100949475365906288218857546),(1358,127008023134415),(1360,599232499111764944048062873743),(1361,101167352135815),(1362,9187577560622870315190),(1363,168776242905094),(1364,1950089428668399638),(1365,133605831123122),(1366,224858516987944),(1367,23287824478),(1368,9003105606939157643476),(1369,195164521971718),(1370,544987235649716256),(1371,36574175471422334782791712),(1372,8458366497383761163935109255495706),(1373,8377239354493023089999500712058906),(1374,8634098644228005576842),(1375,1878135743378858044),(1376,1950129011422593056),(1377,576512433376919584),(1378,968374537145409671),(1379,33853797224871843798024232),(1380,118211594117258),(1381,4612194984016132948048),(1382,111225787599529900205940815),(1383,16711614581),(1384,38689795660247137419395104),(1385,103366642786331),(1386,16980181149),(1387,13429788193594314154028),(1388,132503232192657),(1389,1878071421747232876),(1390,8929174493463661822102),(1391,14020088512500852465771),(1392,14430027859),(1394,1089990971021230278),(1395,1139544311555875029),(1396,118210789040281),(1398,14429634631),(1399,198465338834984),(1400,1040449725651370188),(1402,64987585052536518210691208),(1403,133055269986450),(1404,1089975025887764626),(1405,8929066404872709161106),(1406,1396214294534086678),(1407,1855553418979311648),(1408,846779546028187787),(1409,1058449279075721355),(1410,118207768879242),(1412,11806479223655571611689),(1413,563001634427633696),(1414,38689869442725882091987023),(1415,114859759342613427168804924),(1417,1089990971021205705),(1418,1089998118048161993),(1419,1666466566462398514),(1421,1094477526137757862),(1422,1139514622124392616),(1423,14698479773),(1424,15033565217),(1425,8929061901822569136274),(1427,1585329197751590944),(1428,1360149213027319846),(1429,1135044011537342665),(1430,136901614207129),(1431,11806492736649853075488),(1432,1139547610493149365),(1433,1090000867967975594),(1434,1135044011537080521),(1435,4722888963654916227154),(1436,69517957539321730818506800),(1437,55616380669045303061651592),(1438,136905506611381),(1439,1135041812513849533),(1440,136904768413865),(1441,6752269527285920612497),(1443,1062978719843696715),(1444,842273747646120104),(1445,8523238036351483216022),(1446,136905573695660),(1447,8892393620597372199057),(1448,14228791496),(1449,1094478076094898330),(1450,1121529911972421813),(1451,53199119357155448965939336),(1452,5132066197314388150353245138157755),(1453,1139544862318100653),(1454,73450729886136926427529384),(1455,4206335084795594637352),(1456,599232500292500700848365093064),(1457,1139547611030405333),(1458,9187564044322335940742),(1459,215418191484335433024773701642),(1461,13651153627726985224245),(1462,1089990971021189321),(1464,1008926176990273692),(1465,1053955571093037138),(1466,7707632599821051413454918787891272),(1467,133605092679827),(1468,1121529913046376658),(1469,1094477525197996179),(1470,1666430276136091730),(1471,914334090999971996),(1472,316949224232501754411876810784),(1473,7505115550093248009750285254524978),(1474,12618090910408166268950),(1475,563001634427650090),(1476,1094492920844198035),(1477,139104932520117),(1478,4722789854223926640666),(1480,37783396502006285545832488),(1481,12765570287405265018909),(1483,32038674276311596202786826),(1484,6936818045462168944774),(1485,1441220608355901472),(1486,213308745850927),(1487,15101132957),(1488,11806492700365566509081),(1489,222104838873135),(1490,102816485294234),(1491,1121529913046163637),(1492,103366643761299),(1493,10403111055),(1494,1695790),(1495,8486511180284925698087),(1496,11585118260682304167978),(1497,8634058074443668545626),(1499,1049465171377447046),(1501,9335174031210683580598),(1502,79170139185167),(1503,113259361722383),(1504,6604510890821396422682),(1505,111225898279992691517685777),(1506,138554572284028),(1507,13577380161132188991535),(1508,76170628652456088264343707),(1509,1441290429693100064),(1510,10469777441),(1512,436900844861259805),(1514,842272098110234792),(1515,13614120508748389236750),(1516,9335169527061702738093),(1517,9335169527061367193780),(1518,134155586650226),(1520,119861130453138),(1521,7416311777694326096007),(1522,9335106460720444039306),(1523,833262149740863630),(1524,508958438966288416),(1525,37783396502000237560561704),(1526,133605092409491),(1528,73148645725928042867335277),(1529,1974499),(1530,9298172442926768193692),(1531,1139547611231781052),(1532,8486321992267675230262),(1533,9335151511563211866284),(1534,138553096478876),(1536,15100805201),(1537,968389380820631698),(1538,788210208870621318),(1539,96217066512527),(1540,1892458),(1541,868454),(1542,6494042137350181625991),(1543,788223404620783751),(1544,623997044361407791257462669479),(1546,1080994218401956011),(1547,13577348635934797389872),(1548,13577348635934797389871),(1549,134705611301043),(1550,7416311777694326096017),(1551,9187564045973885362352),(1552,13355929156955920621615),(1554,15570763896),(1555,128106997809320),(1556,436900844592824345),(1557,7932924208295196156042),(1558,134704335896755),(1560,1433678),(1561,1049465171444646094),(1562,8929061902373466046630),(1563,599229175598801197092744413318),(1566,56825306493165181198278796),(1567,7932928706946014584967),(1568,1121514518809747640),(1569,8560298174177856389209),(1570,918845935957803149),(1571,6789217058629136621704),(1572,9187293788211378331784),(1573,13577312604388730871855),(1574,1657386792259280913),(1575,9298276039463032750258),(1576,563013728854081565),(1579,13208386729564038815782),(1580,108202698242195238399959087),(1581,599232499111769452597506064552),(1583,101167351849095),(1584,1878069771674411068),(1586,1099011914909565142),(1587,1099011915244781735),(1588,8265069165717538734161),(1589,9150639029324163661929),(1591,13355924648408021327914),(1592,9298276030114096889970),(1593,102814874558554),(1595,103366643605651),(1596,968375087236792473),(1597,100615448084504),(1598,76171477315281164759933111),(1599,1974350),(1600,623996742166819330510323900585),(1601,120410953310406),(1602,465521978879489530049099808910),(1604,126451555590243),(1605,9150404784419448447030),(1606,8043694750228364476572),(1607,74055672537389847249354898),(1608,113643749955257346237980728),(1609,102816485367922),(1611,1099011914909573335),(1612,133605361377415),(1613,515037464498629473723766415502),(1614,134154512908402),(1615,14020646993490135195708),(1616,6899906535768945041562),(1617,1094478076094898346),(1618,846779546565165170),(1619,842270998262898835),(1620,896317493198766215),(1621,1094477526137757831),(1622,6899911046515666509959),(1624,788210208870621322),(1625,1094498966681591986),(1626,111229772163807112736407569),(1627,1892430),(1628,963886882651070610),(1629,139104932765880),(1630,136903225057464),(1631,76171514069136283052466355),(1632,139100906021032),(1634,118209782145048),(1635,115462278168666),(1636,6936818045460759527558),(1637,120410617364555),(1639,563016481593081916),(1640,601692661014597149105469227034),(1641,126457662332999),(1643,11437499272096421175318),(1644,1139513522210095258),(1645,1094495120404078731),(1646,9187577527084074205336),(1647,846779546028318867),(1648,8486430115490425069607),(1649,36271907132035531643879464),(1650,8486484121854260568154),(1651,4464548966684519170080),(1652,85768014356507),(1654,9150620988537844391975),(1655,1094502817254269129),(1656,1094495120404390089),(1657,233104854622302),(1659,8966176069101918019757),(1660,11806492730052850343968),(1661,11437247068317056942099),(1663,16644964481),(1665,1099011913835569335),(1666,124806113878154),(1668,747805852612901954708832616486),(1669,69521278372144197561409710),(1670,828762947891437703),(1671,1040432681274515591),(1672,6863017558368784269427),(1673,1842038771873669164),(1674,842259452384067718),(1675,63145794043468081231188187460934246448),(1679,1914089222441812010),(1680,123708950970513),(1681,123705796829329),(1682,123705595469969),(1683,8966135553199758000274),(1685,123709286514833),(1686,34155733450810477590773809),(1687,15053088153034193207368),(1689,139104932962536),(1690,891425031574052344718489354278),(1691,11437526291494759424041),(1692,111225898334040836727963696),(1693,136905506594969),(1694,11142099159290017587238),(1695,1089998668676251814),(1696,11585037196439035723823),(1697,623997044361407791257462661287),(1698,139104060121269),(1701,936862535235256395),(1702,33798608172834084745915700856586253414964740284426),(1703,38689869460746878073782314),(1704,7261399777570449922909246547361830),(1705,103916131229862),(1706,4612194976866287083552),(1707,6752323570481717518472),(1709,9298001285247925452954),(1711,9187573052623585460403),(1712,136902688047273),(1713,139104932503705),(1714,76473745663672971553325268),(1715,16106528815),(1716,1139547611231322284),(1717,38690090848697360352673840),(1718,100615582834826),(1719,563003286044213280),(1720,1116992772810154000),(1721,792356585258722914493660520480),(1722,9150404786067171934240),(1723,56524071293056340049674378),(1724,1135039057962598461),(1725,4169401053256681381920),(1726,3099395317540793491503),(1727,1842005785652297757),(1728,16712007737),(1729,139104933027954),(1730,139104932528242),(1731,6491118844266153752427700827717646),(1732,136905372786872),(1733,846779545893945483),(1734,62870525914072482363588744),(1735,119857237680263),(1736,792357796324418884868403224608),(1738,1135043456009175101),(1739,72845418363038630533013646),(1740,8707655931444491026493),(1741,1121528812595151032),(1742,55617266144289887205113992),(1744,9335174031210683146397),(1745,4464621024276342235168),(1746,62870046285209169762017416),(1747,38689869402176441069002778),(1748,26297014516404308202872842),(1749,102816619585650),(1750,126447528566823),(1751,11438017184404234190895),(1752,13872496536165609562167),(1753,940910601039015841513018605628),(1754,1085487920746569873),(1756,927827291655487521),(1757,111829881506892948957519927),(1758,515043810768819082324989821067),(1759,124259109585010),(1760,707145415577936006),(1761,435803256654173686345998860422),(1762,936862535504150543),(1763,108203104088588605979025455),(1764,93698613726899766747914287),(1766,1094498966950027442),(1767,8855491099955487432747),(1768,131947905556559),(1769,10201341985),(1770,8855473044873370263623),(1773,8929075414271926919334),(1774,8965959893569615552647),(1775,7563930766829495091339),(1776,38690090848697360352739384),(1777,1103514962096447634),(1778,120410953375858),(1779,1035937327380496551),(1780,599233709255209296722970951818),(1782,8855401009271242760281),(1783,911198831170329092483483123760),(1784,36574323099411523991601192),(1785,1053939631262097546),(1786,8634085101539662078048),(1787,1085497266528452713),(1788,73148720008353628869181578),(1791,8486484144393913065499),(1792,1892398),(1793,842273747645841542),(1794,138554706436213),(1796,76171292766769587997114524),(1799,119857236893723),(1802,73450729886136376067539078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc4208077105d 0x212442288470ffa 0x254203bc0511086 0x204441a834719da) (w 0x172e028867b116a 0x22944058a2110a9 0x20cc416815d0b56 0x197c30f8b3f0656)) (q (w 0x20c42b280770b96 0x5e4083808b0772 0x104c03a801f01ea 0x138c27285db0bbe) (w 0x175c257844f08e2 0x17441ba83891416 0xffc27984f100a2 0x13b429b815b0a52))) (q (q (w 0x172403bc01709de 0xcbc48445c985c2 0x614386829711a2 0x20c4323858906d6) (w 0x41c04580770772 0x7c07a81790212 0x13942ef841300ea 0x282c257847109c6)) (q (w 0x176c2eb83750712 0x13bc028867b0ba2 0x56c2e483ff09da 0x1de00b85290a6e) (w 0x2e462081091805 0x12cc02886e7152e 0x13bc1ba84f11c12 0x5c279846f09da)))) (q (q (q (w 0x41e03b8bf30117 0x1e741638a330ca5 0x2a243b188bb0df6 0x15433d81e90ace) (w 0x14a64e18814858f 0x3104170806b032a 0x41c41382c71056 0x12cc06c808b0a72)) (q (w 0xe34411837700aa 0x13b42778375116e 0x1ae03b846f002e 0x175441485490121) (w 0x1bec4ec881480ef 0x209432987a50bb2 0x1dc41186970ace 0x364415862105d6))) (q (q (w 0x20a433d891b166a 0x209c278882d00aa 0x13b42778375087a 0xdd203bc06b002e) (w 0x13bc035807719e2 0x5a035c01709da 0x1ac13340778256 0x1e7c2d58ada8117)) (q (w 0x159c2eb8653104a 0x20b44a9867b1046 0x209c00b84f11c0a 0x22c0f485db00d6) (w 0x4da048c06b12a6 0x56c2be84f30bbe 0x252450e85d70a6e 0x2444158b2b12a6))))) (q (q (q (q (w 0x20b427684ef06ea 0x24600b84f100d6 0x205205ec06b0179 0x208c2ef853704c2) (w 0x20b441285ab017a 0x5c4a9894909e2 0x1ac04588271056 0x22e03589530bae)) (q (w 0x19a43da87170789 0x198c32d82e10c3e 0x1dc278882d0cf6 0x2524045853702b6) (w 0x1de0358953002e 0x359a05ec6df1449 0x254c2ef88150ba2 0x138c209410780d6))) (q (q (w 0x187c03a86150257 0x654083815d017a 0x15941d785df102a 0x209c2d5854500ee) (w 0x20b402a88250ba2 0x22c2ed882309e2 0x13b427783750122 0x1ac4a980171292)) (q (w 0x1ae03589530bae 0x176c2c2407785b6 0x20ac4128077104e 0x2db44a6882d1052) (w 0x1ac00b893b0286 0x22c03582a08117 0x2461c4894c8117 0x20ac0ad81e9032d)))) (q (q (q (w 0x2f600b8537104e 0x3640ad81e905a1 0x20b44a68a0b1296 0x208c40a8195017a) (w 0x1dc41385db0bbe 0x20ac02a8143002e 0x1de03588251276 0x9a43c481e91551)) (q (w 0x15142b3861b0bda 0x20b454e85ab1046 0x209c234849101b2 0x10dc216860f1296) (w 0x209403b84150a6a 0x1540a180170cf6 0x1ac49d808b1056 0x1de03581430bae))) (q (q (w 0x8c2045c4110d4d 0x209c02a81950492 0x198c17088fc817b 0x104c1bb85530aca) (w 0x1ba445d80bd00ea 0x1ed43d583f30e2e 0x12440ca866906ea 0x208c40a85ab0c3e)) (q (w 0x176c2ef88270d4e 0x50c33d88250ba2 0x1dc29b815b00aa 0x1ac00b894d105a) (w 0x15603581430bae 0x5d408488e717f9 0x104c2eb83e2817b 0x2f407a8003003e)))))) (q (q (q (q (q (w 0xe245b68b891416 0x14429b805506de 0x24ec00b80770286 0x2a74353405180d6) (w 0x10c4216848b0922 0x50c03b8051086e 0x5e00b806b1276 0x12c2028c1951225)) (q (w 0x85c0394055871e 0x1de04b809d00d7 0x22da083c347140d 0x1a9430b41378f22) (w 0x210a0a1c65f0396 0x57641c87cb189a 0x21d443b810710f9 0x184455241979006))) (q (q (w 0x45415b80d683d3 0x19fc4574261821e 0x5c6ba42678d0e 0x8c00f84b48543) (w 0xb1e5df88148047 0xb4633f86811159 0x113c16dcb73103d 0x5a60b487e08823)) (q (w 0x11a62118bd7141d 0x137a0b5c16b1041 0x12c600b83c319d2 0x16741b68315140d) (w 0x235c4f987470f56 0x16ac3408cf311fe 0x2f046684315802e 0x76c25844df802e)))) (q (q (q (w 0x26843fd44b1904a 0x13743a486ab104a 0x33a42e78a7d089e 0x5c2e9881517fa) (w 0x16162e6882d103e 0x5c3e382471615 0x5dc0ad85d3102a 0x16144168b9f1262)) (q (w 0x162600b8b0a8b0b 0x16761b783710a19 0x173c208c41114f9 0x65437282328b93) (w 0x16742e445cb802e 0x17fe1708c9e8bdb 0x20822f6c5850bd9 0x17342c285ed0d06))) (q (q (w 0x17b62c18b408b0b 0x36ca2c2c5851059 0xf0c18a460f8672 0x258c3078827104a) (w 0x113c578431594ce 0xcf409084de8c1f 0x186e2c28826867b 0xb4419c8ce909bd)) (q (w 0xe842db44df8b0a 0x18ac3148b09173e 0x1b3c38b866f0cda 0xce400b8a6712c6) (w 0x1614168861b09be 0x106c5c844df9056 0x209c584881b1042 0x1b3c38b866f0cda))))) (q (q (q (q (w 0x23fc4968a6712c6 0x20ac1688339002e 0x106e40f858509be 0x175400b85850629) (w 0x1a9c19c8a92862b 0x14da2dbcbfd09bf 0xecc597861b82b6 0x187c32f865b05c2)) (q (w 0x258c36787170cda 0x2e7c19c801714ce 0x5c53389630b6e 0x190e30f86a68b6f) (w 0x258c2db859d09bd 0x106c2c2831514ce 0x185218ac685002e 0x106e257865b0ab2))) (q (q (w 0x161624584df8922 0xc564168315103d 0x2242133c2671169 0x118c41245b79bea) (w 0x19462d589f688c7 0x19ee674836d1049 0x206c5338741103e 0x19fe00b83150a0e)) (q (w 0x5c53387410cf5 0x11140bc85368cf7 0x1a5610d8678888b 0x240a34bc68b10d5) (w 0x25e433f4699871e 0x1a965e688208cff 0x207c40d89850cf5 0x2e430e467b8cfe)))) (q (q (q (w 0x20aa35fc4b30d96 0xb6c22786bf02fe 0x208446e85cf0a8a 0x5c33f89850622) (w 0x12cc07786be82ff 0x151416d86c3889e 0xc444108dd30b9e 0x5fe0bf867f130a)) (q (w 0x2bc407785450d7d 0x1f9c16d844f0966 0xc4447f892d1042 0x5c23146bf802e) (w 0x142428586be88c7 0x2abc23146bf862a 0x142c4c28af1089e 0x374a36ac0170a12))) (q (q (w 0xc4441082db0d86 0x1afc40d86d50a8a 0x19ec33f8985062a 0x43a0bfc81f02fe) (w 0x31ea33dc0cd01d2 0xcdc6ba836705f2 0x113c25987fb1056 0x1b3c3a0871709ba)) (q (w 0x5c674849714ce 0x141c410467f92f2 0x207c18a867f0d7f 0x1b0e1b78b708cff) (w 0x173436acdd11035 0x14944c280170d52 0x1b6a33fc17f0cfe 0x1b5435446db81e6))))))) (q (q (q (q (q (q (w 0x201c5578b928dbf 0x29f4227894d002e 0x113c6748a528dcb 0x1b0c29b83ad095e) (w 0x5fc18a85d50dca 0x1afc00b867f02b6 0x173467f46bf862a 0x10fc0b187ce8dcb)) (q (w 0x13fc2838537100a 0x56c37286bf10fe 0x1afe18a817f0cfe 0x1bbe35f8bcd0cfd) (w 0x3012379c24906c9 0x19e40ab80950046 0x92432988150c3e 0x17cc2d4823d06c6))) (q (q (w 0x159c3be879d14ba 0x20ac41386d511ae 0x208c2928b211036 0x5c0ad8dd30cf6) (w 0x1b945908dd30076 0x173456a85d50a4a 0x5fc33f86bf0dde 0x1a3c1b34157862a)) (q (w 0x15142bd88910d4a 0x1aac18c826912e2 0xdb455d87490e1a 0x21844038121066e) (w 0x5c319888f10fe 0x185c167814282ff 0x27b42a28537017a 0x239c4a6857d0766)))) (q (q (q (w 0x209a33fc6330cb6 0x207c3fd88251282 0xb840bf857b1036 0x19fc319865b11ce) (w 0x206a0bfc31502ae 0x174c40a881f0962 0x1a9c573895b0662 0x1b0c319817f0a8a)) (q (w 0x1a9418a81570cfe 0x5fe18a81570cfe 0x30cc30b84730ea5 0x2b542be89ed0a8a) (w 0x196c473831102fe 0x5fe18a81570c66 0x1d2419b868f1581 0x33a426e87fb104e))) (q (q (w 0x14dc0ad881f002e 0x196c4a685810766 0x12c647382e10c66 0x12c436185cd0d4d) (w 0x12c622785d50c66 0x22443478c6915a1 0x209c6bd87028af7 0x1afe41082e11036)) (q (w 0x374c1838da10311 0x2b542c086bf1042 0x175461984b10a0e 0x196c0e588e702fe) (w 0x55e18a81570c66 0x5fe47e87831895 0x208218ac0170dbd 0x76c3b844b19ba6))))) (q (q (q (q (w 0x209c54488228d7f 0x118c40d46df9056 0x1b96674831888c7 0x1182377c20706d5) (w 0x1a2c45a470199d2 0x1fd453e47278d0a 0x1d441478a808e93 0x2ff439385c88ea7)) (q (w 0x5c1038ac28ec7 0x12246d18d948ed7 0x1fea244c0171af2 0x41a3b8c7e102be) (w 0x20b441288270f5a 0x187c54a4783802e 0x299c3dd8a550eda 0x202c40687898786))) (q (q (w 0x1c9c3c188131002 0x20623b1c763002e 0x122c53e478382ae 0x28e408d8e148f17) (w 0x122410383668237 0x184c19744898e4e 0x281411781d10b4e 0x4642448179177e)) (q (w 0x1d0438b86e909ba 0x56c3938a670d9e 0x5c1fd83f3089e 0x28f408c8a528913) (w 0x1c9c24487530b46 0x144428a85d9102a 0x173453e8017089e 0x1d8c2ea878b0f06)))) (q (q (q (w 0x17543c58bf517fa 0x207c3b18bfd0a22 0x1d8e00b87888913 0x206a133c2d104cd) (w 0xb4641288270ec6 0x1d8e32f82e10789 0x20b22e4cbfd0b91 0x1a1444547898d0a)) (q (w 0x17263c485c88f1f 0x1f544518cb50cb5 0x136433683c30c3e 0x1c4c39f8963133a) (w 0xd1c1b4870d0e1e 0x2afc3874791802e 0xd1c22783690836 0xf0c23447918f22))) (q (q (w 0x5c405880d0f8a 0x28145df881b0f22 0x210a234c82d0d0a 0x33e41e287f305d2) (w 0x187c20d4791868e 0x258c231866d089e 0x1e44386870f0e7e 0x20b434287fb068e)) (q (w 0x292410a8ca288c7 0x4e40c4805900be 0x2ddc1cc8d5b0082 0x118c2bf8b3d051e) (w 0x205440c846902f2 0x17245fe81570bba 0x12242c2851502b6 0x24e467c40418a22)))))) (q (q (q (q (q (w 0xd1c08388150733 0x220c442878f0bba 0x1724020888b100a 0x1a40d5404182b6) (w 0x8540c1823b0b16 0x17c25a832706b6 0x363c09c839d00b2 0x18dc2f088191ab6)) (q (w 0x29f423986a70c22 0x12245fe81570082 0x161426540418b92 0x1a40208bf480d3) (w 0x14442448bfd0b92 0x1202034c5cd0083 0x20b43408463802e 0x4e41948331104e))) (q (q (w 0x18342d3881903ea 0x1a4353861f0c22 0x11cc50d851507f6 0x1042ea8a7d0f16) (w 0x1060ab8bfd0912 0xcac194828917a9 0x19c03781f880d3 0x12d4227874488d3)) (q (w 0x28e2240c0170966 0x3452244c1a701e6 0x132e6518b5300be 0x2a5c227872705b5) (w 0x173c2a28a450a8a 0x1e5c64783288a23 0x196c0a8817516a6 0x10f42c089311792)))) (q (q (q (w 0x1042282c505173e 0x1e0c282859d128a 0x151452280410a22 0x24f40ac44118b9e) (w 0x14462db88968a0b 0xa3c54381a105ad 0xe661cc8a068b0b 0x14ba2dbc4890995)) (q (w 0x2f122e4c01712d6 0x184435346378d0a 0xb44416474594fa 0xb4640f84110c6e) (w 0x173416844118bb2 0x34942b3815c8f1f 0x1c346d186ef107e 0x5c12488d70efa))) (q (q (w 0x14dc20a8b3882bb 0x209c124815d02b6 0x1754415801704ce 0x205402082d10f1e) (w 0xbac51b415d8822 0x1b6c49f80b484cf 0x5742ea8b9f16ee 0x2d63c182d10082)) (q (w 0x1ef40aec9371b5d 0x1d5453c478f802e 0x81c3c7883d0fc6 0x168c6274755802e) (w 0x1e46194832f0696 0x29d416280130149 0x29600b87bd126e 0xc9c22785a3152d))))) (q (q (q (q (w 0x1e4408c814d09ba 0x4f40524793802e 0x30fc0a78112814b 0x2c1401980a505c2) (w 0x7d40f68a710312 0x136426e85a7009a 0x1d0453e844f0c26 0x5c144826914ce)) (q (w 0x1e4c40a82690eaa 0x260c40b8a670e82 0xfec1f980170f16 0x1040ab878b0a1a) (w 0xb442ea859d0f06 0x328a019c411016a 0x1d4c3c885a3029a 0x17542ce80410f16))) (q (q (w 0x340a052c28f05a2 0xca0abc48b0922 0x1e0c20880b5014a 0x168c0f48c028067) (w 0x5d419587970652 0x1372052c151028e 0x1ba43a0822f1412 0x184400b86cf14ce)) (q (w 0x2efc32d84af089e 0x10fc1d983ad140a 0x2e7c28080a50a6e 0x10442e68637102a) (w 0x10416880330f06 0x5345308008814b 0x2ddc36d87830996 0xb440208b9f014a)))) (q (q (q (w 0x1d044b188c88083 0x187c4168a67002e 0x29f43538745089e 0x210a052c017128a) (w 0x29205ac89b032a 0x17543c180330b9a 0xce16880410b3a 0x12445aa81cb19b9)) (q (w 0xcc40f40418916 0x17cc13387808067 0x1e3a052c5670492 0x20542a282db0166) (w 0x173c41582eb0ba6 0xb6a059c81712f2 0x140c578844f19fe 0x53601980b309fe))) (q (q (w 0x187437d80d915f9 0x295422786cf0966 0xbac41281e9802e 0x207c67f882b0a8a) (w 0x205c0a6881b0166 0x1a9418a88208167 0x2cc2e7814d930a 0x8f46fb826685a3)) (q (w 0x33846dc8ab50f7a 0x2184435883910c6 0x209218ac017130a 0x205418a881f0e92) (w 0xfdc36189850ba6 0x1514573850f07f6 0xb46059803305a2 0xc5626684c711d1)))))))) (q (q (q (q (q (q (q (w 0x2ce05982d10299 0x208c0ca856704cd 0x20ac17588fd0e22 0x176440a8cff104e) (w 0x205c05985d50b9a 0x1fec0b187c68167 0xb4629b843f029b 0x2cc0ad803309fe)) (q (w 0x14366dc88608823 0x2ce20886a50165 0x7a641281e9103d 0x1424285860f05b5) (w 0xcc0598507130a 0x10442a281e88823 0x205c175881b130a 0xcc05985071056))) (q (q (w 0x209c0ca80a483d3 0x175441088230daa 0x7a42e685d9102a 0x141c4c2882b102e) (w 0x235a052c0330166 0x5c52940b3802e 0x4fe09f882483d3 0x3304208c6330395)) (q (w 0x18cc3c1804112b6 0x10601980a50cfe 0x1e2c2cecb1d12b5 0xcc05286330f06) (w 0x122c2ce460f8d86 0x72c183860f0836 0x1e0c33f804111ce 0x10601980a50c66)))) (q (q (q (w 0x3d42d08d8f0659 0x14dc05e8a1517ee 0xecc4f684731abe 0x1e0c4a6865b1866) (w 0x1045dd85d50c66 0x2d320e5c033014a 0x1e2c4ad834d06a2 0x18cc3c181cb0d86)) (q (w 0xcc05280410baa 0x41408485048083 0x50c14989ed0d32 0x2fec2a2821f12e2) (w 0x196c2be858111ce 0x209a082c63306a6 0x2c84502857b02fe 0xcb40a3814b0032))) (q (q (w 0xa2418386f1102a 0x16fc2d081891386 0x28fc2d481051776 0x112c2b288e705c2) (w 0x18cc32d85810a0e 0x141c5ac835315aa 0x294020850b0a12 0x25ca00cc0330f06)) (q (w 0x25345a98ca30db6 0x10630c8751132e 0x5c1e1872309b1 0x2efc40d8825103e) (w 0x7241dc8415087e 0x28645fd834d0312 0x183458d881501de 0x157c2ab84b5089e))))) (q (q (q (q (w 0x2fcc4a6838d15e2 0x140c02085451386 0x1e0c00c81570066 0x2d4c3df8ca2814b) (w 0x2fcc30c8751132e 0x2d4c02f8ca2820b 0x1f3450285c880bf 0x26140be809f1042)) (q (w 0x7140e483010d4a 0xd4463381891636 0x17c1988675069a 0x17742448009102a) (w 0xff41fb828f0066 0x29408281570a1e 0x22052c0190f06 0x1d44562899700be))) (q (q (w 0xa3c05285450bc2 0x2ddc00c8783020a 0x1a6450c40a58032 0x2b14655837503f2) (w 0xd4c2658ca300be 0xa3c0ab80a50a16 0x29600c80330f06 0x159c26d84010be5)) (q (w 0x20ac411881f0dbe 0x1c4c39f88bb133a 0x209c1248cf90e1a 0x1dc4227881b002e) (w 0x4640778d03102a 0x28f408d83310cea 0x176429c85a31946 0x173467f80410baa)))) (q (q (q (w 0x643c180a50066 0x3cc15488208083 0x41600b8cff0236 0x4120a1c35119ed) (w 0x173402085d50bb2 0x10600c8783014a 0x16dc26580f30235 0x1e0c02083530bb2)) (q (w 0x1060198019014a 0xd341a885850311 0x11cc244800900be 0x239a052c6331a06) (w 0x2942a28143150e 0x64020878313d6 0x1e2c5b040198066 0x1d3a019c01914fa))) (q (q (w 0x30ac16f4041802e 0x41600b84a4814b 0x14b208dc0170a61 0x5c26e4147802e) (w 0x5fe00b84d88297 0x14aa0e5c0170a5d 0x5c254421f802e 0xff600b84aa860f)) (q (w 0x1382200c017094d 0x5c486441b802e 0x102600b84088897 0x1032205c0170815) (w 0x5c460440d802e 0x129600b88dc8913 0x29d2253c01714a1 0x5c46d44a9802e)))))) (q (q (q (q (q (w 0x136600b86ce8957 0x299a26dc0170f79 0x5c47f44dd802e 0x141600b867c89c3) (w 0x180218ec0170639 0x5c46f452b802e 0x14be00b8b868a5b 0x2e4a080c0170201)) (q (w 0x5c5654531802e 0x161600b88ec8af7 0x1e822cec017166d 0x5c53c45a3802e) (w 0x172600b8c288b6f 0x333a300c0170d51 0x5c539460d802e 0x184e00b8ab48c1f))) (q (q (w 0x1d9a30cc01719cd 0x5c4fe4637802e 0x19fe00b8a7a8cfb 0x1eda354c0171aa9) (w 0x5c55c46cf802e 0x1b7e00b8d4e8db7 0x2772388c0171add 0x5c4ae4713802e)) (q (w 0x1cfe00b89348e47 0x2f423a2c0171719 0x5c6d14749802e 0x1d4e00b8be88e9f) (w 0x37823aac0171b4d 0x5c3dd4767802e 0x1e0e00b88f68f03 0xf23c7c0171371)))) (q (q (q (w 0x5c242403d802e 0xaa600b82a8890b 0x35aa3c8c0171701 0x287c0194017802e) (w 0x1e7e39d83068f27 0x32a206fc0df102d 0x97416347a18052 0x18cc4bd865a858f)) (q (w 0x1ebe41487890f5b 0x1c823d8c18b1a69 0x8ea264c4c9099e 0x133e0f881350a66) (w 0x3282299c9ed0b15 0x1c07b47b58262 0x6c411647b78006 0x1ba46c347b98332))) (q (q (w 0xccc1b247bb8e2e 0x76434f818105c6 0x8bc0c6819303a6 0x1ef638b86e90462) (w 0x12fc270892d043d 0x1c5c462421f8d12 0x1a1419c84d90166 0x1f060418da48f7f)) (q (w 0xc723e2c96309b9 0xd1c67c47cb83b6 0x1f3e26881468f9b 0x1d823efcb7f1665) (w 0xa34653479b8f36 0xb640d18e028fc7 0x5441ad47e785ba 0x1c123a5cb530e96))))) (q (q (q (q (w 0x6aa382c4130bae 0x6ae20785270306 0xb62207c45903d1 0x1a3c41347f585fa) (w 0x200e062882a8ffb 0xf7a402c53b114d 0x8c440a43df87e6 0x17442e78792901b)) (q (w 0x20be03a8d4a9027 0x1ff2419c27510ad 0x1d1c1b6483d8ba2 0x20f43488860907f) (w 0x155e2ab8544908f 0x21ce41e868f10cd 0x196a43cc7431365 0x21fe547887d9866))) (q (q (w 0x11da445c9311299 0x52a23bc63d16c2 0x174c16347438e86 0x25342e085810bf6) (w 0x20f43c485351006 0xb1e4bc86470ffa 0x199416389770a6d 0x24cc3fe85e30f12)) (q (w 0x22ee69985fa858f 0x22f63c484f11265 0x206429d84590d7d 0x12044d28823103a) (w 0x20543318109060a 0x974106825702f6 0x24c445d85cf0a0e 0x17f416385810886)))) (q (q (q (w 0x61c4bc89330f5e 0x95e1e187fd0f12 0x95c3c4894d1265 0x1e2406287fd0866) (w 0x22f440f87fd12f2 0x95c2e9887284af 0x212c10689a4858f 0x71431f86f50312)) (q (w 0x20544be865b05c2 0x1a3c3458839058e 0x25342c085351176 0x1ebc2fe85cd10ca) (w 0x21cc423888b0d2e 0x20f412b88630f12 0xc1412e817a858f 0x17b459886630312))) (q (q (w 0x14d445d8507058e 0x211c4a685811116 0x95c439883d0d2e 0x95c43985cf0f12) (w 0xb1e0598afe84af 0x52a219c9071049 0x61c062414b88b2 0x120622c83fc8887)) (q (w 0x2c229ac99d0a09 0x17c234bc94d0076 0x267448546bf84a6 0xff237ac505058e) (w 0x92416347898e76 0x20a422c82da8ffb 0x137241ec257103a 0x2b0426c4847936a))))))) (q (q (q (q (q (q (w 0x214016809c90e7 0x1ab635685049177 0x43a45ec931173d 0x174c04648c1803e) (w 0x73c0388a34918b 0x124c06b41cf812a 0x124e4f9850481af 0x16ac34080b314d9)) (q (w 0x233606082969193 0x2532214c4290395 0x29c34e48cf888a 0x236e14f869c91af) (w 0x1a5a46ec41f0235 0x5e46b1865f0c7a 0x2fec0fe86cc8d2f 0x181c318861f0f2a))) (q (q (w 0x18fc5fd48df8cca 0x6d4563463f830e 0x23a60ba88bc91c7 0x1382476c2c11a69) (w 0xb401548ef8e62 0x1ab61e186ac91eb 0xca430e86771971 0x23de1f785fa8c3b)) (q (w 0x122c27280bf08f1 0x2fcc6e687a891ff 0xa2614481870b9a 0x20a422c83c30835) (w 0x240e40d881f104a 0xf2a485c7c50cdd 0x12f4390490d87ce 0x106439044bd8972)))) (q (q (q (w 0x1cdc5c24419883a 0x180239bc4c10236 0x95c36746838d06 0x58c490c3371223) (w 0xdfc3cf84e082c7 0x242e19c890a8f3f 0x7c45f38059065d 0x136c3af8a989253)) (q (w 0x1372495c37f0a76 0xa2c414493384ae 0x124e249859e8517 0x20aa42cc2eb10b1) (w 0x95c16349358c26 0x24d649a88169273 0x8ba49dc1d10a5d 0x119249ec6e9140a))) (q (q (w 0xc1e18383fd0906 0x1c099891507c1 0x245601a811288cb 0x5624a0c1731839) (w 0x15c1ef49458252 0x7b42df82211666 0x254e4e984ea92a3 0xb3c1478a4b1731)) (q (w 0x32fa4adc059003e 0x2576331858b06e2 0x13624b0c41f0cfd 0x50249ecbbf127a) (w 0x20a40a0c9331396 0x208c495882492d3 0x25ae12b8829103a 0x25ce4138bc30f8d))))) (q (q (q (q (w 0x219443188f310b9 0x223242ec85f10d2 0x1f5c32f4977932a 0x206a4bcc2cf0faf) (w 0x173c2e6896b92d6 0x1694275497b8ba2 0x197c33a847b0656 0x139c599447b9976)) (q (w 0x11ec192865f0ce2 0x158c2be89f088f7 0xbd446f44e78a92 0x269c198833f058e) (w 0x264c26d87530492 0x1f8441188270ff6 0x11ec12b84e71052 0x12c44bc84fd12f6))) (q (q (w 0xa3414782690c8e 0x3cc07582cf05a6 0x283a23dce03004e 0x17744b544e78492) (w 0xa3c2d2c5df0a93 0x11ec40a85d901e6 0x17ca23dc2cf1c06 0x310c6f685650492)) (q (w 0x25a208dc2570236 0x46a33ac65f0c3e 0x19d42e685d70daa 0x1414270899d125a) (w 0x1cdc40e411b84ae 0x1b5440f88290fc2 0x95c08d85cf0bb6 0x3cc23d80eb0962)))) (q (q (q (w 0xa3c06c82cf1c06 0x223a08dc82104d2 0x2c9c44988711256 0x13844d3892d10ba) (w 0x1774413882309b6 0x20542ec85d30bbe 0x9a412b84b10236 0x380c07980eb059e)) (q (w 0x17ba08dc28f08f6 0x11ee413882d13b6 0x311239bc37f0901 0x8440fc43f587ea) (w 0x169440a485d8132 0x276c4ce85ef0492 0x3cc413882d0a0a 0x198c2b28e0304ae))) (q (q (w 0x10b22d2c2cf051e 0x140c1f1487196c6 0x21c4209889389e2 0x15f44a648718bc2) (w 0x25aa495cd3f11bf 0x169449588710bbe 0x3cc62f82d3051e 0x380c167811b004e)) (q (w 0xf7c0f68b328b4b 0x161c0c484f10ce2 0x197c3318b6306ea 0x14d42f943df8a06) (w 0x25742c3808a8a6b 0x17542eb83df0cc6 0x46c140828f0b4a 0x380c079897b059e)))))) (q (q (q (q (q (w 0x2b8208dc2cf051e 0x1744305896b073a 0x24cc4e585cd1326 0x198c6c485811046) (w 0xb3c08d800304d2 0x202a1efc28f1052 0x95c270411d823a 0x22442888bc68b4b)) (q (w 0x2576566887184ae 0x198a4adc95b0235 0x133c10a8189038e 0xa0409a8b9912b6) (w 0x133e167811b0006 0x30ca4adc48d08f9 0x197c331895b0bba 0x3dc167828f099e))) (q (q (w 0x2054146811b0006 0xb3c1478548899f 0x20542ec84cf01de 0x9944a8883c899f) (w 0x207c3b8869701de 0x6243ab8135025a 0x88c08d8281051e 0x99616783df099e)) (q (w 0x18f433181cd0161 0x141c0ad87710cbe 0x1f5c167828104ca 0x261c30440b1859e) (w 0x24cc32f89cb0c3e 0x4b440e8829186e 0x2c425886a501de 0x46c001828f04d2)))) (q (q (q (w 0x15fc2f040b1859e 0x996581812d0eae 0x1f7a2a4c57f12d1 0x187c2a4460983ea) (w 0x148441045498cbe 0x88411e881b104e 0xcac02985490312 0x198c2b280b104d2)) (q (w 0x99432f86710c12 0xb3c1ef84cf0446 0x2c6147811b0502 0xdd452482571279) (w 0x1d5c0e38587039a 0x2c40e8805b064a 0x46c32f86630c7a 0x2c61ef84cf059e))) (q (q (w 0x25e20e6c1eb0441 0x35e41b440b18162 0x148612488ae84cb 0x19c42be86090bc1) (w 0x141c4a6865f0cc6 0x46c14780b112f2 0x133c11182cf07be 0x46e4ad865e8163)) (q (w 0x292a1efc753104d 0x2c6058828f059e 0x133e0ad80951641 0x161c1d787050ead) (w 0x9a433a4549997a 0xa3c16785db0bae 0x1df423d40b18162 0x92469c46758166))))) (q (q (q (q (w 0x1a5e3f987f10ff2 0x198a3ebc23d058d 0x2d2c6a147df8b06 0x62418185ed05ba) (w 0x20f60588281051e 0x10249ecc770011 0xa143fa40418d12 0xc0c0d08b1a8feb)) (q (w 0x1c5c47e88268343 0x25ae211840a92a3 0x6224bcc3a90aed 0x34824bdc1bf1376) (w 0xc14331497d82ee 0x176c4738c5a9307 0x262e2788138930f 0x28e24cac0b105b9))) (q (q (w 0x3772014c029004e 0x83c63b49a18042 0x83c4bd49ab8fc6 0x1b6c416497b947a) (w 0x95c1b3870f103e 0x26ac6828a4e8db7 0x1f8e00387e30176 0xb6416f897b16a5)) (q (w 0x157c70a497b851e 0xb7c4bd86771386 0x1f8e14780050fc6 0x157c4d6c5f70a89) (w 0x4024dac28f05be 0x1dc449c41018982 0x178420988f9140a 0x12d469384e90b4e)))) (q (q (q (w 0xd3c10e8123060a 0xb843f1832306a2 0x20545278aab12f6 0x6240d389a10052) (w 0xb640df86170572 0x293a10ec28f05be 0x33dc2f081c111fe 0x25ec0d38189043a)) (q (w 0x185c15c82df037e 0x38520dfc28f05b2 0x26d463f81bf196e 0x40440e41bf9862) (w 0x20b43fd88210fc2 0x104c47c842d140a 0x26840798d8f09d2 0x293c1478aab0052))) (q (q (w 0x4d436d41018a8a 0xc143b881010012 0x15145418c7d05c2 0x177c2eb85db102a) (w 0x60c19887e31036 0xa3c1a78d5b0232 0x6a210ec18706a2 0xaf46a98a2f18ce)) (q (w 0x1f8c00441a9830a 0x4d44d68d26857b 0xaf614787e3057a 0x1784209842d1041) (w 0x19cc15487d90b4e 0x293c30b89eb095a 0x1641ad8561135a 0x87412b812d00c2))))))))) (q (q (q (q (q (q (q (q (w 0xc8c14781a918fe 0x1f8c00481bf057a 0xc0c1548820857b 0x5ac478818b1636) (w 0x104c47c842d140a 0x5ae12b80f7095a 0x2c6c3bd8155022d 0x6240b583010e96)) (q (w 0x20542f08a4f1556 0x18c53081f10a8a 0x28f40e8800900b6 0x87419887e3057a) (w 0xa3c0d48c7f037e 0x100443d416b996e 0x1fdc4a889570e7a 0x1dc42098303085a))) (q (q (w 0x187c09884e90312 0x185c5558d27089e 0x176c2a287c3149e 0xa3c40a881b0bae) (w 0x268401480030fc6 0xad46188cab05c2 0x5ac65580eb01e6 0x36463f8331043a)) (q (w 0x2aac30e416b837e 0x17c14781831a0a 0x341465941a99946 0x349a10eca19061e) (w 0x176c08085450262 0x3cc07587e3051e 0x33dc1098bf71036 0x6a410e82ff0312)))) (q (q (q (w 0x3ac0798c31102a 0x17c651893d1956 0x31fc0df816b16a6 0x2dc07b40f3851e) (w 0x140421641018ec2 0x1dc4267816b8a6e 0x254426c41a982b6 0x6c00f81a9037f)) (q (w 0x6fa10ec5d104ae 0x7412b81a90ba2 0x40410e82df0f36 0x176c54182e1060a) (w 0xc9c10682111036 0x4060c188150652 0x1dc20d4c8f31049 0x208c41481a918e6))) (q (q (w 0x136c4d38951103a 0x13aa10ec25709b2 0x221430583bb089e 0x226c479853b0dbe) (w 0xb1c4d382491146 0x1744134825709b6 0x20a40e885db0bae 0xaf43fe8876857b)) (q (w 0x1dc215ec5d104ae 0x84415e815b01aa 0x9a40c3821d0656 0xc142ed85d70ba2) (w 0x356079828d05c2 0x269210ec3051229 0x12fc46942bd830e 0x305415e85c6861f))))) (q (q (q (q (w 0x13a625f81468647 0x1f522b0c99505ad 0x92412388a311ee 0x185e1b889f08b8f) (w 0x3ac0cf830105a9 0x67c181856085ab 0x19ce23780f68c3b 0x19ca36dc05f1279)) (q (w 0x12dc2a2467388ea 0x373a237c6e708de 0x13f435244b78492 0x1d2e31986148e7b) (w 0x2cba144c5d30511 0x1a3c67c479b8d0a 0x10a634684288f87 0xf2346c68d11b9))) (q (q (w 0x1437b403d8d12 0x1bde34787cc8d13 0x3482250c0070941 0xdc43c547cd82f2) (w 0xe6634083988f17 0x170a3ecc0c10965 0x1a043c043238646 0x1a3e3478ad08b87)) (q (w 0x99200bc687002d 0x1a443c8426584ae 0x182658186088d23 0x99a2e3c23d0b8d) (w 0x95c1b442678d16 0xf6323803c8d17 0x1f62343c6870ecd 0x1a1448547678172)))) (q (q (q (w 0x876075821c8d0b 0x205223bc63308ed 0x12fc02045218a42 0xe5609a83948083) (w 0x238a3c0c2eb102d 0x334c4c74791847e 0x207441588271046 0x20ac22c877e8fb3)) (q (w 0x1d04298487b903e 0x208a298c4dd08b2 0x66c40a48dd802e 0x156e2ad86628337) (w 0x20aa1eec3f107b9 0xfc641089850f9e 0x2a2a3e7c61d0311 0x180441041bd837a))) (q (q (w 0x23de3c0882a91c7 0x20aa42cc859106d 0x232c485c8231922 0xbbc2d1491589b6) (w 0x20ac3f088270f8e 0xbbe4108823102e 0x1e6a2d1c7171b21 0x7cc413493d85d6)) (q (w 0x20ac2b3868e83e7 0x1b54413824911ee 0x30a347c8211046 0xdfc08240c381d2) (w 0x24604884ae820b 0x154a4abcaf709d5 0x1d42f5841306ee 0x10542e588fb032a)))))) (q (q (q (q (q (w 0x26166ea88668bd7 0x1d6e60b875b1511 0x78a4caca030d9d 0xc6418b804b03fe) (w 0x1f8417c882a83ff 0x26b61708c79134b 0x1b963fd83370dc9 0x328a065c3a70195)) (q (w 0x1dc24dac05f03f2 0x26ee25889b98a0e 0xd4c0668c77021d 0xb841848914937f) (w 0x2fec5f281cf0c3e 0x303c0ce88bb104e 0x242e985dd010a 0xd4c58085d9137e))) (q (q (w 0xe412c82570d4a 0x56c0c189bb119e 0x73e6308932833b 0x17644138915904a) (w 0xcc44ddc82d0ba6 0x8e419549bf833a 0x270e41080850562 0x20b44dd83610cfd)) (q (w 0x27420a85d3104e 0x26fc2ec88251386 0x56c12c8039033a 0x1fec3e281069377) (w 0x17646928827104a 0x95c0ce882d0ba6 0x2fac2cd419d9376 0x37c262879e9377)))) (q (q (q (w 0x56c69149bf903a 0x281a4e1c7710962 0x176441388250f8a 0x233c41683470ba6) (w 0x270c35287fb04ae 0x270c0c2819c8f8b 0x27462228a1e833b 0xab4004802d188d)) (q (w 0x30c2156c15b050e 0x4c440f88250d5a 0xab4193832903a2 0x1764416825713b6) (w 0x1f140ce8a411602 0xfe2156c5d31386 0x88466f85d31962 0x9640c481e700de))) (q (q (w 0x17640ad8b01055a 0x8863e2819d1482 0x45a156c0cd1289 0xae466c893f005a) (w 0x61c5fd80d10566 0xae652085d30bb2 0x2141fcc02d16ad 0x62466f8009128b)) (q (w 0x88458082b904b2 0x270c0ce87c51482 0x26fc3f0419d82b6 0xae6283882c8443) (w 0x1c9a3e2c1f30d9d 0x258c49947278f5e 0x25344168827020e 0x30242e78b9f0ff6))))) (q (q (q (q (w 0x3bc182855c8f5f 0x26fe690814c8abb 0xd1c30649d382b6 0x20ac5cf87fb105a) (w 0x118a4ecc829129a 0x1fec1a382570c3e 0x27764a6882d173e 0x19b24efc3050cbd)) (q (w 0x2cc3d583470c86 0x253441688270d02 0x27643d78b9f0ff6 0x27ae493879293c7) (w 0x207422c85cd05b5 0x287c40f89eb124e 0x278c12b87af1052 0x136438b8762924f))) (q (q (w 0x95c4ee892702b6 0x1fec4a6882d13b2 0x2d7440b4763973e 0xcf4475881918b2) (w 0x206c40e88150a0a 0x160c2e888130ba6 0x287c40f86630aca 0x208c5cf87fb105a)) (q (w 0x1ebc2fe894d0e4e 0x187c62845838ec6 0x204c558492785c2 0x15145228583124e) (w 0x20b450f815b0b9a 0x1ebc5cf87fb129a 0x118a2c1c5370ec6 0x160a231c61f068e)))) (q (q (q (w 0x1fec41684630bea 0x17f44a68727173e 0x2fcc63244638ec6 0x1d8c50f85d10032) (w 0x17d619e88188b07 0x160c24886450512 0x287c40f872708c6 0x2e7c3fd894d105a)) (q (w 0x2a92231c7630bfa 0x263c2aa882b0a72 0x342a2c1c2bf032a 0x205c2fa8d0302ae) (w 0x287c40f82230b06 0x1ebc4118b9f0ff6 0x209c340850511d6 0x2774231894d105a))) (q (q (w 0x7442f541578ec6 0x4642b3832b0af6 0x177c0f4882b102a 0x286c40b80190d4e) (w 0x1d441988ab1089e 0x15145038a450c2a 0x1eac3d78823104a 0x23ac26c86e90166)) (q (w 0xcf440c89dd0a0a 0x2e7c3fd8a1f103e 0x253441688270d02 0x55a19ec76308c6) (w 0x6440a881d19a6 0x287c19e85d70bb2 0x35920abc7630f5e 0x1dc219ec8290a8a))))))) (q (q (q (q (q (q (w 0x141c0a68507119e 0x11644fd859c8b07 0x322410a821904ae 0x13c440f882511be) (w 0x17d65fb88288bd7 0x17ac322c2150432 0x17ac572881c8bd7 0x2fdc27f894d075e)) (q (w 0x17ae27882150432 0x116409087431365 0x217c42588011072 0x1c9e12b85048d03) (w 0x1ebe62c874391d6 0x2624429887902fd 0x1a0440b87af1102 0x21a43d788448d03))) (q (q (w 0x207440a8681113a 0x175c572860918b6 0x15f41d785d91bf2 0xeec30f8659129a) (w 0x15942f58b330cf2 0x141c1068183030e 0x8645fb850309fe 0x1fea2f5c4f1042a)) (q (w 0x14c440f46598a0e 0x13c432282570cb2 0x1a06278881e8a63 0x103c08c832b1031) (w 0x95c10a820d0d02 0x14c640e86450a62 0xb8429b815b1271 0x2b94331894d075a)))) (q (q (q (w 0x8f45fb85eb0a62 0x13c427f82150432 0x17ae19b87fa8a63 0x2a22322c3c30811) (w 0x43a340c37f0a76 0x2a2215bc115056e 0x2006440888906fe 0x1202409c1db0e89)) (q (w 0x120640f882919a6 0x221c4008ce51105 0x95c3e2480190de 0x1afe21186be8f8b) (w 0x221445188f31135 0x17c241cc8771156 0x103c6f748458492 0x159432d88b1103a))) (q (q (w 0x267441c82490bde 0x95c26d8505134e 0x177c40a81190ce2 0xd44195832704d2) (w 0x13c42ed85a90426 0x2ea427f847d0122 0x217e278821306a2 0xebc2a483e30825)) (q (w 0xb8403a8663184e 0x14dc0ad88fd0f76 0x92438b84f104ae 0x269c41c85df102a) (w 0x40426c84db04d2 0x60c344895b0122 0x13fc278842d07fe 0x2f6c33c85df04ae))))) (q (q (q (q (w 0x176c1a8818710be 0x24408045498a06 0x15244d580b112b6 0x217c5ed86790bbe) (w 0xffc2788351030e 0x18246fc40918bae 0xd4428185bf03da 0x14c40e6410189e2)) (q (w 0xcac09c835100a6 0x2f6c2f08cdf03ce 0x13c42838351030e 0x4e2029c0910202) (w 0x21d20e6c32b1752 0x20041b688a5081e 0x24cc26d87410ebe 0x321416984b30cbe))) (q (q (w 0x95c2f088270476 0xcac02c8119064e 0x13fc5d4847d039a 0x14c33882190426) (w 0x141c27881010122 0x14e048881b06a2 0x11642078ad3108d 0x187c12b835100b3)) (q (w 0x103c40e41cd903a 0x73448f832b0232 0x736414825706a2 0x69c1c8892b17b5) (w 0x1d5c25080090426 0xd440c181870656 0x253402985dd0202 0x84c08c89028427)))) (q (q (q (w 0x73443785a50e8e 0x406048810109e2 0x14c0808b151299 0x10f460f405389e2) (w 0x170429884ff129a 0x14e1a8805317b2 0x2d4c3f185071315 0x14e1a8805300be)) (q (w 0x62080c3051a1d 0x17f459541cd941a 0x2e7469e869a8427 0x172a169c2e305ce) (w 0x33ea1c8c1d900f6 0xfb42cc44a181c2 0x6c42a843e787ce 0xb0438545038372))) (q (q (w 0x2cc33e87130e1a 0x197a298c33903b6 0x14ec4294549923a 0x2fe4420460990aa) (w 0x14b625f852c8d13 0x1032400c1db11f5 0x1d7c384485f8e62 0x10342e584db0b2e)) (q (w 0xa9a434c37f11de 0xe0c38d42a7921e 0x117c22a8c6f0096 0xdb420683e70746) (w 0xf0c3228a550a76 0x1d1c28289f30e5e 0x127c164436d89c2 0x15043ac8d130f1e)))))) (q (q (q (q (q (w 0x1bec28288eb0aa2 0xc1468643a389b2 0x82c06383ca87cf 0xd0c40440c787d2) (w 0x31c2cd853b0f72 0x8bc38980490362 0x14144f984d90dd2 0xfac04940c7854a)) (q (w 0x6dc48683cb0fa6 0x1a844e387290a06 0xc9c134860b08ba 0x31c0e8859703ba) (w 0x13744e5850511d6 0x1b3c19882c7054a 0x2df2049c14d1052 0x7444e3832708ba))) (q (q (w 0x23ac29d86df0a06 0x31e26e89cb0a0a 0xcc416382a51046 0x24c40e88290d9e) (w 0x1354098881d029a 0x1ee406388288127 0x7440fc81fd103a 0x1b3c15283310656)) (q (w 0x1ba440a82bf058e 0x5320d8c25709b2 0xeec0d88b2109e6 0x95c15f809312ae) (w 0x176c2d286b10016 0xffc07985df102a 0x20942ef881512ea 0x10d44f840938bae)))) (q (q (q (w 0x44c24a86608363 0x44e075802d060a 0x144444888451759 0x34c08741b784ae) (w 0x2c7c352860083f3 0x2cc3be81b1036e 0x105421d84350872 0x209a0d8c5d704ae)) (q (w 0xeec4f98ad914b2 0x255c04e85050502 0x20944c9882d1382 0x208c098802d033a) (w 0x56c12b8bcd1ba6 0x223c4bb81ba836f 0x1ed412f81bb9122 0x27428281d113e6))) (q (q (w 0x223c446802d0dbe 0x255c1dd84f30962 0x176c04382570262 0x3cc414815b0bae) (w 0xb403b434387fe 0xd0c352877109de 0x176c043815b036e 0x6c41ff80f30bae)) (q (w 0xb842d141b78126 0x174416e84d9102a 0xc448c801b0bbe 0x21721a1c257005a) (w 0x284c16e43cb9be6 0x1d4c1988b7e87d7 0x364441382e107d6 0x103612b84d90e2e))))) (q (q (q (q (w 0x9a441489c90281 0x176c012856105ae 0xf2c20683ff01e6 0xd0c40a8d9105c2) (w 0x95c26c8717010e 0x175c2e884f30bbe 0x960db80930362 0xcac6f984690135)) (q (w 0x9a45c187530662 0x21c2ef88151382 0x95c2ed84dd1396 0x26a0a0c3ff01e6) (w 0x20f4650806f1be6 0x50430e85df1382 0x24642b04141810e 0xd3c1e580d50062))) (q (q (w 0x20544e0883d1942 0x21c1ff861d0bbe 0x246400d82dc81ab 0xcc419583cb0062) (w 0x2e0c47e875305c2 0x177c40a89c104d2 0x272c26c8717010e 0x103612b85db09ba)) (q (w 0x20541e58a5b0ea5 0x5cc06a840c88ab 0x17441ff80f30282 0x24c0d885d70262) (w 0xd1c40440d5836e 0x2fc460c41419142 0x31c45388a9061e 0x1e743be81bb032e)))) (q (q (q (w 0x14144f980b30f56 0x203c08388b2818f 0x9c1f54197914a 0x31c0a041bb8826) (w 0xb843d040c7854a 0x1dc449817c8283 0xc16e80eb0036 0xa0458e8b7e861f)) (q (w 0x67c00e8a830796 0xf342ed8003061e 0x13f404385df0376 0x24c0d882e10bae) (w 0x31a187c003000a 0x11543a981970642 0xb646a182691706 0x1dc0be80eb0056))) (q (q (w 0x6dc01280d50686 0x20543d589cb061e 0x177c2e880b309ba 0x6ec1dd83cd0282) (w 0x175c005825705c2 0x6c42ed83ff01e6 0xc0028093010e 0x1c5c6c88bac804b)) (q (w 0x6dc06a85d109b2 0x14001802504ae 0x177c4a888148057 0x95c26c80250d4a) (w 0x13c42e8802b09fa 0x21ec41640258056 0x1de4e4890a8057 0x2c840a6815b02d5)))))))) (q (q (q (q (q (q (w 0xb8412b8a05058e 0x7c1f54093975a 0x6a440f40c78376 0x50640e80d59046) (w 0x176c12b84dd1396 0xffc0798829004a 0x5f41348aa282fb 0x24e2e885d70126)) (q (w 0x22420b4c1690f8d 0x3ca0bec895156e 0xbe40be419787fe 0x95c25288950fda) (w 0x1a420bec7f70962 0x226c44687ef05f2 0x12c43fb817d113e 0xfb4311842a82fb))) (q (q (w 0x5c60c88d306fa 0x30620d4c51f0492 0x12ec1248017093a 0x6c63f487f30986) (w 0x131417c8687104d 0x1fcc0d881a8836f 0x208c41581b70fd6 0x5f4292881d1052)) (q (w 0x2cc39d877d0f3a 0x24c04782570b4a 0x940cb83ff102a 0x21c13e417d8ba2) (w 0x3ac0de8262832f 0x32320d4c17d0ba2 0xcc406381a9041a 0x8f41b586cf05c2)))) (q (q (q (w 0x95c01284d90e2e 0x17440cb817302b6 0x31a0d4c17d0126 0xcaa0d8c3f50dae) (w 0x2640d8821b0422 0x65c0b98d8f0352 0x21c01685d1004a 0x23720bec17d0126)) (q (w 0x65e413882b0492 0x20542e8817d082a 0x44a0bec5df0bb6 0x10ec21a88f90b16) (w 0x187404385d70796 0xc3f38397005a 0x3632089c0eb060a 0xcac47c813902e6))) (q (q (w 0x350c32f83510c7a 0xa0408981890ba2 0xc14655856105b2 0x141cb80eb005a) (w 0x24c04380250006 0x1152089c17d0c3a 0x20e425888f90e0a 0x197c4e580910c7a)) (q (w 0x175c2e884dd1a86 0x24c043800304ae 0x32ac01287a10226 0x9a42b08cad003a) (w 0x760be861d1506 0x1744012c257037d 0x270c40a801d05c2 0x177c2ed80930226))))) (q (q (q (q (w 0x2462c4882c803b 0xedc10e814f0229 0xc1407583750a2e 0xdbc61386628127) (w 0x44e18283e7033e 0x18d408980930cc5 0x197c15989871822 0x69c0cf85d105b2)) (q (w 0x74075830507ce 0x13042db40938bbe 0x1df434b88710227 0x159415989870166) (w 0x207412b86630cbe 0x17442eb8815003a 0x176c2ef8a830126 0x224435488968273))) (q (q (w 0x9440a414f90a2 0x177c09c82e1004b 0x4e604984b10ba2 0x22ba0bec2490121) (w 0x69e0be8dcf0a5e 0x69c3f2884d0b6d 0x30d413488e7029e 0x6140cf830305ae)) (q (w 0x175c2e884b10272 0x24c2ef8815003a 0xc1407582d88127 0x5d41f985148273) (w 0x2de421683eb0a6e 0x306c6168de30e96 0x3ac182865f0272 0x20b209cc5db000a)))) (q (q (q (w 0x25f412b89950386 0xfcc1ba85150b02 0x10b4331853702b6 0x18cc21680c70bbe) (w 0x174401240c78c6a 0xb8429b815b0bbe 0x31e31a842d018e 0x176c2eb85450c29)) (q (w 0x53e0028479018e 0x53c1b885d10d4d 0x242063c0c70bb6 0x209c61a82491716) (w 0x20542e8802505c2 0x316c159865e8123 0x940cf82e11506 0x177c2ed85d10122))) (q (q (w 0x1dc2012c819018e 0x4e4012815b02d6 0x177c50140258382 0xda44e887708123) (w 0x13c408640c784ae 0xda2063c4f3018e 0x13c4279810d029a 0x9426c8717018e)) (q (w 0x31e0e0801d04ae 0x187c2ef866d0a41 0x56c43982e10cbe 0x95c05987ab0a6e) (w 0x13cc278810d018e 0x960e0801d004a 0x31c01284390121 0x70404940258ba2)))))) (q (q (q (q (q (w 0x8f46cc4025804a 0x3672048c36b06ce 0x7e447c409385fa 0x622063c06f012e) (w 0x1a9404980c71686 0x56c5908087005a 0xd41dc408781d6 0x21c25840358716)) (q (w 0x2fc05d897a810f 0x31e1478a4f1a4e 0x17ea09ccde70969 0x14da0a7c3f707f6) (w 0x1a940a6815b1462 0x1a120cfc77101de 0x69e2c486010bd2 0x6a612486f50c31))) (q (q (w 0x6c6198805f0219 0x2ab439086290cd1 0x2cc3d5870d06ca 0x2cc3be85ef0ae2) (w 0x23f4497868c836f 0x20b42bd88268377 0x6fe26f8374837b 0x1a120e1c72b1785)) (q (w 0x5dc69141f98b56 0x8762288a548423 0x17ea131c931143d 0xb1a13ec5c10df2) (w 0x32a147c24305ea 0x1c4434188730d82 0x1d3421440cb89c2 0x193c67142b38166)))) (q (q (q (w 0x1a42163c1b90756 0xfb42dc42f589a2 0xc3e18282d885fb 0xd0e0f380530579) (w 0x6960d181a50079 0x182a0e1c1c312d5 0x1a4c38c827108ae 0x16ec31787750eee)) (q (w 0x4410481b50bce 0x8cc38983a50092 0x23ac26c86e918ae 0xfa426e89cb0a0a) (w 0x2322138c53b0926 0x32045ae43698c42 0xe2e477840686fb 0x287a1cbc8df1301))) (q (q (w 0x95c3b543b799e2 0xce42ff879a8797 0xede1db801887cf 0x1fb21f5cbbb1051) (w 0x89418b43ed9ba6 0x20a21fac27513c2 0x186441044078dce 0x1294410440d9056)) (q (w 0x10ae21e85368853 0x207a228c9171051 0x180c27c44558e02 0x197222bc44f0a72) (w 0x117641489710aae 0x117e00c8cef143d 0x295224ac9251051 0x2dec414449d84ae))))) (q (q (w 0x13165f688288983 0x23dc268c1f31271 0x34844e8801889bb 0x187c5fe86a689bf) (w 0x1eac083866d1812 0x274441683470166 0x1dc43fd8827119e 0x41e12b86a5029a)) (q (w 0x10742f983630f1d 0x2c3c2b884c3083b 0x2cc386877d0f56 0x20ac467882d068e) (w 0x20743fd88271036 0x5340ad8d2109be 0x95c08386a50ee2 0x20f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(11,544997684231667760),(12,133605294268622),(14,963884132261617799),(17,14429577351),(18,136903090692231),(20,1094484123408851079),(21,111834936590378910347878450),(23,62870636635062723996123271),(25,1035947775492735176),(26,8560226112736668622983),(30,1035928528602734689),(31,896308694488260742),(32,4464634536726639345696),(40,11437526317883374059567),(41,1139534413333717165),(42,968389382095683719),(44,56826413180695670279594071),(47,1094478076094898315),(52,8965964399368870363290),(53,918831641232777354),(59,931007081019862647212843343928),(63,2877773149089082458118),(67,1008920128266493985),(69,9298280542513844240584),(72,792352958149339777471309348896),(73,55315034689386229911437448),(81,139104395862189),(82,7932924208295196278922),(87,616564261504849560192244039702),(88,1121499123834839191),(89,3383424),(90,8855473083357954695207),(94,616567590109677694021916631191),(97,64987511238522682488291475),(98,139104932995244),(99,8966135553199758074039),(100,134155586912370),(101,316950432567858900753363214362),(103,64383048328715367900954771),(106,111834272426527463511351346),(107,98966516703378),(111,117659959230487),(121,133603213631566),(124,117659959230615),(125,13577312604388663763017),(128,1121523313090437255),(129,7261870225915882372859095769604143),(130,12618036865563303231567),(131,133606770180129),(134,138550948626493),(137,6510272537),(141,9187568539678109270162),(142,916146356987535491015058538524),(143,1049465170840576134),(145,76171477315281164759916679),(146,1824007880823758854),(147,2139948428184489377798),(149,8080624278169261228174),(155,8966158071747718054092),(156,8486470643495065673878),(157,129205167022126),(159,128657490829387),(160,111834272426527470155358258),(161,9335147005211651268781),(163,1585337444088872992),(165,1558308699096408090),(166,10470162465),(167,132506722082992),(170,12684796050),(171,1843400),(174,15533194368767754649647),(176,85772108308513),(177,32438814482449),(178,74962293209714411527602344),(180,10201727009),(181,123708950970525),(190,1134969232464142368),(191,190221619183690),(192,222104838832168),(200,13208413748962376736809),(203,1117024664418910255),(204,6125540256393235927987932551790632),(205,100616656707630),(206,102816082436129),(207,118209782186017),(208,9187573050422951600297),(210,824254950284402785),(211,4722929494951983538208),(212,38690090848694060877996064),(213,5111635216467800335646038409986182),(214,12081004585),(216,9298253488474849108029),(219,2596457950851410653267708795551784),(221,34155733468823775514845216),(222,1135039054674198608),(223,75264598429080214484648136),(224,118211393020039),(225,316946806048740053836638593038),(229,1585337444088807456),(230,1094492920777097370),(231,68727060914236),(239,13355924648406880313355),(240,17531343052985563827470346),(241,32038452888361113923944458),(244,70374851756058),(247,8929210537655454359691),(249,16107307057),(252,68727060914235),(255,6368939076971017257972522568499240),(259,136351656902713),(264,15100780689),(265,1135044011469906035),(270,4722848418063392088143),(271,66526963753040),(272,64684246648843011349078095),(293,113806366138407),(295,11806492698165737947153),(299,129),(300,98967926202513),(304,64078972100324597892792456),(305,132506252435616),(306,96723363809133163582980128),(307,127248408177052279909048358),(312,21270163236108662985882585866734747686),(318,626472924402940925382088851629),(321,828762948898177171),(324,133606837543093),(325,99517816004722),(327,576486593578401817),(330,950361788171845811),(336,1116992771736436768),(339,73450914353572713774268550),(340,74962256289190918019350625),(342,56826413324833400894414988),(344,842258351462817825),(345,576522881220214801),(347,815239503753166984),(348,15100780668),(349,62871558931738411075223692),(350,9335142475223409205418),(353,1378133375638200343),(355,4132543599405718667321),(360,1013426475129602081),(361,117276946601783268303298598),(362,824256599686324359),(365,1053962173397598290),(375,74962256289213461229142160),(378,4464621025925676662809),(381,36269877760486248263516184),(382,37480722275687667310362664),(387,846853145309220564801958363154),(391,1121496924475826326),(394,36573585112554983955726376),(397,6368958884011645846577117779017768),(398,576493191252230170),(401,73148867591322213893497014),(414,626472924144785604036578148466),(417,9335142496114465693869),(420,37478951172067865624117276),(427,626471413208890011438665793692),(436,4612231017211802509372),(438,38689869460746877872496654),(444,297137346941367964621597106216),(446,5111781311830584149197006705189038),(448,103375480398456633684475911),(453,4722848418062922276934),(456,38689426612764127604891659),(457,127008023109782),(458,986391134678147211),(459,1139547611231740129),(460,4612194984013179772960),(465,174244678749413909686316129146863970779174),(475,1094498418939273422),(478,27506161805062804009533446),(482,1441220603993653277),(485,1116992773347049504),(488,1058470171944525994),(490,138555177189608),(494,1053962173599563979),(495,131945422250016),(496,8634062630277010899082),(499,114859759901063630058643488),(501,9335174026812032729202),(502,123155503128600),(503,132505379938449),(504,1585403423308906521),(506,6369444173129812637842476311650351),(508,435807185773817442327222927495),(510,1540278906820018198),(512,1540279456911474710),(515,1017933926738837618),(516,1504246261309063182),(517,1504246261309030414),(518,1117015858796429344),(519,576523980329639962),(520,139104933011625),(524,1837530776011939919),(525,1558295504352788506),(526,7464243683368047249288898602934305),(532,123153892966432),(533,132506252378272),(534,123709286916303),(535,1103514961828012178),(537,11142887295272188502030),(542,132506252378321),(543,123709286916241),(545,139104932995253),(546,123708548259985),(548,1085491219280551951),(549,124523824041332732282142752),(550,1080981022584717456),(552,9298276030114432434290),(554,12766200861180407545915),(555,97863179329587),(558,9335174026259458310258),(559,1094502817656922318),(560,1558374127755812890),(561,16175079624),(562,8634062628076712738963),(564,8633859946850014077069),(567,73450877604221746274427030),(571,626472924550613973657986908360),(573,111230473644551595707138096),(576,103372086837130244748140566),(578,576491541783379985),(579,7627107077052457967525339045756980),(580,68722698223645),(585,576519582752784426),(586,1139547609016713330),(588,1121530463741665480),(590,58829979664463),(592,11437373171306787553299),(594,70375254458400),(595,563016481593032760),(596,576491542320398358),(597,576527280542253112),(600,15033630753),(603,8855491099951259574315),(606,1837521980254511180),(608,842266599142613106),(610,118207567519858),(612,1837521980254421017),(613,8965964399369407144070),(615,8264934056631018258465),(616,131951059468320),(620,3539072),(621,3440768),(622,1117024661198209056),(627,13577366650333239574575),(628,12987084355170791514144),(636,124258908258418),(641,1612345298024603689),(646,1008919576698273825),(648,9298240005718076661856),(649,4169450602749730611232),(652,563013731606028348),(653,100949106403997718168330257),(654,1711436585662947388),(657,316947410622438421332469669935),(659,1135011021960126620),(660,1859630),(661,7708172398800220013494626989596701),(662,4722911471756710117408),(663,68723436568618),(664,38690238395604160391544879),(665,8855486620552029077654),(666,576522881690370096),(670,61479310120983581885907971940762877992),(673,9335174031210683621558),(676,9187577560622266007734),(685,136904701313191),(686,9187528014428556943513),(688,1121499123901980838),(694,133605092925590),(695,72845455256526777952116878),(699,36271648864101102483046444),(703,136904701305001),(705,16980385825),(706,4722884455657577693222),(708,68723436552224),(713,38687655585709916623675414),(718,576524531696156754),(722,428),(728,136349643120727),(737,68727262290027),(738,9150512881256066572303),(739,71335257478441286274261039),(740,53330005327897),(741,4722830383870988599310),(757,10469482555),(758,136905372393641),(762,1139547610761625714),(763,1925198),(768,70375254392864),(772,8634112156672665083962),(774,68727597850684),(775,576493741612089370),(777,66524144861216),(779,16980336853),(781,15101198369),(782,1121499123834757255),(790,36272091640008663909163026),(791,37480832969660159670714408),(792,921139219441970303187357696050),(795,66526963695648),(797,1139544311555612853),(799,9335174029561348718773),(800,626472622208523650349258932396),(801,1121528264047263861),(804,599232500292500697545736077446),(808,896306371543924372040243961903),(812,16980385820),(825,8966104024149914738822),(826,9298240005711634169904),(827,133605830647955),(829,7932820613957418115208),(830,4722848401019082522671),(831,563012083009585200),(832,886401642377635721902182555727),(834,8389492795),(835,544997684231733304),(836,8634112154473641828406),(837,175925887369248),(838,12987016787981637378080),(839,614090803521236687585284579360),(840,4464621025927824343072),(841,213856219643910),(842,1139544861982433421),(844,118210990121095),(845,213308745809960),(846,34456525915544702910005266),(847,222652312666118),(848,224851335921670),(849,224853617901608),(850,15033663521),(851,1121530463741853896),(852,563012079788089376),(853,3547451),(854,4722852930459380867114),(855,1121523314298642585),(857,9298212923639857995875),(858,216057524879400),(859,986403230916870298),(860,1058466323049701515),(862,123155772473377),(863,13577380161132188786705),(865,123159933690012),(868,3350817),(869,8966135548799832473746),(870,220455571390504),(872,3187043),(873,179773641162792),(874,131955220553809),(876,164380478373928),(877,8965964399369407094918),(878,164378196393990),(881,1914056233065988110),(882,1414216051008692274),(884,3547439),(885,3186995),(886,213310893555784),(887,96723215973969597569564704),(888,1080965627274182828),(889,11806492730052850417711),(891,11806479219253095694365),(893,3547447),(894,73450582456316567458594962),(895,3383611),(897,1925166),(899,13208332681418425950255),(900,108202661326189092844003375),(901,1441220604195176496),(904,68725987016736),(905,576487143736950822),(907,3547457),(908,218258695880776),(910,222656742391880),(911,563003285842886688),(913,4722830383871055749134),(914,6125438744705404038538038238920710),(915,424),(918,1139547610761617589),(919,3481935),(920,3514703),(921,27506272503542194532073478),(922,3187027),(923,103367400792108542871592982),(924,3449175),(925,3514711),(926,139103255093281),(927,255041945181199821217651351566),(928,3416411),(929,359),(930,576493741612023834),(931,3514715),(932,53330273763357),(933,1139547611231699154),(935,544997681010171936),(936,1099011914909311159),(937,62126433886240),(938,4722884429816101527578),(939,9334894775043940892811),(941,36574175493948582075613232),(942,136904768422005),(943,3449191),(944,8486326530506415587462),(945,16242188488),(947,14429872275),(950,3416427),(951,8929066404873044705419),(952,10470228001),(957,126455515504777),(959,13651153631026661179442),(960,12214804537),(961,4722875446807444709393),(962,76471457997153916479946886),(963,101716906573991),(964,1932092074401251350),(965,126458267345102),(966,1117021357562339383),(967,576527279736946744),(968,33853797224871843798065199),(969,1035951623783432392),(971,1094478076094660755),(973,1441220604195176480),(975,4722830402015615115286),(977,968390482010407111),(979,11806492700365767835677),(980,8633923006042299809964),(982,1139547611231822049),(983,3837386685927263756335),(984,891425033308082321392344514600),(985,599232499111764944048062873734),(987,117657945956491),(988,6125540257300004097690147737665578),(989,1072111387911986396603986739214),(990,1072094761824330511264897974286),(991,563016481458683963),(992,62871780292669494613074056),(993,1441214007192444960),(994,131951059501088),(996,95667176218673),(997,4722848400468722704410),(998,123708950913169),(999,9187320822455069933703),(1003,97315369451552),(1004,108208011521560239842902054),(1007,136905372401833),(1009,133603213631635),(1018,1094475326912929942),(1022,576522878468874272),(1024,91277847448039477437923375),(1025,139104395559032),(1026,9150638968851158327395),(1030,1360182748199043086),(1033,4722848401019082498074),(1047,936862535234707471),(1048,95667175931953),(1049,8855274888140710928435),(1053,8486484158686758821927),(1054,9298280512273448853676),(1055,1932103070121582618),(1059,576524531696025650),(1068,1116994974383554617),(1071,1932087675817869326),(1076,316944992623153177490748727310),(1078,102814740209692),(1081,70372771168288),(1086,9187577553474702426318),(1087,9187577559522016379086),(1093,139104395993248),(1115,133605361377478),(1116,12322934001327489499206),(1117,62870636662092568835793031),(1118,132506251952285),(1119,1711436585663078507),(1120,5903647235703502340231),(1121,9335038907827156017351),(1122,1085480769491648646),(1123,136349643186265),(1124,563013732679901244),(1125,3449209),(1126,1089987120515678387),(1127,139103321661585),(1128,3383599),(1130,83022926962826),(1131,34456525915544702910005271),(1132,3088695),(1133,34456636623030742931537938),(1136,316949223900487379383126261798),(1137,123153892900896),(1138,131951059804241),(1140,132506251927705),(1141,3481959),(1142,59822521210098784730594229708680224808),(1144,38687840053155602192711712),(1145,111829881547431942942285874),(1146,59847953079089831810809991),(1147,16644489273),(1148,116562259992721),(1149,11142297321521979711530),(1150,1441214006924009504),(1151,14363025563),(1152,1080949679992578107),(1153,104581012674759272432328730),(1154,31131758528153741401669642),(1155,11142315338119512449038),(1156,11142887365099632590862),(1157,113648177664733993184927800),(1159,1094477525801844870),(1160,4026925088),(1161,1396182408629731366),(1162,128651249983548),(1165,118211527385238),(1167,139104596893867),(1168,32438814507037),(1169,12987070831177098764368),(1172,6899915547366716153995),(1174,3514721),(1176,132506252288160),(1177,416),(1178,136351656050720),(1179,3449143),(1180,3758489632),(1181,94016633266226),(1182,11806479223651947700256),(1183,102814874558598),(1184,7416298266895443984529),(1185,3416379),(1186,435807790716356108556700885127),(1187,707150362641645626),(1188,123709756678351),(1189,139103322103968),(1190,16980385992),(1191,3481903),(1193,76170591763467142023053466),(1194,3383607),(1195,8929210537655118545042),(1196,1445686270402904086),(1197,1103514964244193426),(1198,500937519657846371587328445181204653269039),(1199,1040432131183337622),(1200,4612194984015663063088),(1201,3416445),(1202,1121529910227468455),(1203,1117015865104793657),(1204,1089999768120098866),(1205,12322933991431280402446),(1206,842269349062525062),(1207,120410953146515),(1208,1139547611231699122),(1209,111230030490289986723242032),(1211,8634112177563386011744),(1212,36271648864106050285371436),(1213,1094477526070411414),(1215,1896072624640409638),(1216,139104933011688),(1217,136904768413849),(1218,8855473096552094556231),(1222,1035930179346415677),(1223,13208413754460270542886),(1224,128650578813027),(1226,8855220860889174868000),(1227,16645005501),(1228,118211795427475),(1229,842274297670213779),(1230,3481969),(1231,3383659),(1232,1094477526070321287),(1233,11806492698715896414225),(1234,16644243513),(1235,3449203),(1236,6494024117452704669832),(1238,1117010917370249273),(1239,932325396946477190),(1240,113809252556943),(1242,73450877464594764998754476),(1243,7674750867052342616200),(1244,139103321653281),(1245,60150102410084754279964678472482504744),(1246,98967926169768),(1247,1013423726350532641),(1248,8633918497494601515146),(1249,10201735201),(1250,1918659564040838266886),(1251,32340684347767820887670790),(1252,138555109056627),(1253,3416435),(1254,11142315338119445266446),(1255,1974318),(1256,123709756219537),(1257,123708950937633),(1258,136349642858551),(1259,9150639005139001606187),(1261,131957099831405),(1263,136905573720217),(1264,11437499272096421175334),(1266,11806461172968749006865),(1267,111225640025575111036100625),(1268,11806425144171730042905),(1271,16643465271),(1272,16980336840),(1273,3481963),(1274,11585073225236054728730),(1279,986403780672577675),(1281,131953073455153),(1282,131951059410991),(1285,118211393167510),(1286,1094495120404332698),(1294,1135044011537268948),(1295,15101288648),(1299,16710967353),(1300,17833685210871661313736710),(1301,1135043461982617789),(1302,100616656593031),(1303,134156727500975),(1308,1094477526070509718),(1309,15101173920),(1310,1094477526070542490),(1312,103916399558813),(1313,133605361377430),(1314,16309305557),(1318,120410617782426),(1319,1094498968359362743),(1323,563003285842837578),(1324,13356005721448725102666),(1327,61057026490673648194666635),(1329,12987052816778052313120),(1330,1035925232752582790),(1332,824251651682672790),(1333,1558298803491651610),(1335,8744666513181148037259),(1339,14430126215),(1343,13577312604388260962351),(1345,8486331036855090659496),(1346,1135039063399170237),(1348,13208413754460270772294),(1352,1080992019110232231),(1355,9298276039463033012434),(1357,100949475365906288218857546),(1358,127008023134415),(1360,599232499111764944048062873743),(1363,168776242905094),(1366,224858516987944),(1368,9003105606939157643476),(1369,195164521971718),(1371,36574175471422334782791712),(1374,8634098644228005576842),(1378,968374537145409671),(1380,118211594117258),(1383,16711614581),(1386,16980181149),(1387,13429788193594314154028),(1388,132503232192657),(1390,8929174493463661822102),(1391,14020088512500852465771),(1394,1089990971021230278),(1396,118210789040281),(1398,14429634631),(1399,198465338834984),(1402,64987585052536518210691208),(1404,1089975025887764626),(1405,8929066404872709161106),(1409,1058449279075721355),(1414,38689869442725882091987023),(1417,1089990971021205705),(1418,1089998118048161993),(1419,1666466566462398514),(1421,1094477526137757862),(1423,14698479773),(1424,15033565217),(1425,8929061901822569136274),(1427,1585329197751590944),(1428,1360149213027319846),(1430,136901614207129),(1433,1090000867967975594),(1437,55616380669045303061651592),(1438,136905506611381),(1440,136904768413865),(1441,6752269527285920612497),(1443,1062978719843696715),(1444,842273747646120104),(1447,8892393620597372199057),(1448,14228791496),(1449,1094478076094898330),(1450,1121529911972421813),(1451,53199119357155448965939336),(1453,1139544862318100653),(1454,73450729886136926427529384),(1455,4206335084795594637352),(1457,1139547611030405333),(1458,9187564044322335940742),(1459,215418191484335433024773701642),(1461,13651153627726985224245),(1462,1089990971021189321),(1466,7707632599821051413454918787891272),(1468,1121529913046376658),(1477,139104932520117),(1483,32038674276311596202786826),(1485,1441220608355901472),(1486,213308745850927),(1487,15101132957),(1488,11806492700365566509081),(1489,222104838873135),(1490,102816485294234),(1491,1121529913046163637),(1492,103366643761299),(1493,10403111055),(1494,1695790),(1495,8486511180284925698087),(1496,11585118260682304167978),(1497,8634058074443668545626),(1499,1049465171377447046),(1502,79170139185167),(1503,113259361722383),(1509,1441290429693100064),(1510,10469777441),(1516,9335169527061702738093),(1517,9335169527061367193780),(1518,134155586650226),(1520,119861130453138),(1521,7416311777694326096007),(1529,1974499),(1533,9335151511563211866284),(1534,138553096478876),(1536,15100805201),(1539,96217066512527),(1540,1892458),(1541,868454),(1542,6494042137350181625991),(1543,788223404620783751),(1547,13577348635934797389872),(1552,13355929156955920621615),(1554,15570763896),(1558,134704335896755),(1561,1049465171444646094),(1566,56825306493165181198278796),(1568,1121514518809747640),(1571,6789217058629136621704),(1572,9187293788211378331784),(1574,1657386792259280913),(1579,13208386729564038815782),(1580,108202698242195238399959087),(1581,599232499111769452597506064552),(1589,9150639029324163661929),(1591,13355924648408021327914),(1592,9298276030114096889970),(1596,968375087236792473),(1599,1974350),(1600,623996742166819330510323900585),(1601,120410953310406),(1604,126451555590243),(1605,9150404784419448447030),(1609,102816485367922),(1611,1099011914909573335),(1612,133605361377415),(1613,515037464498629473723766415502),(1614,134154512908402),(1618,846779546565165170),(1621,1094477526137757831),(1622,6899911046515666509959),(1627,1892430),(1630,136903225057464),(1632,139100906021032),(1634,118209782145048),(1635,115462278168666),(1636,6936818045460759527558),(1637,120410617364555),(1641,126457662332999),(1643,11437499272096421175318),(1644,1139513522210095258),(1645,1094495120404078731),(1650,8486484121854260568154),(1654,9150620988537844391975),(1655,1094502817254269129),(1656,1094495120404390089),(1668,747805852612901954708832616486),(1672,6863017558368784269427),(1675,63145794043468081231188187460934246448),(1679,1914089222441812010),(1680,123708950970513),(1681,123705796829329),(1683,8966135553199758000274),(1685,123709286514833),(1686,34155733450810477590773809),(1687,15053088153034193207368),(1690,891425031574052344718489354278),(1691,11437526291494759424041),(1693,136905506594969),(1695,1089998668676251814),(1696,11585037196439035723823),(1697,623997044361407791257462661287),(1698,139104060121269),(1702,33798608172834084745915700856586253414964740284426),(1704,7261399777570449922909246547361830),(1705,103916131229862),(1707,6752323570481717518472),(1709,9298001285247925452954),(1712,136902688047273),(1714,76473745663672971553325268),(1716,1139547611231322284),(1718,100615582834826),(1720,1116992772810154000),(1721,792356585258722914493660520480),(1723,56524071293056340049674378),(1725,4169401053256681381920),(1726,3099395317540793491503),(1727,1842005785652297757),(1728,16712007737),(1729,139104933027954),(1730,139104932528242),(1733,846779545893945483),(1739,72845418363038630533013646),(1741,1121528812595151032),(1744,9335174031210683146397),(1746,62870046285209169762017416),(1748,26297014516404308202872842),(1749,102816619585650),(1750,126447528566823),(1752,13872496536165609562167),(1754,1085487920746569873),(1757,111829881506892948957519927),(1758,515043810768819082324989821067),(1759,124259109585010),(1760,707145415577936006),(1761,435803256654173686345998860422),(1762,936862535504150543),(1763,108203104088588605979025455),(1764,93698613726899766747914287),(1769,10201341985),(1773,8929075414271926919334),(1775,7563930766829495091339),(1777,1103514962096447634),(1778,120410953375858),(1780,599233709255209296722970951818),(1784,36574323099411523991601192),(1785,1053939631262097546),(1787,1085497266528452713),(1791,8486484144393913065499),(1792,1892398),(1793,842273747645841542),(1799,119857236893723),(1802,73450729886136376067539078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc3be85710839 0x24c40ab441d84ae 0x41c270c15b09bf 0x20440a41078d4a) (w 0x20b438588188a0b 0x147e12b86f28a2b 0x228a290c2570a69 0xb8c0ff453598d6)) (q (w 0x297a0ffc1b304ea 0x17f414c45578102 0xa1614288288533 0xdaa2b8c90f1051) (w 0x95c1b2436b84ae 0xa5e2fe829686cb 0x20a223ec5fd08f9 0x95c32a457b8c72))) (q (q (w 0x165e12b86568b17 0x20a22d1c2570ca5 0x17f423f446d88da 0x11d623a882888ff) (w 0x20a2239c4731051 0x95c2f845b78c22 0x16ee12b866e8b73 0x19aa2f3c2570bdd)) (q (w 0x95c0e545e984ae 0x17be12b866c8397 0x20a22f8c6351051 0xa4441442938526) (w 0xd9e12b83668523 0x20a22f9c2570be5 0x283441445ff92ca 0x151e2fe85468c07)))) (q (q (q (w 0x1292308c5fd1439 0x293c41444a584ae 0x186654b88288c2b 0x20a2254c2570951) (w 0x17f457246299472 0x2ce12b80b28c67 0x1362255c2570955 0x95c26d44d984ae)) (q (w 0xc7612b831c89b7 0x14aa31aca451051 0x17f458a452b84ae 0x191612b8b748c73) (w 0x2c4a327c8b71051 0x2ac441446538bfa 0x195e59e88288cab 0x2c3232ecb5d1051))) (q (q (w 0x17f45b6466984ae 0x19b612b8ba08cd7 0x1eca337c6fd1051 0x17f459146838bfa) (w 0x164e12b85928d2f 0x1dba358cba71051 0x17f455046c18bfa 0xf562fe83d48d9f)) (q (w 0x20a22c2c2570b09 0x95c2ce46d78f2e 0x1b7e4b888288b3b 0x20a2373ca2f1051) (w 0x325c41446f39932 0x180612b86008deb 0x20a237cc5fd17b1 0x1d4441446fd9956))))) (q (q (q (q (w 0x1c1658d88288e03 0x2f6a38dcc811051 0x17f432047218bfa 0x1ca65aa88288c83) (w 0x20a2365c6cb1051 0x95c307472b99b6 0x1d4667888288c1f 0x2cca3acca431051)) (q (w 0x33bc414476b8bfa 0x19f612b867c8edf 0x20a231dc63b1051 0x150c41447759a4e) (w 0x121e12b84868a87 0x1c4a3bbc5fd1a85 0x95c150471384ae 0x1e5e12b89a28543))) (q (q (w 0x1d12391c2570e45 0x95c127474584ae 0x148e12b8522849f 0x1d523d0c25711c1) (w 0x17f462d475584ae 0x1e0e12b87828f67 0x1e3a3dac5fd1bb5 0x95c242478f84ae)) (q (w 0x1f4e70a8828890b 0x23c2154c2570551 0x17f456e47e584ae 0x19262fe86488fcf) (w 0x7ba091c1231051 0x2f441441ef8bfa 0x19de33b8828817b 0x172a00cc0191051)))) (q (q (q (w 0x95c37745cb84ae 0x17e02f88288ddf 0x20a2265c4cb1051 0x3684414406980d2) (w 0x50e0a188288fd3 0x20a23f5c5fd15f1 0x99c4144137826e 0x7a612b81e884cf)) (q (w 0x22a16dc25705b5 0x95c207408b8bfa 0x1fb62fe8d3e881f 0x37a23f7ca3d1051) (w 0x95c3dd47f38bfa 0x1ef612b87bc8f77 0x20a23fbcd651051 0x2604414474b8e96))) (q (q (w 0x1eb63d68828901f 0x1e9a217c5fd085d 0x95c6b947a784ae 0x1e7e12b879e9073) (w 0x20a2249c2570925 0x95c356484596a6 0xa2614488288d5b 0x13a2426c5fd1205)) (q (w 0x17f419144e984ae 0x3ce07988288647 0x46a0d0c1a11051 0x25ec414411b8bfa) (w 0x1b6e36d882890bb 0x19d2437c25712e5 0x95c23d467584ae 0x21c62fe8afa88f7)))))) (q (q (q (q (q (w 0x25a2237c46f1051 0x1f8c41448758bfa 0x211e12b88468fc7 0x20a2339c6731051) (w 0x17f44ad48779342 0xa6014882890f3 0x20a215ec5fd0579 0x17f44ab487b96f2)) (q (w 0x22166b488289103 0x20a20e6c1cd1051 0x95c4ca4887936a 0x21ce12b88729113) (w 0x1afa110c2570441 0x95c3e546bf84ae 0x224e12b890a8f97 0x51a208c4111051))) (q (q (w 0x17f43b1414784ae 0x225e12b88e28ec7 0x162240c5fd0901 0x95c1c8405984ae) (w 0x1f5e12b87d68723 0xa3a0d8c1b11051 0x95c409428f84ae 0x1ff612b87fc9027)) (q (w 0x69a1b6c25706d9 0x6fc41441a784ae 0x21a612b8868837f 0x1da0d4c2570351) (w 0xa9c414407784ae 0x15b62b68828854f 0x6da159c2570565 0x95c04841b784ae)))) (q (q (q (w 0x22762fe8de28123 0x20a2452c5fd1199 0x95c29845498a92 0x32e12b80ca8a63) (w 0x872063c0c71051 0x95c1d1421d84ae 0xd0e2fe83428747 0x14b20e1c2570385)) (q (w 0x95c138452d84ae 0xdf61be882884e3 0x345a1c5c2570715 0xe5c41445fd84ae) (w 0xf9e12b83e6872f 0x10a21dbc3b71051 0x117c414425784ae 0x117e69d88288853))) (q (q (w 0x20a23fac7f51051 0x1f244064107820e 0x203648088568f93 0x31ba414c48b08f9) (w 0x25b419548ab8a76 0x20fc2d246d78dae 0x22c66f283e0907f 0x21ca459c6210b45)) (q (w 0x11ac30848b785d2 0x14ec68f48cd8966 0x218c43288d38e4e 0x1ab4672859a90c7) (w 0x214a432c72713e6 0x308246ec8550b0a 0x237e41188251322 0x179a470c56718ad))))) (q (q (q (q (w 0x352471c5b912f2 0x371c41b40d584ea 0x34b2473c85510a6 0x1e5431848ef884e) (w 0x24065c58d1091e3 0x1f2a254c2750951 0x1ce426d490384ea 0xd6610a83589217)) (q (w 0x17a638789630bd1 0x35fa387c4f30031 0x1f6c25e868b049e 0x129438684bf1022) (w 0x204629286bd0166 0x20ac41082eb0081 0x85435e86790c3e 0x13c427e85c104ba))) (q (q (w 0x1084123873e8083 0x171643587db0b8a 0x111c2fd85650f5d 0x20d444f886b0b8a) (w 0x174c2e8881d112a 0x17ea2e2c5c10b9e 0x1e42b287d1088e 0x223426d886904ce)) (q (w 0xafc4478861175e 0x10546fb855284cf 0xdfc26d821f0ebe 0x17042e98815032a) (w 0x12fc28684a48f5f 0x20240b384a48a1b 0x99c25f850d0f5e 0x174c2e785c5102a)))) (q (q (q (w 0x207402085cd0ba2 0x27c427884fd0b82 0x27544ac86ee8083 0x1af409a80090d32) (w 0x8f412e89bd0656 0x17ec4cb82690d96 0x1bd420380d90172 0x3794259876f0ea2)) (q (w 0xafc4f88bf30082 0x13f42e08183030e 0x160432d404189e2 0x1060208d8313e2) (w 0x85c33182e10121 0x180420a85fb137a 0x1c5c2c08183030e 0x36043eb409189b2))) (q (q (w 0x14362c085c10bf6 0x198c40a82e10f2d 0x14341f787d10ba6 0x27c42c084f50122) (w 0x136438b85c109e2 0x111e2238b4e8123 0x160422386bd0121 0x13f427885c113e2)) (q (w 0x59c44588508123 0x1ffc42c887302b6 0x275c028889889eb 0x13d413a83170cfa) (w 0x205426c86fb0d56 0xcc415f85d30b9a 0x24437c835506a2 0x1b0a020c5cf0082))))))) (q (q (q (q (q (q (w 0x14602086f906aa 0x222c0288ad50d49 0xd5437c405182b6 0x61c1a887208123) (w 0x17161aa86a489eb 0xdd42e885cf04cd 0x17342e086790af6 0x11040b24267902a)) (q (w 0x12aa220c50f0d86 0x20742e98267097e 0x1104415850b0c3e 0x10433c857b04ba) (w 0x14459081830b82 0x170433c857b0856 0x41a215c05102b6 0x146028842b06aa))) (q (q (w 0x10ae0ad888b0b89 0x1be4220c5d10031 0x23dc02080510856 0x56c4454051857e) (w 0x15ee2c084468857 0x2c842e2c5c115aa 0x14621580510d4a 0x1436028850d15a9)) (q (w 0x1442868415112d 0x246048850d8a0e 0x11040e582671039 0x1f5c2b285fb082a) (w 0x232c3a682eb0b46 0x14402084db0166 0x19e430f850b0a0e 0x174c2e083550122)))) (q (q (q (w 0x159462c881c84cf 0x1744223886b0032 0xb8c400834886ab 0x1f6c3cb8247049e) (w 0x1ba43af83551072 0x2b5426c84db0e2e 0x205413388a7113e 0x7f415f86650ba6)) (q (w 0x143409e80510082 0x17342e785c10122 0x93e3d387fa8123 0x1e543b488ed0c61) (w 0xb8c17386cd0d46 0x31bc113836c84cf 0x17442e9884b102a 0x215442782671272))) (q (q (w 0x1440fe86650bc6 0x27cc26d89a70ebe 0x3542220c0410e4e 0x20540ca84478486) (w 0x7f42f189390ba6 0x9b413384db0ebe 0xd4433c861f0c0e 0x7f433285e30882)) (q (w 0x269c3af80510b82 0x11dc619444189b6 0x207438985c70b02 0xffc15e805903a2) (w 0x18f440a819518fe 0xd4433c85d30c3e 0x110429d86091106 0x173432385c1057e))))) (q (q (q (q (w 0xcc443940598082 0x170437c84f510b2 0xaf402c8822857b 0x1d5202cc051057e) (w 0xaf66ff8809066e 0x4842e68bb304cd 0xcdc3d389f505d6 0x1440fe86650bc6)) (q (w 0x1d7c26c86ab0e2e 0x16415e84db134e 0x202a090c0410122 0x173408e44418a76) (w 0x4762e086790c3e 0x1734175844104cd 0x48408e833110e6 0x136c3af89a7057a))) (q (q (w 0x19942f1805904ea 0x104048805103fa 0x2fcc2a440598b9e 0x8f4488411d9b06) (w 0x18d42c6850f029e 0x60c2e78bf30d86 0x16404880510082 0x53e408881c8243)) (q (w 0x4842fa83510239 0x47602c85c1057e 0x4743d689ef10e5 0x1f6a08ec05100b2) (w 0x1d7c44f8355090a 0x1f5c2fd412189b6 0x232c09085a30aca 0x187c028804109b6)))) (q (q (q (w 0x25342e785d3102a 0x17d433c8491087a 0x1642e0811d0662 0x1642fa82bf11ee) (w 0x4862e0811d0662 0x7f42e88019029d 0xafc4b3823d07ca 0x143c1fb816504ba)) (q (w 0x1b0c0c186790922 0x17d404880410242 0x1642e0811d0662 0xfdc0b2823d1272) (w 0x124409086c30a1e 0x47419886790bea 0x104028809100b2 0x311a020c1830b82))) (q (q (w 0x14601d815b1a8a 0x113c22c828b1939 0x1442de867105b6 0x19ec40e84fd103e) (w 0x56c5908ad50076 0x27a028c5d10962 0x27202cc25d00de 0x1640c4825f118a)) (q (w 0xfbc01d85d100a2 0x56c59084b115aa 0x1a942848007000a 0xb241c68dac80a3) (w 0x136401386fb01fa 0x301c460808c8123 0x2740a980671362 0x2441dc411d813e)))))) (q (q (q (q (q (w 0x23dc06c8d450bf2 0x355c15b8c47102e 0x47412d8ad9102a 0xfbc01d8059018a) (w 0x1440ad8b210962 0x1a94284850b06ea 0x2462eb801880a3 0x56208ec4bf0d0d)) (q (w 0x58441041218232 0x22340b38808829f 0x596278873c82c3 0x19bc20380b90eb1) (w 0x22ec6e0809a82cf 0xa2e37d84d884cf 0xd9215ec2eb06cd 0x234a1aac4d90e2e))) (q (q (w 0x80c0f243b98b56 0x10f6477860087ef 0x209a220c0bb1361 0x5343fd882d0dee) (w 0x205427884f30882 0x11de4d78b208883 0x5bc2e888e50c01 0x942d8416f8f8e)) (q (w 0x11ea27ac0091ada 0x209c4a58b290a9a 0x20940ba88e903b6 0xff427a85d70f6e) (w 0x1ce44a787fb0802 0x136c39381630efa 0x36440a82470166 0x207441180bb089e)))) (q (q (q (w 0x11fa0b1c7c71032 0x11fe1ff80f303de 0x2ec23f85df02c5 0x11e20b1cd6d0f9a) (w 0xf5c32f811b0be2 0x6f208dc0830826 0x12345b186610aca 0x46c20a843b11f2)) (q (w 0x136c39c83fd06ee 0x207422785d7104a 0xf4415830502de 0x35b407580d91042) (w 0x100208dc1630176 0x1edc27a81639216 0x2ec22780d90236 0x12fc0b1411b903a))) (q (q (w 0x58e410881d1056 0xae208dc5db0235 0x1c343d58e0f07ce 0x14dc0ad80b303d2) (w 0x383a0b7c81f089e 0x1efc0f4882d0a0e 0x209c34384d3103e 0x20640b7882b134a)) (q (w 0x113c1ff80f30ce6 0x176c4118cc501de 0x46c0e085d1085a 0x177c220841282df) (w 0x18cc05983d70e1a 0x12b421685d102de 0x2ec08d81c10012 0x269417a416f8916))))) (q (q (q (q (w 0x331441384991056 0x123407784b11042 0x174408d816f06e2 0x361416786de837b) (w 0x177c40a86a9105a 0x7042ed82a90a8a 0x1fbc40c85d1104e 0xf64031806108fa)) (q (w 0x5bc258882107ae 0x70400481bd01de 0x1f1a030c11b0176 0x12c4159c8210566) (w 0x174441380ef02de 0x23e4209416f8236 0x1840b782b98106 0x7042568009037a))) (q (q (w 0x215a030c0bb0236 0x1e242d2411b8ffa 0x6f6501868a82df 0x7c01389490255) (w 0x70603080bb01fa 0x12fc5d742cf9642 0x1bec20082c919da 0xb842d284d90e76)) (q (w 0x123c24681170d4e 0xbd622788f9086a 0x123c1ecc6f1022d 0x6c0ad83d88883) (w 0xf6605d80fd01f2 0x3440c481c70069 0x85c220837507b2 0x25c04e83cd00d6)))) (q (q (q (w 0x205c16782f50826 0x3e440e80d902b6 0x7c013801b0006 0x17440e080bb01fa) (w 0x1842ed85df102a 0xd610d80988037 0x10d424686a702c5 0x113c06c812b11f2)) (q (w 0x2ec07e801f004e 0x1842ed85d10382 0x9e1598826803f 0x7042e8801b003e) (w 0x235200dc0bb17c2 0x1594057401f8176 0x148429d819500d7 0xbbc4138a051046))) (q (q (w 0x240768825102e 0x177c20a88f9102a 0x3642ed801f0826 0x379403080bb089e) (w 0x12b423385d10bae 0x1ac415401f8036 0x279c290853b032a 0x209c4728a051046)) (q (w 0x205c41287c71042 0x20542ed80b30efa 0x174400f82b90bbe 0x12b4030844f01b2) (w 0x175c00d8de508ce 0x170c416401f89c6 0x20ac3c0889280d7 0x1e742a286df015f)))))))) (q (q (q (q (q (q (q (w 0x2094413806b0166 0x9a412582ca81f3 0x1bec06c80f901fb 0x175c40b882309b2) (w 0x3f45ee40f980c2 0x3e430f881701b2 0x208c26c86fb0a8a 0x20aa07cc5d700c2)) (q (w 0x23842b282e10cc2 0x20540ca8dc70592 0x209c07c88790bbe 0x1bec41280bb01b2) (w 0x208c26d875f09b2 0x175c00f8061102e 0x253c393401f8ba2 0x7e2ed801e81f3))) (q (q (w 0xdd207ecd830d4d 0xae41e780570576 0x4aa02bc8f90106 0xf8a095c467085a) (w 0x20aa0b1c41307e6 0x208c4138a05002e 0x10dc24685db0d4e 0x10542188439085a)) (q (w 0x235440a812b02c6 0x6c25680bb0bbe 0x1ff200dc5d7003e 0x10b2095c82711ee) (w 0x5e426e41638916 0x58c29b85d102b6 0x18400d800301ea 0x19d20e0c01f0176)))) (q (q (q (w 0x175c2e8801f09e2 0x11f405e8156838f 0x28143318565038e 0x17440bc81090916) (w 0xc07a88150a6e 0x7c05d80610036 0x177c00f81630382 0x7e11d88148037)) (q (w 0x377a05dc47d0031 0x2814484406d80da 0x2ea05ec815177e 0x1a2a084c37309f6) (w 0x674590416383e6 0xbfc65685608383 0x6c1c941c7830e 0x8045cb4217953a))) (q (q (w 0x8ee2af86288437 0x1f3a125cb031991 0x5a443941c7838e 0xc040e281c9012a) (w 0x21dc37e818905c2 0x5241a5834f127e 0x5166528331028a 0x72a0a4c2551819)) (q (w 0x2a142d341cb882e 0xf6c2e683d10656 0x7b46bb425583ea 0x8440b442b383ea) (w 0x12c4167c7710577 0x33e23580ce85df 0x10f217ac3f10fc1 0x90c31742ff86c2))))) (q (q (q (q (w 0x1e9a104c2090492 0x1ec349415f82be 0xef40bf437380fa 0x5fe22c84c30976) (w 0x442141c2831a21 0x3340ba867b0392 0xe4e40688728393 0x1a2c1b381b30635)) (q (w 0x15d20d9c7170d56 0x3e4483431b8ed2 0xef607484b281f3 0xf3620a823d013d) (w 0x1e121e7c17502d5 0xf4600380050252 0x1fba061c4730185 0x2ec5f04145828a))) (q (q (w 0x1fec12389208177 0x205408387c71032 0x20b4123858887b3 0x36f21f1c7c71032) (w 0x2c84258847711f2 0x56c0838b1f09e6 0x7da1f8c0070006 0x1942ef8099041a)) (q (w 0x175c15c80670762 0x7de1eb808311f2 0x2084170865f0551 0x20c43b08c2d1272) (w 0x18400185db0bbe 0x11b40fb83f10ba2 0xffc07983d709d6 0x3cc04483d883ef)))) (q (q (q (w 0x1a54032408987fe 0xa141ab891f14de 0x176c2ef8761185a 0xffc07980030bae) (w 0x17441eb84eb00c2 0x184041808880c3 0x11b41b781f70a2e 0x2422030c3d709d6)) (q (w 0x280c0de870d11a2 0xe7a044c0750106 0x175c04484130bb6 0x1adc58f85df021a) (w 0x3cc001806113e2 0xfc42e8860307fe 0x1861eb84eb08da 0x17442ef83df1029))) (q (q (w 0x13ac23683f10113 0x18427884f30362 0x183c40c406187ae 0x4bc08c84f1021a) (w 0x13e413483ff01e6 0x13942eb85db0a8a 0x1f2c42841b180c2 0x145c3a582a9111e)) (q (w 0x205427c82690362 0x17442ed85df0a8a 0xc1b783710bae 0x184272812f0232) (w 0x21520d8c3ff01e6 0x6f642b885b0732 0x1eac2f787c3115d 0x6f418c86ff0e1a)))))) (q (q (q (q (q (w 0x32427c861f04d2 0x177c2a285d1102a 0x43408381190bae 0x3cc27281b113e2) (w 0x176c030812f07fe 0x226086808880c3 0x22604489d30d49 0xc275801b0d05)) (q (w 0x6c603083d7000e 0x6c20dec2a91041 0x4bc0d841f78bb6 0x22604485df0bb6) (w 0x6f20d8cb211111 0xcc419581eb107a 0x1d6a0d8c0030362 0x22544bb888d0492))) (q (q (w 0x22c15488910a22 0x6c415c83770712 0x6c0018761102a 0x282c50f41b18bb6) (w 0x119c2e881b0837b 0x6f42ed854704aa 0x4d41eb89ff0036 0x177c030808903de)) (q (w 0x6c46184b48113 0xf5c0f789ff0c2e 0x7dc030c08900c2 0x1fec12487488363) (w 0x174441388211032 0x20540d8812f09e2 0x1862ef80610112 0x99441686f70ff5)))) (q (q (q (w 0x13cc0a684d90e2e 0x20542e88a0509e2 0x2c8401340898bbe 0x24f445340278112) (w 0x226454884110aa 0x5ba013c5d1004d 0x2b7c41541b181be 0x20b441388250116)) (q (w 0x2cc3d589f10bb6 0x22020dec5d70ba2 0x6f41b882b90712 0x6f601383d7000e) (w 0x23e469087c112a5 0xc1cf83b106de 0x11b415c85db0c06 0xf5c01381bd09d6))) (q (q (w 0x20740b981b083df 0x145c22281b083ef 0x207422781ef03ee 0xe7c1b7837700c2) (w 0xae42ed86030006 0x9c0de84eb08da 0x9840a741b187ae 0x13f4407812b02b6)) (q (w 0x2edc1d881b109e2 0x6c23682b9073e 0x6f430184eb0bb6 0x1c00180270ba2) (w 0x177c40a806107ae 0xe140068306804f 0x207434d8a290e6a 0x9cc102873b048a))))) (q (q (q (q (w 0x172c3898167053e 0x240c18e88130b4a 0x206441381db032a 0x135440b88251046) (w 0x10c2eb85d10a8a 0x4642ef881500c2 0x9e2ed8027026a 0x8ba030caed131d)) (q (w 0x315a0a7c24700f2 0x1b6c16c41678e86 0x1a1a0d8cdab0dfa 0xbdc34d41bd8b62) (w 0x2e6c4888939068a 0x20720f7c0b30e1a 0xf1c0ef41f78902 0xc5c025831883bf))) (q (q (w 0x9640688c3c8097 0x203c2088532840b 0x9561848116848b 0x2f346e9815b04cd) (w 0xfbc2928b21180e 0xc5a130c5251642 0x24dc3558cd706be 0x99613a84db09b2)) (q (w 0x2442133c27111a5 0x1692065c3470196 0x210a138c37f10be 0x3bc4d242859066) (w 0xb842b28c24853f 0x2cc49c85210896 0xa941d585768573 0x1d34345836b0d1a)))) (q (q (q (w 0x1b5415c43078e1a 0xc2620b86008573 0x17cc2dc820b060d 0x3b401682b68633) (w 0xd5e306882a863b 0x31c212dc25b04c1 0x3b45f1426197e6 0x223c07c885086df)) (q (w 0x6241c789b681f3 0xe26038806f06ea 0x56c0168023012d 0xe3e29b8b208047) (w 0x12c2011c15b0046 0x56c01183998a6e 0xe660ad83988047 0x54e5cf815306dd))) (q (q (w 0x45408780d30711 0x54c590802d063a 0x56c011839901da 0x8c29b86a48047) (w 0x2e7c0a6402382b6 0x54e01183b51642 0x270a18ec2110ee1 0x209a0a9c153005a)) (q (w 0x2ec02a407780ee 0x34c21684f3173e 0x3b40878023000a 0x35c0a9815b059e) (w 0xb3c07682b7021e 0x1560a9800502b6 0x1a6453b810906e9 0x43c06988f9000a))))))) (q (q (q (q (q (q (w 0x12c40a9815b01da 0x8c02a8b210d4a 0x1c8c4838c0a8047 0x27c40a8075047a) (w 0x56c1f7825b012e 0x1a94011800900ce 0x15659084b10076 0x35e39189611815)) (q (w 0x35c03a893b00c9 0x2c8435280670492 0xcc410240d79036 0x155c0e889a9062e) (w 0x15441380d7102a 0x208426c86e90d56 0x19c40c815b04ea 0xec35280230012))) (q (q (w 0x205202acb210962 0x8f43b582a901f2 0x86402c80750102 0xc1404b809f041a) (w 0x45448d8189071a 0x3bc0498b43096a 0x13dc0ad8055102e 0x12c458f803b00ce)) (q (w 0x4bc01381cd1642 0x15635280230012 0x3a40668941163d 0x2c8435284b100aa) (w 0x2060b2882c80ab 0x15404fc4fd1059 0xeb464140558d4a 0x13dc1ba803b012e)))) (q (q (q (w 0x56c033805d07a6 0x35e59086a50962 0x2458f803b0cf5 0x12c4011815b01ae) (w 0x15602a8b210d4a 0x27440a640d789e6 0x15602a80d70ee2 0x1ba420583cd0461)) (q (w 0x35e2d284d90e62 0x5ac00c8653173d 0x2064707875481db 0x41c086819f102e) (w 0x15418e88cf0422 0x1540ad80ec81f3 0x11f207cc0f9029a 0xe2c6044109817e))) (q (q (w 0x207c40d841506ee 0x1541d68023073a 0x54e24584ae821b 0x15408680bb095d) (w 0x12d20a9c10d02a6 0x12c4086815301d2 0x2b54416410d81f2 0x159c3c784cd0f7e)) (q (w 0x1a9441582a911ee 0x14620a9c823104e 0x2d8c41683390c86 0x85c40f802302a6) (w 0x10ec21a88f91042 0x43402a8b211032 0x56c1c740f981f2 0x54e07c861a821b))))) (q (q (q (q (w 0x1d820b5c03d1041 0x40c40b419f8ece 0xb842e88827033e 0x11dc07480cd0222) (w 0x1bec352802302b6 0x20ac26d875f09b2 0x1312081c8151046 0x205c170819513c2)) (q (w 0x3a4066819f0222 0x67e40a802302b6 0x8f4400816b102d 0x19c2eb809b104a) (w 0x2054081819f0012 0x136437486fb0bbe 0x3e4086802302b6 0x208c41588190d4a))) (q (q (w 0x3e408689c302a6 0x43660388148207 0x181a0cfc5cd104d 0x205c13a81911be2) (w 0x2a241bb837b15d2 0x1d7c29d85ad0b5e 0x14ec1e1859909b6 0x8160a98820839b)) (q (w 0x2054102841f032d 0x2094081881b0bb2 0x1db4415881f039a 0x206c41189331396) (w 0x15408182ef1032 0x76c4e741cd904e 0x207c2e688251156 0x206c41189330eda)))) (q (q (q (w 0x40c02a8819039a 0x81607484c4839b 0x15408181cd0031 0x209c30f85c28207) (w 0x2b546cb882d0d4e 0x209401c803b0312 0x56c04185d70f82 0x20e59086a50962)) (q (w 0x117c04182050011 0x14dc25880230032 0x1744045408382b6 0x14dc352866b15aa) (w 0x205a045c08302b6 0x36407782e10952 0x19ec08f86490cc6 0xcc3c5803b0c66))) (q (q (w 0x1a9401180830116 0x56c29b84b11642 0x40c07c881900aa 0x169c2ac88cc8067) (w 0x257c186849d104a 0xd64107809b011a 0x3040ac82b50312 0x44401c844f017e)) (q (w 0x56c33d84b3096a 0x1c01980f90046 0x15440f80cd01d2 0xfcc2ed80191036) (w 0x2b541ba807107f6 0x2504019899900aa 0x19ea041c0cd01d2 0x2c840e484b5007e)))))) (q (q (q (q (q (w 0x3a4011815b0106 0x41c31c8156807f 0xcc02a803f0d4a 0x92412881e2807f) (w 0x148429782030c4e 0x9d43428519039e 0xf542b2855d102e 0x173c41386d50672)) (q (w 0xce4410860d1056 0x24021881f1032 0x2b544168023007e 0x15410b80190c72) (w 0xce0a986a50066 0xbba01fc2591029 0x1746d240338066 0x2c7c004803b0ea2))) (q (q (w 0x4c46f28603077a 0x1a94258802302b6 0x30a021c0331642 0x242b88129019a) (w 0x1a9425880330046 0x20e021809080ab 0x8c03284770031 0xcc09680070086)) (q (w 0x2c84352805500ce 0x3441a5815880cb 0x34c47c80188117 0x26a404b81c5022e) (w 0x7ac02d81890072 0x2c84033808b0086 0x12c43528055025a 0x45a046c15b0066)))) (q (q (q (w 0xf740e288f901a6 0x25601c8097012a 0x6406987a300ad 0x6241a7815900da) (w 0x234032805d012a 0x4b403380830116 0xcc0ad804300aa 0x10e59086a50962)) (q (w 0xab4004812d1b15 0x8c0ad806f069e 0x2c8435284b10066 0x15e195803280ab) (w 0xd5a032c0ef1685 0x12c401c815b04aa 0xd4c41681551642 0x1c02180570662))) (q (q (w 0x1a94096808b0312 0x1540ad80330962 0x208c27e8638800f 0x1c4c33f8195105a) (w 0x12c40ad8065102e 0x10540218b210d4a 0x15e33f882c8087 0x209c069804316a1)) (q (w 0x8f412f81c5022e 0x26a440a8825012e 0x7440f881f500b6 0x22c0c48039000e) (w 0x12c4019815b025a 0x1e02a8b210d4a 0x22c0c48039021d 0x2409480e9019a))))) (q (q (q (q (w 0xcc011815b000e 0x15459086a50962 0x62414380ce800f 0x3344a0803906ea) (w 0x2433d812901d2 0x154003806700e2 0x56c25886a51642 0x26fa003c0330046)) (q (w 0x8e0ad82ef079e 0x11143b14033800e 0xbbc29b83b7029a 0xce019800702b6) (w 0x14dc01984f301d9 0x136a003c00702b6 0xc5a019c3a312fe 0x1a6c16981d30582))) (q (q (w 0xb8c1af87bd06e6 0xe6374836305ce 0x10e0df8371026d 0x3e00780110b09) (w 0x22da008c1e71029 0x9a422b40558672 0x16e0ca87090596 0x1a2a032c3350f71)) (q (w 0x13f4403406d866a 0x1c6236887a80df 0x208c40d8669103d 0xd740ff4083903a) (w 0x23dc34888268117 0x69c416408d9056 0x20ac47b811c812b 0x26e5ce81ee812f)))) (q (q (q (w 0x207c41284590939 0x22c3cd40bf903a 0x250c059870d0b12 0x7e4416408b9266) (w 0x33619c82a08187 0x1a2c1b382531ae1 0x336066882c819f 0x1502069c23f0365)) (q (w 0x9a416240e99566 0x8cc25b823081db 0x40e17c815e81f3 0x34e26c80d30b11) (w 0x43e20f83070be5 0x1a8c088c4c9028d 0x15ba08bc1cb05e2 0x43a08fc1731b6a))) (q (q (w 0x1c34036810f8efa 0x4a6432886280db 0x12cc3f3818b00c1 0x4b613c890480c3) (w 0x166a09bc6d3070d 0x124a0a3c1d70b66 0x18c4189859b15ae 0xcd435187790f32)) (q (w 0x54e26d89a70666 0x54c0da81af02cd 0x56629d88731272 0x17cc0afc20b05f9) (w 0xbcc17b835d182e 0x17a41b341a78ace 0x5dc69541af8b52 0x1be278806e8367))))))))) (q (q (q (q (q (q (q (q (w 0x6fe3518799090d 0x20520e2c8cf040d 0xd144884085810a 0x2074261841c8393) (w 0x9441b541cd800e 0x360c43f41d785ce 0x360c43e41e39bca 0x22c45441e79bca)) (q (w 0x7be29788a083d7 0x2cc3be83191221 0x3794277804283ff 0x8162f8865e8087) (w 0x1594105c3770fd9 0x1094300420d8316 0x9bc19d867c842f 0x9661dc82668433))) (q (q (w 0x3ec1e0873303d1 0x2cc3be85ab14d6 0x271a07dc5a50e8e 0x9dc1368259070a) (w 0x239c16588dd0ad6 0x215441b8853032a 0x7a626d875f126e 0x180212cc00d00fd)) (q (w 0x11c41de425b8daa 0x38c02d816e84bf 0x1c241c884a101d2 0x1bec2c7819506fe) (w 0x9be26d875f09b2 0xab62d2892d09d1 0xa5636f82950e95 0x182c2278ccb0925)))) (q (q (q (w 0x1c1a15ac4db134e 0x2efc39142b7930a 0x16a45a342f1940a 0x98c5fe815685fb) (w 0x177405e4263917a 0x68e0d18814817b 0x20520f8c1f11029 0x88c2f042398472)) (q (w 0x8de11b8814860f 0x197211ac2351029 0x88c341430d8446 0xc6636088148627) (w 0x205218ec2230d9d 0x1b9c40a433b981e 0xd5e56288148697 0x2a0a1acc22316c9))) (q (q (w 0x88c3d9436f8446 0xe1e11187d286f7 0x1dea1c4c22314c9 0x1a440a438b8446) (w 0xe3611189c080d3 0x20521c7c22308d1 0x6ac40a40a5814a 0xe6611187a88357)) (q (w 0x20521cfc22308c9 0x88c6f943a39252 0xe561ca8814875b 0x221a0cec19d1029) (w 0x251440a43b58446 0x4e61118138876f 0x2052153c2a71029 0x88c1be43438686))))) (q (q (q (q (w 0x88e11187c886fb 0x20520d2c1a51029 0x1b5c40a43bd92da 0x7060e088148783) (w 0x20720a4c1491029 0x9bc2fb43c7800e 0x934155818084df 0x168c15e82170e3a)) (q (w 0x131c266836b03ae 0x1a1c386879d078e 0x209c2b380b3023a 0x20ac41182bf11ee) (w 0x8b208ec5cd1042 0xcc37481d30482 0xce0ca856709b2 0x9441268333037d))) (q (q (w 0x2cc30988730f3a 0xce443941bf85d6 0x8b62508038842f 0x21cc120c3370cb1) (w 0x47406682bf11ee 0x209a066c2bf1032 0x37c019810711d2 0x136437d82c913c2)) (q (w 0xf1c0038195057e 0x208c47b8703019a 0x4742c782bf1032 0x2c5c61940339056) (w 0x2212066c6630cbe 0x6206fc7e908be 0x38c392411d83ce 0x79e0ca82cb0942)))) (q (q (q (w 0x1c8c47d80470435 0x79c29e421b90a6 0xa9410d8275066a 0x9243a981d70ffa) (w 0x1bec37480b30e1a 0x79e26d89a709b2 0x9463fe82e11b09 0x1594290815f0bcd)) (q (w 0x2cc3be86651b02 0x75c3fe82a50492 0x57e059870d0ea6 0x207425080e30d25) (w 0xb4c1c882e1019a 0x219c14289e10596 0x57c44d8857016a 0x136437d86e9057e))) (q (q (w 0x226a0afc4db134e 0x47440e8251056e 0x175c0af83eb0a72 0x136c3af858f057e) (w 0x208a0afc0330e06 0x29c36e42859b92 0x11c006820103ca 0x23ec4f082c50592)) (q (w 0x14f20f2c1950e46 0xcd44f08333031a 0x147c0f2885304ea 0x74c29e42b78492) (w 0x79428f4391862e 0xbf454d41e58492 0xbf6428884b14fe 0x12840e98b670595)))))) (q (q (q (q (q (w 0xb9c17182fd04ea 0x23ec02381d103ca 0x151c2c781950e46 0xb8c1c842fd8492) (w 0x9d415b835f05ce 0x191c2c782fd10a6 0xbf61e386650066 0x2d4433822d13c1)) (q (w 0x1c3415f82fd10ae 0x1bec37480b30efa 0x169439884d90d56 0xf1c38184db134e) (w 0x206a05ac5d702be 0xf1c26d875f0e12 0x5b406f83ec845b 0x14e4116888d02c2))) (q (q (w 0x2d401982bf07d6 0x2d6381815f0bae 0xb8440e85d70199 0x191c2c787fd03ce) (w 0xcc26d89a70cca 0x1c0c40c8275104e 0x75c171821a819b 0x215c08d82490ea6)) (q (w 0x136437480b30e1a 0xb2c006869282bf 0x1a6c0ca87230942 0x12c18b81d30a7a) (w 0xadc1af82e705c6 0x3613a83c70492 0x33605a85830199 0x14dc0ad87fd0725)))) (q (q (q (w 0x203c17085070766 0x1c0c0668d8501fa 0x1d72019c033016a 0x113c2a988470aca) (w 0x36425a84b306ee 0x1d7c26c86fb0596 0x22c41640b589b6 0x22e40c80330b1e)) (q (w 0xcc066c17d104d 0x22e2c7808b02be 0x65405ac0b51039 0x1aa417088a103ce) (w 0x3f613a86470ffa 0x175c25080391035 0x208c40c8285032a 0x1aac37d808b078e))) (q (q (w 0x1a4a01cc70309b2 0xb2c25080e30096 0x96c410404b85a6 0x57e06688188117) (w 0x1f82019c0330e06 0xce402a816313a2 0x9bc40c4055905a 0xcc1e380391046)) (q (w 0x29c16440338e06 0x5861028d9a8073 0x312019c5cd0065 0xf9c416416d8082) (w 0x236046882082fb 0x1bec35583f50e15 0xb2a0e9c3390e2e 0xca102c0e30326))))) (q (q (q (q (w 0x62c10540338baa 0x8c4106840a8417 0x86e5d6808a841b 0x207c04081f9104d) (w 0x208c40c853b1b76 0x269c10d83c7104a 0x13c4040c03309b6 0x20b419c816283f3)) (q (w 0x2cc386805482c7 0x1560fc88190102 0x187c40e866b0d4d 0x1b920fcc60711e6) (w 0x207a116c81f0a0e 0x1aac11641f983f2 0x9d402a808109b2 0x7e44e4422d9032))) (q (q (w 0x269c411853b0c0e 0x15413a81eb09b6 0x7e640c8033045a 0x136c4d382750281) (w 0x187c43e89c884b7 0x96c3058607089e 0x9d426d89a71912 0x8b402a81f903d6)) (q (w 0x206202ac8190066 0x269c27883c701aa 0x154040803309b6 0x2094061882680ab) (w 0x15406ac8190103 0x9dc47840558066 0x3c0f5c9c70d9a 0xb8c07c8b290402)))) (q (q (q (w 0x6542b3856b0f86 0x239c42a88570236 0x1c3415f88530c12 0x1d7c26c86e90166) (w 0x15401984db134e 0x65417080b48237 0x228c44c82b703ce 0x9d437d80b30e1a)) (q (w 0x136c02a811b134e 0x191c01984d90dd2 0x154451874f114e 0xd744f040b58066) (w 0x9d433e81951002 0x49427e883a83cf 0x75c59481810326 0xcd40f3889b131a))) (q (q (w 0x76c481867d0666 0xafc08d8275016a 0x1bec37480b30e1a 0x2d6332805509b2) (w 0x271c30582a30b39 0x38c0708b290946 0x7a40ca87070ad6 0x1824473885510ae)) (q (w 0x136437482bf10a6 0xcc26d89a70ebe 0xbac0f2411b80aa 0x1c344518899001a) (w 0x1aac37d86e90166 0xcc26d89a709b2 0xf1c08d866500aa 0x79c411400d816a))))))) (q (q (q (q (q (q (w 0x2d41e3811b001a 0x15426c86fb0dd2 0x1d4209884a801b 0xddc1dd8405082a) (w 0x1c1c52c84e701f2 0x215442b885b032a 0x2cc3be88530c12 0x136c3af84d90dd2)) (q (w 0x15401989330eda 0x3f404440b5801a 0x2cc38682bf1146 0x2d400680550066) (w 0x76c0f381ee8113 0x12c1e340f984ea 0x2240e98339032a 0x9d407c88a91132))) (q (q (w 0x1aac02a800d016a 0xcc26c86e90df6 0x32025ce01001b 0x1b440d40558bb6) (w 0x152c12480551042 0x12c09586470166 0x209c40c82bf001a 0x209c1208752801b)) (q (w 0x57c025800d1032 0xd14471400d8096 0x6344e240558b56 0x2ca4199833501c2) (w 0x240c33e804504ca 0x1ba4412843303b6 0x136437d8275040a 0x209c12483c70066)))) (q (q (q (w 0x36006804b1032 0x1b7c14a82af0c7d 0x12e0068033057e 0x1f0c38a892d164d) (w 0x17d42d4851280db 0x238a036c06d0662 0x2cc17183450efa 0x1d3c12487fd0ea6)) (q (w 0x1eac32287108113 0x19fc0598427084a 0x2d62d5874f0492 0x19941a481fd17f5) (w 0x10940db40f98662 0x2b542be880e81fb 0x108c2ca84088237 0x1e60a786bf00f2))) (q (q (w 0x208c4158567037d 0x209c00686651032 0x208404b8822824b 0x209c09282bf078e) (w 0xccc17f8938812f 0xa8447b882b098e 0xafc40c8821011a 0x380404b408d904e)) (q (w 0x30842f2821e824b 0xcd434d86d10a7e 0x36c428f85730666 0xafc410882b11ee) (w 0x2cc3ce870d078e 0x206409289330eda 0x209400680970a96 0x2364138033011a))))) (q (q (q (q (w 0x25e0258e010a89 0x206a092c08d0066 0x1b6410882700da 0x8241b282c10e25) (w 0x17d41988d4104d6 0x1db461085a907d2 0x24cc249870d0d56 0x20940ed80b309b2)) (q (w 0x2340258539024a 0x206400680330cca 0x23601988190102 0x137415081b30bd5) (w 0x23415f84ff1032 0x20b204bc033012e 0x25c06a4125842e 0xafc09540978066))) (q (q (w 0xe5c2a2414f812e 0xcc046800d0096 0x25c40c80cd029e 0xcc06a808d0b06) (w 0x272025c9cf001b 0xec2e5817300ea 0x2b541f78823118e 0x8f428485cf094a)) (q (w 0x1e9c49c87c70ff6 0x20ac15f88f713ca 0x2cc386881903b6 0xcc006804b104a) (w 0xee006882100a2 0xec21587a70cb1 0x206447b80b30e1a 0x273201dc00d057e)))) (q (q (q (w 0x2e7413982c106e6 0x136437489110cfa 0x2bbc2bc408d85c6 0x75411f88fa812f) (w 0x64e0f18018829f 0x32020c0411005 0x235a01dc03b02da 0xb1416483410486)) (q (w 0x2cc38683671272 0x20b20d9c4d90df6 0x23440d41b78076 0x1744006408d904a) (w 0x6dc19c879b011a 0x206401980b30e1a 0xdcc12c408d8096 0x9cc5ce80450592))) (q (q (w 0x6542e5881306c6 0xce4298852f1762 0x2c844168823011e 0x76c26c86ab0df6) (w 0xec41288190096 0x32019c08d0066 0x2340ad803b04c6 0x6d438940338066)) (q (w 0xee176818d0f1e 0x32022caad0635 0x2082006c0330b9e 0xce4138819012a) (w 0x912025c00d102d 0xf3c3fd408d8036 0x7cc283847a812b 0x6de4138567029a)))))) (q (q (q (q (q (w 0x4520b5c08702d5 0x239401680eb02e6 0x1fec28388210552 0x5c49082e1134a) (w 0x208c12487fd019a 0x2eb4413882b1032 0x252c23d41158096 0x208c124816b0ace)) (q (w 0x1df40ad88271056 0x175c02581150166 0x19208ac5d1175a 0x1d4c3fe86e90666) (w 0x452032c24909b2 0x13f43fd41158bb6 0x2eb43a98819066e 0x57e5d6815f104e))) (q (q (w 0x63c4e583c91a99 0x24cc24982a5066a 0x76c49c89110e26 0x264440f88250492) (w 0x199440c88271046 0x2eb42eb81150c8e 0xce019815f82be 0x209c35482511059)) (q (w 0x2eb408a80331032 0x15615280548067 0x2414884750929 0x192012c025004e) (w 0x2064413882503b6 0x175c00680330a96 0x282c3534033975a 0x15143a586550036)))) (q (q (q (w 0x942ed8d8309fe 0x5ae2a580648037 0x340b5815f0199 0x175c41281db104e) (w 0x3320afc819175a 0xcc40c815f0036 0x2eb42eb804b022a 0x76c1dc88268037)) (q (w 0x2eb42eb8819104a 0x2d8c3fb4033905a 0xc146c24025804a 0x208c4808032819b) (w 0x62c02584b1060a 0x206441281db0e26 0x9242eb81150036 0xce2ed8bad104e))) (q (q (w 0x1c2a280250185 0xcc2ed8825104e 0x175c00d81150096 0x174400d80231032) (w 0x9619c80d28037 0xce118820b0815 0x6c40d841f0c01 0x3442061c821104e)) (q (w 0x289c29040d38316 0x1a5a08ac2490ffa 0x59c40e818b12de 0x206c38188250d02) (w 0x209c411882b0ace 0x6c025872711d6 0x233c13c802a82bf 0x20c00985b102fe))))) (q (q (q (q (w 0x1840fb881d0fb2 0x1d04061815f103e 0x1c9c47589331396 0x1f1c02585a50e76) (w 0x206c4158567189a 0x206441180b30efa 0x1da009c8270036 0x331417c810300de)) (q (w 0x1c0c4128681103a 0x206c41580c30a4a 0x2cc3ce870d104e 0x1c9c47588191046) (w 0xae009801b0096 0x331408182110ff5 0x4c06c802b03ee 0x1df439d8c4d0f8e))) (q (q (w 0x2cc2d285670e1a 0x20ac40c881b104e 0x12c00d80c31046 0xae00d881a8027) (w 0x136438b84f102f9 0x30c40c80b30f56 0x161441240618026 0xddc0c5870300df)) (q (w 0x12c25984b50fce 0x20b4295881e8207 0x18420afc8190ff6 0x57c28088291866) (w 0x20620afc01b0186 0x57c381850708aa 0x1aac3a3810301e2 0x2cc26c85a50f56)))) (q (q (q (w 0x30c009801b0096 0x93a030c82300c2 0x153c2b2866305c2 0x209429d802b06fe) (w 0x1c5c39388eb0422 0x34a015c70309b2 0x334c2c28b8b05c2 0x1c5c412816309a2)) (q (w 0x2064015801b09b2 0x12c3818061103a 0x4e41180c30026 0x30c40c84f10101) (w 0x68c16b402b8e06 0x18600d80188097 0x20641589a50379 0x204069c44502ad))) (q (q (w 0x1f1c030881d01e3 0x1c9c2b3899d189a 0x30c415881b104e 0x40e01580130036) (w 0x186015801300c1 0x18406a84ff0fed 0xac08187030a8a 0x4e41180c30026)) (q (w 0x25aa015c0d30f8d 0x1f1c43782230a9a 0xcdc3fd8211177e 0x206c41382490ea6) (w 0x253c39788191046 0x6c0618727133a 0x18670080138026 0x152c03281db1811)))))))) (q (q (q (q (q (q (w 0x4c030800d1032 0x70c3e34013904e 0x1c0c0fd801e80c3 0x43401f81a5076e) (w 0xb404980050006 0x56c006881701d6 0x2c8436a82a9032e 0x205c41084b10d4a)) (q (w 0x20ac00d8013001a 0x208c07883c6807f 0x6da032c03f0026 0x1c9c040899d01a6) (w 0x4c41583c70e06 0x18201fc03f1046 0x924032881b177e 0x334c4118567007e))) (q (q (w 0x6c4158013078e 0xbcc1998354807f 0x14842d785730332 0x38041248a7f03b6) (w 0x2094393899d129e 0x3441086d50baa 0x6c40d88191056 0xfa030c03f0a96)) (q (w 0x141c28a40658baa 0x2cc3868771134a 0xce42fe40c38026 0x233c416851513b6) (w 0x1c3470082490186 0x24cc059899d12c6 0x20ac03080650e4e 0x2f2030c03f1032)))) (q (q (q (w 0x1840328727129e 0xfe413801b007e 0xa0c2b2889d0cc1 0x14ec0c5854f05ae) (w 0xc1438188250b0a 0x23ac40d837f0962 0x6c1e388230e4e 0x340098817007e)) (q (w 0x3ac0d182dc80c3 0x34066881680cb 0xce456788c8817b 0xc1440c80bd105a) (w 0x205c38188250962 0xfc0308013001a 0xf6c09784ea80c3 0x1cdc0b7881f089e))) (q (q (w 0x205c189800901b2 0x206c1bf86a5001a 0x208c2d2873b0036 0x24c1bd40bd878e) (w 0x56c075802d145a 0x27a061c00d102e 0x1cdc0ed881f0772 0xc4c05e80d9104a)) (q (w 0x3440b88190d4a 0x169439d801b1036 0x2cea04fc3c71046 0x27c14180e70716) (w 0x12c418286a50186 0x133a04fc00d102e 0x4a05ec38b0712 0x27e030803f013e))))) (q (q (q (q (w 0xe2c05e807501ad 0x208c1bf815b0316 0x2a6c41040bd878e 0x46426b8cc68187) (w 0x361441683390c1e 0x364134816f089e 0x12c418282dd05ae 0x3561dd83c706fe)) (q (w 0x20942d385a914fd 0x7440ed85391042 0xdfc40c8b290aaa 0x35e1e3801b1036) (w 0xeec06b818b01a9 0x23ac030809f0186 0x1c9c4ce894f0e5e 0xf1c40d88191046))) (q (q (w 0xfc0068013102e 0x124469540618036 0x27e691877113be 0x205c01f815b00c2) (w 0xdd2030c00d0026 0xc142268cbd1476 0x6c59081690a6e 0x4c40b803f02b6)) (q (w 0x380403040c3801a 0x18206ac0c3104e 0x35e41380c30baa 0x9a403381210f95) (w 0xb5c14180d10012 0x2ca40c587b51a22 0x40406b882503b6 0x1a94061806102b6)))) (q (q (q (w 0x205c25883051032 0x1c9c4a780d5001a 0x19e01f8013104e 0x1dcc35583391a81) (w 0x33441685391842 0x209400688170962 0x2572068c2691032 0x207c328899f0efa)) (q (w 0xe6c2b18b1f0aca 0x1c16b80d10d5e 0xc1400d881b1032 0x20942d5810101aa) (w 0x19c066882d01ae 0x30c41380610d4a 0xfc00688170962 0x187c45f40d18026))) (q (q (w 0x207c58f857d0cc2 0x1b843b689630ca2 0x76c068818b1652 0x206c40c80d7104a) (w 0x20b406a83050036 0x1843528067019a 0x205c25880c3104e 0x27c009803f001a)) (q (w 0x205c01f815b0186 0x2d5a009c00d0026 0x2b6416a8189063a 0x24c00282990026) (w 0x3440b802d01d6 0x3440b803d139e 0x20ac00988e91042 0x14b42b6881c807f)))))) (q (q (q (q (q (w 0x186009841507de 0x2740c4802114d1 0x2b6401f806100b2 0xf401680eb0126) (w 0x20ac00988e91042 0x4a010c00d102e 0x492010c0210b9e 0x95a01fc8190a0e)) (q (w 0xfc02cc821118e 0x162010c021134a 0x86010817302ee 0xc5201fc9cf0025) (w 0x103417982f7066a 0x20ac24283091222 0x206c4108421048e 0x16640c801b0f8e))) (q (q (w 0x16447489a50909 0x843e38013007e 0x1660bc84de8043 0x18dc25284171a5d) (w 0x1a8c02c882114c6 0xbdc123823f0f8e 0x21cc488892d05e6 0xcdc41580130b4a)) (q (w 0x269400d881b1032 0x843fd833710e6 0x1d12010c03f1032 0x8bc1388361009a) (w 0x1aec00081d900f6 0x1ba408280a901ca 0x169426c879f0e76 0x12fc00583c7001a)))) (q (q (q (w 0x205c4158821007a 0x6c40d8819001a 0x208c01f8021078e 0x8400984e101fe) (w 0x187c5f986548003 0x13cc28080830956 0x12c43b889a50b62 0xf1c41580130002)) (q (w 0x173c00d8021000e 0x4e416e40018026 0x84a010c3050fbe 0x6c3c9870f0a0e) (w 0xa74317403d8026 0x167c0a983bf0cfa 0x237c0ed81590a06 0x17340fe88251322))) (q (q (w 0x4c2f18665018a 0x208c40d88190c8e 0x1c9c47589330eda 0x3314010404d8036) (w 0x8fc08b40218fc2 0x64a030c5890f36 0x1c34030882d009a 0x1694059828f125a)) (q (w 0x8400d881b1032 0x40068817007e 0x1e4a030c8210026 0x6c009804d0426) (w 0xb8430f81ae80cf 0x5ec331865b0af6 0xf421481890672 0x195c131882d0f26))))) (q (q (q (w 0x1842f680670326 0x6c01f802101fe 0x3440b88190026 0x77c09640218002) (w 0x86433e8585007b 0x8fc2e688251322 0x13441683390b12 0x24cc3b688190026)) (q (w 0x206c0008cd3007e 0x8440e88230036 0x17344f88454809b 0x3142e085c50af6) (w 0x206400080130036 0x12e4163855280c3 0x12943cd81cb044a 0x1844168589004a))) (q (q (w 0xfc28d87c7009a 0x206400985e3001a 0x207466988231036 0x1d04059874d0e1a) (w 0x1c9c475872f1266 0x1552030c01b0042 0x76c112866d16be 0x943f0823f0486)) (q (w 0xf8c41680590b12 0x208401f804d0f5a 0x1c9c38688eb00c2 0x8440e8cd30166) (w 0x6c00688191046 0x10c0010026 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031802),(3,1761313),(6,1523767),(7,517972787932028935),(8,102815948431406),(9,1966266),(11,544997684231667760),(12,119861197521010),(13,1695930),(14,963884132261617799),(15,792727004046802990),(16,15436562464),(17,15101190177),(19,14698537099),(20,896319142465953906),(21,15100747792),(23,62870636635062723996123271),(25,55501394686194538435812637581943103502),(26,62871116281949231200190600),(28,11437233557519047376915),(29,4464508412844644319273),(30,4036591428603340194783710243632796769571930151),(31,1523758),(32,139104395132983),(33,9187519003931036016754),(34,37783064406563713448386600),(37,828762948696596526),(40,139104395984929),(41,1139534413333717165),(42,7464236255425580095622086169927728),(43,1134969235685638192),(45,7261870192064704909931283600498710),(47,846779546564911218),(50,828762947018874926),(52,6936818037214422122542),(53,138546250653803),(54,626472924366119504719546540064),(55,1053905541636079654),(56,1121520566727778418),(59,113648325319812956455591992),(60,911224825362320089969479507985),(63,2877773149089082458118),(64,1116976278055739479),(65,8486484176286730051672),(66,79724190687278),(67,1008920128266493985),(68,37783101313562658608635936),(69,131956429406240),(70,626472924366146531271623958642),(72,129207247757426),(74,123708950913052),(75,36271907132028932963270696),(77,14315236417675976892448),(81,139104395862189),(82,7932924208294592069678),(87,13873068562593222656113),(88,1121499123834839191),(89,413),(90,309519468376650184804752810016),(93,981901281160970386),(94,4665508856455487203140786830303265),(95,1053962173934362703),(98,139104932995244),(99,8338910223695779127410),(100,134155586912370),(101,563003281882980378),(103,96723215973965198516518944),(105,15100747921),(111,9335174026807401980018),(116,4206335084793312657414),(118,1396214294534086694),(121,102816619053134),(124,5132053817007226410688518497304604),(125,20771479611374824978884572582181421062),(126,2535600816102105202746825281765416),(128,1121523313090437255),(131,10469916705),(132,981901281160552563),(135,8356649896469834682729152039452704),(136,15054128484547243016217),(137,6510272537),(138,1121458434991317024),(139,871539107022875661303279779865),(141,1139547610425827442),(142,9335174024062515658866),(143,72845861084894750026375310),(145,76171477238698530349047922),(147,2139948428184489377798),(148,579425459663894030720105799722),(149,1117024661197414432),(155,212949263467218823329530314758),(157,129205167022126),(159,128657490829387),(160,111834272426527470155358258),(161,9335110950026084720754),(162,842273747042017394),(163,13356005718149585920045),(164,6383339152709354840110),(165,1558308699096408090),(166,10470162465),(167,11142315362309238022189),(170,12684796050),(174,15533194368767754649647),(176,1121528812058116210),(178,16980336673),(180,10201727009),(182,139104932995127),(192,222104838832168),(200,13208413748962376736809),(201,9335174030109829611634),(203,1117024664418910255),(205,100616656707630),(206,102814068359201),(207,1925232),(208,9187518983037898793074),(209,100616522227758),(211,911161350079068966706804662329),(212,4464621025927287398432),(213,5111635216467800313120342752149550),(214,12081004585),(216,846779546632380530),(217,2535583468316906537168282895826976),(219,911196413097306375661424533537),(221,34155733468823775514845216),(224,123157852045345),(226,9335169517711894126649),(227,1121499123834781831),(228,68722698330144),(229,1585320400450592800),(230,544997682620997665),(231,68727060914236),(235,1441214006856851488),(240,17531343052985563827470346),(242,53175408126124311449108911534423597103),(245,33798608172834084827045338062267115496124772057094),(248,102815813951534),(255,297139765346468063436345835552),(259,136351656902713),(260,4575283464424284102703),(262,55501394683683599139538171311887343630),(264,15100780689),(268,4612203991212367454255),(269,131956428095520),(270,481935193746874447),(271,66526963753040),(272,7896026202250874249295),(273,11142482000992471924750),(282,11879669806),(283,11476983854),(284,11476787246),(285,8523418181985845297266),(293,71031328720404924974973062),(296,9335173960283994841120),(298,9187239745015581409416),(299,15033106464),(303,120410952900755),(304,9298276038360434098290),(305,138554640179360),(307,307043890308155370335036063782),(318,626472924402940925382088851629),(324,132503701987442),(325,311),(327,25841274978329),(329,102816350888050),(331,819754100241612915),(335,1117010917370028089),(336,136351656149024),(339,71031291678273249297186862),(340,9150666050926625734753),(342,66526963752992),(344,842258351462817825),(345,71031291813405979613388946),(346,66194370739048437453832234),(348,8855364959032740020256),(349,123705595461665),(350,1441218405239021600),(353,1378133375638200343),(359,15100739617),(360,1013426475129602081),(365,128657491869778),(375,1245217),(376,8855364976075572961327),(378,1585403423309889568),(381,36269877760486248263516184),(387,1080992568866095151),(388,53331616178208),(390,69520134538887692943245359),(391,1121496924475826326),(396,6899902023371278147630),(401,72544293987523164351414387),(413,765704855117422638),(414,626472924144785604036578148466),(417,9335065914029139451950),(421,134152364900398),(426,4026990640),(427,968374537145081902),(428,9187564044321865908271),(435,175925887434784),(436,4612231017211802509372),(437,175925618933792),(438,4243233078744281899022),(439,8486331036855090610223),(441,1751943688910684175),(444,297137346941367964621597106216),(446,5111781309110353287455068073639983),(448,103375480398456633684475911),(451,69520134534365949092315183),(452,1035925232282550319),(453,126455045496879),(454,8633918497493259206703),(455,8633846428353745231919),(458,986391134677852206),(459,1139547610426384498),(460,8633923006042299793455),(463,8634062628076712517679),(465,6899915547366313254958),(470,1053939631060500527),(474,70729097265501268687601711),(476,4612203994514123972650),(478,842267148361449518),(480,6936818029516498550830),(482,1441220603993653277),(483,704545),(485,1116992773347049504),(488,1139513522344140947),(490,138555177107571),(496,8634062630277010899082),(501,9335174026812032729202),(503,132505379938449),(507,10994750418568285085706),(508,435807185773817442327222927495),(510,1540278906820018198),(512,1540279456911474710),(515,1017933926738837618),(519,63228026216474),(520,139104932405362),(524,1837530776011939919),(525,1558295504352788506),(535,1103481976277581939),(543,123709286916241),(545,139104932995253),(547,59485386977857125768472550465236992038),(548,1085491219280551951),(552,9298276030114432434290),(558,9335174026259458310258),(559,136901345615986),(560,1558374127755812890),(561,16175079624),(567,70730241089731879131857010),(570,120410684416114),(571,8265073670418691309601),(574,981901281160478835),(580,68722698223645),(585,58830449360938),(594,6510280736),(595,563016481593032760),(597,66528238829624),(600,15033630753),(606,1837521980254511180),(608,842266599142613106),(613,6936818045460960821362),(616,131951059468320),(620,432),(621,420),(622,1117024661198209056),(627,13577366650333239574575),(636,124258908258418),(641,1612345298024603689),(642,79724190720046),(654,1711436585662947388),(655,1441214007192518703),(656,62129386946608),(657,34760565381070958293868591),(659,1135011021960126620),(660,1859630),(665,8855486620552029077654),(666,9150666053128802877545),(673,9335174026812368273522),(685,136904701313191),(688,1121499123901980838),(696,842271545871089778),(703,136904701305001),(705,16980385825),(706,517972787932479526),(709,1693419988130136120),(713,2029358041783033077782),(715,1693419987324829752),(718,63779392733266),(721,1693419988130267192),(722,428),(728,136349643120727),(731,134704335839346),(732,1657386792527724592),(733,208915598770236),(738,9335174030107010637969),(740,53330005327897),(741,463901001343385614),(759,208915598835772),(762,1139547610761625714),(767,1121497473829101682),(768,6510215200),(774,68727597850684),(776,1135044010866016371),(777,66524144861216),(778,1017928977057505394),(780,9298276030116244635762),(782,1121499123834757255),(788,842273746773524594),(790,36272091640008663909163026),(793,981902930495455347),(797,1139534962821079154),(799,9335174029561348718773),(800,626472622134709627167352127603),(802,940872213216484013512457814088),(804,569518312461471699435135221875),(807,120410953269362),(827,124255217016946),(830,481918149437308975),(831,563012083009585200),(836,8634112154473641828406),(839,614090803521236687585284579360),(846,34456525915544702910005266),(847,222652312666118),(848,224851335921670),(849,224853617901608),(850,15033663521),(854,486447589735653418),(856,1121520564580032626),(857,9298212923639857995875),(858,216057524879400),(860,1058466323049701515),(868,3350817),(874,131955220553809),(876,164380478373928),(879,1139547610090455154),(881,1914056233065988110),(884,3547439),(885,3186995),(886,213310893555784),(889,120410952753266),(892,9335169526508390031475),(893,3547447),(896,1099002566443196530),(897,1925166),(898,842274297670320242),(899,13208332681418425950255),(900,108202661326189092844003375),(905,26391433527334),(907,3547457),(908,218258695880776),(909,623996741834566266351730892914),(910,222656742391880),(911,563003285842886688),(912,9335169523759611019379),(913,463901001410535438),(915,424),(916,1121511768487010418),(917,986406527370879090),(918,1139547610761617589),(919,3481935),(920,3514703),(924,3449175),(925,3514711),(927,255041945181199821217651351566),(928,3416411),(931,3514715),(933,1139547610090717298),(935,544997681010171936),(937,62126433886240),(939,9334894775043940892811),(940,120410952876146),(943,3449191),(949,1062978718233084019),(950,3416427),(952,10470228001),(954,8338910223695174844530),(955,623997044287575753677247668339),(959,13651153631026661179442),(960,12214804537),(961,508963937799495697),(963,101716906573991),(965,126458267345102),(966,1117021357562339383),(967,66527433523256),(968,33853797224871843798065199),(969,1035951623783432392),(976,36573843430029008950460454),(982,1139547611097473138),(984,891425033308082321392344514600),(987,117657945956491),(989,130872972157180921396854798),(994,131951059501088),(1009,102816619323506),(1010,2213825487468602114080),(1013,851280397144834163),(1015,842273747041992818),(1017,579422134970316159343226077299),(1018,824258247879999602),(1022,62126165450784),(1025,139104395559032),(1026,9150638968851158327395),(1033,481918149437284378),(1047,936862535234707471),(1055,58829979639834),(1058,846779546565034098),(1059,63779392602162),(1062,104580717454789895864901658),(1070,842273745968218226),(1076,32342566095827116572925966),(1078,102814740209692),(1079,13577884581332616077360),(1080,6899902032168378056819),(1081,4026990624),(1082,1053968764427460658),(1083,842273745229897842),(1088,8080637785666051260531),(1090,1139547607003398258),(1097,13873068562588793446456),(1099,15033040928),(1106,950359589014364275),(1109,109412029908202684592807978),(1112,70730241089747271422132338),(1113,13872514559911175979064),(1115,32989040082969),(1116,12322934001327489499206),(1118,132506251952285),(1123,136349643186265),(1127,139103321661585),(1128,3383599),(1129,517973337956999210),(1132,3088695),(1133,34456636623030742931537938),(1140,132506251927705),(1141,3481959),(1146,59847953079089831810809991),(1147,16644489273),(1149,11142297321521979711530),(1150,1441214006924009504),(1151,14363025563),(1160,4026925088),(1161,1396182408629731366),(1162,128651249983548),(1169,12987070831177098764368),(1174,3514721),(1177,416),(1178,136351656050720),(1179,3449143),(1180,3758489632),(1187,707150362641645626),(1191,3481903),(1194,3383607),(1200,4612194984015663063088),(1201,3416445),(1217,136904768413849),(1224,128650578813027),(1229,842274297670213779),(1234,16644243513),(1235,3449203),(1236,6494024117452704669832),(1238,1117010917370249273),(1244,139103321653281),(1245,60150102410084754279964678472482504744),(1250,1918659564040838266886),(1251,32340684347767820887670790),(1252,138555109056627),(1253,3416435),(1255,1974318),(1256,123709756219537),(1261,131957099831405),(1268,11806425144171730042905),(1273,3481963),(1279,986403780672577675),(1282,131951059410991),(1295,15101288648),(1301,1135043461982617789),(1302,100616656593031),(1312,103916399558813),(1318,120410617782426),(1323,563003285842837578),(1324,13356005721448725102666),(1329,12987052816778052313120),(1339,14430126215),(1343,13577312604388260962351),(1352,1080992019110232231),(1363,168776242905094),(1366,224858516987944),(1371,36574175471422334782791712),(1374,8634098644228005576842),(1380,118211594117258),(1388,132503232192657),(1402,64987585052536518210691208),(1423,14698479773),(1424,15033565217),(1428,1360149213027319846),(1430,136901614207129),(1440,136904768413865),(1444,842273747646120104),(1453,1139544862318100653),(1457,1139547611030405333),(1461,13651153627726985224245),(1477,139104932520117),(1485,1441220608355901472),(1486,213308745850927),(1489,222104838873135),(1490,102816485294234),(1492,103366643761299),(1493,10403111055),(1494,1695790),(1502,79170139185167),(1503,113259361722383),(1509,1441290429693100064),(1518,134155586650226),(1520,119861130453138),(1529,1974499),(1533,9335151511563211866284),(1536,15100805201),(1568,1121514518809747640),(1572,9187293788211378331784),(1579,13208386729564038815782),(1596,968375087236792473),(1599,1974350),(1605,9150404784419448447030),(1609,102816485367922),(1613,515037464498629473723766415502),(1614,134154512908402),(1618,846779546565165170),(1627,1892430),(1632,139100906021032),(1641,126457662332999),(1644,1139513522210095258),(1668,747805852612901954708832616486),(1681,123705796829329),(1690,891425031574052344718489354278),(1691,11437526291494759424041),(1704,7261399777570449922909246547361830),(1705,103916131229862),(1709,9298001285247925452954),(1712,136902688047273),(1718,100615582834826),(1725,4169401053256681381920),(1726,3099395317540793491503),(1728,16712007737),(1729,139104933027954),(1730,139104932528242),(1748,26297014516404308202872842),(1749,102816619585650),(1752,13872496536165609562167),(1759,124259109585010),(1761,435803256654173686345998860422),(1762,936862535504150543),(1763,108203104088588605979025455),(1778,120410953375858),(1792,1892398),(1793,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82012c1cb0221 0x4a010c0130b9e 0x1714062404d8b9a 0x51c01e867c80b3) (w 0x20944c885850432 0x1644168339009a 0x206400986a51642 0x1db466988231036)) (q (w 0x841e3801b1266 0x98a01ec03f0002 0x4c01e803f8b06 0x4c2e7802102b6) (w 0x16627d8106807b 0x207c28e821d0c59 0x204c33e80ab00b2 0xce43d5804d104a))) (q (q (w 0x20b44e788210166 0x2064182816100a2 0x41c45e881b0962 0x56c1e38817007a) (w 0x3400086470042 0x822000c0130036 0x2f843a5400d85e6 0x6e18880008027)) (q (w 0x22d2010c42f17f5 0x22ca01ec89f0772 0x229c45485350f1a 0x136059879d1082) (w 0x22b202cc3b91059 0xaf44244061807a 0x22941f0406786d2 0x45d2832f0632)))) (q (q (q (w 0x16602c88228127 0x209a04ec53b1141 0x202cc82500b2 0xa1c000409f8502) (w 0x30e64980008157 0x2066c34d0001 0x7d400040d183da 0x35e09d800081ab)) (q (w 0x2072c5710001 0x4cc00040e7826a 0x40e098800081e3 0x2082c3250001) (w 0xc9c000410d8642 0x49619580008243 0x2096c32d0001 0xd4c000412f8652))) (q (q (w 0x4ce19780008263 0x9ea09ac01b04fd 0x36ac00041398036 0x4600880008277) (w 0x20a3c1f10001 0xa3400041538526 0x56618f800082af 0x20afc3510001)) (q (w 0x6c4a34163869e 0x5ae4cd800082cf 0x20b7c6150001 0xc3400041738c52) (w 0x5e6260800082ef 0x20becba90001 0x1ac4000417f93fe 0x66618c8000831f))))) (q (q (q (q (w 0x20d2c01b0585 0x2d2400041af8e5a 0x6fe35c8000837b 0x7820e1c7010001) (w 0x329400041d38036 0x76e382800083b3 0x34220efc71b0001 0x1ca400041e18036)) (q (w 0x79e66c800083c7 0x49a0f4ccc10001 0x290400041278036 0x7be1c3800083db) (w 0x20f8c7570001 0x21b400041238246 0x7d6158800083e7 0x202fc05f0001))) (q (q (w 0x1a400041f78996 0x7e66ad800080d3 0x20fdc38d0001 0xe6400041fd8fde) (w 0x8264228000840b 0x2105c39f0001 0xe8c00042138512 0x8661918000842f)) (q (w 0x2079c0f30001 0x684000421d872a 0x8b630e80008343 0x2120c5610001) (w 0x217400040b18162 0x93e4388000848b 0x212cc01b0d39 0xa4000425b90ee)))) (q (q (q (w 0x6760ce80008053 0x2029c0530001 0xa9c0004263876a 0x31e063800084cb) (w 0x200ec01d0001 0x2e94000426b8686 0x50e0a1800084df 0x2138c37d0001)) (q (w 0x6c1fb4273877a 0x9e61e0800084eb 0x20e0c1c10001 0x380c000423b8476) (w 0x71e0e3800084f7 0x20a2c1450001 0x92c000427f8566 0xa063f180008497))) (q (q (w 0x2141c3d10001 0x6c46d40018362 0x3e600d80f88363 0x13e200dc01b0365) (w 0x6ce13980e508ea 0x360c36f815917f5 0x6241d88254850b 0xdd40b181510c9e)) (q (w 0xc07a81550a2e 0x4944588759149a 0x245441640f59bca 0x5460928331104e) (w 0x9020aac1c10435 0x9020e0c3030336 0x96c00f421b8eee 0x95600482150346)))))) (q (q (q (q (q (w 0x18120aac9cf02a9 0xa1e34488491916 0x2282144c805113d 0xa2614486210d66) (w 0x1902146c0cd0311 0x207a055c1590156 0x209440d88231156 0x1c9c4f981d10523)) (q (w 0xa565d682938e06 0x19e03382bd1085 0xa8214cc3310249 0x28ac1a5429d8662) (w 0x184c40b42a382b2 0x5f40108120854f 0x12cc5b181088043 0x440e382728213))) (q (q (w 0x273c008828482fb 0x1de3c08076850b 0x35c139847107c1 0xac63818092855f) (w 0x209c02682bd0079 0xcc42788287139e 0x30438689a7025e 0xf8405984db089e)) (q (w 0x6640e880d704e6 0x2eb41588155175a 0xad43bf809c807b 0x19c198812f04d2) (w 0x2cc386804d00c2 0x13c44e784db134e 0x74406b83e1089e 0x2eb401e8005049e)))) (q (q (q (w 0x99201ec1550332 0x29dc30c8545037e 0x5542768de509e2 0x2760a381b280c3) (w 0x4cc27884f30355 0x9e43818545013a 0x13720ccc155007a 0x244e781990a0a)) (q (w 0x1c0c2a2809d02f2 0x10fc04c4199807a 0x287c039803709ba 0xc27684f309de) (w 0xa8c11c823500d2 0x13b400884f1139e 0xde01e819902aa 0x273c26e89d10795))) (q (q (w 0x55401b81250662 0xf60ac8640806f 0x1a606781c506cd 0x2cc386812f0662) (w 0x9cc4e788270156 0x26600881550e06 0x2092055c29d025d 0x10bc33c85a90252)) (q (w 0x26400280ab0fd6 0x74401b8703175a 0x2ae0e880588133 0x2662e887030132) (w 0x33e39389f30521 0xdc38181d10132 0x2cc38680688133 0x26409288270662))))) (q (q (q (q (w 0xa64033406982aa 0x2cc3868069009a 0x273c04c882b0e06 0x233c00c8220809b) (w 0x208c41584dd1036 0x1345d6803702aa 0x19e5158bdc809b 0x276c356406982b2)) (q (w 0x2094416881b103e 0xdc0268bad0133 0xde4e780d703a2 0xde01b829d0249) (w 0x162026c3fb0431 0x5544e7812989e2 0x27cc14880d703a2 0x74406b8bad0e4e))) (q (q (w 0x1de03b882a81af 0x554135829d0041 0x1e7403b870301ae 0x2f2a03bc9cf0166) (w 0x1c5c278882b0f02 0xdc081815509b2 0x19e033812081af 0x113c064861f015d)) (q (w 0x206c40f813f0836 0x151403b89cf104e 0x2cc3ce85a50e8e 0x1c0c01b811901ae) (w 0x13cc1684037975a 0x6740a6407782b6 0x6740db40af8206 0x1df406bc8231056)))) (q (q (q (w 0xdc0aa89cf0166 0x2fc40d40378e06 0x4a60e88128817f 0x5543818bad0126) (w 0x1c0c0944093939e 0xcec004412982aa 0xcc406681890f8a 0x39c078826b0042)) (q (w 0x4a40aa80930e06 0x93402781d28043 0xf142448a5905c6 0x20b43fd899103ae) (w 0x205c4128059104e 0x1db438b80211046 0x40c381893309b2 0xa4c010c9cf0126))) (q (q (w 0x12cc0a0404f975a 0x4cc13480b90182 0x24cc4e5804f049e 0x18ca027c0210e06) (w 0x1e4c1b883d5075e 0x2b2205cc0bf0127 0xa5c6208189042e 0x2dc3c981af08fa)) (q (w 0x9ac084804d16c6 0x2de426881c809b 0xdc0aa8bad009a 0x8438189330e82) (w 0x2da026c04f0232 0x4640268bad0126 0x1c0c4998741009e 0x273c010803702aa))))))) (q (q (q (q (q (q (w 0x1740d582788043 0x13ac1f08003028e 0x7e41d9865b0b6e 0x1c0c5d684f3143e) (w 0xe2788529031e 0x8d40c48073005d 0x14a40088147013a 0x149c0188034805f)) (q (w 0xbc09281ab06b6 0x214072402f83f2 0xbe0fc802f0a0a 0x445968d610311) (w 0x287c017817b02a2 0xc29b84f309de 0x13c40c78703139e 0x55401b80210a52))) (q (q (w 0x209403588268007 0x273c27280c90c3e 0x8427885290e06 0x2ea001c00302aa) (w 0xa143a584ff02f2 0xbe2948703175a 0xcc4018c1d10249 0x209c41681cf0132)) (q (w 0x2eb44e7802f104a 0x55401087030006 0x20fc40f4021806e 0x8408c88251036) (w 0xe5d687030006 0x73a010c4ed00ed 0x2094416867f06c2 0x14dc20a8583104e)))) (q (q (q (w 0xc38189cf02b6 0x1c0c055400382aa 0xbe463c87e0805f 0x4b4198887305c2) (w 0xde1668776806b 0x211a026c1bd0265 0x113c134860b0512 0xabc27883e106ae)) (q (w 0x136c4d38155028e 0x2bd2027c00300c2 0xe740cd83b103da 0x19407784b505ba) (w 0x21cc17082f90fc2 0x13c41581250662 0x13e00180070f16 0x1f52030c4f102a9))) (q (q (w 0x274417d87dd06d2 0x184055406b81fe 0x1ce3818545013a 0x1cc00287f30245) (w 0x1514001814700c2 0x163818bad009e 0x1ac3fc83690fe1 0xbe4179824d04a6)) (q (w 0x35c439891105ee 0x20ac092833109e2 0x2cc3be800503fa 0x209c38182bf02aa) (w 0xf409d40058006 0x33c063403d813e 0x79c0c4819b014a 0x2eb40018545007a))))) (q (q (q (q (w 0x440e880050e06 0x13e017803d828e 0x4ec1048dbf00d1 0x1c0c2a28003009e) (w 0x68c004403d807a 0x1c0c06b8154809f 0x194077864880d3 0x19617082f90fc2)) (q (w 0x55c032829910e5 0x7f44158007006a 0x1401e81fd017e 0x160018703175a) (w 0x6241408b8b00b1 0x1c0c0e8801102fa 0x1842008c0030382 0x7a01ac78b0a66))) (q (q (w 0x22043f9805d006e 0x6f40298215006a 0x49409981570162 0x13201ac1fd0382) (w 0x7f401a80b900a6 0x55400281c10022 0x273c3818bad0006 0xd60308294800b)) (q (w 0xd406382370149 0x1c0c2a2800300c2 0xd60028105028e 0x19dc004402f805e) (w 0xc01a802f0246 0x140a387030a8a 0x12c004402f939e 0x484198836705c2)))) (q (q (q (w 0xc26c8717005e 0xd600280e701e2 0xde04f810d0c81 0xd9c42689ad1039) (w 0x136438b85a50e8e 0xcc40308bad00d2 0x2cc3be80370242 0x1c0c01780050232)) (q (w 0xde0aa800300a6 0x1e740ed82e11125 0x66c0c4403d8166 0x2f7431d861f007a) (w 0x55402980370276 0x1c0c00188270a8a 0x140578034806f 0xd9c4d680be806b))) (q (q (w 0x48201ec4d90e2e 0x2eb4017803d0662 0x35c0018703006a 0x1c0c059877d02aa) (w 0xf64e48874806b 0xdc381803504d2 0x4ec6df8066806b 0x15140018037006a)) (q (w 0x482017c02f0e06 0xba01ac053051a 0x46008802f939e 0x7a01ac1c10069) (w 0xb7c1ad8bab042a 0x3c4073804f1aa6 0xd400280b90206 0xc0aa802f0022)))))) (q (q (q (q (q (w 0x440908bad0e06 0xd612a81d8803f 0xd410e8019018d 0x51433b8bad06b6) (w 0x7c0ec818f0dbe 0xbc00287030a8a 0x134200fc0110006 0x39c010827b0292)) (q (w 0xb3417080050022 0x7040de80530436 0xc0aa802f0276 0x2eb402980b9003e) (w 0x1c0c00f813b037a 0xc01781c102aa 0x207a001ce01139e 0x57426d400588c2))) (q (q (w 0x7e134812c8023 0x8610086d903c1 0x208c40b803111f5 0x253c3a982490662) (w 0x9d2017c0030e4e 0x209a01ac2030db2 0x371440d402f805e 0x9b417182c4806f)) (q (w 0x209c0188b288097 0x1a940988727129e 0x205c2c18823032a 0xd601a85ba8063) (w 0x8c41af82e7008e 0x794124804b1652 0x163c411882d032a 0x24cc4b18827102e)))) (q (q (q (w 0x1c9c4a780b30e1a 0x13600184db126e 0xddc6698415105d 0x139c1248a590462) (w 0x20b44c881950b0a 0xc40268823104a 0x1c9c3b6877d129e 0xf1c00189330166)) (q (w 0xbe0178827102e 0x341b340318b9a 0xfa439083311222 0x199446984930b52) (w 0x7a006c0b30e1a 0x34162833103a2 0x1e041508991032a 0x208c40b882b104a))) (q (q (w 0xc01884db126e 0x191c0208816803f 0x11200fc02f003e 0xaf42d1858b0756) (w 0x106175870d0f3a 0x13613682e50589 0x3c2d980491389 0x1262e588d30926)) (q (w 0x1244e3838318fd 0x1c1c303804d04ee 0x20b44c881950322 0x208c4e4882b104a) (w 0x269c49b872711d6 0x205c024c00309b6 0x13e00f802f0062 0x172c0da81d5012d))))) (q (q (q (q (w 0x112444b40598e46 0x100c2cc85a90bf6 0x2efc40d8ad9080a 0xe945b580590ba2) (w 0x26446e387070aca 0x269c4118825105a 0x1c9c26d88eb13e6 0x7c2f180030062)) (q (w 0x205c017804f0c8e 0x271c2538266803f 0x1e0416480e1093e 0x1c9c475804d0322) (w 0x16141c284db126e 0x148c63f4031832a 0x205c41185cd104a 0xbc001801f078e))) (q (q (w 0xb9c0108b28803f 0x86124875311fa 0xa6c4118827032a 0x253c059870d003e) (w 0x205c2c780030e4e 0x13e0e8826e809b 0x9dc16580a90c15 0x2ca4391800f138e)) (q (w 0x6546e3856b0492 0x208c41388251322 0x1c9c475894f0536 0x205c26d89a7126e) (w 0x13600f8003009a 0x1c9a02ec1950e25 0x13c02e40618dc6 0x1962e6804c809f)))) (q (q (q (w 0x1594033cd811271 0x1c9c47588251b8e 0x19402480031046 0x8fc6a84069809a) (w 0x191c03489910486 0x178c00f829b0092 0x19439388eb009a 0x1260018823032a)) (q (w 0x9a4162844311ed 0x24dc02e81d1025a 0x176066819509b6 0x99c13b8015138d) (w 0x23dc2c289130592 0x110c12188251006 0x654024866500ba 0x7c14d81871046))) (q (q (w 0x19426d8937009a 0x208a024c8170006 0x7c40b8003009e 0x53c0188446809b) (w 0x208c4128991032a 0x1734393894f11d6 0x7c14d8003009a 0x178c0248817078e)) (q (w 0xc62c18050803f 0xff200fc01f005d 0x840cf402f80b6 0x1c344a789370096) (w 0x163c059872709b6 0x205c0018823032a 0x181c13b89c68093 0x172c02c86210322)))))))) (q (q (q (q (q (q (q (w 0xe9426d89a716d6 0x23ac6e381950b0a 0x54164404d8e4e 0x24dc02c804d0f02) (w 0xe9426d89a716d6 0x23ac6e381950b0a 0x19c49a404d8e4e 0x206c202859f044e)) (q (w 0x27cc2f1804d0ba2 0x371c2b2882d1322 0x20942c2872711d6 0xda026c823032a) (w 0x1c8c1dd8405082a 0x209c1248a5909ce 0x6542c28377009a 0x208c4128991105a))) (q (q (w 0x1c9c4f980b30efa 0x161201bc0030092 0x6e40f5404d84ce 0x3c11386131272) (w 0x136c3af8dc7134e 0x654025804d03aa 0x1a7a027c4d90df6 0x244c1648277002a)) (q (w 0x9245d1805905d6 0x1ba4025804f0462 0x1340ee84d90df6 0x136c3af8dc7074a) (w 0x20944c881950b0a 0xc01b86651046 0x208200ac8170092 0x1f1c0ea88cf021e)))) (q (q (q (w 0x1d3c03c87e1045e 0x1c3400189e90492 0x2cc00a854b0efa 0x169439884d90dd2) (w 0x5465b8827104a 0x1262e78014806f 0xae44104037806e 0x27a412487e1119e)) (q (w 0x2efc41380b30e1a 0x176c02480370006 0x542ea8817002a 0xf6c06a876a806f) (w 0x12e2ea80148093 0x152c41389db0111 0x20b40258003002a 0x205c00a85cf006e))) (q (q (w 0xde5568110802b 0x2d0412085871521 0xcfc1b3404b8606 0x454415404f85e6) (w 0x9242ea8823002e 0x16636a8003104e 0x20ac5c5804b0311 0x1ff43a9877d034e)) (q (w 0xc33280530166 0x208c41380150b1e 0x16e02c88210baa 0x8440c58bbf0445) (w 0x300202ec0030482 0x20ac4d2801702ea 0x1fec37482e100ba 0x20b424484d90ffa))))) (q (q (q (q (w 0x92402c882100b6 0x542ea8823104e 0x1df402a40178006 0x15605987fd0ea6) (w 0x208436a81a903fd 0xc41382491036 0x33431f40598a96 0x20b202dc0530312)) (q (w 0x16e2bf805b00aa 0x92400b88250c8e 0x542a58003104e 0x1e4015406580b2) (w 0x1ba4398877d134a 0x13642d280b30ffa 0x209440d805900ca 0xc1c0018827002e))) (q (q (w 0x21ca00bc003002e 0x24b40e58117006e 0x2ab41b3402b8b4a 0x9411f8243022e) (w 0x1ec201bc70d0e9a 0x140c35a82410eca 0x24e41a2834105c2 0x136c3af86471222)) (q (w 0x18943118d7c80b3 0x89c114804c80cb 0x19e2e78016809b 0x1f1c1b7825d04f9) (w 0x180443a842104d2 0x57c5ad88210c3e 0x3140c180a300a6 0x18c09940698b9a)))) (q (q (q (w 0x207a031c3e109d6 0x464031806b86da 0x1ce22788251036 0x8b41e282e106dd) (w 0x39c08180090ff6 0x1403bc20b00c6 0x1674134844f00e6 0x1c5c2d2874710ea)) (q (w 0x2644034882d09b2 0x173440d80671046 0x1600a8003002e 0x234c170866710e5) (w 0x34d40c582250482 0x191c31386b50eca 0x90c11f84db0ebe 0x1dc148407380b2))) (q (q (w 0x14134844f044e 0x16403988750b3a 0x1c5c3b68069105a 0x20944c884d91266) (w 0x5400b85e30b9a 0x19c41180031036 0x1662e68016800b 0xbd45ce8d6d0f75)) (q (w 0x4e407384f10dd6 0x9a422780ad00c6 0x264415f88750b3a 0x13c41185a5125a) (w 0x136438b84fd0ff6 0xc24032404f9056 0x13c4410406394c6 0x1694496882b00c6)))))) (q (q (q (q (q (w 0x1402c804f1036 0x18e001801500ce 0x24e432684f104ad 0xc00a804f00c6) (w 0x164002882b00ce 0x206c02c882500d6 0x315a027c0671046 0x21d4006864b0456)) (q (w 0x1be41028269013e 0x13448889390662 0x5400b882d009e 0x264441280051056) (w 0xc02c84db0ebe 0x26a006c0671046 0x167405681390dd6 0x19943108b9b007a))) (q (q (w 0x13644c88717001a 0x208c002882b00b2 0x5415f800300ce 0x9ec07881fa800b) (w 0x3600180270012 0x14c102809f0c81 0xf62eb8004802f 0x4da026c5db0009)) (q (w 0x8c42b481d5001e 0x9242a885551652 0x90414f82dc801f 0xb8424b800f0316) (w 0x5c410400f8a06 0x187c32f82a91392 0x3440f84590c0a 0xcc4007881d003a)))) (q (q (q (w 0x1ff43a982e1054a 0x1ba44c883ff104e 0x136c4d3875f09b2 0xf4412804d1046) (w 0x174400a80050006 0x360b28005800a 0x5a2007c3050481 0x209c108805d060a)) (q (w 0x3440b1812c802b 0xdcc1d086ec802f 0x6b200ec0a1163e 0x22e414b8379002e) (w 0x220401683bb1892 0x191c019801d0012 0x141e3800702b6 0x5e2b281030006))) (q (q (w 0x20ac47b84bf094d 0x16a42da8049002e 0x1ba43be892314fe 0x14844128731125a) (w 0x25842d284d90166 0x20841e3800d105a 0x1425886a51642 0xb6a00bc0030492)) (q (w 0x5c40f84590baa 0x206c00283c70daa 0x209200bc8271042 0x2412581f100ae) (w 0x4040f6816b03ea 0x1a94410857f060a 0x2600182490962 0x5c004821f1055))))) (q (q (q (q (w 0x1b544138005078e 0x103c40f40099042 0x5e1e381190206 0x49409981310435) (w 0x62c2c2882504fe 0x208c182800f02d6 0x176c004401d803e 0x5c00e81968013)) (q (w 0x20841e386d519a6 0xc00284b10d4a 0x52c40f401d8012 0x1a9400f81190206) (w 0x141e385a50e8e 0x11dc6e1402d8012 0x3c0b5838b0712 0x1a94590815b060a))) (q (q (w 0x21c15480870962 0xc004801d005a 0x20b2004c821000a 0x2200ec4a70062) (w 0x62c037402d8b9e 0x20b2018c00f0b9a 0x20c1af800d0c1a 0xc441584bf003a)) (q (w 0x1c6698017003e 0x2425886a51042 0x141e3802d1046 0x532004c0090ba2) (w 0x832006c77101a6 0x14dc5df886f082a 0x240ad800d0422 0x1ba42d287310492)))) (q (q (q (w 0x209c059877d09b2 0x5e40d80050006 0x20b44e483470bdd 0x1dc40a687fb119e) (w 0x1405987ab0012 0x10642da85b8803b 0x7e36486c70e32 0x129c42381a50801)) (q (w 0x1bac00f84bb08a6 0x1df42d2873b0d8a 0x8c00b401f8166 0x205a00bc0050012) (w 0x34108801505e2 0x7c0b8400d8006 0x233c09e882d1392 0x3fc4378783003a))) (q (q (w 0x20ac0408567039a 0x24292881b001a 0x1df426c86e90492 0xf1c00188270166) (w 0x8c00b8823000a 0x2401f8009000a 0xba002c00502b6 0x3dc0f7400986fe)) (q (w 0x50c140811d038e 0x3600280030baa 0x78c2d088ff0259 0x7a418586790186) (w 0xfac6c18d850822 0x140068543023a 0x5646381ba801b 0x12c400685d50d1d))))))) (q (q (q (q (q (q (w 0x6200bc5cd0006 0x7600b800509e2 0x209c4118ab71055 0x26e42e682070b62) (w 0x5c2ea801d103a 0x208200bc00d0006 0x140798015802a 0x12c441389a50006)) (q (w 0x742788090803b 0x3400b80050b9a 0x20ac4d28ab6803f 0x209c411881d0b62) (w 0x175400e89b9003e 0xc00680170b9a 0x1f841748816801b 0xb244aa8036802f))) (q (q (w 0x90c015401d8b26 0x7e001882d047e 0x8c4012807b0d41 0x1c3438a88d1125a) (w 0x36c06e801f06d6 0x208c4168195003a 0x1f8440d8821102e 0x175425880170006)) (q (w 0x8fc00d401d801a 0x65400fc9390037 0x1440b8823105a 0x5c2ea8003001a) (w 0x9615d8106802f 0x5e002801d002e 0xc2e68d7b104d 0x76410800501e6)))) (q (q (q (w 0x9240a281d10fc9 0x62c198882706b6 0x42e681850306 0x74170817703b6) (w 0x175400180050962 0xa006c00d002e 0x762e688270ffa 0xb844d2804b02ed)) (q (w 0x17342ea8003003a 0x340128005002e 0x54413400d800a 0x1400185cf00da) (w 0x205c174881b0962 0xdc2e440158fc2 0xb2200bc82d0166 0x763f082e90516))) (q (q (w 0x1724008823f0361 0x7406d828f116e 0x5c00a8823032a 0x206c2588003000a) (w 0x1f8440b82e91042 0xc0c9806c802b 0x36c1644017800a 0x208c00881950362)) (q (w 0x1bec413823f0b9e 0xa3c3fe8939116e 0xba4001800509b2 0x5401288170fc2) (w 0x231c2524011800a 0x562588821002e 0x1f8400a81131039 0x72401540159042))))) (q (q (q (q (w 0xa3c00a882d006e 0xc05987e11042 0x12c4008800501e6 0xb841988000802b) (w 0x101c6df80ba802f 0x4ec1408bf302de 0x26b43fe401d800a 0xc1c0218018804b)) (q (w 0x940018005003a 0xc003801d104e 0x3400880050276 0x1edc0fd4025802a) (w 0x1409d8003048a 0x9242a5805a8057 0x20940018827060e 0x1394063402d8c8e))) (q (q (w 0xb3c0168bf302de 0x440158015000a 0x8ea00ac025001a 0x113c2a2840101b2) (w 0x187c39d8c9d0386 0x26942d884ab0b4a 0x9440e80151056 0x1400680110276)) (q (w 0x4600287ac801b 0x1ff200ac04506a9 0x1f8440b882705d2 0x341ff80f30006) (w 0x3600685d1000a 0x14001801b054d 0xbbc006401b902e 0x260048002801b)))) (q (q (q (w 0x22140f485bf0be9 0x34002845f0822 0x1c341718020804b 0x1c9c3fe8195129e) (w 0x205c41188270166 0xae2c780030baa 0xac07983ff0115 0x6c4489402b800a)) (q (w 0x1734015402d832a 0x91c01289348057 0xac00688cf0f8e 0x160423140258006) (w 0xb8c0108663104e 0x1c344a782e111ee 0x20b40598727003e 0x17544118195004a))) (q (q (w 0x163c0028003102e 0x5c49c40218056 0x209c00bc2491222 0x1400180210b9a) (w 0x3400280de8043 0x165c46c82c8804b 0x23ec023807e8057 0x3841bf86e90462)) (q (w 0xac3d087a501c6 0x12fc0ca85671b62 0x208441188f70492 0x20ac02888270baa) (w 0x140838003004a 0xf1c40b8b21011e 0x38407440258042 0xc004870900fa)))))) (q (q (q (q (q (w 0xd7c01a402b800a 0xb22017c2e705c6 0x11c015802f1b52 0xf1c1248b290e46) (w 0x253c0cf8003032a 0x258c49b87390ebe 0x163c49984db0e4e 0x20b440b8b21011e)) (q (w 0x17544118021004a 0xae6b6800c804b 0x5cc16c87f50f0d 0x51406a80d10056) (w 0xbe00680050276 0x281420a873f1045 0x348c29b881b177a 0x56c00180230baa))) (q (q (w 0x944748817078e 0x84083800d005e 0xfcc28b4021800a 0x379420380e502fe) (w 0x8e00280710de6 0x394013872b01e9 0x97c203802302ce 0x63c26a800d0de6)) (q (w 0x8e002854500e2 0x54c009808d0031 0x4e00286df0e96 0x1400185db00d9) (w 0x9e05a882c804b 0x140018827004a 0x844128821102e 0x1412840258b9e)))) (q (q (q (w 0x209c01388270006 0x209441080050006 0x12f425240278042 0x5b44108023103a) (w 0x120c52b4023902e 0xe9c322871d0b22 0x8c40f88970e3e 0x1a8c1f287691a6a)) (q (w 0xb8c0a781610302 0x1d7c4a782e105ce 0x136c393801f12c6 0x178c0b6882d1266) (w 0x944118195004e 0x191c40b8821104a 0x7e01080050006 0x24dc002802d0005))) (q (q (w 0x10433389ba8047 0x654112823f0eda 0x24cc05987fd031a 0x20b400d82a70542) (w 0x20ac47b88170006 0x244a00dc021104a 0x208c0ca80230072 0x8fc12189370b9e)) (q (w 0x4ac15382a109b6 0x7c40b88f71056 0xc1422e401f8006 0x8e002813b001a) (w 0x34077846f02e5 0x17fa012c0050276 0x7ca013c005041e 0x9c0fe81190196))))) (q (q (q (q (w 0x8c6b68001105a 0x341878305001e 0x600280210276 0x94011c2ad1039) (w 0xffc00c40259056 0x20ac011800501e6 0x7c4108001004a 0x46c19e40018042)) (q (w 0x41c00384fd0a12 0x660108001000a 0x209c27385db0da9 0x2cc3be88210b9e) (w 0x844128019105a 0x3b4096401f8006 0x7440e7833106be 0x326a011c0031652))) (q (q (w 0x206c4348075023e 0x209c2e883ef15b2 0x63c03881950046 0x40c00f85451046) (w 0x14083815b001a 0x24dc4168b21104a 0x64393894f09b6 0xc00083c7102e)) (q (w 0x2c07d40258042 0x2ca408c81f503ba 0x136c49b88250046 0x41e38727129e) (w 0x2e00181950042 0x126c1c0807b024d 0xf0c004886908b6 0x209440d82db08c2)))) (q (q (q (w 0x1d040028107027a 0x1d7c39c89371266 0xf1c393872f09b6 0x440f80210006) (w 0x208c00588270ba2 0x20b4012881f003e 0x2640b88210032 0x1400084fd020d)) (q (w 0x15cc15580f88017 0x41c09e88270a3e 0x187c059870d000a 0xc47b878f0956) (w 0x20ac41084bf0042 0x14400083c70012 0x15cc07e40198002 0x209c4ed824909ce))) (q (q (w 0xf1c41084bf0f1e 0x7e41280b30efa 0x4d40ee80e3154d 0x34dc01d82c9014e) (w 0x24dc0028003031a 0x1e4400a402389b6 0x178c3c7821f0752 0x12ac3158023003e)) (q (w 0x208425f8019105a 0x205c004882b11ee 0xf1c01088250006 0x29c12c40158002) (w 0x6540a789130592 0x253c3158023002a 0x136c39384ab126e 0x23dc25f8019105a))))))))) (q (q (q (q (w 0x205c004882b1042 0x441283c7000a 0x23d2004c0210006 0x2af4015825b0052) (w 0x2c02f81f70eea 0x8400681310506 0x2409d8b21000e 0x1e0028001020e)) (q (w 0x76c08589a90055 0x1840c5823d02e6 0x3400280030466 0x2e393894f03a2) (w 0x140d0830103bd 0xeb41fc4015801a 0xc02f826303ee 0x660028145001a))) (q (q (w 0xc0400a80bd03b5 0xe3c079800d145a 0x840018009028a 0x45908005020e) (w 0x7b400c4007800e 0x514003800b00ea 0x56c0838b210012 0x601080050002)) (q (w 0x4a003c005072d 0x1c2a2801109e2 0x233c3e38247126a 0x4010800d0006) (w 0x173c02a8826800f 0x1f1c12386470a96 0x26001800d01a6 0x24445df83470129)))) (q (q (q (w 0x91c00488230e46 0x20b400d80d30f8e 0xc0038817104a 0x1e0008021001a) (w 0x209c1248c010cfd 0x23a42838825105a 0xc003815b020e 0x4010800d000a)) (q (w 0xd642ad8306800f 0xc14007898301d6 0x4ec0068003061e 0x2600280f307fe) (w 0x2e08181ed0411 0x3600280170005 0x540e8800b0131 0x340838507028a))) (q (q (w 0x3cc1ff85cf104e 0x840008007000a 0x84c27882608017 0x34413801d018e) (w 0x14079813b07fe 0x141c2288270801b 0x2c2a2800d020e 0x4003813b0012)) (w 0x280030042 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h79 h95 h96 h108 h110 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3949,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1081 18),Z1959,Z2922⟩,⟨⟨Z329,Z4127,Z329,Z329⟩,Z1262,Z2117,(R u63 Z3266 63)⟩,⟨Z581,Z1428,(R u110 Z2368 110),Z3591⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1764,Z2690,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3972 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1126,Z2020,Z2966⟩,⟨⟨Z406,Z4157,Z406,Z406⟩,(R u18 Z1296 18),Z2181,Z3327⟩,⟨Z628,Z1479,(R u63 Z2396 63),Z3641⟩,⟨Z952,Z1799,Z2733,Z3860⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4045,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1186,Z2053,(R Z3015 u114 114)⟩,⟨(R u65 Z452 65),Z1343,Z2230,Z3456⟩,⟨(R Z695 u46 46),(R u32 Z1513 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩,⟨(R u82 Z999 82),Z1860,Z2794,Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4105,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1229 u96 96),(R Z2086 u33 33),(R (R Z3121 u108 108) u123 123)⟩,⟨Z528,Z1394,(R Z2302 u61 61),Z3538⟩,⟨Z790,(R u32 Z1620 32),Z2636,Z3789⟩,⟨(R Z1044 u17 17),(R Z1901 u97 97),(R u119 Z2855 119),(R (R Z3919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3955,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1089 18),(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z342,Z4131,Z342,Z342⟩,Z1268,(R u34 Z2132 34),(R u63 Z3270 63)⟩,⟨Z597,Z1440,(R u110 Z2374 110),Z3602⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1777,(R Z2695 u114 114),Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3978 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1135,Z2031,Z2977⟩,⟨⟨(R u1 Z421 1),Z4161,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),(R Z2195 u59 59),Z3337⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),Z2453,Z3670⟩,⟨(R Z966 u81 81),(R u34 Z1811 34),Z2753,Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1191 32),Z2057,Z3085⟩,⟨Z472,(R (R Z1366 u31 31) u59 59),Z2236,Z3475⟩,⟨Z705,Z1525,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3741⟩,⟨(R u82 Z1010 82),Z1872,(R Z2804 u114 114),Z3900⟩⟩,⟨⟨⟨Z276,Z4111,Z276,Z276⟩,Z1235,Z2093,(R (R Z3198 u46 46) u61 61)⟩,⟨Z542,(R u32 Z1400 32),Z2320,Z3543⟩,⟨(R u32 Z794 32),(R u32 (R Z1630 u31 31) 32),Z2653,Z3800⟩,⟨Z1052,(R u34 Z1911 34),Z2875,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3959,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1108 82),(R u119 Z1996 119),Z2948⟩,⟨⟨Z378,Z4137,Z378,Z378⟩,Z1277,(R u110 (R u98 Z2160 98) 110),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R Z614 u108 108),Z1447,(R u110 Z2378 110),Z3616⟩,⟨Z926,Z1782,Z2706,Z3840⟩⟩,⟨⟨⟨Z174,Z4022,Z174,Z174⟩,(R (R Z1154 u31 31) u55 55),Z2042,(R Z2991 u50 50)⟩,⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1322 82),(R (R Z2218 u108 108) u111 111),Z3397⟩,⟨Z654,Z1500,Z2460,Z3686⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),Z2761,Z3876⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1200 32),Z2065,(R Z3092 u59 59)⟩,⟨Z497,Z1375,Z2242,Z3493⟩,⟨(R u110 Z713 110),Z1535,(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z1023,Z1886,(R u127 (R u119 Z2840 119) 127),Z3909⟩⟩,⟨⟨⟨Z288,Z4115,Z288,Z288⟩,Z1245,Z2103,(R u110 Z3220 110)⟩,⟨Z554,(R u32 Z1406 32),(R u110 Z2358 110),Z3561⟩,⟨(R Z799 u15 15),(R u98 Z1736 98),Z2664,Z3806⟩,⟨Z1063,(R u98 Z1932 98),(R Z2883 u55 55),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3965 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),Z2014,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,(R Z1286 u81 81),Z2171,Z3321⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R u63 Z2385 63),Z3620⟩,⟨(R Z941 u17 17),Z1792,(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨Z184,Z4038,Z184,Z184⟩,(R u119 Z1171 119),Z2046,Z2997⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),Z2224,Z3424⟩,⟨(R Z666 u79 79),(R u32 Z1504 32),Z2488,Z3719⟩,⟨(R u18 Z985 18),(R Z1850 u108 108),(R Z2778 u50 50),Z3881⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4063,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,Z2076,Z3112⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),(R (R Z2297 u46 46) u61 61),Z3517⟩,⟨Z718,(R Z1548 u96 96),Z2623,Z3774⟩,⟨Z1037,Z1894,(R u127 (R u119 Z2847 119) 127),Z3915⟩⟩,⟨⟨⟨Z310,Z4121,Z310,Z310⟩,Z1254,(R Z2112 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z561 u79 79),(R u32 Z1413 32),(R u110 Z2363 110),Z3577⟩,⟨Z821,Z1751,(R Z2673 u50 50),Z3817⟩,⟨(R Z1072 u81 81),(R u98 Z1943 98),Z2898,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),Z1965,Z2932⟩,⟨⟨Z330,Z4128,Z330,Z330⟩,Z1264,(R u34 Z2119 34),(R u63 Z3267 63)⟩,⟨Z585,Z1429,(R u110 Z2369 110),Z3594⟩,⟨(R u82 Z906 82),Z1765,Z2691,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3975 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z2021,Z2968⟩,⟨⟨(R u1 Z415 1),Z4158,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1297 18),Z2185,Z3328⟩,⟨Z637,Z1481,(R u63 Z2399 63),Z3642⟩,⟨Z960,(R u34 Z1800 34),(R u119 Z2739 119),Z3861⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,(R u32 Z1187 32),Z2054,(R Z3016 u114 114)⟩,⟨Z455,Z1344,Z2231,Z3458⟩,⟨(R Z697 u46 46),(R u32 Z1514 32),Z2525,Z3737⟩,⟨(R u82 Z1000 82),Z1866,(R Z2800 u114 114),Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1230 u96 96),(R Z2088 u33 33),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z532,(R u32 Z1395 32),(R u110 Z2307 110),Z3539⟩,⟨(R u32 Z791 32),(R u32 Z1623 32),(R Z2644 u123 123),Z3792⟩,⟨(R Z1046 u17 17),(R Z1903 u97 97),Z2859,Z3923⟩⟩⟩,⟨⟨⟨⟨Z88,Z3956,Z88,Z88⟩,(R u18 Z1094 18),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z347 u79 79),Z4132,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1271,(R u110 (R u98 Z2148 98) 110),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z599,(R Z1441 u96 96),(R u110 Z2375 110),Z3613⟩,⟨Z917,Z1779,(R Z2696 u114 114),Z3833⟩⟩,⟨⟨⟨Z139,(R (R Z3979 u15 15) u79 79),Z139,Z139⟩,Z1141,Z2033,Z2978⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),(R Z2196 u59 59),Z3339⟩,⟨Z651,(R (R Z1497 u95 95) u125 125),(R Z2456 u46 46),Z3680⟩,⟨(R Z967 u81 81),(R u34 Z1813 34),Z2755,Z3873⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,Z2058,Z3086⟩,⟨(R Z483 u2 2),(R (R Z1367 u31 31) u59 59),Z2239,Z3488⟩,⟨(R u110 Z706 110),Z1532,Z2594,Z3756⟩,⟨(R u82 Z1011 82),(R Z1874 u33 33),(R Z2805 u114 114),Z3901⟩⟩,⟨⟨⟨Z277,Z4112,Z277,Z277⟩,Z1236,Z2094,(R Z3199 u61 61)⟩,⟨Z546,(R u32 Z1401 32),(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨Z795,(R u32 (R Z1631 u31 31) 32),Z2654,Z3801⟩,⟨Z1057,(R u34 Z1912 34),Z2878,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R Z2006 u111 111),Z2958⟩,⟨⟨Z379,Z4138,Z379,Z379⟩,Z1280,(R u110 (R u98 Z2161 98) 110),Z3317⟩,⟨(R Z615 u108 108),Z1452,(R u110 Z2379 110),Z3617⟩,⟨Z934,Z1789,Z2707,Z3841⟩⟩,⟨⟨⟨Z175,Z4030,Z175,Z175⟩,(R (R Z1155 u31 31) u55 55),Z2043,Z2992⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3399⟩,⟨Z663,(R u32 Z1501 32),(R Z2461 u46 46),Z3691⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),Z2762,Z3877⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4059,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1202 32),Z2067,(R Z3093 u59 59)⟩,⟨Z498,Z1381,Z2243,Z3495⟩,⟨(R u110 Z715 110),Z1536,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z1025,Z1887,(R u127 (R u119 Z2841 119) 127),Z3912⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,Z2106,Z3221⟩,⟨Z558,(R u32 Z1407 32),(R u110 Z2359 110),Z3572⟩,⟨Z814,(R u98 Z1739 98),Z2665,Z3809⟩,⟨Z1064,(R u110 (R u98 Z1936 98) 110),(R Z2884 u55 55),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z3969 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1119 82),Z2016,(R Z2962 u123 123)⟩,⟨⟨Z403,Z4154,Z403,Z403⟩,Z1288,Z2174,Z3323⟩,⟨Z624,(R (R Z1471 u31 31) u61 61),(R u63 Z2388 63),Z3632⟩,⟨Z948,(R Z1794 u97 97),(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R Z1176 u95 95),Z2047,Z2998⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2226,Z3427⟩,⟨(R Z670 u79 79),Z1507,Z2499,Z3722⟩,⟨(R u18 Z986 18),Z1852,(R Z2779 u50 50),Z3882⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4064,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1218,Z2077,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z515,(R Z1391 u123 123),(R Z2298 u46 46),Z3521⟩,⟨Z777,(R Z1552 u96 96),(R u119 Z2627 119),Z3784⟩,⟨Z1038,Z1898,(R u127 (R u119 Z2849 119) 127),Z3916⟩⟩,⟨⟨⟨Z316,Z4122,Z316,Z316⟩,(R Z1256 u17 17),(R Z2114 u97 97),(R u63 Z3235 63)⟩,⟨(R Z563 u79 79),Z1418,(R u110 Z2364 110),Z3579⟩,⟨(R (R Z824 u79 79) u96 96),Z1752,Z2678,Z3823⟩,⟨(R Z1074 u81 81),(R u110 (R u98 Z1948 98) 110),(R Z2911 u128 128),(R (R Z3940 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z1971,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z332,Z4129,Z332,Z332⟩,Z1265,(R u34 Z2125 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z594,Z1430,(R u110 Z2370 110),Z3595⟩,⟨(R u82 Z907 82),Z1766,Z2692,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3976 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2025,Z2969⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),(R Z2191 u59 59),Z3333⟩,⟨Z638,Z1490,Z2435,Z3651⟩,⟨Z961,(R u34 Z1802 34),(R u119 Z2742 119),Z3864⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,Z2055,(R Z3017 u114 114)⟩,⟨Z460,(R (R Z1363 u31 31) u59 59),Z2233,Z3469⟩,⟨Z700,(R u32 Z1515 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3738⟩,⟨(R u82 Z1007 82),Z1867,(R Z2801 u114 114),Z3896⟩⟩,⟨⟨⟨Z244,Z4109,Z244,Z244⟩,(R Z1232 u96 96),(R Z2089 u33 33),Z3177⟩,⟨(R Z533 u15 15),Z1398,(R u110 Z2309 110),Z3540⟩,⟨Z792,(R u32 (R Z1628 u31 31) 32),Z2647,Z3794⟩,⟨(R Z1048 u17 17),Z1905,Z2871,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3957,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R Z1984 u55 55),Z2946⟩,⟨⟨(R Z352 u79 79),Z4135,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1273,(R u98 Z2151 98),(R u63 Z3272 63)⟩,⟨Z612,(R Z1442 u96 96),(R u110 Z2376 110),Z3614⟩,⟨Z922,Z1780,(R Z2697 u114 114),Z3835⟩⟩,⟨⟨⟨Z172,(R (R Z3980 u15 15) u79 79),Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),Z2039,(R Z2989 u50 50)⟩,⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),Z2211,Z3341⟩,⟨Z652,(R Z1498 u125 125),(R Z2458 u46 46),Z3682⟩,⟨Z970,(R u98 Z1826 98),Z2756,Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1197 32),Z2060,Z3087⟩,⟨Z486,Z1369,Z2240,Z3489⟩,⟨(R u110 Z707 110),Z1533,Z2604,Z3758⟩,⟨(R u82 Z1012 82),Z1880,(R u127 (R u119 Z2834 119) 127),Z3906⟩⟩,⟨⟨⟨Z282,Z4113,Z282,Z282⟩,Z1239,Z2096,(R (R Z3200 u46 46) u61 61)⟩,⟨Z547,Z1403,(R u110 Z2356 110),Z3559⟩,⟨(R u32 Z796 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2655,Z3803⟩,⟨Z1058,(R u34 Z1917 34),(R Z2880 u55 55),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3963 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),Z2011,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z400,Z4139,Z400,Z400⟩,(R Z1282 u81 81),(R u98 Z2163 98),Z3318⟩,⟨(R Z616 u108 108),Z1455,(R u110 Z2380 110),Z3618⟩,⟨Z935,Z1790,Z2710,Z3847⟩⟩,⟨⟨⟨Z176,Z4032,Z176,Z176⟩,(R u119 Z1159 119),Z2044,Z2994⟩,⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3408⟩,⟨Z664,(R u32 Z1502 32),(R u110 Z2476 110),Z3697⟩,⟨(R u18 Z983 18),(R u98 Z1838 98),Z2767,Z3879⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4060,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1211,Z2070,(R Z3094 u59 59)⟩,⟨(R Z509 u66 66),(R Z1388 u95 95),Z2276,Z3496⟩,⟨(R u110 Z716 110),Z1546,(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨Z1027,Z1892,(R u127 (R u119 Z2843 119) 127),Z3913⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,Z1248,Z2109,(R u110 Z3222 110)⟩,⟨(R Z559 u79 79),(R u32 Z1411 32),(R u110 Z2361 110),Z3574⟩,⟨Z816,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2670 u50 50),Z3810⟩,⟨Z1069,(R u98 Z1938 98),(R u119 Z2891 119),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3970 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1120 82),Z2017,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z404,Z4155,Z404,Z404⟩,(R u18 Z1290 18),Z2175,Z3324⟩,⟨Z625,(R (R Z1473 u31 31) u61 61),(R u63 Z2390 63),Z3635⟩,⟨Z949,(R Z1795 u97 97),(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨Z187,Z4041,Z187,Z187⟩,Z1182,Z2051,Z3003⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2228,Z3445⟩,⟨Z671,Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3724⟩,⟨(R u82 Z997 82),Z1854,Z2781,Z3883⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4103,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1224,Z2080,(R (R Z3119 u123 123) u128 128)⟩,⟨Z520,(R (R Z1392 u95 95) u123 123),(R (R Z2299 u46 46) u61 61),Z3524⟩,⟨Z788,(R u32 Z1617 32),Z2630,Z3786⟩,⟨Z1039,(R Z1899 u97 97),(R u127 (R u119 Z2850 119) 127),Z3917⟩⟩,⟨⟨⟨Z319,Z4123,Z319,Z319⟩,(R Z1259 u17 17),(R Z2115 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z564 u79 79),Z1423,(R u110 Z2365 110),Z3582⟩,⟨(R (R Z826 u79 79) u96 96),Z1754,Z2681,Z3826⟩,⟨Z1076,(R u110 (R u98 Z1949 98) 110),Z2912,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3952,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1088 18),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z333,Z4130,Z333,Z333⟩,Z1267,(R u34 Z2131 34),(R u63 Z3269 63)⟩,⟨Z596,Z1436,(R u110 Z2371 110),Z3596⟩,⟨(R u82 Z910 82),(R Z1768 u33 33),Z2693,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3977 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1132,Z2028,Z2972⟩,⟨⟨(R u1 Z420 1),Z4160,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1302 18),(R Z2193 u59 59),Z3335⟩,⟨(R Z639 u15 15),(R (R Z1495 u95 95) u125 125),Z2440,Z3665⟩,⟨Z963,(R u34 Z1810 34),(R Z2751 u125 125),Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1190 32),Z2056,Z3071⟩,⟨Z466,(R (R Z1364 u31 31) u59 59),Z2235,Z3471⟩,⟨(R u110 Z701 110),(R u32 Z1516 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u82 Z1009 82),Z1868,(R Z2802 u114 114),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z275,Z4110,Z275,Z275⟩,(R Z1233 u96 96),Z2091,Z3195⟩,⟨Z541,(R u32 Z1399 32),(R u110 Z2311 110),Z3542⟩,⟨(R u32 Z793 32),(R u32 (R Z1629 u31 31) 32),Z2652,Z3799⟩,⟨Z1051,(R u34 Z1906 34),Z2872,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3958,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R u119 Z1990 119),Z2947⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,Z1274,(R u98 Z2152 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R Z613 u108 108),(R Z1446 u96 96),(R u110 Z2377 110),Z3615⟩,⟨Z924,Z1781,Z2700,Z3837⟩⟩,⟨⟨⟨Z173,Z4017,Z173,Z173⟩,(R (R Z1153 u31 31) u55 55),Z2041,(R Z2990 u50 50)⟩,⟨⟨Z429,Z4164,Z429,Z429⟩,(R u82 Z1319 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3385⟩,⟨Z653,(R (R Z1499 u95 95) u125 125),(R Z2459 u46 46),Z3684⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z2757,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1199 32),Z2064,Z3091⟩,⟨Z489,Z1370,Z2241,Z3491⟩,⟨(R u110 Z710 110),Z1534,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z1021,Z1882,(R u127 (R u119 Z2837 119) 127),Z3908⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,Z1242,Z2102,(R (R Z3201 u46 46) u61 61)⟩,⟨Z548,Z1404,(R u110 Z2357 110),Z3560⟩,⟨(R u32 Z797 32),(R u98 Z1735 98),Z2656,Z3805⟩,⟨Z1059,(R u34 Z1918 34),(R Z2881 u55 55),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3964 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1114 82),Z2013,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z401,Z4140,Z401,Z401⟩,(R Z1285 u81 81),Z2170,Z3319⟩,⟨(R Z617 u108 108),(R (R Z1469 u31 31) u61 61),(R u110 Z2381 110),Z3619⟩,⟨Z936,Z1791,Z2719,Z3848⟩⟩,⟨⟨⟨Z177,Z4034,Z177,Z177⟩,(R u119 Z1168 119),Z2045,Z2995⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3417⟩,⟨(R Z665 u79 79),(R u32 Z1503 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3716⟩,⟨(R u18 Z984 18),(R u98 Z1841 98),Z2768,Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4061,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1212,Z2074,(R Z3096 u59 59)⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),Z2294,Z3498⟩,⟨(R u110 Z717 110),(R Z1547 u96 96),(R u119 Z2621 119),Z3765⟩,⟨Z1032,Z1893,(R u127 (R u119 Z2846 119) 127),Z3914⟩⟩,⟨⟨⟨Z306,Z4120,Z306,Z306⟩,Z1251,(R Z2111 u97 97),(R u110 Z3223 110)⟩,⟨(R Z560 u79 79),(R u32 Z1412 32),(R u110 Z2362 110),Z3575⟩,⟨Z818,Z1746,(R Z2671 u50 50),Z3813⟩,⟨(R Z1071 u81 81),(R u110 (R u98 Z1942 98) 110),Z2897,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z3971 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1121 82),Z2019,Z2965⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,(R u18 Z1293 18),Z2179,Z3325⟩,⟨Z626,Z1478,(R u63 Z2394 63),Z3639⟩,⟨Z951,(R Z1796 u97 97),(R (R Z2726 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4044,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1184 32),Z2052,Z3004⟩,⟨(R u65 Z450 65),Z1341,Z2229,Z3452⟩,⟨(R Z694 u46 46),(R u32 Z1512 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u82 Z998 82),Z1855,Z2788,Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,Z2083,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),(R (R Z2300 u46 46) u61 61),Z3536⟩,⟨(R u32 Z789 32),(R u32 Z1618 32),(R u119 Z2633 119),Z3787⟩,⟨Z1043,(R Z1900 u97 97),(R u127 (R u119 Z2852 119) 127),Z3918⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4124,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1260 u17 17),(R Z2116 u97 97),(R u63 Z3265 63)⟩,⟨Z565,Z1424,(R u110 Z2367 110),Z3589⟩,⟨(R (R Z827 u79 79) u96 96),Z1763,Z2682,Z3827⟩,⟨(R u18 Z1077 18),Z1958,Z2920,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
