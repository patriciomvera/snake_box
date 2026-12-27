import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2088325 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128655746220096) (lf 155655) (lf 155655)) (lf 1360113478899417126) (lf 6107586579) (lf 16712114409)) (node (lf 5570224147) (lf 1482901) (lf 14832853195) (lf 3326245)) (node (lf 120409073868939) (lf 139100906021037) (lf 194621209395299) (lf 3440987)) (node (lf 127005875364007) (lf 58829979607051) (lf 139104396091565) (lf 1687630))) (node (node (node (lf 10134610055) (lf 131956025983066) (lf 10134610055) (lf 10134610055)) (lf 62126769446959) (lf 14564368595) (lf 139104597410012)) (node (lf 99516339658901) (lf 16711688375) (lf 68725718605853) (lf 3408183)) (node (lf 8117414157133615939724) (lf 11806492703664571285536) (lf 1044962122311188646) (lf 3424615)) (node (lf 15637815465) (lf 6241787981) (lf 132506789224625) (lf 126454038577176))) (node (node (node (lf 5033385995) (lf 133056611369066) (lf 5033385995) (lf 5033385995)) (lf 32439284441139) (lf 188022394503190) (lf 3162371)) (node (lf 450583) (lf 33539064487963) (lf 139103322218653) (lf 3522881)) (node (lf 6509830169) (lf 6912860231) (lf 136905372803241) (lf 3539313)) (node (lf 129205167038635) (lf 1504246261309063182) (lf 134156727894226) (lf 136349911810076))) (node (node (lf 112160656171146) (lf 133603213598867) (lf 136903762026649) (lf 3277077)) (node (lf 1946378251) (lf 35738222026781) (lf 12987084341976316379168) (lf 3440975)) (node (lf 1482925) (lf 7047159881) (lf 129758144512202) (lf 3375485)) (node (lf 11879686315) (lf 62128917192781) (lf 136905641320661) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 138551351017536) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 133605361344659) (lf 2072701)) (node (lf 12013707411) (lf 170427993702438) (lf 14698569931) (lf 3309867)) (node (lf 981886983751221386) (lf 106115557073053) (lf 16242262243) (lf 3178845)) (node (lf 1035927981531660455) (lf 120410416455883) (lf 1080994218401956012) (lf 1917034))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 132503030849709) (lf 14832836821) (lf 1139544861982818492)) (node (lf 954862087519248530) (lf 12953493657) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 2214813711) (lf 106115557105825) (lf 66528037642343) (lf 3211625)) (node (lf 1400875) (lf 15906480331) (lf 132506722107568) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 136355548954736) (lf 13624254603) (lf 13624254603)) (lf 63225610002451) (lf 8120901717) (lf 3260675)) (node (lf 100065759912082) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3260741)) (node (lf 53330676293661) (lf 127007486189767) (lf 1117020816129196200) (lf 3539315)) (node (lf 129204361715851) (lf 114912858300559) (lf 133605831098546) (lf 131953073193006))) (node (node (lf 5301723147) (lf 1089973376486105234) (lf 136903761928345) (lf 3244315)) (node (lf 3959644179) (lf 68723570860061) (lf 15101304993) (lf 3178833)) (node (lf 56628540153895) (lf 14564335817) (lf 129207784521898) (lf 3383707)) (node (lf 12685025453) (lf 132505178595529) (lf 139104933028053) (lf 119859250413626)))) (node (node (node (node (lf 4764803079) (lf 128656685744206) (lf 4764803079) (lf 4764803079)) (lf 96768768688270) (lf 5973385299) (lf 14020102025498824900700)) (node (lf 14161207443) (lf 12282388647) (lf 1810525) (lf 3440943)) (node (lf 85837127663781805736280076) (lf 139100905906333) (lf 1612345848116297766) (lf 3408225)) (node (lf 3288670247) (lf 129207314768011) (lf 62129454063665) (lf 2064508))) (node (node (node (lf 110512261243017) (lf 136354475212896) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607917) (lf 16443416725) (lf 8658067553)) (node (lf 3691192343) (lf 16711688361) (lf 121510733455517) (lf 3506491)) (node (lf 157232310468622) (lf 178126521466952) (lf 13282196226605859799080) (lf 3457387)) (node (lf 58827831894059) (lf 14027432077) (lf 63228563054643) (lf 105563585773596))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 6510288921) (lf 3449251)) (node (lf 10330573015638421454868) (lf 103916399583387) (lf 1843407) (lf 3211591)) (node (lf 123708011454621) (lf 113263121064070) (lf 1630362445917470794) (lf 3252619)) (node (lf 1053944578930204810) (lf 13893165199) (lf 66528306159669) (lf 105565330604086))) (node (node (lf 9961593105863866925062) (lf 4094074901) (lf 1794139) (lf 3408159)) (node (lf 6107389979) (lf 95509714816837451367415836) (lf 123709890961617) (lf 3359063)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 68727060930605) (lf 3506559)) (node (lf 15906349229) (lf 1008921229322191048) (lf 1117027414004367540) (lf 131953878499386)))) (node (node (node (node (lf 4764917767) (lf 138552290541646) (lf 4764917767) (lf 4764917767)) (lf 35737416622125) (lf 7852466261) (lf 139104664527069)) (node (lf 10182981059645284720658) (lf 12282405017) (lf 53332555816989) (lf 3162419)) (node (lf 121508719763613) (lf 9298023808193998979228) (lf 128108608413863) (lf 3539297)) (node (lf 11879653543) (lf 5436448843) (lf 13577380161131920359472) (lf 105563317338136))) (node (node (node (lf 1006739467) (lf 133056342933606) (lf 1006739467) (lf 1006739467)) (lf 1080969475564880044) (lf 5973270551) (lf 8658034753)) (node (lf 3691175955) (lf 1116998272919437480) (lf 139103322218709) (lf 3375425)) (node (lf 2214830105) (lf 14228750536) (lf 136904835915977) (lf 3375473)) (node (lf 102816082665643) (lf 1695823) (lf 1666395090623021106) (lf 126454307012636))) (node (node (lf 1207006484530044938) (lf 133602810945683) (lf 66526963769417) (lf 3383707)) (node (lf 10805780629) (lf 103366643761306) (lf 53332555800657) (lf 3260747)) (node (lf 123158188531868) (lf 5973286983) (lf 130307900334283) (lf 3506553)) (node (lf 7315234859) (lf 62127843434573) (lf 68727597867061) (lf 126456051843126))) (node (node (lf 113261375774858) (lf 12685058227) (lf 1558296054712647706) (lf 3522847)) (node (lf 102814874558611) (lf 139101174472891) (lf 1859683) (lf 3490135)) (node (lf 127005338443943) (lf 58829979623499) (lf 139104127639757) (lf 1425454)) (node (lf 26941189349391) (lf 1728595) (lf 1693423836756607080) (lf 113262583201856))))) (node (node (node (node (node (lf 141838208024582) (lf 131954281152576) (lf 141838208024582) (lf 141838208024582)) (lf 1360113478899417102) (lf 7718199315) (lf 16712114393)) (node (lf 3422773267) (lf 2007221) (lf 14832853147) (lf 3211559)) (node (lf 981870491076804746) (lf 139100906021021) (lf 133606435250403) (lf 3473755)) (node (lf 127005338427527) (lf 12175256455500821782538) (lf 132507057627309) (lf 1785946))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 14832804051) (lf 139104597409980)) (node (lf 117108525703317) (lf 12282306713) (lf 68725987057749) (lf 3424567)) (node (lf 8117414155484147122316) (lf 1441222253865205792) (lf 127558852591782) (lf 3457383)) (node (lf 1384585) (lf 7315628109) (lf 132506990739664) (lf 128653061865496))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 188021991850006) (lf 3187075)) (node (lf 100615582834835) (lf 32439015923739) (lf 139103053717661) (lf 3547567)) (node (lf 6510092321) (lf 5302181895) (lf 132506789159081) (lf 3391859)) (node (lf 129204227498123) (lf 1504246261309030414) (lf 134156727894194) (lf 138548935098396))) (node (node (lf 112161729912970) (lf 837769598330101906) (lf 136904298930377) (lf 3375385)) (node (lf 3959660571) (lf 68723839311931) (lf 12987084341976047943712) (lf 3457359)) (node (lf 12081004712) (lf 14027399367) (lf 129758144512170) (lf 3391869)) (node (lf 12684992683) (lf 62128917192777) (lf 136905641320629) (lf 138550679928886)))) (node (node (node (node (lf 9799024774) (lf 119860592590926) (lf 9799024774) (lf 9799024774)) (lf 96218744414351) (lf 119860996235410) (lf 68727329366077)) (node (lf 14161191059) (lf 170427993702422) (lf 14698569883) (lf 3326251)) (node (lf 1286173) (lf 139101174472877) (lf 1892455) (lf 3244381)) (node (lf 1035923583082487942) (lf 129206509478091) (lf 1135037413930401964) (lf 1966192))) (node (node (node (lf 13356032135) (lf 128657893703776) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 16443449557) (lf 3129472)) (node (lf 1237015) (lf 16711688373) (lf 105181121531399715324264476) (lf 3359035)) (node (lf 1812127759) (lf 12953460897) (lf 66528037642313) (lf 3228009)) (node (lf 32438747504683) (lf 13758980237) (lf 1085497268139327664) (lf 138548666662936))) (node (node (node (lf 10403045515) (lf 138554572243056) (lf 10403045515) (lf 10403045515)) (lf 11289668611578937106450) (lf 5973385241) (lf 3293443)) (node (lf 100065759912070) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3293509)) (node (lf 53330676293657) (lf 127007083520135) (lf 1117024664621220008) (lf 3277173)) (node (lf 129205167022219) (lf 14027448519) (lf 2007157) (lf 136351119769646))) (node (node (lf 3154239495) (lf 1482805) (lf 1008925627771322520) (lf 3277083)) (node (lf 6107127827) (lf 68723839311925) (lf 15101272273) (lf 3244369)) (node (lf 30239724199943) (lf 15638077641) (lf 1941613) (lf 3408255)) (node (lf 11879686285) (lf 132506252353743) (lf 139104933028021) (lf 123157785346106)))) (node (node (node (node (lf 1543626759) (lf 131955220676686) (lf 1543626759) (lf 1543626759)) (lf 96768768655502) (lf 6241820755) (lf 14020102025498824900668)) (node (lf 12013756563) (lf 12282388631) (lf 53332555817045) (lf 3457327)) (node (lf 121506840682651) (lf 7084401006900703232156) (lf 1612345848116068390) (lf 3440993)) (node (lf 7046766631) (lf 981897982156300426) (lf 13577380161132188991568) (lf 85772107743256))) (node (node (node (lf 92369178402950) (lf 138553498501216) (lf 92369178402950) (lf 92369178402950)) (lf 132504104607913) (lf 9003002018649834406036) (lf 8658067521)) (node (lf 204823) (lf 16711688345) (lf 139103053766861) (lf 3522875)) (node (lf 157232310435854) (lf 1679561) (lf 136905372803303) (lf 3506539)) (node (lf 58827026554891) (lf 15906611405) (lf 1666395641519816786) (lf 113260167282716))) (node (node (lf 13624369291) (lf 133602945179827) (lf 8120901705) (lf 3482023)) (node (lf 10330573015638421454856) (lf 102816351084699) (lf 1794255) (lf 3342663)) (node (lf 123708011454617) (lf 126457663250566) (lf 1630362445917470762) (lf 3375481)) (node (lf 1053944579064422538) (lf 936862535504150670) (lf 68727329415253) (lf 113261912113206))) (node (node (lf 113811198697611) (lf 7852236853) (lf 51133398278171) (lf 3440927)) (node (lf 50031738707987) (lf 106115557187765) (lf 123709890961569) (lf 3408215)) (node (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 139104396091627) (lf 3539327)) (node (lf 15906218125) (lf 1080978823360118984) (lf 1135041812513849524) (lf 133053390143546)))) (node (node (node (node (lf 4765048839) (lf 123159932829786) (lf 4765048839) (lf 4765048839)) (lf 62125695688749) (lf 7852499029) (lf 139104664527037)) (node (lf 10182981059645553156114) (lf 16711606453) (lf 68725718605909) (lf 3277107)) (node (lf 6936696433977169445004) (lf 1581121) (lf 127008828350631) (lf 3162467)) (node (lf 1384615) (lf 6241755211) (lf 132507057856721) (lf 113259898847256))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 1080969475564880040) (lf 5570617367) (lf 8657969249)) (node (lf 188435) (lf 1116992775226982552) (lf 123709890928797) (lf 3440961)) (node (lf 4362346525) (lf 1630279) (lf 136904835915945) (lf 3457393)) (node (lf 96218878664843) (lf 44535523106831) (lf 134706483716275) (lf 128653330300956))) (node (node (lf 95118293049483) (lf 102816619585683) (lf 66526963769369) (lf 3244301)) (node (lf 14563877013) (lf 102816283967642) (lf 12987084341976316444752) (lf 3342667)) (node (lf 160532187676712) (lf 7047028807) (lf 130307900334251) (lf 3539321)) (node (lf 4094042157) (lf 53331750412361) (lf 13724918087124272185396) (lf 128655075131446))) (node (node (lf 113261375774854) (lf 12148170901) (lf 1558296054712582170) (lf 3178789)) (node (lf 102814874558603) (lf 103916399665309) (lf 63229100089443) (lf 3539287)) (node (lf 100616656707719) (lf 58829979639883) (lf 139104127639725) (lf 1490998)) (node (lf 26941189316623) (lf 6107603027) (lf 1693423836756607064) (lf 119859653066816))))) (node (node (node (node (node (lf 1138823) (lf 133053792796736) (lf 1138823) (lf 1138823)) (lf 1360113478899384334) (lf 12470512453668838203410) (lf 16712016089)) (node (lf 5570256915) (lf 16443220149) (lf 121510733439179) (lf 3309863)) (node (lf 981886983818403986) (lf 106115557138589) (lf 15705358563) (lf 3490139)) (node (lf 127005875298439) (lf 12175328513094859710474) (lf 139104127393965) (lf 1835104))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 62126769446953) (lf 16443416787) (lf 139104597278908)) (node (lf 810733705035423890) (lf 16711606441) (lf 68725987057741) (lf 3473719)) (node (lf 8117414157133615890572) (lf 12953559217) (lf 127008761233574) (lf 3506535)) (node (lf 1908905) (lf 14027432139) (lf 132506990739632) (lf 131951596797976))) (node (node (node (lf 10403029131) (lf 138554169589866) (lf 10403029131) (lf 10403029131)) (lf 32439284424723) (lf 1777753) (lf 3195139)) (node (lf 100615582834823) (lf 1414163272303001642) (lf 139103053652125) (lf 3178821)) (node (lf 35736342732825) (lf 6912794631) (lf 1117024664621465768) (lf 3424627)) (node (lf 102816082649227) (lf 1504245711217672206) (lf 134156727763122) (lf 119858445107246))) (node (node (lf 1171471) (lf 1089973376620331187) (lf 123709622395033) (lf 3490073)) (node (lf 6107144219) (lf 68723570860085) (lf 15101305049) (lf 3490127)) (node (lf 1368103) (lf 14564270279) (lf 129758144315562) (lf 3416479)) (node (lf 11611234445) (lf 12396716473473078755400) (lf 139104664576213) (lf 105565599039546)))) (node (node (node (node (lf 1105927) (lf 123159127523406) (lf 1105927) (lf 1105927)) (lf 792729753094504590) (lf 133055135768722) (lf 68727329235005)) (node (lf 10403111059) (lf 170427993604118) (lf 14698504347) (lf 3359023)) (node (lf 51131384602653) (lf 139101174472861) (lf 56631493189671) (lf 3318163)) (node (lf 1035927981128999046) (lf 129207314784459) (lf 1135039063399170220) (lf 1982578))) (node (node (node (lf 7305658333200028598407) (lf 131956428636256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849705) (lf 16443482325) (lf 8658067577)) (node (lf 1677910035) (lf 16711590041) (lf 139103322218715) (lf 3391803)) (node (lf 1288047087359016974) (lf 106115489988768) (lf 66528037642281) (lf 3342697)) (node (lf 58827026571307) (lf 14832771277) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 11289920813158069854226) (lf 6510288969) (lf 3326211)) (node (lf 100065692762246) (lf 103916399648939) (lf 9298154428528259072156) (lf 3342661)) (node (lf 106113677893785) (lf 127007486173319) (lf 1925227) (lf 3309941)) (node (lf 837765199746654346) (lf 14027448463) (lf 68727597867123) (lf 138550143057966))) (node (node (lf 5301723143) (lf 4094074931) (lf 1117015867454554264) (lf 3375389)) (node (lf 3959644171) (lf 68723839311917) (lf 15101272225) (lf 3162451)) (node (lf 56628540203047) (lf 14027399305) (lf 68727060930667) (lf 3441023)) (node (lf 15906250925) (lf 132506252353741) (lf 136905641074869) (lf 126456320278586)))) (node (node (node (node (lf 2617368583) (lf 133054732320846) (lf 2617368583) (lf 2617368583)) (lf 96218677297294) (lf 7852433491) (lf 14020102025498824769596)) (node (lf 14161240211) (lf 100617260679318) (lf 53332555817037) (lf 3506479)) (node (lf 121506572230805) (lf 9298023808194401697964) (lf 1612345298024710182) (lf 3490145)) (node (lf 3288670217) (lf 1053962173263995018) (lf 13577380161132188991536) (lf 100065759117336))) (node (node (node (lf 109962438189190) (lf 128658296356966) (lf 109962438189190) (lf 109962438189190)) (lf 864788446912544936) (lf 5973368903) (lf 8658034801)) (node (lf 1677910023) (lf 16711491737) (lf 121510733389981) (lf 3178813)) (node (lf 157231907782670) (lf 1745097) (lf 132506789404873) (lf 3539307)) (node (lf 10994520702001000833034) (lf 15906480269) (lf 1666395641519816754) (lf 119857237147676))) (node (node (lf 13624500363) (lf 102816485367955) (lf 5973286937) (lf 3514795)) (node (lf 10268893333) (lf 103366643826858) (lf 15034171598) (lf 3162443)) (node (lf 105563922071704) (lf 1646665) (lf 1630362445917274154) (lf 3424633)) (node (lf 1417261) (lf 1712209) (lf 68727329415221) (lf 119858981978166))) (node (node (lf 113811198697607) (lf 7852171285) (lf 50033349713947) (lf 3473695)) (node (lf 50031738707979) (lf 106115557187757) (lf 123709890896033) (lf 3424599)) (node (lf 100617059377319) (lf 1663051) (lf 132507057873101) (lf 1245208)) (node (lf 8707709976289488486540) (lf 1080987069898670284) (lf 1135043461982617780) (lf 136351925076026)))) (node (node (node (node (lf 9597689991) (lf 126458467762266) (lf 9597689991) (lf 9597689991)) (lf 35737416622121) (lf 6241820693) (lf 139104664395965)) (node (lf 86321931657363) (lf 12953510057) (lf 68725718605901) (lf 3309875)) (node (lf 8117288054694580748428) (lf 1441222253865304112) (lf 127558852821190) (lf 3309923)) (node (lf 15637749927) (lf 7315497035) (lf 132507057856689) (lf 119856968712216))) (node (node (node (lf 5033287691) (lf 138553901154406) (lf 5033287691) (lf 5033287691)) (lf 1080969475564863656) (lf 188022394601542) (lf 8657969217)) (node (lf 3691175943) (lf 1116998272785121432) (lf 139103322218701) (lf 3473729)) (node (lf 6509830173) (lf 5302198343) (lf 128108608430249) (lf 3482023)) (node (lf 129204361732267) (lf 43435743043599) (lf 134706483585203) (lf 131951865233436))) (node (node (lf 112711552835723) (lf 133603213631667) (lf 136904298930389) (lf 3244303)) (node (lf 7969714099905612644488) (lf 1548349) (lf 12986944727638820388896) (lf 3359055)) (node (lf 1417385) (lf 5973352521) (lf 130307900137643) (lf 3187075)) (node (lf 7315267629) (lf 62127843434569) (lf 13724936101522781667380) (lf 131953610063926))) (node (node (lf 1812111379) (lf 16443154611) (lf 1558295504352788506) (lf 3195173)) (node (lf 120409073885339) (lf 139100906021045) (lf 194620672491619) (lf 3359067)) (node (lf 127005875314855) (lf 50033081278475) (lf 130307900154029) (lf 1523770)) (node (lf 25841409253391) (lf 7718215763) (lf 1693423836756508760) (lf 123158187999296))))) (node (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 1360112928808026126) (lf 133605361361107) (lf 136905574121688)) (node (lf 10403094675) (lf 1499191) (lf 121510733439131) (lf 3260715)) (node (lf 981886983818403978) (lf 139101174472885) (lf 16242229475) (lf 3539291)) (node (lf 819750800968704134) (lf 12175328519691929477130) (lf 1135039063399416012) (lf 1884262))) (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (lf 106114751783085) (lf 14295916693) (lf 139104060407996)) (node (lf 954862087250813074) (lf 16711606425) (lf 68725987057693) (lf 3506487)) (node (lf 2214813719) (lf 12953559201) (lf 1908841) (lf 3539303)) (node (lf 15637749897) (lf 14832738507) (lf 132506990543024) (lf 133051108442136))) (node (node (node (lf 11476770955) (lf 133057014022256) (lf 11476770955) (lf 11476770955)) (lf 63225878470707) (lf 6510288981) (lf 3227907)) (node (lf 83573018345606) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3227973)) (node (lf 53328528777241) (lf 12027736546106405347334) (lf 1080992019110232232) (lf 3506547)) (node (lf 129205167055019) (lf 14027448523) (lf 1099011914909499570) (lf 128654538260526))) (node (node (lf 3154239499) (lf 1089971177462849682) (lf 136904298930329) (lf 3522841)) (node (lf 50031738724379) (lf 68723570860077) (lf 15101305041) (lf 3539279)) (node (lf 30239724216359) (lf 15638012103) (lf 1062978719843958954) (lf 3359103)) (node (lf 15906218155) (lf 132505178595533) (lf 139104664576181) (lf 113262180548666)))) (node (node (node (node (lf 1006706695) (lf 126457662455886) (lf 1006706695) (lf 1006706695)) (lf 96768768688294) (lf 133055538421906) (lf 68726792364093)) (node (lf 12013723795) (lf 1396146124410372118) (lf 990912328639266970) (lf 3408175)) (node (lf 85837127663781805736280084) (lf 139100905971869) (lf 1612345848116297798) (lf 3375457)) (node (lf 1384489) (lf 129206375243915) (lf 1974385) (lf 2031736))) (node (node (node (lf 110511187370119) (lf 133055940280416) (lf 110511187370119) (lf 110511187370119)) (lf 132504104607919) (lf 14832803989) (lf 8658067569)) (node (lf 1677910023) (lf 12953395353) (lf 139103053766869) (lf 3440955)) (node (lf 157232310468630) (lf 630857) (lf 13282160193960348811304) (lf 3391851)) (node (lf 32438747488267) (lf 15906513101) (lf 64329148424243) (lf 102265050841116))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 11289920815357093109778) (lf 8120967257) (lf 3350935)) (node (lf 48930482233367) (lf 103916399648923) (lf 1843419) (lf 3162439)) (node (lf 123705863938201) (lf 126457663258823) (lf 59930564976683) (lf 3342709)) (node (lf 1053937981860438154) (lf 13893197967) (lf 66528306159701) (lf 102266795671606))) (node (node (lf 5301985295) (lf 7852171315) (lf 1117015867454455960) (lf 3359007)) (node (lf 6107127819) (lf 68723839311901) (lf 15101206689) (lf 3342675)) (node (lf 56628540137479) (lf 15638143177) (lf 68727060930637) (lf 3473791)) (node (lf 12684992653) (lf 132506252353737) (lf 1135043461982863540) (lf 128655343566906)))) (node (node (node (node (lf 4764852231) (lf 136353267253326) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 6241853525) (lf 14020102025498287898684)) (node (lf 14161436819) (lf 12953510069) (lf 68725987057755) (lf 3522863)) (node (lf 121506840682637) (lf 9298010295745849426076) (lf 128108608643239) (lf 3514795)) (node (lf 7046832169) (lf 1679437) (lf 13577380161132188794928) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 131956831289446) (lf 1138699) (lf 1138699)) (lf 1080961229026328744) (lf 5973368855) (lf 8658034785)) (node (lf 3691192343) (lf 864791196094234776) (lf 139103053766813) (lf 3350935)) (node (lf 1318945) (lf 1745101) (lf 132506789404841) (lf 3285391)) (node (lf 10994736874783114616842) (lf 8707854109071898132620) (lf 1666395641519685682) (lf 123155772080156))) (node (node (lf 7453250302387237781643) (lf 133603213615283) (lf 8120901657) (lf 3547567)) (node (lf 14563877015) (lf 103366643826842) (lf 1843297) (lf 3244363)) (node (lf 123156108116120) (lf 5436416071) (lf 1630361895557480490) (lf 3449251)) (node (lf 4094009387) (lf 53331750412365) (lf 68727597867093) (lf 123157516910646))) (node (node (lf 113259295359110) (lf 1482931) (lf 1558296054712647754) (lf 3490079)) (node (lf 85232590957988797898440714) (lf 106115557187741) (lf 1013430876934635680) (lf 3473751)) (node (lf 96218610196615) (lf 50033081294923) (lf 132507057873069) (lf 1277980)) (node (lf 1433647) (lf 1080987069898670280) (lf 13872528070710125199448) (lf 138550948364346)))) (node (node (node (node (lf 11208302727) (lf 128657491050586) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 7852433429) (lf 139104127525053)) (node (lf 117108525670547) (lf 12953510041) (lf 51133398229021) (lf 3359031)) (node (lf 8117414157133615939732) (lf 1441222253865304096) (lf 127558852821158) (lf 3342691)) (node (lf 1450153) (lf 5167996941) (lf 132507057660081) (lf 123155503644696))) (node (node (node (lf 2885902347) (lf 131957099724906) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 188022394601494) (lf 8657838145)) (node (lf 188423) (lf 1531963) (lf 123709890863261) (lf 3506497)) (node (lf 4362346521) (lf 6912811079) (lf 136905372803273) (lf 3506545)) (node (lf 102815948431499) (lf 1504246261309063238) (lf 133605898215603) (lf 133051376877596))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 123709622493337) (lf 3227925)) (node (lf 1269787) (lf 35738222026805) (lf 12987084341976316444704) (lf 3408207)) (node (lf 1482921) (lf 5436416009) (lf 129207851638955) (lf 3219847)) (node (lf 7315365933) (lf 62128917192783) (lf 139104933028083) (lf 133053121708086))) (node (node (lf 1812127763) (lf 1548469) (lf 14832853203) (lf 3309861)) (node (lf 120409073868947) (lf 103916399599773) (lf 194621209362531) (lf 3391835)) (node (lf 100617059360903) (lf 58829174300683) (lf 139104396091597) (lf 1572928)) (node (lf 11142049619144025096206) (lf 7718264915) (lf 136905641238745) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214e3bc82210efd 0x19ba42ac3df077d 0x215e35c866f8ed2 0x1d5c3484859825e) (w 0x20a429488308d23 0x21763b486b890b7 0x2124416845b0f49 0x2186078812e90bf)) (q (w 0x1dd2360c6570d81 0x195435f486388b6 0xb5a432c6770646 0x1d5c3aa486781be) (w 0x1e3a435c6bb10d3 0x3c43f5486d90c6 0x21c6281851c90df 0x1c4a439c7690d19))) (q (q (w 0x1d563aa88758eae 0x138a43bc5fb09c6 0x14a42fb48798286 0x21f607887ec90f7) (w 0x18aa43fc66f0e1d 0x1d4c440c6590ece 0x22163b487529107 0x1d9a443c7690e1d)) (q (w 0x18ac444c70f0ed2 0x1aaa446c4e31117 0x194c39146ab8ed2 0xa52448c515111f) (w 0x221434f48938336 0x225644185f8910b 0x152a44bc36b0a95 0x1da439c4899833a)))) (q (q (q (w 0xccc1ca489b8ece 0x227e3aa85fa913b 0x85233cc6570cf1 0x5b410048a1838e) (w 0x229611083229147 0x229e41084990f79 0x18aa454c8830bf5 0x19dc32a88ab8ee2)) (q (w 0x1a4c39e8674915b 0x22c60608860915f 0xb843da48b38286 0x3c409848b5863e) (w 0x80a45cc143116f 0x50c3c248bb8362 0x22fe227888c917b 0x1a62460c2610015))) (q (q (w 0x56c126867b0eba 0x1a66171831c849b 0x1652461c2830be9 0x1592462c21f0a5a) (w 0x15dc463c211009e 0x219a464c1bd0452 0xc7c09888cb85ba 0x196432986b90cea)) (q (w 0x4ca32cc68d0d26 0x98a346c1410162 0x79c31148cd84ee 0x1aac35c48cf83c6) (w 0x5340a787fc8d57 0x1ff4256880891a3 0x15cc2d148d38ff6 0x196c3a8865e91ab))))) (q (q (q (q (w 0x197e0c0851e8cb7 0x158246bc5df0b89 0x215c09948d98ae6 0x202417b87f691b7) (w 0x237e154816291bb 0x237418683030fc9 0x1d8c3b2871091bb 0x238e29f860691c3)) (q (w 0x1afc472c7170e29 0x1b8e39e86e291cf 0xb0c14748e98ede 0x1b9638b86e48587) (w 0xc1c0b148eb8d2a 0x194632886a291db 0x23be07c80fb0015 0x1c3c37ec7690df9))) (q (q (w 0x23ce32a86b091e3 0x19c4356c7650d59 0x23ce479870491eb 0x53446886311011) (w 0x23de319883291a3 0x23460a788d10c7e 0x1b3247cc6fd0ec1 0x23ee34083310c9e)) (q (w 0xce23b6c76d0c55 0xcb247ec4bd0972 0xc2c31388ff83da 0x240e15788de9203) (w 0x1a4a482c181041d 0x2408249078ca6 0x1da434f4105820e 0x1a7e43585fa820f)))) (q (q (q (w 0x1a9a484c23f058d 0x19dc146890b8caa 0x243e3ab86f4921b 0x244e22089118ce6) (w 0x1d4c378c7690de1 0x245e3288672922b 0xce42f883af0c41 0x19dc485828e9233)) (q (w 0x1cf43b7491b848e 0x814349c62b0d26 0x1a5e32b8696923b 0xc2c48fc2270659) (w 0x248e0c082949243 0x1f82259c4b30671 0x1c3a492c7d7089e 0x1d943b149278de2))) (q (q (w 0x195632a86769253 0x240a495c22b02c5 0x89c0b1492d85ea 0x24c63628330925f) (w 0xcb2499c2af02c5 0x193c34049358616 0x12c10a464f82b6 0x24c148800b0d03)) (q (w 0x24de0dc82d905aa 0xb5a497c22b125d 0x14416a493985f2 0x21cc387493b85ae) (w 0x24f6473832090e7 0x159249fc1c7041d 0x140c2b14941838e 0x1b763b486dc9287)))))) (q (q (q (q (q (w 0x1bfa3b4c3c30e1e 0x1bce37989458eca 0x251e41e85331095 0x19d24a4c5df0c0d) (w 0x18b4418494b8dc6 0x18ec418494d8c62 0x18dc403494f8c6a 0x18e441849518ffa)) (q (w 0x148a4a8c9510c7e 0x1f824a9c1790a6e 0x24d24aac7d70c6e 0x1bda49ac163125e) (w 0x1a443514957911e 0x1a8e118832c8d23 0x244c09949598616 0x1b863ab86e092b7))) (q (q (w 0x8524aec1810a45 0xffc40e495f8302 0x1f0a4b1c83912c3 0x1d9a4b2c2e305c2) (w 0x2176315832110ba 0x259e3fd83ff1009 0xb62432c8650265 0x2a2340c1c50d02)) (q (w 0x456043842f022a 0x2a24b4c4fb1055 0x39440d427b84f6 0xdac2a4496b8f6e) (w 0x84a4b6c5a70b4a 0x1dc24b7c1750456 0x19de33b87718e2e 0x21224b8c8ad0265)))) (q (q (q (w 0x253e4a7882d0c6e 0x25ce1b4836f0b51 0x14224bac6530e75 0x206a4bbc0530aca) (w 0x25e63db88330942 0x25ee0f181f10ac9 0xb224bec3af0b19 0xaea4bfc2e90362)) (q (w 0x99a4c0c15d02c2 0xb544c1c2d90126 0x1d163ab8744930b 0x16a42d283af0b15) (w 0x16a24c4c1a5130f 0x162c19983af0a92 0x96c16b498b92da 0x6260cd8188931b))) (q (q (w 0x263e3a187650d41 0x17f24c8c23f05a9 0x9fc16b49938ea6 0x7840b1499584ee) (w 0x266635c831e932f 0x266e18f86ab058d 0x6e44cec19f02c5 0x81a4cfc213042a)) (q (w 0x78c0e746918d22 0x8fc4d0c2d705b6 0x26963ae86409347 0x269e0ad80030cf6) (w 0x1d0a0d6c1ad0366 0x263c14541b38eca 0x263e039800a8e87 0x190632186410005))))) (q (q (q (q (w 0x742321c5cd0b6d 0x8b40b149a983c2 0x8544d482129357 0x26b617d81629353) (w 0x1f2a355c6ab0591 0x99a3e5c7f50362 0xfa419c49af84f2 0x195e32b86b287d3)) (q (w 0x1452359c5cd0c29 0x194c35249b182da 0x14402985689367 0x1340278568936b) (w 0x1cec32986bc936f 0xb7431246538646 0x15cc310473b8b96 0x12be25784b29373))) (q (q (w 0x1cc2259c42b0be1 0xa1431047318e7a 0x7a4108473d8c4e 0x66410849bb83c6) (w 0x1c8e4d98722937b 0x189c31082850be1 0x26fe12382c69367 0x1cba4e0c1b10aa9)) (q (w 0x9e4131472f8eca 0x271621686269387 0x1bb6362875d0dd9 0x206236ac75d0da9) (w 0xc2c0b149c78b9a 0x272e17c86249393 0x1e2a4e6c2210f15 0x15b430b49cf90a6)))) (q (q (q (w 0x274e2fa85c293a3 0x8f23abc7570e41 0x6842a449d582c2 0xc4a2a4c5a30b4e) (w 0xfac2d349d783d2 0x276e231833893b3 0x20024eec15d0579 0xa0c2f949df8aca)) (q (w 0x115c2fd49e18c0e 0x8ec0ae823893c7 0x144c391828c8473 0x1c8e13b82b68477) (w 0x279630381a50a8d 0x16222aac7310aa9 0x279e310862503e2 0x23fe4be81f111fd))) (q (q (w 0xa544f4c19b0315 0x27b613f832c93d7 0x27be0af8161046e 0xcc400189a50d89) (w 0x90412289a68d8b 0x27c614285f4934b 0xa0c4ce49f38c3a 0xbe417b84cc93eb)) (q (w 0xcb40cf82ba93ef 0x27ee1f7833893f3 0xa524fec4f90b85 0x97416d49ff84ba) (w 0x280e17a82d89403 0x188247dc8fb02b5 0x18fc4044a058856 0xd941a84a078c62))))))) (q (q (q (q (q (q (w 0x24f649e84de9413 0x132626483370995 0x58a265c7170e7d 0x10b42e0473f8336) (w 0x12c011800a9417 0x283e0d28606941b 0x137a508c42b0be9 0x2cc0974a1390fe)) (q (w 0x285e12e85c8942b 0x22a250cc7650ce1 0x222c26f4a1b8b9a 0x287e4a2876a943b) (w 0x125c510c62b08ee 0xdf43624a238c62 0xd8c2914a2586ee 0x245c0994a2786d6))) (q (q (w 0xbbc18f4a298516 0x16f42f84a2b8c66 0x1a7c18f4a2d84fa 0x15b42a8469f8c72) (w 0x28c629985a8945f 0x1bfa519c5e31339 0x11ec43086ff9432 0xfec3624a1981e2)) (q (w 0x117c19c4a358802 0x149c2d44a3788ca 0x276e22e89da9473 0x11ea4fdc3ed13f5) (w 0x58a51dc37b01ca 0x5e40058a3d8376 0xa1416a4a3f8306 0x21fc2714a4184fa)))) (q (q (q (w 0x4ba522c1311487 0x26f410a4a4781c6 0x11e447884de937b 0x18ac33b813091e3) (w 0x1b6a524c06f0cef 0xc1c2864d0d6e 0x29362bc85609497 0x1be2265c4cb0e29)) (q (w 0x245c14547159216 0x293e15881629217 0x1bd637a887509bd 0x21d621f89110265) (w 0x4ba528ca43025d 0x294e06089139226 0x29560be85370a3d 0x1be252bc3db09c5))) (q (q (w 0x11043b8c62b0ee2 0x296e3b5862a94b3 0x287252ec1e70399 0x1d943b54a5f892e) (w 0x1d9631587638ec6 0x1b34198476b8c22 0x298614e81628d9b 0x15a2531c59b0c0d)) (q (w 0x136a532c58d03ce 0x1be23b3c767110e 0x1d8c30b46f98e2e 0x30452c47638c56) (w 0x299e00481cc910f 0xb2c534c6570ee5 0x1b045154a6b8c56 0x1b0c3544a2b8e32))))) (q (q (q (q (w 0x18ac14587730d53 0x2872537c0b714db 0x1aa41474a718296 0x29d6060812e94e7) (w 0x58a44dc89b0c55 0x1c343a64a77854a 0x29e619885dd0d96 0xa5253dc5290a1d)) (q (w 0x147a53ec5250052 0x2a0629d8a7f8336 0x147a541c27702c5 0x94c2e14a8582fa) (w 0x141a84a878bc6 0x1b1c1984a898726 0x147c01583508d8f 0x1492546c51d1517))) (q (q (w 0x181a44cc51d1132 0x177c3104a8f8a66 0x2a4e07882ca9523 0x11ea54ac0a70239) (w 0xf41c34a9781e2 0x1b2e36583309533 0x17d254dc5f50b89 0x2a762e085c904fa)) (q (w 0x14c22edc74d0bb5 0x64e28785150326 0x18aa298c1e10399 0xfec512474d8ece) (w 0x1bb419847678802 0x1c1638b87048ddb 0xa2a534ca690c55 0xcdc1f94a9f8182)))) (q (q (q (w 0x2a8e05184329543 0xe4a515ca2b09bd 0x2a962b1856100aa 0x1c82534ca69058d) (w 0x12e431046e18dc2 0x8c40b147218bca 0x18ac44484e0954f 0x11e2554c4971113)) (q (w 0x188250fc62b143e 0xd041df4aab91fa 0x2abe1a08854955b 0x168a558c08f0015) (w 0x23a43154ab38a66 0x9ee044827a91d3 0x27ca4e7c31b139d 0x18d443d49f3885a))) (q (q (w 0x21e631f887890f7 0x24f2462c6351189 0x192c001493d8c7e 0x193632680028c97) (w 0xa322c6450005 0x192400146478c8e 0x192633d815a8007 0x56a33dc67d02b5)) (q (w 0x1b24198415b8cfe 0x19f63b9862a8663 0x1992315c76f0c55 0x1b0c33346658e2e) (w 0x19fe3ae871a8ccf 0x1912361c75d0d9d 0x1d7c33d46458ebe 0x1b263a8872a8cf7)))))) (q (q (q (q (q (w 0x1b1a323c7510c8d 0x1cdc34346c78ea2 0x1b3e39b86d88d0f 0xcc2001c7370005) (w 0x1c3432543318e6e 0x1b2e38686ca8c97 0x1932345c6b70d15 0x1094516464d8d6e)) (q (w 0x1a6631986988d6f 0x297a36cc05112ed 0x18c4554470d8c62 0x1c6e4ab850e8e2f) (w 0x1cae22984490d95 0x11f4221812b0789 0x18ac4a2890f0dc6 0x58a39bca5b0eda))) (q (q (w 0x78c0b147518bc6 0x1d7e1bd8aac8ebb 0xc7a149c2931199 0xecc2d3476f85c2) (w 0x255e02881ce8ee7 0x25de003809113d5 0x1ae2516c10305ad 0x226c2cb4a5f9102)) (q (w 0x2ab611981629553 0x1a7255ac6ff0261 0x8c45564ab78c96 0x2ae60728a74955b) (w 0x282a55dc57f0a91 0x10942e44a0b8846 0x16040b144258b86 0x2afe4a58130957b)))) (q (q (q (w 0x7b42c54ac1878a 0x4722c5c5a30b52 0x2ec3264ac3808e 0x2b1e0998ac5817e) (w 0x2a3a176c2ed0c9d 0xcf43624ac98bc2 0x6140054acb8686 0x2b3e4a28a5a959b)) (q (w 0x102a568c4a11475 0x25c2054ad38122 0x2b5e326871e95ab 0x17f256cca5f0645) (w 0x85c293832310d6 0x1bba435c5a70b46 0xaa45534adb8c9a 0x2b7e1fc85c495bb))) (q (q (w 0x27f2570c0e51429 0xbe431349fd847e 0x2aa62b68aa895c7 0x2b22572c8ad1429) (w 0x14dc0b14ac988ba 0x22ac32a812e95cf 0x2bae3b0861495d3 0xc7a576c2ab149d)) (q (w 0x27d43124aef94be 0xc0c31249f5865a 0x2bce19e8a2495e3 0x2bd627c85cb0b65) (w 0x2a92396c64d0e59 0x1cec2fd4af78ae6 0x1bc43608753063e 0x1ca42974af98df6))))) (q (q (q (q (w 0x2b5c27e452f8cf6 0x2b5e06280dc8e53 0x58a395c72b0e39 0x15bc47d4305860a) (w 0x24a430945718ae2 0x8c417a832c91f7 0x2bf644d859295f7 0xd1a57fc27f02c5)) (q (w 0x279a369c64d0da6 0x17a43104b018bd2 0x2c162998a8c9607 0x2c1e07284a108f1) (w 0x189a4bbc09712ed 0x8fc16b4b09850a 0x1d143804b0b81be 0x48404380a6961b))) (q (q (w 0xe9c2b04b0f824a 0x179c0b14b11954a 0x28861bd8a209627 0x1d3258ac06d0d89) (w 0xeb41f8474d87be 0x2c6627d8550962f 0x130e26184c50671 0x1842502c4291409)) (q (w 0xa8c0b14b1b8ada 0x169c1b585a4963b 0x2c862818a9c963f 0xd0c22080130789) (w 0x2c9628185609647 0xefa593c5e70b85 0x1932594c3a10736 0xf0c1df803d0026)))) (q (q (q (w 0x110404084048027 0x1c2c2544b2b887a 0x1c7427e44a98d8e 0x15d41c685608e17) (w 0xf0c54c83be965b 0x2cbe2e68b1a9533 0x1492598c27d02c5 0xd2e00581850696)) (q (w 0x2cce29283670a3d 0xb6259ac15d030d 0xe9c5524b3785f2 0xb6259cc503164a) (w 0x23524d7c2db135e 0xa2a59dc36906de 0x3ec16c4b3d847e 0x1a625a0c1cb167f))) (q (q (w 0xb8c42e4b43844a 0x2d1e1a0843c968b 0x175c2b882250639 0x2d2630b86150bb2) (w 0x15a42b081c10b19 0x2d360e082d89697 0x15bc2c94b4f85ea 0x14d42c54b5187b2)) (q (w 0x14d4283458b8666 0x2d4e2b988d5154a 0x58a5aac27f0e7d 0x1cec18f4b578602) (w 0x252c1e04b599152 0x2d6e17e8b569297 0x12c625a84b10671 0x12d654c86d51261)))))))) (q (q (q (q (q (q (q (w 0x147c28e802b030d 0xa5413b82688dab 0x100c05d844284d3 0x2d7e29f833896bb) (w 0x2a325b0c5390a39 0xce25b1c51d06ca 0x2782230c46908c2 0x168a234c3350a7e)) (q (w 0x25ec3134b658aea 0xad40b14b678af6 0x2dae171831e96d3 0x29325b6c2e30641) (w 0xc043134a4d871a 0xbf43124b6f8af6 0xdac4f04b718bd6 0x193436d4b73866a))) (q (q (w 0xf0c54c806900da 0x16ca54cc34116ba 0x2a5bac76d0e8a 0x96c14a498d931a) (w 0xbec12882d696ef 0x2dee14285f296f3 0x15ec5bec3110c4d 0x15040cf85a496ff)) (q (w 0x2e0e0f082349703 0x2e162a3815f0be5 0x2a5c3c9fb11a9 0x2d044c64b8984b6) (w 0x2e2e1288162931b 0x2d925c6c3ff168d 0x1dc45c64b6593f6 0x2e3650781628ee3)))) (q (q (q (w 0x58a5c7c1f10c49 0x2c40974b918b06 0xc1618483049727 0x17125cac25d05ad) (w 0x188a5cbc5e304ae 0x15fc5484b998b02 0x2b542e14b9b8672 0xe2c19c4ad58b82)) (q (w 0x1504299818a8717 0x2e762f483388317 0xce25cfc57b0c45 0x2c0c19c4b019602) (w 0x4c40708ac69607 0x10f400c834681c3 0x15e44d94019887e 0x1d5426f4ac78672))) (q (q (w 0x2e8618588ec8eab 0x88e11182250c9d 0x4ca112c0df0261 0x1b2c2ed4ba38182) (w 0x17022edc2730832 0x176c30846cb8bc2 0xf9c1f445db8c2e 0x2e460cf8b9087d3)) (q (w 0x15cc59d8a050671 0x2cee0cf85a8940b 0xcb200fc01f0069 0x2e9611885a703e2) (w 0x92a5d3c26105b5 0x19740384ba98d36 0x132c27140718c8e 0xd2c19c44cb8b26))))) (q (q (q (q (w 0x197614181628697 0x26ce19b857f1365 0x16225b0c34916c1 0x16441914bab866e) (w 0x21a435c84e30bfa 0x22ac3b6888111ca 0x47c0f78062975b 0xffc21f4baf823a)) (q (w 0x2ece1ff843c9763 0xb5a5dac5cd0d3d 0xffc43a4bb79182 0x169c4e748758166) (w 0x23ce47982c89773 0x28a2563c8fd158d 0x179c3124bbb8162 0x2efe2f38622977b))) (q (q (w 0x2b425e0c6e50e65 0x195c1644ab5956a 0x2f162c08aec9787 0x15fc31085ff0b45) (w 0x2f1e0f686228bff 0x8da5e4c2f302c5 0x15c25e5c15f02c2 0x18a5e6c5d90bae)) (q (w 0x39c23c4bcf8756 0x2f4e17a8aec97a3 0x28aa5eac5031131 0x71c16d4a2b894e) (w 0x2f66281856897af 0x15c25edc1a90421 0x26b2296c52b0a5a 0x3b43264bdd85fe)))) (q (q (q (w 0xbac18f4bdf81d2 0x86410e864897c3 0xb8c3558b6c97c7 0x3ac077864a8d57) (w 0x12fc25d833896db 0x2f9e16f831e97cb 0x86610c821d02b5 0x87616c827905b5)) (q (w 0x17025f4c0fd05b1 0xb625f5c42b0842 0x140c5f54bed838e 0x2fc6114821097df) (w 0x2fce4de818d0429 0x58a5fac2790c49 0x249c43c4bf782f2 0x249e01e8a4a90f3))) (q (q (w 0x276a4adc0b312b5 0x147a525c45d16ca 0x10845694bf982f2 0x2fee12b82d495a7) (w 0x15a42b183a90725 0x11b419a846e97fb 0x11be13082d688db 0x4925ffc63f1155)) (q (w 0x189a600c121010e 0x632601c1e903da 0x140c5324c05833a 0xdbc19c4a65964a) (w 0x301e2818bef16c6 0x302612b85e30b85 0x2f22605c179041d 0x24c16a4bc985ea)))))) (q (q (q (q (q (w 0x7a42d34c0d85b2 0x30460728130981f 0x2792609c7570a21 0x25b25c2c9e1170a) (w 0x80a60ac15d0452 0xe941f84c178d2e 0x170413e82629833 0x79c0b14c1b8b92)) (q (w 0x307e0f385a4983b 0x1474292819d030d 0x308e0f980629843 0x29762b48a5d0ac1) (w 0x16da612c36f0a45 0x6cc2db4c27848e 0x30ae34b82009853 0x188a616c2470511))) (q (q (w 0x14f40b14c2f84fa 0x2dee30e8b7a9863 0x1492619c1f10b19 0x1df261ac023004a) (w 0x5b4414496592ca 0x28e61ea8a38986f 0xb9612082e50589 0x16d261cc5850c4d)) (q (w 0x14fc2d14c3b89f6 0xb3423f8624987b 0x2b5446684890ad2 0x177c2e185c1012e) (w 0xc043114c3f97d6 0x233413b81630af6 0x170404b8c3f141e 0x15a261fc5df0b86)))) (q (q (q (w 0x1e021d4c5630752 0xd041e14c4180de 0x31161a7802c9887 0x132a349c693040d) (w 0x25c2265c63b07be 0x1c343fd4c4780de 0x30de61b87d69893 0x2292625c0c1087d)) (q (w 0x4940814c4d8c7a 0x314617787b6989f 0x159a45ec8bd0efd 0xad40b1857d0382) (w 0x9dc199838d08d6 0x159c2448b4a8acf 0x23345f58c3f099e 0x2b542e185c1012e))) (q (q (w 0x38c3d9456797d6 0x67c4b94b4b8fce 0x30240e081630672 0x2cb424488cd0ad2) (w 0x25c5f5856715aa 0x158a2b3c5c30b82 0x29d43ee49738aee 0x19bc4ba8595165b)) (q (w 0x273c19186b90d7a 0x288c3fd4c098a4e 0x234460487fd1012 0x1e72468c137056e) (w 0x1eaa511ca2315ca 0x2ba2511ca2315ca 0x288c3eb879f016e 0x18bc31d88329447))))) (q (q (q (q (w 0x245c1444a239446 0xacc51187dd165a 0x594092813711a2 0xd3410885250206) (w 0x2c1c98c3509a2 0x30fc16c80df00a6 0x15a41ba83f9047e 0x7b40f981f10ad6)) (q (w 0x282c4b989e50ac6 0xea419c8427080e 0x283c13b81630382 0x181c2e18097119a) (w 0x28a2468c5c10ace 0x122456a4a238182 0x15a446883350b82 0x9dc0b188cd0382))) (q (q (w 0x170404b8567141e 0x19e409845678b86 0x158c61982d891a3 0x1bc3fc4b2d8752) (w 0x6d432586889813 0x844506820e8d13 0x30ce17a8162941b 0x2832629c1b902c5)) (q (w 0x6e462ac2d9181a 0x188c21685f098af 0xa5262dc62718b3 0x230a62ec17f018a) (w 0x37262fc5c3084a 0x1d542fd4c61806a 0xb6c0f182d68eab 0x9dc14882b898c7)))) (q (q (q (w 0x2ccc1a84c658336 0x31a6281852498cf 0x147a635c3410ffd 0x9fc16a4c6d8a06) (w 0x67c0cd820e98df 0x2dba639c16318e3 0x3166180857b18b2 0x261263ac33b0a49)) (q (w 0x108c2054c778602 0x27164e285f098f3 0x26a25c7cb8f0c41 0x305263dc215037a) (w 0x15ec2b14c7d8b02 0xb62640c1bd18ff 0x58c641c1b91376 0x321e1da8062990b))) (q (q (w 0x17ba637c27718dd 0x12643e149c5938a 0xa640b14c89892e 0x58a646c2a31917) (w 0x27ec2d44c8f852e 0x324e18481629923 0x32563f584990f5d 0x58a64bc5730b49)) (q (w 0x125c3f14c9985fe 0x32764ca81629937 0xb5a64fc2ab02c5 0xdec3c44ca184ce) (w 0x32864ca8ca09947 0x209a652c29d191d 0x322664487b5094e 0x1e32653c9c71029))))))) (q (q (q (q (q (q (w 0xb6a654c7910b9a 0x67c4cb4cab84ce 0x32be2ef8622995b 0x2ec2658c3410fa5) (w 0x13ec3ec46f58dea 0xece1d985889967 0x32d63128623038e 0x84a65bc28318de)) (q (w 0x71c5fe4cb98336 0x32f649782129977 0x15a265fcc6f125d 0x172c56f4cc1838e) (w 0x1cfe179873e95bf 0x330e19983350999 0x83a4bccc8912f1 0x31c239fc2f50e7e))) (q (q (w 0x2542e24cc5838e 0xecc3124cc788de 0x71c4c343b38c46 0xbcc65b4cc9841e) (w 0x332e2438c78996f 0x84a666c4cf0815 0x334661a8ccf8306 0x334e01080270425)) (q (w 0x8b466ac22902c5 0x23f425784c699af 0x336621684c3075a 0x78c0f38627119e) (w 0x33760f68c5699b7 0x6f44b94cdf83e2 0xfd419983f699c3 0xfde227887687eb)))) (q (q (q (w 0x338e0f381ed041d 0x742672c3df09c1 0x31c4673c213009a 0x33a60cf819b02ba) (w 0x884675c5290b29 0x2fa61818be899db 0x33be19a89fb0b15 0x26e62b98b091371)) (q (w 0x189a584c3ad098d 0x169266cc62319b2 0x1b941e04cf18a66 0x18fc5384cf39156) (w 0x33d647e862494e3 0x55a67bc5730c45 0xdec23d4cf98226 0x33f64fd8b8499f7))) (q (q (w 0x2bf2370c6e10a1d 0x189257ec62f0ada 0xdbc2a54cff861e 0x340e30281a51a03) (w 0x21c2682c1b10aa5 0x147a1b7c36f06ca 0x1c2054d078a76 0xe440054d0986a2)) (q (w 0x23ae47582049a17 0x14d62ba85350671 0xce2686c4910c4d 0x14c0844d0f8a72) (w 0x20cc31b88509a23 0x23dc3fe494d929a 0xc4431448f7940e 0x224431546298986))))) (q (q (q (q (w 0x115c3cb489189f6 0x115c3ca4a078fea 0x247c0b14d138fc2 0x115c3cf4d15860a) (w 0x11444184d17889e 0x84268bcd170f52 0x34661b585470b42 0x2112550c3351541)) (q (w 0x11443cd4d1b86f6 0x347e28285c89a3b 0xd2026c04d041d 0x7244634d2186da) (w 0x1360268212918f 0x4943138045190d 0xfac6204d23823e 0x6840ce82129a4b))) (q (q (w 0x34a62a089869a4f 0x14125c9c1391725 0x7145584d2b97ee 0x1b6a558c2d705b2) (w 0x114031468b8d16 0x11aa696c11f024a 0x2dea697c333066e 0x1245e74b7b885a)) (q (w 0x1ace31686b2979f 0x2b824e8c62f13a1 0x18b45f04d318272 0x339631d8ce49a67) (w 0x33b262cc16118b1 0x58465b4ced8c6a 0x34a60ae8d28996f 0x1d3250dc62d1435)))) (q (q (q (w 0x18cc5f0474d8c76 0x21ae31c886a97c3 0x1ea57cc63915f1 0x32a03cc079000a) (w 0x2d4203dc0c9000e 0x98466340c98c5e 0x2cbe31a8b2e8197 0x2d4a355c6330d55)) (q (w 0x18cc5a24b518666 0x2d4e0f38588968b 0x9a24e9c42513a5 0x140c5454cc782fe) (w 0x349c0b14a8b90e2 0x34de27d85109a6b 0x146601585191809 0x83c02681e703a1))) (q (q (w 0x34ee1a085129a73 0x20f269ec3a50725 0x25b269fc8190682 0x29da6a0c18102ea) (w 0x8443bc4d438536 0x351e3af88269a8b 0x152a6a4c0511419 0x21426a5c51f1666)) (q (w 0x1e0a6a6c83d0a52 0x1540e64d4f8932 0x14c20e6c5630ac2 0x14c64a18b2500aa) (w 0x16326a8c431014d 0x21326a9c5630752 0x14926aac8390a52 0xdec4ef4c6798ce)))))) (q (q (q (q (q (w 0x2ec440d49df86ea 0x11f26acc82f1aaf 0xdec2ab4d5b86f6 0x357e04681029abb) (w 0x252a6b0c1bd041d 0x18524a5c12d06f6 0x55a47ccb0711f2 0x3e40054d6387d6)) (q (w 0x359e04682d69acb 0x2b8a6b4c95705ad 0x156c2d24d6b8ae6 0x169c2f28b089adb) (w 0x35be2c086269613 0x2e626b8c3ff0b65 0xb526b9c581138a 0x17343c74d7583ce))) (q (q (w 0x1f7c2e687e09aef 0xb6402981029af3 0x2cc5d84d7b981a 0x35fe29485f89afb) (w 0x15ac2b689410fb5 0x360e0e38c549b03 0xb6c16c82ff1715 0x361e12e82d49b0b)) (q (w 0x102a6c4c4571761 0x13040814d8b890e 0x316c5d585f09b1b 0x363e1418bab8766) (w 0x364616d804b1375 0xb526c9c17f0429 0x7a40264d919b22 0x365e4db88a09b2b)))) (q (q (q (w 0x36665d581ed18b5 0x366e6a981ed0ac5 0x1aca6cec17d18cd 0x1852359c62d0eca) (w 0x1d843b2c47915be 0x2b7e45588810e0a 0x2baa6cfc22b1815 0x71c6cf4aeb9102)) (q (w 0x14b422985f69b3f 0xa2a296c62d0ae2 0x31bc6394571848e 0x368617e82d698e7) (w 0x368e45586e50789 0x1f4a6d2c1b91819 0x1df26d3c80f02da 0x38c3da4da98362))) (q (q (w 0x36b609888b71b57 0x1e226d7c5330da9 0x13ec40e4db18362 0x36ae0788daa9b67) (w 0x13c630384f10c41 0x16ac27885e913f5 0x180429f8aaa89e3 0x33d2278c32509e2)) (q (w 0x168a2d5c6010a7e 0x16ae2d5862709ce 0xcac27b44f189e2 0x17a430c89fb1922) (w 0x13c42bf89db0c0e 0x23f419384f69b6b 0x180429f859b19ea 0x13c42bf89db1b6a))))) (q (q (q (q (w 0x28661bd8a1889e3 0x188a67ac2f905a9 0x18a40ab4db585f2 0x169458f8601065a) (w 0xc2c11884f10566 0x8ea278cbc515da 0x18dc444423b82da 0x2f1631b888c8c53)) (q (w 0x3c46dbc0e50f5d 0x36ee05987969b73 0x36f606080b30f29 0x80a6dfc1410f09) (w 0x195445b487390e6 0x30ae615867c9b83 0x370e3f0816d1075 0x21420983a10d89))) (q (q (w 0x18bc3154dc586ae 0x372603783c49b8f 0x3041464dcb8682 0x373e0718b929b9b) (w 0x194e110865319d9 0x27f2676c1990429 0x17e414485110b96 0x144643486510eae)) (q (w 0x31fa4fec257164d 0x7046c34c7f8382 0x374e11083209ba3 0x20326eac13f063d) (w 0x1be46ac4dd780de 0x309e1ff8c269ab3 0xf041a0837b1069 0x214c4014dd98786)))) (q (q (q (w 0x15b46824853939a 0x377600482629bb7 0x83a6efc13f0f41 0x23e26f0c2d50522) (w 0x23e617784a10c66 0x17126f1c2ad16d1 0x5844ee4de584ba 0x23ce479847a93bb)) (q (w 0x338a331c66f0cc5 0x5dc1094de78302 0xbae17582ec9bd3 0x102a111c2230e9d) (w 0x128c36642ed92ee 0xe442b44deb894a 0x116622c8a568723 0xb5a52bc71d09fd))) (q (q (w 0x349c6a5425584aa 0x7146c84ded8a3e 0x37be1ba8a969b23 0x182e2fc860b0b29) (w 0xce26f8cb330671 0x1cc42a94df3880e 0x37de03982109beb 0x84a6fccc3518cd)) (q (w 0x3b43204dfb82fe 0x341e0bc8d069bfb 0x371a29ac5350b4d 0x19f26e3c56d1bea) (w 0x50c5774bc39786 0x1724212840a9bff 0x185c2a7847a9c03 0x38164f681629c07))))))))) (q (q (q (q (q (q (q (q (w 0x1d92703cac913f5 0x2f6a3b2c929128a 0xc244994bdb80ca 0x1941094e09865a) (w 0x38261548e089c17 0x34b2706cce71815 0x5941074e0f8502 0x384e1f58a309c23)) (q (w 0x1902106c1650419 0xdc401a40bd817a 0x385e29b8c969c2b 0x16043138b1f0985) (w 0x84c1e885249c33 0x13842b58d0c9c37 0x1afc4ba88e50b2e 0xdb42d446bd8d7a))) (q (q (w 0x27ec2d34d0d86e2 0x387e58f84ae9c3b 0x3242602c0231809 0x78c1894e218a7e) (w 0x38962ef86249c47 0x389e0d28c9719d1 0x29aa714c6c1063d 0xa3a715c0e9048a)) (q (w 0x269a716c2070256 0xb9c716816b02ce 0x38ac53582c501da 0x195c354869705ca) (w 0x3a46fe42e58cfa 0x2f26fec64905cf 0x59c4d240b98172 0x2f60d581af02d6)))) (q (q (q (w 0x5ae03580670c95 0x169a0d5c09704c5 0x17946f841af8ae6 0xabc55349a58a06) (w 0xfac2d44df1865a 0x38b62e8815a9c57 0x38be24b80f10ec9 0x2bba718c50318cd)) (q (w 0x38ba719c2e30c7e 0x2a5a484c0f11212 0x6f42b24e2f86f6 0x7840f685649c6b) (w 0x16a42c18b5e9c6f 0x28f41084b5f8b4e 0x38e61e68212947b 0x389a71dc27f0c45))) (q (q (w 0xa0c71d4e27845a 0x38f627d85b89c77 0x38fe2d38b1f19b1 0x2c9a542c1a51509) (w 0x2692593c50304a6 0x1cbc2ab49a58af2 0x1bc45b455794b6 0x390e2a183389c83)) (q (w 0x20224e0c37b1381 0x2adc1274c499892 0x214424b8824956f 0xc7c30685fa9c8b) (w 0x134c40b4e478ea6 0x321c0914e49904a 0x392e1ff85b6990f 0x148a59fc1c5167d))))) (q (q (q (q (w 0x183426f4e4d8676 0x1c3c727c5fb063e 0x19cc33788690d72 0x1ae43a98e4e9ca3) (w 0x393e353810711ca 0x2ed434f85d9049d 0xb5c00182dd0d36 0xec00a823f0106)) (q (w 0x29d46e6828b01be 0x394472780c11746 0x23dc09b82bf0ef6 0x93e227877f0f22) (w 0x1e3a2ecc70d0f05 0x794091424f849e 0x176234dc2ff1b0a 0x113c0ac869b01fa))) (q (q (w 0xa643c8878f02c6 0x4dc06c824f0546 0xb6c0f18318849f 0x19a407b469b85ae) (w 0x1bc724469f8c8e 0x81a5dacba31572 0x862457c133115e 0x79c16c4d858c96)) (q (w 0x1da2727c1f11c93 0x1da619e845907b6 0x84a729c9950d35 0x93c3c24e5580ea) (w 0x19860018660849f 0x1de272bc65517fd 0x5940fd8e598426 0x2ada0fdc21700ca)))) (q (q (q (w 0x134c3c14ab78106 0x333a72ecc411cb7 0x3043bd4ccf80ea 0x398624b87829cbf) (w 0x2ba260bcc170cf9 0x30409b8e6381be 0x242c53a4e658ef6 0x58a734c0c11ccf)) (q (w 0x326416c812303ca 0xab415a80d91cca 0x93a06cc24f11ee 0x1eb206cc0d9054e) (w 0x15f42b2424f8182 0x39ae33c8a749ccb 0x1de24d8c3411361 0x1b434f4e6d9906))) (q (q (w 0x16fc2b34e6f80d2 0x3640ac45bf8b7a 0x7c40f48cf081b3 0x39ce5098ba29ce3) (w 0x399273ac2ef0eed 0x1d410a4e778382 0x39ee07287769cf3 0x11c472e8e5f12e1)) (q (w 0x39fe31887909cfb 0x209472e844f1ce5 0x3a0655c87769ce7 0x137c741c44f0f1d) (w 0x3a1e2278a1c9d0b 0x304744cc470f01 0x129c3c84e8b8ef6 0x222c746ce850eee)))))) (q (q (q (q (q (w 0x25340a681371d1f 0x22b47404e918566 0x25344bc877b1ce6 0x25343bc8e7d0ef2) (w 0x1e041ef878a9ce7 0x1b9421c83c29cfb 0x3a06455888d12e2 0x19c206cce9101b1)) (q (w 0x3a4e60883ff1852 0x148a06cc0d90f09 0x1944b84e958a76 0x3a6612b878c9d2f) (w 0x3a6e08c811305ad 0x79c5dc4e9d82b2 0xf5410b81630372 0x239435c84e10646))) (q (q (w 0x30414586a7020e 0x44c16c877b047e 0x4dc0ac877f0232 0xab406c88f70922) (w 0x120c2644119856a 0xab408c8e9b0d36 0x2394742411981b2 0x1dec060828b0d4e)) (q (w 0x36447b8491026e 0x394a08cc119047e 0x46474d84c90906 0x1326153811981b2) (w 0x113c26f8ca9113d 0x23dc24881370f1e 0x464264825d01b2 0x1e1474880d91d3a)))) (q (q (q (w 0x466317882c81b3 0x25ca264c49715d5 0x11443ba469b8382 0x227e03781328d4f) (w 0x67c10948f78166 0x88442e4aeb82ea 0x2dc471282669773 0x44e18180f90226)) (q (w 0x296c0d98e4b0f19 0x2da446785cb0bbe 0x44c0ac4e85847e 0xab4742411381b2) (w 0x48c2bc80629d0b 0x79c004809d039e 0x3a76712862704ce 0xb6274fc4130951))) (q (q (w 0x2b52742c3031d0a 0x3a143c14ea18bbe 0x44c06c815909a6 0x2ae424c8a128227) (w 0x189c0f38b689427 0xc0c74d82d516e2 0x1c1421b84789d0b 0x2e362ef8b8c9d47)) (q (w 0x3640898e8502b1 0x226e44d85988227 0x1592089c2a70225 0x134c0e0857b1af6) (w 0x2d5e5ab893a9d0b 0x3a963c2863f0efd 0x5b448e41138226 0x19c05c89309d4f))))) (q (q (q (q (w 0x11ec60884110732 0x25141ae867908f2 0x296c444867d143a 0x2e6072849915d2) (w 0x210a754c0c114d9 0x22a2755c8490ae6 0x1244756c6250b96 0x3ac62278eaf943a)) (q (w 0x56409b83030f1e 0x44e06c811312a2 0x35d2759cad90efd 0x113c4544d758602) (w 0x3ade2e5878f1d6b 0x3a8c5744eb98c4a 0x10fa751ca1d1156 0x287457486f908e6))) (q (q (w 0x44c3c24ebb9156 0x3a7674e82d68227 0x12dc18180fd16e2 0x260a75ec15917d2) (w 0xb524c1c16103ce 0x120c16b4d699ad2 0xc045a64ebf8c4e 0x260e1808982969b)) (q (w 0x3640898ebd09a9 0x39261808e489d7b 0x2222760ce7d1119 0x21cc2704ec39cfa) (w 0x35be1808d6e90e7 0x73a089c11309a9 0x392424780550aba 0x189416b86270d6e)))) (q (q (q (w 0x2fa425b830301fa 0x1f845da87c08d6f 0xf7c35e88a4976b 0x1adc0ac46bd8442) (w 0x36475e81131d8b 0x392462d4ebd854e 0x392616b816304ba 0xa640b18ec78602)) (q (w 0x3af47624ec98546 0x203a089c11301b2 0x1fe440b88130ca6 0x3b1675888489d7b) (w 0xf7c35e83f7100d 0x194c41443f79d8a 0xfdc3fe8831105a 0xa442848d4b1d7a))) (q (q (w 0x15ac0f38d751b0e 0x189c6b78b6f0b96 0x39240b184830c4a 0x57476343f792a2) (w 0x1af61108c088ca7 0x21ca4a8ce610f21 0x21ce3bc8e7d10a6 0x2c5e58f8b170b4d)) (q (w 0x39863de82ef1095 0x208275ec04b0205 0x892763c7bd01ca 0x6a438c82d90cf2) (w 0x21ce73e887309c2 0x3a761818e9d05b1 0x304270fce1f0c4d 0x3c47514ecb8cf2))))))) (q (q (q (q (q (q (w 0x2ba2767c9511d9b 0x3043be8ed181e2 0x4dc769ce5b0ef6 0x18fc3c24ed58226) (w 0x1eba76aced51daf 0x3b663e787e90172 0x3b5409b8ed71d15 0x23ac6214ed58ef2)) (q (w 0x3b543bf48eb82da 0x39767678e5c9dab 0x3b52767cecf0f05 0x8fc5344ed5854e) (w 0x3b7617087769db7 0x124442e82dd1d71 0x86275cc7831d9a 0x7e40b58bc305be))) (q (q (w 0x22ac05d86551172 0x3ae43c180f115d2 0xb7e0d88bc28433 0x2f0c32a81f9116d) (w 0x3c417188ab168a 0x37fc16e8eae83f3 0x1e3c2278e330f22 0x44c76a877d026e)) (q (w 0x44e3bf8ed70f0a 0x15940d78b1f1831 0x3043ea4b458ae6 0x1aa459e82d69c67) (w 0x18fc574867d01be 0x3ae63bd80c10286 0x3ae431f82dd15dd 0x3ac3624eb98286)))) (q (q (q (w 0x3ae61538eb89dab 0x1c343c883031d5d 0x18fc3c1878f089e 0x1e042698eb90286) (w 0x3b5e32a8c109d73 0x1ddc07284991d45 0x50c31f84d30f06 0x58a75cceb90f02)) (q (w 0x95c6b44edf9aea 0x25141cc847a9dc3 0x3b8e24a8a5b1112 0x1c32772c1bf05b1) (w 0x1c0814ee7889e 0x22947304ee9800a 0xbfc77248a5863e 0x12c458f88729cc3))) (q (q (w 0x7940f081210922 0x3f417f8e4f05b2 0x1e447288ba28963 0x50c31f844f0ef6) (w 0x3a72439c06f0f1e 0x3f435b84b716e2 0x18fc25881629ca3 0x1de403783b90286)) (q (w 0x21cc07e8995056a 0x13543bc81131ca2 0x2302089ceb90772 0x286a258c2d71682) (w 0x1e443c6878f089e 0x1adc07e82d704ba 0xa8c07e8b791932 0xee426a8113054e))))) (q (q (q (q (w 0x2e8c3bd41139d72 0x1bc0a18e5710e7 0x169a5a0ceb90ef2 0x2d0264ccb1f1832) (w 0x18fc7464e51854e 0x37c098866f0e1e 0xb741fb4e578286 0x395c1518299063e)) (q (w 0x37c098866f0d72 0x1bc1dc81430c7e 0x18fc74743f78ef2 0x3b240898e510286) (w 0xee426a8e5107ee 0x44e5a081131d72 0x1f3a1fbc0f10ef9 0x18fc7694b4181e2))) (q (q (w 0x18fc3bc8e8b0286 0x3442728c1130286 0x30e2688c3b71802 0x3942262c311098a) (w 0x12647664e51854e 0x3a7659886249caf 0x1fdc3f48ee70fe9 0x3b2624b8ecc9d73)) (q (w 0x3ae2769c82510a2 0x134c0a1863f1d9e 0x1f2e3e588429d9f 0x134c76782190ef9) (w 0x39440a1863f0ef2 0x106c25442198226 0x3a0450e88a907ae 0xb841718769089e)))) (q (q (q (w 0x1bc23881430c7e 0x1da431f8dfe8ed3 0x13543be878f0f02 0x1de40898e510432) (w 0x169c7278b8a8227 0x44e08987848433 0xa3a3b4c22115b1 0x18cc0fc46918d22)) (q (w 0x2ee631e8bb883f3 0x1bae36386eb07c9 0x15926cec5031b39 0x69453f4dff8726) (w 0x3446688812094ff 0x2aa2728c24714d1 0x31043bc4e8187be 0x30be6178c5a9d9f))) (q (q (w 0x3232772cc410405 0x5b469d4eeb9ba2 0x3bbe22785fc9ddb 0x16e2778c3410fd9) (w 0x7c44c34ef387fe 0x125c40f4ef58b4a 0x7bc08e4ef7908a 0x78c0e64ef9862a)) (q (w 0x25c4664efb8ac6 0x170a77ec5c10b86 0x131a0d5c5c10356 0x189c58f842d0986) (w 0x3d432544c78c46 0x3bfe7278c8c81eb 0x3bae62c83011dd5 0x1dfa079c0f301e9)))))) (q (q (q (q (q (w 0x23743d840f58226 0xdd4248848e8227 0xd1c1ad85fc91bb 0x1ac03386450da2) (w 0x1ae1fc848e80cf 0x31d21a3c33317a9 0x1004033435b82ca 0x221c37c8753087e)) (q (w 0x113c06088ab1102 0x19161fe86c480cf 0x1ec2368c4810c4d 0x6c45494c75827a) (w 0x3c060f885a49527 0xe06077838108f9 0x3732781c1371d15 0x3042b84f0582da))) (q (q (w 0x3c261858d729e0f 0x4c2619cc3305ad 0x3c3609e8f0b81c6 0x1df43b686511e0d) (w 0x35cc6cc4f0f8ef6 0xacc15489031ae7 0x240a788c2f9065a 0xbe416b8c2f1306)) (q (w 0x19f433c82b3044a 0x3d478881371882 0x26124c1cf0f0ef2 0xcb415782a9132e) (w 0x260c06c80f5125a 0x1e3a4c1c78d1e1e 0x260c617c6370566 0xcb24c1c78501ea)))) (q (q (q (w 0xaa44e48f0f954e 0x37c2788c2af1393 0x37c6154814d061a 0x3c32789caad0659) (w 0x1fbc40887bb00de 0x370c6e687e09e1b 0x370e3b686511d6a 0x20d441f8d7f1085)) (q (w 0x2e609e80b89e2b 0x3c5e07a82af1741 0x80c6d8cdb10ef9 0x3c5c19682171882) (w 0x1de4781867d0d2e 0x4f43bb4f1781ea 0x3c6e159894e9e33 0xeca78ec6370f1d))) (q (q (w 0x3c5a78fc161060e 0x2072617c0f5185e 0xa246d3816d19f6 0x1f4c67d87d49e2f) (w 0x19444a28f151e2e 0x22043b68a5b0ea6 0xdc401380dc9e2b 0x352c681854b030e)) (q (w 0x172c2dd8f150daa 0x37c2418115047e 0x280c2488cf51b6a 0x2bec48081e103da) (w 0xacc15782a91206 0x340e17c8779065a 0x36d61188ee11559 0x240c2c08b171add))))) (q (q (q (q (w 0x393a58bc2f91b6a 0x19e42488ae3044a 0x39f4620867d1112 0x3afe76f8ebe844b) (w 0x4dc58b82251205 0x30bc4c187791a06 0x2c5c78d422581ea 0x260c07a8c2f044a)) (q (w 0x9e414285c2844b 0x1de478c8e8a962f 0x1f04071897e985f 0x3c3477787f510a2) (w 0x19f43a986ad0cf2 0x1694293888114b6 0x8c4196830903e2 0xacc15782a902c6))) (q (q (w 0x3c0c112877901ea 0x25fe1128e7f0ef2 0x3d2681c0c10fa5 0x18c44254edf8566) (w 0x120c0924ee18c76 0x11fc0904eef8236 0x2741318a9b0916 0xc940f58eef0146)) (q (w 0xaa470482af02c6 0x260c61784d501ea 0x8944bf8ee11dbe 0x1fc40d8883e9537) (w 0x22de45b87f6985f 0x25fc7708f031535 0x3c4a4bfc2250ef2 0x3b7e17b8a9b8552)))) (q (q (q (w 0x24cc4f682f31b69 0x260c06c80f515f6 0xcb24c1c97f044a 0x3a043c5492d925a) (w 0x3b843c087890f22 0x25fc07a892d042e 0x25fc06c82251306 0x1f9a112c785044a)) (q (w 0xa7c112492d80de 0x2b7c417422581ea 0x3b2c3bb497f9ca2 0x3a064568dac9307) (w 0x165c3ee8ea7106d 0x6a429185650ad6 0xf0c10183750676 0x1b9434b89750782))) (q (q (w 0x3bbe455867d0c56 0x32662bb8c9912f5 0x336a781c63b0f15 0x58c5a281af163e) (w 0xabc2b98f110656 0x1bc6794b458552 0x3264704831699b7 0x18a264cc2a9065a)) (q (w 0x4dc7394629894e 0x2d141598c99029a 0xaa455680f5044a 0x2c944174c9981ea) (w 0xf042fc83750b9a 0x1b8c3a983d50a4e 0x22042d385a512da 0x1bc11885770c56)))))))) (q (q (q (q (q (q (q (w 0x20cc406883102c6 0x8945a2894d1932 0xaa415782b30ef2 0x38c3bb4b4581ea) (w 0x1e144a78ec29933 0x58c2bd86270922 0x8945d0832d026e 0xacc5a282a9055e)) (q (w 0x18a43d94e0981ea 0x3c6466d88171032 0xdd43c2894f1cfa 0x1de40b1830912f6) (w 0x4dc4a78e8a8c53 0x8947048629065a 0x2d1415482af0ef2 0x1e02314c0f50566))) (q (q (w 0x151473e8c411dde 0x188c4e285030312 0x158c1928217129e 0x18a411b81ed03c2) (w 0x1de415982af0552 0x6265a280f5044a 0x14ac40a8bcd0b69 0x2f42cb85990a62)) (q (w 0x205c40c8da702ce 0xf043f387d31026 0x1b8c3a28203040a 0x18ac3b6869712ea) (w 0x2f610b87790cfa 0x2f20b3c1890f09 0x1e143bc8c411cfa 0x38dc1ba894f02ce)))) (q (q (q (w 0x7b40f0856309f2 0xabc5a282b3046e 0x2f6112862901ea 0x59e17b814d0659) (w 0x2dbc71b80d90659 0x2d3c26a8483091a 0x3d41128bc911be 0x16ec16d40bd817a)) (q (w 0xabc05e41899aa6 0x2d2c57440bd81ea 0x8de64c877c844b 0xc962b98b310c45) (w 0x2f607a829f0179 0xaa46498f191ce5 0x1e1407a8ba10566 0x131c1f385a68a63))) (q (q (w 0xaa426981630b02 0x1ee427d8d0487cf 0x1e2464a878d0932 0x179c28487830daa) (w 0x189c312856b0b3a 0x113c50e849102c6 0x18ac32a8731176a 0x3c6426987791156)) (q (w 0xf9c1188df11e3a 0x2f407a84f10a62 0x53478744c78f0a 0x113c76946298552) (w 0x4dc4a68eb9143a 0x2d16269832d0566 0x39747668e3312e1 0x2d2e78c84d31db2))))) (q (q (q (q (w 0x18a45a7c9791cfe 0x1de4263878509a6 0x131e29880bd01ea 0x58c0f68eb70c45) (w 0x53419682b3129e 0x3ac45da4bcd8552 0xacc09b88ab0caa 0x2e43c14c99865a)) (q (w 0x134c05cc7770ef6 0x2f3478180bd0ef2 0x131c5e6c53101ea 0x33ac0334cdb8f0a) (w 0x1e0c3c7856d1176 0x1e2c3c4877d0ef6 0x25d433e86970f22 0xacc10b8ee10c56))) (q (q (w 0x2d2a033c14d065a 0xee4770806712f2 0x131c66d878509a6 0x2f407a87790a62) (w 0xfa456e81ae80cf 0x2e843138623085a 0xc145a744c78ae6 0x19c26384d30ef2)) (q (w 0x14c63c280f5017a 0x14c6298862901e9 0x131c29884d3169d 0x3d43bc80bd00ce) (w 0x14c609e8a12898f 0x1e12314cedb12fd 0x2e8407a44c7898e 0x27144a18dc292eb)))) (q (q (q (w 0x7840f686230b96 0x2a5a4bfc32d02c6 0x22ac1ba84910e0a 0x206c0b18e371202) (w 0xcb4269897f0fd6 0x534159897f929e 0x3d43bc80bd0552 0x284e4ba84c700ce)) (q (w 0x25fc195894f1931 0x284c3bc82a90566 0x2f403384c712ea 0x3045744add81ea) (w 0x2b743eb896b169f 0x1de4269897f026e 0x284c159894f0552 0x3d405e806712ea))) (q (q (w 0x254454b4975898e 0xdd43be87830e0a 0x1e1445581631c6e 0xcb4159897f929e) (w 0x134c154814d1926 0x131c03380bd01ea 0x3b845a54a1392ea 0x284c4bc84c70ef2)) (q (w 0x2b7605e84d312ea 0x20cc4b5862f0c51 0x1f5c3f5882d1036 0x284c4bc84c715ba) (w 0xb7405e84d312ea 0xacc154897e95bb 0x25fe2698979168a 0x1edc31782e90c51)))))) (q (q (q (q (q (w 0x20b440d883312d6 0x25e44bf87d70fd6 0x25d45098add09a6 0x3d405e8067098e) (w 0x131e0a68ede80cf 0x188a314cf191439 0x25ae2b98e851626 0x189422784910c51)) (q (w 0x3c646b4827d176a 0x326432a8231155a 0x13c417c87791156 0x37c7514629898e) (w 0x3c6424882d71cb6 0x18a46b58e85064a 0x19c26380bd05f2 0x36d41f3432581ea))) (q (q (w 0x19c07a82f9017a 0x11e41ff884d12d6 0x126455c8671128a 0x1f04412813701ca) (w 0xc9431b89551392 0x13c417c80bd09a6 0x1e1407a8067098e 0x26445364325979a)) (q (w 0xc96192878487cf 0x2a6a263cafb02c5 0x19c1928bc91d22 0x2a7c3bd462981ea) (w 0x19440f082d5047e 0x2f240b3876d1206 0xc9477080f500ce 0x3b843bc80b90c52)))) (q (q (q (w 0x18a419280bd09a6 0x78431783e68173 0xbd457d832d105a 0x30406c82a902c6) (w 0xc9405c87d71066 0x3d415780f500ce 0xb5c49d810280cf 0x3d414f80668173)) (q (w 0x2f60558ae880cf 0x3660a181410f31 0x3aea07acd6f1d39 0x1e0c0b3c4510166) (w 0x7dc033877509a6 0x5043ba432589ae 0x7dc033832507cf 0x4f43c9432589ae))) (q (q (w 0xf7c52146298282 0x2cc112893b91ee 0xf7c0718a4492ab 0x1e943cd879700de) (w 0xd0441b496b8f26 0x25564aa881292eb 0x255449d8eaf1091 0x135c0fb806712d6)) (q (w 0x25ae2c08e1e92ab 0x25564aa81630462 0x1e824bfceaf102d 0x24ec26587a90a52) (w 0x15ac7628d4b12fe 0x189c07a8b6f0a12 0x120c1488b8b04ba 0x13544aa8e491d7e))))) (q (q (q (q (w 0x135c0fb80671a2e 0xa5c150829d1742 0x135c0fb80670c52 0x132e75a881681eb) (w 0x212243bce7d10ed 0x135c68b87a91276 0x7dc0338d1710ee 0x18942e584cb09ae)) (q (w 0x12dc3138abd061a 0xa7418684d709aa 0x3d607a82970542 0x3d2265c86d09bd) (w 0x135c0fb806707ce 0x189a07ac3250efe 0x353c3bb43259612 0x2f640f38b2490ef))) (q (q (w 0x3c450a87749277 0x7dc03388ad0efa 0x116c428495589ae 0x2cc623497f8f56) (w 0x135c0fb80670eea 0x1e6c0598e889393 0x135c0fb80671392 0x1e4a4aac9551cb6)) (q (w 0xf9c4aa49c991ee 0x255626b81f700ce 0x2542509c4970f21 0x138c26f8e7d09a6) (w 0x291622887aa9487 0x3f416b8aa70431 0x135c5218e8d09aa 0x138c1ea82a1052e)))) (q (q (q (w 0x135c0fb806710da 0x1eaa10cc2a112aa 0x137c3c1849702ce 0xa8410c84d31a2e) (w 0x222c26b81f700ce 0x222e059879a8433 0x8622ecc5d90f21 0x7dc03383e7053a)) (q (w 0x358c2d3421989ae 0xa841828e8e92ab 0xc143144a438432 0x135c0fb80671486) (w 0xb6210cc29d0432 0x51c3d94629932e 0x51c3de4a438f36 0x51e521874d0f4a))) (q (q (w 0x3d607a82190efd 0xdd41bd893b1001 0x48421780a68433 0x311c112442f8236) (w 0x14a443485fc844b 0xc6c07a474d8eda 0x2a6e0b08f089487 0x2a9e5d8891110c1)) (q (w 0x223255ec02113fd 0x25442654add87be 0x22de45b88268997 0x2c263fb80f1104d) (w 0x48a589c50518bd 0x1e0a5a2c30900b6 0xfdc3c14b4b81e2 0x286c42343f7825e))))))) (q (q (q (q (q (q (w 0x6c44224bb59096 0x2ed44244bcd8fee 0x324e0e58568976b 0x202a4c9c8811325) (w 0x4bc037892d01e2 0x2f1c1d94c998266 0x2e7e1858b9e978f 0x261a66dcc950fd1)) (q (w 0x33ae0ae82330a6e 0x34163d780e50fd1 0x353e52388610f69 0x1e926b1c56d0ed5) (w 0x27444104d6b88a2 0x51e0a38a1c9b6b 0x370e1188f010659 0xc243514df182c6))) (q (q (w 0x38261a087868d47 0x214a690c01d1a41 0xa1c6de485383ee 0x392607d8e609c3f) (w 0x359a54dc4f11535 0x5843294d67811e 0x388619a8e208ca7 0x28aa264c6310991)) (q (w 0x18f45a44a2b8c62 0x396e28185c09693 0x2dca22cc63708b1 0x18e456c436986d2) (w 0x2aa63178aa896e7 0x38620a4c1491455 0x18c44844a2b8622 0x38660f081ce9213)))) (q (q (q (w 0x1e1272ec56d1055 0x2cc3ba4e619486 0x39fe0598a469ce7 0x3a161ff8acf17a1) (w 0x35364c98a1b1a99 0x291a744c0b31b11 0x4e43bb4e8b8272 0xd0440e4e8f8eea)) (q (w 0x354a748c4411762 0x115c3d14e9d83e2 0x361c4cb832c9d47 0x1e1a757c29705f2) (w 0x5d449f4eb19886 0x3ad60c08d4a927f 0x2ea275bc44f0fd5 0x35346aa40038006))) (q (q (w 0x115c3d04ba99326 0x3556629820e9a9b 0x1e12686cd0d0069 0x2ea45da4eb99e32) (w 0x2ed609c8e7e9753 0x20ca75dc091018d 0xc2448f4ebf889e 0x3b0e09c87be923f)) (q (w 0xb224a5c0e51295 0x3b4e1088ec58352 0xb1a76cc1bd0421 0x1e9a76fc2e901c6) (w 0x39843bc4ec39d86 0x17562ea824a9ddf 0x5ca780ccef0671 0x19ec12686830002))))) (q (q (q (q (w 0x81c0ed826d0322 0x6c445d8a930592 0x19d435689070003 0x1e7a0b9c0f10ce2) (w 0x339c10741919b7e 0x9b621c850e849b 0x19ee424844f1059 0x2092341ceb70fe9)) (q (w 0x233c1d94a938932 0x1bc0b98e4099cf 0x366414e8eae82e7 0x366614b82f9065a) (w 0x31e063808d1561 0x132558c2911aa9 0x1af41034d5582ea 0x27a44ff42018402))) (q (q (w 0x27a64f48b768d7b 0x31d21c8c1c90721 0xffc3fd4c758286 0x3abe0a187f89b7f) (w 0x1fe2781c1430ffd 0x3c2640087fb1ab6 0x1722769c6571da5 0x2052204c25f0812)) (q (w 0xffc71e4f0d8682 0x110478688389c7b 0x2aec19c48399762 0x35561168d549577) (w 0x83a786c3810c81 0x3052787c22d02ea 0x1ae45ac4f118aee 0x9f45fa4b599102)))) (q (q (q (w 0x3c4e63587f897eb 0x172278ac0950815 0xe4a78bc093012a 0x52c3ba43c98792) (w 0x100e20186448297 0x19160bf80751351 0x37278dc13f0f35 0x15e45554f2184f6)) (q (w 0x71416d4aab8666 0x24be4978a3c9e47 0x28f618f8edd0ef9 0x15a2792c5710ef9) (w 0x5143bb4f279af6 0x2d8e2998b629e53 0x14cc28f81991a51 0x17b415b4daf9b5e))) (q (q (w 0x171a795ca8f1502 0x2fca2e3c423085a 0xa040544bf3838a 0x3ca43ba4f2d81ba) (w 0x18d4316884a9e5f 0x206467d88269e63 0x36d440f4f33908a 0x3cd669c85a69b6b)) (q (w 0x3cde316862f1091 0x24ba79cc13b0eed 0x34943bc822f13da 0x3c423c492f80ca) (w 0x3cf643086ff1e77 0x20320c8c3e70321 0x4fc3cf43e79d5e 0x3cfe09d87b49d5f)))))) (q (q (q (q (q (w 0x3d063d881390f31 0xdec07382e911e5 0x1fec1718db491e7 0x38be71788209b6b) (w 0x2a3a56fcedb15bd 0x52c3c24edb8bc6 0x3d0e37f8cfa8297 0x1dca349c16d0d25)) (q (w 0x18c43c243ad875a 0xba40738ade8ee7 0xa4e047829281cf 0x19c4484c6ad1211) (w 0x3cc6798885095bf 0x171272ece5d1059 0x247c4994f45919a 0x20fa7a3c14d0552))) (q (q (w 0xdec5174e2f9c5e 0x3d2e7a380669e93 0x31d43fe813b0f6d 0xb2410b8bda98eb) (w 0x2f6e486812e8593 0x1dfa7a6c573163d 0x88418e414b8296 0x210c31a883e9e9f)) (q (w 0x209431a88209ea3 0x203431b88169ea7 0x1e2c31a878e9eab 0x3d6607882c69eaf) (w 0x2022797cf2f1e81 0x3cc27a0c7c30276 0x3945c94f319e6e 0x3d6e3d487c10fc2)))) (q (q (q (w 0x3d763bf86330f21 0x3d7e41386330ff5 0x2ad27b0cb070f65 0x1e2a55ac83f1d8e) (w 0x12fc7804f638c5e 0x95c6294f018976 0x2ede59f8bb698a7 0x314e16c8c5305ad)) (q (w 0x26827a1cf430261 0x1446b249a19182 0x20627b2cd87172a 0x2eda7b3c80d0c62) (w 0x3a525dbcb3f1aca 0x39744194e9582f2 0x3da60cd85229cbb 0x26827b5ce4902c5))) (q (q (w 0xb7462a49a191de 0x1f727b6c31f042e 0x20ca7b7c83702da 0x227a08ccee10232) (w 0x18e43c74ee1921a 0x3dce0588ee09ee3 0xc8a79ccf390efd 0x27bc4fc4f6d9eda)) (q (w 0x315412b892a93df 0x24ae17c81c719ea 0x361a765cecb0f61 0x205a7bacb9500a2) (w 0x1941064ca7994e 0xc8c099828d042e 0x83636086790d52 0x60414a823f1335))))) (q (q (q (q (w 0x3dde63781629337 0x1a026c9c0211b25 0x3b5c4554d959b2a 0x18cc5678ad09daf) (w 0x17fe2ff89da9ef3 0x1c8a7bdc99f0ef1 0x16a45768d43033e 0x160c2ba85050a66)) (q (w 0x1c8c30285a28e47 0x17142e089fb13b6 0x38241e2472388ce 0x6a46d3856506ea) (w 0x1a5c3718203040a 0x310421f86fb0dee 0x8bc15087791b7a 0x80e10b8467088a))) (q (q (w 0x20f438dc71b0879 0x1c6c3ff4e099a7e 0x80c70486331e26 0x13442ba85270b4e) (w 0x13e422285051496 0x3d7a101c9db13f6 0x1cc42a8837b099e 0x1c6e05b843f0dee)) (q (w 0x1e6440087f90fa2 0x1f8c38d88189497 0x292c31988450f56 0x160c5768d4309a2) (w 0x80c55985030ad6 0x111427c89fb13b6 0xfe42318b9b08ce 0x19e409942038e46)))) (q (q (q (w 0x1f8c31987d08e37 0x1e6431987aa8e47 0x20f431987fe9497 0x80c2678ad49c13) (w 0x1a460b686908407 0x13da101c6030405 0xcac7104f7d93f6 0x15d419585a69eff)) (q (w 0x3df44fd8f7f0672 0x2d7e1188b5e9efb 0x58a3a8c75115a9 0x1d442828edb9db6) (w 0xac44fd84cf16be 0x2e6a5afc2031efa 0x181a471c5df11c6 0x30f429f81ed1466))) (q (q (w 0x2e442d14a339c42 0x180451983391922 0x2e4610189fb0bc6 0x1b861a086e10789) (w 0x2e6e40c86330ff1 0x17146de83f90885 0x58c6a18277055a 0xdd462086e0987b)) (q (w 0x30f41148e370ef2 0xd0428787250df2 0x13e428285750b4e 0x283c56a8e090a4e) (w 0xce45c88a8f0c0e 0x2e6c4fd84cf1466 0x80c2688b5f11c6 0x30f44648ece8407)))))))))) (q (q (q (q (q (q (q (w 0x1be41ba83930dc2 0xd0427c850f0e4a 0x15dc71b85a68dc3 0x1be43708c3d11c7) (w 0x13e4282850f0e4a 0xa9c52546e18682 0x1c9606080b30e46 0x8a46418ce11e69)) (q (w 0x19406f877902ca 0x4cc097889f0a26 0x1bec37b8679111e 0xfe40b187250886) (w 0x1b842e185c104ee 0x1b865cd8e090682 0x16045afc27f1719 0x2b425c8ca911c4a))) (q (q (w 0x1f8c3ed87d3128a 0x39a433887ad0faa 0x8fc16c80df025e 0x15dc28285c31dfa) (w 0x36f42d38c1d02c6 0xa84195832702a2 0x2e4437082ab0566 0xcdc27b84cf026e)) (q (w 0x181c2938a0f1592 0x80c22e84d10bc2 0x11f41e0880a8dc3 0x19c433a89450dc6) (w 0xfe43be8d4f1b56 0x2449780a50866 0x14142b283750726 0xcb40d58e8f03c6)))) (q (q (q (w 0x58c6de8afb0d46 0x134419b84cf09de 0xaac15982a107aa 0x181c2d08a0f1592) (w 0x11742f086e114c6 0x1b455b492f8406 0x30f6430877c9723 0x19e461e813f0efd)) (q (w 0x143c15387271496 0xa0404484f904c6 0x149c21985c50b82 0x3962393c5e10c0e) (w 0x144c0328d2502ca 0xf54371888f1886 0x2a7c3914a4b8682 0x1714393823f1bca))) (q (q (w 0x1a9437b844307f2 0x133c7af87251496 0x24bc5cd8e090682 0x1b8453185a11522) (w 0x117430384d10a4e 0x1e3410185e11592 0x9400e83728407 0x23f44ed8a32803b)) (q (w 0x117625c84bd13f6 0x1a96303853f11f9 0x1a8a370ca230f29 0x330c0b186f782a2) (w 0x181c2f182b1099e 0x80c22e8f5d0a7e 0x139c2d3453f8f1a 0x2b2450585050aee))))) (q (q (q (q (w 0xac415581630462 0x80c3c6845d1eba 0x58c11883ad0672 0x3d74155853f0562) (w 0x13943c6820308ba 0x23ac3bd42038406 0x1176011818c875b 0x63402680770425)) (q (w 0x15dc2848a8c8a7f 0x33c470982ab02c6 0x1c8e71085330562 0x79c19684ef0b4d) (w 0x844576872583c6 0x34a4391818d0046 0x1c9464f418d89e2 0x13c4694818d041e))) (q (q (w 0xfb42cd8aa4831b 0x19c44a284788b37 0x83c60282108e4b 0x15dc0de85a50e4f) (w 0x16b4391818d15da 0x141c2cd418d8406 0x202c1ff8f608e47 0x310c40e492f9032)) (q (w 0x26fc15087d49447 0x39fc17486710d5a 0x13c43da88270f3a 0x5440a982031b56) (w 0x36da174c4cf026e 0x1472519c12f10c2 0x111419d8a8f15ea 0x6cc4878bb10886)))) (q (q (q (w 0x36f451986710ce6 0x5440a985330542 0x292e10183ff026e 0x34fc1a08b070f71) (w 0x134457ac3ff125e 0x19cc4a2890f0886 0xffc5258a330ce2 0x54410184cf09e2)) (q (w 0xba43f44a4b826e 0xa846de42e9899e 0xba60a982e91496 0x1b8c10383c31b4d) (w 0x39ec3c14a4b920e 0x310c57a881c9737 0x369c4a286e31496 0x4cc45786710cea))) (q (q (w 0xf542d34a4b9b7a 0x33c44aa8c411496 0x80c09b81a9183a 0xaac1958327130a) (w 0x13c40a887790562 0x16b417482a1099e 0x632174c1530406 0x63615082e9045e)) (q (w 0xba617c82ab1309 0x2bb2193cf630f21 0x3c9a174c2e90372 0xa0c15b432b838e) (w 0xadc0cf8c9092ab 0x292e14184f10bd2 0x67c542893f0a11 0x60414a89dd1716)))))) (q (q (q (q (q (w 0x13841d18596950b 0xe8e1f0870f0e72 0x1b122cbc06f0785 0x1b1257ac413010a) (w 0x303a20ec41d00fa 0x7b451846c58b02 0x15dc6784ab39566 0x303e3608322980b)) (q (w 0x2b4068807d025d 0x30f60d2816280fb 0x11ea6d3c8ad0269 0x195409a4db78ece) (w 0x35260048d489c13 0xf22709c2ef1ba5 0x7a436843c9874a 0xcb2368c57b1c6e))) (q (q (w 0x2ec43fd499d933a 0x396603b89ba9c43 0xb6a73fc3f91bc9 0x11f2767c25b011a) (w 0xa446c84f35928a 0x278a7afcd951b23 0x24566c485cd122a 0x149273fc5cb1cfd)) (q (w 0x78c5aa4f618302 0x2d564ff8a01172a 0x278a07ac0f50ff9 0x21544014f638b9a) (w 0x3df61ff8a1e90ab 0xcaa07fc0ff09a9 0x13442678cbb167e 0x12c647784b08657)))) (q (q (q (w 0x110a53ec18514f9 0x1944487828f06b6 0x169439185a686b7 0x1c8e26884cf19e2) (w 0x3dfe032806f1ef5 0x39a259dc5411675 0x3e0e1238f8181c6 0x15041528a4b0c0d)) (q (w 0x139427585fe8a83 0x14dc55d45418a82 0xccc19b83ed16ca 0x292e7218b868bff) (w 0x44a55dc6f91765 0x11f2089c0f101ca 0x9fc3124b6587fe 0x11e27c2c5eb170f))) (q (q (w 0x19e46984db79b6e 0x2cec2758a0e9f0f 0x150615a85409f13 0x58a7c5c6ff08f9) (w 0x186c7c48f8d9f0a 0x1dfc7b881f10c3e 0x38ec0b14f899d4a 0xfb41f78b029f1f)) (q (w 0x2e047c786c509ce 0x3e24752877f1ee2 0x3e3430c86a48d8b 0x15fc2c0854113b6) (w 0x3a947b886c50b56 0x1dfc31e878b0efe 0xe9c1c945419eba 0x58c0de8bf08b57))))) (q (q (q (q (w 0x8a460f8bf08d4b 0x213458c883a8d8b 0x283c3ae4b039086 0x31bc4c2475d84fe) (w 0x307e30086229633 0x2d92752c2470fe1 0x3e2c55c4f5d86ea 0x57c11e4f7181ca)) (q (w 0x1e6405b87d09f13 0x1dfc5b9878e9f17 0x3e4e09f88f69f23 0x32ae00480551955) (w 0x37c2db8b0d08f1 0x2afc1e04f95847e 0x3e5e65c8162957f 0x11e25bec58116f9))) (q (q (w 0x36ac3be4f9987fe 0x110a7cdcae91b57 0x28cc3f44f9d87fe 0x15cc66c4d4f9a9e) (w 0x15841d28aa499b3 0x3e861148c569f3f 0x14727d1c4d10f01 0x2b527d2ca8d06c6)) (q (w 0x134459c84b90c32 0x16aa59cc503099e 0x38dc5b78b4d00a6 0x3ea64618de49f4f) (w 0x3eae22b80b3087d 0x2fda073c4a101cd 0x13c6cb89bb162e 0x140c5ec8bfd0656)))) (q (q (q (w 0xcae0e384cf09a2 0x352c6fc8d270a3d 0xe1434581b697ef 0x11f40eb80430736) (w 0x1c1416582c71e76 0x16e43a487470cae 0x4fc574404381e2 0x15043fc879b0166)) (q (w 0x1d920dbc2a1054e 0x4fc50a41d78942 0x19e418f88cb070b 0x110a345c13f0d82) (w 0x4dc27b47498df2 0x232e09d87b28ecb 0x189c06f849108f1 0x365e1808d7505ae))) (q (q (w 0x11f4714ce290e0d 0x1504404837b0276 0xbfc17a88450f86 0x11f27d6c2dd0602) (w 0x318c06f8d971a36 0x12447a88a1e9b2f 0x35744228627195e 0x79c6cb87030e62)) (q (w 0x3e8c7d682d50352 0x13e412e8c6301be 0x1f1c0b282009b2f 0x357c6ae89ff107e) (w 0x13040d481b91b32 0x189c65782d509d2 0x133c1808b571aea 0x97463184d11f46))))))) (q (w 0x1c0c39887070d2e 0x202409d831e9f5b 0xbfc17a87c30a82 0x35740d482d505ba) (w 0x1b043988fad108a 0x9747d187070e06 0x70389f2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,427444833521999235499864098696168592326670),(1,17531416866987303042629638),(9,123624987840968476690931730),(12,103375185313602399072010312),(14,8560262142083443318919),(15,109962438434953),(33,2332739577330310856690096788619310),(38,96768768655499),(51,15033811097),(53,990912328102002771),(56,2877899250978160459782),(60,13825851535),(61,12215058583),(62,10552798666438186573843),(92,8043627195683594010770),(94,83021718093850),(99,6936818041062578905222),(100,13577366650333038239821),(101,1099011912359174291),(108,105563317608481),(112,1842129479905026062),(115,8965694149300729634845),(121,1824007880823758854),(122,8265006136764238659631),(127,1008919578779279507),(130,119859250954395),(131,3383607),(137,7084400972809869197339),(138,121508115734677),(140,138554573062273),(163,594273484292761453870071906392),(164,563003285641371677),(165,123158188458017),(173,222104838832168),(179,576514084724539417),(181,222654258888719),(185,2312459644815663563120083932143648),(196,5111773884190569820362239156502682),(197,9187564044322335940742),(198,9187564039925564448897),(200,15033630753),(201,891425031574052344718489616454),(213,9003105606937009897652),(214,32340684347767820887670790),(215,1139543212648169648),(217,3416435),(219,1121509569194475546),(230,8707921672960638042284),(235,8458366497383761163933457907425306),(252,4612095881731566329888),(253,3288653839),(256,91281500304216125042147366),(257,1121528813466951794),(262,1072108970798216939640405098518),(268,601708681643106455508897849408),(270,102816485294234),(273,1679904787778666545),(274,62266542601580736218923030),(283,12483526683),(284,131954281685166),(285,3837386676579804241942),(294,8633913992795529773222),(295,100066027339799),(298,846779546430816403),(308,8929061901822569136274),(310,13208337187768711716887),(317,116560246309013),(329,12483715223),(353,93693927983656080322551830),(356,94907133470422605081296911),(367,4722848401019082498074),(370,38690238179429178918953002),(371,213858971246598),(372,76473745659151227903459503),(373,1842040971433844776),(374,8486484175187554525358),(386,106115557032093),(402,42041805158762564721035489333506080924),(403,16913399937),(405,8966176092743968186543),(408,220457719136328),(419,74962367014719950362878150),(421,69823804965941435027308682),(429,127247965928060373904539670),(436,1135044011537080521),(439,1094503917571219657),(448,1558304301049856011),(450,157234525061145),(453,1058462474557808840),(456,1058470171944280203),(465,124524082295749764014538784),(468,129207784546474),(470,55009925182076215737311246),(473,9335151511563211866284),(484,981899631356141706),(499,1008919579114192929),(500,132505379938511),(506,131956429430990),(507,1288149352677900310),(513,4243124977508542398470),(516,1094498968963309715),(526,28110329535413350150782982),(530,133605831123122),(535,465519862336850895076083253388),(556,12987052816778052313120),(558,1035927981128999055),(560,136903761952921),(564,9298280542513911234761),(566,136354476007576),(567,1094478076094660755),(596,37480131907821365445066780),(599,139103053766856),(600,8966176069101917806726),(601,1117027414004408500),(602,6774587278111916776881606179225670),(609,139103053611165),(610,139101979648157),(611,8892199941072504553632),(612,563013731606028348),(613,871585959134110364017168752672),(632,139104932995265),(648,1042418960044743255793500348454),(652,128106460790951),(662,7626495532557135621407211329585192),(663,33853797224871843798024232),(664,4722803382067185246237),(666,72846451650961772264423600),(671,69520835506151446830973062),(672,1572993),(676,9150670557827942711496),(682,1914089222441615402),(683,576519582752784426),(691,9187577560622870315190),(696,1396179110363324438),(709,9298244509318174605513),(715,1504246261309030447),(717,596758131924656327539518218446),(725,995415378242396298),(735,9187573052623585460403),(739,1094498969097773234),(746,757657087291571744494617780242),(748,1135026959375073312),(749,63140926257734053179022696360545189960),(767,76473708761182573151494313),(773,7627097173532180577970737516093488),(788,6936818043813035835546),(789,3473536),(800,213856219643910),(801,13651153631026661179442),(802,70729798237272470224715911),(803,218254266155014),(804,213308745809960),(805,222652312666118),(806,224851335921670),(807,224853617901608),(808,3449143),(809,9335169496821240537242),(810,3514655),(811,3547451),(812,91583030719802834134761486),(813,2269453),(814,16443080872),(815,1044962122311065775),(816,152283568488454),(817,2351385),(818,3514649),(819,3547417),(823,3383583),(827,70370891874318),(828,3547423),(829,1117024664016519257),(830,3539072),(831,3187043),(832,846779546028261515),(833,1117015865373171770),(835,3285291),(836,17531121683048928624328710),(837,15975722638827915321369),(838,1288082823433101326),(840,31131869222130632009891854),(841,4722830383870988599310),(843,3547439),(844,1441220604597854256),(845,1085496717980688557),(847,27202970889757340920266758),(849,1085473624679514269),(850,8892389088408227872910),(851,10201342041),(852,3547447),(853,37781330205425513064038426),(854,3416379),(857,563016481593065532),(859,9335169514413695025309),(862,73450729886136376067539078),(864,3547457),(865,3187015),(866,1085495065290580110),(867,218258695880776),(868,3252585),(869,1121529913046376658),(870,224306009833544),(871,3285323),(872,1139539913039290541),(873,30830486416546749686562822),(874,8560329705972183711912),(876,1090000867430719627),(878,3383631),(880,6715299417463575478286),(881,3481935),(882,3514703),(885,4132503064260091936840),(886,186372858675272),(888,3383639),(889,2842967),(890,316947410253454002462004609046),(891,1085491218207842461),(892,3514711),(894,3383643),(895,2842911),(897,31699026626865535276895854684068567673395915751515),(898,3514715),(901,222108463186019),(902,563003285842886688),(906,2810167),(907,563003285842821152),(909,238046415077390),(912,1139544312227045589),(913,75264561580639609889235120),(914,1292583676697788442),(915,8597218666330316988586),(916,3911169165215450349574),(917,195171434831948),(918,198463056855046),(919,3416427),(920,3481963),(923,4722776355521014874182),(925,139102985822269),(926,139104060407989),(927,7121294495597609738410),(929,203963098349590),(930,3449203),(932,235850747658262),(934,576527280341049432),(936,75264598406563865749192872),(938,38690090862204860565749792),(939,3449191),(942,1121530462130905259),(943,12322906983029065515087),(945,576529479028670524),(946,1013430876934635553),(947,3357681263619953197062),(948,576522879072854048),(949,576529479565672540),(950,3440768),(951,11806492703664504045597),(952,4722884453457749278799),(953,15033442429),(997,9150639005139001606187),(1052,103372086837123639960862742),(1065,131954280636463),(1066,827016488875797518287096037440),(1067,2629919),(1068,176473763954710),(1069,9150621011627119288416),(1070,576496490458251296),(1071,9150666047626010296409),(1072,1288079525166710806),(1073,83571004678233),(1074,4722659243235851026446),(1075,103366643826715),(1076,3449209),(1077,72846488431799447537066016),(1078,136349643186265),(1079,1008908577555570715),(1080,1094503917638443206),(1081,157242376847374),(1082,4243161012899946897422),(1083,119857237205085),(1084,1544788004408262721),(1085,13872496542763753201752),(1086,1035930175722446875),(1087,2892063),(1088,3383424),(1089,3088512),(1090,3088695),(1091,70374650331191),(1092,576514084792041504),(1093,113259898847255),(1094,576514084523606048),(1095,3481959),(1096,4722884455657577693222),(1097,100617260703894),(1098,70376865300584),(1099,1117024664621293736),(1100,9150666051479267770566),(1101,576522881690370096),(1102,1053962173196869770),(1103,1288072927291637782),(1104,1058448728514674830),(1105,11142297321521979711530),(1106,792357796324418884869007204384),(1107,8855419025868775497821),(1108,70376865300568),(1109,3506304),(1110,2351232),(1111,1734183115005916004366),(1112,1288079525166899232),(1113,10551974509357860085815),(1114,792347517355773034457530327072),(1115,86447494243346117275418638),(1116,10551974509357860085774),(1117,11142315338119512449038),(1118,15033958433),(1119,576527279267119136),(1120,1094477525801844870),(1121,138555110105300),(1122,13577348635934796931113),(1123,1062978716488294539),(1124,1085496714558021771),(1125,927827290380312609),(1126,102266796662930),(1127,139104596893867),(1128,238046415110158),(1129,8154325639884241059904),(1130,1139543212648366288),(1131,1139547611231568050),(1132,1139543212648317130),(1133,176473763921934),(1134,986403777450582091),(1135,106114416181401),(1136,3121505),(1137,1085496716772851885),(1138,3514721),(1139,2892097),(1140,2744448),(1141,31132791689943105130586126),(1142,1139516821281800360),(1143,102814874558598),(1144,316941969902793790644325449754),(1145,309517351981630540618521722909),(1146,2580767),(1147,1288072927291637785),(1148,4612208486017445404701),(1149,15385161086953331720252),(1150,139103322218696),(1151,9298240007366338158752),(1152,1139531664957218976),(1153,12953419929),(1154,1040432131049119914),(1155,3481903),(1156,126039482375448200147861563),(1157,157783609982998),(1158,157783609884694),(1159,3449175),(1160,2810143),(1161,396355252263272470),(1162,38690238458685343916040214),(1163,2547999),(1164,626472622208433566263493066932),(1165,10588949044705714552854),(1166,576487143736918030),(1167,869290946961080477),(1168,1139516820342284448),(1169,1040432131183337622),(1170,1117015865104736310),(1171,32039412254177976394047494),(1172,3416445),(1173,76473524266697145997189292),(1174,927843781712404495),(1175,104581381537576552160452686),(1176,213310893555784),(1177,106114953085081),(1178,9334921794992907550880),(1179,6936818045462169100422),(1180,1139516821147631770),(1181,1094503917571096749),(1182,29319845722916825407553568),(1183,8670811988390934077609),(1184,1062978718233223343),(1185,1094504467595583658),(1186,3416411),(1187,9298280537558256320614),(1188,1139547611231748312),(1189,264946674421302465400360058894),(1190,138555109933185),(1191,136355549806721),(1192,138553095626845),(1193,1085494517078286505),(1194,1103487474037227672),(1195,1053937981860438171),(1196,1139543209829310624),(1197,396355252263264270),(1198,1044962120432017583),(1199,1040432130981970062),(1200,1035947768780996691),(1201,1089997568291422291),(1202,1135009371148263485),(1203,1089990969476669504),(1204,8634085096041432768608),(1205,9335137989216370557101),(1206,9150670557827942449320),(1207,869295345141883022),(1208,70370891841550),(1209,1085496717980573866),(1210,1080990361922953287),(1211,1035943925054292115),(1212,1135030266030686301),(1213,129206173802669),(1214,1135039063399211180),(1215,9298275989428407902297),(1216,136351657074840),(1217,1950144406665560078),(1218,8929070911221921120426),(1219,9298244509318241452204),(1220,9298244509314483323049),(1221,623996742093032377854448730280),(1222,71031328720404924974973062),(1223,932341339932188806),(1224,103366643761203),(1225,70376865202264),(1226,12550840474),(1227,98967926169768),(1228,1855553419583389728),(1229,38385170492571267276562905856058064922),(1230,869298094256521376),(1231,842272098110193806),(1232,73450877460084016800678022),(1233,8633918495294235951155),(1234,76473598089726430331855014),(1235,1918659564040838266886),(1236,8633913992245169733770),(1237,1085466478122492076),(1238,851283145454321821),(1239,8929066404872709161106),(1240,13208332681419029930031),(1241,9335169527061703000269),(1242,129207784136843),(1243,129207784038539),(1244,1139543212648267957),(1245,103915594293390),(1246,96218677321870),(1247,11585073225236054728730),(1248,109411771653779054783848495),(1249,851282596369686674),(1250,9150688575525389566132),(1251,9298086821201158496334),(1252,86443952171187560595587100),(1253,1139544860908855483),(1254,131945757810735),(1255,131953072807985),(1256,14020088508102268911676),(1257,9298276039463032750258),(1258,1080969475833340072),(1259,7084401006900703273116),(1260,1085497267669557424),(1261,136904298930380),(1262,136352328163480),(1263,71333707672649395509747776),(1264,9298280542513307254996),(1265,1693423836756607001),(1266,9187577558973267247304),(1267,9335151511563212128460),(1268,69520134534379144305860742),(1269,8486326530506415587462),(1270,106115020226720),(1271,614090802156015483349516943512),(1272,1135043461982617789),(1273,136355885326525),(1274,9335043399330544582816),(1275,66801195268999683409158331),(1276,74960522106096258303393944),(1277,132506252378321),(1278,1139544311555645621),(1279,1094477526070509718),(1280,1094477526070542490),(1281,869297544030929050),(1282,1139543212648243404),(1283,1116994972370542650),(1284,119310837670022),(1285,133605831188693),(1286,792729753094414482),(1287,136905573990569),(1288,1135043461982658740),(1289,138544975421531),(1290,157232310468633),(1291,1094498968359362743),(1292,32342160285471893740584982),(1293,68727597850712),(1294,576514084792107040),(1295,576511335945879578),(1296,4722848418613416312911),(1297,100953792421929644641083406),(1298,27506161805062804009533446),(1299,127007620407462),(1300,247725469443735566),(1301,1139543208688459933),(1302,65893393987040002136227978),(1303,13356005721448725102666),(1304,1121528813870252208),(1305,10552375365460568571926),(1306,3357681261970483920902),(1307,123709622419609),(1308,132502963167313),(1309,12765628834750780792861),(1310,11806753962475301380128),(1311,8523206506205483950226),(1312,134702725243050),(1313,869295341987176495),(1314,1134990677303369817),(1315,1288061931168702486),(1316,576504186167099418),(1317,76473450479738445022986409),(1318,1139539913509396685),(1319,136902151143596),(1320,38689205292379183065022486),(1321,396355253806825498),(1322,1085494518957400233),(1323,222109000056931),(1324,70374650331158),(1325,3408000),(1326,8670987639222433071242),(1327,2629760),(1328,106115154477228),(1329,9187577559523492823249),(1330,76171292834334579537576138),(1331,837765199746654355),(1332,576493741612089370),(1333,576493191252230170),(1334,70372435574806),(1335,70372435574809),(1336,436899747295928345),(1337,1950088878576943126),(1338,157233854021658),(1339,136901480054956),(1340,37481017459623294560436276),(1341,13208413754460270772294),(1342,1040455771018903687),(1343,15503999145),(1344,136904701657257),(1345,12013895848),(1346,5030636814507178863934856179679382),(1347,1121529913046130869),(1348,8043708269824413597895),(1349,8966176093294126809288),(1350,1044962122311254216),(1351,1121530463808970968),(1352,1139547611231781084),(1353,9150566911255912357917),(1354,4462655053787590042416666524139660),(1355,1558296054712582203),(1356,6937411063155642406598052764311628),(1357,1139543762806513837),(1358,9298276039463033012434),(1359,20804198450),(1360,131955691233486),(1361,73752592536779443454320793),(1362,8707921672962785788108),(1363,4243161012901758894102),(1364,563012083009585200),(1365,1139544861915750605),(1366,132504104632497),(1367,12322934004627232383050),(1368,56524034386061242643374248),(1369,1121528813870252205),(1370,326709956584929202385507594057951587049486),(1371,34456525915544701768908806),(1372,1288079524898275357),(1373,1932107468168167494),(1374,8965959893569615552647),(1375,2951834876848168452110),(1376,2914918868503589240846),(1377,66497229585940075653529739),(1378,27447713802),(1379,76473708765686172778922184),(1380,9187573055923462873301),(1381,3099408830539973672970),(1382,1040432130444902538),(1383,2842752),(1384,12765709907790410670109),(1385,119861331779735),(1386,1099011914909565140),(1387,65288746488181016082055303),(1388,70373106647072),(1389,186368428949510),(1390,4722875442959758254112),(1391,86749393237972751969910843),(1392,1288079523354746905),(1393,1139540462862344379),(1394,70370891874329),(1395,1085495618804547756),(1396,70370891874326),(1397,100617059377294),(1398,16711688364),(1399,70373106745376),(1400,1139544860908806301),(1401,27506161805062803942424582),(1402,28110587807869520008265734),(1403,76473450479738995181469900),(1404,103674724075314193145274400),(1405,1085473625619144864),(1406,563012083009781840),(1407,12684984488),(1408,76473745650166570851860680),(1409,896343550772709526475916542026),(1410,9187564043226314293448),(1411,1558314196654506013),(1412,1135026965348057115),(1413,103366642786331),(1414,3039579),(1415,544757697290793403921059741836),(1416,8707921672962987213006),(1417,9298276039463570030770),(1418,25390357139784014084825098),(1419,133605830926517),(1420,1089974476467519658),(1421,114852675792886373922201692),(1422,100617394946201),(1423,132506990485680),(1424,76171477315286115515269330),(1425,12619077197076688879623),(1426,1094504467595583690),(1427,9335147005214604058805),(1428,1504253408134668358),(1429,103375628089504463544025158),(1430,76171182131347188388020378),(1431,114852565094406983399596124),(1432,134702188298408),(1433,127008761258150),(1434,819750801304248454),(1435,1139516821147566234),(1436,9335147005214604402909),(1437,136905372598441),(1438,170436315242518),(1439,846779546028187787),(1440,837769592356388891),(1441,11806479219254303875113),(1442,66498041301226114029617291),(1443,1540287703315791951),(1444,7708107968796173888456230609363004),(1445,14630215707),(1446,1139539910891774106),(1447,70372435427354),(1448,626470808782878213465190285513),(1449,1080994218401956011),(1450,1094477526070411414),(1451,9334894773395344654475),(1452,76472675234545006165893152),(1453,139100906021032),(1454,188024206442515),(1455,9335174031209408209068),(1456,1121523315976560841),(1457,9187564043226314383566),(1458,1558308699096301594),(1459,1139539913106604205),(1460,136901278662809),(1461,11806492736650255753248),(1462,222657211752454),(1463,1139539913106481325),(1464,1139547609687875765),(1465,66524815949856),(1466,576524531696156754),(1467,842273746773524627),(1468,842273747780214938),(1469,134706416558269),(1470,1139543211641249949),(1471,1139539913106366621),(1472,136905372827817),(1473,864788446912536744),(1474,623997044361407791259610415304),(1475,139104597278901),(1476,842273747645841542),(1477,842273747646120104),(1478,9335174031209408135340),(1479,139104597278893),(1480,282274207382060619373490593802),(1481,1288059731944095769),(1482,1094478076094898330),(1483,1121529911972421813),(1484,1139544862318100653),(1485,14631010331),(1486,1139547611365736648),(1487,1139544861915488429),(1488,139101174472872),(1489,157233854021646),(1490,1085481872359006368),(1491,1094477525197996179),(1492,623996742129952887596410413144),(1493,626472622208523650349258932396),(1494,38690090848694061415014432),(1495,66498447071048940483936394),(1496,1540294300586934294),(1497,1540294300586934342),(1498,157234122432537),(1499,8965964399368870273158),(1500,508942496047685664),(1501,247725469443760142),(1502,1139544311153000629),(1503,1139544312226742453),(1504,2974031),(1505,576493741612023834),(1506,544988887132012576),(1507,9335151511563211866289),(1508,106115557187752),(1509,131953543487662),(1510,9298212957725321977899),(1511,13624508557),(1512,12765561280206010277917),(1513,136902151217339),(1514,74962367014719950362837190),(1515,1058448728716075162),(1516,1094503917571096746),(1517,247718872374001686),(1518,103916399558813),(1519,224854087524358),(1520,1441220604597805088),(1521,1747432393037717551),(1522,123709890822301),(1523,11806492703664504217632),(1524,1139531114798727325),(1525,133605831155925),(1526,1058449279075868826),(1527,1094503917571219669),(1528,1085463729074946190),(1529,69520134529876093897367686),(1530,139102986346675),(1531,74962256293718161978941606),(1532,1044962122311000233),(1533,1094478076094881962),(1534,8670987648019868237962),(1535,28723388481),(1536,8117414157133615882380),(1537,139102986313901),(1538,9187564045425672847533),(1539,8966176092743431471308),(1540,927847080649941007),(1541,1040428282691272873),(1542,103366643761299),(1543,1950129011758071840),(1544,1288079523354746894),(1545,1896072624640639014),(1546,9150670557827942441133),(1547,576487143736950798),(1548,1008921229322182856),(1549,8966135548799832473746),(1550,130304208887976),(1551,1139547610761994428),(1552,8523413684433464967302),(1553,130305819254922),(1554,1040450824424702118),(1555,13651113095329869160503),(1556,1878064824006098994),(1557,576487143736950822),(1558,1396179110363324454),(1559,8855491099955487432747),(1560,1049465720260690092),(1561,7121285484550198460570),(1562,127008760782983),(1563,8486511180284925698087),(1564,1139531665762648237),(1565,13651113095330943262770),(1566,15637840044),(1567,9335174031210683580598),(1568,13824811023),(1569,1504258905759932430),(1570,569514685130430389350961315975),(1571,576504186167099414),(1572,76170370280882236046180384),(1573,188022394601527),(1574,1441214007527989280),(1575,4462669911485913097198725470716042),(1576,8264843975289668640829),(1577,8965964399368870363290),(1578,846779546095444138),(1579,846779546095444141),(1580,9335169527061300076717),(1581,9335169527061367193780),(1582,824256600088977543),(1583,1135043461848514738),(1584,534850549461091679044652662918),(1585,102816283992218),(1586,136352328212647),(1587,1040455772562309254),(1588,1094503917571063974),(1589,1035933472713662528),(1590,1094503917638443174),(1591,12550840490),(1592,11745444009),(1593,102816082657450),(1594,123158188490785),(1595,76473487157030168680571050),(1596,121510666330258),(1597,6862977020473640075402),(1598,9335169526511208620205),(1599,1139539913509134509),(1600,1139539913509036205),(1601,842269349196808334),(1602,6899893027718841974926),(1603,586850076478099532079491612810),(1604,1135026963334570077),(1605,100616858042521),(1606,12282331289),(1607,106115154411688),(1608,1085495068646342832),(1609,1058470170803527819),(1610,8264979100320718872634),(1611,1139543212648366256),(1612,86446239810705904330080278),(1613,9297978721614351261750),(1614,102815881298074),(1615,136902151078056),(1616,8929070911221920907410),(1617,128648968003659),(1618,12953510060),(1619,9298276038911934242894),(1620,138554706436213),(1621,73147502307052189104947339),(1622,12081045675),(1623,1139547611231781052),(1624,927841585709244470),(1625,8486321992267675230262),(1626,626471413208682846405227020459),(1627,9335133471323024957615),(1628,96768768680078),(1629,71032730812578761746538634),(1630,869293695874416782),(1631,869297544299405482),(1632,1058470170803527855),(1633,1135028616763613340),(1634,129205167055017),(1635,73146875099735434166681735),(1636,623994626140594960057253593254),(1637,121510196109458),(1638,123709286932626),(1639,1040445325188653191),(1640,1040455770549117063),(1641,96768768532615),(1642,1085466478122492072),(1643,132503232192687),(1644,9335137998013873062076),(1645,8265123232005697019962),(1646,1067456478330609837),(1647,130304678682797),(1648,1085496717980590253),(1649,130303873360038),(1650,12987016787981905813536),(1651,9335151511563211866283),(1652,128655344132265),(1653,9298244509318174482601),(1654,797233352721899662),(1655,9298244509318174744777),(1656,1121528814205984944),(1657,576504738070741006),(1658,1139516821147631786),(1659,1139544862318485692),(1660,1008927823371657368),(1661,12765628834750780792858),(1662,5111783787408283668599256194359496),(1663,1139544860908757149),(1664,1117024664621359272),(1665,113261912113175),(1666,981886983817609243),(1667,1121523315976298665),(1668,8043735295270669844679),(1669,1058466322579603590),(1670,1085464278494945414),(1671,1121524415823773900),(1672,39216688545572550453213186462837874828),(1673,1116992773347287094),(1674,7121253956603356643485),(1675,136354475475033),(1676,70428415436174596618125454),(1677,9298212923638247186507),(1678,927825092632322126),(1679,1094503367748239538),(1680,114910240563337),(1681,76472675504789026187223188),(1682,1085491219280551951),(1683,128104850071694),(1684,9298280541963685331113),(1685,8634098642579275219111),(1686,66498447197157976790245524),(1687,123159866613912),(1688,157236269916185),(1689,11806479223652350337056),(1690,1049437680969285774),(1691,13208386729564038815782),(1692,8744810635517526139046),(1693,1612345848116142118),(1694,981899631557959818),(1695,1135033563760001095),(1696,74962293209700666021634215),(1697,16711606444),(1698,96768432914478),(1699,827020116612608666592564871247),(1700,96768768565387),(1701,9150666051479267508390),(1702,1035911485299933273),(1703,10552519497145680920598),(1704,1103480874954039442),(1705,9298240006267967209642),(1706,1085468127255666827),(1707,103371422700243763445039126),(1708,129666223386726824151810070),(1709,12765628834200420999194),(1710,13355924648408021327914),(1711,981870491076845706),(1712,1058442681200779430),(1713,4722929496602325114972),(1714,842259452384067718),(1715,103366643605651),(1716,8633923006042299809964),(1717,1080947480969617497),(1718,8892389116999019921579),(1719,1139543211641364653),(1720,1666395641519816795),(1721,626472622208496603462190375085),(1722,1139541010403442861),(1723,136347831410803),(1724,9150675031733708955702),(1725,8043694750228364476572),(1726,1540294300586934297),(1727,13872528070710125273191),(1728,500184299868763656465291255862),(1729,1058449279075877039),(1730,19646963250823611354791942),(1731,1094478076094898346),(1732,12618117945200270843926),(1733,995412080042664082),(1734,76472860120873839417770122),(1735,626472622319213125292392939692),(1736,6899906538518059737227),(1737,824254950485975175),(1738,842269349196906635),(1739,330794342233671674003890934344254451572818),(1740,626472622134709629916601049248),(1741,9298240006267967250602),(1742,73450914551748141755211910),(1743,8671010152272834715817),(1744,1139513522210095258),(1745,576504187979350030),(1746,846779546028318867),(1747,70370489188366),(1748,102261762416683),(1749,119859250954267),(1750,10552519480646496944142),(1751,623997044324487282064853745838),(1752,128655343083563),(1753,8486484121854260568154),(1754,7707909931336695836263705259753531),(1755,104575478007445987801645062),(1756,102265051111451),(1757,102264782405655),(1758,12215058455),(1759,981890279601233984),(1760,1932094271880691726),(1761,1085495066498539680),(1762,28110587830386968389304326),(1763,563012083009732650),(1764,1504245711217672239),(1765,1504258905692782639),(1766,20804198438),(1767,1288061932712206361),(1768,8966176069101918019757),(1769,96718788444595699669393440),(1770,1441222253865304089),(1771,1008919572671488015),(1772,100953940049925979601756174),(1773,109412398870107956040917039),(1774,837769598330101899),(1775,1035911484024561697),(1776,6936818045462236225706),(1777,16711516313),(1778,1099011913835569335),(1779,1067480117562171565),(1780,792729753027199111),(1781,1837537373954220104),(1782,74962256293718159898493070),(1783,1558357077675171899),(1784,8892375584756506886304),(1785,1094495120135913672),(1786,1914089222441812010),(1787,932341891634380939),(1788,1040455772562309263),(1789,824255500577259655),(1790,2176950012070290743302),(1791,71335294308875746952953994),(1792,1094498968896159890),(1793,63145347830456800377835441619514777626),(1794,869291496649851040),(1795,9187573055923462873297),(1796,235846989168654),(1797,96768768655375),(1798,579425760714622238660811366566),(1799,66498447197162925397901469),(1800,96768768688167),(1801,792320315381066004991593152541),(1802,128104380047494),(1803,9335137998015349260457),(1804,1053939631262097546),(1805,8523413689380864647334),(1806,1085497267669598384),(1807,10200997911),(1808,103371201222221288081719318),(1809,7084401006900703223964),(1810,1139547611231649980),(1811,1139543209359564969),(1812,1562819443804307488),(1813,1085495068646301872),(1814,14905514211441377640488),(1815,856727051368718100774339076155),(1816,8966176092742692946054),(1817,119858981978135),(1818,1062978718233125037),(1819,129206173704365),(1820,941366133386502310),(1821,16980476085),(1822,13651108587333000847410),(1823,1139543212715114672),(1824,10551947481162623344672),(1825,1085495617529675945),(1826,9298276025712023183453),(1827,8357145077019869316715452056477728),(1828,102815948316811),(1829,1666395641519759410),(1830,127558852329543),(1831,130304678666394),(1832,4722884429816101527578),(1833,9298023807094353002650),(1834,932341891634348167),(1835,4722803382065238900765),(1836,7600909834916786684038),(1837,1099011915513651410),(1838,9298240005718076661856),(1839,1490967),(1840,1008912431685042223),(1841,85220741349398),(1842,1058458625931321514),(1843,247725469443768342),(1844,30239925469210),(1845,238047958663194),(1846,842268248410013742),(1847,27203745788116975902408719),(1848,1121528813870096557),(1849,1245207),(1850,85770296107069),(1851,1058458625931436205),(1852,932341341542989959),(1853,10469728283),(1854,131955220553809),(1855,1094477526070108243),(1856,8043483048051938164750),(1857,16643792985),(1858,4722884447410435088413),(1859,576527279267217440),(1860,1540297600732454937),(1861,1288061930967343126),(1862,106394770402078995073736736),(1863,10470228001),(1864,103371644061172647422713878),(1865,35063091929816255292481550),(1866,1121523314097250473),(1867,78623671582742),(1868,102816485367922),(1869,995398333932773533),(1870,76171182140359338062487722),(1871,37480131907820815689252892),(1872,9335174031210079535316),(1873,1053925883809448025),(1874,8855274888140710928435),(1875,4722830383871055749134),(1876,8590385202),(1877,9335169524304802873450),(1878,9335043396577738563672),(1879,1008889885857685537),(1880,1504328724748296206),(1881,105561706594336),(1882,74962256293718160435437736),(1883,1008908579233275962),(1884,15033663521),(1885,116008678514822),(1886,981870491076804751),(1887,1135030259722166361),(1888,8855364967279077556256),(1889,1089956881932107809),(1890,1414224295265525786),(1891,1080983767806246939),(1892,4722929486155487862816),(1893,130873304225619486573854734),(1894,4722803382617142419488),(1895,842273747041968275),(1896,576510784042172438),(1897,130872714015405558066536474),(1898,27506161791550352840015878),(1899,576510782230208526),(1900,1058442681200779406),(1901,75264598474125007253766312),(1902,85766269542459),(1903,1414199006430904349),(1904,2914833287466688184342),(1905,4722803382066446860314),(1906,1360200340385161258),(1907,563016480385097760),(1908,119857237680263),(1909,76473708734134584289370265),(1910,13208337187767436369967),(1911,1008912431685419136),(1912,1035930174178779194),(1913,1666395090623094834),(1914,9298244509318241558704),(1915,9298212975316300472413),(1916,41875144472763757057525538908229812372),(1917,8707921672960839467182),(1918,1099011914909302966),(1919,1067455928306188441),(1920,76171219020334487509377181),(1921,1035933474257379361),(1922,170431214968879),(1923,170432020308023),(1924,856725237389638869256136818714),(1925,1288061931168702478),(1926,117580801586356887660675078),(1927,1085468127255675049),(1928,9150670557278186627245),(1929,1035941176878358592),(1930,119860996235419),(1931,133605830647955),(1932,10469777441),(1933,927825091357057057),(1934,16644055137),(1935,9335151511563211907253),(1936,534854176644378894203255701640),(1937,842270998598467723),(1938,1396218146784206870),(1939,71032730812568866141847708),(1940,85766269313049),(1941,5050916748232006472816148891484312),(1942,534854175943384603354314457224),(1943,105563586494497),(1944,138555110064257),(1945,856730678146176996341057290266),(1946,1878051077896093722),(1947,136355549028477),(1948,12886179873),(1949,1558296054712647739),(1950,3394610782212584636438),(1951,981870486714064929),(1952,1135012669683630113),(1953,32342160285471891928596494),(1954,9003105598140916875410),(1955,106114617417881),(1956,109412398870107956041179215),(1957,123158255607961),(1958,1139543212648112304),(1959,11806492730053185994799),(1960,1117024664687747178),(1961,1117024663614005338),(1962,1117015866715676750),(1963,16644964481),(1964,1414180314800414770),(1965,86447346507247450219020379),(1966,1558357079218675738),(1967,842273747377692811),(1968,1040455772025577647),(1969,13872528072909484089369),(1970,8965964399369407144070),(1971,1135030265225158734),(1972,127558852591785),(1973,842272097640358027),(1974,96720965439677303217463328),(1975,8855473083357954695207),(1976,3357676757270204252189),(1977,2914833287466688184345),(1978,1094478076094898315),(1979,102815881314472),(1980,4612167953620597743645),(1981,842272097506017326),(1982,576523980396781594),(1983,842272097505501199),(1984,265742617940328477),(1985,517946396431876125),(1986,139104932823221),(1987,238050374557721),(1988,1080969475833340076),(1989,864791194214334487),(1990,1139547609687752872),(1991,139104060014760),(1992,136352327139360),(1993,1288072928499720217),(1994,54105149440898290397438034),(1995,810744701695393934),(1996,1558308699163549722),(1997,8043618171438552580118),(1998,1540294300586786838),(1999,8707921672962785812686),(2000,1085470876840091821),(2001,1843278),(2002,1044962122311278798),(2003,76473229042237919804661933),(2004,76171477315273469722058935),(2005,188024609194009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088325,get4 s2088325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1504404813b15dd 0xb7417f82f50f86 0x4d421d83c49f5b 0x1bc33c8faf8dca) (w 0x35743e687350e66 0x3eb416a81a90372 0x21141bd8c6301be 0x7fa399c4f91f46)) (q (w 0x4ec11081650cb2 0x1eec10c89ff00de 0x357c41f87c71ea2 0x6e467d847b1b32) (w 0x124427484c10352 0x35d43138caf05aa 0x1c0c399830116ae 0x37c7d184cf1b2e))) (q (q (w 0x7fe282825d18c6 0x1f143fd813b0ed1 0x3d4c0dc8d990f6a 0x32bc16a84e90982) (w 0x20841808d750c4e 0x86612e84cf104e 0x8640ff8f171c01 0x7fe267825d18c6)) (q (w 0x8663bc88531855 0x316c0d482a10a82 0xc046ba8c0d1b4a 0x318c046829502ca) (w 0xa8479846598f22 0x251452d87038a82 0x213c1bd83ff08fa 0x318c06f8fa3108a)))) (q (q (q (w 0x35d46c686268e67 0x1964399830116ae 0x196663181ff099e 0x1bc33e813b11a1) (w 0x1ed43e285410ff6 0x316c26081b90542 0xc046ba862705aa 0x318c06f8659104e)) (q (w 0x19660ff8fa3099e 0x2402399c4cf0f05 0x2c0a39ac4c102a2 0x22ac31a8f5106f6) (w 0x352c33886550e5e 0xa8406f81310522 0x24042b58e4f026e 0x1f1e18085090c4e))) (q (q (w 0x1f1a3e6c2a11b31 0x13a47d1877900de 0x1bc74947c78f9a 0x1f1c3e487bd108e) (w 0x4dc39a823f1f46 0x1f3427489cb0b96 0x13a431381ed1562 0xc0432c81ff0f9a)) (q (w 0xa4459941ff8e66 0x13dc1ea8dd88cb3 0x19543728131026e 0x196403788ab0f8f) (w 0x31542f8877913b6 0x14240b08541066a 0x22ac54687c68f93 0x10ac3bc854b00de))))) (q (q (q (q (w 0x3e8c19c8b0118aa 0x1614312850909a2 0x5840ae8c1d03da 0xc043138e4f01be) (w 0x16166148a5a8857 0x150421547c787fe 0x58430481ff0e66 0xe0476a41ff82ba)) (q (w 0x251424e849b08fa 0x296c5108343067a 0x1712215c37b0e6e 0x26123e6c28504f2) (w 0x2dbc0e38a411256 0x10aa427c9cb05f2 0x1bc09a442b87fe 0x4d41de844291a3))) (q (q (w 0x1cfc62a492b88fa 0x18aa39fc1c7045e 0x125c26f45558aaa 0x236e46d831e9563) (w 0x3152581c5370b51 0x2d5e0dc82f5044e 0x181a614c02506a1 0x1cc4315495592aa)) (q (w 0x365e0a980669b1b 0x102a749c66f0261 0x172421280950916 0x3b5612b8b1705ae) (w 0x1176108845d041d 0x7840f68caf1631 0x3ec60e38f6c9f5b 0xeca7d9c1831cf1)))) (q (q (q (w 0x27527dac1610bd6 0x38ec62d49d582be 0x14be0cb852e9f6f 0x84c29083631851) (w 0x148629b81791606 0x54437b8e0f13f1 0x15cc4ab4c2985ee 0x255e71d8c6f132a)) (q (w 0x95c6298ccb0b89 0x1552665c0cb02be 0x3c5c6c5455586f6 0x3c526c5c2d70b92) (w 0x1412243c423090e 0x3c22707c2d5038e 0x38cc09a496792ce 0x3c261ff8d5a9c77))) (q (q (w 0x3c563ea87d30fb6 0x1aa47834fb98fbe 0x36c41034fbb8e0e 0x150445a87fa9f7b) (w 0x111c22686cc916b 0x1d7e474875e9f7f 0xf661ee83d90d99 0xcb21eecbb10fa9)) (q (w 0x129c4444fc1995a 0x13cc1b944a78c62 0x296227ac4f511fa 0x9c44d34fc38682) (w 0x3440ca800f03b6 0x4cc069832300fa 0x6561718762801f 0x10f2138cdbd10c9)))))) (q (q (q (q (q (w 0x143c41b4763946a 0x269e2818bfc90cb 0x2d927e2c13b0edd 0x2d5c5304fc78e0a) (w 0x3e007831e9f93 0x1fea7e5c54114b5 0x38cc2204f3f9e7e 0x294c3ef4fcd9766)) (q (w 0x1fa479f88b49f9f 0x24760b2891c916b 0x150433e8ad91d95 0x3b2e2a08ad90ff6) (w 0x3f4641080f10fe1 0x253a539ca730cf9 0x3f4e2a0894d1536 0x3f560ae858112d9))) (q (q (w 0x10fa7ebc24714d5 0x21a448785fb0b5e 0x2c47348b930ce6 0x23d476f4fd988ae) (w 0x302a47ac2471b9e 0x57c7e44edf845a 0x3782647cb57191e 0x378611381b905ea)) (q (w 0xdfc32581df1c59 0x2b42a985b5063e 0x1cbc0d986b90aae 0x3f2c44084fb12e2) (w 0x8fc3c68787027e 0xa544ff8a850f02 0x15040068cd300ea 0x1943c787750efe)))) (q (q (q (w 0x4fc46d41df8f12 0x2ddc05580c705ba 0x71c03281df0016 0x267c3ba81a9038a) (w 0xa8c63882a5033e 0x57c64785410efe 0x15c2063c175031e 0x115c05b84410e2a)) (q (w 0x1c562a08ad883bf 0x2c476848db8636 0x38b62138122950b 0x23560d781a111a9) (w 0x2282254c3a10951 0x3f260e382110332 0x3f6e3128a411309 0xf2275ec0931d79))) (q (q (w 0x14a411d43c9809e 0x3f7626880668477 0x1db27efc8d502c5 0x39f43c24c139826) (w 0x3c3c66a820e9fc3 0x35bc0ff4cd584a2 0x214c77241ff96de 0x3f8e4be8f9e9dcb)) (q (w 0x203a55acab51041 0x202c40a88111c7a 0x25a64b488289fcb 0x30e27cec3411f39) (w 0x1e2a61cc4bd0602 0x71466a4fe79136 0x208c61d881e99ab 0x3fa67e187869877))))) (q (q (q (q (w 0x251e4a38d471089 0x20b26a3c5411155 0xffc61d4feb9ad6 0x15044b84fed8b6e) (w 0x3fc60df81f49fdf 0x1ecc40c8e130ff1 0x8844044e139026 0x31443fe4ff39096)) (q (w 0x40407d897898a3 0x3fde1ff87829feb 0x2cb60e589b51659 0x134463a885315b1) (w 0xa947b5877901ea 0x134408c82510542 0x1cc14882149ff3 0x58a7fccff9038a))) (q (q (w 0x1cc6aa8ffb97e2 0x1e426aac251038a 0x220435c831f1cea 0x9447b58c751ceb) (w 0x13442a0877901ea 0x3fe46aa82a1054a 0x3b2a6aac07918eb 0x7a462082d90202)) (q (w 0x3cbc0df8ecb842e 0x393c06f86769ff3 0x103c21986010b4a 0x276c26784e71a4a) (w 0x19de2a083ed13f6 0x17402b82cf1fe1 0x19dc1f88c190b06 0x6fc6aa83691ff2)))) (q (q (q (w 0x3dac0528f2f02c6 0x96c63a82a10ef2 0x94412e82a5054e 0x1e247a1878280af) (w 0x40406f8ff50f02 0x3df43fd405d9882 0x13dc2488e75100a 0x37c080815500ba)) (q (w 0x16a42d386051c9e 0xa9c1508f2f0a82 0x6fc559850712e6 0x6fc79780571d96) (w 0xa843bc81631ed6 0x9441528c75054e 0xa4466a405784ba 0x3d7c639405780ae))) (q (q (w 0x94453b405d838a 0x229447b8798814b 0x19f435c86791c26 0x392479787031102) (w 0x29415382a10ef2 0x15e63a805700ba 0x20c44178a1b1065 0x25340338d171486)) (q (w 0x974150877900bb 0x17440d640a59bc2 0x2b446285f90aa6 0x1ce43a98731015e) (w 0x216c440862b15d2 0x1e7c416882b12d2 0x1de45218831105e 0x142406f81371a96))))))) (q (q (q (q (q (q (w 0x194c7e9856b1b32 0xa441508fb718b2 0x378403382f502ba 0x296052825d1536) (w 0x296052825114c1 0x2a056c1c70ac5 0x16b402e40af9ace 0x154a02ec2a1191e)) (q (w 0x20bc4e984f91b1a 0x20ac0d48e5d00ba 0xb540e082971486 0xa840528ca505ea) (w 0x189c74d815680bb 0xa5c7e0829f03ce 0x29465282f505aa 0x145c05e89fe82ab))) (q (q (w 0x173444a40bd93a6 0x25b429380bd105e 0x554419805d0b4a 0x7840f380df1486) (w 0xbd416a8fc1026e 0xa5c61982a1194a 0x253202ec29d014a 0x176150805d02aa)) (q (w 0x290c4a78e3f1299 0x7840f3805d1062 0x29465282f505aa 0x17664787790542) (w 0x172c052c6370ea9 0x2f409b8934817b 0x124414b829f1a2e 0x2f614e86230c4e)))) (q (q (q (w 0x282c2e0847f15a9 0xc2c1838a6082ab 0x2f1205ec0bd035b 0x16040398e7d10da) (w 0x89c0f38211026e 0x130c75642cf9242 0xf442368d1706e6 0x55c1678077079a)) (q (w 0x16042a286370066 0x248411381e70422 0x338c6f3829f02fe 0x2f40d6829d194a) (w 0xa5c68a40bd8f1e 0x1de409b829d1e32 0x25344318a1c835b 0x298414c80bd0f1e))) (q (q (w 0x2f45098779035a 0x1743be42cf8ef2 0xa440de8b1280bb 0x58465e82110302) (w 0x2cbc3d14553844e 0x217c3b084970f4e 0x2ea4440897f08b6 0x6f414f85531a82)) (q (w 0x32f4108818103ce 0x58405e878f129a 0x3704455445b844e 0x2f44a680650c0b) (w 0x6b4167805d08b6 0x247c78c405d8ef2 0x1e3c74381ad826e 0x39f2167c0bd129a))))) (q (q (q (q (w 0x1c4c27183d50b4e 0x257429385fd10d2 0x1346f38077004a 0x5840c08cbd044e) (w 0x13e46e3882088b7 0x386c4138ef70b4e 0x6b422d84d3079a 0x6a40b08cbd1bce)) (q (w 0xa7c436820f037a 0x123a22dc181044e 0x13c1b9857d1be6 0xfd40198d49118e) (w 0x141c248846d00ee 0xd4c14e8f110a8a 0x14140de820f02fe 0x1e3c167845b044e))) (q (q (w 0xfd614f80bd129a 0x2534236c96d1d81 0x2d14213840c8a8b 0xcb4148815713a6) (w 0x13c247854503e2 0xa74004804d1a92 0x12440d6822702c2 0x11b2206c0bd053e)) (q (w 0x103403b817f19c6 0x21b40d68227053a 0xb3c22d83f5053e 0xa7605e894d0f1e) (w 0xfd605e894d1155 0x10367f583df1a39 0x11b632a82a107e9 0x134c3ce80b30265)))) (q (q (q (w 0x132e4a684ca8a8b 0x32f410881e71a81 0x89c0b0829d1cfa 0xa7c265886d09c6) (w 0x1741fa88e5129a 0xa8405e81ad03ee 0x11b414f81ad0a8a 0x6b615081f700ba)) (q (w 0x154c0f38d411751 0x6b40328cbd0422 0xb3c22d829f10da 0x2f43c7805d129a) (w 0x89c0b081f70542 0x2f6312883280bb 0x25aa02ec05d0f09 0xc945cc41ad8616))) (q (q (w 0x3f4c1858a2b0b02 0xdec55f429d929a 0x125c79e42cf9056 0x174530432587fe) (w 0x253c730405d852e 0xfd602e87790542 0x253411881ad0539 0x1de43c28a4314c2)) (q (w 0x6b61fa82a100ba 0xa767aa84f11ecd 0x20020d6c2970359 0x164c7f982210ada) (w 0x2ad21fac5410b32 0x204c42587bd00de 0x1e6457087b088b7 0x1ae432a88a50ff6)))))) (q (q (q (q (q (w 0x3cbc3bc88811156 0x381c559446d8a82 0x154e0cd8c9c8997 0x319c0028c3518f5) (w 0x8dc09745938302 0xfda11bc8ab0caa 0x177c5e343f78caa 0x19de06f811c8ca7)) (q (w 0x1e42381c5eb1e3d 0x18b43c747558ee6 0x3c2c3bb47738f22 0x1e1242fc1331b76) (w 0x21b63c788638c6e 0x6b244ac62d102d 0x8c55e48c59f46 0x3b3c0f18d66926b))) (q (q (w 0x257674986b8929b 0x202409881d70ce1 0x257418f87b10ff6 0x38f43fd41d78a82) (w 0x257640087ff100a 0x32424b5c16118ed 0x25ac2c4497f9c86 0x113c26f4a1396a6)) (q (w 0x1774111852e9457 0x3440ed8273083e 0x30ba111c31f0646 0x31343bc4a438442) (w 0x2ad614189f894ef 0x17020d6c1ad0a81 0x6342a04abd8bbe 0xa7614e8540831b)))) (q (q (q (w 0x374a570c63316d5 0x2bb42a04b138c7a 0x2ac63188ab0965f 0x2ba07ac1ad01e9) (w 0x1c4f440af9eea 0x23ce25088f2835b 0xe8a4f4c62d1ec5 0x1b447d343a38c76)) (q (w 0x2b666f80ac968b 0x32aa48ac62d1229 0x5844ab4b5380a6 0x2dae0f48fac92af) (w 0x59a2c3ca130b0d 0x18bc6b141678282 0x18f631e831e8c5f 0x362a290c22d0a41))) (q (q (w 0x18fc5d645c78b8e 0x182e31a860a8c7f 0x2d62288c6390a21 0x150419046398c72) (w 0x4cc33786b90636 0x2d660e382109427 0x6523a6c6350e99 0x18ec56e41958c66)) (q (w 0xfae1f5859a8c67 0x2e8a000c0f10001 0x110a2cdc69f0076 0x1d46f44add8676) (w 0x2be657c843e9733 0xb5c4e584870b89 0x113c052448785f2 0x4060808f22814b))))) (q (q (q (q (w 0x37325d4cb5b0c49 0x85c7054bad83f6 0x218c02e8eee9833 0x218e267805d8f1e) (w 0x1dda286c50d1ab9 0x3e1c33e4c3382a2 0x30ca62cc7750eee 0x1e0a619c1371822)) (q (w 0x5440a9886318b2 0x31d63b98c5980ba 0x1940378ed90ef1 0x323e431878298ef) (w 0x28ec4a5849f0dd5 0xcf43c48671128a 0x2cc7d5895b07f6 0x18d409b88c508ae))) (q (q (w 0x135c3ba8673121e 0x1740a98c8f1866 0x1bae02e81510eee 0x13bc14b8b671fbd) (w 0xf041ba8f5709d2 0x252e63a805d118a 0x15cc19484e90c4d 0x1741ea8f57035e)) (q (w 0x260c373432998ea 0x1740a881371296 0x2ab40d743298652 0x1bac19487828dcf) (w 0x3764511432990c6 0xca6194878e8dd7 0x17419488ad1865 0x2ba2194c8630f06)))) (q (q (q (w 0xc1c5de494b81ca 0x84c0c08fd492b7 0x8bc4b7829702c6 0x1bc3bc8c591eae) (w 0x231463a832900ca 0x89c4dd832c8653 0x31043bc8ca512df 0x19419488c50772)) (q (w 0x1fd431687f69307 0x210c75189929447 0x1e0c1ba837b12f6 0x149c3b988e90782) (w 0xa7c5d283d51b86 0x23144ac8231065a 0x3294194898310c6 0xdec2b28842977b))) (q (q (w 0xffc23e864306ea 0x20944f4879c8c87 0x21a43c687910c86 0x296c3b689450366) (w 0xb6416a80df047e 0x7b414f8c5b1e62 0xbd47e0832d1b0e 0xa5c5de8863118a)) (q (w 0x190e14b8a610652 0x1df445580f11c11 0x1dd479b80b30f06 0x190c5de8983053e) (w 0x143410348c590c6 0x11f2000c1b10002 0x1ebc07281350876 0xdec1e2837b0002)))))))) (q (q (q (q (q (q (q (w 0x1f0431a87bc8003 0x36b414f8e8e8a1b 0x3d5c3be88ab0caa 0x190c5de898310c6) (w 0xc3439a899c853f 0xa5c46283290f22 0x1fd202ec05d053e 0x1e1214bc7f10c6a)) (q (w 0xa8402e429f8c76 0xa860e08bfc80bb 0x20a441789691825 0x190e1ff87248653) (w 0x1b94417c6eb0f01 0x3fb44b148639156 0x20ba462c5850366 0x260e372882f9882))) (q (q (w 0x1ae418f80d91d5d 0x133c3bc80f51102 0x101c2e28291041e 0x1742a089730a0e) (w 0x39c40f182a705ba 0x7c40f485a50c02 0x1b94621878081b3 0xf5469287871a8e)) (q (w 0x169c19b833507e2 0x39c40f881e900ba 0x169c0f18565078e 0x1c3207ac1f103d2) (w 0x125c3ce440788a2 0x138c2708451148a 0x2fc407a877889c3 0x15942d380d90792)))) (q (q (q (w 0x3660f881e303d2 0x3f2207ac6551a8d 0x2fd40b1499d936e 0x26764ce8cba93d3) (w 0x33840b1853717f1 0x269c6ee89d2948b 0x3ad40de80ad1902 0x29862818a4502c6)) (q (w 0x169c5decd3d0ac9 0x15dc0de88c90452 0xb8c56f88b89827 0x16362c68aa495bf) (w 0x30ce4db8d9b0421 0x31665fe89b505b1 0x49263acb091e65 0x4160848105008a))) (q (q (w 0x247a647cef9023d 0xc0c5db4c9d829a 0x2fe40d08c0a994b 0xc046ba86269957) (w 0x202c07887e699ab 0x34560788d5a99bf 0x208441f81730fe1 0x35060de89a69a3b)) (q (w 0x1f5c3cf8a850fd5 0x6f422e4d499036 0x15826adc1631aab 0x4c21dac3b50756) (w 0x2ff2682cdad1a0a 0x12c0844c339866 0x26a40dd82149ac7 0x31046c5c7791aeb))))) (q (q (q (q (w 0x2403b4d8d80ca 0x36b60538d99800e 0x370650182f51f81 0x8526e1c0e50f59) (w 0x19462087790372 0x346e68d88269b8f 0x33ec1bd81290781 0x377603381909ba7)) (q (w 0x17e26f0c8ad1a09 0x253c416883110b6 0x37ce0328aea9bd3 0x1f443cc8c091775) (w 0x206c167880c9c13 0x20941bd8eaa859f 0x22ac14e8637157e 0xb3c2c781310caa))) (q (q (w 0x1e7c7bf8bba853b 0x2122167c80d0fae 0x2afe40b88310c66 0xe4a705c15d1205) (w 0x7cc02285650756 0xbd47e082d4808b 0x4dc48f8ddc8757 0x38940f88a909bbb)) (q (w 0x15445e083c09c27 0x16a42ad87269783 0x220c6bf47278b4e 0x24fe0cf893e9107) (w 0x168e2d381a10b45 0x1f543ed81730f9d 0x1bc40941738fa6 0x390e0d285a89c7f)))) (q (q (q (w 0x4cc3bc80651f91 0x14146958e0c9cbb 0x1bc6f04d2b82ba 0x2f061bd8bc09c1b) (w 0x2e42730c22b1a55 0x2ba4536897101de 0x2e25c8c0b1150a 0x32e12b82f30196)) (q (w 0x47a67fc5e719fd 0xaa40c84105820a 0x158460e85689ceb 0x2c4658884f68ac3) (w 0x141c2dc823f1245 0x204a743c5ad09f2 0x3043ec497592ea 0x3a6e15788bc9d27))) (q (q (w 0x2a1e2f18a870acd 0xefe1df839b0969 0x10f46258cb11d25 0x3e2c11d443d887e) (w 0x1ffc4018f130fa2 0x73c6c3423b900e 0x3a6c0c844b59eea 0xbe41818f2e9963)) (q (w 0x3aae0d485549d37 0x1e02756c6ff1a61 0x23ae3bd878711d6 0x1dfa757c8db0ff5) (w 0x1e342a08e511dba 0x3b063bd877d01e2 0x2e7444b4eaf9d5e 0x201a5cec15d06d6)))))) (q (q (q (q (q (w 0x2b6440187ff1afe 0x3b2e2a088810ea6 0x343a4c1c9831a8d 0x1e32687c4bd0972) (w 0x3b3e0f481ed195e 0x307e0f481ed183d 0x1c043a28c270ef5 0x2f463c183ff17a2)) (q (w 0x2dc1238743184d 0x2f443c987b50f5a 0x124415986070b96 0x307c60184ad0982) (w 0x3e0c3ea474380ba 0x1bce379844297a3 0xc723a1c7431d9d 0x1dfc170821714be))) (q (q (w 0x91c2c24ed98a82 0x3b643da87ad07fe 0x172c60184ad0982 0x3b662a08c1f0c0e) (w 0x1ec43c98f2915b1 0x150460184c1042e 0x3a1276eced9054e 0x51456c4e858922)) (q (w 0x3b74742879d0ff6 0x1d0c2a08ed9054e 0x300c2568ecf042e 0x300c2568782828b) (w 0x392c4c887e48e87 0x1c0436087450646 0x3a3c07284790e0e 0x78410b874307fe)))) (q (q (q (w 0x181c2e584c10922 0x150415381e91806 0x3e52380cc1f00ba 0x1ed416c82d507fe) (w 0x12440f087010f5e 0x181c2e584ad0982 0x1c060f48c03183e 0x5143808b6b0ef9)) (q (w 0xdec1e041459d9e 0xd0427d8a7a8e03 0x24060a989008e87 0x2e24c8c28101b9) (w 0x2d6c3144c039ace 0x39407887af132a 0xb52314c19f01be 0x3c8260fc2d91d7a))) (q (q (w 0x13c2d542938526 0x3ce410b8714809f 0xb5a38ac77f0982 0x3744c8827b022a) (w 0x3b0446b82b8822b 0x248c68f89c484f7 0x233c0de827b054e 0x8440cd816303ce)) (q (w 0x22c06a87330426 0x12e414084c10152 0x310407a8d048153 0x130479c84cf09a2) (w 0x84471180a881ab 0x130414080d50ef2 0x1ae451e877e8153 0x3740558a330cde))))) (q (q (q (q (w 0x13a425c82930152 0x3ce4399854109ca 0x30f2054c7150982 0x169c2d4858112ae) (w 0x3ce42a08323139a 0x139c3bf8a5f0ef2 0x154a06ac4c10a82 0x71457f81151abe)) (q (w 0x84c108819b0372 0x133c38a80a901aa 0x130427284e90972 0x19479c8fee8153) (w 0x2a46cc8f2d0156 0x12e427484e509a2 0x38a423d40a98982 0x3d43b38a1e81eb))) (q (q (w 0x1ddc170860500da 0x1ccc07885410922 0x1df47d183550982 0x3ce207ac77f11fa) (w 0x2e0c06a41158982 0x58c1808da5181a 0x23f4018802f0016 0x716054811501ea)) (q (w 0x343406a8fb119cd 0x220435c8323042e 0x71417e8c0d0506 0x45407a85410016) (w 0x2a447e802f0062 0xbf413b80b8838b 0x3bac6b980d484f7 0xbc15389371b0e)))) (q (q (q (w 0x23f401881630602 0xbe054811501ea 0xbc4b589490571 0x2413d8163037e) (w 0x139426084cf038a 0xdc4018811501ea 0xbe3bf80a911fa 0x37c6d58dc102c5)) (q (w 0x356481802e8153 0x1dec0608f571b4d 0x25643bc82b31882 0xabc05480d51242) (w 0x13a426084cf09a2 0xbe017805d0552 0xc2c196814513f1 0x4ba054c05d02c2))) (q (q (w 0x11e438386791d1e 0xbc02e8dbd0922 0xcf43b340d58982 0x294c4a2834308f6) (w 0x1e9c53a84570ce2 0xffc76188150fbe 0xbc02e849101aa 0x3d6a07ac4d10982)) (q (w 0x124407a884d0c86 0xbc31482ab00ba 0x45626084e913da 0x1ea43fa81391e79) (w 0xfe406a41bf8f82 0x130431481150b8a 0x13a4141827713da 0x353c4888faa81ab))))))) (q (q (q (q (q (q (w 0x4562e2848707f2 0x3f647a9822f12ad 0x2f443f482d701be 0x1e7409c81151046) (w 0x3543da87d5104a 0xc1c15582770506 0xbc02e8dbd13da 0x35626784c109d2)) (q (w 0x3e04411823f0229 0x18744fb87e917a2 0xac409c89f9104a 0x1ed43ea81630f3a) (w 0x1f3a0e2c05d1b7a 0x1ab43288f59153e 0x4543388673047e 0x36f43ba805d1a9e))) (q (q (w 0x27dc3c78e8f00ba 0xac44fc82dd0c3a 0x3540e2805d02c6 0x13a4272802f0152) (w 0x133c26084b9097a 0x21341ff81be822b 0x27e44fb8db901ea 0x1746de84910562)) (q (w 0xbc05480d5038a 0x12e425e84e909ca 0x58c08a84cf0982 0x139427480a901aa) (w 0x15047cd40a9805e 0x130401780a91e5e 0x252c3df40d5899e 0x456392812e81eb)))) (q (q (q (w 0x58c5108b4d0f75 0x45406f80e50f66 0x134406a80f507fe 0x2a479785410922) (w 0x287a07ac4c1005e 0x1e9c3c983ff01ca 0x130424880f50166 0x3d60548541005e)) (q (w 0x320c18081b9183d 0x6fe57480df1b56 0x1e740598c470f8a 0x134407a880b02c6) (w 0xbc0548f2f0a82 0x1eea07ac4cf0982 0xffc3bc8a211f92 0x1ecc3c987bf11ee))) (q (q (w 0x25c4574806501ca 0x3cbc24884d101aa 0x195439984c1005e 0x35605485411156) (w 0xb340e385a91755 0x83c68281a5054a 0x2bac0ba8065052a 0x27220e2c19f02ba)) (q (w 0x1de4445806f1822 0x3540558dbd038a 0x139c26888ab0caa 0xbc0548f2f0a82) (w 0x3d439984cf0982 0x2d1402281f481ab 0x13442bd8b4d0382 0x1de2022c301099e))))) (q (q (q (q (w 0x3cbc2a08c47037e 0x171c12e8dbd1f46 0x2a406a83010982 0x252207ac4cf005e) (w 0x3d428282bd0a72 0x58c02288fd09ca 0x11606a802f0152 0x3d63bc8c411bc1)) (q (w 0x1b043cc876f0f25 0x2ba433e80b31b76 0x2a40dfcf2f0a82 0x13040228dab005e) (w 0x28ec3d14045899e 0x2cc382879d0f26 0x36ac7d18ae91156 0x8b407a427b899e))) (q (q (w 0x124413d40f592fe 0xbc0548f2f0a82 0x177c507427b8982 0x102c04889fe8527) (w 0x234a15ccde502fa 0x19f4360831f0226 0x18241d982dd15d2 0x1304797854109ae)) (q (w 0x2a40178dbd02ba 0x9ec56a85050572 0x35402284cf0972 0x8fc1388e08857b) (w 0x8b43bc8d691882 0x168c4bf861f042e 0x2b5428282b9057a 0x12f425c84cf09a2)))) (q (q (q (w 0x2a4797854109ce 0x9ec0ae84c1005e 0x2ba2138c0d5008a 0x3cbc2a08dbd1736) (w 0x300c0ba8294857b 0x187415e825d096a 0x1304267827b04e2 0x1140ae80a9005e)) (q (w 0x140c0d6427181aa 0x18745888c030172 0x130426784d10c32 0x24fc27284e909ce) (w 0x6b6138804501aa 0x6b46f282b905d9 0x35425c84cf127e 0x25da0d6c271008a))) (q (q (w 0x2ce4205855b18e2 0x133c56a85c50c46 0xc4c13880d50972 0x1140ae84c1035a) (w 0xd4c1b9427b8152 0x68c0cf81a519a6 0x1de20bac175052a 0x140c47e81751c1a)) (q (w 0x6b413d86191622 0x150427484cf09a2 0x130401780a91e5e 0x9c47d184e501aa) (w 0x3520bac4e7008a 0x34120d6c2711672 0x38343bc88ad1be6 0x1504267817504ba)))))) (q (q (q (q (q (w 0x130401780a91e5e 0x5d60228fa301aa 0x3cbc2a084cf1f35 0x2a40178dbd0982) (w 0xcf4111427b82ea 0x244c2fe834118d6 0x1afc2a0845713c6 0x3ec453b42238eb2)) (q (w 0x88c40388490573 0x1e92111c6bf0a82 0xae62a087990572 0x88e09786630445) (w 0x159215ec8f71cb9 0x3f240e3861f009e 0x313411d404f97da 0x37c763804f0ef2))) (q (q (w 0x182435f82b90446 0x37c02787788447 0x88c32a812f113e 0x5d46de827b035a) (w 0xa4c13888d51f46 0x134406a85ad008a 0x3cbc27284e7099e 0x116260802f0152)) (q (w 0x1f7c4118b910f4d 0x1de47318bec809f 0x3cbc2a08fa3188e 0x11417e84c10152) (w 0x23f206ac02f1b7a 0x134467b85e716a2 0x5d602284e7099e 0x6a40e381650431)))) (q (q (q (w 0x94460182d5052a 0x1304267817501aa 0x11417e80a90a82 0x5d606f899481ab) (w 0x3cbc6de854115d2 0x2cc7be879c835b 0x368406f8ae90f1a 0x124426781ad04a2)) (q (w 0xbc0548f2f0a82 0x35a20d6c0450982 0x6b42f382571996 0x1140b082fd01aa) (w 0x133c6d581be808b 0x2a401784c101ab 0x2bac645402f808a 0x1f3c032892d0ef2))) (q (q (w 0x1ebc09d8ab91822 0x22ac32a87e50fd2 0xb2419040458a82 0x1b0409d82e11d02) (w 0x1eb2054c67d0cae 0x58c61381ad8546 0x1f420dfc7b50f7e 0x58c61382198546)) (q (w 0x6fc05487fb100a 0x6fe2a0876d0e8a 0x58a10cc21902c5 0x30410c813b035a) (w 0x1de40378d05026a 0x22ac32a8dab037e 0x18942e580450a82 0x1344267802f01aa))))) (q (q (q (q (w 0x195479c8d4e835b 0x4ec7208778837f 0xa6471987ad0152 0x19546d581bf0182) (w 0x6fe2a084cf1156 0x35402281ad0efe 0x1167d184d1099e 0x4ec3bc806f1d01)) (q (w 0xffc68a40a98152 0x2a43da87bf0f76 0x1fba0d6c8ab0e0a 0x6b43f487f31e12) (w 0x3e8c455870512ce 0x134431380450af6 0x133c6d58541005e 0x25ec0df8312808b))) (q (q (w 0x1efc1ff847d06ea 0x1c140d680a90f6a 0x11406a877d1156 0x1162678dab0a82) (w 0x1df40228fc50f65 0x1504268867d0d82 0x15045678966808b 0x116022877e8153)) (q (w 0x29ea0d6c6551f5d 0x6b445541bf8682 0x275c63b8b6706ea 0x15041fc87cd0626) (w 0x20740df88248433 0x341423e8f3e8447 0xdd445586550e0a 0xc4c4eb8c7716ce)))) (q (q (q (w 0x1504017821904fe 0x3e8c02284cf1b56 0x8ee79c8d048433 0x194138c8ab0caa) (w 0xae62a0827b9376 0x30bc00082211001 0x8141038f3f0182 0x195c3988d05026a)) (q (w 0x195437287050d2e 0x1504455867d0c56 0x1de4164c06f1b56 0x16b46a581650572) (w 0x43ed42b982ba 0x3cfc05580c1052a 0x1cc40b28d05026a 0x1b9438286970cae))) (q (q (w 0x19f431582c90caa 0x36ac2a0806f1156 0x413d87788003 0x2e3c70982b90b76) (w 0x16b42a0802f0626 0x86402284cf1f46 0x4d409d824e8003 0x9fc000424f9a0a)) (q (w 0x1940378d448003 0x22ac32a823b04f7 0x2c5c18989d703c6 0x133c10c80010a0a) (w 0x67d180450a82 0x8662a084cf04e1 0x8ee06082a30ef5 0x133c6d5854115d2))))))))) (q (q (q (q (q (q (q (q (w 0x9ea138c0d51e72 0x9c40b18c1d03da 0x189c31285e70432 0x1140178fa30002) (w 0x179479c80f48003 0xc4c31386250afe 0xbc268815f02ba 0x402284cf0a82)) (q (w 0x86672f8ae881eb 0x16040b185e7170d 0x3d40008045005e 0x1c844eb8e1c81eb) (w 0x407a86270e7a 0x1b9a000c02f008a 0x15cc4dc872113f6 0x27ec2d14045805e))) (q (q (w 0x174480898081eb 0x27047a84271805e 0x1de415ccf53052e 0x3832164cce915d2) (w 0x7410987791eae 0x269419c837306a6 0x3e8c39782c90af2 0x6946a785a90ce2)) (q (w 0x13bc27681a30336 0xabc1968dbd026e 0x1742f28dab09a2 0x9c40b186270ad6) (w 0x44ad84cf0bbe 0x9c40b1819f005e 0x42ef802f12b6 0x1df45428782803b)))) (q (q (q (w 0xb263bd8f570eea 0x734176c17917ed 0x17416441cd8a06 0x3d41578e8f0593) (w 0x74185861b02c6 0x256c26785df0bca 0x3da200ec02f0002 0xf542cb80f58676)) (q (w 0xc1e1198b030a6e 0x1b8c1838aed0571 0x369c33886750e5e 0x1bc0b98d050182) (w 0x142c2818e610ef2 0x16b42678dab09a2 0xa4a0b9c05d0356 0xabc16442b993b6))) (q (q (w 0x141402285790572 0x15ac02e81ab02e6 0x745c781630c42 0xbc000895b099e) (w 0x2e3c4998e8e808b 0xbc000895b003a 0x15c200ecfa3008a 0x1f82022c6730ca2)) (q (w 0x17402287d51b12 0x148a0b9c673121e 0x373419d853702ca 0x213422b8fcf1072) (w 0x243c0b988230fbe 0x4e474586730ca2 0xef409a42c980ba 0x5cc7dd81df08fa))))) (q (q (q (q (w 0x1efc3e087ad07fe 0x77e02e82c90f6a 0x114164ce8f1a9d 0x13440ef87950f4e) (w 0x36f4267801d1b56 0x13c41578fa300ba 0xef47b841df8002 0xffc09c887514a6)) (q (w 0x1fcc3d78a070f9e 0x13c40ef87970fd2 0x133c00e8dab00ba 0x77e00082af1f46) (w 0x4e457282b1052d 0x133c6d587970f5e 0xa5e0ef8001055e 0x14343d6824714dd))) (q (q (w 0x133c1588173176a 0x5ce02e82af1b7a 0x3cec6a7810d1ca1 0xffc0228fbb0c6a) (w 0x1e4c3d287950f52 0x1e3415881730f3a 0xabc6de81df052e 0x133c6d5800100ba)) (q (w 0xf5427b410d803a 0x38f45868d1482e7 0x24040b141df87fe 0x434000802f0552) (w 0x1e740228e8a852f 0x36f426781df0f6a 0xa5c7d1800100ba 0x1bfc68a41df848e)))) (q (q (q (w 0x258c40e87b91726 0x1b451a43078f42 0x3dc424f845500d2 0xdec50c89131582) (w 0x1e9c41187bf1d86 0x133c6d5834103be 0x402e8dbd003a 0x208a0efc2971f46)) (q (w 0xb2c6e4824706f6 0x19c433a86ad0dc6 0x1de403781b1026a 0x1494002833b1352) (w 0x77c1838df918ce 0x36f42678dab09a2 0xa5c7d1800100ba 0x20d20efc01d0a12))) (q (q (w 0x243c1ad84430682 0x2e4c12383ff0ce6 0x1e8c42087bb103e 0x36f42678dab03be) (w 0xa5c7d1800100ba 0x3ee20efc01d0a12 0x1e543ea87ad1d5a 0x402e84d103be)) (q (w 0xa5c00e84cf1b56 0x344c5b38f8c83bf 0x243c23e843f06ea 0xffc3388673128a) (w 0x1f7c3ea87ad1a62 0x1cec61342cb8f2a 0xc1e0d986ad137e 0x17ac45586351099)))))) (q (q (q (q (q (w 0x15cc2bd884702c6 0xc1c5d086270c4a 0x208a189c6710caa 0x77c16583130ae2) (w 0x43400e8dab005e 0x36f416486730ca2 0x133c000829700ba 0x58c5b387ee83bf)) (q (w 0x3dc47c2837506f6 0x4e46c483ff0fea 0x1fa43f987af0f9e 0x19cc48781df0f2e) (w 0x133c00e802f0592 0x402e8dbd021a 0x2f6a0efc2971f46 0x1e5c3d787cf0272))) (q (q (w 0x1746de84cf1b56 0x77c0b282970002 0xc1c350828e8627 0x36ac017878d048e) (w 0x1746de801d099e 0x77c0b282970002 0x246c74543218626 0xc843da879d1046)) (q (w 0xa5c6de801d099e 0x77c0b2800100ba 0x1bfc7dc41df8626 0x1e543d682cb1d16) (w 0xa5c6de831303be 0x1746d5801d021a 0xbc26784d10002 0x7602e8d468003)))) (q (q (q (w 0x195426784d11f72 0x27d2086c671128a 0x15040efc30d02a2 0xbc0868b7f1156) (w 0x1f52086c6550002 0x195408680f1003a 0x133c5a5401d899e 0xa5e02e877a821b)) (q (w 0x7408683850efe 0x13f45ba401d8eea 0x1894186877e8597 0x17418689f88627) (w 0xc4c2ef877f0643 0x4341c28a15026e 0xbc000801d19fe 0x43645586550eea))) (q (q (w 0xc340a88e250641 0x432189c02f19fe 0x400e83130a82 0x1e8c4f18842803b) (w 0x1e744f18824821b 0x1de408689c10643 0x21a4146816519c6 0x1db42b5872f0d52)) (q (w 0x3e8c3138fcb0cfa 0x384c5bf83110b96 0x387c01784cf171e 0x41898541003a) (w 0x1b45948a3486e3 0x33ec1b0843500d2 0x34542fc88a9026a 0x1e6c3ce87a901e2))))) (q (q (q (q (w 0x21a445586e50caa 0x4fc5c844358eda 0x278c4038825102e 0x3f2c4a2810d086a) (w 0x29b4120876d10d2 0xcc2086c5411c3e 0x14dc3a589e7072e 0xd6420c85230bba)) (q (w 0xfe4221843f0676 0x172c0d585c50a0a 0x8fc1208165021a 0xa1c3048a6d051a) (w 0x1be433e86a90b5a 0x43670f85411156 0x1414220853b01e9 0x177c50781ab088a))) (q (q (w 0xa1c45586f9021a 0xae207ac5411c3e 0x4360178a910af2 0xae67e188a91075) (w 0x15044038dd50f51 0x35346bf87a48663 0x21a415c833108ae 0x150433e876d0d82)) (q (w 0x172c31381cd05ba 0x17fc55585791f46 0x58c0868e1f09a2 0x4189802f19fe) (w 0xcc622b88a88573 0xcc43d288830f41 0x1ea409f8ed08663 0xcc421ac807104a)))) (q (q (q (w 0x292a198c541099e 0x10d224fc5730e42 0x4fc31c44358a82 0x200c3a687fe8973) (w 0x29ea25cc4570972 0x1e843b683410eae 0x6ac27c84b90f4a 0x3e8c2a083310b96)) (q (w 0x43421a82b9093e 0x58c14384d101ea 0xc4c0178cff06e2 0x133c00e8e1f0002) (w 0x3e943b28ee08663 0x5940bc819d0ef2 0x301c0e681ab134a 0x127c7d183310a06))) (q (q (w 0x58c07a810d0572 0x134467f831306e2 0xa1c000802f099e 0x13a07ac01d1c3e) (w 0x1e9c40a8805027e 0xa1c53682470482 0x387c26784d10a82 0x1892027c0f5003a)) (q (w 0x13c1868151156a 0x741438001005e 0x3d639a8aec803b 0x1df400e8001009e) (w 0x7439a8902803b 0x24611404f8002 0xcdc0518105024a 0xbc691410d8be2))))))) (q (q (q (q (q (q (w 0x736000801d029e 0x1de415cc85311d5 0x289c2ad8c7104f6 0xf541d783390b12) (w 0x233466684f70b92 0x3e8c0e6809d01b6 0x67c0d2819b1922 0x53c268815d0546)) (q (w 0x189c0278001003a 0xc3601786250bca 0x148a198c8e90dd5 0xf541b58331123a) (w 0x13dc1b18c4110a6 0x283406d83390ef2 0x3e8c0908c01024a 0x13145bf81ed03e6))) (q (q (w 0xc340b18c1d16fa 0x1794027854109a2 0x740a78627021a 0xbc31284cf0002) (w 0x9ec676877881b7 0x8ec09a806500de 0x3c432a8bc30352 0x15043be87831156)) (q (w 0x13c00e84cf1f46 0x36c18882dd02c6 0x2d043ea40db8002 0xc3c05081cc821b) (w 0x286000801d02c2 0x28406d8b690039 0x9ec7d28dd8839b 0x142445586e5173a)))) (q (q (q (w 0x2dfc0a281e71f46 0x38941d781cd16fa 0x150426886270c4a 0xf542678783009e) (w 0x28406d846709ee 0x400e814f005e 0x7418881cc803b 0xa944c240018002)) (q (w 0x240448c86803b 0x13e16982a504ce 0xbc691813715d1 0x36f42a080010606) (w 0x3e405380df054a 0x189c00e804f05ae 0x2e3415a830301ea 0x2dc40b18a0f0bd2))) (q (q (w 0x25c200ec02f0002 0x66c2a0804f9efe 0x3cbc1528dbd1f46 0x45b88163056a) (w 0x3e8a00ec01d005e 0x18946de8e9b009e 0x2dc430182a50336 0x41588541005e)) (q (w 0x58c158801d08ce 0x76000802f16e2 0x2c02580c7135d 0x302c0d08523004a) (w 0x3f242838d9902f2 0x1e0a025c1c7133a 0x28611f878d1de6 0x1ec43fd8c091dad))))) (q (q (q (q (w 0x4dc16e8b13018f 0x17c427b862515e2 0xd44504833506c6 0x1ae4000802f09a2) (w 0x36e26785411102 0x3d60be81a50a45 0x51629388530b29 0x214c79c885d0efd)) (q (w 0xb74181817d8a82 0x141c5fe89b505b2 0x12c3bc80db01ea 0x40b1801d09a2) (w 0x28444940db899e 0x148a050c4cf0052 0x15942b580a1028a 0x3f2c0d985410726))) (q (q (w 0x2ff428384f902f6 0x28626784d1000a 0x2841998337158d 0x58c025877901b6) (w 0x220439c84d10002 0x28600e84cf0a82 0x37c6208f390261 0x351c32a89af01b7)) (q (w 0x1de40508fdb0606 0x401781630096 0x36a07ac4d1099e 0x12c3bc8d470caa) (w 0x133c26880010606 0x16e45898dbe81b7 0xb6c11f878d1e72 0x245fe84f901b6)))) (q (q (q (w 0x3f6c16e830301ea 0x1de47e581b30142 0x401781630096 0x150444086b909a2) (w 0x3f6a050c78b099e 0x28406dc05d05f2 0x1de2050c001005e 0x40b1804b1dca)) (q (w 0x19f434b80a10352 0x3d626884cf0a82 0x310438d8f570cf9 0x1de409b81531b7a) (w 0x3d402e82f91f82 0x13440b1804b0142 0x12e00e84cf0002 0x12c17e82830c49))) (q (q (w 0x207a025c001005e 0x1892050c2231b66 0xbb440e40f59b1e 0x3cfc5dc87430ef2) (w 0x208c3fd8825103e 0x1de20a2c8210a12 0x3043bd81c502fa 0x3ce42a088ab0caa)) (q (w 0xccc4f3417b8156 0x5f655089190be2 0x5f40bd8e7b025d 0x22ac32a802f1e72) (w 0x15043b68757028a 0x58c26884cf1f46 0x3d416e82fd0606 0xbc00e804b0002)))))) (q (q (q (q (q (w 0x272c17c8d8e81eb 0x4017804b01ea 0x32e415d404b803a 0x2e41178d990506) (w 0x17426784d11ad2 0x3f042778e428173 0xbc4f48bf50466 0x17461480b881eb)) (q (w 0x406d80f51206 0x189400e804b1366 0x15543c440b9805e 0x6a43c080db8f06) (w 0x15ac00084d105aa 0x2e42a0802f0c4e 0x1f1c42040f5899e 0x5162a087830aaa))) (q (q (w 0x5ee40587c71029 0x5140d482a31309 0x8fc4f48bf502f6 0x15ac00084d101ea) (w 0xbc31285cb0c4e 0x3d626780b90a82 0x4c4198813702e5 0x295406f877900de)) (q (w 0xb640b184b31e1e 0x14240008a41130a 0x22ac32a802f0c4a 0x12c26780b90a82) (w 0x15041904145803a 0x3a8c6be87a282e7 0x5120bdc8431082 0x5ec313856b1d56)))) (q (q (q (w 0x172c440875302e6 0x1be407a802f0c4a 0x133c05c85411156 0x3a243cd4145803a) (w 0x5cc0a28815102e 0x22ac3a986f901ea 0x172c05c85411102 0x133c01784d10c4a)) (q (w 0x3ce418f40b9803a 0x220435c82dd01eb 0x44c05441458a82 0x220435c82dd01ea) (w 0x1e0c26884cf0a82 0x182405c82f90606 0x385a05cc4cf0002 0x26e40b18507033e))) (q (q (w 0x12c4d980b915ee 0x7401784cf09a2 0xbe41818144803b 0x417c877f0002) (w 0x38cc6e181308097 0x2e6037889f0182 0x3d66088ba30f59 0x1bc3bc819b1979)) (q (w 0x3664516411380ca 0x28a465e8681047e 0x382c1898e8f0336 0x18942f3816309a2) (w 0xbc000801d0096 0x28a20a2c0c1099e 0x8fc15783131d1e 0x58c08981451ad2))))) (q (q (q (q (w 0x7402586250bce 0x3e8c060802f0002 0x51601781de8227 0x44e02e81130ef5) (w 0x5ee67a85bb1e4d 0x22bc0b68a7f0f0d 0x4dc02e877b0182 0x5ec0d4855b1f82)) (q (w 0x44c42787791882 0x189c268805d028a 0x12c31285e702c6 0x133c0178001003a) (w 0x97460188928227 0x1e2c1108c16828b 0x1de47d1854100de 0x1dfc2b981a9038e))) (q (q (w 0x402586270226 0x16ec62c417b805e 0x13440bd817d85aa 0x12c3128001099e) (w 0x3cd20bdc01d005e 0xdec7e58d47035a 0x242c71d41ad80de 0x1bc0d687d51c66)) (q (w 0x2a7c48b8134838b 0x7143ed806f0182 0x1dec0608da6838b 0x66410a80650a82) (w 0x3e8c0e2877918aa 0x37c16a823f099e 0x18942f3816305b2 0x44c0bd802f0096)))) (q (q (q (w 0x3e8a0e6c001003a 0x6a4313856b01b6 0x133c025817b039a 0x36e0898541005e) (w 0x5147b2819f19a5 0x36c12e8893096a 0x18942f3816302f6 0xbc267801d0096)) (q (w 0x9740ff401d8002 0xbc000801d19aa 0xc0466e86268097 0x36e00e802f0002) (w 0x38943bc82710389 0x3e8c61c84cf0b0e 0x335411f8b6f1ade 0xc043138e4f01be))) (q (q (w 0x36c000801d005e 0x6cc61d881c81b7 0x142432c8fcb0f92 0x36c02e825d0096) (w 0x393c0f681e701be 0x172c7d1823f0c4e 0x2dbc66a8c390602 0xbc000801d171e)) (q (w 0x38f441b4001899e 0x161200ec821107e 0xbe1ff8f7d1616 0x211c410842b107d) (w 0x15047f982211026 0x36e78d87f88097 0x361a089c13f0ee9 0x2e1a0a2c1ef03ca)))))))) (q (q (q (q (q (q (w 0x19bc4cc417b8506 0x16b423441c585c2 0x77e6f2878c839b 0xb5c16c82571f81) (w 0x7fe5af8e2483df 0x19a11dccb30fb5 0xd7c20e425788ba 0xc064608bd684e3)) (q (w 0x2fea0ffce1303fd 0xc36527830385e6 0x3852188c6e50e01 0x3a9c3bd41a7834e) (w 0x226a189cc410f0e 0x4dc5f284f707aa 0xc4a190c4670a4e 0xc8429c82a709a2))) (q (q (w 0x214c45e8f390a82 0x172c31743138f16 0x2fbc1b783388643 0xdbe02e877e86bf) (w 0x2b621b8c42101b9 0x231452d441d842e 0x10d671e87888843 0x22346ac44698f0e)) (q (w 0x59c3c2449f9156 0x1504259c7830eea 0x19c25944b580ba 0x134c268805d0a82) (w 0x6e464684b48967 0x134c259817f1cf2 0x6945c544b389a2 0x35f43d444b5852a)))) (q (q (q (w 0x4fc3d444b9904a 0x3f441c287a4897b 0x13b637c843e8983 0x331a286c29b02c5) (w 0x2c2450a4579800e 0x1a9c3c2457f8f56 0xdc621383708b03 0x2d52213c0050c89)) (q (w 0x285c70080950122 0x1cc5f9409184ba 0x8a41074587800a 0x37fa2c4c17f0372) (w 0x15dc43881c10db2 0x1b0445280c68bd3 0x14b2063c5410cfa 0x37b2296c6131686))) (q (q (w 0x352a2f5cc350306 0x18422f8c51f034a 0x1b342eb88a9082e 0x1d8435c831d05d6) (w 0x1ce42ca852b1102 0x259457744179102 0x1bc43608e468a57 0x3142bc45958df6)) (q (w 0x18265ab88de8bff 0x354a2b1ce9d0ac5 0x5ac52b4619815a 0x18760d888bb1146) (w 0x19fc0b5869309fd 0x86c10f864902b6 0x5ae0d88ddb0c3a 0xb2a10dc0b110c1))))) (q (q (q (q (w 0x192c512871d0ba6 0x380210fc37d06f6 0x2bec61e42cb84a6 0x85c13d45d393da) (w 0x37f230ecaa90e02 0x71c30c461f97ce 0x188626780668c33 0x11f2312c6a31205)) (q (w 0x1c140758ae90102 0x85c50940819156 0x9c01088a08c53 0x129e1ef84a68c5f) (w 0x3362321c1c71481 0x67412646459e9a 0x2ec495424d82ba 0x2ca47df44018802))) (q (q (w 0x35b232bc0130c93 0x198e2908edf0a6e 0x19d610883cf0ad1 0x248a331c22d0cc5) (w 0x327446f467f84ee 0x1a4e1758aee8d03 0xb74322c645035d 0x2bbc1608a6c8d43)) (q (w 0xc6e18d854115d2 0xc52351c0f10269 0x166c09746a79ce2 0x93612685a88b37) (w 0x108e21684230b89 0x10b60ff8d0f1291 0x1412366c4fb1e91 0x177c5c68efd173e)))) (q (q (q (w 0x10b6155805d085a 0x24c236ccc690f19 0xb92373c493092a 0x9140b542e58362) (w 0x1a5c39882470482 0x5ae33e862b05ca 0x18ec3d484f10f49 0x18c43d582418c6e)) (q (w 0x1bc6484878c85cb 0xa7237fcd8f0765 0xf541f4815701fa 0x6942d285a91922) (w 0x121c14185e50576 0x2bb4196813700ba 0xb4c06f806516ae 0xa7617c8d8318aa))) (q (q (w 0x21a44a789e30f1d 0xecc2e580010ce6 0x2d5c5768d83053a 0xbe41968137025a) (w 0x1746de806501be 0x1ea431a8da6825b 0x37c14e812d0f4a 0x1746de8b5715da)) (q (w 0x2eec3bd412d80ca 0xcb409b823f0dc2 0x4b449c805d05f2 0x179c243412d80ca) (w 0x154c0cd82d302c6 0xa740968212853b 0x240c17c8b5718aa 0x179c65a412d96ae)))))) (q (q (q (q (w 0x8ac11381630606 0x4b617c812d045e 0x8bc1158cb702c5 0xc0e22b878e853b) (w 0x6940cd8e390b51 0x265467c817a8aa7 0x240c196855302c6 0x2c640e386ff05f2)) (q (w 0x4b414e805d05d2 0x13522a9c4d105f2 0x44ca817b0906 0x366407e8ca082f7) (w 0x66c10984d502ae 0x154c000817b02c6 0x17414e832d1206 0x25aa07ec12d05f2))) (q (q (w 0x17409680fd0372 0x204c36e859681fb 0x137431d870f12ea 0x18ec444412d828e) (w 0x204a096c12d1ad6 0x18ec3ee8f6f1ee6 0x4b420681470482 0x12bc25b8b33059e)) (q (w 0x3f402e87790922 0x1e2a096c50909aa 0x1e342108147853e 0x1f7431d87d682f7) (w 0x1b54269817a853b 0x7042848a9b025a 0x2b8c7e081370b96 0x316c15988cf0c02)))) (q (q (w 0x24e411f816103ce 0x25ac6508007030e 0x57407e805d05f2 0x5ee172879e825b) (w 0xcec0b285231edd 0x18ec2288a5317b6 0x30da120c05d0482 0x9045ed81650a3e)) (q (w 0x1746de8ae9053a 0x2a6c09680df0ef2 0x4dc0e0850901fa 0xacc46786011f82) (w 0x25ac0b081e718b6 0x96c2f900ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072801),(1,17531416866987303042629638),(7,53174921293828390166853861944705859594),(9,123624987840968476690931730),(12,103375185313602399072010312),(14,916148173254470455440685531186),(15,109962438434953),(23,56826413180695670279602267),(33,2332739577330310856690096788619310),(34,1292596318933803030),(37,41875590804630882761850768610023579695),(38,96768768655499),(39,56523923642518361545637910),(43,9298280512273448853643),(46,1581239),(51,15033811097),(53,990912328102002771),(56,2877899250978160459782),(60,13825851535),(61,12215058583),(62,10552798666438186573843),(64,576510785048805395),(72,1094498968896233655),(80,7261716727097430491967127309467727),(82,544999333096554528),(84,73148646144809542489735194),(86,1058470169796796589),(87,8965964399369407094918),(92,86446239702603022746378272),(94,9003020035245688717408),(99,623994323392716799523829440544),(100,13577366650333038239821),(101,73753441096003036688851100),(106,1013415481758154904),(108,75264524660117217234837677),(109,927847086555775009),(112,1842129479905026062),(115,8965694149300729634845),(121,1824007880823758854),(122,10552357351062059089934),(126,139101174456495),(127,1008919578779279507),(128,986391134678147211),(130,544759510679549847462585991314),(131,3383607),(134,981886985562406939),(137,10201079841),(138,3394610782210772647958),(140,138554573062273),(150,9335142495565112631469),(162,1094477526070567053),(163,16107962497),(164,563003285641371677),(165,123158188458017),(170,134156727894237),(173,222104838832168),(179,70375254482969),(181,38690238422652146703327279),(185,113648177610725984444514394),(186,12550840347),(189,1008912429604675608),(190,606664070164329536047505957034),(196,5111773884190569820362239156502682),(197,9187564044322335940742),(198,1121528813467213953),(200,15033630753),(201,891425031574052344718489616454),(202,563009333223759931),(211,15637487750),(213,9003105606937009897652),(214,7084031659497677512730),(215,1139543212648169648),(217,3416435),(219,1121509569194475546),(223,13208413754460270772303),(226,10589007594799673638941),(230,9298280541962477576307),(235,41875611032558429487893728407264116750),(239,1098993770350174322),(247,8965986917917568270490),(252,4612095881731566329888),(253,3288653839),(255,1139547611231650008),(256,91281500304216125042147366),(257,1121528813466951794),(262,1072108970798216939640405098518),(268,100064148324378),(269,10551947470167238508569),(270,102816485294234),(271,174245343383684304297806255406904695209990),(273,886440030015632504590749614159),(274,62266542601580736218923030),(283,837755301188075542),(284,131954281685166),(285,8634112154473641828406),(294,72846414644858892733243561),(295,708167595791415050850724429838),(298,846779546430816403),(299,69521499588938100039286937),(308,8929061901822569136274),(310,13208337187768711716887),(312,230281330858954635311359008774),(317,96768432398351),(329,1139547611231617193),(331,1581110),(334,1080987068086100022),(336,71032730812578761746522250),(348,594280739692533722686842855438),(350,708172733762983312043567947798),(353,93693927983656080322551830),(356,10552519497145681903638),(357,8966135553197677650066),(367,4722848401019082498074),(371,213858971246598),(372,76473745659151227903459503),(373,1842040971433844776),(374,74962256293718161978941609),(384,73450914353572713774268550),(385,16643727385),(386,106115557032093),(387,1032518465439183130982259023898),(390,9187573029532230582442),(392,15827788350436072349710),(393,75264487757610323271868449),(397,292766415063351318),(400,1103450635766685788),(402,37783175050993310500126742),(403,16913399937),(404,599233709661082659456545456166),(405,8966176092743968186543),(408,70730646931584805994356750),(419,74962367014719950362878150),(421,69823804965941435027308682),(429,127247965928060373904539670),(431,1094503917571219660),(436,1135044011537080521),(439,1499200),(440,7859263322892843270280),(448,1558304301049856011),(450,157234525061145),(453,1058462474557808840),(456,1058470171944280203),(465,15200626076826045120544),(468,129207784546474),(469,7121285484550198501536),(470,55009925182076215737311246),(473,9335151511563211866284),(474,129207784546445),(479,6774587279018832520536411041497158),(484,119860794843279),(492,1837530776011939919),(494,103371201177185291807932438),(499,1008919579114192929),(500,132505379938511),(501,72846451650959024357851345),(506,7464550728467797665528642026471471),(507,1932164099391881238),(512,104584702257691367454228499),(513,4243124977508542398470),(515,563003285842427929),(516,1094498968963309715),(523,2596457950851410653267709399531560),(526,97315369525280),(528,599233709661055637859586695218),(529,133605495578802),(530,133605831123122),(531,8634008573885799587975),(533,4722929496052166516815),(534,76473745663672421663121594),(535,465519862336850895076083253388),(538,13651644520086704447538),(542,12618608887593540714578),(556,12987052816778052313120),(557,5111761502069282085065895650385952),(558,8486322025807343861928),(560,136903761952921),(564,13651644583309428351026),(566,76171182054767302152519832),(567,1094478076094660755),(579,9335151513209727836338),(591,599230686903379397558508191766),(595,4612194978516896579613),(596,37480131907821365780611100),(600,8966176069101917806726),(601,113812004331655),(602,8597025012095827361942),(604,103372308143979644079464536),(606,1116976278525190177),(608,86447051521488350125883457),(609,139103053611165),(610,139101979648157),(611,8892199941072504553632),(612,563013731606028348),(613,9187573055923462873261),(624,871585958027008468822969155616),(630,235851150409750),(632,139104932995265),(634,76473118393306922014220424),(646,136901479989416),(648,1042418959786412277015595376678),(652,128106460790951),(656,8892371099300566261929),(661,9297996768450802360352),(662,34714856862288967906822732388116914377362596388916),(663,33853797224871843798065196),(664,4722803382067185246237),(666,72846451650961772264423600),(671,69520835506151446830973062),(672,1572993),(674,10552469938853652987918),(676,9150670557827942711496),(682,4722852930459380867114),(683,576519582752784426),(688,1058470170803470504),(689,9298240006267967348906),(691,9187577560622870315190),(696,1396179110363324438),(700,8929061901823173116039),(703,86447494243346119155220512),(704,15033630809),(706,576524531696025650),(707,8486434621845811880075),(708,8892172917275381571719),(709,9298244509318174605513),(710,623994324019996184319509495980),(713,69823804938909941658673325),(714,849265557188229541829886353440),(717,5800991993382902780089209509265414),(721,132506990543017),(725,995415378242396298),(735,9187573052623585460403),(739,8966135554847280685234),(745,8892380088356604084384),(746,757657087291571744494617780242),(748,1135026959375073312),(749,63140926257734053179022696360545189960),(756,2687559700400143447182385367772493637511127195),(757,9150666051479267565703),(760,1117024664487215270),(767,8929061901823173140615),(770,576510784042172430),(772,869297544165130393),(773,931042135330241528719900909616),(780,9298240006267967332527),(782,826995330202162629387800412239),(783,6490688005465813075732292387954694),(784,14698266777),(786,1085473623807074457),(788,6530440169056456851470),(789,3473536),(791,1058448728514551943),(793,508960090113040416),(796,9335043359741414219808),(798,1441214007528095776),(799,4464621025927824416800),(800,213856219643910),(801,1103511113872875695),(802,1139543212648005808),(803,218254266155014),(804,123322756462633710919475270),(805,222652312666118),(806,224851335921670),(807,224853617901608),(808,3449143),(809,76473745663680669208248497),(810,3514655),(811,6774564996098088472188366568480786),(812,1040455772226904243),(813,2269453),(814,16443080872),(815,1044962122311065775),(816,152283568488454),(817,8892389116447854813353),(818,3514649),(819,3547417),(823,3383583),(826,8670987641970541060266),(827,8117288054694178029595),(828,3547423),(829,1117024664016519257),(830,3539072),(831,1040432131384664214),(832,869290946625511577),(833,1117015865373171770),(835,3285291),(836,17531121683048928624328710),(837,15975722638827915321369),(838,1288082823433101326),(840,31131869222130632009891854),(841,15090013181770555785248),(843,3547439),(844,1441220604597854256),(845,1085496717980688557),(847,27202970889757340920266758),(848,1139543212647907389),(849,1288079525166628878),(850,8892389088408227872910),(851,623997044324473749823011897524),(852,3547447),(853,37781330205425513064038426),(854,3416379),(857,563016481593065532),(859,9335169514413695025309),(862,73450729886136376067539078),(864,3547457),(865,3187015),(866,1085495065290580110),(867,218258695880776),(868,3252585),(869,1121529913046376658),(870,896306371617738378730550288463),(871,3285323),(872,1139539913039290541),(873,30830486416546749686562822),(874,8560329705972183711912),(876,1058472919313989746),(878,3383631),(881,3481935),(882,3514703),(883,1747449987975569480),(885,100953940049995798590119950),(886,186372858675272),(888,126035128894307208792604731),(889,190770770919446),(890,316947410253454002462004609046),(891,1085491218207842461),(892,3514711),(894,3383643),(896,12322906976431257542670),(897,9335174029561348759733),(898,3514715),(901,222108463186019),(902,563003285842886688),(907,563003285842821152),(913,75264561580639609889235120),(915,596758131813980357348623253679),(916,3911169165215450349574),(917,195171434831948),(918,198463056855046),(919,3416427),(920,3481963),(921,1843290),(923,4722776355521014874182),(927,1085496715766096047),(929,108203325485551235583762511),(930,3449203),(932,235850747658262),(934,66528037625944),(936,75264598406563865749192872),(938,16913268865),(939,3449191),(942,1121530462130905259),(943,4722848424660730249295),(945,846778493180565610976403079174),(947,3357681263619953197062),(948,576522879072854048),(949,576529479565672540),(950,3440768),(952,4722884453457749278799),(953,16913465473),(997,9150639005139001606187),(1047,100953940049995807045845039),(1065,131954280636463),(1066,827016488875797518287096037440),(1067,2629919),(1068,176473763954710),(1069,9150621011627119288416),(1070,576496490458251296),(1071,10552375365464662212622),(1073,70730646931627690169073678),(1074,108207716328554185647472710),(1075,103366643826715),(1076,3449209),(1077,72846488431799447537066016),(1078,16644833409),(1079,1008908577555570715),(1080,1094503917638443206),(1081,157242376847374),(1083,119857237205085),(1084,1544788004408262721),(1085,13872496542763753201752),(1086,1035930175722446875),(1087,2892063),(1088,3383424),(1090,3088695),(1091,70374650331191),(1092,576514084792041504),(1094,576514084523606048),(1095,3481959),(1096,4722884455657577693222),(1097,100617260703894),(1098,1117005965943611470),(1099,1117024664621293736),(1100,9150666051479267770566),(1101,576522881690370096),(1102,1053962173196869770),(1103,1288072927291637782),(1104,1058448728514674830),(1107,8855419025868775497821),(1108,70376865300568),(1109,3506304),(1110,2351232),(1112,1288079525166899232),(1113,10551974509357860085815),(1114,11806898097458479595610),(1115,86447494243346117275418638),(1116,10551974509357860085774),(1118,15033958433),(1119,576527279267119136),(1120,1094477525801844870),(1121,138555110105300),(1123,1062978716488294539),(1124,1085496714558021771),(1125,927827290380312609),(1127,139104596893867),(1128,1288072927291588630),(1130,1139543212648169641),(1131,1139547611231568050),(1132,1139543212648317130),(1133,4362469408),(1134,986403777450582091),(1135,106114416181401),(1136,3121505),(1137,1085496716772851885),(1138,3514721),(1139,2892097),(1140,2744448),(1142,1139516821281800360),(1143,102814874558598),(1144,316941969902793790644325449754),(1145,37782879876059936313393181),(1146,4612203964823819755545),(1147,1288072927291637785),(1148,4612208486017445404701),(1149,15385161086953331720252),(1151,9298240007366338158752),(1153,12953419929),(1154,1040432131049119914),(1155,3481903),(1158,157783609884694),(1159,3449175),(1162,4612231017210325442582),(1167,869290946961080477),(1168,1139516820342284448),(1169,1040432131183337622),(1170,1117015865104736310),(1171,32039412254177976394047494),(1172,3416445),(1174,927843781712404495),(1175,104581381537576552160452686),(1176,213310893555784),(1177,106114953085081),(1178,1094477526070321287),(1180,1139516821147631770),(1181,1094503917571096749),(1182,29319845722916825407553568),(1183,1058448729051619497),(1184,1062978718233223343),(1185,1094504467595583658),(1186,3416411),(1187,55500380607805228236412203425168228431),(1188,1139547611231748312),(1190,842273747243294867),(1191,136355549806721),(1192,138553095626845),(1193,1085494517078286505),(1194,75264192533143952200892568),(1195,1139543209426722990),(1198,916148777717380262760439873586),(1199,1040432130981970062),(1200,1035947768780996691),(1204,8634112177563386011744),(1205,9335142475223409205418),(1206,9150670557827942449320),(1207,869290946961080462),(1208,70370891841550),(1209,1085496717980573866),(1212,1135030266030686301),(1213,129206173802669),(1214,1135039063399211180),(1216,136351657074840),(1217,70730646931627694464041007),(1218,8929070911221921120426),(1219,9298244509318241452204),(1220,9298244509314483323049),(1221,623996742093032377854448730280),(1222,71031328720404924974973062),(1223,932341339932188806),(1225,70376865202264),(1226,12550840474),(1227,98967926169768),(1229,38385170492571267276562905856058064922),(1230,71032730812578761746538665),(1231,842272098110193806),(1232,73450877460084016800678022),(1233,8633918495294235951155),(1235,73450914551754740368490634),(1236,8633913992245169733770),(1237,1085466478122492076),(1238,851283145454321821),(1239,8929066404872709161106),(1240,13208332681419029930031),(1242,129207784136843),(1243,129207784038539),(1245,103915594293390),(1246,96218677321870),(1249,851282596369686674),(1251,9298086821201158496334),(1255,131953072807985),(1256,14020088508102268911676),(1257,9298276039463032750258),(1258,131954281717937),(1260,1085497267669557424),(1262,136352328163480),(1263,71333707672649395509747776),(1264,9298280542513307254996),(1265,1693423836756607001),(1266,9187577558973267247304),(1269,8486326530506415587462),(1270,106115020226720),(1271,614090802156015483349516943512),(1272,1135043461982617789),(1273,136355885326525),(1276,74960522106096258303393944),(1277,132506252378321),(1278,1139544311555645621),(1279,1094477526070509718),(1280,1094477526070542490),(1281,869297544030929050),(1282,1139543212648243404),(1283,1116994972370542650),(1284,119310837670022),(1285,133605831188693),(1287,136905573990569),(1288,1135043461982658740),(1290,157232310468633),(1293,68727597850712),(1294,576514084792107040),(1297,1135043458022514746),(1298,27506161805062804009533446),(1299,127007620407462),(1300,247725469443735566),(1301,12987084355170791555104),(1303,13356005721448725102666),(1304,1121528813870252208),(1305,10552375365460568571926),(1306,3357681261970483920902),(1307,123709622419609),(1308,132502963167313),(1311,8523206506205483950226),(1313,72544183090809514660061227),(1314,8892389116449197031599),(1315,1288061931168702486),(1316,576504186167099418),(1318,1139539913509396685),(1319,136902151143596),(1320,38689205292379183065022486),(1321,396355253806825498),(1324,70374650331158),(1325,3408000),(1326,8670987639222433071242),(1328,5030639291597622239972017665597608),(1329,9187577559523492823249),(1330,76171292834334579537576138),(1331,837765199746654355),(1332,576493741612089370),(1333,576493191252230170),(1334,70372435574806),(1336,436899747295928345),(1337,576490992228941846),(1338,157233854021658),(1340,37481017459623294560436276),(1341,13208413754460270772294),(1342,1040455771018903687),(1343,15503999145),(1344,136904701657257),(1345,12013895848),(1347,1121529913650462901),(1348,8043708269824413597895),(1349,8966176093294126809288),(1350,1044962122311254216),(1351,1121530463808970968),(1353,9150566911255912357917),(1354,4462655053787590042416666524139660),(1355,1558296054712582203),(1356,6937411063155642406598052764311628),(1357,1139543762806513837),(1358,9298276039463033012434),(1359,20804198450),(1360,131955691233486),(1361,73752592536779443454320793),(1362,8707921672962785788108),(1363,4243161012901758894102),(1366,132504104632497),(1367,12322934004627232383050),(1368,12987070831177367224352),(1369,1121528813870252205),(1371,34456525915544701768908806),(1372,1288079524898275357),(1373,1932107468168167494),(1374,1139547611231699154),(1375,74962256262181963698995232),(1377,66497229585940075653529739),(1378,27447713802),(1380,9187573055923462873301),(1381,3099408830539973672970),(1382,1040432130444902538),(1384,12765709907790410670109),(1385,119861331779735),(1386,1099011914909565140),(1387,65288746488181016082055303),(1389,186368428949510),(1390,188029843685398),(1391,73446855664506345747865614),(1392,1441220604597854240),(1393,1139540462862344379),(1394,70370891874329),(1395,1085495618804547756),(1396,70370891874326),(1397,100617059377294),(1398,16711688364),(1399,70373106745376),(1401,27506161805062803942424582),(1402,28110587807869520008265734),(1404,626464155262989651392824868886),(1405,1085473625619144864),(1406,563012083009781840),(1408,76473745650166570851860680),(1410,9187564043226314293448),(1411,1558314196654506013),(1412,1135026965348057115),(1415,544757697290793403921059741836),(1418,25390357139784014084825098),(1420,1089974476467519658),(1421,114852675792886373922201692),(1422,100617394946201),(1423,132506990485680),(1424,76171477315286115515269330),(1425,12619077197076688879623),(1426,1094504467595583690),(1427,9335147005214604058805),(1428,1504253408134668358),(1429,103375628089504463544025158),(1430,9298240006267967332491),(1431,16711516289),(1432,134702188298408),(1433,127008761258150),(1434,819750801304248454),(1435,1139516821147566234),(1437,136905372598441),(1438,170436315242518),(1439,846779546028187787),(1443,1540287703315791951),(1444,7708107968796173888456230609363004),(1447,70372435427354),(1449,8929138465216331677835),(1450,1094477526070411414),(1451,106115422871725),(1452,1058448728581857422),(1453,139100906021032),(1454,188024206442515),(1456,1121523315976560841),(1457,9187564043226314383566),(1458,1558308699096301594),(1461,9335174000420800831661),(1462,222657211752454),(1464,1139547609687875765),(1465,66524815949856),(1466,576524531696156754),(1467,842273746773524627),(1468,842273747780214938),(1469,134706416558269),(1471,1139539913106366621),(1472,136905372827817),(1474,623997044361407791259610415304),(1476,842273747645841542),(1477,842273747646120104),(1482,1094478076094898330),(1483,1121529911972421813),(1484,932341891634372743),(1485,14631010331),(1489,157233854021646),(1490,1085481872359006368),(1491,1094477525197996179),(1492,1139544860908806312),(1494,170427993694223),(1495,66498447071048940483936394),(1496,1540294300586934294),(1497,1540294300586934342),(1498,157234122432537),(1499,8965964399368870273158),(1501,247725469443760142),(1502,71335294308877396354613386),(1503,1139544312226742453),(1504,32644945174229558191841294),(1505,576493741612023834),(1506,544988887132012576),(1507,9335151511563211866289),(1508,106115557187752),(1509,131953543487662),(1510,9298212957725321977899),(1511,13624508557),(1513,136902151217339),(1514,74962367014719950362837190),(1515,1058448728716075162),(1516,1094503917571096746),(1517,247718872374001686),(1518,103916399558813),(1519,224854087524358),(1520,1441220604597805088),(1521,1747432393037717551),(1522,123709890822301),(1524,1139531114798727325),(1525,133605831155925),(1526,1058449279075868826),(1528,1085463729074946190),(1532,1044962122311000233),(1534,8670987648019868237962),(1535,28723388481),(1536,8117414157133615882380),(1538,9187564045425672847533),(1541,1040428282691272873),(1543,1950129011758071840),(1544,1288079523354746894),(1545,8892389109301029232813),(1546,9150670557827942441133),(1548,96218407903247),(1549,8966135548799832473746),(1550,130304208887976),(1551,8043627195683057139855),(1552,8523413684433464967302),(1554,1040450824424702118),(1557,576487143736950822),(1558,1396179110363324454),(1560,1049465720260690092),(1561,623994324019996184319509258410),(1562,127008760782983),(1567,9335174031210683580598),(1568,13824811023),(1569,1504258905759932430),(1570,569514685130430389350961315975),(1571,576504186167099414),(1572,76170370280882236046180384),(1573,188022394601527),(1575,4462669911485913097198725470716042),(1576,8265006121920630620221),(1577,8965964399368870363290),(1579,846779546095444141),(1581,9335169527061367193780),(1582,824256600088977543),(1583,1135043461848514738),(1584,534850549461091679044652662918),(1585,102816283992218),(1586,136352328212647),(1587,1040455772562309254),(1590,1094503917638443174),(1591,12550840490),(1592,11745444009),(1593,102816082657450),(1594,856730678146176996345218302044),(1595,1058442681065791503),(1596,121510666330258),(1597,6862977020473640075402),(1598,9335169526511208620205),(1599,1139539913509134509),(1600,1139539913509036205),(1601,842269349196808334),(1602,6899893027718841974926),(1604,1135026963334570077),(1605,100616858042521),(1606,12282331289),(1607,5111711971772808855189187672096916),(1608,1085495068646342832),(1609,1058470170803527819),(1610,8264979100320718872634),(1611,1139543212648366256),(1612,86446239810705904330080278),(1613,9297978721614351261750),(1614,869290946961055897),(1615,136902151078056),(1616,8929070911221920907410),(1617,128648968003659),(1618,9335146978822566682758),(1619,9298276038911934242894),(1620,138554706436213),(1621,1040455770481967273),(1622,12081045675),(1623,1139547611231781052),(1624,15033770017),(1629,71032730812578761746538634),(1630,869293695874416782),(1631,869297544299405482),(1632,1058470170803527855),(1633,1135028616763613340),(1634,129205167055017),(1636,623994626140594960057253593254),(1637,73753441109511086791893167),(1638,123709286932626),(1639,1040445325188653191),(1640,1040455770549117063),(1641,96768768532615),(1643,132503232192687),(1645,8265123232005697019962),(1647,981897980947316763),(1648,1085496717980590253),(1649,130303873360038),(1650,12987016787981905813536),(1653,9298244509318174482601),(1655,9298244509318174744777),(1656,1121528814205984944),(1657,576504738070741006),(1658,1139516821147631786),(1660,1008927823371657368),(1661,12765628834750780792858),(1662,5111783787408283668599256194359496),(1663,1139544311152943261),(1664,1117024664621359272),(1665,113261912113175),(1667,1121523315976298665),(1668,8043735295270669844679),(1669,1058466322579603590),(1672,39216688545572550453213186462837874828),(1673,1116992773347287094),(1675,136354475475033),(1676,70428415436174596618125454),(1677,9298212975317508284491),(1678,326709956585003475463318762473812681678880),(1680,114910240563337),(1682,1085491219280551951),(1683,128104850071694),(1684,9298280541963685331113),(1685,70730536107033769406750889),(1686,66498447197157976790245524),(1687,123159866613912),(1688,157236269916185),(1689,11806479223652350337056),(1690,1049437680969285774),(1691,13208386729564038815782),(1692,8744810635517526139046),(1693,1612345848116142118),(1694,981899631557959818),(1695,1135033563760001095),(1696,601709892007974833099011104906),(1697,16711606444),(1699,3506368),(1700,554663030920027894568438202400),(1702,1035911485299933273),(1703,10552519497145680920598),(1704,1103480874954039442),(1706,71032878224385271357874344),(1707,103371422700243763445039126),(1709,71032878224387470448255144),(1710,13355924648408021327914),(1712,1058442681200779430),(1713,981886983751221391),(1714,842259452384067718),(1716,8633923006042299809964),(1718,8892389116999019921579),(1720,1666395641519816795),(1722,8633913992245639692430),(1723,136347831410803),(1724,9150675031733708955702),(1725,8043694750228364476572),(1728,500184299868763656465291255862),(1729,1058449279075877039),(1730,19646963250823611354791942),(1731,1094478076094898346),(1733,8633913991145658105902),(1734,8634004070285501054991),(1736,6899906538518059737227),(1737,824254950485975175),(1738,842269349196906635),(1739,106114550341785),(1740,13825630351),(1741,9298240006267967250602),(1742,73450914551748141755211910),(1743,8671010152272834715817),(1745,576504187979350030),(1746,846779546028318867),(1747,70370489188366),(1748,102261762416683),(1749,119859250954267),(1750,7822347327742336475279),(1751,623997044324487282064853745838),(1752,128655343083563),(1754,7707909931336695836263705259753531),(1755,104575478007445987801645062),(1758,12215058455),(1760,7121285484549862850714),(1762,28110587830386968389304326),(1763,927844339186712591),(1764,1504245711217672239),(1765,1504258905692782639),(1766,20804198438),(1767,1288061932712206361),(1768,8966176069101918019757),(1769,856755456439438584738992480289),(1770,1441222253865304089),(1771,1008919572671488015),(1774,1008912431014191137),(1775,1035911484024561697),(1777,16711516313),(1778,1099011913835569335),(1779,1067480117562171565),(1780,113648177709826071799431264),(1781,1837537373954220104),(1783,1558357077675171899),(1784,8892375584756506886304),(1786,1914089222441812010),(1787,932341891634380939),(1788,1040455772562309263),(1789,824255500577259655),(1792,1094498968896159890),(1793,63145347830456800377835441619514777626),(1794,869291496649851040),(1795,9187573055923462873297),(1799,8486524694388450672815),(1800,96768768688167),(1801,1139547611231649965),(1804,1053939631262097546),(1805,8523413689380864647334),(1807,10200997911),(1808,103371201222221288081719318),(1810,1139547611231649980),(1811,1139543209359564969),(1813,1085495068646301872),(1814,66498779342142890883367052),(1815,856727051368718100774339076155),(1816,8966176092742692946054),(1817,119858981978135),(1818,1062978718233125037),(1819,129206173704365),(1822,13651108587333000847410),(1823,1080977167783157775),(1826,9298276025712023183453),(1828,102815948316811),(1830,127558852329543),(1831,130304678666394),(1833,9298023807094353002650),(1834,932341891634348167),(1835,4722803382065238900765),(1836,7600909834916786684038),(1837,1099011915513651410),(1839,1490967),(1842,1058458625931321514),(1843,247725469443768342),(1844,30239925469210),(1845,238047958663194),(1846,842268248410013742),(1847,27203745788116975902408719),(1848,1121528813870096557),(1849,1245207),(1850,123158255804449),(1851,1058458625931436205),(1854,131955220553809),(1855,1094477526070108243),(1857,16643792985),(1859,111834013960417611940257874),(1862,106394770402078995073736736),(1863,10470228001),(1864,103371644061172647422713878),(1865,126456051843095),(1866,1121523314097250473),(1867,78623671582742),(1868,102816485367922),(1871,37480131907820815689252892),(1872,9335174031210079535316),(1873,1053925883809448025),(1874,8855274888140710928435),(1876,8590385202),(1879,599228872555680544242383847456),(1880,1504328724748296206),(1881,105561706594336),(1882,74962256293718160435437736),(1883,1008908579233275962),(1884,15033663521),(1885,116008678514822),(1887,1135030259722166361),(1890,1414224295265525786),(1892,4722929486155487862816),(1893,74962256289195864613060640),(1894,4722803382617142419488),(1896,576510784042172438),(1897,130872714015405558066536474),(1898,133605830910133),(1899,576510782230208526),(1901,75264598474125007253766312),(1905,4722803382066446860314),(1906,11142914397693721042986),(1907,563016480385097760),(1908,119857237680263),(1910,13208337187767436369967),(1912,1035930174178779194),(1914,9298244509318241558704),(1917,8707921672960839467182),(1918,1099011914909302966),(1919,1067455928306188441),(1920,76171219020334487509377181),(1921,1035933474257379361),(1922,170431214968879),(1923,170432020308023),(1925,1288061931168702478),(1926,117580801586356887660675078),(1928,9150670557278186627245),(1929,1035941176878358592),(1930,856725237389638863760793190426),(1931,133605830647955),(1932,10469777441),(1934,16644055137),(1938,1396218146784206870),(1941,5050916748232006472816148891484312),(1942,534854175943384603354314457224),(1943,105563586494497),(1948,12886179873),(1949,1558296054712647739),(1950,3394610782212584636438),(1952,1135012669683630113),(1954,9003105598140916875410),(1955,106114617417881),(1956,109412398870107956041179215),(1957,123158255607961),(1959,11806492730053185994799),(1963,16644964481),(1966,1558357079218675738),(1968,1040455772025577647),(1970,8965964399369407144070),(1973,842272097640358027),(1974,96720965439677303217463328),(1975,8855473083357954695207),(1979,102815881314472),(1980,4612167953620597743645),(1981,842272097506017326),(1982,576523980396781594),(1986,139104932823221),(1988,1080969475833340076),(1991,139104060014760),(1992,136352327139360),(1993,1288072928499720217),(1995,810744701695393934),(1996,1558308699163549722),(1997,8043618171438552580118),(1998,12618090917005437296662),(1999,8707921672962785812686),(2000,1085470876840091821),(2001,1843278),(2002,1044962122311278798),(2004,76171477315273469722058935),(2005,188024609194009),(2008,96722736381154323641933856),(2009,1040445325121503367),(2010,9335174029561348718773),(2014,11142887365091109683214),(2015,224306882355276),(2016,869298094256513184),(2017,576517383058481174),(2018,1441222253865295901),(2019,1932107468168052762),(2020,1058448728514699406),(2021,3408064),(2022,12618554831199376441414),(2024,1080983769819512859),(2027,4722884429266077171738),(2030,13892960409),(2032,131956429406289),(2033,623994324019996184319710838956),(2034,916148777717380262761379512370),(2035,1080934286293073968),(2036,1035898288945618966),(2041,9298239982621621100591),(2043,14630674515),(2045,8892141387679607881870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d419d86f308f1 0x124406f8ee90066 0x1be456e4241895a 0x16dc019874709ea) (w 0x24e4650823f000e 0x36f43c183ff0482 0xacc0968151095a 0x172c5718c5b0c02)) (q (w 0x25ac46781e71f82 0x58417c805d0f1a 0x177c4c0403382ba 0x27e2096c05d119e) (w 0xbe402e832d16d6 0x221454f424182c2 0x1e14227877b0bf6 0x188c11f85cb0f1e))) (q (q (w 0xacc0f682d5129e 0xbe41968afb1f82 0xa7e02e800102c2 0x1e12167ce690ef5) (w 0x79c5718491014a 0xb3c11f82d5014b 0xa7c09b800105f2 0x29459b42e580ba)) (q (w 0x4dc00082e501be 0x37c16740a5853e 0x121c467823f1406 0x17401980a50b96) (w 0xacc3c7829f026e 0xaec67c8e24814b 0x4501815d02c2 0xcc052812d0482)))) (q (q (q (w 0xc32019c05d05f2 0x32bc1d98c3f0ab6 0xcc17c805d0bbe 0xcc57640a589e2) (w 0x208431d881a825b 0xa7e02e89ee8483 0xb3e3d280b70fb9 0x1e0a172c63709c5)) (q (w 0x1e143ba8f1d02ce 0x4b407e81570d6e 0x115c41241578002 0x110422183ff0f3a) (w 0x3f44ab829e861b 0x55c096805d13f2 0xce019890305f2 0x18ec3c784f10f15))) (q (q (w 0x36c207ec7850c6e 0x1dca096c5410066 0x15020abc5410556 0x1dcc1588327098e) (w 0x4b6096854102ae 0x36a20abc8951031 0x462096c789025a 0x150214fc5410066)) (q (w 0x6c43be83270066 0x37c73341b18f12 0x150467a8b37047e 0x36c43aa82f9826e) (w 0x1dca1d9c1a9025a 0xbe41d9840d831a 0x6c409681a91b62 0x6c614b8540825b))))) (q (q (q (q (w 0x4b60d880c10259 0x150217cc4f10ea9 0x18c43f1417b82f6 0xece2a0805d0fae) (w 0x2a0a07ec0fd0a81 0x121e2a082330462 0x12b63f1862d0fc1 0x992257c487064d)) (q (w 0x150402e86531796 0x12bc24381f71eae 0x121e25785410066 0x992257c4f110d9) (w 0x9dc2a0805d0066 0x13cc019842c898f 0x15047ab842d9c4a 0x1dd45dd81b089bb))) (q (q (w 0xaec0d28e2b1882 0x131c2d684dd0406 0x4dc13b80fd02a6 0x8fc2a0805d065a) (w 0x63419340fd890e 0x121c19687550ee6 0x3d5a07ec0fd0a82 0xc9c18581630562)) (q (w 0x121e07e82790a82 0x992263c001064d 0x17410185ad17a6 0x121c07e82790a82) (w 0x4dc0a9885e89bb 0x3a3c42f44f38a82 0x13d451b80dc89eb 0x69c1f68d2509e6)))) (q (q (q (w 0x1ac432a8ef50b4e 0x1c0478089058a 0x7c418489c31446 0x150402e816305ea) (w 0x9e416e823f025a 0x23e26e848701fa 0x2a745058337175d 0x24c04b808902a2)) (q (w 0x1744e183170012 0x33ac282815d04f2 0x17425640978a82 0x4e43d041a78a82) (w 0x387c3488a290f72 0x694715815700de 0xbdc2a082af034e 0x8fc096809702af))) (q (q (w 0x15040478ceb01fa 0x99204bc4dd090e 0x23c675809702ae 0x4b42a0805d09ba) (w 0x121c07e8279047e 0x3f413c8541155a 0x1d52047c001090e 0x25e0478541095e)) (q (w 0x4640abc30b15d9 0x23c04b8541129e 0x1944616408f81fa 0x5b412382c50d5e) (w 0x3f662f878c812f 0x23c09681a7012e 0x1f4a047c50b0a0a 0x1eb43ea88f313b2)))))) (q (q (q (q (q (w 0x1f8c18284cf03e2 0xac43c4809702c6 0x4b402e808f0406 0x9fc2a082dd0eaa) (w 0x1dcc2a08bd30efa 0x14246d78786811f 0x150402e82030b5a 0x1dcc0fb8755011e)) (q (w 0x1504206832c811f 0x1502047c08f0eaa 0x8c411981630556 0x23e3b98541011e) (w 0x23a04bc5c90f19 0x12bc04741198002 0x4ba047c1190a82 0x1b946214119808a))) (q (q (w 0x1fc431d87ea825b 0x1ef431d87b6834f 0x13e42d880968467 0x11410d426587f2) (w 0x40a342798162 0x23e0478327011e 0x1c8a162c5030a8d 0x23c64f82310aee)) (q (w 0x80c2d685410562 0x43b9408f898e 0xfe4276408f811e 0xbe404781468407) (w 0x1e320a3c541011e 0x1bc35142f991ae 0x23c0a3886c860b 0x51e000886c811f)))) (q (q (q (w 0x89c1588fb502c5 0x23c3bc814709e2 0xba40d3430b8a82 0x23c3bc85ad04f2) (w 0x150402e84f1053a 0x194459e88d684f3 0x86c79e867307f2 0x3894248829f034e)) (q (w 0x5ec05882790f1a 0xacc278805d053a 0xc2c1968137028e 0x10b40a3421b8a82) (w 0x1143be42798a82 0x4dc1598e1f1466 0x17413c82e90f1a 0xcb410d8151028e))) (q (q (w 0x150404787790616 0x34e465741518362 0x1145ed878d02ca 0x89c0d38dcf01c6) (w 0x5ec0588921026e 0xac438181630566 0x414e808f0ef2 0x150402e814709e2)) (q (w 0x2eec0328210808b 0x189c3c681e7048e 0x11411984b71c26 0xacc0bd829f034e) (w 0x58c4908227026e 0x414e82410e06 0x1de4158805d02a2 0x15040a384f1011e))))) (q (q (q (q (w 0x15045768146808b 0x45c1d3806082a3 0x7d446385650c4e 0x248411381bd0af6) (w 0x23c3bc804502a2 0x55c0a340458a82 0x1dcc022c541008a 0x45e022832680c3)) (q (w 0x2bb40a3ce7108b9 0x4ca0a8c32d0562 0xacc0bd80b1121a 0x83c0b28061026e) (w 0x1de4117821100ca 0x1141d98541011e 0xac40a38b2e82af 0x18402e8157065a))) (q (q (w 0x23c3bc8541045e 0x51c0c68150828f 0x23c3bc805d045e 0x11419380610a82) (w 0xcb40f18aec828f 0x1504117814700c2 0x1d52047c08f0ef2 0x11408b808f031a)) (q (w 0x2374517404580c2 0x3f24642406193a2 0x1e32047c1c7043a 0x2acc76d4117974e) (w 0x12441908154828f 0x6a430e83d509ee 0x15b47a4855509f2 0x11431587310dc6)))) (q (q (q (w 0x55e46587f882a3 0x1620bdc0450639 0x77401c80990cb6 0x43c30b8be107f6) (w 0x1284583885d0222 0x1d8433686b905de 0x304452d89451102 0x2ec45586551a62)) (q (w 0xe602280e515d2 0x39401c837708f5 0x1eec40f88450942 0x1660228a5b128a) (w 0x133c3c18f790f21 0x1dfc02c87770002 0x16600084cf1e72 0x39401c837908f5))) (q (q (w 0x202c3d988110942 0x296c4a280591032 0x133c268877f1e72 0x265a02cc0450002) (w 0x6044af82130536 0x1940378779054a 0x4441cf847a8133 0x296c01c866d128a)) (q (w 0x128407282ef1102 0x9747294039808a 0x3ce401c8732821f 0x2d3a088c7770efe) (w 0x1f0c41387e301ca 0x42678f390222 0x44440c418d808a 0x36aa088c00109a2))))))) (q (q (q (q (q (q (w 0x426780df021e 0x1940eb41a7831a 0x361c63982dd1376 0x1640008f39038e) (w 0x634267825d034e 0x2bc16e81d68363 0x6c43bc86bd00de 0x3ce4087825d1dd2)) (q (w 0x6340d38111099e 0x1dfc79c852b0002 0x2922057c0450002 0x7e43f3410f808a) (w 0x44608788191016 0x349c0b1825314f9 0x197c2c98e311bf2 0x36ac08887790302))) (q (q (w 0x43bf8f390122 0x2bc28184cf09a2 0x1674552418d80b2 0x16fc20585eb066e) (w 0x60c7008c1b18da 0x69e281800719a2 0x2264552859d0421 0xcd419b81c9136e)) (q (w 0x9f412c8ad50016 0x14640bc850314c2 0x6f461941b19c62 0x159c2998b310393) (w 0x38c40bc85030362 0x291460e8c3283bb 0xcd45528ad504fa 0x140c0ee8a8b0666)))) (q (q (q (w 0x16320eece3102f2 0x45458c910666 0x86e28184cf09a2 0x8ce28183470b19) (w 0x146411983eb0a69 0x350410487510436 0x10947008009134e 0x69c718817903ba)) (q (w 0x46d581110ef2 0x44628184cf09a2 0x140c76a869b15cd 0x3e8c45680b8834f) (w 0x114267832b0ef2 0x164057818d0222 0xada057c77f1e72 0x188c0f68c5700ce))) (q (q (w 0x4052816316b6 0x2e64b78a4e814b 0x39d46588ddd02c5 0x44626b88bd1e32) (w 0x1940b282c30269 0x6360d48211041e 0x1c042b688fb0dbd 0x3de43bb41dd808a)) (q (w 0x251c3bf87890f06 0x34940b187790d8a 0xf5449786eb00ca 0x1b947e589450b1e) (w 0x426884cf1156 0x794092421b808a 0x332120c2111376 0x348406e8021054e))))) (q (q (q (q (w 0x9040b142799b32 0x90441787788483 0x1b9410d80a304f2 0x1e342848b051156) (w 0xab419a84e707aa 0x13ac2688aa1056a 0x11426784ef0566 0x9044c18778853b)) (q (w 0x2b2402c80a304f2 0x139c1ea84cf053a 0x134455082b5055a 0xa7627782b309d6) (w 0x11445586e51d61 0x1de46788c411f46 0xa740b18c130aee 0xad415683d5099e))) (q (q (w 0x260a14ec4d11542 0xf5426885071f3e 0x61c291429f899e 0x38dc1c9800506a2) (w 0x8d414f8b050a12 0x167c26784d10ef2 0x10c413c8ffb0b42 0xa9c15986070bc2)) (q (w 0xad414e85a1132e 0xcd419b82ad1542 0x8d627584ef09a2 0x371c0b282890ef5) (w 0x22ac32886e50dd6 0x172460d823f0eda 0x133c1ea84d11f4a 0x37343bd4279808a)))) (q (q (q (w 0xa763b686510513 0xba60b282c3808a 0xb54177cd631aea 0x3e8c26782790b76) (w 0x38dc0298d3c8617 0x30040908ccd0616 0x265c0b181eb03d2 0xab40578239056a)) (q (w 0xa9c4f082b30c0e 0x139c00084cf09a2 0x8d44fd84eb09de 0x1f8c6c08bc08617) (w 0x3aa43ea87db0fba 0x145c11f82631b8e 0x3e8c56a85c509f2 0x33342688001099e))) (q (q (w 0x26141774317808a 0x3182177c4cf062e 0xbbc003808d010e 0x151c27784eb07aa) (w 0xfcc1d783a50aca 0x3aba043c4d106d6 0x48416c8f39015e 0x8e411e81e9010e)) (q (w 0xab41598601132e 0x85c27784e7099e 0xdac1f983b10342 0x134411a89fb0616) (w 0x214c7594087854e 0x23602287790626 0x33440c18d610a11 0x21c1598163011a)))))) (q (q (q (q (q (w 0x27844fd82b5055a 0x23611a800109d6 0x13411cc1650539 0x8e4109404d808a) (w 0x114268804d00ee 0x8e64298fe6809b 0x27ec046804d0ef2 0xf5400089e10a4e)) (q (w 0x21c159823509d6 0x8e2026c045054e 0x3664109408d808a 0x145c0468779062e) (w 0xfcc56a83a50a06 0x1344293836b0c02 0x23626583d5099e 0xccc1a882e90a45))) (q (q (w 0xba4513423989a2 0xf0a11cc2390672 0x84c3bc8c4111d2 0x1344291833b004a) (w 0xba4012c0451f46 0x1340b1808d0472 0x21c159823507aa 0x13615a82ad054e)) (q (w 0x1c0dc8ccd1835 0x31043bc853f08ba 0x141445586e50dd6 0x1142688fa3099e) (w 0x1de462082b8811b 0x27ec268808d1ab6 0x33f2046c3d502c6 0xad4026808d06d2)))) (q (q (q (w 0x21c15982a7055a 0x1362758001046a 0x1941e485610dd5 0x22d2043c3d5099e) (w 0x22045ba86b907fe 0x31a046c0450f1a 0x200a11ac7791e72 0x1147a742398982)) (q (w 0xa744ef87fa853b 0x1ce436086dd0782 0x426783f50e82 0x4fc68e429d9f46) (w 0x26414e88030f4a 0x142c7d185ad099e 0x24143bc805d050e 0xf5416e81e90eba))) (q (q (w 0x13ac3038527009a 0x2bec7478236853b 0x1146de82b70dee 0x4840e18108846f) (w 0x2ef20facc0103ea 0x37440fa81e500b6 0x8dc02e80d9015e 0x134455085a10aee)) (q (w 0x181c02684ef09ce 0x13ac2678a0f02c6 0x2b544fd82c481b3 0x181c507836b01b2) (w 0xf0206cc4eb099e 0x1b941ba87791882 0xcb44558e37044e 0x13bc1ea84d1015e))))) (q (q (q (q (w 0x14c09041f5808a 0x134471b81eb1a7a 0x8de27784e7099e 0x34f4029805b0241) (w 0x7940f9856480a7 0x13440fa8053161e 0x14e27784e7099e 0x231c3bc8c4119e5)) (q (w 0x25ec0f883751a7a 0xf54267805303d2 0x14e02284d11f46 0x16e17f82f5015d) (w 0x133c26881c102fa 0x1784026805282fb 0x18c00480a680a7 0x70658783b11a5a))) (q (q (w 0x310442983ad0f0d 0x32444508fa30ef2 0x67c1ea84d11b32 0x25f20f9c19b18da) (w 0x2ebc168856513f6 0x426784d11a7a 0x6220fac4ef09ce 0x40e580fb1922)) (q (w 0x7cc05381f48313 0x70418a8189054a 0x2bc00084e7009a 0x58c0cf84ef0562) (w 0x3642f0860100a6 0x1e1c0968694814f 0x6a43bc8ee51882 0xebc7d185651282)))) (q (q (q (w 0x62469e80a707da 0x2bc63681c1062a 0x58c158819b033e 0x3642f0860100a6) (w 0xf5400084cf09a2 0x14e02684ef09ce 0xb441098dad0239 0x13bc0e084d1039e)) (q (w 0x9462240a789ce 0x31c403c89a109a2 0x66c1ea84d1014e 0x67c0d280af0346) (w 0x961d8833300f6 0x9400480fb1529 0x2bc27784e70762 0x1946208f7a804b))) (q (q (w 0x289c45586e50dd6 0x17847d1802507e6 0x67c50782a5130e 0x58c15881a50336) (w 0x13427583d509a2 0x11400084cf00a6 0x381c5508b0e804b 0xadc04881450a0a)) (q (w 0x139c26784d1015e 0x574029804d09de 0x181a053c02500b6 0x36627582790b76) (w 0x3a3c293889b08b5 0x3334587877901b2 0x98410b81eb044e 0xeac1968fa31542)))))))) (q (q (q (q (q (q (q (w 0x16c053805d15f6 0x139c1ea8001004a 0x133c029804d09de 0x3d12012c04509a2) (w 0x2c3a053c05d199a 0x366184832d03d6 0x83a07dc0450449 0x89c19681e305d2)) (q (w 0x36474780fb0ef2 0x36f427784e709a2 0x3bf208ec05d009a 0x2a842f08ac90a0a) (w 0x14c268805d023a 0x3634431411d804a 0x2b2428284250522 0x14c1ea84d11542))) (q (q (w 0x47415b8025099e 0x4b6022804d02ba 0x516022875f0f11 0x1dfc171809903b9) (w 0x1df43c8878b0f0e 0x2c3a0c4cfa30002 0xfcc1d783b1053a 0x1344303836b0a8e)) (q (w 0x13427784eb09ce 0x6220e5c9fb02ba 0x72c2e58783028a 0x4b44fd8fa30f12) (w 0x57408e80af056e 0x133c029804d07aa 0x17840e04053804a 0xac450780af062a)))) (q (q (q (w 0x4012805302c6 0x13427584ef09ce 0x1e0c6208310804b 0x164c3c487791156) (w 0xf5426784d11f3e 0x8d2029c0451f46 0x39944bd81bd161e 0xec40b180530a12)) (q (w 0xadc1f983af074a 0x17cc0d289fb13ca 0x13bc27384d113c2 0xda4267804d09d6) (w 0x422029c0250002 0x6ec0f28121013e 0x1de468c89bb0482 0x133c04386eb1a4a))) (q (q (w 0x57427784e707aa 0x337c0db409f8b42 0x86c372809f0213 0x168428387231156) (w 0x13ac3038a8f14c6 0x2a8401284cf0f1a 0x57415b84d100a6 0x1de204fc045009a)) (q (w 0x21c37586c51a4a 0x134445586e50212 0x141c0ae84cf07aa 0x3e7a043c045004a) (w 0x134428380870aee 0x232043c025099e 0x14242bb85a5046e 0x21c7d286a709f2))))) (q (q (q (q (w 0xadc04f85cb0c02 0x13400084cf02ba 0x13440298aa1004a 0x10c469680d4810f) (w 0x21c18a8163141e 0x13bc2738053066e 0x14e000804d09d6 0x156c16d80df0269)) (q (w 0x21e02288ab0caa 0xb40058b531925 0x99c0438f2b069e 0x2e046de807b09a2) (w 0x4d433b8f2e805b 0xb400480630266 0x1de462088ab0caa 0x2a846648d2900f2))) (q (q (w 0x27842188dbd066e 0x67c0d18a0f054a 0x13440ae81a50336 0x13427784eb09ce) (w 0x14c000802506d2 0x17a4284402d808a 0x2ddc4f5818b1f4a 0x96c4a6835118c6)) (q (w 0xda426784d1000e 0x1422031c3ed0002 0x1e65828cf10aee 0x1e4283869b1305) (w 0x11b417f8b0e80f3 0x134455083f30762 0x133c02684ef09ce 0x313a03dc00106d2)))) (q (q (q (w 0xb5430380570862 0x7ac0f485a105b2 0x18c03c89fb132e 0x133c268877900f6) (w 0x13ac27784e707aa 0x1da031c00106d2 0x8a45f8820f1b22 0x1e60dc84d10b12)) (q (w 0x6044af85091bf1 0xfcc5c283a51cee 0x13440dc80791542 0x18c000836909d6) (w 0x14c01682b702c6 0x2c62016c025009a 0x14e02e82f51f82 0x2a8406c8e8f01f5))) (q (q (w 0x134411382310ef2 0x1746de84ef09ce 0x1e60228c4680c7 0x1f4c3f388f50f65) (w 0x2e203dc8190f36 0x1ec03c87791d2e 0x18c19683091d1e 0x43c684d100a6)) (q (w 0x1740268dbd09de 0x58c0228025005a 0x8e2012c02d0562 0x1ce43bc8d6907ea) (w 0x133c45586551102 0x2082016c0450002 0x11441f884b0856 0x1f8c21587da80a7)))))) (q (q (q (q (q (w 0x319c0b2828d0faa 0x14c2cc821719a2 0x1db439c8651005a 0x36f43c685091102) (w 0x134400084cf1f46 0x1144b8402d808a 0x145c109806500c7 0xb40638fe30ef2)) (q (w 0xec40928e8f015e 0x13444ea83f313ca 0x139c1ea8001099e 0x9dc155816109de) (w 0xa6c6de827f0502 0x181c1b58527009a 0xb627580250506 0xa7c003853f0ef1))) (q (q (w 0x34b421980af081e 0x2a3c53189fb0b42 0xa6c303802d07da 0xaac141828104fe) (w 0x1344012815f02c2 0x13bc27584e7099e 0xb602f83f2804b 0x1a6407881fb0269)) (q (w 0x3043c8877d1b9a 0x1e0c3bf804d8002 0x194444086b90ef6 0x133c45586550eda) (w 0xc540e082a3008a 0x58c27384ef015e 0xec4696407b8002 0x21e140827f024a)))) (q (q (q (w 0x2bc27784e700f6 0x140c0df878680f7 0x5443b687890eae 0x1e0c3c7878b0f22) (w 0x27ec56a8fa309f2 0x13ac03d81610bea 0x133c000802509de 0x126c296407b808a)) (q (w 0x1ae43a987610486 0x3c444085851efa 0x1e443be85cd05c6 0xffc3c7877f0f16) (w 0x133c3c68783008a 0x1ec4fd8001004a 0x36f47478f9a80f7 0x139c0b082a9010e))) (q (q (w 0x133c277807b00ba 0x148c6a6408d808a 0xaec0d2819b0f1e 0x88a04fc05d004a) (w 0x148c09a883710fa 0x25bc3bc81871882 0x27c1578163112e 0x110c21f833b0682)) (q (w 0x2b5427c89fb1f46 0x230c0538d99000e 0x243c04684d109de 0x22ac32a876d0eae) (w 0x9403d805d099e 0x1dea046c0450002 0xfe42e2823f14da 0x230c02e8e5f011a))))) (q (q (q (q (w 0x114000802500f6 0x21c6de82c8811b 0x21e02e81610552 0x36f4291833b0619) (w 0x133c15781a50336 0x3fdc221409f80ba 0xa240b285230676 0x133c3b6890f0ca2)) (q (w 0x35e45ba40a7808a 0x30471987e307fe 0x141c04f8897014e 0x2343c689fb09f2) (w 0x174267876d121e 0x114000802500f6 0x310465e8778811b 0x5942f8833100ca))) (q (q (w 0x3e8c27380870512 0x3e7c32a876d0ca2 0x13bc4fd88ff011a 0x17400080251156) (w 0x134426783d500f6 0x7c14a407b808a 0xc5200fc2a301ba 0x1de40328bf10532)) (q (w 0x30c1828135020a 0x139c051801f0156 0x2a8419a84ef09d6 0x29a411f8bc30352) (w 0x19541c2877505c6 0x1dfc3c180f11156 0x403d805d0f22 0x21e02284d1099e)))) (q (q (q (w 0x21c79c80390eed 0x1743c887830efe 0x13443c084cf0002 0x27b47cb40398efa) (w 0x1de43bf822f12de 0x369c182804d00ca 0x1df43bd80f10182 0x194432a87810f06)) (q (w 0x22043b688ab0d72 0x134403d8aa10072 0xe602284ef099e 0x1cfc11785d3130d) (w 0x183c6e9404d95f6 0x6a43c48b730aaa 0x7ec10a88a1063a 0x1e443c0828902ca))) (q (q (w 0x194444086b90f06 0x22ac38286e50eda 0x31043bc8065099e 0x1ee022800109a2) (w 0x10ac043c1510f19 0x23602284ef09d6 0x1e240e38cbf16b1 0x1dfc026878b011a)) (q (w 0x194620877900f6 0x1e3c01c84ef07aa 0x1e442688781004a 0x13626787830002) (w 0x3ac5128449087d 0x369c19e834308ea 0x1b9402683c30782 0xf543b688ab121e))))))) (q (q (q (q (q (q (w 0x13443c080250f1e 0x1dec06084cf0f06 0x23e43bb404d808a 0x3eac73f89e280f7) (w 0x97434586fb0eb6 0x11405989150f1a 0x2c1b68ad6811b 0x47c09280f9005a)) (q (w 0x594615402d85fe 0xa543bc89cf0352 0x1140628c5d05aa 0x27c11f8584813f) (w 0x1344016809d0016 0x13427784eb09ce 0x11401c8e4905fe 0x47c04a840e805b))) (q (q (w 0xb204fc0a31546 0xbfc04f89fb1aee 0xe427784eb09ce 0x5842f784cf0f1a) (w 0x1ea016c001004a 0x94016878f0b9a 0x134646878d07fe 0x2802016c0010f22)) (q (w 0x30c00588ef1586 0x27ec051801f018a 0x13bc27584e707de 0xe412e805d015e) (w 0x33346f2401f809a 0x2d545ca80c313e2 0x33347d4407b8002 0x7c550807b01f2)))) (q (q (q (w 0x9400084d1015e 0x7e026805d0072 0x7c267802d0f05 0x7e026805d0efe) (w 0x1e3c3c8808d0ee9 0x1341b780390002 0x133c3c1801f004a 0xffc2e68b74803f)) (q (w 0xb8c1634025808a 0x15bc3b5402d81e2 0x11f201cc045093a 0x100203dc0ef06fa) (w 0x8a46b0408d81d6 0x91c0fe8a72813f 0x1e32051c0451fae 0x140c54340a79286))) (q (q (w 0x31e129878c8173 0x1e3206ac2590f19 0x179c3c640d98bc6 0x3ee2e1878c81bb) (w 0x1e32082c5c10f19 0x140c3c641098b8a 0x47e460878c823b 0x1e32092c5ad0a11)) (q (w 0x114191412d8b76 0x54602284e2828b 0x1e320c4c04509bd 0x17943c6418b8bbe) (w 0x6de02285fa8347 0x17da0e0c0450bf9 0x1142fc41cb808a 0x7ce2de878c83bb))))) (q (q (q (q (w 0x185a0fac0450c21 0x11430941fd808a 0x88e02284da8437 0x1e32112c0450c29) (w 0x17843c6423184ba 0x8de130878c846b 0xc7a120c25f0f19 0x16b42834243808a)) (q (w 0x9662d689e084a7 0x1e3212dc0451439 0x114536425d953a 0x9864ff878c84bf) (w 0x23c2133c04514a1 0x1144434279808a 0xa76590878c8503 0x1cda14fc8710f19))) (q (q (w 0x11444042b7808a 0xaee02288a88573 0x1db2162c0450cf9 0x11452d42c7808a) (w 0xb4602288aa8593 0x29aa174c0450c55 0x282c3c642ef808a 0xc46212878c8617)) (q (w 0x2b92189c04515d1 0x2c943c64317808a 0xc7e02285da863b 0x1dc2190cad50f19) (w 0x2f543c64323808a 0xcc65f5878c864f 0x1e32134c5ad04d1 0x11444643478ace)))) (q (q (q (w 0xda6532878c869f 0x22421b5c5ad16f5 0x11bc3c6436d808a 0xdf62d68ca886ef) (w 0x1e321cfc9d30f19 0x11444443a59516 0xeb66c3878c874f 0x1daa1d7c04513c5)) (q (w 0x2e5c3c643b1808a 0xf0e60d878c8767 0x37521e4c04514d1 0x27f43c643eb808a) (w 0xfbe0228da287db 0x21721f9c0451c05 0x2c9c3c643f5808a 0x1036700878c8803))) (q (q (w 0x30aa207cbd90f19 0x1147664425808a 0x10c60228530885b 0x2f0a219c0451dc5) (w 0x11437a445b808a 0x11be0228e8c88db 0x1e320b3c04502cd 0x36743c641ab8356)) (q (w 0x121e49d878c88fb 0x2a6a250ce5b0f19 0x1144c944ad8b5a 0x1026204878c895f) (w 0x1e32260c0451da1 0x1144cd44c79e2e 0x13765db878c89b7 0x3db226fcf650f19)))))) (q (q (q (q (q (w 0x11410644e3808a 0x139e629878c841b 0x39a275c5110f19 0x1e32073c78d008a) (w 0x16b465344ef8b7e 0x13ce0228c0e89e3 0x2c6227ac0451ef9 0x12c43c645038b5a)) (q (w 0x141e750878c8963 0x1e32284cabd0f19 0x1147e245119292 0x14ae76a878c8a33) (w 0x3a195c32b0f19 0x31b43c6400f808a 0x14c60228fc28a5b 0x10aa29fc0450d15))) (q (q (w 0x11476b442b808a 0x151e02285568a83 0x1e322a9cccb0f19 0x1147d845558b8e) (w 0x159e0228e568aaf 0x369a2b7c0451455 0x11452c4589808a 0x165e0228fe88b27)) (q (w 0x13822ccc0451d91 0x16b44ae44e1808a 0x5560aa878c8b3f 0x1e322d8c5ad1fc9) (w 0x2d543c644cb8996 0x16ee2d689ae8b6f 0xca602285ad0651 0x1e322c2c0450b09)))) (q (q (q (w 0x24d43c641d783ae 0x16fe365878c8b7b 0x1e322e0ce130f19 0x11410c45c39a82) (w 0x2a62d680a88433 0x1e322e2cca50f19 0x11402745c799fe 0x7be0f7878c809f)) (q (w 0x12a2e4c04515dd 0x11458d404b8b5a 0x176e02286048ba7 0x1e32065c0cb0f19) (w 0x1146a442938526 0x71602281c48bbf 0x1e32017c045005d 0x11420e45e195be))) (q (q (w 0xb2e165878c883b 0x1e3216fc04505bd 0x1143b4435f86be 0x16b402284208bc7) (w 0x15e62d685788843 0x1e322f2c5ad0bfd 0xc043c641ff83fe 0x105e02284168603)) (q (w 0x87a2f3c0450c3d 0x1142ca421f808a 0x246048878c8b2b 0x127e02285ad093d) (w 0x1a4a040c0450101 0x11445f45ad808a 0x108e211878c8bd3 0x1e32022c04502d5))))) (q (q (q (q (w 0x51c3c6416b977e 0x6c60d8878c828f 0x1e32119c2330f19 0x2bc3c641a7834e) (w 0x296052878c815f 0x1e3202dc05b0f19 0x2e43c6417d82fa 0x13602684f68173)) (q (w 0x20c22f5cc411f79 0x5744c445ef9526 0x85c76987188be3 0x37d22f9c93d0312) (w 0x20922fbc2e909f6 0x86a2fcc81b089e 0xd3c3c2421b85c6 0x17f615c86b88bf7))) (q (q (w 0x17fe05589231c65 0x18163f58cdb04b5 0x4d2307c24704bd 0x54c6de413580da) (w 0x2ec448782c68c23 0xf601e8b648c27 0x1b9c32080ef0262 0x2fc5e2825b06ae)) (q (w 0x1c1432a86130176 0x7a418a461585a2 0x187604a8ccc8c2f 0x41230fc23f0211) (w 0x247c4aa462b87f2 0x18c65ee8bec8c5b 0x186231ac6190da9 0xbdc0f74637823a)))) (q (q (q (w 0xbde121877e83df 0x18ee16e82c50d82 0x1612035c0df00d5 0x85c7c8458587fe) (w 0x1fac75b84308ca7 0x1812218c7af0fd2 0x1f02302c7f51d6e 0x17be1d385e90bde)) (q (w 0x11720ddc1bb1bed 0x172232dc15d0372 0x394087465f85ba 0xf8411140e58276) (w 0x19b673a88bc8447 0x1d32288c5390a21 0xd946124677889e 0x28e051858886cb))) (q (q (w 0x25a33ec8e505a1 0x172c30f468b8116 0x661ff80188c3f 0x184c4138a1b1049) (w 0x32740b14691816e 0x1a6e57984768d27 0x37e4351c1bd0249 0x6040b18213041e)) (q (w 0x302c0e381248d4f 0x1482357c19f14fe 0x1eb2290c663024a 0x325424c8c89060e) (w 0xc1e16484f50922 0x37e22fdcfe10bf5 0x83c10981c7024a 0x8a432e8a8e8cc7))))))))) (q (q (q (q (q (q (q (q (w 0xd944aa465d845a 0x391441846b18a72 0x1af63a482d08d6f 0x5ee16286c102f5) (w 0x7365828b630399 0x1b2e19a853904b1 0x1b7612188e70add 0x1dfa36fc44f0c7d)) (q (w 0xfdc16846e18226 0x1bae75f885087ef 0x1e0a379c879087d 0x25441d346f58982) (w 0x15440ec86888def 0x12162428c788dff 0xe2619b83890815 0x28a0a6c14d0c49))) (q (q (w 0x1f6440e87ed01e2 0x17c62f8898a8c4b 0x10440428adb0809 0x1b41a085310d7a) (w 0x104603183130076 0x30428c8857148d 0x9c4069413b8276 0x852138c3a101a2)) (q (w 0x2a7a28cc5690a36 0xb061f583850582 0x14dc6058d6d17f1 0x146e5ee8d8287d7) (w 0x14de1178c0515d9 0x51412182170d41 0x1a865e48d828ad3 0x58a380c757058d)))) (q (q (q (w 0x71c1f68c7f1956 0x38d21f6c11d0c6e 0x8b410946378aee 0x1c5619883208e07) (w 0x19e40a28c190265 0x884279471b8d82 0x2cc40be82628e43 0x69c52e417d84fa)) (q (w 0xcd419b83270726 0x1344206817d0642 0x61414f819d023a 0x1400386d90306) (w 0xd1c0be840c864f 0xa7c0ce811d064e 0x5f636c8185000e 0xf0c20684ef0361))) (q (q (w 0x14d411941b1823a 0x82406a80b90622 0x242e18bfd02c6 0x1344000832b0362) (w 0x67408e8c21003e 0x2e60be86d9053e 0x904263868b0245 0x157400583b51df6)) (q (w 0x29745fe83930b56 0x121471640d58122 0x53c6a841b1999a 0x17d2090c1210246) (w 0x4841858be50a72 0x25cc2b181b1020a 0x15840b1804900aa 0x35400489b50596))))) (q (q (q (q (w 0x4742688001015e 0x1740be829f033a 0x12636c80b90302 0xce202ac2410015) (w 0x4741d480b98cb2 0x2a040a3863481ab 0x3541e18001053a 0xe4c004840d0816)) (q (w 0xce41a4836306ce 0x4741d4835f081e 0x134454440d58092 0xcd402483a9081e) (w 0xe2a06ac11d01aa 0x78c18a41058692 0x18041d2417d850a 0xa720cec11d0642))) (q (q (w 0xccc0cec19d1a12 0x12408e8105154a 0x2a92082c31d0002 0x474082833709a2) (w 0x69c1098a5c820b 0x1461a802b0b3a 0xcd40248351074a 0x419b836909a2)) (q (w 0x47406a81050aba 0x40ce8048834f 0x244533419d834e 0x82459886d5081a) (w 0xda464883210332 0x4741998b3306ce 0x79c2ae80010092 0x1260d380d5020a)))) (q (q (q (w 0x12602484d10339 0x74c0e780911669 0x416540818681ab 0x48427482a7085d) (w 0x174048817d015e 0x9f412e8a3f020a 0x144023840d0816 0x11e19080050012)) (q (w 0x146048818103a5 0x1b52090cbe5015d 0xc840e7815d0c02 0x139a0bec04900a2) (w 0xb4c166817d02f2 0x1034205825d0786 0x5f6024804700a2 0x14ac11b8c6302c5))) (q (q (w 0x1804546419d898e 0x13a408d84cc834f 0x2bc30886bc8237 0x22c08d804d0246) (w 0x97c3bd408b87f2 0x13409180af0c22 0x25c11f80890236 0x14e428e833b0116)) (q (w 0x17d40d3833308c6 0x7440b081e51376 0x3540bc820b033a 0x1440be8007098e) (w 0xc8402484d1008e 0x1362638102808f 0x842028cacd0785 0x27408d81eb1b32)))))) (q (q (q (q (q (w 0x14e431684bf09a2 0x1c12081870672 0x9745408b3100a2 0x12fc27284e9012e) (w 0x1aa46e6405185b2 0x330c0d388c28117 0x3560aa84d1099e 0x195463a85d30471)) (q (w 0x1a3c34a89451252 0xa9c3bc85eb0f12 0xb0c02e818101fa 0x45c06a8be519de) (w 0x1c6338165008e 0x124420581f30c3a 0x5542e584d10616 0x14208dc4cf0092))) (q (q (w 0x41406a80471cb2 0x24263824118ce 0x58c26884cf000e 0x2a040aa809704fa) (w 0x26185811b04ba 0xb640238b33034d 0x58c02d84d1099e 0x319c5f28ee8808f)) (q (w 0x13440d340519666 0xac08f40d582aa 0x330c29c8f6b0a3a 0x1344267805101aa) (w 0x11c540815504fa 0x55404b827d0786 0xc2c08d825d1502 0x196409040098012)))) (q (q (q (w 0x46c04b800900ba 0x1a407781308013 0x11e17d82548057 0x3dc1c186cf0cd5) (w 0x17dc2a3839d0082 0x3560bc870280a3 0xc4a082c9ad09cd 0x90a08dc79f0162)) (q (w 0x1722090c12f10ae 0x58c151836f0226 0xeb416e82fb05fe 0xdec7e382d08227) (w 0x36c09f87a30f3a 0x1744297417d8152 0x206a0c3c1c1036e 0x67612d87eb0982))) (q (q (w 0x69e26b8d1714e1 0x10fa0d8c15d1aa9 0x4fc3ce41c195ea 0xac437041d18ff6) (w 0x137462841d3856a 0x36f20f2c2dd1066 0x13c3be41eb854a 0x3e8c0f5819b0982)) (q (w 0x1e0c0e982b502be 0x2cec1e583f0809f 0xd9423584291602 0x6941498d2f0a46) (w 0x66e15a804f0336 0x14120d2c3310a0d 0x66e14981a50336 0x3dbc3ee82cf0519))))) (q (q (q (q (w 0x7ae16385e30ca2 0x7ac3fe81670f31 0x156c31d862283d7 0xa940f5877918e2) (w 0x6940cd8a0506be 0x1e0c149818b1a5e 0xac402782b503a6 0x74c222870c8337)) (q (w 0x8fc29f41a58f06 0x2dc12f85df058a 0x1dec0d287fd0f3e 0x74c15a804f0562) (w 0x20cc0b387aa834b 0x13c15a8783034a 0x66c3c841678336 0x59e1528166834b))) (q (q (w 0x3efa0f5c8e103e9 0x96c26482eb0072 0x63c20387990f4a 0xe624b8a0f0b96) (w 0x2e04270856b03d5 0x125c01c8b3b07aa 0x66c0b38a0f0b96 0x6940e982b50562)) (q (w 0xe602787850f06 0x20cc375863f1011 0x66e2fe855682cf 0x66c3fe844f1891) (w 0x59c425419b8f1e 0xb44472844f1562 0x85c72a880c82cf 0x175c1ec816503ca)))) (q (q (q (w 0x13ac2e488db15fa 0x216c4158de90b5a 0x1f5c3fe882d1052 0x21a40c781671066) (w 0x69601c819b058e 0x15b41ae83e1063d 0x210c42487170e1a 0x69442888310d6e)) (q (w 0xe40cd82c91252 0x59e01c81668337 0x15b420b844f0445 0x1e243c8878f12a2) (w 0x6963bf82d111ca 0x74e24a849314f1 0x58c7e483cf1339 0x7962958cc1015a))) (q (q (w 0x3ac0f5c0170da5 0xc4c35e844d0076 0x7ce1ff861300c6 0x21520facd9b0361) (w 0x1b8c46d87f91e26 0x8a445e837505d2 0x135c0d882171c6e 0x304208420989a6)) (q (w 0x1fe43e887ff0417 0x30420887868447 0x1f9a119c77b0222 0x19406f8c8315c2) (w 0x1f4c40c8ba314ea 0x134c08882230466 0x1e0c16286790d82 0x1422111c4d700ce))))))) (q (q (q (q (q (q (w 0x141411181ff08fe 0x135c03387830412 0x137a0ffcde3088a 0xf3c5f8420997ba) (w 0x88e0de8c130c6e 0x90419c82350211 0x2c4b68b1f04a6 0xe34244818102fe)) (q (w 0x338404f82290446 0x15dc0ae88c90c6e 0x88e2678784813f 0x8ce3c7844f05c9) (w 0x3ae474186330f15 0x133c26982230f02 0x133c75c85e8846b 0x58a12ac78f0446))) (q (q (w 0xa8c14c886b1bce 0xc4c060877b06de 0x172213ec4cf00ce 0x1743bf828585c2) (w 0x1e1c1a08a530ef6 0x1ddc3be80e304fa 0x1e3c227825507aa 0x8d411184cf1d72)) (q (w 0x58a111c4d30f02 0x8d632e82ad180a 0x38c53a82a70ef5 0x133c75c87770efa) (w 0x88e16286790446 0xb1212ac45102a1 0x1ddc5da827d8cf2 0xa4e11187750efa)))) (q (q (q (w 0x85c0d4827b1e15 0xb441fa845b0caa 0x20f2071c2e101c6 0x135413dc0010856) (w 0xa7641a880f103a 0x29d403280df011d 0x21fc2b7429f9746 0x164c1dd834e8587)) (q (w 0xb3e11e845c8597 0xf5c1a08b29074d 0x19343428fbf02e2 0x3b403682cb0c96) (w 0x1b9403c831300c6 0x1114140417185a2 0x126c24e84f71596 0xd8443242d38922))) (q (q (w 0x1d9c28080490502 0x11ec67d8e2f077a 0x193438f82d31e76 0x162409a813700d2) (w 0x20843f88fd11162 0x1c1416286790182 0xbae174888f05a2 0x624558826f03a5)) (q (w 0xd5c434870f036e 0x99c73486730cde 0x3040e9ca7514a6 0x1f7440181430617) (w 0x187c12f41439092 0x57c69543158576 0xc7e1578692863b 0x159a193c7270a09))))) (q (q (q (q (w 0x36ac127413d827a 0xaf605982bc849f 0x1e3a134c18504d1 0x1bfc6ae432b86fa) (w 0x1c0469b433186f6 0x26ec03281d68667 0xcd606f831283af 0x97c16885af09d9)) (q (w 0x371219bc0b70576 0x95412d803b002e 0x1c3c0a0868d14ea 0x2dc21f86550572) (w 0xa2a19cc2d10df2 0x6b20dbc1b70b5e 0x1f943fd880101e2 0x1e44016877c835b))) (q (q (w 0x1dfc16486ad0f06 0xa5411f84cf0002 0x8e02e80210046 0x4fc294860b0f55) (w 0x5140bd84bd1bbe 0xae43a987390d72 0x8846fd87788517 0x1d32110c28b042e)) (q (w 0x1ffc3cc880708ae 0x195402e82390442 0x31744e7422185a2 0x1e0c0168699047e) (w 0xae435c87910efa 0x8843bf82c90d5a 0x4267802300ba 0x8e626088248443)))) (q (q (q (w 0xbbc0168bcd0ef1 0xa54024823f1352 0x8c003800504d2 0xb2435680f1030a) (w 0x852134c001099e 0x1eac3bc82e31d8a 0x9a405580c511a2 0xb2432a86ad070a)) (q (w 0x614011800105a2 0x8847d1828b81e2 0x133c3c1877d06de 0x17414580da8443) (w 0x9a2177c5c909a2 0x9a617182ef018a 0xdbc134828b1031 0x1e0c3be84d10002))) (q (q (w 0x34ec3c34269899e 0xa2e2d485270f02 0x85c177cc410409 0x7c0b2828b068f) (w 0x8fc016428b89a2 0xc1405582950f22 0x8843c1828b1f46 0x241c02e8d470caa)) (q (w 0xb2435682e9111e 0xb600084cf04d2 0x2cc4718c8d0f31 0x6b46e4830506ea) (w 0x1b940168f130ff2 0x1e0c02e8d470caa 0x7c268822104d2 0x1aac3c8402d899e)))))) (q (q (q (q (q (w 0x265c14c86e10efe 0x84c0d48217045a 0xb43bc817f042a 0x133c02e878301e2) (w 0x1df411080230002 0x1e0a110c2a7005b 0x9a63be81f983f2 0x351c32a81f90afd)) (q (w 0x133c02e86e100ba 0x1e5a0fcc2210002 0x7e4145c7e71f26 0x88402e8d470caa) (w 0x58a0fcc77909a2 0x2bac2bc8295018e 0xd26002817f18f6 0xb20fcc02303f2))) (q (q (w 0x13c0b143518536 0x133c0028c7b06a2 0x8e013802d0046 0x195414586e10de9) (w 0x2ac011877905a2 0x133c268805d03f2 0x11da011c36f0442 0x1ca2013cacb093a)) (q (w 0x23403d85b90856 0x195437c87050e8a 0x3e8c1ff82d1058e 0x2f8c178817a805b) (w 0x23403d86410d6a 0x195437c87050ba2 0x214407282d10b0a 0x75411f802d1032)))) (q (q (q (w 0xa9c0628c8d052a 0xafc2688001001a 0xdbc0c2850b0046 0x9f47c9402d87fe) (w 0x16e2072c8190f56 0x1a7427e85b30baa 0x1ec326864b0e3e 0x19541ff842b011a)) (q (w 0x1d1416887050df2 0xafc0068287058e 0xb4072850b0046 0x3e8c00084d106de) (w 0x13e4293851e801b 0x173411f85b503ba 0xa9c0628825052a 0x19543a28f930f3a))) (q (q (w 0xae416882c70ea6 0x400688271016 0x133c1b7818509a2 0x18bc0928524801b) (w 0x1e0a014c1850052 0xb4471b87051eba 0x37e416c812501be 0x2e2c4cf899703d2)) (q (w 0x1abc014829504a2 0x133c00687790cc6 0x360c2802309a2 0x512014c66f025d) (w 0x2b4c27b813710b2 0xa0c06f81090aa6 0x267c10b827f16f2 0x8c41b7801f19a6))))) (q (q (q (q (w 0x61413080ab0b7a 0x340578023099e 0x1b8446d402d80ba 0x38644ee8a31139e) (w 0x44c062802d039e 0x3413080af0092 0x1402e818506de 0x36011801f099e)) (q (w 0xb606d8f9d03a1 0x227c06f89a30b61 0x1be43a2802d0626 0xb1416882c70cf2) (w 0x1742828091053a 0x1b84031402d83ee 0x17405580c51882 0x169c71f40c589a2))) (q (q (w 0x1a5c10b8201040e 0x6a42ad82c5084a 0x2bc08981650a0a 0x133c02e82610122) (w 0x13440068023003e 0x16a477240e5818a 0xa5425a8b8b033e 0x314011801f00ba)) (q (w 0x6a426882c50d2e 0x59462082068227 0x145fe81a90226 0x394162869704a6) (w 0x44e268800d099e 0x12c0a2812702f9 0xb411f85f10b3e 0x3ddc0cf82a31126)))) (q (q (q (w 0x1402e8113039e 0x3140fb80230002 0xb1c3a282b90d72 0x133c07284d1001a) (w 0x419584208227 0x3940628295047e 0xd1a062c00d099e 0x5f626882c50d2e)) (q (w 0x1344162869705dd 0x73e2688c40830b 0x169c0f88c6505a9 0x73c10381a910a6) (w 0x3140b2817d030a 0x1a5c011801f00ba 0x44c1508113058a 0x8c26884cf000a))) (q (q (w 0x31600680e504a6 0xa841538e730059 0x39412980c51a86 0x133c2688023001a) (w 0x8fc234402d800a 0x6e46c982950f06 0x1d14016877902fe 0x8c2828091058e)) (q (w 0x10d2062c4cf001a 0x3e740558295047e 0x3e8c3c580a102fe 0x1be414e802d0ef2) (w 0x1d14174888f05a2 0x13442828091058e 0x3146a184cf001a 0x2ac19a40e58046)))))))) (q (q (q (q (q (q (w 0xa6414a82d70dc2 0x8b40b18b8b04fe 0x44e0bf805d0426 0xa542f8825119ad) (w 0x350c07281130042 0x340118001018a 0x86016877902fe 0x32ec45082530b79)) (q (w 0xb43bc817f0042 0x133c2688023001a 0x174370400d800a 0x2d1c2e5862a8043) (w 0x125c236402390f6 0x31624884f4805b 0x1f72072c34107dd 0x7a416c41139d4a))) (q (q (w 0x32040e4417d83c2 0x61606f8c6282ff 0xa0e4c4910c71 0xac03184c100da) (w 0x1f920e7c2d10caa 0xa3a0eac7fb01e2 0x1aa412388db03f6 0x2c403c41dd858a)) (q (w 0x5060a087a88163 0x78614182770211 0x28e051892d0b11 0x20a20fcc165051d) (w 0x32b410a42019e06 0x4d451242218426 0x9de25e880684a3 0x97a13fcca30789)))) (q (q (q (w 0xb8c2e4428b847e 0x6640d085228543 0x11041ab81508333 0x5462528deb1f7e) (w 0xc4a0d0c3390501 0x5c1b642ef81d6 0xcbc1c14015802a 0xd140ec81930aa2)) (q (w 0x271c16e81b500c2 0x1b2434386cf1032 0x19a43358be905b2 0x14434f80f70352) (w 0x1f9c40580df0216 0x1d5c39782b90ec2 0x2142da83f9058e 0xb240d984fb0b72))) (q (q (w 0x20646388b5a80c3 0x153c247849103fa 0xb7415c876106ea 0x3de40581a905b2) (w 0x1f4c031805d02ad 0x1a2400a8a9f017e 0x1f9c07b855103b2 0x1aa4397877901be)) (q (w 0x16e404283f9058a 0x18427d82c90366 0xd14226844080c3 0x191c36380bf101a) (w 0xe741c186d7099e 0x202c03085f70a8e 0x16d420a82d10df2 0x6cc27d85b9010a))))) (q (q (q (q (w 0x1042a340618592 0x5bc14b40f7807e 0xd14070851502ae 0x1b5c36d8647002a) (w 0x1441ce810b0706 0xb6c0d485f70a8e 0x3dc030823f0106 0xb4416386550eae)) (q (w 0x563f380df09f6 0x14630385ed04b1 0x1ff43eb831b0fd5 0x2ec21c801280c3) (w 0x15e02b8b888027 0x58c7b58d6518c5 0xecc24589948107 0x3e14241899481c3))) (q (q (w 0x37c1458c6282af 0x35d208dc0b70236 0x19473641b58302 0xc4c031807901be) (w 0x7f61d5816283b3 0x16140e780bf0005 0x115c0598238839f 0x17415087988473)) (q (w 0x1e742608dbd04b3 0x133c503857f0472 0xb4432a85810002 0xac69981ce8473) (w 0x1e6c3cc85cd011a 0xc0c3d4879d0f56 0x1344000828700ba 0xb4438286f90caa)))) (q (q (q (w 0x8e415f82b90d72 0x11da0e7c581099e 0x10ac385423985a6 0x1e6c5b680251f3a) (w 0x1e3c22b879d0f56 0x18c189830d002e 0xb4437c81cf1b7a 0x160426784d10002)) (q (w 0xfda178c29b039f 0xcae2c084cf0166 0x318a197c1d902c5 0x285406f816300ae) (w 0xb4432a800d0002 0x73c178832b054a 0x15c04142f18b02 0x9643cb82a50536))) (q (q (w 0x1eac1ff8b070f26 0xb4438282f10f3a 0x16042678001001a 0x28940134259839e) (w 0x1be41ff808d0d7a 0x195450a803b0e0a 0x1e0c031806d05a2 0x19542688a1519be)) (q (w 0x42bf84cf05a2 0x133c16886551b7a 0x96422584550b02 0xcbc74a8778804f) (w 0x20643f18d3f0162 0x2c619d84d10002 0x1de415e8e951069 0x23dc1978f9d0856)))))) (q (q (q (q (w 0xcec16886f90caa 0x2c47d183ff0d7a 0x1e0c4ca83ff0d7a 0x9c18b80df099e) (w 0x160412c8dbd039e 0x1de404787a2804f 0x10ac3cb806501be 0x22c40318313113e)) (q (w 0x1e743d5879b0f2a 0x36f41688655004e 0x133c268800104b2 0xd0c34d40278b02) (w 0xc341ff808d0163 0x112c0678825102e 0xbc50341cf88ae 0xffc79d85cd05ba))) (q (q (w 0x1ea43ce87ab0d66 0x12442688001039e 0x111400f813709ee 0xb4438286f90caa) (w 0xbe0138581099e 0x7540e7c4f50ff5 0x174792877a84b3 0xb14354849104b2)) (q (w 0x15c0c28f9884b3 0xa9414d87fb02c6 0x1244000805d001a 0x111400f813709ee) (w 0x133c01382d10e0a 0x73a02bc02f0b02 0x6164ca82ab01be 0xb6c16b836b0eb9)))) (q (w 0x74415881fc839f 0x6140e780df09ea 0x15c3bd825f047e 0x1244267813f04b2) (w 0x160400f813709ee 0x9c067802f088a 0xaf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072801),(1,17531416866987303042629638),(4,9298199468923451842674),(6,15100993671),(7,6491079259499060065912947464126474),(9,15090940903503591759895),(10,4178461136903845854133726464032795),(12,846849518568709254457613467720),(14,916148173254470455440685531186),(15,1843409),(16,12282167329),(17,7627032830268672713277070407041103),(18,563016481593114715),(19,83570601959456),(20,227051298832406),(21,1288079526508888075),(22,37783175050993312446283798),(23,136349643333721),(25,16980123835),(28,136903828775026),(30,12765664862993681342475),(33,2332739577330310856690096788619310),(34,4612194984013112729647),(35,842272646657949843),(36,1058472921126355058),(37,41875550224951558841021948405022597167),(38,8338910191807794069618),(39,136904298938537),(40,9298280537014675087475),(41,76171182126839185881825359),(42,824257147361607794),(43,83570601959449),(44,128657961517212),(45,1013413832557961330),(46,1581239),(48,67706930285913130943119382),(49,2147663886),(51,15033811097),(53,990912328101421083),(56,2877899250978160459782),(60,43433863675926),(61,1558295504352829451),(62,10552798666438186573843),(64,50032745381907),(65,6899893029368109441158),(67,4564076999280242113742969445769295),(69,29058588710),(70,12766687287315840753683),(71,1058448728514576526),(72,1017933375104016498),(75,124258908258418),(76,1121523313089830927),(79,1085496715094909101),(80,7261716727097430491967127309467727),(81,62266542416893019322269718),(82,626472924513526810933300887666),(83,1062978720179241074),(84,70730204155719028157448218),(86,1058470169796796589),(87,123707944304754),(88,856682315837020055570328641554),(92,8523413692131522830515),(94,9003020035245688717408),(98,121503753134106),(99,100617462112370),(100,13577366650333038239821),(101,73752518646206061589266546),(106,1085494515534733454),(108,136905640812658),(109,927847086555775009),(110,139104664068210),(112,1121516716289335410),(113,355820108649857053),(114,56630151036942),(115,563012631691485213),(121,1824007880823758854),(122,10552357351062059089934),(123,58830448975883),(125,134155586650226),(126,1135043460707270770),(127,1008919578779279507),(128,986391134678147211),(130,56523739202121217682391154),(131,3383607),(132,134154512908402),(134,981886985562406939),(135,43433863675930),(136,794657),(137,8855274924974552252467),(138,3394610782210772647958),(139,842266599142613106),(140,4243016879569929191446),(141,554653661265175396495839723545),(142,129208120270962),(143,842271545871089778),(144,292766963275612182),(146,15705333875),(150,134705409581170),(154,1288072925882269703),(157,35738087776285),(158,53332421337117),(160,1116976278525452321),(161,41210936123061253877660362694176997402),(162,175926222913568),(163,75264524642104469267742834),(164,563003285641371677),(165,123158188458017),(166,132504104444057),(168,1010265470147132341388369461270),(170,134155587002482),(171,1139547609620766901),(173,222104838832168),(179,343044507239979069757046205264418872975392),(181,1139540460714762354),(184,240184246083197128382076862482),(185,113648177610725984444514394),(186,12550840347),(189,4362567728),(190,102816216883354),(191,72544220164525770350649517),(195,7626485627223284985439337119621164),(196,1585320401323098144),(197,139104933027954),(198,767609269047080292743284875286),(200,15033630753),(201,891425031574052344718489616454),(202,563009333223759931),(204,127006882013353),(205,23021327190482545009671103527367329293533671284768),(206,67707889516555485279682582),(208,53332219977753),(209,139104664330354),(210,5111781309109910588076258746564648),(211,9150269661035786412057),(213,9003029023752843591794),(214,70730204092665332423458863),(215,1139543212648169648),(216,8671005642625155195053),(217,3416435),(218,70730683680988008283480206),(219,931024605758256128664122351638),(221,932341891634405515),(223,13208413754460270772303),(224,6936814367895350626616154926432262),(226,1292568831142920221),(228,9334597487985141751840),(229,1693419988130267224),(230,76171514199764864320782451),(233,2454453841690618017423472957014038),(234,981890284365807643),(235,2810190653144119289186262553892461140901101594),(236,842268243375947798),(238,34759015656392787746799631),(239,1098993770350174322),(240,14094344306),(242,8670987648018593210482),(245,30830486416546749686603786),(247,7121285473553672781938),(249,34760380886610822390087702),(250,5111761502371956351913612400763050),(252,1396207697397170198),(253,3288653839),(254,7121285484550198460576),(255,5050889501762491855947771490811993),(256,1035951072483262497),(257,235859404849174),(260,6899906534668695027826),(261,4206321569050722230304),(262,130872677099357080977145878),(268,12214075418),(269,14020088509751603241019),(270,102816485294234),(271,20771520163811004558456401839370944518),(272,98967791911054),(273,120409006768281),(274,1711436585662906428),(280,102816619585650),(281,1585403414786474016),(282,616566986015761323223952982169),(283,102816350888050),(284,3858335208039200033559709170444824942475362314),(285,8634112154473641828406),(288,100617327632498),(289,175926223011872),(294,72846414644858892733243561),(295,86446239720631720074551310),(296,5800994477121884815739360502792210),(297,15436898419),(298,1585320400517333017),(299,69521499588938100039286937),(301,53332488683552),(302,9298276030116244635762),(303,3691397142),(304,842273746773524594),(306,97863179329587),(307,3579064711049474424854),(308,8043618154391894614048),(310,13208337187768711716887),(312,46524866334467123999770030479937454086),(315,1116998270905679905),(316,29319845736440270149648410),(317,69521536180647134709375055),(318,287),(319,12323478933583866413070),(320,5906153527),(322,35738087587869),(324,20805238822),(325,12012937238),(329,14698365084),(331,1581110),(334,8634112174270958166118),(335,10552596058890377289760),(336,68723839295520),(347,409872651369660486),(348,413),(349,8121122904),(352,96725503838561265414234137),(353,1292599620019126304),(354,432),(355,420),(356,416),(357,3579064710499718578191),(359,594280739175979848784586031272),(360,428),(361,37388756518826913407556668438549250058),(367,481918149437284378),(370,12987052816778656350240),(371,213858971246598),(372,424),(373,326708461203562708555834724893546168901650),(374,74962256293718161978941609),(375,50029926727699),(379,175934745837600),(380,1139547609016713330),(384,71031291772857637833588850),(385,16643727385),(386,10551947481162623344662),(387,4543799549296868530311897505554458),(389,299615947471999269705013788698),(392,124259109585010),(393,2147696662),(394,7748177509190992322582),(395,2147696665),(397,292766415063351318),(398,8634098645877877235881),(399,869293695874343065),(400,1099002568523808882),(401,517970588104065103),(402,37783175050993310500126742),(403,72846267156486791007436975),(404,70730646958599258543751206),(405,837753099547574297),(408,60149737269758787654810196241998233606),(409,517972787999858726),(410,10402136086),(411,544998782736457753),(420,6863013050369096925319),(421,69823804965941435027308682),(423,53332220182560),(429,127247965928060373904539670),(438,517972787932479526),(439,1499200),(440,7859263322892843270280),(443,846779544618819698),(448,1558304301049856011),(452,950373334587629714),(456,1058470171944280203),(463,9298276030114096889970),(465,15200626076826045120544),(467,53332488618016),(470,846779546565165170),(471,206716307144729),(472,68727262249052),(473,1121511768487010418),(479,6774587279018832520536411041497158),(481,8338874179505261527154),(484,32989308665882),(494,103371201177185291807932438),(499,1008919579114192929),(500,132505379938511),(501,8892389116445841547433),(502,8855495628299160641650),(505,7708172341677700124820318760296474),(512,9335110974215340597362),(513,4243124977508542398470),(516,1017933924591100018),(518,1017933374499733618),(520,4206321569050722041878),(526,11878801440),(529,121510330515570),(531,8634008573885799587975),(533,563013182521303119),(534,436899747497205792),(536,67707889516590671866576951),(537,436899196801646618),(542,12618608887593540714578),(556,12987052816778052313120),(557,32989308600346),(558,8486322025807343861928),(560,136903761952921),(566,34760196396652087828807702),(567,12987642871347533324320),(574,71032915225963657721593970),(579,1058472919582482546),(591,67707889196797712176250902),(592,1099007517198532722),(595,4612194978516896579613),(596,37480131907821365780611100),(598,1139543209829310579),(599,8121024600),(600,8670816494188309299314),(601,113812004331655),(602,8597025012095827361942),(604,103372308143979644079464536),(608,50031738748950),(609,139103053611165),(610,139101979648157),(611,124255217016946),(613,9187564043226246914162),(621,4685689757393953241241532473016346),(622,6936818041062914310258),(623,6936818045460960821362),(625,11806758476523107786784),(627,6936818041063652671602),(632,9298276019114752237646),(633,238048629882912),(634,63228093358106),(641,846779546498056307),(644,1139547610090717298),(646,136901479989416),(648,9335174024612338540658),(652,71032915207958055708082318),(653,8670811984542576214173),(656,8892371088303369560179),(661,124257364779122),(662,1058473471284396146),(664,56630755057686),(667,9187564045425672986799),(671,1950161454934532121),(672,50029926785038),(674,10552469938853652987918),(676,9150670557827942711496),(681,73752629304152505709879410),(682,8338923720201010036850),(692,11807055750386760032288),(695,1585333595798208544),(696,1396179110363324438),(703,86447494243346119155220512),(704,15033630809),(706,63779392675890),(707,8486434621845811880075),(708,1745010702),(709,9298244509318174605513),(710,623994324019996184319509495980),(713,5906153494),(714,103670001262959567227592736),(715,126449743421462),(716,563003285842649120),(717,5800991993382902780089209509265414),(721,132506990543017),(725,995415378242396298),(731,842273745968218226),(733,6899902032168378056819),(735,1121520566325100658),(736,1139547609687761010),(738,9334894770645156020338),(739,1139531664151781490),(740,4362567712),(748,1135026959375073312),(749,50031738748942),(752,37783138157505163483897870),(754,6863013050369298194547),(755,792301272364126094733240131590),(756,66526963695648),(759,74961665939322517894856736),(761,29079742750146929419105613692732178458),(764,1117015867520663641),(765,1080987069696376864),(767,8523377644640859275287),(770,74961665939339014528516128),(772,869297544165130393),(775,63225878470678),(777,63228026224662),(778,36574249231378683271897120),(779,9298023808194401697969),(780,9298240006267967332527),(784,14698266777),(786,569518311391452437524517347350),(788,6530440169056456851470),(792,8670811983992350548122),(793,508960090113040416),(798,1441214007528095776),(799,4464621025927824416800),(800,213856219643910),(801,1103511113872875695),(802,1139543212648005808),(804,123322756462633710919475270),(805,222652312666118),(806,224851335921670),(807,224853617901608),(808,3449143),(809,136352328196128),(810,3514655),(811,6774564996098088472188366568480786),(813,8486344547104082747565),(814,9187564043225642967215),(815,12684107808),(816,152283568488454),(818,3514649),(819,3547417),(822,15033868321),(823,3383583),(826,8670987641970541060266),(827,66528037625953),(828,3547423),(829,1117024664016519257),(830,353),(831,1040432131384664214),(832,869290946625511577),(833,1117015865373171770),(840,76171477202630144535486489),(841,7121253956603356618905),(843,3547439),(844,1441220604597854256),(847,27202970889757340920266758),(848,8670839012187721556136),(849,1022413334291767411),(850,8892389088408227872910),(851,571990564581874916085284012147),(852,3547447),(856,616563962446658030561131806872),(859,9298276029017134923869),(862,5503500310),(864,3547457),(865,3187015),(866,1085495065290580110),(869,9298280536464919437427),(870,896306371617738378730550288463),(872,1139539913039290541),(878,4464548965583463874592),(879,544997683828891680),(880,12886147105),(881,3481935),(882,3514703),(883,1747449987975569480),(885,1135043460572610649),(886,186372858675272),(888,126035128894307208792604731),(889,3579064712152207597590),(891,1135026959375007776),(892,3514711),(894,3383643),(898,3514715),(906,1099002568523849842),(909,15975668589031088979990),(912,1950120765420855328),(917,195171434831948),(918,198463056855046),(919,3416427),(921,1843290),(929,108203325485551235583762511),(934,66528037625944),(939,3449191),(945,846778493180565610976403079174),(947,3357681263619953197062),(997,9150639005139001606187),(1065,131954280636463),(1069,9150621011627119288416),(1075,103366643826715),(1076,3449209),(1077,72846488431799447537066016),(1079,1008908577555570715),(1081,157242376847374),(1083,119857237205085),(1099,1117024664621293736),(1102,1053962173196869770),(1103,1288072927291637782),(1107,8855419025868775497821),(1112,1288079525166899232),(1113,10551974509357860085815),(1115,86447494243346117275418638),(1116,10551974509357860085774),(1118,15033958433),(1121,138555110105300),(1128,1288072927291588630),(1130,1139543212648169641),(1132,1139543212648317130),(1133,4362469408),(1135,106114416181401),(1137,1085496716772851885),(1138,3514721),(1142,1139516821281800360),(1143,102814874558598),(1147,1288072927291637785),(1153,12953419929),(1154,1040432131049119914),(1159,3449175),(1169,1040432131183337622),(1170,1117015865104736310),(1171,32039412254177976394047494),(1172,3416445),(1175,104581381537576552160452686),(1176,213310893555784),(1177,106114953085081),(1183,1058448729051619497),(1184,1062978718233223343),(1186,3416411),(1193,1085494517078286505),(1194,75264192533143952200892568),(1200,1035947768780996691),(1204,8634112177563386011744),(1206,9150670557827942449320),(1207,869290946961080462),(1212,1135030266030686301),(1213,129206173802669),(1214,1135039063399211180),(1222,71031328720404924974973062),(1223,932341339932188806),(1226,12550840474),(1236,8633913992245169733770),(1237,1085466478122492076),(1240,13208332681419029930031),(1245,103915594293390),(1246,96218677321870),(1269,8486326530506415587462),(1273,136355885326525),(1283,1116994972370542650),(1284,119310837670022),(1287,136905573990569),(1288,1135043461982658740),(1290,157232310468633),(1293,68727597850712),(1298,27506161805062804009533446),(1303,13356005721448725102666),(1304,1121528813870252208),(1306,3357681261970483920902),(1307,123709622419609),(1308,132502963167313),(1313,72544183090809514660061227),(1318,1139539913509396685),(1338,157233854021658),(1341,13208413754460270772294),(1350,1044962122311254216),(1351,1121530463808970968),(1355,1558296054712582203),(1356,6937411063155642406598052764311628),(1363,4243161012901758894102),(1367,12322934004627232383050),(1368,12987070831177367224352),(1369,1121528813870252205),(1371,34456525915544701768908806),(1372,1288079524898275357),(1373,1932107468168167494),(1375,74962256262181963698995232),(1378,27447713802),(1381,3099408830539973672970),(1384,12765709907790410670109),(1392,1441220604597854240),(1401,27506161805062803942424582),(1402,28110587807869520008265734),(1404,626464155262989651392824868886),(1411,1558314196654506013),(1412,1135026965348057115),(1418,25390357139784014084825098),(1422,100617394946201),(1425,12619077197076688879623),(1428,1504253408134668358),(1429,103375628089504463544025158),(1430,9298240006267967332491),(1439,846779546028187787),(1443,1540287703315791951),(1444,7708107968796173888456230609363004),(1451,106115422871725),(1454,188024206442515),(1456,1121523315976560841),(1458,1558308699096301594),(1462,222657211752454),(1464,1139547609687875765),(1465,66524815949856),(1471,1139539913106366621),(1476,842273747645841542),(1484,932341891634372743),(1485,14631010331),(1489,157233854021646),(1490,1085481872359006368),(1492,1139544860908806312),(1494,170427993694223),(1496,1540294300586934294),(1497,1540294300586934342),(1498,157234122432537),(1507,9335151511563211866289),(1511,13624508557),(1515,1058448728716075162),(1519,224854087524358),(1522,123709890822301),(1528,1085463729074946190),(1535,28723388481),(1544,1288079523354746894),(1546,9150670557827942441133),(1550,130304208887976),(1551,8043627195683057139855),(1558,1396179110363324454),(1560,1049465720260690092),(1568,13824811023),(1569,1504258905759932430),(1573,188022394601527),(1582,824256600088977543),(1585,102816283992218),(1587,1040455772562309254),(1591,12550840490),(1593,102816082657450),(1594,856730678146176996345218302044),(1595,1058442681065791503),(1598,9335169526511208620205),(1600,1139539913509036205),(1601,842269349196808334),(1602,6899893027718841974926),(1604,1135026963334570077),(1605,100616858042521),(1606,12282331289),(1607,5111711971772808855189187672096916),(1610,8264979100320718872634),(1611,1139543212648366256),(1612,86446239810705904330080278),(1613,9297978721614351261750),(1632,1058470170803527855),(1634,129205167055017),(1639,1040445325188653191),(1643,132503232192687),(1645,8265123232005697019962),(1647,981897980947316763),(1648,1085496717980590253),(1649,130303873360038),(1650,12987016787981905813536),(1655,9298244509318174744777),(1664,1117024664621359272),(1665,113261912113175),(1667,1121523315976298665),(1669,1058466322579603590),(1672,39216688545572550453213186462837874828),(1673,1116992773347287094),(1677,9298212975317508284491),(1683,128104850071694),(1689,11806479223652350337056),(1690,1049437680969285774),(1695,1135033563760001095),(1702,1035911485299933273),(1703,10552519497145680920598),(1707,103371422700243763445039126),(1709,71032878224387470448255144),(1720,1666395641519816795),(1722,8633913992245639692430),(1725,8043694750228364476572),(1730,19646963250823611354791942),(1733,8633913991145658105902),(1738,842269349196906635),(1739,106114550341785),(1740,13825630351),(1741,9298240006267967250602),(1743,8671010152272834715817),(1746,846779546028318867),(1749,119859250954267),(1754,7707909931336695836263705259753531),(1755,104575478007445987801645062),(1758,12215058455),(1760,7121285484549862850714),(1762,28110587830386968389304326),(1765,1504258905692782639),(1771,1008919572671488015),(1775,1035911484024561697),(1777,16711516313),(1779,1067480117562171565),(1783,1558357077675171899),(1784,8892375584756506886304),(1794,869291496649851040),(1799,8486524694388450672815),(1800,96768768688167),(1805,8523413689380864647334),(1808,103371201222221288081719318),(1811,1139543209359564969),(1817,119858981978135),(1819,129206173704365),(1822,13651108587333000847410),(1830,127558852329543),(1831,130304678666394),(1836,7600909834916786684038),(1839,1490967),(1845,238047958663194),(1847,27203745788116975902408719),(1854,131955220553809),(1857,16643792985),(1859,111834013960417611940257874),(1864,103371644061172647422713878),(1865,126456051843095),(1866,1121523314097250473),(1868,102816485367922),(1871,37480131907820815689252892),(1873,1053925883809448025),(1882,74962256293718160435437736),(1884,15033663521),(1885,116008678514822),(1893,74962256289195864613060640),(1906,11142914397693721042986),(1907,563016480385097760),(1910,13208337187767436369967),(1912,1035930174178779194),(1919,1067455928306188441),(1920,76171219020334487509377181),(1922,170431214968879),(1923,170432020308023),(1926,117580801586356887660675078),(1928,9150670557278186627245),(1929,1035941176878358592),(1930,856725237389638863760793190426),(1942,534854175943384603354314457224),(1948,12886179873),(1949,1558296054712647739),(1952,1135012669683630113),(1955,106114617417881),(1956,109412398870107956041179215),(1957,123158255607961),(1968,1040455772025577647),(1973,842272097640358027),(1988,1080969475833340076),(1991,139104060014760),(1996,1558308699163549722),(1998,12618090917005437296662),(2000,1085470876840091821),(2001,1843278),(2002,1044962122311278798),(2005,188024609194009),(2009,1040445325121503367),(2015,224306882355276),(2016,869298094256513184),(2020,1058448728514699406),(2021,3408064),(2022,12618554831199376441414),(2024,1080983769819512859),(2030,13892960409),(2032,131956429406289),(2041,9298239982621621100591),(2043,14630674515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e745f286cb0f0d 0x3e6458381270f26 0x1e743d5879b07fe 0x1be4382802f00ae) (w 0x133c268800105a2 0x9c09b84f70922 0x9e2228581003e 0x1fba017c4111039)) (q (w 0x1fdc3f88057810e 0x20c05741858002 0x174006829b0462 0x58a041c4cf009e) (w 0x73e0ec831302ea 0x3e8a0e8c17d0b4d 0x133c02780b3039e 0x96611f8264839f))) (q (q (w 0x9960b689b1051e 0x160418181cf0655 0x2c435e42bd8eea 0x1c14084808d07f2) (w 0x230c11f86550df2 0x344c25d825f05a2 0x9dc09c805d0f82 0x42678825102e)) (q (w 0x13dc248802709a2 0x11142c0801f026e 0xaf42258457019e 0x8601082bc8163) (w 0x2a5c79d81350ecd 0x1240a3818501e2 0x13c00f84f70922 0xb443828655099e)))) (q (q (q (w 0x3c41288a968273 0x111400f84f70922 0x91416887050caa 0xb5e399858084a3) (w 0x1df416b82511f45 0x4dc010877b04be 0xaf42258455019e 0x1ac45f240218b02)) (q (w 0xaf409b84f7015e 0x20c267804f003e 0x160401380b10042 0xaac0fe4251888a) (w 0x143c12c86bc83fb 0x94429387ff1e26 0xa340b281fd12aa 0xb1c11f86a90eae))) (q (q (w 0x134409f825f058a 0x133c02780cf026e 0x2c401080830ef6 0xaf42228581004e) (w 0x1d9c21b81348043 0x2c60788a971e76 0x27cc2db8ebb03bd 0x3405784df11de)) (q (w 0x2c4503802700ba 0x114c16886550e0a 0x1e74268879b0f52 0x13dc2488021099e) (w 0x11142c0801f026e 0x3c043c940cf857a 0x13e47a48ad10f4a 0x9c02480091d46))))) (q (q (q (q (w 0x111400f813709ee 0x13443cd87ab0f3a 0xb2439782d10e0a 0x42678021057a) (w 0x230c08441fd8b02 0xfe412f823f0846 0x7f46a683410d7a 0x1ea40678d131b7a)) (q (w 0xaf409b84f7004e 0x1e6c0008445003e 0x33e2c084d10042 0x2c43c9835517c9) (w 0x13dc248802701ce 0x111400f82bd026e 0x13443cd87ab0f3a 0x8416887050caa))) (q (q (w 0x7f62c08001099e 0x1e8c27c8f490f49 0x13dc0248009028e 0x111400f82bd026e) (w 0x13443cd87ab0f3a 0x1cbc01380cf009e 0x426780210592 0x2d5c37042518b02)) (q (w 0x9941d9877902c6 0x1e841a086bd07f2 0x20c6de877b04a2 0x1aa43ab81fd0f2e) (w 0x33c02782c5058e 0x9c15e80210f36 0x862c084cf09a2 0x69c2e68bb50951)))) (q (q (q (w 0x20943f483fd06ae 0x388424f8d5702e6 0x845d8843f0882 0x1d4c16886f90caa) (w 0x9e02e80b30572 0x12e46de833707b9 0x9c041c2d10df2 0x2ec441240278042)) (q (w 0x1dec05b8337019f 0x84013814b00ba 0x61a013c2d10df2 0x110424f83570b22) (w 0xae43a982d10df2 0x90c0ed80b3095e 0x142c1b784b9028a 0xae435c82d10df2))) (q (q (w 0xec00741458042 0x202c2a28a15030f 0x845d88e211d22 0x1be415c86b90166) (w 0x51416886650caa 0x516010808300ba 0x17401986910ef5 0x8401381450296)) (q (w 0x5160e4825a804f 0x20c40d3c2cb00c5 0x199400741c9902e 0xae435c82d10caa) (w 0x2854031803b06de 0x8416886550166 0x1f4c0d387d6801f 0x3c6de81c9066e)))))) (q (q (q (q (q (w 0x3e01384d30042 0x1dec19b81411061 0x84007814b00ba 0x11b42488af8801f) (w 0x23b4322402787fe 0x70c0534141895a 0x100423e81630af6 0xfe40ef4005800a)) (q (w 0x1d6c7d583af0b96 0x29e118853f0df6 0xaec2e4860d0f21 0x841b7814504b6) (w 0x2cc29841458f1e 0x11e405a80f28387 0x17741fd841b087e 0x1faa05ac27305c6))) (q (q (w 0x56c3a780b5014e 0x65c0ed82730c9e 0x236c2e486f90e0a 0x206c16884af0576) (w 0x1ff4418800f0042 0x179a05ac05d028a 0x1ae40cb81db00da 0x236c2e480630626)) (q (w 0xd2a079c2b9095e 0x12842048a4d0346 0x16269811d000a 0x2cc05380f30fd5) (w 0x8405a84d3101a 0x5143fe8831001e 0x2d602e814b00ba 0x349a0a2c0f103a5)))) (q (q (q (w 0x6bc64b896d079a 0x80c18a414b8ae6 0x65e3c7815b85a2 0x139a007c00f0042) (w 0x3a082c10505fe 0x3e05a877b016e 0x209c3a985cd02e5 0x20c30982b900ba)) (q (w 0x3c267878f0002 0x20ea05ac0b30042 0x1ffa0b9c8170386 0x1f620d7c7f90a62) (w 0x70e26887d30a62 0x11045708ef11f45 0x195437c86b90afe 0x133c01082d10572))) (q (q (w 0x197c25841c98002 0x6bc057800d0392 0x133c268804900ba 0x12401081c30042) (w 0x3c05a80b3099e 0x426786908393 0x74e010800f0392 0x74c024815b02e5)) (q (w 0x133c01081c9016e 0x20a0e4c00f09a2 0x133c010827700ba 0x4fc40441d3801e) (w 0x4010805d1436 0x8404181d3001e 0x377a041c00f099e 0x2cc06d81af0a62))))) (q (q (q (q (w 0x724041804900ba 0x8400784cf09a2 0x74e0ad877a81b7 0x1240b980db1b7a) (w 0x133c01081c90106 0x205a041c00f09a2 0x209442188510856 0x107c330809a81b7)) (q (w 0x344220801104ea 0x199437c803b01a6 0xc4c03182bb05de 0x1fa2008c10b05a2) (w 0x202c3fd80f3014e 0x16426784d10022 0x2d4010878f03a6 0xdba007c083001e))) (q (q (w 0x2d400781d3027e 0x3e05980210f1e 0x843c780b503a5 0x1dd4007805d1b7a) (w 0x243c0db843e801f 0x2aea008c8690ca2 0xcc202ccbff0c2a 0x20429884c109fe)) (q (w 0x195401582c90e5e 0xb4437c86e51646 0xe840e0402b86f6 0x1be41ab80170076) (w 0x164c189806304b6 0x184c24f881b05a2 0x96c6e2834e8103 0xc4c031803b002e)))) (q (q (q (w 0x20e16886f9087e 0x1ae40c3409b8b26 0xc4c03186650caa 0x184c3fd82d10572) (w 0x1e12053c0210166 0x8405384cf0136 0xa6c00740a78166 0x346286800e816b)) (q (w 0x122404b85bf0171 0x2e608e8487071a 0x4cc03e8e6f0fcd 0x1b0433c866715c2) (w 0x2cc12a82670e32 0x134c73e407d8292 0x8403e83d51566 0x1e442698471001e))) (q (q (w 0x194362877880fb 0x1ae4337813311ee 0x2cc007853315c2 0x1940da877881a7) (w 0x1ae4337813311ee 0xb8c069882d0c7a 0x1f440687eb0172 0x134c05980a7001e)) (q (w 0x67203ec791099e 0x62c2e081df0922 0x206c32681508173 0x23940ce8b0908e6) (w 0xc4c21f80850076 0xb4437c8441002e 0x8c463140d380c6 0x10fc1fc80b901a6))))))) (q (q (q (q (q (q (w 0xb4418986f901be 0xa9401080b502c6 0x2642cb40b5801e 0x84189806319be) (w 0x34104800f09a2 0x3c15280b5015e 0x203404184408133 0x2d616885310df2)) (q (w 0x2d440781a71051 0x3c15280d0816b 0x141488d8a8173 0xfe404182f91bae) (w 0xdbc21f844100fa 0x18c05a86f900ca 0x134c007802105a2 0x29c0598099099e))) (q (q (w 0xcd463140058172 0x29c05c80050462 0x171c6d540058166 0x67418980d30922) (w 0x1f40ba831680fb 0x97a03ec0b30042 0xec03682c1156e 0x195435c86a903aa)) (q (w 0xb1418980631f46 0x1dec05982d10572 0x3c135807d039e 0x170203ec005014e) (w 0x67406980998922 0x34608d87d68173 0x34412d8271069d 0x1be401d8441002e)))) (q (q (q (w 0xb4418980630cca 0x1f40b180b9000a 0x3c05380b30072 0x61c0ea40178042) (w 0x18c33286550d72 0x8416882b90626 0x3c00b81cf0166 0x11040418060802f)) (q (w 0x1f605982d10df2 0x3460b180e1001d 0x148c3eb81650115 0x14ec220833b0106) (w 0xb4416280b50df2 0x29c068800f0042 0x134c267807d0166 0x22e0108005002e))) (q (q (w 0x76440681a10fa5 0x133c03e808b0166 0x84002801709a6 0x1fa401687f6800b) (w 0x1c6c0b2828c802f 0xf3c7e48162805b 0x7a416a407d9982 0x6e46ca820f023e)) (q (w 0x6436186e68117 0xd3c37c8bb306ae 0x2caa00cc2d104b6 0x2ca425183db0dda) (w 0x96c1a7890f0dc6 0x6c2053c2c705d2 0x1b8400240b38452 0x36f4010809a800b))))) (q (q (q (q (w 0x346002878500ba 0x133c01086130f05 0x1740688dbd01a7 0x1c7401540e1800a) (w 0xc4c0ec8b6d0fde 0x11041a184c100f2 0x1492015c2c7121e 0x1e627c825903f2)) (q (w 0x18c41083bd145d 0x1e40158827103e 0x58c2658fa30ef6 0x110421f833b0556) (w 0xb1c39786a9121e 0x8402482c9058a 0x1402e8dbd0002 0x34426780e1009e))) (q (q (w 0x13043f6402b801e 0x3e8c1a0802f03b2 0x13c14082ab02c6 0x36f40e1800f01c2) (w 0x174267802b0042 0x1faa015c0d1000a 0x89c0d84017802e 0x13e0c8802a805f)) (q (w 0x1743bd80b701a5 0x37c2068c04f000a 0x34e01c85330556 0x1e2a017c05d005d) (w 0x1e43c487911e92 0x243c220843f0676 0xb14163872f0d52 0x1ccc0698fa30592)))) (q (q (q (w 0x2dc09b80210092 0x1402e802b0ef6 0x13c26780d10002 0x165c7d1400f801e) (w 0x1dec05b804f001e 0x1dd4010800500ba 0x3e78686e6800b 0x1a4098804101c9)) (q (w 0x2ca41ed8b470806 0x2fc33c890f0dc6 0xb1c174825b069e 0x861a08531058a) (w 0x19c0c0871b06dd 0xf447b0402b800a 0x2ac33f8e870442 0x19c0c083ff0056))) (q (q (w 0xd640f5402b800a 0x29d435e82ef0076 0xac49280c11746 0x19541dc82c50a16) (w 0xffc16481b305a2 0x1c6a015c4d50bf2 0x335c353404f8302 0xa8c33f8e871d6a)) (q (w 0xdbc02780ab086e 0x236a03cc00500ce 0xb1435487fd175a 0x2de16886551746) (w 0xb1403c89251d06 0xac26982c90366 0x19fc20e86a68057 0xdbc02780ab0546)))))) (q (q (q (q (q (w 0x1e6162800500ce 0x34603c8e5f0135 0x34405bc0b70fad 0x241203cc02b00f2) (w 0xf4410b8f610d46 0x19fc110816311b6 0x19c1b781810546 0x6405b40d1800a)) (q (w 0x2ac06880c10faa 0x1e41dc84d30102 0x12015c02b0a16 0x3460158079854e) (w 0x34e54782830d49 0xab40b186d118ed 0x32449840e1800a 0x3ce3e787dd05ce))) (q (q (w 0x92408984a70b35 0x84c0b2828f048e 0x14429380f3047a 0x195415c873902c6) (w 0x11c416286a905a2 0x18c03680650626 0x107463b40f38f22 0x19406980e101e6)) (q (w 0x3ce00282b500c6 0x3cc3e985710fcd 0x1e42079c2c50d52 0x1b40708bdf02a2) (w 0x200c3fc87e519ca 0xae438780d301e6 0x1415a82d10df2 0x34e03180650626)))) (q (q (q (w 0x14cc32e8fa51461 0x35d40b2828881c3 0x1aa400282ad02c6 0xad40318065058a) (w 0x3212069c0d3000a 0x19406980f3932a 0xad4189806301be 0xad411a40d3800a)) (q (w 0xefc672411b800a 0x153408d87dd07be 0x195c672411b8fa6 0x49407087dd07be) (w 0x30405d87d30236 0x111c22680d30872 0xb4437282b90e1e 0x13543c28471088a))) (q (q (w 0x1401580d100ce 0x386156800481a7 0x3840b181bd0419 0xb1404781d5021a) (w 0x37c2698005056a 0x46e03180650626 0xa3c12381f30fd1 0x3840b18d7502ca)) (q (w 0xc4c16286a9021a 0x206a099c06300ca 0x46c099413f90de 0x37c03280f3027e) (w 0x142c033831300c6 0x1401582b501a2 0x46e06984d30772 0x10cc5b289270261))))) (q (q (q (q (w 0x4c616887050caa 0x4ac086863101e9 0x19542a6813101be 0x30405f80bb05a2) (w 0x1b9c1bc847681eb 0xe0432686411f7e 0x1f5c22680f50fb6 0x30405d80bf1c66)) (q (w 0xee4269811b086e 0x1403382b501a6 0x34416887050056 0x3a5407987ea81a7) (w 0x1ff43eb833b03ba 0x26c2c980df00ca 0x14033831300c6 0x397c06980d10056))) (q (q (w 0x16ea015c8bd01a2 0x1bca047c08f1b32 0x5a035c26700d6 0x1f943e780c1004e) (w 0x5e3f486830fea 0x464878011019d 0x209a013c0650441 0x1fec35d8ae10ad2)) (q (w 0x460608aa70022 0x208204dc22d07d5 0xf3c71b40cf8dbe 0x3460de820f042a) (w 0x34e6408d9b0ce9 0x3d64bd83cf1375 0x10c33984f906b5 0x91c06083ff1162)))) (q (q (q (w 0x11e07c80468087 0x23a07ccc8d0009 0x1df40e38cc1091a 0x1a92047c0f904a6) (w 0x1dc00282990546 0x1de1c880050bca 0x2e8c74989250041 0x46e168865500c6)) (q (w 0x4ac3c7844f0169 0x2e8c08d87d28257 0xb4432a82190256 0x23c15f80770237) (w 0xac12984d51e22 0x1e3a03bc00500ce 0x5267f0812b8bd2 0x2a6203bc78500ee))) (q (q (w 0x33941ef83411652 0x5ce6f1800482a3 0x304616816902e1 0x3a435487870ef6) (w 0x2e8a074c219058a 0x1ffc3ec8e9303ba 0x5ca0b4c2d10caa 0x14033807719c2)) (q (w 0x1e020b8c02b04a6 0x1dc03c808f01d2 0x14033802b09aa 0x1fac78387d6811f) (w 0x7d20c3c2c50d52 0x61c04781bd1902 0x14033807700f2 0x23e015817104a6)))))))) (q (q (q (q (q (q (q (w 0x12045b88cc502c5 0x23c0568cc10c32 0x19c26a807702e2 0x1de0158253000a) (w 0x3e2047c67d08dd 0xac056c25319c2 0x3e3a0b8c00500ce 0x15cc46c83c711aa)) (q (w 0xac129807719c2 0x5a0c3c00500ce 0x304192401789a6 0x9e20c8c9250dd6) (w 0x64407880111936 0x443ea419187fe 0x134c00b81910bf2 0x5cc0c3817100ee))) (q (q (w 0x19c015825319c2 0x3042604011800a 0x206c3f587d702e7 0x1dc2698011030f) (w 0x31bc03e401182e2 0x1dc6708011038e 0xac129800500ce 0x5c615180048023)) (q (w 0x2492069c1bd01a5 0x2fc098419182e6 0x6440788aa70176 0x209431f88208263) (w 0x5c09887fb0bf2 0x3e426983b90a9a 0x94c03b801101a6 0x4c600280670056)))) (q (q (q (w 0x18c1a280ef00e1 0x1be4221831305de 0x1fb43e782d10182 0xffc002806703ee) (w 0x440698de280e3 0x19c015825300ee 0xc6a098c131000a 0x1fec3f487d51c66)) (q (w 0x134c0988186833b 0x1dc00880d301f2 0x14033802b04a6 0x1f47c486748263) (w 0x440698131038e 0x94c002806700ee 0x1a0c01040118056 0xac3c340778fce))) (q (q (w 0x310c51c851280fb 0x13c410d40d38682 0x1f403b80d30ff2 0x79c0b28bf100ca) (w 0x30543c8856b19c6 0x1b9415c876118fa 0xac163875705a2 0x1403380f90452)) (q (w 0x19429386c480fb 0x8a41a080d30a26 0x14153807c8263 0x2b147df407d8f0a) (w 0x61e00c81f30866 0xb440c387050701 0x258441a87ed01e2 0xee4008802b103a))))) (q (q (q (q (w 0x210a0d0c07d09a6 0x149c199881f1dce 0x1941e688b70b52 0x338c0f3816517e2) (w 0x8a42698c7d182a 0xb4432a800500ce 0x3e415380110056 0x6860d0800500fa)) (q (w 0x124416e82e30179 0x16cc27a85c90b96 0xb241ff813f0366 0x1ff43f589691036) (w 0xac03e84d30342 0xa9c60a407d8022 0x3e40028fa103e2 0x1e3a05ec00500ce))) (q (q (w 0x68622780f9854e 0x1403380ab0e35 0xac05e807c8363 0x2f60b487ec80fb) (w 0x2f403b80e9102d 0x113c6f1802b00fa 0x8b41264077800a 0x1dc72f80b481d3)) (q (w 0x201a03bc02b00fa 0x5c49285f91166 0x19546f1844f09a6 0x1f403b800505a2) (w 0x134c72f8080802f 0x5e03e801700ee 0x1b9409883331021 0x1de163875705a2)))) (q (q (q (w 0x1946218d0300c5 0x2f403b81650426 0x169429382d10dca 0x95c0f385a707aa) (w 0x19c00b815d0452 0x1f40158011000a 0x1dc26986f680ef 0xf541d384910c4e)) (q (w 0x95c0f381e30b4e 0x19c00b815d0452 0x5e03e802b000a 0x1de06081dd00c5) (w 0x5a63fe87eb0fae 0x29d200bc07d002e 0x5d63ec816302ea 0x18c06f806501e5))) (q (q (w 0x3ce1688655025e 0x143c0ab852700a1 0x10e4060823b02c6 0x1114163875701e6) (w 0x19c08d82b502ea 0x13541688655000a 0x30401087d280a3 0x14405a8e930237)) (q (w 0x5c03e80110056 0x4be114865a80a3 0x1f4002806700a2 0x7ca028c02b002e) (w 0xa0abc81d1d26 0x58c71e838104d6 0x30405d80bf0fb6 0xad407984371c66)))))) (q (q (q (q (q (w 0xafc00280670f1e 0xb240d982d10e0a 0x1f6a001c44f09a6 0x312c71980bb001e) (w 0xd1421d87050df2 0x20412d8fcd067e 0x134c0ab8003001f 0x19c09780510772)) (q (w 0x1be400b807d000a 0xe008802b05a2 0xe001807d016d 0x1b435e8b290805) (w 0x19ec40b8ce50682 0xb4437282b90e1e 0xc4c01d844d089e 0x18cc41b401780c6))) (q (q (w 0xa9c41d4051901e 0x1924672406d800a 0x205c1ef84390026 0xae4387867b002e) (w 0xa9c22782d10dca 0xc002844f00da 0x19dc40940138056 0x2afa00bc0510042)) (q (w 0xc0098017054e 0x3c32009c0050056 0x5e37380bb017e 0x19dc40180591041) (w 0x684002402189a6 0x6600c881c80b3 0x16400c802101f1 0x1400983b909a6)))) (q (q (q (w 0x20c2009c02b0006 0xa5200cc743054e 0xa9c42d40218362 0x8fc01081650652) (w 0x2034269881b1c7a 0x20ac414882d0032 0xb1400280130ffa 0xb1c3ab82c90366)) (q (w 0x4e008802b0006 0x1f7200cc11b0169 0x8640187f100ee 0x2d741bf8b151885) (w 0x2abc1ef81511652 0x100a02ccce50682 0x16e40fd803b0746 0x2e8c53a8c2d02de))) (q (q (w 0x1f9c27d803b848e 0x8402c88110fa6 0x11c400c8447089a 0xae438780bd09aa) (w 0xb4437c86e50caa 0xb1435482c90366 0x4c008802b0006 0x6cc089801c8033)) (q (w 0x22cc3f7401d8592 0x8640f87db1002 0x1c421680170981 0xec3ea401787fe) (w 0x8427d80170fd2 0xb4438286550572 0xb240d982c50d52 0x134c00e83b902ae))))) (q (q (q (q (w 0x4400180130032 0xf8c1a740178056 0x134c00e8017089a 0x4401580030032) (w 0x5e00981690026 0x20ec00cc2b501e5 0x1cb2010c0051d26 0x2e8c0c9816f00d2)) (q (w 0x20fc3ee84fb06da 0x841a0805916ba 0x19c2278447089a 0x195415c870f000a) (w 0x5c16886f90dca 0xb1c3ab84d508e2 0xac00980110006 0x2d408d80508043))) (q (q (w 0x1f4c00a8a748077 0xec010880f1022 0x19c0fb84d508e2 0xc1688655000a) (w 0xafc00980110056 0x30400c4003802e 0x9b40794015800a 0x1d5c3038a0f0a4e)) (q (w 0x35c200cc445058e 0x8ec00c87d50b96 0x14033878f002a 0x113c26982c90366) (w 0xee42698157002e 0xac00980030022 0xee42698157001e 0xac16886f90006)))) (q (q (q (w 0x4c05b80130022 0x2ac0274003917a 0x604633836f1d0e 0x6cc16284d1001a) (w 0xc2678ff70592 0x1dfc13488b6801f 0x15dc0e840119882 0x1408780df191a)) (q (w 0x1954000801f0022 0x3c3bc84cf05a2 0x13443c0800309a2 0xbfc4c640118006) (w 0x7542a08c8d0f62 0x37c3c587210ff6 0x34002810f00de 0x133c162800f0ef2))) (q (q (w 0x3e00180111f46 0x10645124011815a 0xe1c191858506ba 0x10432683990db6) (w 0x8fc6e580bf1886 0x1bc055807f13d6 0x343c3810f113e 0xb4437286550a9a)) (q (w 0x443bc800f0006 0x4600184d10f02 0x133c002817f1919 0x1c840ea401389a2) (w 0x2cb45c440179fa2 0x227c05589eb002e 0xb4432a82c5021e 0x447d180130ef2))))))) (q (q (q (q (q (q (w 0x133c000800f04a6 0x12007c003001a 0x34cc6c240119dfe 0x1f2c58481d5017e) (w 0x85c01f85a70022 0x37c03f8205040e 0x1de4087806f113e 0xb4432a82b90d72)) (q (w 0x13da008c2c50d2e 0x2f940a781cb088a 0x1449784f1102e 0x1344000801f099e) (w 0x1d4c38280110027 0x2a3429382b905a2 0x33bc0e681650302 0x1344000801f18ce))) (q (q (w 0x494001800d099e 0xffc15b4011801e 0x1fba00bc8271a36 0x1fa200cc42b0542) (w 0xae435c801915c2 0x640ea80a88033 0x134414e8341002e 0xc2678001001e)) (q (w 0x8a470881308033 0x1400c8c8d0372 0x1b9400784d1053a 0x44163875705a2) (w 0x13c2010c003099e 0xffc27d85b3054e 0x4002880b1022 0x12d2015c4cf09a2)))) (q (q (q (w 0x640698e4f02ca 0x13cc10b85a70b52 0x227c06f877f0156 0x843bc810f00de) (w 0x1b940d987570056 0xb2416282c70caa 0x7c008829d05a2 0x3c00184cf09a2)) (q (w 0x1fec21588008023 0x1bc102804b1fe6 0x1de416286970033 0x463381650302) (w 0x49400684cf09a2 0xc0088fa3001e 0xee15380a08043 0x1401d86cd0f11))) (q (q (w 0x133c7d1800100a6 0xd0400b82c70eae 0x134414e82c90e5e 0x3c01080111f46) (w 0x3e00184cf0002 0x1fda008c06f10e5 0x5e41387e31162 0x2e8c5b981fb0519)) (q (w 0x19543f188090182 0x8616286a905a2 0xee3ed842b0fa9 0x209c3f180c11f39) (w 0x1f8c14f8016807f 0xb4c1de84768083 0x1fa41ff808d0d7a 0x7546d582a1029e))))) (q (q (q (q (w 0x2e8c53a829f00d2 0x14020877b0182 0x1c1437c8001003e 0x19547d180110ef2) (w 0xc00784cf05a2 0x36c68380f28083 0x1f8c00b80210182 0x443bc84d10002)) (q (w 0x133c16886551f46 0x1040928003001e 0xef40a782388043 0x10ac04686bd0f76) (w 0x7c00283ff1572 0x1a406087050df2 0x1e0c16886551746 0x133c7d180410076))) (q (q (w 0x9ea01dc00f0006 0x209c422803f0042 0x1be400080410076 0x3e8c267800f05a2) (w 0x31427b400f8006 0x2ecc35e8445024e 0xffc16886f9026e 0x2d941cd84aa8043)) (q (w 0x21440788f3b0b9e 0x16cc13782a70496 0x1c7434e84fd0b72 0xd0c320864b0e12) (w 0x42c03d80210682 0x20647a083ff011a 0x1be432a84d7104e 0xb240d982d10e0a)))) (q (q (q (w 0x12741f2403b850e 0x87c37484770782 0xb4438286e50c82 0x127424d8aca8083) (w 0xd0c19e821f08ee 0xffc046802100f6 0x1c1437c8655003e 0xec3c1850b05a2)) (q (w 0x4268800f0a9a 0x1400184cf003e 0xd0401087828077 0x7c007803b0f0e) (w 0x13443c08003099e 0x1114309403b8006 0x2d94248812709ee 0x206468d83ff08ee))) (q (q (w 0xb443828137104e 0x2d9409480408097 0xd041a1833d043e 0x1be432a808d00f6) (w 0x1061ff82d10e0a 0x33bc0e685270025 0x104015880f0a3a 0xae43a984d70b1e)) (q (w 0xb240d982d10e0a 0x134401d804b024a 0x3c010833b0002 0x4e001801f099e) (w 0x3d840b280190ef1 0x10ac1a0883518ce 0x8419d80131f46 0x49400682c50d2e)))))) (q (q (q (q (q (w 0x1344007803b0096 0xc267801f0002 0x4e00184cf0f06 0x11dc2d9841915e5) (w 0x13dc38e849109fa 0x1ec1a184450c96 0xffc0108613011a 0x4dc4138819007e)) (q (w 0xb4438286f90caa 0x1dec06082c90366 0x3e741a1821e8033 0x184c1ac82d10df2) (w 0x3ac3c0802b87fe 0x13dc24884f508ee 0xffc0108613088a 0x3041688705026e))) (q (q (w 0x4c2a680190ef6 0x7c00084d1001e 0x133c3c18003099e 0xac7d140198006) (w 0x124427a847701d6 0x84309844509ee 0xb44382813707fe 0x7c00084d10096)) (q (w 0x643c18021899e 0x3c009877b0182 0x9e2001c003099e 0x1f5c49281411912) (w 0x3e001805d07fe 0x464009cc950229 0x36ac1ff800f0182 0x38cc08c87e8801f)))) (q (q (q (w 0x88c6d5800f0faa 0x14dc117809b0d42 0xc02e8005029a 0x61c01e85da801f) (w 0x1c143eb87cf021a 0x7cc09f401985a2 0x195400c80c114ea 0xa5c001401985a2)) (q (w 0x3d1c6d580128057 0x1401580c10086 0xffc26a83b903ee 0x25f42b240138006) (w 0x307c6bd851907a6 0x367c7a3816305e6 0x1401981c716ae 0x36ac08c402b8006))) (q (q (w 0x1743ea87e91c66 0xac0098f470006 0x1534001800509aa 0x3d1c002400f801e) (w 0x71c5ab8c728027 0xc00780130526 0x19b43498eb8801f 0x3c015c005055e)) (q (w 0x2e94702400f8006 0x54c157801f045e 0xabc304403b800a 0xaa4002403d800a) (w 0x1622020c003007f 0x1040b1822718ee 0xf46d5877b0182 0x133c00982af1f46))))) (q (q (q (q (w 0xc02e8005001e 0x17e415a8132801f 0x1400c8e330102 0x3c3c2850b00ba) (w 0x6626a83b90006 0x17417a81b90a05 0x237c00240438006 0x8ac70d404b8006)) (q (w 0x64021804b02f2 0xc007812509aa 0xc00982928033 0x13e02188de8097) (w 0xc00285210096 0xac4176404b89a6 0xa4c021804102c6 0x6426980130096))) (q (q (w 0xac0078003024a 0x29d478a40198006 0x12e157804e8087 0x1fa2027c0050006) (w 0x10c060860f0042 0x1c140278dab1e2a 0x134400982d10caa 0x1740078019099e)) (q (w 0x2e940b1400f8006 0x7c0028019855e 0x3e8c13e80108087 0x19c3bc805d009f) (w 0x146002800f0006 0x19c6cb82a90085 0x10e0018005001e 0x13e43f480250fe9)))) (q (q (q (w 0x3f041968d9b0ae2 0x1aa400083090566 0x1400182a9058a 0x45848d971266) (w 0x28c6d582a900ce 0x1de4021877b0182 0x1400786211fba 0x1fa2012c00300ba)) (q (w 0x84022c81f008a 0x28c7e88b09004a 0x18847ee87790086 0x1400780670002) (w 0x174028877b0182 0x370449940258006 0x1bc021c58901be 0x30401282a91f46))) (q (q (w 0x1de40338d970ef6 0xc02e8005001e 0x38cc18387d6801f 0xc02e83130182) (w 0x19c0018f471b56 0x3d1c1494025800a 0x140338003004a 0x140158066804b)) (q (w 0x144025802480a3 0x9600280670006 0x1dec06086811a9d 0x17415782d10caa) (w 0x942678003000a 0x446818c9880a7 0x14c3bc82d10caa 0x133c268800300ba))))))))) (q (q (q (q (q (q (q (q (w 0x840504053804a 0x58c01782b3003a 0x3e8c16387570082 0x14007803b055e) (w 0x1dec0608025099e 0x76001805d00a6 0x140a9801f0031 0x5b461687e88033)) (q (w 0x1aa47d186251f3a 0x1de416882c50df2 0x1743bd80c1003a 0x94267800f0006) (w 0xc002804b001f 0x1dec0608042803b 0x3e8c00e877900de 0x940a9800f0552))) (q (q (w 0xe001805d000a 0x1eb2007c2990009 0x38cc3eb87cf027a 0x766d583130182) (w 0x1f3c21882ad0fe9 0x1941274021800a 0xb8424c85f3038a 0x1403387ad124a)) (q (w 0x113c0a240259b56 0x9409d80c10f82 0x4ec3da40258006 0x4ec3db402f8faa) (w 0xab401780250fae 0x1dfc002800f0042 0x19e40138c108043 0x6043fa856f0e32)))) (q (q (q (w 0xa9c3f5800500ce 0x143f48cdb0f5e 0x8a46f385a6804b 0xa8c1108163079a) (w 0x1f02017c181000a 0xa143bf87bd0dbe 0x1ae405580288077 0x20b4170863d09b6)) (q (w 0x94017803b0f6e 0x1dfc6d584d50042 0x14153800500ce 0x1541cf4021803a) (w 0x8a428284270376 0x5c40b1809f18fa 0x19dc3e040258006 0xa614287b90f7a))) (q (q (w 0x9401482850f6d 0xa9c00280670c0a 0x8400e8005001e 0x17fa010c77f09aa) (w 0x2c45c80630482 0x35d4213806500e6 0x6041b7800301a2 0xb4432a800500ce)) (q (w 0x14007877d163a 0x206c01385da8053 0x3c3be81810052 0x1e2a013c00500ce) (w 0x1fb43fa86830e9a 0x189c37585d88053 0x189c1cf402f83da 0x6f460e82410a0a))))) (q (q (q (q (w 0xbc0dd82110016 0x176c032842d0922 0x1403382a302c6 0xb8c1a487850006) (w 0x172403280ab05ba 0x9401485db0982 0x2082014c00500ce 0x207441285f90e9a)) (q (w 0x9c00780250052 0xa6002806709aa 0x1ffc40386771005 0x3c01280290ffa) (w 0x1354013800500ce 0x9e11485a6804b 0x56a012c0790049 0x1fd434180298182))) (q (q (w 0x171a01dc0030f9e 0x166421687e30922 0xec26080b70182 0x1d8a020c19d0006) (w 0x1f7419d803707c6 0x354291852d1352 0xc0b18d3502f2 0xbc60e8210806f)) (q (w 0xdc0ae89bb0c4e 0x1f843f1849105ca 0x10b438786f9124a 0x19406080bf0b32) (w 0x2dc15c82d10866 0xec07885db0982 0x674020800500ce 0xb6354802c805f)))) (q (q (q (w 0x17ca01bc2e30de1 0x1adc2f082e300ca 0x14033800310a2 0xdc00b403b81e2) (w 0xc38c87110cf2 0x2ac418587e2806f 0x125c16188b08083 0x10e40487d1100e)) (q (w 0x12e06a83d112a5 0x22cc17186f10ce1 0x14e00189250dd6 0xdc02980410075) (w 0xde02180f10006 0xbe0108025005d 0xb941ab801b15e9 0x23942208c4b051a))) (q (q (w 0x165425280ed020e 0x1b7409086b90d7e 0x15ba00dc2e315c2 0x1bec38c8c4b08e6) (w 0x1a0c060830b005a 0x1fac3e787e50fea 0xee00280670006 0x14142ad8573059d)) (q (w 0xc3c06e815502d6 0xc0af81610b8e 0xfa2020c00500ce 0xc7407481ab0346) (w 0x31f40b1822d0296 0x1d343f040438006 0x50c0b980538fb2 0xdc02080430322)))))) (q (q (q (q (q (w 0x8426a800500ce 0xec078802f0006 0xbe01280b7004a 0x15bc1ab84130951) (w 0x1c642208c4b05ca 0x17e400d802d0df6 0x1f5471987e9104a 0x19c01787fb1036)) (q (w 0x94010810b000a 0xb601682c48037 0xbe060800500ce 0x1f3c3f280c10059) (w 0x1f8a016c00500ce 0xde2cc842d0132 0x131426184610a21 0xee00180050b82))) (q (q (w 0xde0018173006d 0x1063fe82a11065 0xdc3fd82a1104d 0x3840b1803b0082) (w 0x9400d802d0072 0x2e2010c0030042 0x1e1401b8e3303fe 0xb401080e102c6)) (q (w 0x14012801b0072 0xfc00dc8bd0006 0x6c02e801c8043 0x140338021063e) (w 0x6e00d80510036 0x98411080c3131d 0x140c0800f0966 0x154c5d4401d8006)))) (q (q (q (w 0x8600182fd01ba 0x113c33c8ab90f81 0x96c16285f9124a 0x57c0108979004b) (w 0x19c00d84d5003a 0x21dc012402d800a 0x19c00d84d5003a 0x1c1a01bcf39000a)) (q (w 0x17e4492847b1cd6 0x11ec0e588248077 0x1c3c38986fd10d2 0x21aa01dc03b0312) (w 0x172c01d86b7089e 0xdd41ca83890212 0x168429388bd07a6 0x333c0c185230b3a))) (q (q (w 0x137406f834d00ea 0x1dfc08e8105167e 0x3a64023802105f6 0xdc00d801d0a56) (w 0x19c00184d50096 0xbfc7d0401d800a 0x1354025801d02c6 0xdc00280670036)) (q (w 0x152c44e83d2803b 0x1d40c18523112e 0xbec59f84dd069a 0x8600183ed02be) (w 0xbfc01dcfb309b9 0x8400181630372 0xd340cc8b988043 0x59c06787fa807f))))) (q (q (q (q (w 0x22f401f85c50f1e 0x135401b801d0042 0x6c00280670006 0xc0af8104803b) (w 0x14156801c8043 0xe40c580a4806f 0xb740eb403f8006 0x4b463182d501be)) (q (w 0x6e40018f390c0e 0x1c6436084e28083 0x145c02084450312 0x3ecc3bf8f390116) (w 0x135401c81630372 0xdc01f89790006 0x740028067054e 0xdc42df403f8036))) (q (q (w 0xc00280cd1e5a 0xc26381168083 0x10430187148087 0x6e40218159006a) (w 0x19c001803902c6 0xfc5b0801b000a 0xdc0b181b91f66 0x6c03382a709aa)) (q (w 0xc00e8039000a 0x6e401d84d4806b 0x58c002806705fe 0xe400d803501c2) (w 0x161a00ec003003a 0x42404a8103191a 0x3a64282864317ae 0xc00281610a56)))) (q (q (q (w 0xeb407a8504806b 0xde0dc80030122 0x5f40f48da50205 0x6e401b858708ba) (w 0x141201dc03502c6 0xfe0018091127e 0xc6404a861b0211 0x2c180811f1282)) (q (w 0x3f2403a83cf183e 0xd40018505038e 0xec01f858702ba 0x168c30d839e8083) (w 0xddc18880fb07d2 0x8b45cc800b046e 0x10e001803f0b0e 0x1354005819f1731))) (q (q (w 0x14a023c00500ce 0x136445383f91896 0x17bc01280970df2 0x10c023823705a2) (w 0xfc2c38041009a 0x135479c80350076 0x6c00280670006 0xec26a4035803a)) (q (w 0xee00d800500ce 0x7400180350072 0x3a6417d8e0e806b 0x862020c0030a56) (w 0xdc27380df117a 0xd4020816305fe 0x14033801b003a 0xc0201bc00309aa))))))) (q (q (q (q (q (q (w 0x14147e4807511de 0x2f1c2e58eca8087 0x6944104047842e 0x26f416680470336) (w 0x2e6403a8217045a 0x63c20688bd0016 0x161c02181e50072 0xd426a8037007e)) (q (w 0x19c001801b003a 0x17141cf4047800a 0x10c0238007046e 0xdc01c803f0b0e) (w 0xd4020800309aa 0x14033801b003a 0x364016401d8f0a 0x14400d80030196))) (q (q (w 0xe4012402d803a 0x2d5c02e802d02c6 0x144001800500ce 0x6c00e803312f2) (w 0x19c00e80130f0a 0xabc01d401b800a 0x19c00e80130036 0x76149801b800a)) (q (w 0x1e3c22780830501 0x3c012c77b0182 0x22f4012402d917a 0x14156802c806b) (w 0x30445e8060805b 0xb6007802d0fae 0x8a42d383d50255 0x52400280671bce)))) (q (q (q (w 0x6c2698163117a 0xb63c28035005a 0x1dec3bf8111005d 0xb63c2802d00f2) (w 0x22f40b88025016d 0x1401682b5005a 0x3f84741806a804b 0x1e12016c8bd0efe)) (q (w 0x3c0b18f110292 0x134c0028067117a 0x14151801b004a 0x147138066805f) (w 0x12dc2e38b7f02c6 0xde00d80030526 0xbdc35f88e50465 0x2f3c04e812305ba))) (q (q (w 0x397c016848d1a16 0xa4c45e802f000a 0xee00d84d31fc2 0xb7403286290efd) (w 0x157c3138215041e 0x5dc24483c30ab2 0x397c01d802d000e 0x22f4017800500ce)) (q (w 0x12dc2e38b7f02c6 0x134c01b80030526 0xd2003c7850036 0x5bc5ef402d805e) (w 0x63414686ef08b6 0x1aa410b8449080a 0x56c35e82450caa 0x97c16882c502f6))))) (q (q (q (q (w 0x1f5c1718e5f0682 0x1fac414880d1062 0x1c3c8802d0ffa 0x140338003005e) (w 0x9400d84d308e2 0x58a016c079000f 0xab403382b50166 0x7fc2fd402f800a)) (q (w 0x11c40018005005e 0x1c016801b09a6 0x7fc298402f804a 0x397c01783e70402) (w 0x134c2388003000a 0xb400380250036 0x397c45e8410800f 0xb40038829101a))) (q (q (w 0x6c26984710006 0x29c3c84007804a 0x58c1a0844f18fa 0x19c00187870f1e) (w 0x4ac7f08471000a 0x134c3c0801b09a6 0xa8c14c80250036 0x104440b402d800a)) (q (w 0xbe05a844f1076 0xb645e802d0f09 0x29c22c83d71d3d 0x38c1a7825b087a) (w 0x1f3c49287e10682 0x30474987d10fa6 0xb4401786f911ca 0x6c26984710006)))) (q (q (q (w 0xb405b802d004a 0x8fc1fc8096805f 0xd04060825f0d7a 0xbc3bd83e70402) (w 0x1c2828003005a 0xb6012801b09a6 0x29c3e9402f80f2 0x1e4405a843b0502)) (q (w 0x7fc21e83f90a12 0x14142388003000a 0x1c01782d10df2 0xb4012801b09a6) (w 0x203410587d6800f 0xc01780071052 0x9400d84d308e2 0x3fc2db4007917a))) (q (q (w 0x40462e800b0186 0x1403380030462 0x69a005c01b09a6 0x1c0058e5f1d06) (w 0x1f4c2278028804b 0x134c0018025102e 0x1e14003800b0036 0x1400a8066804b)) (q (w 0x94003800b0ef6 0xcc0474007917a 0x140338013003a 0x12005c785000e) (w 0x1411180071e96 0x543bd401b8036 0x14033801b0016 0x1c015800700ba)))))) (q (q (q (q (q (w 0x1fe2003c00500ce 0x1c26884cf035a 0x1e44150877c8017 0x6e00380010efe) (w 0x13e4280872b0045 0xd042948a7b0192 0x1fd43f687f70f16 0x1c7d180010006)) (q (w 0x400180fc803b 0x39c3d64023800e 0x353c53a8e330f9e 0x195400b80031b56) (w 0x400d805d05a2 0x1de200bc007099e 0x1dec0608c991e8e 0x13441688655002e))) (q (q (w 0x1c002805d099e 0xa8c10440178036 0x1c0018005001a 0x5e432982128037) (w 0x320c01081630072 0x18c189806501be 0x5c00d877b0182 0xc00384cf015e)) (q (w 0x1de400d804e8043 0x2bc00b8021004b 0xe7a010c003000e 0x195414f85050516) (w 0x6c3bd80c105a2 0x8400b80af0082 0x8600180070002 0x7c09789ab064d)))) (q (q (q (w 0x540104029800e 0x1c057801b0ef6 0x5c01280170006 0x560038003015e) (w 0x3e8c3bc86550021 0x5c003803d05a2 0x1a008c01500ba 0x35c27b40158032)) (q (w 0xfcc11f84911246 0x116c1e489451252 0x1e2407882e31f96 0x143c187910efa) (w 0x1240008137003e 0xdbc0018007099e 0xfe40f040178022 0xc27b8445087e))) (q (q (w 0x4409b8007003e 0xb8c5a4878e8033 0xc046818505d6 0x1be432a8137003e) (w 0x4416286c105a2 0x134400084cf18ea 0x36d43f44021800e 0xbac0438800804b)) (q (w 0x162c012808d0042 0x13945f28c7506aa 0x4dc268801f0922 0x24a44a28049015e) (w 0xb4437c86551f96 0x133c00880030ef6 0x323a010c0070002 0x42413180890126))))) (q (q (q (q (w 0x1114508843f07f2 0x400f84f70032 0x1c00180af026e 0x847d140198022) (w 0xb4437c80c10032 0x92010c0070ef6 0x3e8c63a83550272 0x13dc0a3849117ca)) (q (w 0x24a401084670072 0x1dec0608fcb128a 0x4dc268801f000a 0x12400080af0022) (w 0x860018007099e 0x17c2d386171a21 0x3c15181630b06 0x162c5f284f7146e))) (q (q (w 0x4409b801f000a 0xc0248021015e 0xae0038001099e 0x234418280571fa1) (w 0x4dc00384cf0006 0x2fc6db402d8022 0xd54012802d024e 0x12442728be518ea)) (q (w 0x124057801109a2 0x3f2c49489450006 0x426782d10caa 0x8400b8779000e) (w 0x81c5218204805f 0xa8c680852302ca 0xac01784f71412 0x1403782c50d2e)))) (q (q (q (w 0x4409b84d1003e 0x133c024800b001a 0x5c3bc8003000e 0xb8c16f402b8042) (w 0x1f9c66f88191022 0x4268800b0056 0xc00384cf0092 0xa9c01080170ef2)) (q (w 0x322a005c0050042 0x5e0028171013e 0x214441e8a7b1095 0x1c26880011a7e) (w 0x15946f787828043 0x1c2678163037a 0x15ac0ca877e8057 0x13e401081710056))) (q (q (w 0x7400785f50642 0x2bc24884bb002e 0x1be47e589450006 0xae43a9873905a2) (w 0x426782c70eae 0x5e2a680070016 0x28dc00f85750a91 0x76002800708ca)) (q (w 0xedc688838f1cb1 0x1344267857d00be 0x7c27b8a37001a 0x140038011026e) (w 0x1400b800f163a 0x5e0038003015e 0xdd46e58a970fd9 0x7c26788e30f06)))))))) (q (q (w 0x150c1b94021800e 0x1401081630062 0x1e3a010c007003e 0xae3c58787037e) (w 0x17d419084f90042 0x124427284bb17ca 0x3f2c4a28003015e 0xb1c3ab82d10dca)) (q (w 0x341a98001099e 0x3c3bc800709a2 0xaa006c00b002e 0x284438a801789f2) (w 0x3c00684f7003a 0xc0088137003e 0x133c00582c70eae 0x6c0070002)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072801),(1,115),(2,152),(3,224),(4,9298199468923451842674),(5,15503720634),(6,9150643512037969682511),(8,32),(9,12953444509),(10,16174817460),(11,13208985781440459071567),(12,103372308153008837996494870),(13,12550856861),(15,1843409),(17,16644849842),(18,7707909931336695836297242579009626),(19,1085497266528444589),(20,72846267156475246135378095),(21,13208985781440458014799),(22,47524769207036846099781803780010795030),(28,136903828775026),(30,12953542831),(32,1035930730780549277),(34,579421831705478773444633354287),(36,1058472921126355058),(45,1013413832557961330),(46,1581239),(60,2039991),(87,123707944304754),(88,856740948776196382278403293243),(99,100617462112370),(112,2039989),(114,56630151036942),(123,58830448975883),(130,6899870505871676227698),(150,134705409581170),(154,1288072925882269703),(170,134155587002482),(194,39881586514533037213583163183854116922),(203,1116955385656696854),(215,8486430120988654436374),(242,8670987648018593210482),(247,7121285473553672781938),(270,102816485294234),(274,1711436585662906428),(302,9298276030116244635762),(319,12323478933583866413070),(320,5906153527),(325,12012937238),(354,432),(355,420),(360,428),(386,10551947481162623344662),(394,7748177509190992322582),(403,72846267156486791007436975),(472,68727262249052),(542,12618608887593540714578),(653,8670811984542576214173),(664,56630755057686),(682,8338923720201010036850),(708,1745010702),(709,9298244509318174605513),(710,623994324019996184319509495980),(725,995415378242396298),(810,3514655),(843,3547439),(844,1441220604597854256),(847,27202970889757340920266758),(852,3547447),(862,5503500310),(864,3547457),(882,3514703),(892,3514711),(906,1099002568523849842),(939,3449191),(1065,131954280636463),(1075,103366643826715),(1128,1288072927291588630),(1153,12953419929),(1172,3416445),(1186,3416411),(1207,869290946961080462),(1288,1135043461982658740),(1306,3357681261970483920902),(1307,123709622419609),(1355,1558296054712582203),(1412,1135026965348057115),(1485,14631010331),(1494,170427993694223),(1522,123709890822301),(1560,1049465720260690092),(1569,1504258905759932430),(1573,188022394601527),(1594,856730678146176996345218302044),(1647,981897980947316763),(1709,71032878224387470448255144),(1749,119859250954267),(1755,104575478007445987801645062),(1819,129206173704365),(1830,127558852329543),(1906,11142914397693721042986),(1910,13208337187767436369967),(1922,170431214968879),(1973,842272097640358027),(2001,1843278),(2021,3408064),(2024,1080983769819512859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xc25d85f502a9 0x1c52007c0070002 0x7600784f71422 0x133c0018023018e) (w 0x4dc0038001003e 0x347d140218022 0xc05780210a0a 0x1df2006c0070016)) (q (w 0x2c40d740218d32 0x1e4401087e50047 0x251426882170f06 0x1b0416886551f96) (w 0x343bd80c1058a 0xd54248800b099e 0xc057800117ca 0xa0c0aa4021800e))) (q (q (w 0x2c00f8021064e 0xbe0018007001a 0x58401780170b19 0x2c163875709a2) (w 0x2bc00084bf099e 0xc9a00bc0070006 0x2c003801f0042 0x3c27c802b001a)) (q (w 0x2c1638757002e 0x5e0038003015e 0x8640e83050fd9 0x30400384cf1e0a) (w 0xfe418a883a805f 0x13dc222843d0a62 0x7c0178779002e 0x1be432a813709a2)))) (q (q (q (w 0x2c16286a905a2 0xc006877b0182 0x1a6200bc011000e 0x337c40c8589175a) (w 0x1b0426887f90fce 0x426782c50d52 0x1c006877b0182 0x554141800e8063)) (q (w 0xc400b85050032 0x1be4006877b0182 0x1c00180af05a2 0x3e03c800d8016) (w 0x1e0c1ba8a970ef9 0xe40b18d5b1c6e 0x119c27b8491055a 0x4dc00f8005001a))) (q (q (w 0x1de47e589450022 0x1aa4001877b005e 0x3c1688655058a 0x5e0058007099e) (w 0x940c282e30045 0x8941d8856b004e 0x141463a81550b96 0x13440178779002e)) (q (w 0x1244156803902c6 0x2f941aa877b0182 0x14006846709ee 0x2bc0088137003e) (w 0x3f2c49489450006 0xb1435482d10caa 0x4267800b001e 0x2e0038fa3000e))))) (q (q (q (q (w 0x3932006c1351b6d 0x41413f81790a7a 0x1e0c00680df0252 0x3f2c4a280490182) (w 0x133c16886e50caa 0x2bc005801b0ef6 0xd5400880070006 0x1c057849117ca)) (q (w 0x3040cb400d8006 0x7c00684f7088a 0x2c00d877b026e 0xc0038011015e) (w 0x5e0778a34801f 0x5c40f80f70d3d 0xfe4042825d09f2 0x312c1cb833d0686))) (q (q (w 0x111451b845f0502 0xb4437c8049000a 0xc00384cf0002 0x148c02d8c30802f) (w 0x59419d821d05b2 0x3b94102827f0352 0x1b94268878310a6 0x162c162869705a2)) (q (w 0x133c0248001003e 0x13dc5f28003000e 0x1bc46880df002e 0x4dc00f800f0ef2) (w 0x195406082bf0216 0x2c00d877b05a2 0x440038003015e 0xaa007c0071f46)))) (q (q (q (w 0xa400782c70eae 0x6c26781e509f2 0xc00380af0082 0x7200cc00f0016) (w 0x133c02080190a0a 0x4409b8001003e 0x2c0018007015e 0x11d40724019801e)) (q (w 0x1e1c1a086bd0b12 0x1dec06084cf0f06 0xc057800b0036 0x763bc806f000e) (w 0x1c7d1800f0032 0x23440968866801f 0x3429c87790c0e 0x24168865517ca))) (q (q (w 0x6c3bd80c10002 0x7c002846709ee 0x58c02d8011026e 0x2bc00780e10072) (w 0xc003800b099e 0x38dc28d801c8013 0xe47b585ab02c6 0xc057800b01c2)) (q (w 0x3c23384f709a2 0x4409b801f000a 0x360048007099e 0x34282828b0aa9) (w 0x6c3bd80c10012 0x7c002846709ee 0x58c02d8011026e 0x2bc00780e10072)))))) (q (q (q (q (w 0xc003800b099e 0x52004c0071f46 0x2e00480050552 0x1943bc896f1205) (w 0x146d5858911a2 0x133c1688655026e 0x2402e877b0182 0x360038fa30022)) (q (w 0x23447e880451611 0x12400680130ef2 0x416886550006 0x2402e877b0182) (w 0x1c267800b1f46 0xb41828016801f 0x1de44688b09001e 0x124006810b0026))) (q (q (w 0x133c16886550006 0x1743bd80c10002 0x1c0058fa30012 0x3e00980088003) (w 0x81462185911fa1 0x5b4776806f11a2 0x3400787790042 0x3040058fa30002)) (q (w 0x1a5c16886e50caa 0x133c1638757058a 0x2402e877b000e 0x133c5cd85888003) (w 0x1743bd80c1000e 0xf43bc806f0012 0x2e00380091f46 0x2c0f780df0b11)))) (q (w 0x1dec00180c100de 0x3e8c01e877900ba 0x2400881370002 0x1400482b3000e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  intro h8 h31 h55 h59 h61 h72 h79 h92 h95 h107 h119 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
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
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088325 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1151 u31 31) u55 55),(R u43 Z2077 43),(R u92 Z3112 92)⟩,⟨(R u1 Z421 1),(R u92 (R u82 Z1328 82) 92),(R u111 Z2304 111),Z3496⟩,⟨Z664,Z1535,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3737⟩,⟨Z961,Z1872,Z2794,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1191,(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z497,(R u92 Z1427 92),Z2339,Z3574⟩,⟨Z721,(R Z1630 u31 31),(R Z2643 u119 119),Z3787⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z2904,Z3934⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4159,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1236,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3317⟩,⟨(R u43 (R u15 Z531 15) 43),Z1453,Z2371,Z3619⟩,⟨(R u15 Z784 15),(R u43 Z1763 43),Z2691,Z3832⟩,⟨Z1058,(R (R Z1982 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),Z3959⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1280,Z2265,Z3417⟩,⟨(R u15 Z620 15),Z1503,(R Z2459 u47 47),Z3683⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3873⟩,⟨(R u82 Z1103 82),Z2025,Z2994,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4078,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,Z2109,Z3177⟩,⟨(R u65 Z440 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u111 Z2313 111),Z3524⟩,⟨(R Z670 u79 79),Z1540,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3742⟩,⟨(R Z965 u81 81),Z1880,(R Z2802 u114 114),(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1212,(R u98 Z2154 98),(R Z3229 u128 128)⟩,⟨(R Z510 u66 66),(R u92 Z1432 92),Z2354,Z3579⟩,⟨(R u15 Z726 15),Z1646,Z2652,Z3794⟩,⟨Z1023,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4163,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1251,(R u43 Z2226 43),Z3323⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1471 u31 31) u61 61),Z2378,Z3637⟩,⟨Z793,Z1778,(R Z2697 u114 114),Z3841⟩,⟨Z1065,Z1988,(R (R Z2964 u123 123) u125 125),Z4030⟩⟩,⟨⟨(R u15 Z315 15),(R Z1286 u81 81),Z2269,Z3445⟩,⟨(R u15 Z630 15),Z1510,(R u111 Z2465 111),Z3689⟩,⟨Z926,(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3881⟩,⟨(R u82 Z1113 82),Z2043,Z3003,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4109,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),(R Z3198 u61 61)⟩,⟨(R u65 Z447 65),(R u92 Z1369 92),Z2329,Z3539⟩,⟨Z695,Z1546,(R (R Z2616 u55 55) u59 59),Z3759⟩,⟨(R u18 Z971 18),Z1898,Z2878,(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4139,Z187,Z187⟩,Z1223,(R u98 Z2163 98),(R u63 Z3267 63)⟩,⟨(R u15 Z518 15),(R u92 Z1438 92),Z2362,Z3595⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2673 u50 50),Z3806⟩,⟨Z1038,(R u98 Z1944 98),Z2932,Z3946⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,(R u43 Z2230 43),Z3333⟩,⟨(R Z588 u28 28),Z1481,(R u127 (R u111 Z2416 111) 127),Z3644⟩,⟨Z819,(R (R Z1794 u97 97) u107 107),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨(R Z1074 u81 81),(R u111 Z2002 111),Z2969,Z4035⟩⟩,⟨⟨(R Z323 u8 8),(R u18 Z1305 18),Z2276,Z3462⟩,⟨(R u15 Z634 15),Z1525,Z2472,Z3716⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),Z2768,Z3885⟩,⟨(R u82 Z1120 82),(R Z2059 u72 72),(R Z3015 u114 114),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4113,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1184,(R u34 Z2131 34),Z3220⟩,⟨(R Z483 u2 2),(R u92 Z1423 92),Z2333,Z3553⟩,⟨Z713,Z1552,Z2630,Z3764⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),(R Z2884 u55 55),Z3925⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1232 u72 72),(R u43 Z2179 43),(R u63 Z3271 63)⟩,⟨(R u15 Z524 15),(R u92 Z1442 92),Z2367,Z3614⟩,⟨(R u15 Z778 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3826⟩,⟨Z1051,Z1958,(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),Z1271,Z2240,Z3341⟩,⟨(R u92 Z603 92),(R (R Z1497 u95 95) u125 125),Z2446,Z3666⟩,⟨(R (R Z827 u72 72) u79 79),(R u34 Z1801 34),Z2732,Z3863⟩,⟨(R u18 Z1083 18),Z2014,Z2978,Z4044⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3467⟩,⟨Z650,Z1530,Z2488,Z3722⟩,⟨Z950,Z1860,Z2787,(R (R Z3900 u8 8) u72 72)⟩,⟨Z1132,Z2064,(R (R Z3093 u28 28) u59 59),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4075,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1153 u31 31) u55 55),(R u43 Z2080 43),(R u92 Z3113 92)⟩,⟨(R u1 Z423 1),(R u92 (R u82 Z1329 82) 92),(R u111 Z2306 111),Z3500⟩,⟨(R Z666 u79 79),Z1536,Z2525,Z3738⟩,⟨Z962,(R Z1874 u33 33),Z2795,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z498,(R u92 Z1428 92),Z2341,Z3575⟩,⟨Z722,(R (R Z1631 u28 28) u31 31),(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3318⟩,⟨Z541,Z1464,Z2374,Z3620⟩,⟨(R u15 Z787 15),(R u43 Z1764 43),Z2692,Z3835⟩,⟨Z1059,(R (R Z1983 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),Z3960⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z1282 u81 81),Z2266,Z3432⟩,⟨(R u15 Z621 15),Z1504,(R Z2460 u47 47),Z3684⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z3874⟩,⟨(R u82 Z1107 82),Z2028,Z2995,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4104,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1167,(R (R Z2112 u97 97) u107 107),Z3195⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u111 Z2315 111),Z3525⟩,⟨Z671,Z1541,Z2594,Z3745⟩,⟨(R Z966 u81 81),Z1881,(R Z2804 u114 114),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R u98 Z2157 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z512,(R u92 Z1433 92),Z2355,Z3589⟩,⟨(R u15 Z735 15),(R u92 Z1649 92),Z2664,Z3795⟩,⟨Z1025,(R u98 Z1938 98),(R Z2911 u128 128),Z3939⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4164,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1256 u17 17),(R u43 Z2227 43),Z3325⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1473 u31 31) u61 61),Z2379,Z3639⟩,⟨Z796,Z1782,(R Z2699 u114 114),Z3847⟩,⟨Z1069,(R u111 Z1989 111),Z2965,Z4032⟩⟩,⟨⟨(R u15 Z317 15),Z1288,(R Z2271 u107 107),Z3446⟩,⟨(R u15 Z631 15),Z1513,(R u111 Z2466 111),Z3691⟩,⟨Z934,(R u98 Z1837 98),Z2753,Z3882⟩,⟨(R u82 Z1114 82),Z2045,Z3004,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4110,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),(R Z3199 u61 61)⟩,⟨(R u65 Z449 65),(R u92 Z1370 92),Z2330,Z3540⟩,⟨Z701,Z1547,(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨(R u18 Z974 18),(R Z1900 u97 97),(R Z2880 u55 55),Z3918⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4140,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,Z1226,Z2166,(R u63 Z3268 63)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u92 Z1439 92),Z2363,Z3596⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1735 98),Z2678,Z3808⟩,⟨Z1039,(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),Z3949⟩⟩,⟨⟨(R u65 Z238 65),Z1265,(R u43 Z2231 43),Z3335⟩,⟨(R Z590 u28 28),Z1490,(R u127 (R u111 Z2422 111) 127),Z3651⟩,⟨Z822,(R (R Z1798 u97 97) u107 107),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R Z1075 u81 81),(R Z2007 u119 119),Z2971,Z4038⟩⟩,⟨⟨Z342,(R u18 Z1306 18),Z2283,Z3463⟩,⟨Z637,Z1527,Z2474,Z3718⟩,⟨(R Z941 u17 17),Z1850,Z2781,Z3886⟩,⟨(R u82 Z1121 82),(R Z2060 u72 72),(R Z3016 u114 114),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1186,(R u34 Z2134 34),Z3221⟩,⟨(R Z484 u2 2),(R u92 Z1424 92),Z2335,Z3559⟩,⟨Z718,Z1606,Z2636,Z3765⟩,⟨(R u92 (R u82 Z998 82) 92),(R u34 Z1910 34),Z2897,Z3928⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1233 u72 72),(R u43 Z2185 43),(R u63 Z3272 63)⟩,⟨(R u43 (R u15 Z525 15) 43),(R u92 Z1444 92),Z2368,Z3616⟩,⟨(R u15 Z780 15),Z1746,Z2682,Z3829⟩,⟨Z1052,Z1965,Z2947,Z3956⟩⟩,⟨⟨Z281,Z1273,Z2242,Z3375⟩,⟨(R u92 Z607 92),(R (R Z1499 u95 95) u125 125),(R Z2456 u47 47),Z3670⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),Z2733,Z3864⟩,⟨(R u18 Z1087 18),Z2016,(R Z2989 u50 50),Z4045⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3488⟩,⟨Z652,Z1532,Z2499,Z3724⟩,⟨Z951,Z1866,Z2788,(R (R Z3901 u8 8) u72 72)⟩,⟨Z1135,(R u43 Z2065 43),(R (R Z3094 u28 28) u59 59),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2089 u33 33),(R u92 Z3117 92)⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),Z2307,Z3505⟩,⟨(R Z667 u79 79),Z1538,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨Z963,(R Z1875 u33 33),Z2799,(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1200,(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z506 u66 66),(R u92 Z1429 92),Z2343,Z3577⟩,⟨Z723,(R u92 Z1643 92),(R (R Z2646 u119 119) u123 123),Z3791⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4161,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1247,Z2223,Z3319⟩,⟨Z546,(R (R Z1469 u31 31) u61 61),Z2375,Z3632⟩,⟨Z789,(R u43 Z1766 43),(R Z2695 u114 114),Z3837⟩,⟨Z1063,(R (R Z1984 u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z4024⟩⟩,⟨⟨Z300,(R Z1283 u81 81),Z2267,Z3437⟩,⟨(R u15 Z622 15),Z1507,(R u111 Z2462 111),Z3686⟩,⟨Z917,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3875⟩,⟨(R u82 Z1108 82),(R Z2037 u8 8),Z2997,Z4050⟩⟩⟩,⟨⟨⟨⟨Z88,Z4105,Z88,Z88⟩,(R Z1176 u95 95),(R (R Z2114 u97 97) u107 107),Z3196⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u111 Z2317 111),Z3536⟩,⟨Z687,Z1542,Z2610,Z3756⟩,⟨(R Z967 u81 81),Z1886,(R Z2805 u114 114),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z4137,Z139,Z139⟩,Z1215,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨(R u15 Z513 15),(R u92 Z1436 92),Z2358,Z3591⟩,⟨(R (R u15 Z746 15) u47 47),(R (R Z1656 u95 95) u128 128),Z2665,Z3800⟩,⟨Z1027,(R u98 Z1942 98),Z2912,Z3944⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1259 u17 17),(R u43 Z2228 43),Z3327⟩,⟨(R (R Z564 u79 79) u107 107),Z1478,Z2380,Z3641⟩,⟨Z815,Z1791,Z2700,Z3848⟩,⟨(R Z1070 u81 81),(R u111 Z1993 111),Z2966,Z4033⟩⟩,⟨⟨(R u15 Z318 15),(R u18 Z1293 18),(R Z2272 u107 107),Z3451⟩,⟨(R u15 Z632 15),Z1515,(R u111 Z2468 111),Z3697⟩,⟨Z935,(R u98 Z1838 98),Z2755,Z3883⟩,⟨(R u82 Z1115 82),Z2051,Z3007,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4111,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),(R Z3200 u61 61)⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),Z2331,Z3542⟩,⟨Z704,Z1548,(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨(R u18 Z982 18),(R Z1903 u97 97),(R Z2881 u55 55),Z3923⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4153,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R Z1229 u72 72),(R u43 Z2172 43),(R u63 Z3269 63)⟩,⟨(R u43 Z521 43),(R u92 Z1440 92),Z2364,Z3598⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1736 98),Z2679,Z3809⟩,⟨(R Z1044 u17 17),(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z3951⟩⟩,⟨⟨(R u65 Z239 65),Z1267,(R u43 Z2232 43),Z3337⟩,⟨(R u92 Z594 92),(R (R Z1495 u95 95) u125 125),(R u111 (R (R Z2430 u79 79) u107 107) 111),Z3661⟩,⟨(R (R Z824 u72 72) u79 79),Z1799,(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨Z1076,Z2011,Z2972,Z4040⟩⟩,⟨⟨Z345,(R u18 Z1308 18),Z2294,Z3464⟩,⟨Z638,Z1528,Z2476,Z3719⟩,⟨Z948,Z1852,Z2782,(R (R Z3895 u8 8) u72 72)⟩,⟨Z1126,(R Z2061 u72 72),(R Z3017 u114 114),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4127,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1187,(R u34 Z2135 34),Z3222⟩,⟨Z486,(R u92 Z1425 92),Z2337,Z3560⟩,⟨Z719,(R (R Z1628 u28 28) u31 31),(R (R Z2641 u119 119) u123 123),Z3773⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),Z2898,Z3930⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4157,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1234 u72 72),(R (R (R u43 Z2191 43) u47 47) u59 59),(R u63 Z3273 63)⟩,⟨(R u15 Z529 15),(R u92 Z1446 92),Z2369,Z3617⟩,⟨(R u15 Z781 15),(R u43 Z1751 43),Z2683,Z3830⟩,⟨Z1053,Z1971,Z2948,Z3957⟩⟩,⟨⟨Z283,Z1274,Z2261,Z3385⟩,⟨Z613,Z1500,(R Z2457 u47 47),Z3680⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2736,Z3866⟩,⟨(R u18 Z1089 18),Z2017,(R Z2990 u50 50),Z4046⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3489⟩,⟨Z654,Z1533,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨Z952,Z1867,Z2789,(R (R Z3902 u8 8) u72 72)⟩,⟨Z1141,(R u43 Z2067 43),(R (R Z3096 u28 28) u59 59),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1155 u31 31) u55 55),Z2096,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1341,Z2309,Z3522⟩,⟨(R Z668 u79 79),Z1539,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3741⟩,⟨(R Z964 u81 81),(R Z1877 u33 33),(R Z2800 u114 114),(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1210,(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R u92 Z1430 92),Z2345,Z3578⟩,⟨(R u15 Z725 15),(R u92 Z1644 92),Z2647,Z3792⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4162,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1248,(R u43 Z2224 43),Z3321⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1470 u31 31) u61 61),Z2377,Z3635⟩,⟨Z790,(R Z1769 u33 33),(R Z2696 u114 114),Z3840⟩,⟨Z1064,(R u111 Z1986 111),(R Z2962 u123 123),Z4029⟩⟩,⟨⟨(R u15 Z314 15),(R Z1285 u81 81),Z2268,Z3439⟩,⟨Z628,Z1509,(R u111 Z2463 111),Z3688⟩,⟨Z922,(R u98 Z1828 98),(R Z2751 u125 125),Z3880⟩,⟨(R u82 Z1109 82),Z2040,Z2998,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4108,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2116 u97 97) u107 107),Z3197⟩,⟨(R u65 Z446 65),(R (R Z1367 u31 31) u59 59),(R Z2327 u125 125),Z3538⟩,⟨Z694,Z1545,(R (R Z2615 u55 55) u59 59),Z3758⟩,⟨Z970,Z1888,Z2859,(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4138,Z176,Z176⟩,Z1217,(R u98 Z2161 98),(R u63 Z3266 63)⟩,⟨(R u15 Z517 15),(R u92 Z1437 92),Z2361,Z3593⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1719 34),(R Z2670 u50 50),Z3803⟩,⟨Z1037,(R u98 Z1943 98),Z2922,Z3945⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1260 u17 17),(R u43 Z2229 43),Z3328⟩,⟨Z572,Z1479,(R u127 (R u111 Z2411 111) 127),Z3642⟩,⟨Z816,(R (R Z1793 u97 97) u107 107),Z2710,Z3849⟩,⟨(R Z1072 u81 81),(R u111 Z1999 111),Z2968,Z4034⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1297 18),(R Z2274 u107 107),Z3460⟩,⟨(R u15 Z633 15),Z1516,(R u111 Z2470 111),Z3706⟩,⟨Z937,(R u98 Z1839 98),Z2767,Z3884⟩,⟨(R u82 Z1119 82),Z2054,(R Z3013 u114 114),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4112,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R u34 Z2128 34),(R Z3201 u61 61)⟩,⟨(R u65 Z452 65),(R u92 Z1421 92),Z2332,Z3543⟩,⟨Z712,Z1551,Z2624,Z3763⟩,⟨(R u18 Z983 18),Z1905,(R Z2883 u55 55),Z3924⟩⟩,⟨⟨⟨Z194,Z4154,Z194,Z194⟩,(R Z1231 u72 72),(R u43 Z2174 43),(R u63 Z3270 63)⟩,⟨(R u43 Z522 43),(R u92 Z1441 92),Z2365,Z3613⟩,⟨Z777,(R u98 Z1739 98),Z2680,Z3823⟩,⟨(R Z1046 u17 17),Z1955,(R (R Z2935 u59 59) u61 61),Z3952⟩⟩,⟨⟨Z244,Z1268,(R u43 Z2233 43),Z3339⟩,⟨(R u92 Z601 92),(R (R Z1496 u95 95) u125 125),Z2435,Z3665⟩,⟨(R (R Z825 u72 72) u79 79),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R u18 Z1081 18),Z2013,Z2977,Z4041⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u92 (R u82 Z1316 82) 92),(R (R Z2297 u47 47) u61 61),Z3465⟩,⟨Z643,Z1529,(R Z2487 u128 128),Z3721⟩,⟨Z949,Z1854,Z2783,(R (R Z3896 u8 8) u72 72)⟩,⟨Z1129,(R Z2062 u72 72),(R Z3092 u59 59),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,(R u34 Z2137 34),Z3223⟩,⟨Z492,(R u92 Z1426 92),Z2338,Z3572⟩,⟨Z720,(R (R Z1629 u28 28) u31 31),(R (R Z2642 u119 119) u123 123),Z3774⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u34 Z1912 34),Z2901,Z3931⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4158,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,(R (R (R u43 Z2193 43) u47 47) u59 59),(R u63 Z3274 63)⟩,⟨(R u43 (R u15 Z530 15) 43),Z1447,Z2370,Z3618⟩,⟨(R u15 Z783 15),(R u43 Z1754 43),Z2690,Z3831⟩,⟨Z1057,(R (R Z1979 u47 47) u55 55),Z2958,Z3958⟩⟩,⟨⟨Z293,Z1277,Z2262,Z3415⟩,⟨Z618,Z1501,(R Z2458 u47 47),Z3682⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),Z2745,Z3868⟩,⟨(R u18 Z1094 18),Z2019,Z2992,Z4047⟩⟩,⟨⟨(R u1 Z417 1),(R u92 (R u82 Z1325 82) 92),(R u111 Z2303 111),Z3495⟩,⟨Z663,Z1534,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨Z960,Z1868,Z2793,(R (R Z3903 u8 8) u72 72)⟩,⟨(R Z1150 u31 31),(R u43 Z2076 43),Z3111,Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
