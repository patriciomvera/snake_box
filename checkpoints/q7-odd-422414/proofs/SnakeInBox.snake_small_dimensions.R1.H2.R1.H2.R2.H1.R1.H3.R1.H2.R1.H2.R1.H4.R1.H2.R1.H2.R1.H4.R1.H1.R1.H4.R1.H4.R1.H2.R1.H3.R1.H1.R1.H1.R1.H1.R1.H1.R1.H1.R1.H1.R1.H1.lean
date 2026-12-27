import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 58827831861259) (lf 123709085573265) (lf 3162371)) (node (lf 113809185431691) (lf 11289920813158069854226) (lf 123709890977949) (lf 3342667)) (node (lf 50029859659795) (lf 11584834534455804051498) (lf 136905372803303) (lf 3391869)) (node (lf 53328528777241) (lf 58829174317131) (lf 1085497268139327664) (lf 123157785346106))) (node (node (lf 84122371432583) (lf 7315234859) (lf 1990875) (lf 3490065)) (node (lf 44533509398543) (lf 4094074931) (lf 9298167940976811278492) (lf 3318163)) (node (lf 102815008776331) (lf 33539064438813) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 160532187676712) (lf 1053962173263995018) (lf 13724936101522781667380) (lf 128656685744206))) (node (node (lf 9597722763) (lf 11142112670088899674150) (lf 53332287332377) (lf 3211559)) (node (lf 12013707411) (lf 11437260579666835947558) (lf 106390194929471083827036192) (lf 3391851)) (node (lf 121508719730843) (lf 1135011022027194524) (lf 139104127639725) (lf 113260167282716)) (node (lf 100616656707719) (lf 15906611405) (lf 13872528070710125199416) (lf 131956831289446))) (node (node (lf 918828892453732493) (lf 97318524526737) (lf 120960977551514) (lf 3211577)) (node (lf 48932092846103) (lf 11511025036863824265240) (lf 196819561537634) (lf 3391859)) (node (lf 86441664369572614550798350) (lf 1695879) (lf 1925295) (lf 131951999451166)) (node (lf 12416524455) (lf 1712209) (lf 139104597410012) (lf 12416524455)))) (node (node (node (lf 9799024774) (lf 102815948431499) (lf 132505178579089) (lf 3227907)) (node (lf 113810124972175) (lf 133602945179827) (lf 121510733389981) (lf 3457359)) (node (lf 50031738707987) (lf 103916399648939) (lf 136905372803241) (lf 3383707)) (node (lf 88521357631633) (lf 120410416455883) (lf 203417436708914) (lf 1687630))) (node (node (lf 92919001391241) (lf 90673421238059478307651596) (lf 133055538430098) (lf 3375389)) (node (lf 114908697043081) (lf 7852236853) (lf 6510338127) (lf 3473761)) (node (lf 120409073868939) (lf 68723570745373) (lf 1062978719843958954) (lf 131951059927056)) (node (lf 12081004712) (lf 6241755211) (lf 136905641320629) (lf 123159932829786))) (node (node (lf 11476787339) (lf 11879702699) (lf 66526963769369) (lf 3457325)) (node (lf 10182981059645284720658) (lf 101717107957927) (lf 123709823778976) (lf 3178861)) (node (lf 6936696433977169445004) (lf 4228309039) (lf 139104127393965) (lf 128653330300956)) (node (lf 127005338427527) (lf 1695823) (lf 136905574121656) (lf 136355146301546))) (node (node (lf 43432789811215) (lf 132503030800529) (lf 68725987057755) (lf 3473723)) (node (lf 101165338624136) (lf 136901614297257) (lf 15638257891) (lf 3539315)) (node (lf 10738720922) (lf 5973352521) (lf 1080992568866095278) (lf 1490998)) (node (lf 11879653513) (lf 53331750412305) (lf 1139544861982818492) (lf 11879653513)))) (node (node (node (lf 2617434119) (lf 129205167022219) (lf 132506252353681) (lf 3416479)) (node (lf 96217938911367) (lf 133602945163411) (lf 139103322218701) (lf 3359067)) (node (lf 120407194837147) (lf 103366643826858) (lf 1117020816129196200) (lf 3506559)) (node (lf 123705863954577) (lf 120410282221707) (lf 16309313715) (lf 1917034))) (node (node (lf 1138699) (lf 12685025453) (lf 7852499029) (lf 3473695)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 6375989279) (lf 3228003)) (node (lf 8043618171440365453450) (lf 103916399599773) (lf 62129722712109) (lf 113259898847256)) (node (lf 30239724199943) (lf 7315628109) (lf 1135043461982863540) (lf 136354072559706))) (node (node (lf 13624500363) (lf 11745452199) (lf 51133398212635) (lf 3457327)) (node (lf 954862087519248530) (lf 12349530278) (lf 63229100089443) (lf 3285391)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1135037413930401964) (lf 138548935098396)) (node (lf 1035927981531652230) (lf 1504253957957607438) (lf 2072701) (lf 138554572243056))) (node (node (lf 43433863536651) (lf 1466419) (lf 68725987057741) (lf 3350935)) (node (lf 17044376608787) (lf 833265998702641304) (lf 1892519) (lf 3252619)) (node (lf 1318945) (lf 1712329) (lf 13577380161132188991568) (lf 126456051843126)) (node (lf 8560118009301034123400) (lf 62127843418129) (lf 778303) (lf 8560118009301034123400)))) (node (node (node (lf 11208351879) (lf 1417261) (lf 1794261) (lf 3547567)) (node (lf 7600842271574581174410) (lf 1089971177462849682) (lf 139103053652125) (lf 3490139)) (node (lf 120407060603019) (lf 102816283967642) (lf 58830516477995) (lf 86871082516496)) (node (lf 123705863905425) (lf 129207314768011) (lf 66528306159669) (lf 2064508))) (node (node (lf 5033287691) (lf 8707709976289488486540) (lf 1745045) (lf 3195173)) (node (lf 1204243) (lf 12685058197) (lf 53332287299617) (lf 3408231)) (node (lf 85835946946058649289785356) (lf 139100905906333) (lf 13429788191944845393964) (lf 86871887822876)) (node (lf 10847144907794660253702) (lf 13758980237) (lf 2039929) (lf 131956428636256))) (node (node (lf 95118293082253) (lf 1450033) (lf 1558297154224209946) (lf 3424567)) (node (lf 30238650327059) (lf 66524279136297) (lf 15705358563) (lf 3482023)) (node (lf 18144022454287) (lf 1695945) (lf 1974479) (lf 119857371365406)) (node (lf 7046766631) (lf 14027448463) (lf 14020102025498824769596) (lf 7046766631))) (node (node (lf 43433863667727) (lf 32439284424723) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 32437539397651) (lf 33539064487979) (lf 62129454243881) (lf 3449251)) (node (lf 18144022437905) (lf 14027399305) (lf 16175177961) (lf 138550679928886)) (node (lf 58827831877675) (lf 114912858316945) (lf 8658067553) (lf 58827831877675))))) (node (node (node (node (lf 1138823) (lf 10994520702001000833034) (lf 132505178595473) (lf 3187075)) (node (lf 87420906365063) (lf 11289920815357093109778) (lf 139103053766869) (lf 3359055)) (node (lf 32437673615371) (lf 11584834534455804051482) (lf 136904835915977) (lf 3416479)) (node (lf 53328528777233) (lf 58829979639883) (lf 1990771) (lf 126456320278586))) (node (node (lf 110510650499207) (lf 4094042157) (lf 1794195) (lf 3522833)) (node (lf 82209907429036952849072140) (lf 7852171315) (lf 9298154428528259072156) (lf 3375457)) (node (lf 120407194820747) (lf 68723570860077) (lf 15906726059) (lf 123154966773776)) (node (lf 1417385) (lf 1053962173398212746) (lf 13724936103172250435636) (lf 131955220676686))) (node (node (lf 10403029131) (lf 11142112670088899674126) (lf 66526426865689) (lf 3326247)) (node (lf 12013756563) (lf 11437260579666835947542) (lf 123709890896033) (lf 3441003)) (node (lf 121508719763613) (lf 4228341815) (lf 139104396091597) (lf 119857237147676)) (node (lf 127005875314855) (lf 14832738445) (lf 13872528070710125068344) (lf 136354877866086))) (node (node (lf 1171471) (lf 132503030849709) (lf 1810525) (lf 3277113)) (node (lf 828750302635262088) (lf 101717107974297) (lf 1612345848116297766) (lf 3424627)) (node (lf 86441664369572614550765582) (lf 1892487) (lf 1892559) (lf 138549069316126)) (node (lf 11342766217) (lf 53331750412365) (lf 139104597409980) (lf 11342766217)))) (node (node (node (lf 1105927) (lf 129205167038635) (lf 132506252353737) (lf 3293443)) (node (lf 96217938911371) (lf 133603213615283) (lf 139103053766813) (lf 3490127)) (node (lf 87421711769747) (lf 103916399648923) (lf 136904835670185) (lf 3408255)) (node (lf 123705863954589) (lf 129206509478091) (lf 203417369460786) (lf 1785946))) (node (node (lf 110511187435657) (lf 11879686315) (lf 1744981) (lf 3359007)) (node (lf 114910844559497) (lf 12416622771) (lf 6510338079) (lf 3490145)) (node (lf 8043492070650799079562) (lf 11658900734476825231388) (lf 1941613) (lf 138548129792016)) (node (lf 1368103) (lf 7315497035) (lf 139104664576213) (lf 126458467762266))) (node (node (lf 13624270987) (lf 11879702695) (lf 66526426767385) (lf 3359023)) (node (lf 86321931657363) (lf 101167352135846) (lf 15101198496) (lf 3244397)) (node (lf 8117288054694580748428) (lf 4228309023) (lf 1135039063399416012) (lf 131951865233436)) (node (lf 127005875298439) (lf 44535523139599) (lf 16712106168) (lf 138554169589866))) (node (node (lf 43433863553039) (lf 797232803100295312) (lf 53332555816989) (lf 3506491)) (node (lf 101165808427144) (lf 136901614297241) (lf 1908967) (lf 3178869)) (node (lf 87971601793166) (lf 7047094345) (lf 1974385) (lf 113261912113206)) (node (lf 12416524425) (lf 62127843434513) (lf 1139544861982818492) (lf 12416524425)))) (node (node (node (lf 9597689991) (lf 837765199746654346) (lf 8265082710607389065360) (lf 3449251)) (node (lf 113810124955783) (lf 133603213598867) (lf 123709890863261) (lf 3391835)) (node (lf 102814874558611) (lf 103366643826842) (lf 1925227) (lf 3539327)) (node (lf 88521223381137) (lf 129206375243915) (lf 134156727894194) (lf 1966192))) (node (node (lf 2885787659) (lf 15906250925) (lf 6241820693) (lf 3490079)) (node (lf 7674638256168252850316) (lf 12685090997) (lf 1843297) (lf 3309923)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 68726792478765) (lf 128653061865496)) (node (lf 56628540203047) (lf 14027432139) (lf 1117027414004367540) (lf 138553095848026))) (node (node (lf 7453250302387237781643) (lf 11745452175) (lf 1558297154291458122) (lf 3506479)) (node (lf 17044108140563) (lf 12282380454) (lf 194620672491619) (lf 3375473)) (node (lf 8117414157133615890572) (lf 1745097) (lf 1135039063399170220) (lf 102265185058846)) (node (lf 1384489) (lf 1504253957890457614) (lf 68727329366109) (lf 138555109113976))) (node (node (lf 25840603750407) (lf 32439284441139) (lf 53332555702301) (lf 3547567)) (node (lf 17044376608779) (lf 1116994424628740264) (lf 1908841) (lf 3375481)) (node (lf 18144022470681) (lf 1908937) (lf 13577380161132188991536) (lf 128655075131446)) (node (lf 1400875) (lf 62128917192777) (lf 210015311609918) (lf 1400875)))) (node (node (node (lf 1171591) (lf 3288703019) (lf 1990869) (lf 3383707)) (node (lf 7600842271574581174406) (lf 1089973376486105234) (lf 9298167940976811344076) (lf 3539291)) (node (lf 120409073885339) (lf 1548349) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 725166411895472272) (lf 1053962173398221003) (lf 68727597867093) (lf 119860592590926))) (node (node (lf 2885902347) (lf 1433647) (lf 16443482325) (lf 3260709)) (node (lf 3422740499) (lf 16443220149) (lf 106390194929471084095537232) (lf 3424615)) (node (lf 85837127663781805736280076) (lf 851282596235411612) (lf 13429788193594314162220) (lf 100066027552796)) (node (lf 10847144912192706764806) (lf 14832771277) (lf 66528305946681) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 62125695688749) (lf 14832853147) (lf 3473719)) (node (lf 30238650327047) (lf 66524279136281) (lf 16242229475) (lf 3506545)) (node (lf 18144022421519) (lf 1892553) (lf 1974447) (lf 123155906297886)) (node (lf 3825606697) (lf 1695947) (lf 14020102025498287898684) (lf 3825606697))) (node (node (lf 81605370723237347941498886) (lf 63225878470707) (lf 123709890978005) (lf 3260741)) (node (lf 32437539397643) (lf 33539064487963) (lf 66527500755017) (lf 3187075)) (node (lf 53328528793625) (lf 15638012041) (lf 16175177937) (lf 1523770)) (node (lf 32438747488267) (lf 123709085573321) (lf 8658034801) (lf 32438747488267))))) (node (node (node (node (lf 1204359) (lf 10994736881380184383498) (lf 132506252353741) (lf 3195139)) (node (lf 96216999387271) (lf 102816619602099) (lf 121510733455517) (lf 3408207)) (node (lf 50029859659787) (lf 11584834534455803985946) (lf 136904835915945) (lf 3441021)) (node (lf 53328528744465) (lf 58829979607051) (lf 203417436708962) (lf 128655343566906))) (node (node (lf 92919001325703) (lf 7315267629) (lf 1990803) (lf 3178773)) (node (lf 82209907429036952849072136) (lf 4094107701) (lf 9298167940976408625308) (lf 3408225)) (node (lf 120409073901723) (lf 68723570860061) (lf 130307900137643) (lf 126453501706256)) (node (lf 1482921) (lf 1679437) (lf 139104933028083) (lf 136353267253326))) (node (node (lf 11476770955) (lf 11142112670088899641358) (lf 66526963769417) (lf 3162411)) (node (lf 1269907) (lf 11437260579666835849238) (lf 15101296848) (lf 3457387)) (node (lf 121506572181645) (lf 4228341807) (lf 139104396091565) (lf 123155772080156)) (node (lf 100617059360903) (lf 15906480269) (lf 13872528070709319761976) (lf 138553901154406))) (node (node (lf 25839664226311) (lf 132503030849681) (lf 53332555817045) (lf 3359035)) (node (lf 87971199090824) (lf 136901614297269) (lf 196819561537574) (lf 3473779)) (node (lf 86441664369572064459407374) (lf 126457663258758) (lf 1892527) (lf 1425454)) (node (lf 15637749927) (lf 53331750412361) (lf 139104597278908) (lf 15637749927)))) (node (node (node (lf 2617319431) (lf 102816082649227) (lf 123709085524113) (lf 3326211)) (node (lf 113810124955787) (lf 102816619585683) (lf 139103322218709) (lf 3539279)) (node (lf 87421711769739) (lf 103916399583387) (lf 1117024664621465800) (lf 3441023)) (node (lf 88521357598865) (lf 113813212455051) (lf 16443662563) (lf 1835104))) (node (node (lf 900812294115631238) (lf 12684992683) (lf 6241853525) (lf 3408159)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 6376087631) (lf 3514795)) (node (lf 8043618172539944263826) (lf 103916399665309) (lf 68727060930667) (lf 85772107743256)) (node (lf 30239724216359) (lf 6241787981) (lf 139104933028053) (lf 128657491050586))) (node (node (lf 11476885643) (lf 11879702671) (lf 12691900403601361141784) (lf 3408175)) (node (lf 99516339658901) (lf 101167352135846) (lf 123709823778976) (lf 3309933)) (node (lf 8117414157133615939732) (lf 4228243487) (lf 1135039063399415980) (lf 133051376877596)) (node (lf 1035923583082487942) (lf 1504253957957607498) (lf 16712007864) (lf 133057014022256))) (node (node (lf 25840603750411) (lf 1080961229026328744) (lf 68725718605853) (lf 3522875)) (node (lf 828750302635262088) (lf 136901614280857) (lf 1892579) (lf 3277173)) (node (lf 10738720910) (lf 7047159881) (lf 70926084186217) (lf 119858981978166)) (node (lf 15637881001) (lf 62128917192781) (lf 1056863) (lf 15637881001)))) (node (node (node (lf 11208302727) (lf 1053937981860438154) (lf 8855378520966094717072) (lf 3482023)) (node (lf 113811198828687) (lf 837769598330101906) (lf 139103322218653) (lf 3440987)) (node (lf 120407060603027) (lf 103366643761306) (lf 59930565173323) (lf 83572547584016)) (node (lf 123705863938201) (lf 129207314800843) (lf 2007157) (lf 1982578))) (node (node (lf 1812062219) (lf 12684992653) (lf 1810645) (lf 3522847)) (node (lf 7674638256168252850312) (lf 12416622741) (lf 53332555800657) (lf 3342691)) (node (lf 1286173) (lf 139100906021021) (lf 68727060930637) (lf 131951596797976)) (node (lf 56628003266567) (lf 14832738507) (lf 1135041812513849524) (lf 126458870415456))) (node (node (lf 86321394720907) (lf 11745419407) (lf 1558297154291458074) (lf 3522863)) (node (lf 17044108140551) (lf 1515577) (lf 194621209362531) (lf 3408241)) (node (lf 1302559) (lf 1745101) (lf 1974507) (lf 1294366)) (node (lf 3288670247) (lf 14027448523) (lf 14020102025498824900700) (lf 3288670247))) (node (node (lf 43432789794823) (lf 63225610018867) (lf 68725987057693) (lf 3178821)) (node (lf 32437673631771) (lf 1116994424494424216) (lf 66528037642343) (lf 3408249)) (node (lf 18144022470673) (lf 1646729) (lf 13577380161132188794928) (lf 131953610063926)) (node (lf 32438747504683) (lf 62128917192721) (lf 8658067577) (lf 32438747504683)))) (node (node (node (lf 1368199) (lf 4094009387) (lf 1745043) (lf 3162383)) (node (lf 7600842271574514024582) (lf 1482805) (lf 8265136760400524181660) (lf 3244381)) (node (lf 102815008776339) (lf 33539064504349) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 1008894837821505688) (lf 981897982156300426) (lf 68727597867061) (lf 123159127523406))) (node (node (lf 5033385995) (lf 26941189316623) (lf 14832803989) (lf 3309861)) (node (lf 3422773267) (lf 1499191) (lf 106390194929471084095537184) (lf 3457383)) (node (lf 88521223397517) (lf 1135011022429913260) (lf 139104396091627) (lf 102265050841116)) (node (lf 100617059377319) (lf 15906513101) (lf 66527500640313) (lf 138553498501216))) (node (node (lf 918820095555379338) (lf 62125695688745) (lf 121510733373595) (lf 3506487)) (node (lf 10256632912558071889926) (lf 66524279119897) (lf 1892455) (lf 3539313)) (node (lf 17044242358287) (lf 1646727) (lf 1925351) (lf 126454441230366)) (node (lf 7046897705) (lf 13893197967) (lf 139104664527069) (lf 7046897705))) (node (node (lf 87420906365067) (lf 63225610002451) (lf 123709890977997) (lf 3293509)) (node (lf 50031738724379) (lf 33539064422427) (lf 66527500754985) (lf 3219847)) (node (lf 53328528793617) (lf 1663051) (lf 16175145169) (lf 113262180548666)) (node (lf 58827831894059) (lf 114912858284177) (lf 8658034785) (lf 58827831894059))))) (node (node (node (node (lf 1204363) (lf 102816082665643) (lf 123709085556881) (lf 3219847)) (node (lf 96217938927759) (lf 100617462112403) (lf 139103053766861) (lf 3440975)) (node (lf 50031738740763) (lf 11584834533905444192282) (lf 136905372803273) (lf 3359103)) (node (lf 88521357631641) (lf 12175328519691929477130) (lf 1666395641519816754) (lf 138550948364346))) (node (node (lf 110511187370119) (lf 7315365933) (lf 16309248147) (lf 3211543)) (node (lf 97316510998665) (lf 7852204085) (lf 6510338139) (lf 3440993)) (node (lf 120409073868947) (lf 68723570810909) (lf 15772442795) (lf 128652524994576)) (node (lf 1482925) (lf 5436448843) (lf 136905641320661) (lf 138552290541646))) (node (node (lf 10403045515) (lf 11142112669538808283150) (lf 53332287234073) (lf 3309867)) (node (lf 1466515) (lf 11437260579116744491030) (lf 15101296800) (lf 3506539)) (node (lf 121508719730837) (lf 4228341791) (lf 132507057627309) (lf 126454307012636)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 16712106216) (lf 131957099724906))) (node (node (lf 25840603766799) (lf 132503030833297) (lf 53332555817037) (lf 3391803)) (node (lf 101165808427156) (lf 101717107875993) (lf 196819494387750) (lf 3506547)) (node (lf 88521357615247) (lf 1646665) (lf 1695919) (lf 102266795671606)) (node (lf 12416589993) (lf 62128917192783) (lf 139104060407996) (lf 12416589993)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 132505178546321) (lf 3350935)) (node (lf 113811198697611) (lf 133603213631667) (lf 123709890928797) (lf 3211609)) (node (lf 102815008792731) (lf 102816351084699) (lf 1080992019110232232) (lf 3473791)) (node (lf 123705863954585) (lf 129207314784459) (lf 16443662515) (lf 1884262))) (node (node (lf 900812294652502150) (lf 15906218155) (lf 7852466261) (lf 3440927)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 6376087583) (lf 3162467)) (node (lf 8043618172539944263818) (lf 139100906021045) (lf 62129722712141) (lf 1245208)) (node (lf 56628003282983) (lf 7315529805) (lf 139104933028021) (lf 131956025983066))) (node (node (lf 13624369291) (lf 96218744414351) (lf 1794139) (lf 3440943)) (node (lf 117108525703317) (lf 12349530290) (lf 1859683) (lf 3342701)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 1080994218401956012) (lf 136349911810076)) (node (lf 1035927981128999046) (lf 12322848423588720623630) (lf 136905574121656) (lf 136355548954736))) (node (node (lf 43432789794827) (lf 1080961228892078224) (lf 68725987057749) (lf 3309885)) (node (lf 1269787) (lf 136901614182553) (lf 15504007335) (lf 3309941)) (node (lf 10671571086) (lf 5973286921) (lf 62129454063665) (lf 123157516910646)) (node (lf 15637749897) (lf 53331750395921) (lf 1056831) (lf 15637749897)))) (node (node (node (lf 1122439) (lf 1053944578930204810) (lf 8855446076609906933904) (lf 3514795)) (node (lf 7600842263877932630150) (lf 1089973376620331187) (lf 139103053717661) (lf 3473755)) (node (lf 102814874558603) (lf 846779546229620890) (lf 59930564976683) (lf 85771570872336)) (node (lf 123705863938193) (lf 120410416439435) (lf 68727597867123) (lf 2031736))) (node (node (lf 2885804043) (lf 15906349229) (lf 2007253) (lf 3178789)) (node (lf 7674638256168252833928) (lf 16443187381) (lf 53332555800609) (lf 3359079)) (node (lf 51131384569883) (lf 139100905971869) (lf 68727060930605) (lf 138548666662936)) (node (lf 56628540137479) (lf 15906480331) (lf 1135043461982617780) (lf 128657893703776))) (node (node (lf 112710479093899) (lf 792729753094504590) (lf 12765570287955624935450) (lf 3309875)) (node (lf 30238650343447) (lf 66524279136309) (lf 194621209395299) (lf 3457393)) (node (lf 18144022454295) (lf 14228750536) (lf 1974503) (lf 113260301500446)) (node (lf 3825541159) (lf 1712335) (lf 14020102025498824900668) (lf 3825541159))) (node (node (lf 43433863536647) (lf 63225878454323) (lf 68725718556701) (lf 3195205)) (node (lf 50029859676187) (lf 1531963) (lf 62129454243913) (lf 3424633)) (node (lf 53328528793629) (lf 15638077641) (lf 13577380161131920359472) (lf 136351656640566)) (node (lf 58827026571307) (lf 123709085573325) (lf 8658067569) (lf 58827026571307)))) (node (node (node (lf 13745036271623) (lf 3020251149) (lf 16309248213) (lf 3244303)) (node (lf 44531361898509) (lf 3825639475) (lf 9298167940976811344028) (lf 3293533)) (node (lf 120407194820755) (lf 68723570860085) (lf 1630362445917274154) (lf 1179664)) (node (lf 1008894837687255184) (lf 1053955576194228362) (lf 13724918087124272185396) (lf 126457662455886))) (node (node (lf 5033517067) (lf 25841409253391) (lf 66526963769429) (lf 3326245)) (node (lf 10403094675) (lf 30239992635415) (lf 106390194929471084095471648) (lf 3506535)) (node (lf 121506840682651) (lf 1135011022429913244) (lf 139104127639757) (lf 1277980)) (node (lf 96218610196615) (lf 14027432077) (lf 13872528070710125199448) (lf 128658296356966))) (node (node (lf 918828892453707914) (lf 62125695688721) (lf 14698504347) (lf 3522871)) (node (lf 1253401) (lf 66524279021593) (lf 57731273482279) (lf 3359091)) (node (lf 86441664369572614550798358) (lf 1892559) (lf 1925327) (lf 128653464518686)) (node (lf 11879653543) (lf 1695887) (lf 139104664395965) (lf 11879653543))) (node (node (lf 96216999387275) (lf 63225878437907) (lf 139103322218715) (lf 3342661)) (node (lf 32437673615379) (lf 32439015923739) (lf 66528037642281) (lf 3375485)) (node (lf 18143888220177) (lf 50033081294923) (lf 132507057856721) (lf 119859250413626)) (node (lf 58827026554891) (lf 132506252353743) (lf 8657969249) (lf 58827026554891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5638f825f0ec9 0x1f5e1f384a90799 0x1ada3ecc7d50aed 0x1c2431547db8e12) (w 0x1ee422487348c57 0x1be437b47358f9e 0x1f7e384864a8fbb 0x130437b86f90d4d)) (q (w 0x1f8e27a85be8fc3 0x1f9630d87070be5 0x1c1a3f3c7090d45 0x17cc35187e98e12) (w 0x18f23f6c4c10fd7 0xd3c0d0867d0d42 0x1af630a86bc8fdf 0x78416747f189ce))) (q (q (w 0x1fa63f486f28fe7 0xe3400447f58be6 0xe361ac836106ae 0x1c1c3fbc7090da5) (w 0xfe41fe83568ff3 0x1ff61e383568ff7 0x1b2a31ac6190c69 0xd3c29c86790de2)) (q (w 0x188635686208fff 0x6cc12048018db6 0x20160f983149007 0x17ca3efc7df0da5) (w 0x18cc30b87118e22 0x20261a28764900f 0x1da4405c34b0ea9 0x203e0838160901b)))) (q (q (q (w 0x90a3ecc4f50fb1 0xa4c004481183fa 0x20560c8816c9027 0x175a40bc2b70b6d) (w 0x20662fa859d063e 0x206e12e84ff0ae5 0x207600e835b0399 0x178a40fc2ab0529)) (q (w 0x1e32410c22d045e 0x11fc3cc4823832a 0x1dea412c78b0f1a 0x1a92413c799066a) (w 0x171a414c7010e06 0x1a3c226482b8a0e 0xcd4189444d8c0e 0x1a3e04580088c0f))) (q (q (w 0x1a22416c6ad0d55 0x20be38786898db2 0x1a2a418c40b0995 0x194e329868b8d5a) (w 0x22419c6130cb1 0x1a4208ac1150232 0x20de35188358e12 0x199a335c6170cd5)) (q (w 0x19ac34c48398e06 0x44c08b80088cd7 0x20f641a86fe9077 0xd5a41fc10d0011) (w 0x132c248848d07f6 0x1c342f94841898e 0xd5a421c6130e1b 0x1182422c491091a))))) (q (q (q (q (w 0x19421c4c4870712 0x1c09648478c2a 0x159c3b2412d825e 0xd5a424c789025f) (w 0x21363c4884b87ee 0x213e08f81230011 0x18cc16286170cb9 0x15dc30c86dc8cbb)) (q (w 0x21461a387548dbb 0x17cc32886d90e1d 0x1952429c2450ca3 0x71c16948558c32) (w 0x2166243835690af 0x18ca42dc7030e01 0x48c3c546338c2e 0x217606284550012))) (q (q (w 0x185e30b86ab097d 0x18fa42fc675069d 0x5aa307c1a10c1e 0x4843b2863f8116) (w 0x1dec3b480090692 0x218e08e816890c3 0x172a430c77b10c2 0x12418c48658b4a)) (q (w 0x21a6092816e90cf 0x108c435c08d0011 0x22436c78b0f12 0x5ba437c121023a) (w 0x21ce09088718116 0x1d92435c86b0f11 0x1da404a88758692 0x16942c948778f12)))) (q (q (q (w 0x21ee08f816890f3 0x1a8c43ec7090d05 0x2206381869290ff 0x1312441c5f50f2d) (w 0x141c4228357080a 0x22162e585cd0b5a 0x1e5a443c5a50b8d 0x1a2431848898bf6)) (q (w 0x1e5a446c3d11117 0x19da447c78d0bfa 0x342226c34f089a 0x51e15c843d028e) (w 0xae63aa834d0ec9 0x1eda21ec4f509c9 0xabc068467789a2 0x224e40381629123))) (q (q (w 0x1b5a44ac28d059d 0x11b43d446d78c2a 0xc1244bc7450f7a 0x1b8a44cc32503fa) (w 0x124056489b8df2 0x1c2436f4045808a 0x22760c381688e13 0x227e0d181a705e5)) (q (w 0xd5a135c1e704d5 0x1bcc2e248a18832 0x176430987049147 0xacc18946f78dee) (w 0x216c37a47058556 0x22962e085d50deb 0x18dc453c6fb0c01 0x7fc454c1a10002)))))) (q (q (q (q (q (w 0x1c0c37048ab83ee 0x161c38486f2915b 0x22c60fe8246915f 0x1ae637087030d71) (w 0x2165c2710595 0x1b52300c6030c02 0x165c2c4460390b6 0x199c381864c8dab)) (q (w 0x201618d88048dc3 0x5b230cc6190cd9 0x97c2bb466d8126 0x1fdc34148b387ea) (w 0x1fde2ca85e08d07 0x178245ac31b0bc9 0x120c42c48b78a7a 0x161429587f690b3))) (q (q (w 0x22e636c86c48fef 0xaec2f048bb8cd2 0xaec2d948bd8bce 0x147a45fc5e70bc2) (w 0x1c0c36048c183fa 0xc1445d851c8d83 0x230e29585e69177 0x1b8e37186f90d85)) (q (w 0xc02462c5850a36 0x1f7c12148c78c32 0x232621d85e68fbf 0x176a1ffc3ff0989) (w 0x213c23048cb8a5a 0x1e5c27985c6919b 0x1e5a3ecc7d90aee 0x158c0e848cf85b6)))) (q (q (q (w 0x24c0b748d18ace 0x2356211800891a7 0x1d54257878b072e 0x31400448d782de) (w 0xf7446b804f11b3 0x5bc02588d491af 0x12b43aa878b109e 0x235e46b87890962)) (q (w 0xd5c21a83d50989 0x7446b43d586b2 0x184c35d84e691af 0x13440fe82470c9e) (w 0x154c29446138be2 0x155440e80490346 0x13c400484db04aa 0x11f4211842106ae))) (q (q (w 0x5bc466847f086a 0x14b42ba481d909e 0x184c278878e91b7 0x5bc03181ab0eca) (w 0x12a43c6881d0f22 0x1d5442784210f2a 0x12b43c5801d0962 0x68c1a0461391ae)) (q (w 0x13c4142847f039a 0x1dec18c8315119a 0x24024808b0c26 0x5bc0b4818b0846) (w 0x1d543c6878b109e 0x235c25884a9095a 0x1be435d4613803a 0x213c436816e8d77))))) (q (q (q (q (w 0x1be6309801d089e 0xc1a3f9c7f30399 0x1f540fe82410dc2 0x15642af87930f22) (w 0x7340f082cf04e2 0x1e240d585f10eca 0x644437877b01de 0x74062886b02da)) (q (w 0x1e2c253878d0c26 0xa6c16746e18df2 0x1e242b386e08df3 0x184c3c485630c26) (w 0x7842b181cc8dc3 0x21ac04a80c7059e 0x1e2400e86e102de 0xfec42646e18c26))) (q (q (w 0x11f4262481d8f12 0x207420c835906ae 0xd5a426c7890832 0x11f41ab486d86b2) (w 0x1e34426878a91bb 0x1b843aa84ab095e 0xc9439f46138c26 0x21361ac87888dc3)) (q (w 0x24e3c4809310d5 0x21ae3c4801d11a1 0x184c20c878b095a 0x237e309886a91a3) (w 0x14c0e781a300c1 0x22c0c882510aca 0x120423e884f02d2 0x1841ad81d080c3)))) (q (q (q (w 0x2334004847d06ae 0x12c43aa88d10c26 0x237c256878b0846 0x12a44354061803a) (w 0x18630980610f1a 0x16542cb85c70f2d 0x18646b806083a3 0xe86027845f0741)) (q (w 0x1e2425484c50f19 0xe841da83b307b6 0x1e24256878a8743 0xe721c5c38b071e) (w 0x1e321edc04f08be 0xe543c584a707aa 0xe2e1d0838b07b6 0xb5416d82d10ed1))) (q (q (w 0xe86062813085b7 0xf561d9837106ad 0x5bc3aa43db898a 0x184e1c584b108bf) (w 0x1e2420c84230719 0x12bc22f438d8c26 0xe2e1c5838d0f16 0x9c4169438d87ba)) (q (w 0x1d54211809287bb 0x117e25384ab0f16 0x2352309c1a305e9 0xe2c025886b8036) (w 0xe343c484ad0f16 0xe360fe877a8717 0x2336294855d09b5 0xdc4468c43506ad))))))) (q (q (q (q (q (q (w 0x173415b85b491af 0x12c442648df8b8e 0x124004484d8eaa 0xc4c18a801b018e) (w 0xc943bd812502de 0x219c00448e18636 0x1da413d84230ef6 0x1b7c2c4827105a6)) (q (w 0x7442ec86ff0c36 0x10840b787950036 0xdcc42688e108b6 0x11ec23e873f06ae) (w 0x17b423188250902 0x21363c584b300c2 0x15cc12084df0a39 0x1854369864d0d8a))) (q (q (w 0x199c334861b0c22 0xc9429683050cca 0x18460fe85f10bda 0x237230ac84d0989) (w 0xf7c3c4466588f6 0x1842333c615095a 0x1e443bd873f0faa 0x21bc09f81910f26)) (q (w 0x5b42ac855f01de 0x21143cc866702de 0xd843b2878f098a 0x1d542b3856306b2) (w 0x185425684af0f12 0x1856189877a8c23 0x199e3ea85ed0fb1 0xf5e3c483d70c21)))) (q (q (q (w 0x7423ecc5f11175 0x1b7c270858509e6 0x15d4369861b0d6e 0x1f640f9825704b2) (w 0x1842f683250a5a 0x8b412b45ed89a2 0x179c15d833b0462 0x15a42f687990bc2)) (q (w 0x1cfc3bd80610f22 0x199a030c7930f1e 0x192c2da861b0da6 0x69c11682430bce) (w 0x1f540f9821300d6 0x1842b085290eca 0x101c202871f0f26 0x1e5426d8357077a))) (q (q (w 0xd8c3c784210832 0x213c09281110036 0xe2c2f880ef0246 0xf24308837107c2) (w 0x11841eb84ad0f16 0xe2c1eb84ad0f16 0x1e2c20c881c80c3 0x1843aa84af0962)) (q (w 0xf640b640618c22 0x12b425787890eaa 0x130c1ab847b0f16 0x18441b880610776) (w 0x213c22f816e80c3 0x1e2c255875506c2 0x1e342548789094e 0x13443c8406180c2))))) (q (q (q (q (w 0x155c3c942138f1e 0xf5e3fb851a8717 0x13cc1ecc5950b8d 0x11ee15582f088bf) (w 0x171c2e581ed0a1d 0x136e45c851e8957 0x19521fdc3fb1095 0x7840e645ed8dba)) (q (w 0x192e3f982d28c23 0x186e30d86ff0bb5 0xd3c00088a70ce9 0x15942b084d88cab) (w 0x19d615d85b68ccf 0x10d426346b78bbe 0x1b7e20583568dbb 0xb4a3ecc07d02d5))) (q (q (w 0xeec26347f7851e 0xa3c18c481d8996 0x213618d85e69097 0x5aa453c50b0b8d) (w 0x1e6245dc07d0322 0xd5425048dd8bf2 0xfd4260449f893e 0x238635686da8943)) (q (w 0x1182471c1e10351 0x218a1c7c487071e 0x11fc2f248e5831e 0x171c0f685ca91cf) (w 0x23a6381862c83db 0x1fa62f987e90b85 0x1fac25e48eb8b2e 0x23be440870a91db)))) (q (q (q (w 0x16ca478c5f308a6 0x1052479c2b10b1e 0xd4c26284c7032e 0xbfc2c548f586aa) (w 0x186c34842ff8a42 0x14b428d461b88a6 0x5c1ba802e8d23 0x23a434948f783d6)) (q (w 0x101620286de8d27 0x1b7e1c180f708ad 0x114c36286d90d2d 0xc42362c3830a42) (w 0x57a474c2b10576 0x171247cc34701ea 0x1f8627a84490fc2 0x2dc0598013005d))) (q (q (w 0x115441b84bc8027 0x161435686e6805f 0x238435548fb8d32 0x238614785928d57) (w 0x13de27b83f30ae1 0x196616188430cb1 0x15c2421c80702bd 0x15402948fd87ce)) (q (w 0x2406108884a91ff 0x12f2481c3e50981 0x77c0e649058892 0x242638585f2920f) (w 0x1c2a485c46911d9 0x17cc380c7010e06 0xd3a385c5d50e07 0x1bfc2eb467f8cfe)))))) (q (q (q (q (q (w 0x243e046816e921b 0x12ea488c57f0b8d 0x176a383c7070fce 0x1c4a380c5f30e02) (w 0x17cc18387e78c32 0x245637f85d49227 0x15c232fc6730cbd 0x245e1f387d70d06)) (q (w 0x173248cc65f058d 0x1fd43f1491b85d2 0x247608389128feb 0x131241bc837097d) (w 0xd5c48fc3c1077a 0x248e21b84aa9243 0x13823fcc7f90be5 0x79c168492589ea))) (q (q (w 0x16a41448592924f 0x19e633c834e8513 0x1782494c4370b8d 0x41c183492b8b4a) (w 0x24be01080ae925b 0x115a498c1e50a1d 0x19f41a74933820e 0x24d611287fe8cfb)) (q (w 0x12fa383c7070be5 0x1a6243fc3cf10fe 0x1f9c2f946998d5a 0x1f9e27984e08d5b) (w 0x1782356c6ad0605 0x24e62d58937891a 0x11523f5c7eb097d 0x5b2477c5f311de)))) (q (q (q (w 0x17ca49dc169008e 0x1a40b0482f905e 0x1a44468160927b 0x22460608890911b) (w 0x1f8a35bc43b0d6d 0x17ec40d47e38bf6 0x12862ff84a09037 0x245a47ac48f11e9)) (q (w 0x218440649178bfe 0x242e253890a90c3 0x2232017c4a7005d 0x18442e488d8962) (w 0x1f862fe87e090bb 0x2305c60b0001 0x1814000460d8c1a 0x630480008c0b))) (q (q (w 0x682304c6370341 0x18ec0d046378c72 0x68631e81a08c73 0xd3a114c6490451) (w 0x1c4c2f9434f8cf6 0x17ce38785f28c77 0x188a114c6d90451 0x1bec35746238ce6)) (q (w 0x187637d861c8c7b 0x1812322c6fb0c89 0x1bf431b46058dfa 0x192637886b08c6f) (w 0x19e2000c6f10001 0x1b4431c46738de2 0xd3e368834e8c73 0x182a33cc6a10d3d))))) (q (q (q (q (w 0x1a8433e460b8d42 0x190e33886428cf7 0x23ca306c6710c19 0xd1444c4671886e) (w 0x1a7e2fc890a8cfb 0x1a12350c0ef10b9 0x540e646af9102 0x1ac600d8364802b)) (q (w 0x2422368c01905a5 0xe0c47846d99102 0x1bee1b487ee8de3 0x13ee27d84fd0fdd) (w 0x192a37ec04d0429 0x8b41a0470f800a 0xc4c11682148e27 0x31444cc31910bb))) (q (q (w 0x1fe42ba48f1800e 0x242e305865691e7 0x58249fc4370b25 0x250e1e989419116) (w 0x25162f282370a9d 0x43c1894937926e 0x252641e8456928f 0xc9423680fd0bb6)) (q (w 0x253623686de9297 0x1322417c82f079d 0x25041e7494f832e 0x254600281309283) (w 0x250603483eb1281 0x115a380c52d0e01 0x1b0428d49538db2 0x23ce29688f292ab)))) (q (q (q (w 0x2176147885d1095 0x22324abc85b0bb1 0x1a6422a495982ea 0x1a6436d495b8dce) (w 0x186a36dc57108a6 0x242230dc52d0706 0x1a241e9495792ae 0x170e37b85c292bb)) (q (w 0x1b3237bc5950b09 0x20c0b6495f8cf6 0x258e0c7816c92c3 0x259629b85350fdd) (w 0x15c24b3c7f90ae1 0x15f449449698a5a 0x25ae15981a89253 0x16b44a2c9450bc1))) (q (q (w 0x25be2d685e092db 0x11b44b8c0fd08a9 0x3dc236845492e7 0x1c3e063870e92eb) (w 0x1a524bbc2bb0bcd 0x23ec22949799136 0x25ee0c582b891f7 0xd5a383c3e70e0d)) (q (w 0x1b3a24bc4970932 0x99c0d446cf8c1e 0x17024bfc26912fb 0x260627f857703b6) (w 0x18324c1c52d0ba9 0xa9c2d0498580ea 0xe7a2d0c5bf0b8a 0x261e02585c5876e)))))))) (q (q (q (q (q (q (q (w 0x11e24c4c3370351 0xe1a339c6730d3a 0x1a761e883cd0072 0x24d21dcc3b9015d) (w 0x13d42b885770762 0xec41d4851a9317 0x260e2cb8982931b 0x263e094839908c1)) (q (w 0x8524c8c89101d1 0xb3a4c9c3190666 0xab414c4995902e 0xc624cbc319062a) (w 0x45c18a49999026 0xb3a4cec2111337 0x31c478499f8186 0x268629a857091e3))) (q (q (w 0x11824d1c2710b11 0xa3c16649a586fa 0x12242428356934f 0x12fc41485da9353) (w 0x1782414c475064a 0xdf41eb49ab8a86 0xaac14d43d788c2 0xf424d6c2d305a2)) (q (w 0x237a4d7c16f00c6 0x141c46f49b18876 0xb5416549b386a6 0x150419985e68597) (w 0x16bc19785e4936b 0xc540618298936f 0xddc46f49b98622 0x191410149bb86a6)))) (q (q (q (w 0x226c2c249bd8c12 0x270626889bf8e1a 0x15c24e1c28d05a5 0x1aa436b85d508be) (w 0x172a22fc6a510b6 0xaec2da49c585ca 0x272619c85e6938f 0xba40d449cb8a82)) (q (w 0x273e282891a939b 0x16d24e8c02901d5 0x12fa4e9c50f034a 0xce40d4445f88be) (w 0xa3400449d5866e 0x27162d489c493af 0x151c4ecc2670b01 0x276e11b85e48a8f))) (q (q (w 0x57a4eec87d0fad 0x20b436349df81ae 0x278e1dd835693c3 0x25a24f2c28f0625) (w 0x15142f1496987ce 0xd5c2a1892a93cf 0x107e20f885913d3 0x13824f5c7f90aed)) (q (w 0x16b425549ed89a2 0x20400449ef86a6 0x162c15185a293e3 0x25b41ab42a38b0a) (w 0x25b61bb85c68b47 0x25be42c896f06ad 0x15d215dc2bb0625 0x14fc45f49f38d56))))) (q (q (q (q (w 0x165c2ec453f86ae 0x27de1a9849c93eb 0x10bc33d86ef0b3d 0x27e62ed85d50552) (w 0x1fce14787f30fed 0x23424fdc2930631 0x9c42c549fd876a 0x1bbe33d86ee93ff)) (q (w 0x28062b886ab0981 0x280e28282ef0b99 0x15da502c3550a9d 0xfd42508a078d56) (w 0x282e40983129413 0x14fa335c66b0609 0x17742e3453f908a 0x283e30c8304941b))) (q (q (w 0x20a2508c2330bc5 0x27cc2504a1387ea 0x134c2c249f387ea 0xc9c27f860f0d6a) (w 0x260c2df87e30652 0x1c242f785970bb2 0x1f74352885b0d46 0x11d44fa43298d4e)) (q (w 0x285610683148d4f 0xc6250bc10b0011 0x21f41e84a19841e 0x287602680089437) (w 0x287e07f81030c19 0x2886249848f06ad 0xc62511c3af0a75 0xc52512c315055a)))) (q (q (q (w 0x11ac0174a278236 0x28ae19a83149453 0x1792516c11f02dd 0x3142304a2f855a) (w 0x43c0c5816a9463 0x168637785a09467 0x2fe0a780bf02a5 0x2dc0f7837b0025)) (q (w 0xa2c2d4859283df 0xe061c0851e86f7 0x1bbe18a80c30621 0x58251ac0fd0cf9) (w 0x171a51bc0f7095e 0x274c25549b19362 0x14ac28e49d391be 0x1ae635c85849473))) (q (q (w 0x2251dc2b10531 0x90a51ec129024e 0x17b41224a3f90aa 0x236c0fe87de8bdb) (w 0x29061d984128fbf 0x8c4521c2ad0681 0x118421a89e2948b 0x291e17582ce93c7)) (q (w 0x162a524c5330bad 0x8344cb4a4b89a2 0x293e0e382d0949b 0x154a528c0c30c95) (w 0x48c0b545538782 0x29561ad835694a7 0x7340d281e10df1 0x6bc45446f9935a)))))) (q (q (q (q (q (w 0xf0424e4a57836a 0x162252cc5e50bc6 0x297613d8a5b915a 0xb02120c8550481) (w 0x6cc2694a5f84f6 0x155c2aa84d894c3 0x7b415982f094c7 0x177c4e34a658b96)) (q (w 0x148c33885e2938f 0x1432291c3150626 0x264c1894a6786e6 0x1bd637a85d69327) (w 0x170a534c1b30f69 0xc022e1c5970892 0xc7e1a18273063e 0x29ae265848f07f5))) (q (q (w 0xf722a4c5490bcd 0x19040dd43dd8356 0x169447041bb8c0a 0x1ac03c87188c83) (w 0x1d5c03387208e33 0xfac2bb47198e32 0x1946328824694db 0x280243ac8750ed1)) (q (w 0x224a500c5ff07ce 0x6cc4294a6f80f2 0x29c634f878a90a7 0x1c7a3b7ca690edd) (w 0x29a63c6875502fa 0x1314265813f0945 0x15741b984aa94e7 0xf3a53ac5c70aaa)))) (q (q (q (w 0x17fc47e4a7787ce 0x231e463863a91fb 0x29e63c480790ea9 0x17bc235883708ad) (w 0x182c32348378be2 0x2440b64a7b8406 0x95c2b281ce94fb 0x115c35783ce839f)) (q (w 0x286c35146af8be2 0x1abe1c186ae9437 0xc5253fc383106d 0x10d42144a818242) (w 0x10ec2d94a8388b6 0x25244654a858bc6 0x25262f885ef0706 0x1702457c8af0b81))) (q (q (w 0x161a37ac5ef0dea 0x2a1e26884e307ba 0xc44544c2070351 0x1e445438795051e) (w 0x1bcc3ed87090ac2 0x2a1e2f784f50b82 0x2a1e54385650f1d 0xb9c175879705aa)) (q (w 0x21443bd82b905c6 0x6c0044a8b901a 0x284412b8047151b 0xb240d48a8b0b2a) (w 0x2a2418886ef062a 0xae440682e305ce 0x1e4a508c8510ef6 0xccc5088a8b8ab6))))) (q (q (q (q (w 0x6a415c88510ef6 0x284640682e305ce 0x165c2ad8a870f25 0xb54188828f0f2a) (w 0x1dec54482eb0f2e 0xb8c17382b910a2 0x2a1e5088799101a 0x1bd2547c1c505a5)) (q (w 0x205a37ac52d09ea 0x1e5440bc593127e 0x2a4e2b087909523 0x165c54ac8e10f29) (w 0x1e3c3c986f50b2a 0x15942ad86670f22 0x1e64543831b0ac2 0xbac3bd87971422))) (q (q (w 0xb5442882b9101a 0x2a1e04880089423 0x61c3b282571276 0x1dec19f8291068a) (w 0x1e32148c7f705a6 0x1c240c786ff0d4e 0x9c4185858702d2 0x165c18d85ef05a6)) (q (w 0x1dec198873f067f 0x1e4c2ad8765068a 0x1e542cb84d10dea 0xc6c3c785d10522) (w 0x6a4118822d0f2e 0xfa403586ae8523 0x1c7c3c6878b08ea 0x63c07781250e7e)))) (q (q (q (w 0x5b40b78331031a 0x7341a280190ef6 0x15642ad87890eca 0x1e542cb86f50f26) (w 0x6a414882c9102e 0x174450882d505ce 0xc6c28984d90f1e 0x2182148c7970566)) (q (w 0xd0c1a0818714fa 0xa4443a8769113e 0xa4615985d11422 0x1e343c584691291) (w 0x1e4c0c780ef024a 0x156c4248a7d02de 0x1a9e11d831b0122 0x1e340b8847508bd))) (q (q (w 0x239443183eb0a5a 0x156c004871f0f26 0x73c045808710ee 0x1dec198873f0d4e) (w 0x6a41a1822d0462 0xbac17788750ed2 0x17c42f782b30522 0xfac41b41cf9422)) (q (w 0x6340c7871f0f1a 0x1cfc1c18a7d02e2 0x484087878b0012 0xc543c980ef024a) (w 0x8ec2ad88490dde 0x1da41a1877b10ea 0x1dec43a8a890523 0x5ba22fc7690686))))))) (q (q (q (q (q (q (w 0xe0c3c546a7823a 0x4943c689170d5f 0x2453e816f031e 0x94c29684f50d4e) (w 0x21241488793041a 0x284417787970ab6 0x21d411d81cf0f1e 0xa463b483430ef6)) (q (w 0x1cfc2cb846d1149 0x1e5429684f50f16 0x205c3c98125021e 0xb542f7855b0626) (w 0x13643c785d11422 0x1bd63cb81cf0a26 0x1c261c183e9106d 0x117c15582ed0de9))) (q (q (w 0x1dec50881cf0522 0xa4643a87690686 0xb4a430c08b150d 0x227e1488877818e) (w 0x12fa452c86102dd 0x1c7c3c6847507d2 0x61c0c6818f0e7e 0x5bc049816902e2)) (q (w 0x13442c386e7105a 0x1dec3fb87950b2e 0x17bc4528765068a 0x11b44ad49178be2) (w 0x1e543c5873f0b12 0x17c43fb8125021e 0x14b448a495b81de 0x11a422a8793106a)))) (q (q (q (w 0x10843b2878b0ab6 0x256c3bd89ad068a 0x245c07785f10bde 0x1cfc509871e922b) (w 0x14b40b88187031a 0x156c430879302da 0x1fdc3bd83450eca 0x17bc48a85970f2a)) (q (w 0x25e422b49158be2 0x13441c1846d0b0e 0x1e543c5873f0b2e 0x1dec3fb8125021e) (w 0x24c4308765068a 0x2842509c0ef0be2 0x63c3c64a8792b6 0x245c509891502da))) (q (q (w 0x1e5c44f82d304e2 0x1e3c508829105d6 0x5b406288608523 0xb2440b489f82d2) (w 0x165c3ca85b90ba2 0x245e384878c922b 0x245417982ab102d 0x13642e885970f2a)) (q (w 0x16e414881e10a26 0xaac37a877a922b 0x21d43b482f30686 0x1bd62dc829103c2) (w 0x11a43c6818f098d 0x13442f888fb08c6 0x1c22509c3830f1e 0x1cfc38f878d01fa))))) (q (q (q (q (w 0x5c40c3818d031e 0x16e45098a90952f 0xa4437a82c91422 0x174428984d9122a) (w 0x25604a81cc9427 0x252548c16d0cda 0xc9c3f740958032 0x12fc2ec84fd07de)) (q (w 0x1f7435186ff0b82 0x1a5441a8445087e 0x5bc0778455005e 0x1c7c3c6846d012a) (w 0x61c0c6818f0e7e 0x284c3c48a9102e2 0x284416a85f10bde 0x78417181a90432))) (q (q (w 0x1e3c48a82910dea 0x2560e28764805f 0x48c3bd8009068a 0xc9e516816f024a) (w 0x640e6842310c1 0x1bd4017878b064e 0xbe14881e11422 0x1e5c17582ed08bd)) (q (w 0x73c14881e1005e 0xacc30a402f9422 0xbcc1a181cf8556 0x8b418942918ed2) (w 0x1d941a2877b0632 0xb8c16481c70352 0x1dea148c1e10522 0x72c3b2886f068a)))) (q (q (q (w 0x21bc3bd43ef838e 0x21d43b481c90686 0x31c18c41c987de 0x93c22fc86107df) (w 0x1da41a1877b02de 0x284401781c910ea 0xfa41c1887e89fb 0xa4230ac5f10bde)) (q (w 0x28440e484fd05d6 0x20243bd4291805e 0x1bd62b1878889fb 0xd14404c5650ec9) (w 0x1c243c581250ef6 0x1c7c37a816f01de 0x61c39f8171031a 0x26ba384c18f0f1a))) (q (q (w 0x1a8c43e870902ce 0x11d437a83e9097e 0x63c39f871f0f1a 0x17bc0b88187031a) (w 0xbe0178a110be2 0x6c384c86f02d1 0x21fe3bd8a11005e 0x245616980c302d1)) (q (w 0xd143b4876510c2 0xa44017887f0686 0x218443a42919422 0xbc148816c90ff) (w 0x9c4543402f9422 0x1e542cb816f05a6 0x1d941a2877b0fee 0x284443a82eb0f2e)))))) (q (q (q (q (q (w 0xc6400e886e8523 0x28441488a138592 0xb9c17181a90416 0x21d43b283450ef6) (w 0xc62148c02f0f22 0x28b6164801910de 0x2a1e169827112b5 0xcfa548c01b0521)) (q (w 0x240258529099e 0xcc411b873f1522 0xa342cb8a87062a 0x28b43fb82d30f2a) (w 0x6a43cb820b0522 0xb8c17582e70ef6 0x28443b28875068a 0x1e442b0802f0f22))) (q (q (w 0xacc188402f805e 0x150454289b48523 0xccc188828f0666 0xb9c3bd81a90416) (w 0x21d41a282e305d6 0xbc3cc85610eca 0x28b60c68960867f 0x26e2542c7db09c5)) (q (w 0x94c43a4a878666 0x16ca353c28d0d4e 0x208411788c99192 0xa6417582e70352) (w 0x284418a83130d4e 0x392353c02f0f32 0x2a0c2f24027804e 0x1e6414c82eb0ce2)))) (q (q (q (w 0x156c2a74a91805e 0x17942f182150782 0x156c10a4a999042 0x10ec2f3822f0a9e) (w 0x21d254dca9906aa 0x16cc17582ef1512 0x2a441888a991536 0x28443538121023a)) (q (w 0x1a9e19f802f0f32 0xc4c18881211531 0x284435382ab056e 0x1a9e19f802f0f32) (w 0x21bc186809104ad 0x2a6e06382989523 0xb9c43a8a910632 0xccc0d481e703c2))) (q (q (w 0x1a9c159802f0f32 0x94c0b74a9d9422 0x21d45488a9d153f 0x6a40f382e703c2) (w 0x284435382b30666 0x5ba353c02f0f32 0x21d442e8a918092 0x229443a485d953e)) (q (w 0x284442e89fb1096 0x245a42ec6a7067e 0x29f44248171031e 0x2296516871f0476) (w 0x21d448bc01d0fed 0x43c3c5873f114a 0x2174077886f024a 0xcfc3c88a110d4e))))) (q (q (q (q (w 0x21764ed85e08d4f 0xc9c169867108b6 0x1e6454b81670f16 0x212419f8791005e) (w 0xb8c17381a91422 0xd0c3b482eb068a 0xb4a017c6a70ef6 0x2412a80c38186)) (q (w 0xbc49d8a7d02da 0xd0c3b483450eca 0xbe50886a70ef6 0x2184193c25510ed) (w 0x1da43b2802f02de 0x1a9c3bd8343068a 0x82c478402f9422 0x11ac30a433f8632))) (q (q (w 0xa4615582908c2b 0x1a9e0f381e104ad 0x1e8a2d8c8c90b61 0x1d4243bc3e907ea) (w 0xb4a452c46908d6 0x23261878009003a 0x4c24edc04d023a 0x29f414d81870842)) (q (w 0x28461718005151e 0x25a0e4c1c90c95 0x199c2c94a97838e 0x252e1c1894a953b) (w 0xbd2514c5ef1451 0x29cc2c982b70b4a 0x2a8601784e7099e 0x1a6435084630989)))) (q (q (q (w 0x6a2350caa10d7e 0x1124130879705ca 0x1e340cf8a290162 0xd4c1b884290d42) (w 0x1e3c47b836506a2 0xbc397873f0f16 0x10c086800701de 0x11c0b681710246)) (q (w 0x71c0f081ab11b2 0x7242b382c90392 0xdcc2e341c98592 0x163c17a84ab0d43) (w 0x13f435385650ab6 0x72416989ad0556 0x23640038047009a 0x21c38f41c9805e))) (q (q (w 0x24193816e8d7f 0x13f40e4816f0116 0x71415582d28393 0xc9e01784fd05ea) (w 0x24412b8561042d 0x68c0f381e109fa 0xc9e19388f78006 0xe8c11784170ff9)) (q (w 0x15842b3841b042e 0x1ff210bc2570ab6 0x8cc2b0841b0746 0xd7410b826f082e) (w 0x67c09f8111027a 0x2440b6816f0006 0x1084098818b0312 0x5bc0b6855b0ace))))))))) (q (q (q (q (q (q (q (q (w 0x13f40e28091135a 0x724001800511ee 0xd0c3b4413d805e 0x1cf210bc77b0393) (w 0xf3a137c78108d6 0x1ad426a434390fa 0xe0c1e643a38c1e 0x42e0858168882f)) (q (w 0x5b235ac13d042d 0x23de43187fd90c2 0xf9c53f4aa18d6a 0x1e341f3883694ff) (w 0x1e443c981910706 0x1c7c3c5873f0f12 0x2a8e107855b02e2 0x49407785670522))) (q (q (w 0x1ad4430816f021e 0x159c5514aa59542 0xbc55282f10d4e 0x5bc087812501de) (w 0x2a8655086b510c2 0xbd41ae89230851 0x1a9c551c5650ab6 0x1fdc16982ab061e)) (q (w 0x4945508009038a 0xbc430816f0242 0x1afc0b74aa18d6a 0x1afe35a8aa1023a) (w 0x2354550c09102dd 0x1a5a552c20d024a 0xf324aec45312ba 0xfac553c6970d12)))) (q (q (q (w 0x2aa63c9838308b2 0x1e443c5855b1092 0x83c35f823b0be2 0x1ad454f80ef154a) (w 0x1a9c14882f08d7f 0xbc35a86bf10c2 0x4941478aa2953f 0x2a8454782910d4e)) (q (w 0x21cc54f80090122 0x2a7e01786b50d7e 0x1afc54f811d07dd 0x284c35a46bf8d6a) (w 0x67a509c6bf10ea 0x6a420a8331098a 0x21d401782e90aae 0x1e5c23485c2953f))) (q (q (w 0x1e2c3c688270f2a 0xb542f7819f0e5e 0x170e18d82f7005e 0x170c26285570829) (w 0x1f40468365153e 0xd5421a801b0012 0x270c3fb842906a6 0xc2c0b781690556)) (q (w 0x1afc43a82d30d6a 0x11844c388be8b87 0xd0423f85630aba 0x237a4c3c2f50346) (w 0xba40d4833309d6 0xc2c15587f7130e 0x261e43a802f05a6 0x237c1ef83730d61))))) (q (q (q (q (w 0x1fdc17481a90666 0xf7e43a82d30556 0xd0423f83db08c1 0x261c1ef82f50346) (w 0xb4c18582ab12f6 0x221efc875005e 0x261e03e897b8106 0x118454fc04b1519)) (q (w 0x10641ef819f0286 0x5bc4c381690b86 0xbc4e182d30616 0xf7e35f88750d6a) (w 0x284c1ef81670629 0x48454645c38d6a 0x284c4e185c302d2 0x170e35a86bf10ea))) (q (q (w 0x10544ad857d03a1 0x1e542f284c50f32 0x2a0c2148355086e 0xd84169812504e2) (w 0x270c090800906ba 0x5bc0c888750fee 0x1afc35a85c302da 0x1e4a2beca1307be)) (q (w 0xf9c3c885c38aaa 0x1a8c2c584bf09a2 0x115434a88351136 0x1e243ca878f08d6) (w 0x17bc3c5878d0e7e 0x241b083630be2 0x3bc0908125021e 0x1fdc0b6816f02e2)))) (q (q (q (w 0xb4c13886b51386 0x15f435f88751426 0x5a40a8819e92b7 0x6c00481210082) (w 0x1064c38439086a 0x10a2551c1250629 0x15f44ad8aa30082 0x284c3fb89c307be)) (q (w 0x1afc43a802f0d6a 0xf7e0248a8c8083 0xcfc2bec7050351 0x270c0f08875051a) (w 0x1ad435f8875023a 0x1041ef816e867f 0x484464495b867e 0x21d4020833f12b6))) (q (q (w 0x5ba020c6bf0d6a 0xa64189433f8036 0x1afe04b816e8d6b 0x1eca35ac7050d69) (w 0x2296452874308ea 0x128a464c2990631 0x178a40ec4c7103a 0x13443b8495b8b4a)) (q (w 0x2a3611583149427 0x1852555c3c10a9d 0x23dc43a46158306 0xd441a984a291ef) (w 0x225e4528896955b 0x1792452c52d0ebd 0x27ca555c5e31556 0x224f9c449030a)))))) (q (q (q (q (q (w 0x2032557c08500fe 0x21412b48f791ee 0x101c20683569563 0x211442c849c9567) (w 0x2ad621d84970776 0x16d41a989310b99 0xeb437d4ab78b96 0x15c411181db054a)) (q (w 0x17dc2b985d70baa 0x175608c8460875b 0xc4a37dc3550825 0xf9c25f4ab9809a) (w 0x2af627a85729577 0x289a55fc02b01c9 0x25dc45b4a27866a 0x141c2c048b78a7a))) (q (q (w 0x178c55a85e692ef 0x12b41c1882e956b 0x16042ab8510905f 0x16bc19785e28a23) (w 0x2b0e44d858a9583 0x171a562c4050989 0xe0c22b4ac78b5e 0x2b2e20783569593)) (q (w 0x1382566c59512ad 0x141b246b98d72 0x14b44b34acf8852 0x7f428e49678bee) (w 0x2b4e234875895a3 0x4ca56ac4630bcd 0x23743c64ad7809e 0x13443f885f291bb)))) (q (q (q (w 0xd1407e89528fe3 0x2b6601780e692a7 0xa6a56dc89f10a1 0x2b76158858f018e) (w 0x2b7e1a983550829 0x156c4248aa90f21 0x64438f8aa98ac2 0x1124077878b0f1a)) (q (w 0x243cb816f0246 0x31c0e285cb10c2 0x4f416782d115ba 0x17c417b88510e5e) (w 0x4f656d81c9068a 0x13f21a2c6d30ae1 0x1a3a09ec2f7027a 0x17c656c816d0182))) (q (q (w 0x6f40e283750059 0x10e4448468f85a2 0x6340c3868f01d2 0xb3c0e285f1059e) (w 0x13f4017821705a2 0x4f6428813d05ee 0x277a10bc86f02dd 0x8ec42445f182e6)) (q (w 0x1dd41f3876a8d1f 0x277e24084c69123 0x2a0a4e3c43b138d 0x10242a34a83818a) (w 0x24ce25789328a8f 0x27d246dc5f711b5 0x17dc46549f58bea 0x1b7e25686de9197))))) (q (q (q (q (w 0x24f24bac4af12e9 0x12b44a6493d8962 0x203e257880e929b 0x2aea500c4a91401) (w 0x17fc4b44abb8bfe 0x1fd62fd87f492d3 0x1b12475c5f511d5 0x17fc38346c5895a)) (q (w 0x250625889408e0f 0x27ca4c0c5fb1301 0x8ec55449f38bfa 0x264001809a9553) (w 0x26e43f880c8133 0x203a27bc5ff09ed 0x12a453b4347868e 0x21fe2548aba901f))) (q (q (w 0x29324c1c5fb1305 0x12a43834a4d800e 0x1bc625686f08e0f 0x2842414c5f91051) (w 0x17dc3ef4a118006 0x29de0308aa88fbf 0x153a4c5c5fb1315 0x187c03d4aa9845e)) (q (w 0x16dc2c94abb8002 0x7144d645b7927e 0x2b6e26884e295b3 0xb3a4a8c00312a1) (w 0x31c0044ae18082 0xb3a571c041059e 0x21440e4804115ba 0x1042e54ae585ee)))) (q (q (q (w 0xb42572c85115ca 0x47c00481c5064e 0x13f442881c90246 0x29dc38f411f85ee) (w 0x28a43c68191064f 0x5c4086878b0e7e 0x5b457180ef023e 0xb4412a81c502de)) (q (w 0x21440e4813d0082 0x1cfa08fc2f709fa 0x2b9408f413d8302 0x7261f383d0823f) (w 0x18de31b866105c1 0x1312330c99f02d1 0xd4c1aa8435082a 0x13be277859290a3))) (q (q (w 0x267e16881c50011 0x29de39183eb0f39 0x5ba40ac0871029 0x30e126824b0186) (w 0x1482125c38308b1 0xb7c3f7424d8706 0x1fbe147881685bf 0x279a40bc5450bcd)) (q (w 0x29b2571c5450b62 0x20040524ae589ea 0x2b9e14281a89003 0x2ba63e885970f99) (w 0x1bbc18a804f0255 0x10ee21d89d2809f 0x1dca575c4f50b81 0x1832576c52d0ac2))))))) (q (q (q (q (q (q (w 0x1832078c0f301e2 0x46c23040f381aa 0x232c30188da95df 0xc541988ae68c07) (w 0xca425e4af18632 0x2bce14783108653 0xb3a57ac28f059d 0x178a57bc1c115ce)) (q (w 0x17bc45745b18b62 0x19c454185e4915f 0x2bee1f588da95f3 0x6a24a4c46d1291) (w 0x28142d94afd8666 0x13a502caab0b62 0x64168404f88ba 0x2bf61978afc88bb))) (q (q (w 0x180a57fc45d0011 0x8cc2d84b0187d6 0x70c5734b03940a 0x27d2582c2cf05a2) (w 0x2b12381c5f50e06 0x9ec1614b078832 0x273617289cc9613 0x2382585c32f0625)) (q (w 0x1a2c1e942bb8576 0x201c1a34b0d8e22 0x81c3774b0f80d2 0x1e7c0d9876a9623) (w 0xd1c07a87429627 0x1b8c2c3474382c2 0x1b8e13d84d115a2 0x18be2c3889b0c5d)))) (q (q (q (w 0xc0c0fe80f50e91 0x1d0c31688390602 0x2c562d285c88e87 0x2c5e3ce83830f51) (w 0x139a58cc845098d 0xb0432d86bd09a2 0x196e1a481b304f6 0x2c6e3b381fd0ee5)) (q (w 0x1c5258ec5fd0fd5 0x1fb238ac1830302 0x47c52f4b1f8bfa 0x3f4083873894bf) (w 0x2c8e44086de9643 0x194e1218653079d 0x250a120c2410c75 0x17dc2f949438962))) (q (q (w 0x3d42f84b25823e 0x1ab608f86ac964f 0x682594c20b15e5 0x223a595c1d7054e) (w 0x126a596c8dd0b5e 0x2cbe0a6814900b6 0x1e4a598c34d0ea9 0x6cc3df4b338faa)) (q (w 0x2cd612288110ee6 0x9b259bc52d15a1 0x7a605980af03d2 0x184a136c18f0995) (w 0xfac4794613834e 0x19ac22b4b398bee 0x2cee231814e8cd7 0x268233dc46f0cf5))))) (q (q (q (q (w 0x11bc33f49a187da 0x11144814b3d88e2 0x19ee238867a9207 0x6e259fc6b309a9) (w 0xb5c30741b98022 0x62c0b442d785b2 0x1540a4460f821e 0x2d0e08983129683)) (q (w 0x12fa5a2c8b90a39 0x4343ec4b4788d2 0x2d2e08186009693 0x2d362968b451649) (w 0x132a507ca0f0c75 0x123c5594b4f8802 0x115a5a8c4cb098e 0x95a5a9c5db0a2e))) (q (q (w 0xfd45a34b558356 0x36c3004b478bee 0x1b7e34986de96af 0x47c3f24b59927a) (w 0x2d76235897096b7 0x1622064c4330191 0x16942f244338b2a 0x2d86190860896bf)) (q (w 0x2baa5b1c3e70fc1 0x201c49e4aeb8bf6 0x47c23587ea900f 0x2d9e0f7858096cb) (w 0xb6616c81ad0581 0x2da6123815d058d 0x18245a5c0ff1695 0x2da419181b1035a)))) (q (q (q (w 0x21544898301063e 0x47c31d86190cbe 0x2d5e06c8b5696d3 0x176225dc4450975) (w 0x7f446345d988d2 0x1b430548c7823e 0x10245654b6b80e6 0x2db60fe83009597)) (q (w 0x19fc1c383e50799 0x16405943878d02 0x172c1588ab696df 0xadc15985e2956f) (w 0x2dce2d785ca96e3 0x253a367c6cf0a75 0x1e41a3494f8902 0x23061c188c096eb))) (q (q (w 0x131a5bbc1bd05a1 0x29c43cc4b798332 0xa0e485828296f7 0x266a485c20715cd) (w 0x1c4c18c499b841a 0x2f414147138626 0x1d9453c88928507 0xf9c3944b7d8eaa)) (q (w 0x290a390c8770e42 0x255a43bc315046e 0x233c397495788d2 0x2dfe03c8162919f) (w 0x2e062d782ed0b95 0x2e0e07b846b11dd 0x37606e86050c4d 0x1d22302ca850d45)))))) (q (q (q (q (q (w 0xccc40b46279706 0x14429285c4902f 0x1e24035871e8a4b 0xf9c503887e8b8b) (w 0x2a165698762940f 0x2c72364c6010d91 0x2b4e3cb871f07d2 0x28da135c26b0b99)) (q (w 0x18d451b4b858dbe 0x2e260838842970f 0x2dba5c5c633146d 0xe9c22b4b6f84ce) (w 0x119c48487eb1102 0x2e3e02c814e971b 0x2e4600180050255 0x2e4e0d48ae71615))) (q (q (w 0x52a5b7c40316dd 0xce45c74b9580b6 0xf1c05f8ad6971f 0x2e66067814a972f) (w 0x3340714b9b890a 0x2e7e0f182d0973b 0x2e8617785090b99 0x2742594c3331651)) (q (w 0xa345a149d185ce 0x2e8e08980089687 0x53a5d2c055015d 0x9ec3564b97972e) (w 0x12ee1f284ba974f 0x2ea617685a90b95 0x6a2461c8c30a3d 0x14b43d14bab85da)))) (q (q (q (w 0x14142e44bad8f42 0x122c2f3450585de 0x2ebe232867e8b93 0x1eb200ac1e30029) (w 0x207a5d8c7cb08d2 0x3aa5d9c593018e 0x209c39f4b9f973e 0x18345c6867e976b)) (q (w 0x1b4039815b02ba 0x1dec0fe891c976f 0x1cfa48ec271051e 0x7f44964bb982ee) (w 0x2eee235873e925b 0xe16082838508b1 0x2b6a5dec22b0351 0x2e1c34d4bbf8366))) (q (q (w 0xe0c07b8940970f 0x2ac05383c69283 0x1e1c1a38762814f 0x2f065c3894c8157) (w 0x1d4a4c8c991059d 0x1cba5e1c77d00f2 0x11243d2417b82f6 0xf9c3f64bc58e62)) (q (w 0x91427f81ba978f 0x1c5a27fc25f0aee 0x1c5638a872d030a 0x1c5e39b84490fa5) (w 0x1d443d38079146d 0x2f141f387348e5b 0x1cd625984bd097e 0x176a39bcbad0f4d))))) (q (q (q (q (w 0x2b225d6c7a7175a 0x16825e2c1610d26 0xed402944318862 0x2ae05587b28b43) (w 0x1c3c4d6801d0df1 0x1a8c1f483429793 0x228e3f288a28687 0x1e45e181070f35)) (q (w 0x2f0e598816302be 0x1dfa5e5c4f51145 0x10dc2d9426f84de 0x1f942e98344979b) (w 0xf9c27a87f50e0e 0xfb41f98430868b 0x2c7c47687f50de6 0x13fa218c4f50fca))) (q (q (w 0x1fe453644ff8022 0x13d445945d384be 0x29b600e81cc9167 0x18e41a7853709ed) (w 0x166c2ce82e10cc6 0x268437987e31146 0xb863f286d309ea 0x13fa1a7c4f513d5)) (q (w 0x584122810301fe 0x19c12f83f51126 0x22cc388863302fa 0x1f9431d86d310aa) (w 0x13fe12f8a0882fb 0x1c2a1ebc4d107ad 0x1fe4459459b8a5a 0x198e00181308b3b)))) (q (q (q (w 0x294a3fcc8cb0f5d 0x165c3fa49eb80fa 0x294e4c3816c9413 0x2cca5e7c68f10e9) (w 0x47c1814b338476 0xc1608f83048607 0xc02183c11f060d 0x47c4084301823e)) (q (w 0x105e25684169023 0xe125aec4a716b9 0x6245a44385895e 0x17c61a585f09693) (w 0x2c9a15dc2850575 0x17dc4d0434b8696 0x240e25489029343 0x2d1a55ec5fb1579))) (q (q (w 0x17f425d4b27894e 0x22ce2fd88b28977 0x2b8a49bc48d126d 0x47c3ef4ae3834e) (w 0x19ae08f866a8fbf 0x2502429c34910a5 0x47c489494182ea 0x2cd608f8b349227)) (q (w 0x29ba4abc5f912ad 0x47c5074a6f8962 0x13e0278314941f 0x201a586c4ad1619) (w 0x47c3a144b18962 0x201e2538b828e87 0x240a584c11f1611 0xd2416c49038bfa)))))))) (q (q (q (q (q (q (q (w 0x12ee25484ba85b3 0x2b222ecc5f90bb1 0x47c5b64ac9895a 0x16ae2d58936968f) (w 0x24b249bc5ff140d 0x17dc479492d823e 0x129e253895691e7 0x11521a6c34d14dd)) (q (w 0x12b45874957895a 0xe1e2548386895b 0xf3a254c4af1239 0xd4c37d44af87d2) (w 0x59c00e82168df7 0x247627a84fe82cf 0x1d2236cc6d916b9 0x18641814a0781fa))) (q (q (w 0x11c3308afe94df 0x1eda57fc16902da 0x2d240044b0f8a5a 0x23342af839c96db) (w 0x2f4636b8abc9707 0x2af25e9c175146d 0x20641d14bd58a5a 0xe8e2968b371036)) (q (w 0x17023efc3eb0fbd 0x10c43e243ad875a 0x714045821697af 0x10414682d1133e) (w 0x13443e5499f95c2 0x5a449d813097b3 0x1f7e12f87de97b7 0x2236ec6dd1565)))) (q (q (q (w 0x21544084bdd884a 0x2f861b1800897bf 0x24b25f1c1fd1225 0x13d42e94be584e2) (w 0x2f9e0d5843c8ba7 0xf762c583dd09cd 0xf72273c1ab15b5 0x20425f4c8ad0d76)) (q (w 0x11d41944beb80d6 0x2bfe0208afe8653 0x1d525f6c4d107b9 0x247438f417b82f6) (w 0x1d9448ec78f0f26 0x1e54194873e97df 0x2fbc5a487930f32 0x1f438f43298572))) (q (q (w 0xca40b8818502d6 0x2439782b90242 0x2c402a819c8653 0x78c0e64bf1816a) (w 0x1e64504879483c7 0x5aa504c78f0f26 0x5ec0b8886110de 0x2fce0b8817b10c6)) (q (w 0x16dc4d3825111d1 0xa3c3338a9d0fde 0x136415d85b691d3 0x1dea15dc28f1202) (w 0x29c45eb4a9d823e 0x2f5e0c4816894e3 0x198633086111229 0x1124570828d0651))))) (q (q (q (q (w 0x2122194c72f0572 0x13d42968bf31402 0x1e4c3cc87910892 0x8ec2b0872f0f1e) (w 0xa3432543298652 0x2806224872e922b 0xca61948bf59412 0x192a49dc93b0011)) (q (w 0xca4474c28f11d2 0x2fde2cb84a68653 0x29c25faca9d17e9 0x2a742c187930842) (w 0x24ea538c32917ea 0x29c40b8817b0cc2 0x1e4c5e3868e9277 0x5c444f817a94e3))) (q (q (w 0xca454e893b14e2 0x5c43fe43299402 0x61c21c80d08ffb 0x7340f18b9f01d2) (w 0x225416782d1050a 0x24ee15c889f805e 0x13d42cb84d10d71 0x1e3c3cc87950f22)) (q (w 0xca449d87930ac2 0x24ee0c688628d73 0x28223fec8630ff9 0x268c3254a098d72) (w 0x1e644d1c7950b2e 0x29c635c8909115a 0x13d42cb852d0759 0x1e3c3cc87950f22)))) (q (q (q (w 0x1bcc369843f0ac2 0x25921d6c7e50dfe 0x5c43fe4965854a 0x15844e087c68ffb) (w 0xeb43e08ae90f9a 0xeb635c8a0914e2 0x5dc15d81170e7d 0xeb235cc7550012)) (q (w 0x6ac16543ad91d2 0x10f42cb85890b82 0x1e3c3cc879509ea 0xb4c06389ac8597) (w 0x22b435d82ca8f9b 0x1f94484870d0de6 0xb2e3c983ad153a 0x206c296855f0f21))) (q (q (w 0x2c9417087890dae 0x1e3c3cc877b068a 0x2a743b282bd01be 0x2f421a2c329075a) (w 0x2f2c592852d03b6 0x1e643bd879105c2 0xaf41a285610f1e 0xca41d68a9d01be)) (q (w 0x42430041db8f26 0x10f422a885f036a 0x1b5c35e86991342 0x2c9401884690e22) (w 0x1dec004878b09ea 0x10fc3b2878f0f32 0x2a742108425088a 0x4261d682cb03b6)))))) (q (q (q (q (q (w 0x1e4423486f11091 0x76e11d87990f16 0x76a170c4691195 0x2a7421081090ac2) (w 0x4263c983ad0596 0x1f40edc9150011 0x21bc5f782b902de 0x1f400442cb8572)) (q (w 0x614330816b0e3e 0xae443782cb02e2 0x63448e41858e5e 0x1d940c2816902e2) (w 0x1cba0c2c2b910de 0xae40c28449113e 0xb6c5b18788830b 0x2e4a165c1bd0ace))) (q (q (w 0x1e2a194c3150666 0x45c094873f1452 0x834165832901de 0xbd412882908597) (w 0xa344e182cf037a 0x2fcc39782cb0012 0xc645858a888597 0xb2e165878e868b)) (q (w 0x1e4425e84d10c09 0x1cfc3c5856108d6 0x6f419481170252 0xeb6168820d0356) (w 0xeb4302c8950011 0x221d6c02f0f1e 0x206e19a899b1686 0x1e3c27a83ad0595)))) (q (q (q (w 0xca41998af88597 0xa140de8a890352 0x1cbc01782cf05a2 0x5dc3aa43ad8892) (w 0x1cfc1d682cb0ffa 0x269a165c7951036 0x11c0d481bd0d4e 0x2bcc18c832f0666)) (q (w 0x2f741d6c28f041a 0x1dec08481850596 0x5ba0c2c793023e 0x2fc2165c86f00fa) (w 0xf8448381e30102 0x2f1c58f82db0f12 0x13fc38f84b31796 0x1cbc224878f09ea))) (q (q (w 0x1c7c00482cb0eca 0x11243c784f509fe 0x1e2a16dc7650e5e 0x45c094873f100e) (w 0xb6e48a82da89ff 0xb6c0b8870902f5 0x24544d7809285b7 0xfd445986d310fa)) (q (w 0x5a40b7818d0e3e 0x3a2384c78f10de 0x167438f40e9828e 0x64c5a041478eca) (w 0x201c21c873f066a 0x167627f878b0852 0xca619482091725 0xa44e881931321))))) (q (q (q (q (w 0x167420c832905ce 0x243f984ff028e 0x1d943848755122a 0x20ec39f41478f1e) (w 0x13fe437875502ee 0x614084814705b5 0x1d1c40387aa828f 0x28ac0cf42db8eba)) (q (w 0x5bc0b4807d0092 0xd641c483568b3b 0x1c2608781688713 0x1e4a3fec9d70625) (w 0x174c38f4147828e 0x1f43b2878f0126 0x2eba2e9c00702de 0x130425e860d07e6))) (q (q (w 0x7a2403c44901a6 0x1cfc0c98055171e 0x12f41f0846308d6 0x8fc489481b8982) (w 0x11145db843d0176 0x201c397881b087e 0x1c7c1a3806300e6 0x2e3435186330d76)) (q (w 0x1f94388870d02fa 0x1d543c581071712 0xc43b2878f0ef6 0x206e2c186f882fb) (w 0x7a40158497171d 0xaf40be489f815e 0x4240a381850ba6 0x1e2434581c882fb)))) (q (q (q (w 0x10641c4871114f2 0x1d9408485d302fa 0x2e641ab417d830a 0x227c1fe83f9092e) (w 0x1e221fcc0550102 0x1cfc1fc8a790392 0x1f640bd875502ee 0x1b4c34588b30e3e)) (q (w 0x1d943c787e50e22 0x5c40b441c982e2 0x4240e4817c87f3 0x2eec39a417d830a) (w 0x1c7c0c68bd70112 0x1f9435186d31166 0x1e2a0e4c16f02d2 0x1d940e485d38846))) (q (q (w 0x201c06e41c98012 0x18cc1a3807300da 0x1f943888b8d0d46 0x1d542e981071712) (w 0x1dec3b282bd0392 0x532036c0090172 0xac24b8b8f1312 0xce40a440dd8052)) (q (w 0xb8c17381a900b2 0x1cfc06580dd01c6 0x5ec534875502ee 0x24036817102d2) (w 0x61408484b30f1e 0x1e42036c17d028e 0x2f1c3c4855f13da 0x1c3435d84f50862))))))) (q (q (q (q (q (q (w 0x15c428a898a81c7 0x13d422c8455096a 0x1be20bec445087e 0x13840be878b0842) (w 0x1b4c34c86bb01c6 0x17443f287110e1a 0x3bc003878f09ea 0x5c40b640e391b2)) (q (w 0x125c2f441c9808e 0x2bc0f482310056 0x2af41f0852b0166 0x7a63f286d3069e) (w 0x7a412e825b0c6d 0x228c3fa82a70b2a 0x1c7c06f84f5057a 0x1d943f286d31166))) (q (q (w 0x12dc22a41e98f1e 0x5c4388869903d2 0x4643c581770e7e 0x5ec3aa81770e7e) (w 0x3bc02180470392 0x2ee43aa40e381c6 0x1b407188d882ef 0x1e4c0848185028e)) (q (w 0x162a071c87100db 0x1e442688909115a 0x9c43c787950ac2 0x51e1068319051e) (w 0xfcc232861d10bd 0x2c7c47684a100f6 0x7a63f286a3178e 0x2e340f4817d1249)))) (q (q (q (w 0x2e241a38107001e 0x18cc3f286d30ef6 0x1c3435d87110d32 0x10845f389ac82fb) (w 0x1c3435d817d0f16 0x17440bec78f0eaa 0x51c11d8031000e 0x1b40c2810901c6)) (q (w 0x1cfc36c878a81c7 0x48408681230ef6 0x2c741f38848828f 0x45c39f878b08d6) (w 0x5f20f4c23b0252 0x51c0f48031000e 0x8ec0c281090ba2 0x270a018c0e300da))) (q (q (w 0x241468345037a 0x10945f387cc81c7 0x1e3c38686bb0012 0x1b40c2810901c6) (w 0xa3418c40e38062 0x5f65dd878a828f 0xc6071803111b1 0x5c43ec8b4102ed)) (q (w 0x38e14d82ad055e 0xd920f4c1ab09c9 0x2cc2b3829b86e2 0x2f2c25c857704b2) (w 0x1aec0f482d105aa 0x13d43f2870d0da6 0x29a40bb805500fe 0x1e3c25981710c7e))))) (q (q (q (q (w 0xcd43fe42a78012 0x7a421287cc855f 0x1e3c27a870d0d76 0x1c0b48177055e) (w 0x1b40c28109054e 0x1e22084c03102e2 0x92e3c8878b0496 0x7a616a81e905a1)) (q (w 0x15dc12c8b5509c9 0x1aec0f48bcb0972 0x13d43f2870d0da6 0x2364023804d0f1e) (w 0xc403681850212 0xd92018c7970f26 0x1fcc036c42906a6 0x1c0b78871011a))) (q (q (w 0x7cc51c41098eaa 0xcd418a81a50b62 0x2fb43a641858652 0x6920f4c46b034b) (w 0x226c0f488ef01ee 0x1c3416d86270d76 0x15542ad81550572 0x6120d2c1090062)) (q (w 0x1e543c8879909a2 0x226c36089a30f1e 0x55415c870d1212 0xc2084c1a50212) (w 0x155408481858ab6 0x8343f941098062 0x1e2c084828f0632 0x1fc43c8410983b6)))) (q (q (q (w 0x4220d2c78f0f2a 0x1cc2084c0310ab6 0x7a63a08757113a 0xa9e3af889d0e65) (w 0xabe3c884a90ea9 0xb6e3e5892d0ec5 0x244c18d84511185 0xd1623181fd118e)) (q (w 0x1e42254cb75054d 0x1e643258271068a 0x1b0434f88ed0ef6 0x42427e87651212) (w 0x1d54049816e896f 0x1c5c44e82da8ba7 0x187637885d28bd3 0x1874153c2a70e91))) (q (q (w 0x1a645ae88ef020e 0x17a444b461d8e22 0x1864259861d08d2 0x1bc415345e98c76) (w 0x2d74477810703d2 0x1e820f4c7110d32 0x7a41a287490952 0x1dec5ae85e90ab2)) (q (w 0x1c224864b04e2 0x1c4434c86330062 0x13f43b289090d82 0x2eda084c4b70212) (w 0x1d8c0558b890176 0x1864388863305b6 0x156c08440ab8c76 0x155401841098062)))))) (q (q (q (q (q (w 0x22084c10903d3 0x61408482a78e1e 0x15543c841098f16 0xb6e50a87fc830b) (w 0xfa437384630c2d 0x12c38f858708c2 0x5bc2e982cb04e2 0x24540ed815515c2)) (q (w 0x13444df855b0572 0x1e543c780310f22 0x165c08480310aaa 0xf720edc7990f2a) (w 0xb2e26886bb1136 0x3a21a2c9d71325 0x167418a846103c6 0x5bc024804b05a2))) (q (q (w 0x12cc1a280070082 0x1e42074c5550572 0x118c44d86c107ae 0x23b438689090aaa) (w 0x76c074878f0f2a 0xd92074c0310212 0x10642ac899106ea 0xae4397802f113a)) (q (w 0x614165870c83b7 0x11240ed878f0f2a 0x156c018810901d2 0xac451740e98062) (w 0x3a421186f883b7 0x3a6018855b0212 0x3a20f1c2bb0011 0x1cfa074c1090842)))) (q (q (q (w 0x1b2084c79908ea 0x31401882b18ab2 0xaee0748a3d01d2 0x1be2165c55b0c95) (w 0x3a452883458ab6 0xaee018855b0576 0xaec018828f0595 0x9bc5f1874887af)) (q (w 0xa9c325810d04e2 0x192a137c76501de 0x23b4235826f055e 0x1e2c3b284fd0966) (w 0xa9e15d80e907ae 0x1ab2055c0ab0f0d 0x1dec1388671116a 0x2ac01884630596))) (q (q (w 0x11a4259846b04de 0x111407480ef11de 0x13f43b2878b087e 0xc42ad82a707ae) (w 0x2ae0f482bb0842 0x1e62074c3f90571 0xc6c3ca878b17ee 0x12cc5348171165e)) (q (w 0x37407241e982ee 0x32c20e81e90196 0x5ec53481770562 0xc425980e907f2) (w 0x2206ec0ab02e2 0xd120f4c1c914a2 0xc406e8a5109fe 0x181c35c40dd8156))))) (q (q (q (q (w 0x9be0bb828f122a 0x283c22a831b1675 0x2424440879103fa 0x1e2c2aa8755020e) (w 0xc400480550ef6 0x5dc2598a6902e2 0x9bc21280ab07f2 0x2ac07483f90eca)) (q (w 0x156412540dd81ba 0x220407780310aaa 0x3740f482b91212 0x72400440dd8156) (w 0x3a60b8887b07f2 0x27440d4820915e1 0x29a4004864b050a 0x5dc0b8817b0966))) (q (q (w 0x38c32541c981d2 0x3a453480090392 0x108c05584b301ba 0x45406e842101ba) (w 0x2ac06e80e902ee 0x376268824c8157 0x60c38f40e38f12 0x156c05540e98e7e)) (q (w 0x7263cb80ab8062 0x295a0f4ca911545 0xcec2f2426f84ee 0xa9e2d2847f10ba) (w 0x2bd2157c18b02d9 0x21a44d642b18fde 0xaee00281c50122 0x1182165c20d0631)))) (q (q (q (w 0x169c25543458722 0x2c6058819a87af 0x39214dc29b0989 0x7f418243dd8872) (w 0xd1609183448953 0x12de1c8812908c1 0x16760b78a9705a5 0x85c147812110cd)) (q (w 0x169e1b08008842f 0xfde1fb85ab07f5 0x12aa2f4c3591089 0x1ac3ef443b8876) (w 0x187655283188c2f 0x164a313c1710995 0x11ee2e581ed08f6 0x1dcc39d867d0ecd))) (q (q (w 0x16945328b5e8cfb 0x1ae648885ea8d3f 0xe7a36cca21098d 0x163c53a46e78766) (w 0x3ac15a80d08df3 0x1843f240d181ca 0x1cd646787688e2f 0x1cee2fd85f50fa1)) (q (w 0x1f2c3d38ac90f65 0x1e1e1da839a8e9b 0x1d3422a87f90f59 0x1f46030885b1102) (w 0x1e6429685f71295 0x1cfc3c587910f12 0x1f3a3efc0610f26 0x1d7a3f7c5f50bee)))))))))) (q (q (q (w 0x1fe63ac87570de2 0x1ff6030810708a9 0x5ba395c0690e55 0x6c41f46b18d62) (w 0x5c446e84be900f 0x5ec3c6483f80c2 0xe0c590866a90cf 0x5cc3aa486980c2)) (q (w 0x19aa0b9c73f0e5e 0xe0c03080fd064a 0x2b2417e88ca8cd7 0x22e434c86ff0a3e) (w 0x47c59287110fca 0xe0c030852d0bee 0x227e035865290e3 0x228e510818b1061))) (q (w 0x22d6030811f11dd 0x7f4461c55b0ec9 0x1e4439f866b11b3 0x1e643c484630f16) (w 0x451c5551146 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(9,515043509127709532471063355532),(10,126455515504777),(19,905311496300560519),(23,12416393279),(24,614090803521052000414520320094),(32,12416442431),(34,6494024117452704669832),(39,66800641758581733673123996),(48,95),(54,8929260079450311245958),(73,87420973473870),(74,100616522227758),(76,927837191354318991),(77,100065357193279),(83,71334740848004539675189385),(85,614087779472288341232139903070),(88,4219177001118470015299023543566472),(95,8117414157133615882380),(97,824256050333212819),(100,10183021592041931055122),(104,7822140148965404983432),(110,109412029908202684592807978),(113,109415387251655096578826282),(116,85771571437601),(120,1841989291971141638),(121,15089576277628300705802),(132,138548934877277),(133,87971601817747),(138,120407060603014),(143,516155),(150,981886983952629915),(151,1695790),(158,85768416796697),(163,842273747041992851),(179,842264950345031835),(185,86871888822305),(187,86871888371745),(189,86871619936289),(190,119857237205085),(194,1974378),(208,222104838832168),(210,73148646198809850488012838),(220,10847144907794660253719),(221,30829600828698431366184966),(228,74961887142613322904117342),(231,101716973535290),(232,127551738388595),(237,139102986346675),(241,5111781311830436381587432015020166),(244,8080520683829738029195),(246,16712106153),(247,70427603630808318149271692),(265,128658296430691),(267,8965959893569145757830),(276,128452353101016640017219596),(288,38689094494803559316799526),(293,12766200861180407037978),(294,13355924648408021327914),(309,9187523481139364069520),(310,123709018071193),(311,2332732137901572505995236178280458),(321,34456525915544701768908806),(324,1121529913046130869),(328,102816753819818),(333,1035951624118976646),(337,112443752373287390525800532),(339,626472924476804479913089728668),(343,123705729720462),(344,9298276039463032807607),(348,11678236735),(349,8929210520610876416135),(357,842270998598467723),(363,1842038771873669164),(364,11437526291494759424041),(365,6936818045462168944774),(367,299606879753503323454850826265),(368,114852565058373787260248124),(383,916185041101089603360024649755),(384,1414163272303001642),(385,1414163272303001626),(386,1414163272302936090),(387,1414162721943142426),(399,11585118260682304167978),(403,96216931852314),(404,9334894775043940892811),(415,10671571079),(417,106691282672723124969152526),(418,990912328303370379),(419,10551947470165694996494),(421,86441664356074460052430873),(422,4722722293080878473238),(423,316949224232528776009104212016),(445,1121529913046163637),(448,13355929156954645700650),(450,1558304301049438219),(451,8276050094276237460502235176337418),(452,1139531116476752026),(453,1892464),(454,102261762416683),(455,1139539913039519898),(464,981886983818403978),(465,4237642543515028428393852329292736487647207468),(470,9335146978823103701131),(476,62871706699349633019265160),(490,14228791499),(491,9187573055373639852232),(492,16712007797),(493,123709823811787),(494,117108727029896),(495,11476811919),(503,102815746965651),(507,76473524289237686672826575),(508,10671570977),(509,123709286916303),(511,132506252443855),(514,132506252378321),(523,1504261105521393743),(527,9335174031211086176456),(536,174245177351909006016041866308099236151328),(537,203426093752370),(541,76171514204273412019036360),(542,1612355194636263462),(550,4427619444241717592088),(558,101167351849095),(559,6899870506971322073231),(573,9187577560622265974936),(587,139103053611165),(591,1135030266232520860),(592,106389641527148872540094481),(595,4612208489316584243260),(596,11585037196439035699226),(597,1121530463741853896),(598,316940156034318402448647249937),(599,100948885029553636389298190),(600,38688541092472550863355921),(603,990912328303599755),(605,12987052816778924777545),(621,1914089222441615402),(627,13208620921142909927527),(631,1099011915244781735),(635,13577312604388663763017),(637,36573880323514957748928556),(638,12483674175),(639,842258351462817825),(642,1121530463137374361),(648,74962293209714411527602344),(657,9335169523209855262874),(658,130305953980587),(671,76473708765686172778922184),(675,1085495067303846033),(676,1139531665762648237),(681,1135039063399309484),(702,842274846687953050),(717,316950433269073898224575283262),(718,4685746705054645449021611641487494),(720,66800715464475091397607563),(721,76473745650166570851860680),(723,13892731018),(725,76473524289237686672859340),(728,9335169527061367193780),(731,9298276039463032750258),(737,1925232),(738,113259361722383),(740,1139540462795194525),(745,84672193871902),(746,990912328102027403),(748,14020088509750865256508),(756,139103322218703),(758,2596428235151315378489095767769102),(760,86441664338046867269173273),(761,233105055793214),(768,213856219643910),(769,37783101309053563100954672),(770,842274297670090886),(771,1139513522008596634),(772,213308745809960),(773,222652312666118),(774,224851335921670),(775,123707608785053),(776,1035929630799093894),(777,136351858401432),(778,264948488215860274008162443278),(779,37783101309046414865981457),(780,3547451),(781,2596457948433337590067969590419516),(782,8080516175283382116506),(784,3514641),(785,3547409),(787,15101198369),(789,3383583),(791,1292596872448065586),(793,3514655),(794,3547423),(795,2103172047373022330904),(796,220455571390504),(797,237503102304318),(798,3187043),(799,788217906391629963),(800,9335174031210079281335),(801,3350823),(802,3186987),(804,3252579),(805,1035928531555958918),(808,38689094494803009225408526),(809,1906744597028558015456429025345550),(810,3099395317538511470598),(812,38689094494807957900247062),(813,34760565381055563587575855),(814,10588710352276196474902),(815,3547447),(816,69519986919886462005698694),(817,8043618171440365453447),(818,123709890977992),(819,1859759),(821,309517351981630540618521722909),(822,113810192195719),(824,16645005491),(825,37480131907821365445066780),(826,1135043461982617789),(827,8634085096041432768608),(828,3318109),(829,1824026575072108616),(830,6369256027706776000641441565368346),(831,224306009833544),(833,3023183),(836,3481935),(837,3514703),(839,1433678),(840,13356005721448725102666),(841,2842911),(844,3514715),(846,827043686533885362014318616652),(847,9335174031209676587160),(848,16712106185),(851,833262149740863630),(853,3023201),(854,4722789854223926706202),(855,119853948723275),(856,1035941177415950490),(858,73146948904731627220058258),(859,136355885326525),(860,76473745668184817652080828),(861,3449191),(862,3481959),(863,62266099893248066233385094),(864,3416427),(866,3948044635120968785962),(868,200662080110598),(871,37480832969660159670714408),(872,100617260490887),(874,1666400589724934194),(875,3481969),(876,123708481208477),(877,2596428236361126785958643285753930),(878,123709085188241),(879,86744375574962615928217629),(880,85770296074299),(881,287236849716500806075570118703),(883,1053957225595887754),(887,103366643761299),(888,4722848418613416288318),(890,1892430),(891,203426093752418),(892,136905507037363),(893,1008923428546789520),(894,1053937981860438171),(896,316950433158366405037593706556),(897,37783396492988639789695036),(898,102816753819802),(899,4169401060405654708286),(900,102815075917981),(901,38690238436163497690366014),(902,230906032537662),(903,126456119541907),(904,235304079048766),(905,9298001285247925452954),(906,702645114417979425),(907,27717009470),(908,927828394320977935),(912,1080977169931051089),(917,9297807599670978142223),(918,47525012526609311545001972842673471519),(922,136351656902713),(923,9298240005716868702286),(925,138554572284025),(929,318540520065172189792365734151937308483598),(934,856730678146176996341057290266),(951,8486511180284925698087),(963,1053963823470985419),(998,133053390708902),(1000,8458388799046729633446774136340506),(1002,95667176218673),(1003,1504264404458922058),(1004,720663361889640587),(1005,3383655),(1006,3449209),(1007,76171182126839191989092411),(1008,2454451367624149564049094705676313),(1009,13872496542763753201752),(1010,227057741840446),(1011,196828218581090),(1012,38690090862203211029659704),(1013,38689205319407381120532512),(1014,38689205319405182097276960),(1015,136355549028477),(1016,38689869460746878073684006),(1017,8966153550553756844166),(1018,36574286196931022201487422),(1019,133603213631654),(1020,579421832443497163427190128670),(1021,116562259992721),(1022,1558296054712459295),(1023,37480722275689318188646444),(1024,111526358554691710335696904),(1025,91277699689437103546294314),(1026,102814672461867),(1027,716158662817759375),(1028,1892398),(1029,10603716663),(1030,12215107647),(1031,12322934001327489499150),(1032,11142315338119512449038),(1033,1094477525801844870),(1034,123706803478673),(1035,1139543211641364653),(1036,14020088512500382261301),(1037,69520097640890996618215539),(1038,9298172442926768193692),(1039,837771247731761298),(1040,139104596893867),(1041,88521223381088),(1042,121504357154906),(1043,103914385932346),(1044,309517654397566396361548759069),(1045,136905574195401),(1046,3514721),(1047,38689574240771459292577806),(1048,132506252288160),(1049,3449143),(1050,3383643),(1051,240187873635572358946872336410),(1052,3416379),(1053,102814874558598),(1054,3121499),(1055,106394770293995350715498576),(1056,139103322103968),(1057,38689094494794762149904406),(1058,139103322218696),(1059,3481903),(1060,639022),(1061,1094477526070542490),(1062,139104060407869),(1063,120407194820742),(1064,1080987619922919568),(1065,38689426680315922522431502),(1066,3547439),(1067,127005875388591),(1068,139103053766856),(1069,3416445),(1070,139104597278893),(1071,213310893555784),(1072,96217938935951),(1073,102815075917971),(1074,139104933011640),(1075,123155906756641),(1076,3205006987011381251101328037863466),(1077,14698012810),(1078,14228775116),(1079,102815008776326),(1080,37783101309053563839307835),(1081,102816082550923),(1082,12215238719),(1083,76171071234684124352708762),(1084,1139547611231699122),(1085,120407261962387),(1086,3383631),(1087,12987016787981905813536),(1088,3416411),(1089,16644055165),(1090,1139547611097473208),(1091,139104933011688),(1092,16644055153),(1093,2744607),(1094,24181431257097000766881809),(1095,16644833409),(1096,8855364996965891448886),(1097,38689094494794762149871630),(1098,102816686727315),(1099,1135030266030686301),(1100,8633918497494601515146),(1101,3449203),(1102,87421711761561),(1103,1906744597028558015456429025345553),(1104,14698512584),(1105,623994625882493688504474918971),(1106,8633787863964255625246),(1107,136905573867689),(1108,1918659564040838266886),(1109,32340684347767820887670790),(1110,3416435),(1111,299616552599050415966396022834),(1112,91277847263391892178780174),(1113,111225640025575111036100625),(1114,576511335945691162),(1115,1139543212648267957),(1116,3481963),(1117,1013397337668722827),(1118,139104060407989),(1119,9335169527061367455956),(1120,109411771653779054783848495),(1121,1974318),(1122,4280162598438572933194),(1123,38689574254271261716135983),(1124,73146911988722732079726738),(1125,14020088508102268911676),(1126,1090000867967975594),(1127,136349642858551),(1128,14832730312),(1129,113810125045895),(1130,14697971846),(1131,14832771276),(1132,132498332278827),(1133,13577366650333239574576),(1134,16913268865),(1135,1135044011537268948),(1136,1099011914909311159),(1137,101716906573991),(1138,1013412731167121555),(1139,1139544861244612796),(1141,37783396492988639521259576),(1142,38689205319407381657403424),(1143,4722789871818260332570),(1144,128655411232915),(1145,37783101309054662612598832),(1146,1080987619922919581),(1147,102816552321087),(1148,86441664356061815668711446),(1149,35063091961365645966925898),(1150,13577312604388730871887),(1151,61057026490673648194666635),(1152,8966176068551893532811),(1153,12987052816778052313120),(1154,871548477747684348347361263641),(1156,228707009282110),(1157,6899906540717217243304),(1158,15200693646216236204092),(1159,113810125045899),(1161,4722789853673566847002),(1162,8486344547653704114310),(1163,133603213631623),(1164,15975159621249294188566),(1165,136904768413865),(1167,15906644173),(1168,130307229122760),(1169,1121528264047370440),(1170,1612355194636263522),(1171,100617193595046),(1172,136905372639441),(1173,1139547611231781084),(1174,94904624852840169098043423),(1175,62870046267194771252543623),(1176,1080992019110232231),(1177,12765561280205473407007),(1178,37480722275689318188646449),(1179,34155991763780352463994912),(1180,1139544312227045589),(1181,842260551761551505),(1182,86441110967250403264249873),(1183,133605831123122),(1184,279806791001833873330267201553),(1185,23879015334752606377689102),(1186,9335151511563212128460),(1187,846779546229530781),(1188,2535581007247460636867288379924506),(1190,104576695564619044209549341),(1191,1013430326641533073),(1192,981886983818403975),(1193,316941063208429071974319644701),(1194,1878060425422848074),(1195,1558296054712623130),(1196,24181431257096450876850193),(1197,1139547611231781052),(1198,3468402267056195059726),(1199,200666509836360),(1200,87971601719431),(1201,123705729687694),(1202,309519165997517732022860587048),(1203,37783101309060161110409278),(1204,111225787599529900205940815),(1205,103916265373864),(1206,136905573933257),(1207,9335174027361318961352),(1208,12765570287955624812573),(1209,12765709900643584925725),(1210,1558314196654088221),(1211,9187564045973885362352),(1212,3039579),(1213,716152614832693386),(1214,1085466478122434705),(1215,132503232192657),(1216,113652604392412726822567977),(1217,114852565094406983399596124),(1218,15089792453708613804042),(1219,87420973490319),(1221,61147003124512628533347499552801423432),(1222,1630361895557636173),(1223,1058466873409495179),(1224,7822248250200070234248),(1225,76473192009122789901680778),(1226,9298276040561604878514),(1227,8929066404872709161106),(1228,8965959886421984624774),(1229,846779546028187787),(1230,1058449279075721355),(1231,842273747377578047),(1232,13577366650333038387277),(1234,120960977158219),(1235,1094477526137757862),(1236,121510733349021),(1237,1139544862318362829),(1238,1089973376687325330),(1239,12323141198247436615759),(1240,1135044011537268957),(1241,1135044011537342665),(1242,1139539913106481325),(1243,1139547609687875765),(1244,8929070911221921120426),(1245,1135044011537080521),(1246,17531343052985563827470346),(1247,4722888963654916227134),(1249,102816619479187),(1250,136905506611381),(1251,134706416558269),(1252,1139540462862180509),(1253,1139539913106366621),(1254,136901614297260),(1255,136904701305001),(1256,824251651280019601),(1257,76171514204273412018962632),(1258,139100905865373),(1259,842273747645841542),(1260,8892393620597372199057),(1261,842273747109142683),(1262,1860048775021191242),(1263,123709756276893),(1264,2974049),(1265,986403230916870298),(1266,1094478076094898330),(1267,1139544862318100653),(1268,76473745663681218024734920),(1269,986376289995858059),(1271,1139547611030405333),(1272,932325396946477190),(1273,299615645646399760565159534609),(1274,14020088512500852293692),(1275,8265136760399987286172),(1276,63140926257734053179022696360545189960),(1277,1094477525197996179),(1278,14832722120),(1279,203421664567394),(1280,83571004678233),(1281,136904701190297),(1282,626472622208523650349258932396),(1283,8633778846318163615771),(1285,8965964399367460831366),(1286,1139547610829095133),(1287,4722789854223926640666),(1288,460569614185615187195867635847),(1289,8486321992267675230262),(1291,716158662817693830),(1292,1058448728716075162),(1293,1589822350877646862),(1294,94018647244934),(1295,1842004685268148230),(1296,123709890822301),(1297,13429788193594314203180),(1298,102816485294234),(1299,1139531114798727325),(1302,87421443252359),(1304,120960977551507),(1305,1013412731167154318),(1306,94905289007702009469853725),(1307,86441553689108172293513230),(1309,1103514961828012178),(1311,15975159617400802197518),(1312,8265082710607321956496),(1313,1135011021960085660),(1314,1135011021960126620),(1315,136901480038553),(1316,114852675792886373519163437),(1317,1666395091227172914),(1318,8929066404873044705419),(1319,127005942538415),(1321,87971601727633),(1322,15503884492),(1324,76473561110659443088392348),(1325,229255959961650),(1326,1878064824005910583),(1327,11437499272096421175334),(1328,13060772240176380764199),(1329,1974499),(1331,136355549880550),(1332,123155906691105),(1333,1013431426086076573),(1334,126455515512999),(1335,1950091627960090650),(1337,76170628652456088264343707),(1339,8265069165717538734161),(1340,113260301246479),(1341,17531121683048928624328710),(1342,96218006151303),(1343,2292177233700854618180047759187994),(1344,846779545692659851),(1345,16242155675),(1346,9298140884736309698590),(1347,76473487157030168680571050),(1348,842272098110234792),(1349,1433712),(1350,846779546162536602),(1351,100617260753031),(1352,94018915745931),(1353,1433706),(1354,1099002566443196530),(1356,9335151508261589835914),(1357,133053122248883),(1358,1523775),(1359,13624295567),(1360,96217939001479),(1361,986391685037899935),(1362,986391134476787871),(1363,1562800753113423946),(1364,1080994218401956011),(1365,9335151511563211866284),(1366,1135028616763613340),(1367,96217066512527),(1368,6494042137350181625991),(1369,123709286916241),(1370,1139540462124204220),(1371,623997044361407791257462661287),(1372,846779546229629067),(1373,23575750664013640577925126),(1374,13577348635934797389872),(1375,905311496300560529),(1376,1139547610761617589),(1377,231454915969074),(1378,132506252443860),(1379,139104932921525),(1380,12765628834750780792858),(1381,132505379938449),(1382,74051429380880543238307900),(1383,8929260079450714390728),(1384,13355929156955920621615),(1385,614061784394146482247717863456),(1386,139104060145757),(1387,8043694749126906568850),(1388,8929061901823173083271),(1389,13208386729564038815782),(1390,16443195571),(1391,1080981022584717456),(1392,100617260621887),(1393,9335169527061702738093),(1394,911162559004888579685101207569),(1395,842273747646120104),(1397,13872496542763753201720),(1398,6715403041492127555638),(1399,990912328102273181),(1400,6899906535768945041562),(1401,1094478076094898346),(1402,133603213639863),(1403,6899911046515666509959),(1405,111225787599529898527817745),(1406,139100906021032),(1407,100616052662335),(1408,309519165923766788373264859153),(1409,626472622208523650349258932401),(1410,1040434330609311916),(1411,132506252443867),(1412,11437499272096421175318),(1413,1139513522210095258),(1414,4722776353871411789838),(1415,8634085101539662078048),(1416,846779546028318867),(1417,8486430115490425069607),(1418,1139547611231748280),(1419,8265123242997524987979),(1420,139103322046624),(1421,8633913996085943459883),(1422,36573585135081780064796704),(1424,711654509138894875),(1425,126034464712438064106168349),(1427,106390084321065885076029457),(1428,9335147005211651268781),(1429,1819518574713471015),(1430,134705208270977),(1432,10603716655),(1433,131951059410991),(1434,747786514375139103323181146126),(1435,109412398870107956040917039),(1436,309519165923775795572653817873),(1438,1837537373954220104),(1439,222109000056931),(1442,1914089222441812010),(1443,11585037196439035723823),(1444,87421711687819),(1445,1751932692720738310),(1446,37783101309056862575353898),(1447,123708950970513),(1448,123705796829329),(1449,517286689427102108695301729244003095109658),(1451,1751930493697449994),(1452,17780290650635751476184418908645834769),(1453,227057741840443),(1454,1558298803491528733),(1455,1139547611231649980),(1456,14314948153214964662301),(1458,316941969976580762539573641245),(1459,596758433233548811791408177292),(1460,2596457942689168883803926728884255),(1461,1823983689688825871),(1462,716158662213771398),(1463,72845418363038630533013646),(1464,139104060121269),(1465,139104932528309),(1466,86441553765684210439553055),(1467,101167352111273),(1468,123709823328401),(1469,9298140851200600817696),(1470,510083890288477549353268150294),(1471,708130115142863273691581767702),(1472,139104932503705),(1473,73148720008353628869181578),(1474,2170445636063934506370168323809294),(1475,104877672438231267207782414),(1476,316941063171404971189557518358),(1477,129660651740331165289259022),(1478,316941969976580760890507526170),(1479,76472675437228434505547921),(1480,981871590655615111),(1482,66498483964537087903039633),(1483,321263112565330333312722423503567937839244),(1485,66196547657538609962229900),(1486,6789217058629136621704),(1488,136905372278937),(1489,842259452384067718),(1490,62870046285209169762017416),(1491,38689869402176441069002778),(1492,136905506594969),(1493,1121498023584923801),(1494,7707939643711617773674649356976188),(1496,9298212975316300472413),(1497,9003105606937009922230),(1498,103912170799132),(1502,98967926169768),(1503,108203104088588605979025455),(1504,2535566147130843135409465820684302),(1505,47524322924691855586246767918727815190),(1506,17780331217934466262879278285306675214),(1507,316946805790553200696800821280),(1508,1089997566144602286),(1510,136355885498548),(1511,12214452287),(1513,86441553689107622403383310),(1514,111225787635561995961163824),(1515,87421711761553),(1516,9298212923639857995875),(1517,8043618173639657226386),(1519,15975362285431414972430),(1520,15503343754),(1522,94907281256061970101428255),(1524,15534036611721088262242),(1525,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c434c1fd10d1 0x1e243c8873f064a 0x1e643c584631146 0x1a4c49948e98aaa) (w 0x1e441c18755068e 0x65c3c4878b0e32 0x156c265876502e2 0x15542478463080a)) (q (w 0x126a247c8e91146 0x12fa451c35106a6 0x1841f4806b0686 0x47c23186f08687) (w 0x123c3c5879111ba 0x26ba247c5550f12 0x1bc43d348e980c2 0x2b4c3c649078f96))) (q (q (w 0x2b22488c0610f12 0x6cc32846938d26 0x142448d465180c2 0x186e030861a923b) (w 0x198e358866306c9 0x201c0b446b1955a 0x22d2403c18b02da 0x118c39f88b581fa)) (q (w 0x1ff63fe87549297 0x132a352c6a510fd 0x1ff40c5898986e2 0x118c45a873f1442) (w 0x18408f89091102 0xf9c41f81689347 0x3bc3c487930f1a 0x2424440846308aa)))) (q (q (q (w 0x268c08f8711105a 0x1ff241fc061091e 0x2424440883f08c6 0x14a3fec061023e) (w 0x20f456440998132 0x17dc3c9483d9196 0x123e24787fd107f 0x7ba3fec06116b5)) (q (w 0x1d820f7c3bb0786 0x123c3c548a5914a 0x232e00d892e891f 0x1f4a247c48f0f31) (w 0x1843f5473b8e76 0x268e58787b88fd7 0x26be0b7813f02d9 0x214a4e0c52d1181))) (q (q (w 0xe0c34849ed80d6 0x285637887ca9413 0x47c37889710e91 0x47c484888100c2) (w 0x118c3c4878b00c2 0x132a514c48f092a 0xf4a515c40d0332 0x1a5c3c886890706)) (q (w 0x1cfc38f897100d6 0x644517c0610eca 0x2114231855b1062 0x22243c94a39892a) (w 0x2dd434987909113 0x1d54590855b0eca 0x22244188a3902e2 0x211451487890f16))))) (q (q (q (q (w 0x1a4e2478463092a 0x18439a86590ed1 0x1f2448287329453 0x1c44378882d0f6e) (w 0x1bc43c8473380c2 0x28e6231878b120b 0x118c4824a3d911e 0x28f651e878894a3)) (q (w 0x1d02349c693023e 0x295e3ce879b16ba 0x392532c1770f19 0x15544444a718196) (w 0x252e349894b14eb 0x252c24784950f19 0xd444fb494b8f16 0x155400d803093ef))) (q (q (w 0x1d824d7c061135e 0x15da54bc75707ce 0x13d421f88fd126a 0x1d1c25d83e70e0e) (w 0x25c452b874f0e96 0x1c4435186d30d32 0x184259811f0fca 0x10d424e83a50f16)) (q (w 0x174423185550aba 0x123c3498a750a26 0x139225dc94b0966 0x1da43a5c4f50366) (w 0x1e3c3cb87930e9f 0x1aec2b08765126b 0x157453a89af0e1a 0x1a4c4a584bb0aaa)))) (q (q (q (w 0x1ffa4b8c061023e 0x15dc499822506fe 0x1b4c34c843f11fa 0x1c441f3870709ea) (w 0x1d543cb87930fca 0x1e243c78061023e 0x144c2e8846312e2 0x125c2ae836714ea)) (q (w 0x1a4c4a584bb0aaa 0x2112112c78b091e 0x16942e3837f86e6 0x207c27488788977) (w 0x13ae27585c68d27 0x198e21286630b4a 0x15940f780990011 0x2661e1819d06c6))) (q (q (w 0x208404c82eb0d25 0x2964159833b0462 0x1e1c2128435093a 0x4b42d285c710ca) (w 0x89425d89f70cc6 0x1d7a04cc2f7091e 0x1d0c3ac875710d2 0x1d9411880130e32)) (q (w 0xbac2ad833b033a 0xaac1dd83c30636 0x127452c8271103e 0x12ac20d8593084a) (w 0x2194231809909b2 0x27dc33185a503da 0xbdc24782250976 0x27dc3318a6500c2)))))) (q (q (q (q (q (w 0x123c11284bb05ee 0x2661b984968027 0x8942d285c70026 0x15542554013891e) (w 0x15742d284bb13ee 0x198e2ff879283df 0x171c009809903dd 0x4e24782250b4a)) (q (w 0x2663c483e70f25 0x1d543b480d716f9 0x24143c441ef80c2 0x220c3cc422590ea) (w 0x156c27e86f0891f 0x123c231877d0f0a 0x7be0f7872e89fb 0x1a4e470828f1329))) (q (q (w 0x155c26c855b044a 0x4c27e848f08c6 0x1c7407b8b58844b 0x1e1439e8753153a) (w 0x2c8c48444fd8efa 0x1e243c8873f0eaa 0x10d4112470780c2 0x1e4c3808790844b)) (q (w 0x1c06030848f0f32 0x6445998b390e3d 0x1e243c987910e0e 0x123c23188750f32) (w 0x1b7c396470780c2 0x1e9c3a887cb0ec6 0x1d5407b883c8dbf 0x1e243c987910e7e)))) (q (q (q (w 0x2ae4579471d8dbe 0x85c15c871d0636 0x10941b1828f0012 0x1d9440e81710e0e) (w 0x118c009877b0aca 0x1b6a383c225093e 0xe0c29684f507d6 0x1e4c3c8878f0e3e)) (q (w 0x6443cc87890f2e 0x1b6e030848f08c6 0x1c763a086f10e91 0x2424440845501ee) (w 0x1cb6030880d0ff2 0x1a4c39686db1039 0x123c24f870709b2 0x118c00982250ef6))) (q (q (w 0x4c3bd46db886a 0x1c7c572878e8e0f 0x1b4c3c487970f26 0x1cb603088750fca) (w 0x763fb801d0fe5 0x1cb60c88b330e5a 0x7be15c848f03dd 0x7cc29485910631)) (q (w 0x66438c8b330486 0x215422a80ef03de 0x118c484863b1102 0x158415c8171091e) (w 0x7be03083c1076a 0x212c39ec0ef11dd 0xae40f786930a4e 0x1d9424784630e5a))))) (q (q (q (q (w 0x18424f84a30ac2 0x157421a87070aaa 0x127c21a881d0db6 0x25d438e41ef8f16) (w 0x1843fc89091102 0x1c765c389748db7 0x1c4a396c7ef0e75 0x63c23d858f0e7a)) (q (w 0x1cee03084d906f6 0x207439d86db120d 0x1e2c2ad88750836 0x155c3bd855b003a) (w 0x127c0f784630026 0xe0c03583d28db7 0x1843c487910e3e 0x3bc22a86970d12))) (q (q (w 0x64423d858f0e26 0x1cee030837b031e 0x1cfc3aa8a790e39 0x5c439d86df8dbe) (w 0x1b6c3c5801d0bde 0x118c3bd855b0eca 0x155c26c881d0026 0x1b6e0f7849f0836)) (q (w 0x1c763a089750ead 0x1c7c1c183eb113d 0x18459987910f26 0x1cec402861a8e77) (w 0x20fc3c8886f0f26 0x1cf63cc83630f12 0x1cf210bc2170011 0xd8c3bd821710ea)))) (q (q (q (w 0x1cf62b28191084a 0x1d9439e82b90dbd 0x1b6c00984630aca 0x1b7e3c5849f02e2) (w 0x1dec38980ef064d 0x2e441b243278322 0xc9c3bd87130e7b 0x12ac2c785a90ad2)) (q (w 0x2ab400986df0f16 0x207436d849f03de 0x1554193c49f086a 0x1c940d9871a8db7) (w 0x1e3c4f687688dbf 0x2ccc3c480610e3e 0x743584743907e 0x1ac43a187988d63))) (q (q (w 0x1ac624f87650322 0x29e43c786510ed1 0x4ac38947439662 0x4c358877b0422) (w 0x163c2c685290ac2 0xf0436d84ab0b52 0x10944fe84a3103a 0x7bc193855d086a)) (q (w 0x14a0f7caad093e 0xe0c1a1408b8116 0xa2e1458a88864f 0x114a1a1c99b1415) (w 0xfa425f86a3106a 0x244224fc0610706 0xa2c18944a3901a 0xc9c38f428b862a))))))) (q (q (q (q (q (q (w 0x2f12193c7890f22 0x204c44c45a980c2 0x15402c82148d63 0x1d46030895c8db7) (w 0x2e8a0e5c1cb0fed 0x1d4e57989e5009a 0x171c0a1858f0625 0x1014283883114e6)) (q (w 0x25ea3bec4931442 0x6245a4816b10c6 0x118c3b2878d064e 0x10d43be88dd0ab6) (w 0x89438381ef021e 0x7bc383810f07f2 0x1e2415c89048fcb 0x1df446e855b08c6))) (q (q (w 0x10d40f782250e0e 0x43c44e42258fca 0x896112878a8efb 0x1a5e34b88b91411) (w 0x1d4a3f2c35b1441 0x1fbe0e588e10d6e 0x2412251ca690945 0x21d43c487f9891e)) (q (w 0x1dec2b284ed0fde 0x13b60f7801308c6 0xd0a045c10f0115 0xc4a1a1c99b1746) (w 0x268c3de47ef9076 0x16441b187ee8f7b 0x1fbe00981ef0ef6 0x1e643c8861b0f25)))) (q (q (q (w 0x118c3c4861b91ba 0x27340e182cc8fff 0xc6c3ff42cd851e 0x8940f787e50fde) (w 0x1ffe0e587528fdf 0x6a4501858f08f5 0xc4c18a88130412 0xd8c3bd837b1076)) (q (w 0x186a23dc77b0ffe 0x1f943c4847b0636 0x4c27687ef08c6 0x11ee3c5822503de) (w 0x1e24307880d0ff1 0x13643bd84630562 0x13b600981ef08f6 0x128c0c98085125d))) (q (q (w 0x43c0b744a38efa 0x1e340bd87328c1f 0x43c550461b901a 0x128c3c4861b0e67) (w 0x1c02158c4d90562 0x5040a181e311ee 0x118c15883430636 0x8943bd84250e5a)) (q (w 0xf0c1dd801303de 0x11ec21a84ed0936 0x1e2c112847b0ad2 0x244129899883c7) (w 0x62c0878a330c7e 0xac61ae83428123 0x132c1bb8acd0b8d 0x118c158831b0286))))) (q (q (q (q (w 0x184048880d1442 0x118c048880d142a 0x4c3bd87890ad2 0x7bc112847b03c6) (w 0x78e41f87988123 0x212c158c20d0011 0x10943a985690282 0x78c048437786ba)) (q (w 0x4c3bd8a2106ee 0x2460f7822508f6 0x22045c20d0115 0x22c0a1837790c6) (w 0x1bc2045c7330686 0x1e1c0458791101a 0x126c3c481e30786 0x4c3bd8091086a))) (q (q (w 0x15a423181ef044a 0xc62045c22508f6 0x2a3c3a981410562 0x22c2128569051e) (w 0x4c0f782250ef6 0x1584009c78b08f6 0x2462aa80128117 0x1cb438686bb1269)) (q (w 0x157443a876500c2 0x22e009808b0122 0xc6419685270b6d 0x1c6412140918626) (w 0x149c0a08af2844b 0x7bc21a86930122 0x1c1c045828f0026 0x4fc37c83128117)))) (q (q (q (w 0x1c1c51089890286 0x2460f780130116 0x2400d860f0e85 0x163429481f30422) (w 0x1d9446e84ab084a 0xf0404581ef0aaa 0x126c3838561076a 0x244451855d086a)) (q (w 0x158400e408b8026 0x4c2ae808b003b 0x286c43f40138e0e 0x1c32045c06107ce) (w 0x19745bf409180c2 0x1ac3a8413f80c2 0x6443c8871f0706 0x1cfc5c287908283))) (q (q (w 0x5043aa807903df 0x5c43b287890f16 0x156c43a88451062 0x132a0a0c01308c6) (w 0x1036206847b8322 0x1e240a088891471 0xfac55384528937 0x1841c184630f26)) (q (w 0x203447b81910e3e 0x50424d87910f16 0x28f40a0c7070f12 0x21fc4ee86a28937) (w 0x156c5e787930706 0x1e2c43a88f702e2 0x50424d87910f1a 0x17b20a0c70708c6)))))) (q (q (q (q (q (w 0x1c7c59983eb00d6 0x35c09f449b8f26 0x1034467872f0eaa 0x6cc27a849b1456) (w 0x1e3c3cb8793108a 0x15843b287891112 0x4c0a0855d0aaa 0x6cc24d413f8ed2)) (q (w 0x13d42658ab30ed2 0x5c43c787970f26 0x12343b28789027e 0x15842ae85551112) (w 0x158443a80130282 0x1924365413f8282 0x138c47e84d70a72 0x1aa412d87db0dae))) (q (q (w 0x13d443f89370d46 0xe942aa81b30f26 0x10d42b0849d0eca 0x4c2e8858308c6) (w 0x1e5c3c787890a26 0x13fc0b443a58f1a 0x60c397871f145a 0xe940b88a650302)) (q (w 0x1c1c39f87690f1a 0x4fe09f81410aba 0x50619a810f0a45 0x22a0c0ca510f11) (w 0x15540a0879314f2 0x12543c6878908c6 0x6042b087650026 0x12543c5888f0e0e)))) (q (q (q (w 0x1e42045c013027e 0x29c400486f1133a 0x29a40bd835d0056 0x125c04581710e12) (w 0x118c3c587890f1a 0x12544478707066a 0xd0a045c013027e 0x22c43a880d0e66)) (q (w 0x1c1c009813f066a 0x4fe03088ee8117 0x1ee439189410eb5 0x5063d487450f6e) (w 0x198c38a83270f15 0x5063c480b70282 0x60600984bb0115 0xccc0c1c1ed0351))) (q (q (w 0x60421a8a59065e 0x4c04585a50e0e 0x125c2d286a08303 0x22e009808b0302) (w 0x2794579835d1439 0x109447086b7108a 0xd0e1ad88448303 0x22c009818109b2)) (q (w 0x276c09541818e0e 0x1adc4f28af3009a 0xe96531842511c2 0x1364f2804d15e5) (w 0x7ac173819d0281 0x13bc0d489a703ce 0x1342ef832f0666 0x85c00482b90eca))))) (q (q (q (q (w 0x4c23185650396 0x12741e183bb051e 0x1c1c0c083a5086a 0x13400441418116) (w 0x15a44708a8f0d6e 0xe94147814109b2 0x506212808b0e0e 0x1d4c0c0c35d06ad)) (q (w 0x10d40a08499066a 0x50604580130e0e 0x1c1c0a0855d0039 0xb340d4401d8116) (w 0x24026832f0666 0x21920a0c4250396 0x50426c8b29139a 0x22c00e87070c82))) (q (q (w 0x10d4567401d8026 0x1840af408b803a 0x57e03081628283 0x12f20b1c0610981) (w 0x1840b0419d80c2 0x596030816482c3 0x11520e5c06108ad 0x184229421780c2)) (q (w 0xe9603084be859b 0xf3a1e1c06108b1 0x1841e843cf80c2 0xf3603083cc87a3) (w 0x224a1e9c06107a5 0x184476445380c2 0x115e03084a088ab 0x23e222cc06111d5)))) (q (q (q (w 0x1843f0449980c2 0x128e03086588943 0x18ea25dc0610fd1 0x18448444bd80c2) (w 0x13060308710897f 0x23ea26bc0610be5 0x18434e44ed80c2 0x13fe030891289df)) (q (w 0x25ca291c0611085 0x184414452780c2 0x163603087ec8a73 0x259a2dbc06112a5) (w 0x1843f845f380c2 0x186e03089be8c1f 0x1fd231dc06113e5 0x1842f8464980c2))) (q (q (w 0x194e03086528be3 0x1c0a32cc0610e15 0x184356465d80c2 0xd2e030834a8d27) (w 0x2d3234ec0611639 0x1845a946a180c2 0x1ab603088c68d53 0x2da235bc06111e5)) (q (w 0x1845b246cb80c2 0x90603082408daf 0x2df237cc06110a5 0x1845c6470180c2) (w 0x1c1e0308a0e8e07 0x10c2385c061174d 0x1842cd443180c2 0x12be03084ae8b37)))))))) (q (q (q (q (q (q (q (w 0x2aa386c0611785 0x1840d240ab80c2 0x92e030824a834b 0x2f1a018c0610061) (w 0x1841a7471180c2 0x1c560308b88869f 0x1302030c0610391 0x199404541c99716)) (q (w 0x1c8e0c5873e8e33 0x1e54396c41b1589 0x1dec1928b468e87 0x1d163cc87910e7e) (w 0x1d0c3ca85590025 0x2112009c7950842 0x16943a9c5c70a0e 0x1e543a180130f0f))) (q (q (w 0x2b142ac808a8fb7 0x1f9602a814a8fc3 0x110622084470cfd 0x194a15bc2b705e1) (w 0xb3a178c38303fa 0xba44854287850e 0x2a3c16889ad04ae 0x15d2223c005038a)) (q (w 0x1a8c36983a50762 0x1e41e847e987da 0xf8c23383a48fdb 0x143e1b9850e8fdf) (w 0x18323f8c0f502c1 0x46c57847f581a6 0x1ffe0878bd68ff3 0x594402c6350979)))) (q (q (q (w 0x20861de88cc82cb 0x17aa414c0811749 0x7f427f48358a56 0x13e02788cc907b) (w 0x192a41fc12508c1 0x47c0e746d18da2 0x73c5448318839f 0x2444a828d037a)) (q (w 0x1dec40682b9038a 0x71400480c5023e 0x1fe20e7c2b9101a 0xfac38f48439512) (w 0x20345bb82b890a7 0x1dec57e831090d3 0x1a5c4a64883823e 0x162c4bc83c28d2f))) (q (q (w 0x15843c884d10706 0x1e3c07781290f16 0x1e541678271149e 0x203415c811f0ef6) (w 0x14c12a82d09127 0xc16d8ae7046a 0x21a4406820d059e 0x95615c811f0ef6)) (q (w 0x9541be86911515 0x13443cc86e51172 0x21a419485610f22 0x293c3c7811f0ef6) (w 0x162c3ca880d0572 0x224c2b0879109a2 0xb3c1388a4f0f1e 0x2bd440682b90f2a))))) (q (q (q (q (w 0x956406811f0ef6 0x47c3bd81c50c09 0xb4412a880d0572 0x9565988849101a) (w 0x73e40681cf05a5 0x2a64302c5970f31 0x13d435388af0612 0xb543cb8bcd05ea)) (q (w 0x13442ad879304e2 0x15943c785610f22 0xae412a802f050a 0x20340e7828f0f2a) (w 0x292a17ac11f0ef6 0xfac1e88685115a 0x6a4130871f00d2 0x1e4417484470f26))) (q (q (w 0x158417a855b1092 0x1e541388b310eaa 0xa3400485650f1e 0x9540e7828f050a) (w 0x47c3bd82b9101a 0x73c14680090036 0x73e406811f0ef6 0xb6c23f84810681)) (q (w 0x1e3403684610e0a 0x1dec2f785650156 0x1c001880d023e 0xae4047804b008e) (w 0xbc3098797039e 0x143c4d8402f84aa 0x134434b878b08c2 0x15943c987910f1e)))) (q (q (q (w 0x2bc439f855b0ac2 0x23c3c4804b0eaa 0xba419487990f2a 0xae4106884b005e) (w 0x73c023880d04aa 0x95a017c11f0ef6 0xc6416d82c9148a 0x203409488430652)) (q (w 0xa4401786a70006 0x95415c81cf041a 0x1b2047c11f0ef6 0x159400380031096) (w 0x1dec0e7820d101a 0x23c15c8567023e 0xc147806c8523 0x73c4068565000e))) (q (q (w 0xae42b3811f0ef6 0xc6c4a442db811e 0xb6c44183110f32 0xa4407781170e7e) (w 0x21243c9808f0f16 0xbc3538b310ab6 0x1dec0e7820d04aa 0xae454982b9023e)) (q (w 0x1e342368722805f 0x1a0c1e7408f88d2 0x62c43b88cc839f 0x240b4804b0092) (w 0xbc08f877b10de 0x23c2358bb484ab 0x238a148c02f023e 0x2794167822d0566)))))) (q (q (q (q (q (w 0xae614787f71096 0xb42167c11f0ef6 0x159c43a82db82ce 0x1dec17ac7890082) (w 0x92a223c02f023e 0xfac20b86851102 0x1e2c077855b0f26 0xf240c8871f024a)) (q (w 0x21d42b08791088e 0x47c3bd804105b6 0x2bfc47b42db805e 0x18c1c18750888f) (w 0x70c1948799011e 0x25c16882cf00da 0x174c1e4899f08ba 0x6440aa8041112a))) (q (q (w 0x111c3c582db02de 0x1a0e017811f0ef6 0xca434182550f21 0xb44570806d0386) (w 0x267c22e8097059e 0x10444a85d30792 0xb6c0b7819102aa 0xbc08f877b088e)) (q (w 0x290c0d18a6c84ab 0x7a4230847f09e2 0x117404b804b04aa 0x174c0b782d10792) (w 0x5544cf8ae1112a 0xb6c0c8818b0082 0x47c3bd802f088e 0xb3e063809a84ab)))) (q (q (q (w 0x94c18c468382de 0x21d4017844705b6 0x5bc12a811f0ef6 0x1dec017844705b6) (w 0xb6c12a8683023e 0x47c3bd802f088e 0x21fc4f08a0884ab 0x1e445e7879309a2)) (q (w 0x15942b0855b0f1e 0x1dec017844702e2 0x1e342348875023e 0x5bc092878b04aa) (w 0x1dec0178795059e 0x1e4a167c799023e 0x15842ad879114fe 0x1dec017844702e2))) (q (q (w 0x1e2c12a878d023e 0x5bc39f80ef024a 0x159c04d87330f12 0x21cc16782931026) (w 0x47c3bd802f10ea 0x68c01689908137 0x12940cf8a4306a2 0x2a8c23084190286)) (q (w 0x117435f804b0092 0x5bc4c3899f0792 0x111c16881670ba6 0x47c3bd8041112a) (w 0x95404d802f02aa 0x11a42ae83268527 0xf24149878b00da 0x5bc2e9845d130e))))) (q (q (q (q (w 0xa3c3b282d102ce 0x1e6404d899f112a 0x5c402081550bde 0x47c3bd802f088e) (w 0x18204dc2550f1a 0xca40e181e50b9a 0x11744c383c90d7e 0xb440b3816f0ba6)) (q (w 0x5542f7899f112a 0x1dec01784470082 0x26c12a878d023e 0x26e01786830083) (w 0xe0c41b83e71515 0x9543c6816782e2 0x111c077804110ea 0x4943c5810f0e7e))) (q (q (w 0x47c3bd802f0136 0xbd402088751526 0x1dec01784470136 0x2b845e74041823e) (w 0xc4a04dc02f0082 0x5c42f7849f0522 0x1e4404d82550f1a 0x10457088751432)) (q (w 0x1dec22381890e3e 0x1c7a0f2c02f023e 0x1e3403180870c2a 0x28643c8809b04aa) (w 0x18743c581e50e7e 0xbc0208ae110ea 0xbc0b7811f0ef6 0x2b840b38874810f)))) (q (q (q (w 0x111c077809b0082 0x4943c5810f0e7e 0x47c3bd802f010e 0x21d454982550f1a) (w 0xbe017804115c2 0x10608380f71769 0x21e2f783eb12b1 0x26e1188235016d)) (q (w 0x14ea0b3c4d10f91 0xed41ce41e58d92 0xa46122876484ab 0xa4e346863502c1) (w 0x1c6456289290989 0x26cc167c5590aae 0x78c24780130b06 0x2cb40d4401391ba))) (q (q (w 0x198c3c641e38b8e 0xfec2f484c485b7 0xbd6009855905b6 0x2224009856313dd) (w 0x1e5432d8768864f 0xc9a1cec78f0f22 0x2eaa17ac2f50ab2 0xbb42e7432785de)) (q (w 0x5843aa42ed965a 0x15b428d444794d2 0x2d1c503445d89c2 0x1a64564448f8f5a) (w 0x129617a8788893f 0x79610081f903c9 0x31c0d482e9103d 0x223c00988790556))))))) (q (q (q (q (q (q (w 0x3bc31781608403 0x1714121456d84e2 0x17a617a85c48ba7 0x1dea223c5ef088d) (w 0x1864223883f0952 0x13442c286e90c6a 0x1e44077831b0b2a 0x15544f18ab50bc2)) (q (w 0x1e5420983bd1482 0xb6c17a86fb13d2 0x1e42209c88f0026 0xc6c2aa830503fa) (w 0xc12223c77b05b6 0x1e3a254c2270442 0x2acc26446158aae 0x65c26344c98322))) (q (q (w 0x2a4c3b2461d892a 0x161403c84d10c5f 0x1a5431a889b02c2 0x3dc2f782170d36) (w 0xdcc0b885c70b2a 0x1cfc3ca84cb0f1e 0x125400e837106b6 0xbd40098463108a)) (q (w 0x85e444844f05b6 0x1c7a341c55d0f21 0x13143c98ab3010e 0x21e07b82db042e) (w 0x21c2d684eb13dd 0x2232043c8890026 0x5c426283e10bde 0x21c39f81970e3e)))) (q (q (q (w 0x13ae16d8217098e 0x1041b889210bcd 0x21c39f88f509d6 0x4c2e88217098a) (w 0xf6a043c2db05ea 0x209416d84610832 0x21c3c585d10cc6 0x223438f42178026)) (q (w 0x1e2c2f784191566 0x131c0b884c507c2 0x17443318087104a 0x85c07782db0026) (w 0xecc1b88414810f 0x131c0c884c505ea 0x1d5416d801308fe 0x29743424217810e))) (q (q (w 0x12ac1e887690b2a 0xd8c1b887951792 0x13141f088890842 0x48c004883f0ef6) (w 0x171410b8a3108c2 0x131c0c882f50eca 0x1d5416d801308fe 0x271415343db810e)) (q (w 0x4c23f88890d3e 0x29bc37442a785b6 0x9ec2f385850636 0x1da448f859509a2) (w 0xaec1ab84ab0f22 0xf6c1b885610f1e 0x24153879506c6 0x20fc07781230ef6))))) (q (q (q (q (w 0x2b7c10b84611462 0x131c0c5818f0322 0xbd4009847f098a 0x21c3aa82db1112) (w 0x1a2420b8790842f 0xc0c1168669119a 0x22f42f3831b0676 0x1dec07e827b0026)) (q (w 0x62c39f83e10f16 0xdc41ab891f0f2a 0x131c0c88adf042e 0x131417a80870eaa) (w 0x296c34242a785b6 0xc0e2b087648577 0x105c1e887910b8a 0x7cc2e943db85ea))) (q (q (w 0x158446687650faa 0x29220ac2f50bde 0x171439d88ab003e 0xbd42f787650faa) (w 0x1c7c10b878b0f26 0x1594567401f8f22 0x9f413a8415003e 0x1a3415d88550c46)) (q (w 0xccc0d481d307b6 0x26dc2f085e70b2a 0xdc41ab891f054e 0x1cbc34f8adf0f2a) (w 0xf840b8818f0322 0xbd400984c5098e 0x21c3aa879305b6 0x1da444482170f16)))) (q (q (q (w 0xe0c268845c803f 0x1b0435d84150f22 0x1a34342868710aa 0xfac2e385dd07b6) (w 0x1e543c7871f06e6 0x211400e835b081a 0x1e4c16d82f50026 0x85c3c580870eaa)) (q (w 0x16741b241d39112 0x1400380c7018a 0xd5c48f892b0852 0x7c0c88adf06e2) (w 0x4c0e984c5098e 0x1d5416d888905ea 0x2c6200fc217010e 0x10a20e9c191081a))) (q (q (w 0xb6c246827d8b06 0x85c12a80070026 0x1e5212ac01f05ea 0xbd412a82a7803a) (w 0xd6c3c74217842e 0x2b7c1ea801e84ab 0x21c3aa81d305ea 0x4c16d8217098a)) (q (w 0x21e0c584c6803f 0x20c458c4217892a 0x2cb45b885ce8577 0x14446442db8026) (w 0x155400f43d5800e 0x165426888c487b7 0x14ac2ab85c70f1e 0x223c44387950f22)))))) (q (q (q (q (q (w 0x1036009853d06fa 0x1d9220ac5c7111d 0x156c3c787690dc6 0x20fc2ab891d0ef6) (w 0x16542d785dd0352 0x221c3ca840d082a 0x1e442a2852b111e 0x2282206c0130a7a)) (q (w 0x7c2a1840d0a0e 0x9ba206c013111e 0x138c29080bd007a 0x1af445c84470602) (w 0x7f437486e50c32 0x8643bd87650b0a 0xc6c199855b09a2 0x1e542ca87910352))) (q (q (w 0x26ac2aa88bd0bce 0x25bc42c841f0f1e 0x13cc28385090a02 0x104a05ec013111e) (w 0x16042ad87650bd2 0x179c2ab82310f1e 0x4c1a884870a8e 0x9be1b885808433)) (q (w 0x8644b785e70462 0x171a10cc88f0026 0x1b440b744138bbe 0x17343b282d5073a) (w 0x221c2ab85550ab6 0x2b7420ac013111e 0x86454184130bc6 0x1dec009888f110e)))) (q (q (q (w 0x1dec5418414883f 0x107c0d4891d052e 0x223c00982db110e 0xcec0888414888f) (w 0x247414b84470bce 0xb6c3bd841f0352 0x7c20680bd110e 0x226214bc013111e)) (q (w 0x15542ad88f11476 0x20fc0d4891d07aa 0xb6c44385e10432 0x4c206801f017a) (w 0x86614b8125111e 0xca416dc35d0011 0x23c42ef86b5123a 0x15542ad85c70b9a))) (q (q (w 0x49410c8859110e 0x4c20680bd052e 0x1dea05ec88f003e 0x156c2aa84151132) (w 0x2a0c2148007018e 0x4c4478887086a 0x23c420a877a8433 0x16b421480c7018a)) (q (w 0x221c2aa855b0bc2 0x7c10c8013111e 0x16b45674219817a 0xbd4009892b0bc2) (w 0x8642808507017a 0x1404045888f003e 0x7c17a82190a0e 0x219210cc0bd111e))))) (q (q (q (q (w 0x80644780130402 0x146c36186bb09c1 0x26dc100879509a2 0x6a43c784d9086a) (w 0x141c284850106ae 0x223c00f801309e6 0x2312100c7910706 0x1e541c184d107b2)) (q (w 0x1854009888f110e 0x150c29e87910402 0x4c10c852b0a8a 0x2f605e878b003e) (w 0x7cc1388a830631 0x13443bd86c50b16 0x155c2ad878f145e 0x2f42c181d3042e))) (q (q (w 0x1a5444d8013003e 0x118c3c88383059a 0x8063c5801f0aaa 0x804262857b0bc1) (w 0x806009801f017a 0x13b423184371589 0x1e3c3c8838309a2 0x8042ca85570aaa)) (q (w 0x80605e801f0f16 0x7c100847f160d 0x7a100c0bd0026 0x8043ca80bd0e5a) (w 0x85c23f801c842f 0x1e5405e801305ea 0x15540f740bd8402 0x17442f78463104a)))) (q (q (q (w 0x5c425980bd0eaa 0x4c00f888f0576 0x1e2c07b888c83df 0x4c15d81710bde) (w 0x13141f080bd0eaa 0x2b1420c888f003e 0x1c7c39f806903de 0x6640ca80bd0eaa)) (q (w 0x223c009801f0576 0x1d9403c81ee8403 0x2f43aa84950ab6 0x7be009801f111e) (w 0x85e19a857b0bcd 0xd1c318868907a1 0x1dec1f081710eaa 0x2f4208819b042e))) (q (q (w 0x8040f784c50576 0x806009801f111e 0x1a410084190f15 0x131456284110e3e) (w 0x223c05e875503de 0xa4c1e741ef803e 0x1d5403c88c28403 0x160210bc0bd003e)) (q (w 0x2cb42e34219941a 0x99c13481e28527 0x120c1ab85070432 0x7c0f7847f090e) (w 0x9ac10c41e38026 0x121c24183570a0e 0x78c009801f03de 0x26e41ce877a83c7))))))))) (q (q (q (q (q (q (q (q (w 0x19345f4864e84d7 0xa5e26882171022 0x1dec188856d0629 0x173416a826b052e) (w 0x104c11589e70b2a 0x1e3c26881e3034e 0x85c2f787650aae 0x2f42458a650eaa)) (q (w 0x221c2aa87910f2a 0xd5c283821904b2 0x7c0f784870906 0x7c2ad801308fe) (w 0x121c241835706e2 0xdf41e941e38026 0x1a240b080ef08c2 0x9ae37486e50c6a))) (q (q (w 0x60e009885d0305 0x155c3c784d10309 0x60a14bc01f0b0a 0x4c2f285cb0566) (w 0x1d5413582968307 0x16542f78217017a 0x78c0c185a50f2a 0x27220c1c1ef0026)) (q (w 0xcdc2f2426b8a8a 0x219c5d081a9165a 0x7c0c18a6504d6 0x78c00981ef017a) (w 0x60e00f81e3160e 0xe0c0af888b07a5 0x1e2c3b4879101ae 0x15542e682ef0e5e)))) (q (q (q (w 0x24740c182170bde 0x7c28480bd0eaa 0x2e8443341e383de 0x78c0f780bd003e) (w 0x4c0f181710576 0xaec00941e3803e 0x86214bc171003e 0x141c20782ed12fa)) (q (w 0x7bc00f8013092e 0x219c5328a6903c6 0x6a2166c0bd052e 0x2e040d442ed84d6) (w 0x299443382cd04d6 0x2f400f8013052e 0x255214bc1e303de 0x1e54295862d09a2))) (q (q (w 0x2d7c2f58383068e 0x26dc19b87910ef6 0x1e3c0d48b2d116e 0x7c009850104d6) (w 0xa5c0f1821703de 0x60c3c580bd0eaa 0xb3414982ec859b 0x78c0f7801f0026)) (q (w 0x1e2c07b873e8527 0x60c1498943059b 0x2f43aa8297042e 0xe0c0c242938bde) (w 0x60c3c5801f0526 0xbb62e381ee8527 0x125c16685a90309 0x17bc1768507059b))))) (q (q (q (q (w 0x85c0f7801f0026 0x1e2c05e8755052e 0xbb614984630306 0x85c00f85ef0599) (w 0x1e2c05e8755052e 0x4c14984630306 0xdc45468218859b 0x78c2d781a90bbe)) (q (w 0xbb400f82cd0a0e 0x1dec07781ef0026 0xf6c3c885a9020e 0xa4c23185ef052e) (w 0x1e2c05e8755042e 0x118c3a842938306 0xa4c10b8353158a 0x13f2166c383003e))) (q (q (w 0x1d5419985a9020e 0x13142f3826b0822 0x2f417a85ef108a 0x15141498297042e) (w 0xb34289801f0026 0x17842d68ac4859b 0xa4c166846305db 0x7c009854503de)) (q (w 0x2a1c59a8784859b 0x18c40cd82eb108e 0x99c11588850eca 0x8642ad8a3704b2) (w 0x141c2ab875f0e92 0x125442284050aaa 0x85c05e85ef091a 0x7bc3ed8583052e)))) (q (q (q (w 0xa4c16682bb034e 0x15141768013003e 0x7c0f782930026 0xa5e1598884842f) (w 0x2b142d685eb0352 0x15fc56381a8859b 0x2212166c4c5059a 0xd5a17ac1a916e2)) (q (w 0x124417a85dd1056 0xa4c10b82cd091a 0x4c00f81ef03c6 0x131414b86b8842f) (w 0x7bc2d787530b5e 0xa5e009801f0526 0x1db4543865b0efd 0x1d940cd82d505d6))) (q (q (w 0x156c4bf822b110a 0x155428382190f5a 0x2f424a88450986 0x1eac15d87db0b06) (w 0x78c14b81a90aae 0x4c00f81ef0526 0x15141768183042e 0x78c14982970352)) (q (w 0x1294009801f03de 0x7e09083288027 0x5b205ec06702c1 0x2363368009011a) (w 0x60e2c3889b0121 0x22d20f1c5590f11 0x17dc3d341ef88da 0x86652d84be842f)))))) (q (q (q (q (q (w 0x2d2149c1750961 0x135a042c0850042 0x20c436c429789b6 0xbb61c184ae859b) (w 0xbd602d8409016d 0xade2e382b70b99 0x243219bc8b909ad 0xcee29685f70e2e)) (q (w 0xe921cec18f1081 0x28ac42243d587ea 0xf9c0b143d996f2 0x69c2d78aaa87b7) (w 0x104e0ca82cc881b 0xc4214bc383052d 0x131a20ac3130dfa 0x24943c7441f8cca))) (q (q (w 0x3c0fc88a8888f 0x148c0b08305006e 0x12fc41c84c10c66 0xedc45f445d823e) (w 0x11fc2308419073e 0x17e423a87ea873f 0x121e2cb865888eb 0x1182252c40b0cc9)) (q (w 0x108446f44af88fe 0x1c6426244b186e6 0x136e017865c8987 0x13ae009802f097d) (w 0x12f219bc3370a41 0x9ec27f44ed9232 0x73e0e7857489fb 0x1c521dcc3b30771)))) (q (q (q (w 0x2afa27fc11f01ae 0xcd42e445018326 0x148608981488a13 0x2a0229ec335128d) (w 0xf9c25045438422 0x151e03c83d28943 0x1ada0c1c4d10305 0x2ccc112456587ce)) (q (w 0x19dc3da4225805e 0x124419985488adb 0x15ee1d988208a93 0x1302229c01308a5) (w 0x229a2bfc013005e 0x10a22c2c8590bbe 0x844027459d886e 0x16a61048238809f))) (q (q (w 0xd322d6c3931199 0x5c4263434d8026 0x1726542875a8b5f 0x299453481170fc9) (w 0x29dc3dc45cf82e2 0x20141a345d38e42 0x177e1f583d08bbb 0x5920f0c1e10af9)) (q (w 0x1e8a0b2c1551016 0x643fb4217842e 0x17a62af87888afb 0x1a3c48b86f50fe5) (w 0x1e3c0c187948bdf 0x2a1a0c1c0130f22 0x2aa42a78623834e 0x251433883188a9f))))) (q (q (q (q (w 0x11fc23084b700a2 0xba416846318252 0x5d438f464d8382 0x16aa327c73f0eaa) (w 0x1448a45ab86aa 0xd1623e83448cb7 0xf5223ec3491005 0x47c3f843d58bfe)) (q (w 0xf6e2ff83da8cc7 0x19aa055c5fd0155 0x17fc3f445fd88da 0x19ae0aa870c8cd3) (w 0xf5a0d2c02f0349 0x1433043d786a6 0x19b608f87148cc3 0x18208fc11f05e1))) (q (q (w 0x153c2a540618026 0x85e10b8bac85e3 0xd3a2a5c5f70b35 0x4840f4434f8bf6) (w 0x60e017818283d3 0x28a22a7c02f0e01 0xbc24d459b8026 0x13e4ce804e8937)) (q (w 0x2aa2fbc191169d 0x4c0d240ab8b72 0x17ee1a48650834b 0x2dca243c5f5090d) (w 0x17fc38845f585ca 0x153e009854e8bff 0x13a2cdc02f0b35 0x4a4165404f8a86)))) (q (q (q (w 0xffc1fb84c48597 0xffe1918a4887ef 0x8d611a823716cd 0x14e2328c72b0ec5) (w 0xecc1cd45398a5a 0xece319857e8737 0x4cc096804302a5 0x77e0ef8926825b)) (q (w 0x58233bc0470265 0xa7c1414687900a 0xa7e234854a8507 0x1a360b8814f14c9) (w 0x1e5c39784a10f25 0x12863c687890f1e 0x1e943dd85ff0f9d 0x2d7c11b892a8d1f))) (q (q (w 0x1c7c256877a8d23 0x1d54009878b0f12 0x4b40a644ad805e 0x5360c48960825b) (w 0x110c22582dd05bd 0x11144b285d885bb 0x15bc27242df887e 0x1e32221c47d0366)) (q (w 0xf9459e40e981d2 0x14820b1c19d02c6 0x216c275419d8196 0x8c411985e68897) (w 0x1d521bfc37f0a43 0x12fc39f87891646 0x1c03644bf8026 0x124623f84911706))))))) (q (q (q (q (q (q (w 0x118c24884bf0f21 0x124623f878b092a 0xadc03680c30e1d 0xd74017849104da) (w 0x21141b8835b06b2 0x8cc0d1895b06fe 0x148423f822b0462 0x30c2d985e28187)) (q (w 0x8cc1188521091a 0xd6400e42b7834e 0x148423f8845056e 0xdfe1c183ce856f) (w 0xad607582b501c9 0x7b2248c5031089 0x7f438344bf8b4a 0x15be02583c68a43))) (q (q (w 0x146a2ecc4bf0351 0x1e441c184d71172 0x217234ac0130f16 0x179c11786ef0b3a) (w 0xb6c2d146978666 0x26d42a486970252 0x8bc18a86ef0a8a 0x217433883330bce)) (q (w 0xccc2f3822f0622 0x1bbc246842885b7 0x11fc11783330853 0x196c2ce467185b6) (w 0x178c2b382db08fe 0x19c62b183330ce2 0x1504105804f1705 0xb6c23f83330a92)))) (q (q (q (w 0x10c06185a8809f 0x30c11c40438666 0x10c095881500ba 0x15a45888207062a) (w 0xccc2a481a70b62 0x13c16d847f092a 0x8bc21440438ce2 0xccc16d847f0086)) (q (w 0x25da021c2db0686 0x30c2468845080a 0xb6c0218ae30a8a 0x258c09540438666) (w 0x15f424a847f0c26 0x242f3895b15ea 0x1344f28425045e 0x10e199804315e6))) (q (q (w 0x1e4c38f8b3315f5 0x176210801c809f 0x30e1d383af0a35 0x4ae0ee81d709c5) (w 0xdb41b788010aed 0x219425f896a83bb 0x2ecc2e5422f96be 0x1cbc09e878c8473)) (q (w 0xb6e5098772827b 0x13121a1c1fd08f9 0xdbe3c6844f104a 0xfbc004890f00d9) (w 0x5bc22785830036 0xebe0038996874f 0x5f4351887f0715 0x6443ff87170f1a))))) (q (q (q (q (w 0xbc0098789012e 0x158c0b4817102de 0x6c1d383af0717 0x117c0b7844f0b06) (w 0xe2c3c743a782de 0x12412987650bf6 0x1da400d83a703e6 0x5bc031844f0026)) (q (w 0x78610581e0874f 0x270c127838b0c21 0x6c0248009112a 0x93e0b7844f074e) (w 0x1e2c1c1808f0ea1 0x2ccc580408f8f22 0x118c18d85570f26 0x1e64047883f03d2))) (q (q (w 0x5a40d18329039a 0x24025879100c6 0x21843b280930032 0x5bc0a389870e3e) (w 0x229c0308824839b 0x2b9c2e88859160a 0x50c4e38a430592 0x113c41f81e90632)) (q (w 0x12c00c81690572 0xca43cc406182de 0x184036808f0386 0x24049890f039a) (w 0x5a415c8019028e 0x20ba047c16f00c6 0x1b42ab879307d6 0x18c009878b0036)))) (q (q (q (w 0x24c1e4802f0f22 0x18c20a1c9870e3e 0x67c23f839f158a 0xccc57382e905ce) (w 0xbdc3cc88270832 0x1164224878c828f 0x290c3cb872f0316 0xbc0d182e905ce)) (q (w 0x19920e1c5d105aa 0x1e5c175819f0962 0x12c41f84630cba 0x1fe400d84190012) (w 0xc6c0a385d10386 0x261c1e481431546 0x270c16982d10126 0x5a40b7802f011e))) (q (q (w 0x2332047c2b90f2a 0x82c18a8237153e 0x150c435414395ce 0x51e16882d30386) (w 0x18ec0cf852b0a11 0xd5c1b8836f0966 0xe3c20c87931666 0x1cbc0a38799030a)) (q (w 0x50c17482e70f2e 0x144c15c879502d2 0x21843b282d105a6 0x5bc4e189870e3e) (w 0x6c2ae806c8287 0x270c04983c90286 0x2c120a1c2b902de 0x12c03688cd046e)))))) (q (q (q (q (q (w 0xb2404980090792 0x93c18c8315051a 0x6415c87950f16 0x23320a3c16f0286) (w 0x12c0308543046e 0x50c15c816f0092 0x78418c4061828e 0x1840048895051a)) (q (w 0x660b781430032 0x2a9444c828d07bd 0x23c024824f0f16 0x5bc15c87950032) (w 0x18632382048033 0x8ba047ca2b0cc9 0x285c0b441438d22 0x67e27a8bbe828f))) (q (q (w 0x236a0e1c10d1139 0x2b620e6c7931666 0xbc25e41e1800a 0xb8c5ce41e98026) (w 0x5c436e84ca840b 0x107a105ca650c9e 0x2dac59f422f9456 0x93e0fe881108fa)) (q (w 0x18f45b585fb09a9 0x96c12e86090342 0x93e0fe8b37049e 0xb8e1f5806b06fd) (w 0xb9e1f084c50ba5 0x1faa194c18b0215 0x2d421b7c5f908d2 0x1294265438b832e)))) (q (q (q (w 0x5d405e438f898e 0x11941f2867e817b 0x1fbc22084550b1a 0xf0a0bac4c1105a) (w 0xe7e26086990202 0x11d21d3c0130a45 0x4c26043af87ce 0x1c1a1efc6330787)) (q (w 0x10c311441f8026 0x1fd42204429840e 0x7140e380aa8883 0x71e00984d6838b) (w 0xf4220bc4170d12 0x21bc00c445980d2 0x117e07e873e8033 0xbfa23ecb331021))) (q (q (w 0xbc32442ff86fa 0x10862108794891b 0x196a252c5970675 0x6c004809706be) (w 0x50c24888868963 0x130600987168923 0x217a26ac4d11411 0x1b2a284c46508ce)) (q (w 0x9e4127452383fa 0x215445c827b04e6 0x93e25e84d70a46 0x1daa139c27b0431) (w 0x1cba26bc71b00d2 0x74495454181ae 0x15262c987948a87 0xa4a091c1230c7d))))) (q (q (q (q (w 0x27ec3ca42938026 0x109621287948aef 0x1e643c884a50f25 0x8bc00e8b788b27) (w 0x8be3ca801d969e 0x260209fc013027d 0x5c400e45a987c2 0x7653281730c9e)) (q (w 0x16c600980790d0d 0x23fa223c4470f25 0x8fc27645d380fe 0x4c1a484fd04f6) (w 0x1b7c0358b12847f 0x13b62c185b28693 0x1e522d9c5830b69 0x160c14c45918b22))) (q (q (w 0x16962d287948533 0x17022dac0130b7d 0x106c3ca45bf8026 0x163e2c787948837) (w 0x15c22bac0130ae9 0x4c2ed45718026 0x15ce00985728b83 0xe922ebc0130bad)) (q (w 0xa3c3ca43a58026 0x176e2c188de851f 0x1e5222ac01308a9 0x4c25145f99202) (w 0x18463fb87948947 0x1e52309c9390f29 0x160c45f45ab8b56 0x12ee00984ba8c47)))) (q (q (q (w 0x24225ec0130979 0x4c37840918026 0x18ee49f87948c63 0x26ea31ec01313f1) (w 0x160c29f463f8b06 0x191e00987fc8a7f 0x1632320c6410f29 0x160c4e9458d8026)) (q (w 0xdee1bd87948c93 0x26c232dc5831499 0x160c541465d8b06 0x16de00985b68ce3) (w 0x186a307c0130c1d 0x21e43ca461b8026 0x1a5e00987ea8d0f 0x1e5234dc58315c5))) (q (q (w 0x256c3ca469f95e6 0x1ad62c18a048d4f 0x196235cc5831605 0x2c543ca46598026) (w 0x1a4e00986928d7f 0x2332361c0131619 0x4c35446c58b06 0x1ab600986ac8d53)) (q (w 0x1e52364cb5f0f29 0x160c55b42898512 0x1b4600986d68d97 0x1be2120c0130481) (w 0x4c38146d78026 0x1b76009870a8db3 0x2f22218c0130861 0x160c0d246e38b06)))))))) (q (q (q (q (q (q (q (w 0xf5e1eb8794834b 0x1e52018c0130061 0x4c3364427884e 0x1b962c187cc8cdb) (w 0x1e52036c58300d9 0x4c2fd43ad875a 0x13602687948bf7 0x1e5224dc0130935)) (q (w 0x4c0f7428b8516 0x10ee2c1843a83df 0x17b2358c6b10f29 0x4c3f745ed8026) (w 0x1bbe42587948dd3 0x2b3a378c5831371 0x221c3ca46f98b06 0x1bf63c387948df7))) (q (q (w 0x117227ec01309f9 0x4c27f445d8026 0x73e00981ce89ff 0xcda0e4c0130391) (w 0x27943ca43378026 0xa5e00982968e03 0x592178c58305e1 0x17bc3ca41658026)) (q (w 0xfde1fb87948bdf 0x1e520c1c5830305 0x160c2bd42b98572 0x16b62c185ac8af7) (w 0x862381c583132d 0x15f43ca42198026 0x16762c1859c8afb 0x1e521ffc01307fd)))) (q (q (q (w 0x1a443ca4705922e 0x17662ec87948d23 0x20f202ec05d0f29 0x4c2ee47078026) (w 0x12fe25f87948bbb 0x7720b1c01302c5 0x4c29041dd8026 0x5d600981748a43)) (q (w 0x1e520f0c58303c1 0x160c54d41438286 0x8e611c87948e17 0x10a21cfc013073d) (w 0x12443ca44298b06 0x148e00985228923 0x9ca127c013049d 0x150c3ca40138026))) (q (q (w 0x7600e879484e7 0xa422a1cba90f29 0x23c5bc42918faa 0x1dec4968790811f) (w 0x92a2c1c78b0eaa 0x214413e470d8d32 0x1c5638683c28e23 0x1c660778717805e)) (q (w 0x1c6e09285610ace 0x3bc12547219542 0x1e3c071878a8e47 0x1cae0be8ac881c7) (w 0xbc236849f0785 0x1c863908008893f 0xfba396c41d0bb5 0x1c6c390816f04a6))))) (q (q (q (q (w 0x1aa418243ef90e6 0xc9607e846d064a 0x1aa63c483e90d2d 0x1daa38dc4631099) (w 0x13445a24721852e 0x1e7c3d08733838e 0x17f439f473b805e 0x1dca2fec7910f12)) (q (w 0x4cc0a747218e42 0x9ec0c140bf817e 0x2db23a9c7690267 0x2efc3b4477f92c2) (w 0x1c1a3c2c78f0f22 0x42c3bf478784f6 0xf0c34c89568eff 0x1e8e00d816c8f2b))) (q (q (w 0x5a219ec2310679 0x29ac263410d821a 0x1eee43e84588f73 0x17b23e6c1950f71) (w 0x6be12e84f9035e 0xfa42c082670e3d 0xfa6283869707c2 0x98c3b2806b0dad)) (q (w 0xfa43c6406b84b2 0x11fc42c81e304c7 0xfa6017854508c6 0xfa2207c40f13b1) (w 0x2164283840f01d2 0xfa6245847f0a8a 0x16542aa81330ef5 0xfa440b885d0aae)))) (q (q (q (w 0x1ab43c841338842 0x15543b2877b04f6 0x1a6c199831b0ab6 0x1442099c4210266) (w 0xfa624e89f70812 0x8d404d802b0a21 0x39a04dc2310346 0x4f456581710872)) (q (w 0x5c42a280e90136 0x68c0d382f30672 0x26e0b882bd0576 0x4f62f38559054d) (w 0x4cc04d85450d36 0x1554356848e8137 0x1dec139827b0dba 0x156c3b284bd0c32))) (q (q (w 0xbc09985450ab2 0x26c19983390636 0x9ce0b882ba846b 0x155c2f389f70115) (w 0x151409982350ab2 0x103e283840e8813 0x1514207849704d5 0x10e653e8764881f)) (q (w 0x952137c50704dd 0x125c0f1826f00d6 0x1514204840f0e3e 0x155c3a9406b8136) (w 0x1ac2f589cb0b2a 0x151435382bd0ef6 0x10242078a690e12 0x9cc0b8809b046a)))))) (q (q (q (q (q (w 0x151424a85e680d7 0xdc437c409b8672 0x78c2a28262846b 0x26c017806b092e) (w 0x1a6a04dc26b08c6 0x1b5a04dc09b0672 0x4cc09e426380ce 0x151419c809b027b)) (q (w 0x1e34354871e8137 0xbc251426b805e 0x9340f986f084df 0xccc26881e30f22) (w 0x15543c5877b0f22 0x71c45c81a7057a 0x9ce3c78133005e 0x15542f185950ea5))) (q (q (w 0x1e2c07e86dd0636 0x9cc0998545057a 0x1e2a07ec09b0e7e 0x155c07e427388be) (w 0x1694531823881fb 0x26c09982728473 0x1d9429081848673 0xfa20c2c3390ab6)) (q (w 0x179c38f843504ce 0x1e340be86a90666 0x15642a281a30ef6 0xbc04d806b0266) (w 0xccc11c406b830a 0x151415e806b0d4e 0x1a8c1d2406b81fa 0x8e637e86908347)))) (q (q (q (w 0x16fc27982b70b01 0x178c2ca80910fba 0xbc0c2877b0666 0x1ac2a28613080a) (w 0xf7c05e418581fa 0x9b438f875501ee 0x1cfc0c288cf07b2 0x1d9404d81330f16)) (q (w 0x8e430984050ab6 0x1514017806b01fa 0x3f403582390f2e 0x1ac18d813c80d7) (w 0xb02035c0fd0a8a 0x2da04dc2c30372 0x59205ec26700b2 0x97412240fd847e))) (q (q (w 0x56c5ab8609035a 0xcac11182428267 0x161a09ec2fd054a 0x1ab40fa84d31656) (w 0x1acc337813d0602 0x3fc0d981b10c16 0x128c163810302b2 0x197c42a827b01fa)) (q (w 0x24444d84bd0c32 0x297c530858681fb 0x4cc35982a50552 0x13f40fa81fb0c16) (w 0x3640ab87070dba 0x197c44d80fd01b6 0x9ec25e809110aa 0xf3c28b868281fb))))) (q (q (q (q (w 0x1b4c34582430aea 0x12f426083c310aa 0x1d942b58b33005e 0x2403e871f07d6) (w 0x18c04988610036 0x4cc36b878e8267 0x1f459980190ed2 0x21843b2801b0012)) (q (w 0x502099c0630ad6 0x164c3cb413d805e 0x55e37087988283 0x1cca0acc3ef0ec9) (w 0xf84266415b8a5a 0x6164b0800882cb 0x98a0dcc1e10061 0x27c453441f584be))) (q (q (w 0x88e018878c83f7 0x219a11cc02f08a5 0x1f9211fc1710996 0x55c3bd41938326) (w 0x1dec29c879882af 0x1cfc3c687910f26 0x236c3558b2684c7 0x76e0ed829484cf)) (q (w 0xa9a133c3f504cd 0x16840a7426d84fa 0x1224136405780ae 0xd2451f42b786aa) (w 0x2d82161c241097a 0x3e43568601063a 0x6c43c3827b01f6 0x118c0a141b1835a)))) (q (q (q (w 0xb9457b82d08603 0x120c2d1432b834e 0xd26345857e8673 0xcae195864d0351) (w 0x5821efc495098d 0x3ca1f4c06f020a 0x4044c240f381a6 0xbc10983368813)) (q (w 0x2acc262440f8a26 0x1d540838714886b 0x144c22783c9005e 0x6260c4877e88a7) (w 0x148222fc14d16d9 0x1cfc13985b70e36 0x17141e94483889e 0x14ac241845f0913))) (q (q (w 0xbc2bf82970d16 0x8ec229870f0792 0x50a22fc38303fa 0x624244448f854e) (w 0x1e642fe857f0d16 0x7f428983c908be 0x17f222fc4530706 0x171422985130312)) (q (w 0x1da40fe85fb0792 0x114a244c78f08be 0x17ec1e485c50312 0x7f43c7845f0ed2) (w 0x14ac24487990906 0x7f41c1802f052e 0x1e641c1848288a7 0xf2428981fd0bfa))))))) (q (q (q (w 0x230438686c688bf 0x113c139845f0a56 0x184222fc3c90a26 0xcc441d81a90382) (w 0x2ac20e0c69f065a 0x20c0b7426184c2 0x120e20c8ab28107 0x1d52244c44908a9)) (q (w 0x5e6397871f02f2 0x1e643c88597053d 0x180214fc7970f16 0x188a038c07700e2) (w 0xccc18a40778a4a 0x9c42ca8548893b 0x12f65ab85088947 0x115431983e507d2))) (q (w 0xf0e01783c30b1a 0xf9601784b5082d 0x39a1a4c3490fd9 0x32c0ca8a7103d6) (w 0x12d611d864a83d7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(9,522480782854807607),(10,126455515504777),(12,102816619421830),(14,86871888511009),(15,9334894775043940933771),(19,905311496300560519),(23,63),(24,9150666050926625734753),(32,851248505401106459),(33,1139534413333717165),(34,6494024117452704669832),(38,846779546564911218),(39,111230030490288337657126959),(43,507612241893141447603477659787),(46,14832746610),(48,14905446625006609326090),(53,139104395567159),(54,8486484171884657164403),(56,1751943688910684175),(59,626472621396740794924316057715),(65,87421510361223),(66,62870636662092568835793031),(67,123709823377565),(69,1035949424961503432),(70,113810192195730),(71,123709756219537),(72,3440702),(73,87420973473870),(74,100616522227758),(76,131955220553809),(77,6288274916705013683695291581448232),(83,71334740848004539675189385),(85,1035928528602734689),(88,4219177001118470015299023543566472),(94,72845455256526777952116872),(95,4462669911486872350414054800588938),(97,1630361895557537869),(100,10183021592041931055122),(104,7822140148965404983432),(110,109412029908202684592807978),(113,109416273159295822887477290),(116,123155772473377),(120,1841989291971141638),(121,1841989291702673418),(126,20605366691563805377771256765623820316),(132,138548934877277),(133,87971601817747),(134,87971601817739),(138,120407060603014),(143,264946674421302480245042307086),(145,986384536400289931),(149,1612345298024603689),(150,4462669911486872350414054800654482),(151,1695790),(153,842260551291756657),(158,1288047087694594070),(159,50583642292250),(160,76171477301774759091486780),(161,139104932823154),(163,720663362090909830),(166,87421711687815),(171,138550948626493),(172,12550660142),(173,37783175123059703584112682),(175,10551816850933027094542),(176,10551816850933027127310),(177,123323420671523352985853984),(178,123709823385681),(179,9150638968851158327395),(185,86871888822305),(186,123314012678913476434067481),(187,86871888371745),(188,86871620321313),(189,86871619936289),(190,119857237205085),(192,14228750471),(193,1053968764427460658),(194,720663361352769674),(196,10671595665),(201,66496713050082214595928203),(206,56826413324833400894414988),(207,886401642377635721902182293551),(208,222104838832168),(209,1855536378965262368),(210,128658296430630),(215,34155954793714516557635598),(216,34760565182894980355907613),(220,614090803521065538154591576161),(221,30829600828698431366184966),(224,6899906535768206827634),(225,87421711753355),(226,824254950284402785),(227,3473470),(228,3357586662186302021646),(229,1558296054712582170),(230,111230030490288337657135151),(231,34156139261164601313984526),(232,127551738388595),(233,139103321710737),(237,9335043395481851289746),(238,279801350429790208583092281358),(239,12282372265),(240,837770147750010995),(241,1974350),(242,2515296122368783587787465577086982),(244,432),(245,1013402835428253843),(246,16712106153),(247,68725584125981),(250,4169428061659701960721),(253,67707483562114764608946209),(256,198094285300995596590237564942),(258,6752323570481717518472),(261,10604478497),(265,128658296430691),(267,940910601039015841510602686524),(268,63779392438322),(273,9150666050929377599622),(274,91282754745888277596069930),(276,128452353101016640017219596),(279,1013397887357427826),(282,8486484175187420495987),(284,17594266599438),(287,114359813734433),(288,279249568330498086),(293,1558374128562061338),(294,13355924648408021327914),(295,309519165923631669388991914015),(298,1646694),(304,6457139642003507781767),(305,623994323983093671377293148192),(307,309519165923789312967666040849),(309,1008919575893082144),(310,995415378645074066),(311,30790016974870),(313,119857236893723),(318,119860995702899),(321,34456525938062699905761286),(323,101167352160403),(324,1121520564311597170),(325,6936818041063652671602),(327,102816619585650),(328,91280319496422626523660302),(329,2914864803867382726673),(331,3984978655114472964138),(332,819754100241612915),(333,1035951624118976646),(335,623996741834705840002330009662),(337,112443752373287390525800532),(339,121510666289266),(343,123705729720462),(344,842269349062525062),(346,99516540985480),(347,995408781105143954),(348,102816619380850),(349,139104395993248),(353,569514684466248475120794722346),(357,986391134678147211),(358,132506251952285),(359,136905372737736),(363,1842038771873669164),(364,11437526291494759424041),(365,8634112154473641828406),(366,4464512927989814886425),(367,517249969361719402061986086023539039084584),(368,114852565058373787260248124),(369,100949475383917387656323089),(371,1080984870673580113),(374,100949253977952506867752974),(376,72544293987523164351414387),(378,72845344589573134576918664),(383,916185044347752594079337635867),(384,139104931954781),(385,1925166),(386,1414163272302936090),(387,1414162721943142426),(399,11585118260682304167978),(402,940939013525403961419945697309),(403,136901614207129),(404,123705729720467),(405,1121499123834781831),(411,481939041164967978),(412,626472924366164547869290889416),(413,4612208498113751007292),(414,1135011022429913265),(415,10671571079),(417,91277847448039477437923375),(418,1013430326440222859),(419,10551947470165694996494),(420,43985767096351),(421,10551803352778528759833),(422,355810211233259542),(423,4464621029225822404656),(439,4612122917624391122976),(443,842261101919944838),(445,1121520564580032626),(447,12322906976431257542670),(448,13355929156954645700650),(450,1558304301049438219),(451,8276050094276237460502235176337418),(452,1139531116476752026),(453,15100780689),(454,102261762416683),(455,132506252435616),(461,1053962173599563979),(462,1139534414675697817),(463,409868252181946387),(464,981886983818403978),(465,4237642543515028428393852329292736487647207468),(466,1585320401323032608),(467,279240771163602966),(470,9334894775044410531954),(471,37783101264010418793480221),(473,287),(476,7564079388915934544008),(481,240187873930742777726315520023),(486,183623811194954),(487,1504246261309063182),(488,183623811194894),(489,183623744045070),(490,12987016787981905428497),(491,1121528264047370354),(492,139103321661585),(493,12987016787981637378080),(494,117108727029896),(495,139103321718941),(498,3948040132071097311311),(500,86441553765685858700353547),(503,12550791327),(507,9335106467319661584498),(508,10671570977),(509,123709286916303),(511,14020088509751536082989),(514,132506252378321),(516,123616022718818663056662538),(518,9335174029561348718773),(519,1035891143395065898),(521,132506251927705),(522,8633923006042299809964),(523,481935193277063230),(525,1745010),(527,32989308600346),(528,1794162),(530,1204338),(531,14698045554),(532,9335065914029274144883),(536,2515318406800869481697668424515616),(537,203426093752370),(538,123709823811729),(540,87971601637422),(541,76171514195260714602004595),(542,1612355194636263462),(544,240187269024894923367306575878),(545,886456346197141257284353384490),(547,1612420623430000738),(549,381),(550,4427619444241717592088),(553,8485984209099603533871),(554,436899747295903776),(555,12987016787981636993041),(556,1504246261308710929),(558,2170366398229017461856369264246802),(559,5755866086190589894703),(570,4612122911575868964893),(573,123709018071185),(574,91282754466637057448337422),(577,123709756678289),(579,4612231017211466842174),(580,4464548965583262318617),(582,544999334170386520),(583,1139547609553813618),(584,1139547610426384498),(587,139103053611165),(588,10551803340134145040406),(589,8855085730906832756774),(590,1139513521673158810),(591,4612167953620597448730),(592,614090803521236687583271387168),(593,124252666609715),(594,37783396492999086156791868),(595,4612208489316584243260),(596,1414190210337841178),(597,1121530463741853896),(598,8043708259925788590112),(599,1139534415481356442),(600,6899906537966357569674),(602,1035928531555631151),(603,990912328303599755),(605,544999332492329016),(606,240188478504301524285701414922),(607,139104932405362),(608,3383358),(609,1035951623313670344),(612,1013430876665798801),(618,896306371617738378730550288463),(619,7600878292668978028559),(621,563016481593065532),(627,13208620921142909927527),(629,416),(630,1117027411990839411),(631,100957481266341228285911116),(635,13577312604388663763017),(637,36573880323514957748928556),(639,3357573164031870754841),(640,905309847033118865),(642,1121530463137374361),(647,131957033582760),(656,481918149437284378),(657,37782879731931553494065183),(659,1558314196654317597),(670,1139513522008613021),(671,76473708734155476956676211),(672,83566574952471),(673,136901345615986),(675,1504245711217483807),(676,134155586650226),(677,4612208498113751253054),(679,927837191353401366),(681,1135039063399309484),(690,37783101309056311812931632),(694,8634112177563386011744),(695,71334740861516985543000203),(696,1657386792527921232),(697,1657386792527921200),(698,1657386792527724592),(699,842266599142613106),(701,1058460825155879027),(702,842273745229897842),(703,428),(705,94909310897861870236352559),(706,9335174019114981630121),(710,436897547735777312),(711,16443138162),(712,15235178610),(717,1116992773346967574),(718,134704805331059),(721,76473745650166570851860680),(722,139104933027954),(723,13892731018),(724,113652604788732243011837993),(725,9335133493865563725938),(726,8707921661414691922035),(727,15101296673),(728,2914864812663677116442),(729,1135041810500321395),(730,1693419988130267224),(735,1693419988130267192),(736,1711436585126035516),(737,1925232),(738,113259361722383),(740,9298167939323516395550),(743,67707963308071667656384545),(745,61057211016662830317445259),(746,990912328102027403),(747,1711436585663037500),(748,1139547607003398258),(749,1135044010866016371),(750,3357586677029776121870),(751,1504264403250454542),(756,1925198),(759,102816619053134),(760,10551785325185745502233),(761,4612194984016132833342),(762,139104932520117),(763,123708950962321),(764,8670811988389457387634),(765,463901001343385614),(767,4169401058206027333664),(768,213856219643910),(769,37783101309053563100954672),(770,138546586230899),(771,1139513522008596634),(772,213308745809960),(773,222652312666118),(774,224851335921670),(775,517972787932413990),(778,1974374),(779,37783101309046414865981457),(780,3547451),(781,63779392733246),(782,139103321694353),(784,3514641),(785,9335169523761758765171),(787,15101198369),(789,3383583),(791,868398),(792,481935743771074622),(793,3514655),(794,3547423),(795,2103172047373022330904),(796,220455571390504),(797,124259109585010),(798,7707625170669437038695704552898632),(799,1135044009322422387),(800,9335174021861613166706),(801,3350823),(802,3186987),(803,3383355),(804,76171514195260713998024819),(805,1035928531555958918),(807,86871888756769),(808,9297870661063897899023),(809,198094285300995605387404460046),(810,3099395317538511470598),(812,563013732344234046),(813,6899902034917157068915),(814,1135044010866090099),(815,3547447),(816,8486326528306452881555),(817,10551803340134145040398),(818,123709890977992),(819,1859759),(820,15200626076826045120544),(821,708167596529302768272017711126),(822,409860003831472150),(824,14832328819),(825,37480131907821365445066780),(826,1135043461982617789),(827,8043618172539877081231),(828,3318109),(829,1824026575072108616),(830,6369256027706776000641441565368346),(831,224306009833544),(833,1892458),(835,1139547610090455154),(836,3481935),(837,3514703),(838,67707963312575267686416417),(839,614090803299794646622169186336),(840,1139547609687761010),(841,32989308665882),(842,8634058070595042140222),(843,436899746759032864),(844,3514715),(846,4464548965584470523936),(847,846779546565165170),(848,4612194984015730008106),(850,15348200029416728420384),(851,1139547610761625714),(854,481918149437308975),(855,119853948723275),(856,70729060313450380912541810),(858,626472622134709627167352127603),(859,4612194984014522073136),(860,626472622134709627167352168563),(861,3449191),(862,3481959),(863,1139547610493157490),(864,3416427),(865,409871001766576142),(866,1062978718233084019),(868,1139547609687883890),(869,623997044287575753677247668339),(871,37480832969660159670714408),(872,3579078221850168524829),(874,1666400589724934194),(875,463901001410535438),(876,3579078220201102409754),(877,8633859946850014077069),(878,517946946456313882),(879,8486322008206566809616),(881,1035930181158944883),(882,102266863665267),(883,1053957225595887754),(884,12986944727088460570656),(887,842273747041992818),(888,6936818044912748806259),(890,1892430),(891,203426093752418),(892,8486484175187219120243),(893,139104932921458),(896,846779546565034098),(897,6899902032168378056819),(898,102816619225202),(899,481917599077490714),(901,100067639189619),(903,126456119541907),(904,72543851193608898044100723),(905,9298001285247925452954),(907,128657491869722),(908,128657491869851),(910,104579684166878303368208462),(912,579418204780369403677260562474),(913,1558374128562061467),(917,856720399398518237010145697818),(918,1135044010865483891),(921,4243237584543737692202),(922,136351656902713),(923,9298240005716868702286),(925,70730646877534465519370282),(926,69521278336108799915688091),(929,132506252443762),(930,94909975052706117683920943),(933,13208413754460270420015),(934,856730678146176996341057290266),(935,13208688478436258013231),(936,414381198799355918),(937,8634112154473709068347),(951,8486511180284925698087),(958,102815008792729),(962,108207494967663784778072111),(963,4243233054552609906714),(970,414381198799257626),(977,10738720903),(988,123708950970525),(989,1860030631870980113),(990,9298240005718076661856),(998,123708950945945),(1000,8458388799046729633446774136340506),(1003,1504264404458922058),(1004,720663361889640587),(1007,76171182126839191989092411),(1008,8892366595151988687048),(1009,13872496542763753201752),(1011,196828218581090),(1020,8080516178031825715357),(1021,116562259992721),(1027,123705729720466),(1028,1892398),(1031,12322934001327489499150),(1032,11142315338119512449038),(1036,14020088512500382261301),(1037,69520097640890996618215539),(1038,9298172442926768193692),(1041,88521223381088),(1042,121504357154906),(1044,62871780292669494613074056),(1046,3514721),(1049,3449143),(1050,1139544860908814445),(1052,3416379),(1058,139103322218696),(1059,3481903),(1063,120407194820742),(1065,79172421165135),(1066,3547439),(1067,127005875388591),(1068,139103053766856),(1069,3416445),(1071,213310893555784),(1072,96217938935951),(1073,102815075917971),(1075,123155906756641),(1078,14228775116),(1079,102815008776326),(1080,37783101309053563839307835),(1085,120407261962387),(1086,3383631),(1087,12987016787981905813536),(1088,3416411),(1096,8855364996965891448886),(1099,1135030266030686301),(1100,8633918497494601515146),(1101,3449203),(1102,87421711761561),(1104,14698512584),(1106,8855491084563197567006),(1109,32340684347767820887670790),(1110,3416435),(1112,91277847263391892178780174),(1113,111225640025575111036100625),(1116,3481963),(1117,1013397337668722827),(1121,1974318),(1125,7674566194725924208775),(1128,14832730312),(1129,113810125045895),(1130,14697971846),(1131,14832771276),(1132,132498332278827),(1138,1013412731167121555),(1139,1139544861244612796),(1140,1504289697051574351),(1144,128655411232915),(1150,13577312604388730871887),(1153,12987052816778052313120),(1159,113810125045899),(1165,136904768413865),(1167,15906644173),(1169,1121528264047370440),(1170,1612355194636263522),(1176,1080992019110232231),(1177,12765561280205473407007),(1181,842260551761551505),(1182,86441110967250403264249873),(1184,279806791001833873330267201553),(1186,9335151511563212128460),(1191,1013430326641533073),(1192,981886983818403975),(1199,200666509836360),(1200,87971601719431),(1201,123705729687694),(1204,111225787599529900205940815),(1206,136905573933257),(1217,114852565094406983399596124),(1221,61147003124512628533347499552801423432),(1222,1630361895557636173),(1223,1058466873409495179),(1225,76473192009122789901680778),(1232,13577366650333038387277),(1234,120960977158219),(1236,121510733349021),(1246,17531343052985563827470346),(1248,896306371543924372040243961903),(1255,136904701305001),(1256,824251651280019601),(1258,139100905865373),(1259,842273747645841542),(1263,123709756276893),(1269,986376289995858059),(1271,1139547611030405333),(1274,14020088512500852293692),(1279,203421664567394),(1280,83571004678233),(1281,136904701190297),(1288,460569614185615187195867635847),(1295,1842004685268148230),(1296,123709890822301),(1297,13429788193594314203180),(1298,102816485294234),(1299,1139531114798727325),(1302,87421443252359),(1306,94905289007702009469853725),(1307,86441553689108172293513230),(1315,136901480038553),(1317,1666395091227172914),(1321,87971601727633),(1322,15503884492),(1327,11437499272096421175334),(1330,123155906789409),(1331,136355549880550),(1332,123155906691105),(1336,720662262310920328),(1340,113260301246479),(1341,17531121683048928624328710),(1342,96218006151303),(1351,100617260753031),(1352,94018915745931),(1354,1099002566443196530),(1355,8855364983771751915550),(1360,96217939001479),(1364,1080994218401956011),(1365,9335151511563211866284),(1366,1135028616763613340),(1367,96217066512527),(1369,123709286916241),(1373,23575750664013640577925126),(1374,13577348635934797389872),(1376,1139547610761617589),(1377,231454915969074),(1378,132506252443860),(1381,132505379938449),(1384,13355929156955920621615),(1386,139104060145757),(1387,8043694749126906568850),(1389,13208386729564038815782),(1395,842273747646120104),(1397,13872496542763753201720),(1398,6715403041492127555638),(1399,990912328102273181),(1412,11437499272096421175318),(1413,1139513522210095258),(1416,846779546028318867),(1419,8265123242997524987979),(1421,8633913996085943459883),(1433,131951059410991),(1435,109412398870107956040917039),(1438,1837537373954220104),(1445,1751932692720738310),(1448,123705796829329),(1451,1751930493697449994),(1454,1558298803491528733),(1461,1823983689688825871),(1463,72845418363038630533013646),(1467,101167352111273),(1469,9298140851200600817696),(1472,139104932503705),(1479,76472675437228434505547921),(1482,66498483964537087903039633),(1483,321263112565330333312722423503567937839244),(1485,66196547657538609962229900),(1496,9298212975316300472413),(1502,98967926169768),(1504,2535566147130843135409465820684302),(1513,86441553689107622403383310),(1514,111225787635561995961163824),(1516,9298212923639857995875),(1517,8043618173639657226386),(1519,15975362285431414972430),(1520,15503343754),(1522,94907281256061970101428255),(1525,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134e1f08259016d 0x130227ec4d10f8d 0xbc22a44c1805e 0x42e0b8810a88ab) (w 0x7ac01683790995 0xbc1d3402d94e2 0x916017824483d7 0x91a121c02f0485)) (q (w 0xbc0af4247805e 0x586017816082bf 0xb02162c02f0589 0xbc16342c1805e) (w 0xde601784ba858f 0x71a048c02f0121 0xbc31841c7805e 0x12ee017893c874f))) (q (q (w 0x1632283c02f146d 0xbc2f94509805e 0x1496017860e8a23 0x1a5a29cc02f0c35) (w 0xbc3294545805e 0x163601786588ab7 0x1a722c9c02f0d85 0xbc35b45a1805e)) (q (w 0x90601782408b6f 0x1b62253c02f094d 0xbc4a045e3805e 0x10c601784308bd7) (w 0x17fa2a5c02f0a95 0xbc1a745ed805e 0x17ce0178b7a869f 0xa4a09fc02f027d)))) (q (q (q (w 0xbc2434293805e 0x72601781c8890f 0xcda19dc02f0675 0xbc14b4337805e) (w 0x11d60178474852f 0x2f02100c02f0401 0xbc10c45fd805e 0x17fe017868e8433)) (q (w 0x1772307c02f0d29 0xbc5e945dd805e 0x5d601781748c23 0xeba1cfc02f073d) (w 0xbc12743af805e 0x15960178564849f 0x4a2d8c02f0b61 0xbc20b4013805e))) (q (q (w 0xa460178290882f 0xb0a252c02f0949 0xbc0d742c3805e 0x56e017815a835f) (w 0x1e521b7c02f06dd 0xbc3994613805e 0x18c601788b08c37 0x502326c02f0e41)) (q (w 0xbc04d4141805e 0x3f601780fc8137 0x12221f4c02f07d1 0xbc14f4489805e) (w 0x7060e086ee805f 0x1e3a14fc3ef1421 0x1e440fe815b0ac6 0x1d943c9877b0f32))))) (q (q (q (q (w 0x157c2ac84210ace 0x1c001881a87df 0x88a329c5630842 0x158c00183590876) (w 0x19661ac86648447 0x118432c85590445 0x10841f78129072e 0x4a420c83888447)) (q (w 0x88e2b386530446 0xe263bd86dd0ed1 0x1e440e8854b0f25 0x10ec53384630f32) (w 0xe5c230856310b2 0x10841ac855f0ab2 0x68e31581a283a3 0x1d6c39c84750ec5))) (q (q (w 0xfbe33885e6872f 0xc143bc852b0636 0x2c6c33e876715a2 0x46407782db0ee6) (w 0x13ac36081e90c32 0x157c11181d10252 0x149208cc5670eca 0x1e443c387830366)) (q (w 0x1d9407784210232 0x744094855f0ace 0x13cc27341198ac6 0x29ea0e8c5cd05a2) (w 0xe0c126851b0442 0x2b6c35e81c68447 0x1b4c26f8572849b 0xe3a182c4c10482)))) (q (q (q (w 0x12fc287438f831e 0xe343c844758df6 0x51e53e8146871b 0x22177c2ef01d9) (w 0x5c4059808500aa 0x29a4557817702f6 0x12cc5348acb0966 0x11a40d18346810b)) (q (w 0xfa448184bc82ef 0x7aa0bdc633105a 0x5d407982390812 0x5d62bf863307d2) (w 0xf8c1e783a90a89 0x182a0d1c57f0d16 0x1d41e940d381a6 0x1e2c083877a868f))) (q (q (w 0xf3622883cc8753 0x217a1e7c469090d 0xfa45ab83c3087e 0xad21e1c57f0c66) (w 0x136c3cb43d38042 0x21613280848813 0x2882132c7d90011 0xf7406844bd86e2)) (q (w 0x1e045ef81e881a3 0xefc05643dd8f6e 0x5c43d140b5816a 0x136e15384c6897f) (w 0x5fe38f817f0e7d 0x2ba0c0c05b0301 0x5c446544df8036 0x13341ae8a2089cf)))))) (q (q (q (q (q (w 0x12fc0b884e714d2 0x288401184de89cf 0x139c4338179099a 0x8fa011c4bf02e2) (w 0x514013423f897e 0x602013c4cd1442 0x29a401080e5019e 0x5c4011823f004e)) (q (w 0x840684023897e 0x5c401181730c9e 0x5e2011c4bf000a 0x219c013c1730716) (w 0x9e25f8026828b 0xfec263848104d9 0x3940118005019e 0x34400b8171004e))) (q (q (w 0x5c0028171004e 0x164418880be804f 0x1e442bd85290842 0xc2f387990b6e) (w 0xef41df83b907c2 0x6a41188bbd04b2 0x2d41e980eb03ce 0x1e4c00d835d06ae)) (q (w 0x5c07280cf1596 0x29a40118a6510ce 0xadc25f802702e2 0x1fec002835d06ae) (w 0x5c0b880e5019e 0x9c5348a6510ce 0x2200bc023097e 0x299400b84230baa)))) (q (q (q (w 0x2044341878e8047 0x1d9403182590dae 0x2b2c04280af016e 0x5c004805502e2) (w 0x29a4433802b14ca 0x2bc03183d0804f 0x9c3c983e706e2 0x15fc0f4868b10aa)) (q (w 0x1543bd81710f1a 0xac53280170012 0x9e3c48a6910ce 0x1b1401883dd0ec9) (w 0x2f4031807f04b2 0x2bc05b822b0466 0xdc40d4835b05d6 0x1da410289d101d6))) (q (q (w 0x1542428171004e 0x29a443389a90056 0x24011811900ba 0x26a2013ca65002e) (w 0x8c01380cb0a02 0x8e5348a6510ce 0xac013c371015d 0x33419e407f86ae)) (q (w 0x21602a8193029e 0x12c1c88b9b00fd 0x2994433817100aa 0x45400b88d514d2) (w 0x8e00b8a650046 0x1fe01184810b5d 0x1fc0b9808f0c9d 0x5c42740238046))))) (q (q (q (q (w 0x912011c02307f2 0x1a2c42a83d109a6 0xe8203fc57f03d2 0x23e0b881690046) (w 0x23c03ec07d02d9 0x22047c17101d2 0x5c408680170216 0x12f4263408f811e)) (q (w 0x2f60bf872e816b 0x2fe0b888d7098d 0x258c0b480470741 0x124c05f4047817a) (w 0x11c3138171098e 0x11e047802302e2 0x5c559841d0011 0x23e023808f0c4e))) (q (q (w 0x11c047817100f9 0x1f61c58172808f 0x1e42047c0c504f9 0x95c3b240bd882e) (w 0xd942ae80bc817f 0x1e243c583e106e2 0x1fea05ec0170046 0x2f40238a690836)) (q (w 0x42e234813e81d3 0x1e2c4f7810d8f32 0x1d5401183a90f1a 0x157c0174115808e) (w 0x2a4538402f8f1a 0xbc24b812d02a6 0x45401883890636 0x1e341d4879301d2)))) (q (q (q (w 0x8c00b81710eaa 0x1fec06783fd0806 0x219c534835f14ca 0x193a017c047017a) (w 0xbc20081790f9a 0x2882017c047017a 0x29a432784cd06b2 0x288410540a982e2)) (q (w 0xbc0b884cd06b2 0x31c32540bd808e 0x15643c9874f01d3 0x24435d801703f6) (w 0x4563b2878f0f2e 0xb540d98a5f0849 0x32c07480e70ed2 0x3a63b2801702e2))) (q (q (w 0x2ac3258be50eb5 0x1e4412c83430ed2 0x2402a855f0166 0x159c3b2811501d2) (w 0x7a441c88550cbe 0x2a400b817109d6 0x1e2c3bd8a65005e 0x2f43c787970046)) (q (w 0x1f443340bd808e 0xbc02380a9017a 0x2a6023814480fb 0x1e3205ec02f0c4d) (w 0x6bc16f40e9879e 0x1d943c68a790972 0x3a42cb878f0ac2 0x1bcc3c5848d15d6))))))) (q (q (q (q (q (q (w 0x1e3c01184c10dfe 0x2f43cb859700fa 0x3a63cc85c3008e 0x161c17c84a70f19) (w 0x1b043c884d101ba 0x1e5c2cb84eb115a 0x1e243c7879901d2 0x1dec011878b00fa)) (q (w 0x134449240e9817a 0x5b604886bb022b 0x1d520b9c0bd0f19 0x5cc055876901fa) (w 0x1dec00b85610eca 0x3a42e88a65026a 0x1e4402380bd0f2e 0x1e4c3c7879702da))) (q (q (w 0x1e4446c80dc81d3 0x13ac360878b0aaa 0x1dec07487890f1e 0x21206ec07d0046) (w 0x79c33b81a9171e 0x3ac05b80af056a 0xbc0b8836506ea 0x2402a8023054e)) (q (w 0x5c03e80a9084a 0x11c53480dd003a 0x1f406e82a7099a 0x76017802302e2) (w 0x12ac3c985950a95 0x6a424b8b6f0f32 0x20a43c880290056 0x219c0b880810abe)))) (q (q (q (w 0x1f62318a6914ca 0x1f4040c4250011 0x219c00b82a70a86 0x10ea03ec1710996) (w 0x29941ac84970ab2 0x2a603e81710996 0x22c0158a7100d9 0x299400b807d0152)) (q (w 0x5c4265886714d2 0x22e00b806c80fb 0x32c20e85010df1 0x219c5348a650116) (w 0xd5c0628b948117 0x171a054c0cb083a 0x24435d859d0fce 0x2a42af879109a2))) (q (q (w 0x29a4532808b06b2 0x132c03e88670f1e 0x11c017801d02e2 0x29c1ab408b8046) (w 0x54c56b8233019e 0xac19e80850352 0x15441480b30052 0x219c0b8800903f6)) (q (w 0x212053ca6914ca 0xdd405b80af0cee 0x24053805506ca 0x22c0a18543084a) (w 0x2994011801700fa 0xbc265886714d2 0x7600e804702e2 0x1e4429484e90e59))))) (q (q (q (q (w 0x27442b82f3074e 0x6a419e822d0166 0x31406381490566 0x5c453880e70052) (w 0x1c00e802f002e 0x1e24011878b0196 0xed42b182a7008e 0x125c1ab805b0782)) (q (w 0x118c00e841d0046 0x32c0b885010152 0x1f40168a6880fb 0x82c023801702e2) (w 0xea4309402d808e 0x8c3c584630eaa 0x11c00e835f0f12 0x6a415980e680fb))) (q (q (w 0x2bc05980290462 0x5c40a5812d0cee 0x2402a8023005e 0x29a45328017005a) (w 0x21603e8047017a 0xa405b81e701d5 0x8dc2b780b28117 0x22c4ea81a9067a)) (q (w 0xbc0b8835b06ae 0xb40048055003a 0x33403e8a69002e 0x2f45328085019e) (w 0x8cc5cb401d808e 0xa401581a906ae 0x1a3433b80af0166 0x21406680cf003a)))) (q (q (q (w 0x29a4004805500fa 0x5c0b880bd14ca 0xb401780470046 0x53a00ec047028a) (w 0x45c2af8055054e 0x202011c01d02e2 0x6cc03f402b802e 0x15743b280630f1e)) (q (w 0x1540b885d300a6 0xd5a016ca6914ca 0xb41c9804b004e 0xcb43c481a90052) (w 0x5c4011855f0662 0x29a402a842110ce 0x45c2fc87690422 0x8e00e8a650056))) (q (q (w 0x33c2e7855f054d 0x7421088670046 0x952011ca650056 0xf1c12c83570dae) (w 0x7043b48171016e 0x33c03185d30eca 0xcb40d480290b9e 0x7ec153868d0662)) (q (w 0x1084003801700a6 0x29940158055022e 0x9e5348867003a 0x1a1442d82e10f19) (w 0x153401383e106fe 0x8c3c8878b0f26 0xcc418d878900c6 0xa9c34683350f32)))))) (q (q (q (q (q (w 0x1c00b805303f6 0xac02a81170842 0x9e532801d14d2 0x9c5658269016d) (w 0xcb406781a90052 0xa9c34685cf0662 0x5c0b8805303f6 0x45c003842110ce)) (q (w 0x29940158055003a 0xcb40a4402794d2 0x180c3cc402d819a 0x1e418d83350b92) (w 0xa9c1c1855b0d1a 0x3b406787fb0f12 0x9a40f383e10f26 0xa402280af04b2))) (q (q (w 0x83402487650352 0x10843c581f30412 0x15401680230f22 0x2994015811714d2) (w 0xbe0b8801d10ce 0x79c3fd80cf01d9 0xa405780ad0736 0xa9c067886c808f)) (q (w 0xcc40a7814900ae 0x9c02580470352 0x154011802d005e 0x5c4210802b022e) (w 0x29a45328867003a 0x45c10483148047 0x164198819d0012 0x219c00e801702e2)))) (q (q (q (w 0x72013ca6914ca 0x9a417a402b862a 0x14ac22585d6805f 0x165c25287910b5a) (w 0x11c0f68796808f 0xa401787930046 0x29a401381a910ce 0xd542d9817114ca)) (q (w 0x1022017c0230f32 0x5c42e782ef08c6 0x11e53488670052 0x33c1ab83710115) (w 0xcd40178799008e 0x9c0d4802b0636 0x45c0168a690046 0x5c400e886714ca))) (q (q (w 0x9040d982548047 0x219c0b889d10ed2 0x16dc3cc402b94d2 0xd5c1dd868d066a) (w 0x3b43c980cf0056 0x96413481e707c2 0x1143b28791015e 0x7cc10682110092)) (q (w 0xb40d480290046 0x219c00e8171022e 0x8e0138a6914ca 0xb40d4802901c9) (w 0x8c00481130196 0x219c00e801702e2 0x8e0138a6914ca 0x32c280841d06ad))))) (q (q (q (q (w 0x8c02a805b0012 0x5c4338a6514d2 0x9e105838b0047 0x9c32780b50995) (w 0xddc011c1710046 0x5e00b8171003a 0x8c00b812102d1 0x182200bc171003a)) (q (w 0x2641e8401d80e2 0x15fc345878d0f12 0x9e1e181ea8047 0x16843458467079a) (w 0x17b41f3857f088a 0xa63e380170f42 0x1d92015c075143d 0x17b43e0402d840e))) (q (q (w 0xfcc284402f8f3e 0x1e4c2ef871e808b 0xe5a023c57f0d16 0xf2c0e54049952e) (w 0x240c1e1404b8a8a 0xa045b5865680a7 0x1662d8880880af 0x1e2202dcb570c11)) (q (w 0x5c2b183a900b2 0xf8c23883a480e3 0x20940ab89f480fb 0x113c231848108fe) (w 0x440dd407f8966 0x3fc408863103aa 0x16453c834d0206 0x13740aa82bd1012)))) (q (q (q (w 0x460f488550f12 0x240c33f843f02c5 0x76404d405980fa 0x190c16b85bf14be) (w 0x165c1ff852300b2 0x1bc5ab405984f6 0x19cc42f86630932 0x68c53c88088103)) (q (w 0x17b443f843f0102 0x1da402c85570f26 0x13740aa89030022 0x1e5c3bd8071089e) (w 0x1a8c3c4878d0f22 0x18cc26086ff0de6 0x157404888330afe 0x57a02cc563002e))) (q (q (w 0x133c2a4408181b6 0xffc29985950a3a 0x164210408583f2 0xac0f5405980e2) (w 0x364306402b8472 0x1e42045c02b01b6 0x462ae877b0022 0x4204dc47f098d)) (q (w 0x166a008c563002e 0x66438f409d8a82 0x3d41a584bb0e5e 0x2a604e8768814f) (w 0x29e05381950e7d 0x29c04d86d50f31 0x164038827b0152 0x1da43c487970ef6)))))))) (q (q (q (q (q (q (q (w 0x24444d857f0c66 0xf6438f40118022 0x1c4008842080b3 0x1d92008c0170ac6) (w 0x784055407183c2 0x4a053c7650137 0xe7c0f240138b2a 0x177400783370a36)) (q (w 0x146c49983b10cda 0x240c21f898a815b 0x2be1f385ed10fe 0x29a05ac3610155) (w 0x89c36740a795a2 0x1cd4244898d014e 0x1b043cb877b0e5e 0x24435d812b09d6))) (q (q (w 0x29e15280110f1e 0x8740f5805b0c6d 0x146c30d803f05fa 0xa9404886bb0256) (w 0x30c1d885a0816f 0x37c05b82270d9e 0x1e5c3bd82a5014e 0x1aec09584eb0d82)) (q (w 0x29e008878f0122 0x103c07789a50751 0x16ec04d8752817b 0xea2062c77b08aa) (w 0xe22063c0ef08c2 0x32e23180c70136 0x146c3b2837d018a 0x13ac360877b15a2)))) (q (q (q (w 0x287a066c7910426 0x19fc1268521036a 0xda421f85bd0eca 0x151422a80c50186) (w 0x13ac360878f0ef6 0x12a2062c7910426 0x2f63bd8221017a 0x1b3c2cc82770305)) (q (w 0x314231898d017a 0x1e4409580a7019a 0x1e5c3bd85550426 0x24435d856b0f1e) (w 0x13ac36081e90c32 0x35406940a78022 0xbf410e81eb0342 0x146c30d80b7007e))) (q (q (w 0xa9404886bb0256 0x31641285e6816f 0x1b3c1d883ab1266 0xa9405b852b044e) (w 0x15fc34c87990636 0x1aec09584eb0d82 0x11fc06340b78122 0x9dc22e40cd8752)) (q (w 0x33e0f586930176 0x33c069c2ff0199 0x84c3c8812b016e 0x1dec053878d0aaa) (w 0x1aec2b587990f1e 0x13ac36080911136 0xbe42c540a78022 0x226c3c7877b0c36))))) (q (q (q (q (w 0x2de3c882130122 0xda4511843f12bd 0x33e2a284550186 0x2dc295822715aa) (w 0x1b043cc856b0636 0x2de3c8821309d6 0x26c3b48b571611 0x30c1b4843f10be)) (q (w 0x244419854508aa 0xfc3bd8ad10eca 0x186c27586c10a36 0x1d941be80cb0f1e) (w 0x1b043bd8ad10a36 0xfe3c8821309d6 0xea407a848b0e7d 0x26e3bd84a9017a))) (q (q (w 0x3d423c842b0c45 0x118c3cc877b020e 0x3c13f81e4817b 0x7ac20f869302c2) (w 0x14ec3668679017a 0x14ac04d80cf131a 0x1e5c3bd80b7007e 0x18642bf86330ad6)) (q (w 0x29c27586c103d2 0x15543c880110426 0x183c3c4403f8f32 0x60c2ca855911ce) (w 0x84c3c7861b05f2 0x1e6204dc31b0f22 0x156407140a7818a 0x29c22780ad0a2e)))) (q (q (q (w 0x1dec18d809b0a56 0x1b042bf86990ad6 0x1e44008821309d6 0xfc3c687990aaa) (w 0x226c069877a8137 0x29e27586c10122 0x26c05385211185 0x84c3c8803f0f1a)) (q (w 0x1e64008877b0aaa 0x1e3405785e8807f 0x1a8c3c787970f26 0x4401f84c10da6) (w 0x8f4181409b8a26 0x29e2bf863302c2 0xe544a788530f11 0xea407a80cd0e7e))) (q (q (w 0x15c41f0843d014e 0x1e4c27a877b157a 0x1304369878f0f2e 0x4401f80910d76) (w 0x188a053c7990136 0xea423f85e1086e 0x158453c8764815b 0x2b40b0855f016f)) (q (w 0x55404d80a70a56 0x26e2bf86330f32 0x1cfc24582ff018d 0x226c3bd83a901ea) (w 0x29e27586c10122 0x26c056c213088d 0x1e5c01f80910d76 0xbec36a403f8022)))))) (q (q (q (q (q (w 0x139204dc5970bae 0x111433d81a103ae 0xc8c27d85bf0b6a 0x175c40c847108de) (w 0x1bcc2cb877b090e 0x24435d84c10dfe 0x2d2c2d88788817b 0x6e400583610eca)) (q (w 0x19fc16b87690156 0x10fc222853710be 0x1b4c3bd80bd1342 0x13043798aeb09ea) (w 0x443c78793091a 0x2ae3cb803f0b2e 0x208c31b85a90999 0x1b54397827b04ee))) (q (q (w 0x26c29a853705ba 0xea407a807f0e7e 0x1bcc36985970ef6 0x24444d84c10dfe) (w 0x55405b407f8f1a 0x2ac03f855f02c2 0x15543c9848d15d6 0x1e5c01f85970f1e)) (q (w 0x15fc31984c10de6 0x84c29c407f8022 0x1e5c01f859700fe 0xf3443f403f8022) (w 0x714168407f87ce 0x2ae1db89448137 0xea43c485b10605 0x156438b40b78abe)))) (q (q (q (w 0x1e2a05ec3a9016e 0xe145ab40c3821a 0x10fc05a885f0ed2 0x2f43c98431088a) (w 0x178c38b80c30ba2 0xea43c78797007e 0x1dec3c5866d0f22 0x4405b857f0d32)) (q (w 0x1a641d4824a816b 0x21141fb40bd8afe 0x10942d340c386b2 0x1c7c0cb80b300aa) (w 0x2af41f082590142 0xc9429685110e7e 0x1e4c27a80c30f32 0x2d43c680bd0ab2))) (q (q (w 0x1b4c37f86990c32 0x13042bf81e900c6 0x1e2c05b87910bba 0x1e3c3cb877b007e) (w 0x5c01f84210022 0xfe03a80808023 0xf4202ac2e5050d 0x1be2040c6a310fa)) (q (w 0x2ce22689ef06ce 0x12aa05ac2e916ed 0x3cc01540b78dee 0x21644d2402b889a) (w 0x2952061c35b0a8e 0x109414a40c58832 0xfb431e40c78d0e 0x1eac08587c48197))))) (q (q (q (q (w 0x21fc1ea807a819b 0x4306861f167a 0xe401b851e8003 0x1a8c29684f70002) (w 0x13ac36084c10da6 0x62bf863302c2 0x24444d827b1495 0x1aec0db843c80f7)) (q (w 0x111402240cf8122 0xa8402b8160808b 0x14840f586330176 0xb1202bc57f0e0e) (w 0x6cc03982c70506 0x182c0304035806a 0x17ec36b803b0436 0xee06c80db02ba))) (q (q (w 0x1bc0b0803d101d 0x4f401a815e807b 0x20d201ac6350cbe 0x114410c851f0b2a) (w 0x18627586c108c6 0x7f41a180a10bf5 0xc8c04f822880df 0x99a039c3a31022)) (q (w 0x17242a2409f84be 0x7431840a1952e 0x6c418e832101f2 0x215413d86ad0f0e) (w 0xc042a2401d83d2 0x3561b7876c81a7 0x131a06ecac30121 0x6f43b240df88c6)))) (q (q (q (w 0x39e107876481cb 0x25a074c1bf0ec9 0x8ec10a40978476 0x3ce129876481db) (w 0x1d9207cc23b0ad1 0x9243b240fd84a2 0x40e333876481ff 0x1d92083c23b11e1)) (q (w 0x8ec4c9410d8cb6 0x45e43087648227 0x1d92095c29f0ec9 0x2bb43b2412d951e) (w 0x5165888764826b 0x1b8a0a4c23b0a9d 0x8ec330414b8476 0x5611d801482a7))) (q (q (w 0x22620afc28b0ec9 0x8ec35841638476 0x5ce11d86da82e3 0x10520bcc23b0e1d) (w 0xb2c3b2417f8476 0x64e21487648303 0x1d920cecaa10ec9 0x8ec25841af875a)) (q (w 0x6de11d8290836b 0x1d920dcc2b10ec9 0x51c3b241bb84c2 0x26e04d8764828f) (w 0x1d9205ac0b50ec9 0x9c435641238246 0x1d52042c323010a 0x62c16641bd8022))))))) (q (q (q (q (q (q (w 0x71625182c0837f 0x13043798aeb14be 0x138c26781e90cbe 0x24435d84f50366) (w 0xf6424d878883ab 0x13d40ea8735073a 0xaf43c787930366 0x1aec3a5878e83ab)) (q (w 0x75e2e183030122 0x1e5a0eac1d50ef5 0x10cc2e541d783ae 0x17602e814283b3) (w 0x6cc16082d503b1 0x197c3bd878f04f6 0x766048889b03d2 0x75c181855f00ba))) (q (q (w 0x7961f5845883c3 0xdbc237808b070d 0x26403e887f007a 0x1e643aa855f0f12) (w 0x784289878d0f26 0x7a431a84c10d46 0x22e3bd857f0d16 0x75e0eb81d90605)) (q (w 0x7661c581e50e3d 0x18fc21d41e58f12 0x1ee20f3c4cb098e 0xea408541ed8316) (w 0x66425641f98f16 0x1084335854109b6 0x157c3aa81e90c6a 0x22e0eb808b0606)))) (q (q (q (w 0x1e2a0fdc1d70841 0x8163cc809906de 0x7843c681fb0abe 0xa9c043873e840f) (w 0x157c3cc878b03de 0x22c103877b03f6 0x21e00b81e103ae 0x1cfc045c1890e3d)) (q (w 0x15742aa808683af 0x70c0c38146810f 0xd7c2e28022828f 0xd7c04c41878312) (w 0x70e39f878b0da2 0x7a41bc865f0389 0x226c13d858a838b 0x8143c641e18122))) (q (q (w 0x7e60fc879883df 0x1e2a0fdc68109dd 0xd4c19c42078842 0x1e3c03d87908417) (w 0x162a03dc77b010e 0x836048889b0426 0x1f243d080af0f7d 0x1b4c35187b70f8e)) (q (w 0x4bc0f740af8982 0x85627e87c0841f 0x1e243c584d50f21 0x8863c787990f26) (w 0x782113c80900f5 0xdb447e87d70a2a 0x15fc34584c10da6 0x4c2f241e18f26))))) (q (q (q (q (w 0x1e6418d873f0916 0x1e1c35680f50b06 0x1e443aa827b049e 0x7a430c877b0f26) (w 0xe0207ac087044e 0x18409b86730a5e 0xf6c43f81e1085a 0x1ec3c685630f12)) (q (w 0x13ac36084c10d46 0x1e1c0fe87930ba2 0x21c3c886ad0636 0x186113877b04f6) (w 0x1c7a009c01311cd 0x1e2c13982e30c3a 0x1842b187890026 0x1e443c386ad0636))) (q (q (w 0x15fc345807b0f26 0x1dec13d8087044e 0x1c7c1fa81cc8027 0x1b4c3c681890f26) (w 0x18643a280f50982 0x4c3cc827b03d2 0x89c043877b0f22 0x2d44027878880c3)) (q (w 0x1d14030818b03da 0x130436987910f32 0x21c11381e90c32 0x4c3bd827b01ea) (w 0xab42064013802e 0x21c15e8687018e 0x124426c40618026 0x10bc2cf40f580c2)))) (q (q (q (w 0x1cfa0f0c54b08aa 0x1cbc3c5814716ba 0x1e5c21884490842 0x1d542e8878f0f1a) (w 0x1dec008857f0d32 0x1e5a113c7930026 0x24435d878f0e96 0x89e00b8793044e)) (q (w 0x10840e142299012 0x89c3bd8013030e 0x61e3c68229037a 0x61a0e1c25f17d5) (w 0x2640694187802e 0x1842b184d8844f 0x1e32030c087030e 0x4c0c38061044e))) (q (q (w 0x25a43c44061802e 0x1e343cb812f09ea 0x1e4c3c8878f0f32 0x21c03084c10da6) (w 0x110c28841879012 0x1e3c3cc879709ea 0x24435d81e910aa 0x1843c881fd0f26)) (q (w 0x8a60c3877b010e 0x1e643cb80850745 0x1e4c3c8822909ba 0x13ac36986ff0d82) (w 0x1dec00981870982 0x7ba042c08700c2 0x184009812f0842 0x1bb40f04187802e)))))) (q (q (q (q (q (w 0x96c0d086390cf6 0xc1427b831f04ba 0x7a435086d30c32 0x16e4009878f0982) (w 0x1e64296878d010a 0x61c0fe879300c2 0x21604387910ef6 0x29e421081770f15)) (q (w 0x2140aa85630132 0x1843cc878d030e 0x98a0aac0130ef6 0x1e2404c86170116) (w 0x2140aa87550ac6 0x21c3c887930ef6 0x61c3c680610f32 0x10945ed4061802e))) (q (q (w 0x1d540a3818f0842 0xa9c0ed40858022 0x4bc21084250a92 0x21439a8aeb0b2a) (w 0x1e5c40484d90f1e 0x1840098793057a 0x3d404384c10de6 0x2160308013010e)) (q (w 0x1f7c091887b0011 0x63c0a38439025e 0x22e030877b010e 0x1cfc21083250f15) (w 0x1e643c8877b0026 0x7a430c84c10dfe 0x48e043857f0d32 0x208c3e689df0959)))) (q (q (q (w 0x12cc04581230716 0x81a045c061010a 0x1dec009875509fe 0x62c06f41238e5e) (w 0x10843c587df10e2 0x22c091812f0f12 0x1e643c887930ef6 0x21c0308013010a)) (q (w 0x18400980f4810b 0x37e0de80870117 0x1e443aa824f0f31 0x2143bd80df0f26) (w 0x117c41240df810e 0x70c38f838b0992 0x1e5c0ea85630f12 0x12cc3bd87930f22))) (q (q (w 0x16ac2e880df010a 0x215403080870026 0x2af403940f583d2 0x7f4599871f039a) (w 0x270410340738a5a 0x1e6403985f70f12 0x37c03080130f2e 0x215437f86d3038e)) (q (w 0x1e4c27586c103d2 0x21c07a84c10f22 0x21c04580850ef6 0x19407d865480e7) (w 0x20442b9836b07e2 0x14842e0827908ee 0x1cfc59981cd0e3e 0x7b42fb81570e8a))))) (q (q (q (q (w 0x1bfc36980df00c2 0x7a430c88550982 0x1cc3cc852d0ef6 0x21c04287930f22) (w 0x1d14251833a80cb 0x13c0c88b5102ae 0x2cdc26780650f12 0x1dec3c987910f32)) (q (w 0x1b4c00980df00c2 0x1b040f486190982 0x1cc043808509d6 0x63c15d4013802e) (w 0x196461801280c3 0x1cfa039c5590025 0x1cc3c4801d113a 0x197c16c80110eaa))) (q (q (w 0x1e1c077879703d2 0x1e44032877b04f6 0x6cc30a401d810e 0xaf400e873514be) (w 0x1940f4865f0ef6 0x114c0f1401d8026 0xbb2042c78b0f22 0x2142b187890b8a)) (q (w 0x10840c4878b0e3e 0x1a2c00887550ef6 0x19404387910afe 0x22e3c6801d0026) (w 0x2142b1845f0f11 0x1dec00984210f16 0x74043879100ca 0x6cc0e2401d8116)))) (q (q (q (w 0x22e2ab84d90f1e 0x297c0df81b10e7d 0x21206fc1e90cbe 0x18439a80df0842) (w 0x1d54032801d057a 0x1dec04387910022 0x155c009401d8026 0x15e435f401d803a)) (q (w 0x31c15682ab0d4e 0xaf426c807b0d0e 0x155c00e8013010e 0x18140c1401d8026) (w 0x108405e40618f2e 0x1ec043875500e6 0x1ee03d842080e7 0xdbc51a806f03ad))) (q (q (w 0x186442a807b0f16 0x1cc032877b03d2 0x1e643c780870f22 0x11ea00ec78d003a) (w 0x742ac85c50822 0x1e443c781fd0bf6 0x1943bd80870026 0x4c2ab801700e6)) (q (w 0x1e3200ec7690027 0x13dc065406583f2 0x1ce1aa820a80df 0x254202ac0550351) (w 0xc438f8083029a 0x1e3c3cb878d1166 0x9c4383407b8f26 0x2160b784b501de))))))))) (q (q (q (q (q (q (q (q (w 0x21e031808908f9 0x29c18382710969 0x56c27587991072 0x1d543c8838d0426) (w 0x4bc2af877b0f1e 0x2f600e83610f26 0x1dec3c883a900ad 0x157c210812f0026)) (q (w 0x5c2b18755017a 0x21c04240578ab2 0x21541b080570f22 0x157c00e812f03d2) (w 0x15e2ac85630ef6 0x15c3c483490ea9 0xc0c3c68099010b 0x15c02e408780ae))) (q (q (w 0x1cbc17581d0817b 0x7ac0b0800f0882 0x24435d8011014e 0x2cf2053c8090f1e) (w 0x1e6429684f70056 0x2634216803d014e 0x1514319868b0d82 0x15fc28486d309d6)) (q (w 0x20243c782130c8e 0x2643c887890f26 0x1d5400885b900ae 0x1e2c1c182008057) (w 0x29e02b87890752 0x1e3404c80850055 0x15c043877b003a 0xac21080648057)))) (q (q (q (w 0x1d540158011017a 0x3bc427824a8023 0x15c3c4807111d2 0x1da42bf86990d16) (w 0x15c04c83030026 0x3543bc402b8022 0xae015878c80cb 0x7437284f10295)) (q (w 0x4ac250402b8056 0x1e5c018809b05aa 0xac212811702de 0x4c3b480571012) (w 0x44408440138022 0x44069854503de 0x4c02b80990056 0x44212811702de))) (q (q (w 0x1b4c03d40138056 0xac00e84c10842 0x7ba038c0130022 0xac02b8421017a) (w 0x171408f407180e2 0x1e2c22f81891666 0x2642ae87910842 0x4402b877b0f12)) (q (w 0x1e3401580710026 0x18fc37b89448023 0x226c05b8351098a 0xc0c0d240138122) (w 0xae00e86e50356 0xa9c21a40718842 0x1a4053407b87ae 0x1d543c4871f0f22))))) (q (q (q (q (w 0xa9c03d82e700ae 0xac008830300ae 0xaba034c1bd00e2 0x22042c329022e) (w 0x1c40428131033a 0xa6a034c01100d2 0x1c402b8003054e 0x1a2038c0110056)) (q (w 0xae0158071084a 0x1d5453c86630e7d 0x764034c0570ef6 0x443c987550f12) (w 0x1a24319802b00ae 0x612038c1c70afe 0x2160c8887b13d6 0x21e38f85c50bbd))) (q (q (w 0x26e29381d30f31 0x1c40c8815314a5 0x1c6008802b003a 0x15c3c980870f11) (w 0xac0e3868900e2 0xe32038c8090057 0x1a41c582250aba 0x15fc319802b0022)) (q (w 0x15c03881c7108e 0x1cfc04d878a8057 0x21c3bd838b010a 0x15fc34c868b0022) (w 0x15c3c4802b00e2 0x101c26240118f26 0xae1ad80c50cca 0x8ba008c0170021)))) (q (q (q (w 0x230c00840698332 0x2162ab801080e3 0x214038814b0039 0x155c229401d8842) (w 0x1e44038801d0f16 0x155402b877b0f12 0x7617b80118022 0x71c35e80ad0f2d)) (q (w 0x56c3e940578606 0x186a038c7cf0f86 0x1d1a042c7b50f7a 0x21e0ad879f075e) (w 0x7ac1518b570dd5 0xcdc1be846101de 0xf42688463085a 0x1e9c3e285ed10fe))) (q (q (w 0x18d426086a30ef2 0x226c0e3868903d2 0x21e043809b8122 0x44512870b0631) (w 0x2b60ad8762814f 0x13443e240bd8eba 0x2f605e8760818b 0x42042c0850f6d)) (q (w 0xcbc00840c7850a 0x34e10880108197 0x4206ac0e70021 0x49c00840df8252) (w 0x3d608d801081cf 0x4207dc1250021 0xc3c00841098242 0x45e18580108223)))))) (q (q (q (q (q (w 0x42087c10f0021 0xc44008411b823a 0x47e18a8010823b 0x42090c3170021) (w 0xcd400841238626 0x49e18c8010824b 0x42094c01d0405 0xb4008412b851e)) (q (w 0x4c61468010805b 0x420a3c3090021 0xccc008414b8412 0x54e1868010829b) (w 0x420aac86f0021 0x263c008415791ca 0x41e083801082ef 0x420c1c5770021))) (q (q (w 0xdec00841858c82 0x4360868010830f 0x29ea089c1130021 0x2b040084189803a) (w 0x67651380108317 0x420d0c8630021 0x2a5400841b195ce 0x70e00e89bc837b)) (q (w 0x420e2c69f0021 0x51400841cd9616 0x74649d8010828b 0x420eac4b70021) (w 0x57c008404d809a 0x75e389801082bf 0x420ecc77d0021 0x5c4008416382c6)))) (q (q (q (w 0x76e577801082e3 0x420f0c6ef0021 0x1fe400841ed8de2 0x7e00f801083f3) (w 0x420bfc17f0021 0xbc400841fd8e02 0x80e2f780108403 0x420c0c1810021)) (q (w 0x1c0c00842078572 0x82e29e80108413 0x42108c57d0021 0x10c00842258e0a) (w 0x64e0c980108087 0x4200cc0190021 0x6bc0084229944a 0x6d60da8010835f))) (q (q (w 0x420dcc1b90021 0x4cc008415982b2 0x8ae4eb80108267 0x42116c32b0021) (w 0x127400841c18382 0x88e00e8222845f 0xea008c6070021 0x7401a403b803a)) (q (w 0x11842c28122803b 0xd40a983ee806b 0x6a40c584230532 0xcdc295837d0316) (w 0x1e3c0f984d10c36 0xd602b862f005a 0x21fc1be846303b5 0x26c296873b0a3e))))) (q (q (q (q (w 0x22e426086a3010e 0x2f43c98087838e 0xc0c3178035010a 0x4bc0f980570b72) (w 0x18340fd4035802e 0xf40f5847301b2 0x3bc43f83e7007e 0x1d2409780a70f42)) (q (w 0x1dcc3db87c70ebe 0x18d426086a3089e 0x6740e3868903d2 0x149415f858a810b) (w 0x7ac048889b09a2 0x1da43c780a701de 0x86c04c85748137 0x2f626086d30a62))) (q (q (w 0x36405d82db0b15 0xdc05e81888177 0x299404d8084817b 0xd7405b4085833a) (w 0x24444d856d0012 0x21604287548137 0x1f2c3a483af0f41 0x62c05e80868317)) (q (w 0x3d404285b90136 0x58400780e701be 0x7ac05d81e90c6a 0x24444d80a701de) (w 0x21c024875a810f 0x4bc05380f50f26 0xc0c02b8035010a 0x51c5554035802e)))) (q (q (q (w 0x1082024c5a50d0e 0x4b40184035806a 0x21635c80be80af 0x18d403181610ea9) (w 0x214030408783d2 0x9c41064085810e 0x10843c68057010f 0x6e202bc303006a)) (q (w 0x2d4016822d00aa 0x26e01a805700ab 0x39c05ec12d0011 0x26c093818b8302) (w 0x1b2c168419d806a 0x674181808683b7 0x25410880be810f 0xd040cec0090462))) (q (q (w 0x109c0e282890302 0x7e4043812b030a 0x136402b80b50136 0xd646180350606) (w 0x1f1202bc1670f85 0x21e02b859717b2 0x26e3b8815b0ef1 0x59e0e388b90441)) (q (w 0x7ac01c80d91575 0x1041ea85070396 0x1e3c0be873f019e 0x18d43b4878b0eaa) (w 0x1a6426086a303d2 0xe62e881250afe 0xe40c2c17d10fd 0xe626086a3024a))))))) (q (q (q (q (q (q (w 0x1d5403f86e9004d 0x1a8c3b487890f16 0x1142bf868b0982 0x4bc01a80278f26) (w 0x72e1f2887e808b 0x7e62ff87a50f62 0x2bc35180450f9e 0x4bc2e880350982)) (q (w 0x1163c6801701aa 0x29943cb80390f25 0x11408f8035024a 0x10940dc40398f1a) (w 0x1964488064808b 0x4bc01a803903dd 0x9c0fc4039802e 0x130405786a30f26))) (q (q (w 0xd4181812f0ba2 0x1e9c0bd874c804f 0x15fc34c80010f66 0x5ee0f580db01b2) (w 0x3640bd80010fa5 0x1eb2000c1eb01b6 0x33400087c90052 0x1e4c01380a100ca)) (q (w 0xe407780350606 0x63c68017025e 0xd9c33f80f10ce5 0x1344216898d016e) (w 0x1eb42f6803f10fe 0x1db43cd87af0f56 0x130435181e90c6a 0x24444d81c71172)))) (q (q (q (w 0x13444ff8010804f 0x24444d87a10e82 0x1304351807e8053 0x1e7a01cc57f0d16) (w 0xfc3ba40298052 0xe410a87c70446 0x40408280f70052 0x18d418185d1004e)) (q (w 0x9e0e388b903d2 0x1344375842d0545 0xf45ab85ed10fe 0x1e6c3d787ab0f5a) (w 0x1a8c0f486350eda 0x226c2bf868b0982 0x443a040298122 0x2e0409f846b0e16))) (q (q (w 0x119405940118e62 0x16e4008804b0bda 0x18d40b0857f0d32 0x1daa01fc5e303d2) (w 0x1f1a025c0d702ea 0xfc1f482150446 0x3c014804b0022 0x9c09e81610176)) (q (w 0x18d418185d10b72 0x226c0e388b903d2 0x4bc247812f0122 0x14241f285448023) (w 0x1d5c54b875f0eb2 0x409783030022 0x27bc0474011806a 0x45c15386c8804f))))) (q (q (q (q (w 0x136400880270d0e 0x401a812f0606 0x461cf82228003 0x86c42f86450251) (w 0x14b42b2846f09ee 0x1f443f803d02b6 0x1e6c3d787ab0f5a 0x1b4c35181e90c6a)) (q (w 0xa62bf868b0982 0x138201fc7370e75 0x87415481c309f2 0x1e8410b858d09a2) (w 0xc0c01c879f0e6e 0x71c35e84c10dfe 0x83a01cc10508d2 0x1e3400b80350002))) (q (q (w 0x4543d540019186 0x1e4c0e386bd0f62 0x1960b687928097 0x1943cf81cb005d) (w 0xbe26087930d46 0x15c1c1803d0021 0x7a431a802f0f4a 0x71c45c857f0d16)) (q (w 0x12c018800b0f26 0x174405787550017 0x1e845d8887e8023 0x44050800b005f) (w 0x5c3c984c10d46 0xc0c00080351186 0x1d42c9400b825e 0x5c1cf83e90446)))) (q (q (q (w 0x1edc2b68b170f3a 0x22e4005875b0f52 0x4bc0f481c70c6a 0x19d2005c0350606) (w 0x1094004804d035e 0x4ac0de863b025a 0x418184d90016 0xb411681b88017)) (q (w 0x8b4013822e8023 0x512018c01100da 0x17d401881a9029a 0xa43d94031816a) (w 0xfc01c810a8053 0xf9c20b40398f4e 0x1a8c01780290072 0x1e4c01880a10982))) (q (q (w 0x2c181812f006a 0xd1c11140298002 0xa2017c38309a2 0xfa401740299186) (w 0x18cc34588b90063 0x1e742bf839f038e 0x1ed43d487b7162e 0x4bc00b80290eb6)) (q (w 0x1a92014c0350606 0x3bc18d88970fa2 0x440f081c50382 0xc0c26c8687084a) (w 0x80c1e4812b006a 0x2c01488c30f26 0x56400b878d0002 0x230c01680488003)))))) (q (q (q (q (q (w 0x4621181b88017 0x1dc2304029814e 0x1b54062403588fe 0xc6c091827101ba) (w 0x226c3c880710282 0x106401a88c30122 0x1410481f301aa 0xa6000812f0052)) (q (w 0xe623086e70989 0x230c2f080ab08c1 0xa4210403d88fe 0x1260a386b48053) (w 0x22e4025c0e30f21 0xc0c0f9804d838e 0x1d7a02bc029025e 0x1e42032c75d015a))) (q (q (w 0x1e2c3c787550062 0x15c10480b90f12 0x22e42bf868b0c66 0x4bc0148303038e) (w 0x15e09a864c8063 0x17443c580410495 0x2aa2020c57f0d32 0xa9c02085e7123e)) (q (w 0x401480d5025e 0x1de2020c7550062 0x152202bc76d00ae 0x1d60a380718cea) (w 0xf443cd871d0f4d 0x131426383e1032a 0x1a6434582390a82 0x57412540778afe)))) (q (q (q (w 0x14340f882d504de 0x15fc34c835d004a 0x3540008077013a 0x48c138805701d2) (w 0x1e4c20d807502be 0x4bc02281f3054e 0xc406a84d90082 0x229414b40258052)) (q (w 0x1d7c3b187570eb2 0x1e3c5ea87988063 0x130436987930f2e 0xc401282590f22) (w 0x7cc0148041025e 0x162012c8c301aa 0x1e2439f80a90bd6 0x1d543c9878b0f22))) (q (q (w 0x86c0c44031824a 0xe0c14b8abd073e 0x1e241f480cf0a5a 0x1e2c3c787990f22) (w 0x15fc31984c10da6 0x1d5409787690f26 0xa400083030062 0x47c09382710f2e)) (q (w 0x964618025025e 0xa63b9809b0ee9 0x802018c0650ec1 0x10623f85e7123e) (w 0x1ca4393815b0e49 0x66406840458ca2 0x12ec2a080450042 0x15fc319816103d6))))) (q (q (q (q (w 0x104014803f0062 0x39c0dc88c30043 0x7cc077800101ea 0x354097802502a6) (w 0x4bc0e388b90096 0x1c7a014c1f301aa 0xf6439f87890526 0x1da43aa81eb0a82)) (q (w 0x3d40778001025e 0xc6c0a04031804a 0x1de42528774807f 0x322020c7770ee6) (w 0x10409d81390be2 0x624312821d043e 0x2401080370c02 0x3c01f81ed053a))) (q (q (w 0x40b081eb0176 0x18a407380df01de 0x226c2bf86330982 0xa4181812f0122) (w 0x9407a80310e7e 0xba007c8c30eaa 0x1e3c3c88789006e 0x15fc345804b0f16)) (q (w 0x2ec18181c71172 0x15fc31981eb02c2 0x1d5418180911136 0x3c097802501de) (w 0x1c408e400f8842 0x3c38c80248043 0x3e00b8303025e 0x7ac0b0854109ad)))) (q (q (q (w 0x9603d857f0c66 0xe4332835d0021 0x418180a7021a 0x84c0094029825e) (w 0x4007830308fe 0x131431f86488027 0x4009845b0832 0x4e4618029001e)) (q (w 0x173402f83270161 0xd441b98375092a 0x8d426184c50996 0x64c4f780f301fe) (w 0x40978013001e 0x8d2014c0a7021a 0x1972018c3711246 0xc426184c506e6))) (q (q (w 0x409780290063 0x3a014c013001e 0xa60148013004e 0x4014812f0061) (w 0x4e4618013001e 0x60c13640298842 0x230c00585ab0286 0x2e0818303025e)) (q (w 0x15fc34581e503ad 0xe64b684aa806f 0x131401c858f006d 0x4bc46182a70f26) (w 0xa40058103030e 0x1d54000800f0026 0xdc40ca873c8017 0x9415384c7098a)))))))) (q (q (q (q (q (q (w 0xa4005875501de 0x3c00988c3025e 0x1e62005c0170002 0x1e243c5873f093e) (w 0x564005400f8f22 0x162c04382188017 0x4401a812d04e2 0x24444d84190002)) (q (w 0x182008c00b0842 0x49c2768271007a 0x108420c80110452 0x46181812f0002) (w 0x4e06380490255 0x7340d480e505a5 0xb4181800b0026 0xc0c097804c8027))) (q (q (w 0x1d2012c1f30022 0x9409581fd0c76 0x4c18184d90016 0x77c00d80be8027) (w 0x4c40d880e500da 0x440008043024e 0x4bc005801303c2 0x6c0b381e08037)) (q (w 0xc0c09780110026 0x15400540118016 0x106428785da8027 0x49c0d880430037) (w 0x49a012c1e1016a 0x9401880430362 0x4405a801303c2 0x46097800b0002)))) (q (q (q (w 0xe0c1f4839f005d 0x1e3c3c887890f16 0x22e42bf868b0c66 0x42009c755038e) (w 0x3f416940119186 0x9600881110016 0x37c07380bd0015 0x45c35a40298022)) (q (w 0x40218029018e 0xb600583030022 0xb409780170025 0x6bc05e40138606) (w 0x2c009812b084a 0xa409782208027 0xc0c0e388b90026 0xb604a80848053))) (q (q (w 0xb411580df00d9 0x4c4063802501de 0x9c40978011022e 0x5c00583030052) (w 0x4ac31d80208053 0x136400580130052 0x6a2009c0250606 0x10c08e80218196)) (q (w 0x4e46180128053 0xc2014c0b50051 0x9401480110316 0x4bc00580010026) (w 0xb60ce81c48053 0x291c03d819b1039 0x4bc1a0802d0302 0x1a1c31d81c1084a))))) (q (q (q (q (w 0x136401481c5030e 0x2c00980010606 0x66c0f34029804a 0x3d406f822b0376) (w 0xb241758011004a 0x2d40d8804303b6 0x2c00080130256 0x4bc02180310052)) (q (w 0x4014812b0362 0x230c0058013016a 0x1e2a000c80902b2 0x1d5439f800f01ee) (w 0x3e01d81608017 0x52453c878f0ed2 0x18cc3aa85130abe 0x8e2008c0010afe))) (q (q (w 0x67c3c8400f801e 0x4e3c787970ed2 0x1da40d980110349 0x4600b80010f1e) (w 0x3e2bf8633001d 0x90a012c4f30f09 0x16a014c1c7108e 0x8e40fb81ff035a)) (q (w 0x71c4238029048a 0x158c03c8788805b 0x162a017c0010022 0x22ac40782750a32) (w 0x1e4c1ec825d0f1a 0x226c2bf868b0e5e 0x36459980d70122 0x1e2411c80db0002)))) (q (q (q (w 0x7a442a8247048a 0x53409040358002 0xde501870b0352 0xdc3cb85990b11) (w 0x90c01681f3053a 0x18d40b080ef10aa 0x1cbc048889b03d2 0x1e2a016c23901ae)) (q (w 0x1fc1be846308c2 0xf643c6880f10fe 0x1cbc3c9802d1666 0x1a2c26086a30f12) (w 0x3bc00080d70afe 0xafc0f4863502c2 0x1e442b18239006a 0x30c3578546805b))) (q (q (w 0x155c01640358002 0x1da43aa8011005e 0x1b12016c0110aba 0x42017c39901a6) (w 0xac3c540378aba 0x151c1f383830f1a 0x1e443c9804f0692 0x1304369857f0d16)) (q (w 0xb401b87990002 0x47a015c7890022 0xaa016c14f02e6 0x158c3aa80110aae) (w 0xf9c1a440118022 0x47c11b85528057 0x5dc06f80d3005e 0x1e24015878c805f)))))) (q (q (q (q (w 0x24c201bc0010f26 0xba448d82d10a16 0x17d402181a88073 0xe400d403d8072) (w 0x14fa00dc03d0062 0x11fc262841906e2 0x7241c5873e8063 0x1e2453c878b008e)) (q (w 0xdc00d80310002 0x3aa018c55d0022 0xb4439780150332 0x1f8c57582d501c2) (w 0x1e5c0a48597008e 0x1e4c3cc878914f2 0xc426086f30f1e 0x400880370036))) (q (q (w 0x5fa00ac7550aba 0x6e02181b10042 0x1e2c33284830989 0x1e41c5873f0bfa) (w 0x1eea010c7910002 0x13c38f86d307d6 0x6c3cc835b0042 0xdc3c88001139e)) (q (w 0x228200dc011002a 0x1e22010c66503aa 0x5400080f90036 0x3bc01a87908037) (w 0x15fc34587890b62 0xb2018c0150002 0x118c09b873f032e 0x1e640a089830636)))) (q (q (w 0x130407786ff0062 0x1e443cb85b1008e 0x54000878914f2 0x407c801b006e) (w 0x103200ac793002a 0x543aa401b8196 0xb4a016c557002b 0x226c29281ab13fe)) (w 0x1e443c782130122 0xb400a80110aaa 0x2b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(5,9298212975323011858588),(7,32040334496790677473714190),(8,100066162270240),(9,886440030163260538310246670383),(10,113260301803552),(11,33),(12,12282224774),(13,1139547611030438069),(14,1072090532207275337998464704534),(15,1139511322314268811),(16,123709756604555),(17,131956429406222),(18,108207494981200976435634223),(19,76473745650164371693985907),(20,26391433527310),(21,508960089508798495),(23,9298240006267497177203),(29,32040334496790677406572567),(37,109416420787298211269074986),(39,111230030490288337657126959),(41,58488486226286213858576681870402248727),(46,139104932708466),(52,123705326968946),(53,139104395567159),(54,8486484171884657164403),(55,4237642504136547623886238370229647202535022673),(57,9335174029561348972757),(61,616566683599811958333391380594),(64,194069171658766),(65,87421510361223),(69,596757825560626272885600084015),(70,113810192195730),(72,420),(73,87420973473870),(75,7600707155339020124207),(76,131955220553809),(79,309519165923789312967598931985),(118,1053936882281431087),(124,1080992568866095151),(125,14698143899),(131,15704678447),(132,10671579275),(133,68725987041306),(135,10671595675),(137,9335106441476708581423),(140,14698537099),(141,10671579283),(146,16980091037),(153,87420973473905),(164,927828387811295254),(165,11611234443),(166,16980091053),(170,10671579270),(171,123705729687699),(176,1288047087694594062),(177,1053940179675463727),(178,123709823385681),(184,8633769856713981050927),(187,129207382007947),(188,126456119320623),(190,119857237205085),(194,106393515609127175525621792),(195,136904365744242),(208,10738720915),(209,436892599731879950),(218,824237906243698735),(219,11142482000992471924750),(223,132506251944093),(227,424),(231,34156139261164601313984526),(232,87421443268753),(233,139103321710737),(234,120960977576075),(236,10671595673),(238,279801350429790208583092281358),(241,1974350),(244,432),(247,9298240000220116664352),(250,4169428061659701960721),(257,12281856078),(258,9298239996920775581728),(259,12282183794),(260,819748601005752435),(261,139100167594141),(265,128658296430691),(274,12282028146),(275,76473745650151170574655520),(306,5903674260600002846854),(309,1008919575893082144),(332,819754100241612915),(339,121510666289266),(353,69520835506133846121111594),(359,136905372737736),(369,100949475383917387656323089),(415,10671571079),(418,1013430326440222859),(423,544997684231667760),(439,563003285842821152),(447,12322906976431257542670),(455,1085491219952558233),(466,1585320401323032608),(467,58830046847055),(473,287),(490,12987016787981905428497),(492,139103321661585),(495,139103321718941),(514,132506252378321),(521,132506251927705),(525,1745010),(528,1794162),(530,1204338),(542,1612355194636263462),(555,12987016787981636993041),(570,1139547611030405234),(584,1139547610426384498),(587,139103053611165),(589,8855085730906832756774),(592,614090803521236687583271387168),(599,1139534415481356442),(602,1035928531555631151),(608,413),(621,1013429776751526002),(629,416),(642,1121530463137374361),(672,83566574952471),(703,428),(721,76473745650166570851860680),(722,139104933027954),(738,113259361722383),(748,1139547607003398258),(758,508960090113040416),(761,1135026959375073312),(776,10551947454772330766350),(784,3514641),(793,3514655),(810,3099395317538511470598),(820,15200626076826045120544),(836,3481935),(837,3514703),(840,1139547609687761010),(844,3514715),(851,1139547610761625714),(861,3449191),(864,3416427),(875,463901001410535438),(879,8486322008206566809616),(890,1892430),(893,139104932921458),(904,72543851193608898044100723),(908,128657491869851),(913,1558374128562061467),(917,856720399398518237010145697818),(922,136351656902713),(929,132506252443762),(936,414381198799355918),(951,8486511180284925698087),(1008,8892366595151988687048),(1027,123705729720466),(1046,3514721),(1066,3547439),(1068,139103053766856),(1088,3416411),(1101,3449203),(1117,1013397337668722827),(1128,14832730312),(1129,113810125045895),(1159,113810125045899),(1200,87971601719431),(1201,123705729687694),(1255,136904701305001),(1279,203421664567394),(1280,83571004678233),(1302,87421443252359),(1340,113260301246479),(1352,94018915745931),(1366,1135028616763613340),(1378,132506252443860),(1433,131951059410991),(1520,15503343754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1e2c1c184690ea1 0x157c00a402d8f32 0x226c4ff84b48063 0x42b182130122) (w 0x4400a803106c2 0x5541324011802e 0x1e240c2878c802b 0x1e4c2bf882d0063)) (q (w 0x7c0838be0806b 0x18c011401f939e 0xde008802382de 0x216400481d506ad) (w 0xd4000810700e6 0x44a01cc55d06b6 0xe400180050532 0xe62ae801b0002))) (q (q (w 0x179a01ec36302a9 0x3040a885a3078a 0x82c09284970532 0x6c1ad803d0072) (w 0x157400f80110aba 0x9a00fc0110002 0x4400f802301f6 0x8e2e28028803f)) (q (w 0x3b2013c0310f25 0x58c1048299034e 0xe604b816e8063 0x7ba01ec0f90001) (w 0x7c008803701f6 0xfe0998792803f 0x22020c563003d 0x7c0088043921e)))) (q (q (q (w 0x340198654808b 0x29405181dd085a 0x19a41fa83d508ae 0x21540db876f0dbe) (w 0x13040148621105a 0x224599857f03d2 0x1e4c05c816f00c6 0x114020801f0002)) (q (w 0x7c00888d30022 0x5541b0801e801b 0x5e2006c011001a 0x448780090ac6) (w 0x3400f801106c2 0x4400f836102aa 0x2a44104400d802e 0x280200fc0110012))) (q (q (w 0x9c3cb85ed03b2 0x9e3c487930f1a 0x143c9813302dd 0x157c2b180128053) (w 0x3400080910d76 0x552006c793006e 0x43c01a801386c2 0x36008800d01f6)) (q (w 0xa400680190021 0x43c01a400d8022 0xd84008800d01f6 0x34084811b0012) (w 0x41a006c0170022 0x34000801f0aaa 0xa62aa800c803f 0x1400180010062))))) (q (q (q (q (w 0x6d40b74005803e 0x400c80030106 0x1e42001c0050022 0x1e343c4878b0e56) (w 0x3ec087857f0d32 0x44001802901de 0x22001c00d0ab2 0x22002c42302ee)) (q (w 0x11fc2118555005e 0x1b2002c003000a 0x64404b80070aba 0x44000816f02d2) (w 0x162af80050006 0x8c59985570095 0x14425784eb0d82 0x240e9820903e6))) (q (q (w 0xc00080050022 0x4445d8008801b 0x13c3cc401f8006 0x1602011c7910f12) (w 0xb0c2a88259004a 0x840f9814b0816 0xc41048557068a 0x404886bb0022)) (q (w 0x11b41d340218006 0x1cfc3cc87910f16 0x1b4c01180210f12 0x4002801f0982) (w 0xc0088807001a 0x6840c88038801b 0xc008800d000e 0x10c00880190002)))) (q (q (q (w 0x41c00040078022 0x42002c007000a 0x554002c005067e 0xc0c889610022) (w 0x155438840078022 0x1407d811b0006 0x1c62001c0070022 0x44002800301f6)) (q (w 0x4400980048007 0x157425040038006 0x5840778206800b 0x80c00080790006) (w 0x740f440078006 0x522008c0d7001b 0x5c00087690a82 0x1c3aa401d8eaa))) (q (q (w 0x1a00fc57f0c66 0x7400b80218766 0x1084102401d8eaa 0xc2aa805d0047) (w 0x5c1134025802e 0x5c01140298006 0xe9a011c0030052 0x1e64210878b08d2)) (q (w 0xc012879100ba 0x155400240258f12 0x17b43c94005802e 0x1e5c22480170f12) (w 0x14045872f0f1a 0x9439a87970892 0x1da439780010006 0x171436b40058f1a)))))) (q (q (q (q (q (w 0x4210807b1666 0x15743c780030aaa 0x73a012c0050ed2 0x14b41f08b330b8a) (w 0x1e6426283831176 0xa9c3c581550012 0x3e421083630922 0x1e443c480010f26)) (q (w 0x2ab2004c003084a 0x17416787430842 0x940018009037e 0x5aa004c005003a) (w 0x2584012c03f02aa 0x126c014c1910342 0x15743c781b309ea 0x1e2400e87930002))) (q (q (w 0x243cb80050ed2 0x1a2c17140098aaa 0x1c7c210878b0afe 0x1e44001800103a6) (w 0x1b4c014804e805f 0x401787990982 0x1e2400e87930f22 0x1312004c009000a)) (q (w 0x106c2108405054e 0x1600280090006 0x74004c2250031 0x1082002c003000a) (w 0x157c00240198006 0x1da4008878e803b 0x80c00087550e5e 0x4600180050792)))) (q (q (q (w 0x12014c03b0215 0x4600b80110ac6 0x41c049801302dd 0xdba009c3c90002) (w 0xc2f9846900de 0x1e2c26086ff0da6 0xbe3cc87910a5a 0x14008801d0025)) (q (w 0x4644698170800b 0x46001800101f6 0x2009c1a300a5 0xa4006c003001a) (w 0x1e343c7878b0f32 0x3a00ec0010ed2 0x157c3b4878f14f2 0x3e2ae85130002))) (q (q (w 0xa63c984f50935 0x5c00f800f0ea9 0x1bec28188d0801f 0x1a440a686a70782) (w 0x6c2d285050352 0xe9200dc003000a 0x26453c87890102 0x1e64234800106be)) (q (w 0x6c00c878d0f16 0x11d200fc557001e 0xbc3c740318006 0x16e4018878d0f26) (w 0xbe0078019003e 0xc0c3806b0bb1 0x57401681e28067 0x1e643c7810b001a))))) (q (q (q (q (w 0xcc3c6801d0f16 0x7c00784d9005e 0x363aa87690032 0x1e4c3c6802b0de9) (w 0x4c0a4401d8002 0x13043518a790f12 0x762ab801c8027 0x1aec2ac843d0f25)) (q (w 0x1e2c0d980130122 0x43c687970f1e 0x1da400c800d003a 0x5c3aa80210eaa) (w 0x140ca83de801b 0x1e2c03386108027 0x18cc00c871f0e7e 0x141ec80010afe))) (q (q (w 0x4e3aa800d0026 0x34002800300d1 0xdfc0ca8164803b 0x1e2453c82a70016) (w 0x34002800306be 0x1e440e386890f16 0x640098001001e 0x104c55687e08017)) (q (w 0x106c3c98ac50842 0x1da43c7871f03ea 0x34000800b0026 0x1d5400e8003000a) (w 0x6439182068017 0x3c003862d1102 0xc00582030792 0x92003c755002e)))) (q (q (q (w 0x2e0c68a2d03a2 0x1e643c5809f0e3e 0x43c687910f26 0x6c006c007000a) (w 0x9a007c55d0032 0x130435180070ac6 0x5c2ab8019001e 0x1a009c031001f)) (q (w 0xa2005c0050016 0x1e3c3cb87890366 0x2c000800f0ed2 0x28b40e880148017) (w 0x560038005031a 0x1e4c38f83f5069d 0x2ccc3c6878f0f2e 0x3c0008013002a))) (q (q (w 0x1e342af80228003 0xf2005c55f0016 0x32007c00b001e 0x3a000c00b0002) (w 0x1c00580010022 0x10840be4001802e 0xc00a878d04d6 0x1564003800503b2)) (q (w 0x258a000c0170002 0x40028157007e 0xe3c26d400b800e 0x40c780030016) (w 0x55c0468005000e 0x140038001031e 0x180070012 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h95 h96 h107 h108 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u35 := (R u99 Z1746 99)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1043,Z2046,Z3317⟩,⟨Z330,(R Z1259 u17 17),Z2359,Z3670⟩,⟨Z631,(R Z1469 u61 61),Z2678,Z3874⟩,⟨Z790,Z1855,(R Z2911 u128 128),Z4056⟩⟩,⟨⟨Z172,(R u18 Z1083 18),(R u107 (R u105 Z2102 105) 107),Z3397⟩,⟨Z363,(R u18 Z1293 18),Z2379,Z3756⟩,⟨Z658,Z1508,(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1903 u97 97),(R Z2990 u50 50),Z4109⟩⟩,⟨⟨(R u65 Z221 65),(R Z1151 u55 55),Z2236,Z3500⟩,⟨(R u65 Z440 65),(R Z1363 u59 59),Z2460,Z3803⟩,⟨Z707,(R Z1552 u96 96),Z2788,Z3949⟩,⟨Z951,(R u98 Z1948 98),(R Z3093 u59 59),Z4154⟩⟩,⟨⟨(R Z299 u66 66),Z1211,(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨Z575,(R Z1415 u32 32),(R (R (R Z2615 u35 35) u55 55) u59 59),Z3835⟩,⟨Z748,(R u107 (R u99 Z1790 99) 107),(R u127 (R u119 Z2847 119) 127),Z3977⟩,⟨(R u82 Z998 82),Z2011,(R (R Z3224 u125 125) u128 128),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1057,Z2053,Z3321⟩,⟨Z335,Z1265,Z2364,Z3684⟩,⟨Z637,Z1478,Z2691,Z3881⟩,⟨Z805,Z1880,(R (R (R Z2935 u41 41) u59 59) u61 61),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨Z184,Z1100,(R u105 (R Z2115 u97 97) 105),Z3451⟩,⟨Z392,(R u18 Z1306 18),(R u63 Z2390 63),Z3761⟩,⟨Z664,Z1520,(R Z2751 u125 125),Z3914⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1910 34),Z2995,Z4124⟩⟩,⟨⟨(R u65 Z232 65),(R u119 Z1159 119),Z2242,Z3531⟩,⟨(R Z483 u2 2),Z1369,(R (R Z2485 u111 111) u128 128),Z3810⟩,⟨Z718,(R u63 Z1571 63),Z2799,Z3956⟩,⟨Z962,Z1958,(R (R Z3119 u123 123) u128 128),Z4160⟩⟩,⟨⟨Z309,Z1227,Z2332,Z3594⟩,⟨(R (R Z615 u75 75) u108 108),Z1429,(R u99 Z2623 99),Z3841⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u34 Z1810 34),(R u119 Z2855 119),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u82 Z1008 82),Z2020,(R Z3228 u125 125),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1069,Z2057,Z3331⟩,⟨Z343,Z1277,Z2369,Z3733⟩,⟨Z648,(R (R Z1495 u95 95) u125 125),(R Z2697 u114 114),Z3885⟩,⟨Z812,Z1887,(R u105 Z2958 105),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨Z194,(R u82 Z1113 82),(R u34 Z2134 34),Z3464⟩,⟨Z402,(R u82 Z1323 82),(R u63 Z2402 63),Z3769⟩,⟨Z669,Z1534,Z2757,Z3928⟩,⟨Z934,(R u34 Z1922 34),(R Z3013 u114 114),Z4131⟩⟩,⟨⟨(R u65 Z239 65),(R u119 Z1168 119),Z2285,Z3540⟩,⟨(R Z510 u66 66),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2499,Z3823⟩,⟨Z722,(R u98 Z1735 98),(R Z2804 u114 114),Z3960⟩,⟨(R Z969 u81 81),(R (R Z1983 u35 35) u55 55),Z3177,Z4164⟩⟩,⟨⟨Z316,Z1235,Z2343,Z3613⟩,⟨Z619,(R Z1441 u96 96),(R u119 (R u99 Z2639 99) 119),Z3854⟩,⟨Z777,(R u99 (R u98 Z1826 98) 99),(R Z2880 u55 55),Z4044⟩,⟨Z1021,Z2027,(R u63 Z3246 63),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1076,(R u107 (R u105 Z2091 105) 107),Z3339⟩,⟨Z350,(R Z1285 u81 81),Z2375,Z3739⟩,⟨Z653,(R (R Z1499 u95 95) u125 125),Z2719,Z3897⟩,⟨Z821,Z1898,Z2969,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1126,(R u105 (R u98 Z2152 98) 105),Z3489⟩,⟨Z406,(R u82 Z1331 82),Z2453,Z3786⟩,⟨Z692,Z1546,(R Z2778 u50 50),Z3940⟩,⟨(R Z940 u17 17),(R u98 Z1938 98),Z3071,Z4137⟩⟩,⟨⟨Z287,Z1182,(R (R Z2302 u41 41) u61 61),Z3575⟩,⟨Z524,Z1403,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830⟩,⟨Z726,(R u107 (R u99 Z1777 99) 107),(R u127 (R u119 Z2840 119) 127),Z3971⟩,⟨(R u18 Z974 18),(R u99 Z1991 99),(R Z3200 u61 61),(R u18 Z974 18)⟩⟩,⟨⟨Z320,Z1247,Z2354,Z3635⟩,⟨Z624,Z1452,Z2654,Z3861⟩,⟨Z782,(R u98 Z1838 98),(R u119 Z2886 119),Z4049⟩,⟨Z1032,Z2041,(R u63 Z3267 63),Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1044 u17 17),Z2047,Z3318⟩,⟨Z331,(R Z1260 u17 17),Z2361,Z3680⟩,⟨Z632,(R Z1470 u61 61),Z2681,Z3875⟩,⟨Z792,Z1866,Z2912,Z4059⟩⟩,⟨⟨Z174,(R u18 Z1087 18),(R u107 (R u105 Z2103 105) 107),Z3399⟩,⟨Z377,(R u18 Z1297 18),Z2380,Z3758⟩,⟨Z659,Z1509,(R u119 Z2730 119),Z3909⟩,⟨(R u82 Z906 82),(R Z1904 u97 97),(R Z2991 u50 50),Z4110⟩⟩,⟨⟨(R u65 Z225 65),(R Z1153 u55 55),Z2239,Z3506⟩,⟨(R u65 Z449 65),(R Z1364 u59 59),Z2476,Z3805⟩,⟨Z713,(R u63 Z1566 63),Z2793,Z3951⟩,⟨Z952,(R u98 Z1949 98),(R Z3094 u59 59),Z4156⟩⟩,⟨⟨Z300,Z1212,Z2329,Z3585⟩,⟨(R Z612 u75 75),Z1423,(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨Z749,(R u107 (R u99 Z1792 99) 107),(R u127 (R u119 Z2849 119) 127),Z3980⟩,⟨(R u82 Z999 82),Z2013,(R (R Z3225 u125 125) u128 128),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨Z88,Z1058,Z2054,Z3325⟩,⟨Z340,Z1268,Z2365,Z3686⟩,⟨Z645,Z1479,Z2693,Z3882⟩,⟨Z807,Z1881,(R (R (R Z2938 u41 41) u59 59) u61 61),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z185,(R u82 Z1103 82),Z2117,Z3460⟩,⟨Z398,(R u82 Z1316 82),(R u63 Z2392 63),Z3762⟩,⟨Z666,(R Z1526 u32 32),Z2753,Z3917⟩,⟨Z917,(R u34 Z1911 34),Z2997,Z4127⟩⟩,⟨⟨(R u65 Z233 65),(R u119 Z1162 119),Z2243,Z3536⟩,⟨Z486,(R (R Z1388 u75 75) u95 95),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3813⟩,⟨Z719,(R u63 Z1572 63),(R Z2800 u114 114),Z3957⟩,⟨Z963,Z1962,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4161⟩⟩,⟨⟨Z310,(R Z1229 u96 96),Z2333,Z3595⟩,⟨(R (R Z616 u75 75) u108 108),Z1430,(R u119 (R u99 Z2626 99) 119),Z3842⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1811 34),Z2859,Z4038⟩,⟨(R u82 Z1010 82),Z2021,(R Z3229 u128 128),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1070 u81 81),Z2059,Z3333⟩,⟨Z344,Z1280,Z2370,Z3735⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),Z2700,Z3886⟩,⟨Z814,Z1888,(R (R Z2960 u123 123) u125 125),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1115 82),(R u34 Z2135 34),Z3465⟩,⟨Z403,(R u82 Z1325 82),Z2435,Z3773⟩,⟨Z670,Z1535,Z2762,Z3935⟩,⟨Z935,(R u98 Z1932 98),(R Z3015 u114 114),Z4132⟩⟩,⟨⟨Z244,(R u119 Z1171 119),(R (R Z2297 u41 41) u61 61),Z3542⟩,⟨Z513,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3826⟩,⟨Z723,(R u98 Z1736 98),(R Z2805 u114 114),Z3965⟩,⟨Z970,(R (R Z1984 u35 35) u55 55),Z3194,Z4167⟩⟩,⟨⟨Z317,Z1236,Z2344,Z3620⟩,⟨Z620,(R Z1442 u96 96),Z2647,Z3858⟩,⟨Z778,(R u99 (R u98 Z1828 98) 99),(R Z2881 u55 55),Z4045⟩,⟨Z1023,Z2028,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1023⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R u18 Z1077 18),(R u107 (R u105 Z2093 105) 107),Z3341⟩,⟨Z351,(R Z1286 u81 81),Z2376,Z3741⟩,⟨Z654,Z1500,(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨(R Z824 u96 96),(R Z1899 u97 97),Z2977,Z4104⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R u98 Z2160 98),Z3493⟩,⟨(R u1 Z420 1),(R u82 Z1332 82),Z2456,Z3787⟩,⟨Z695,(R Z1547 u96 96),(R Z2779 u50 50),Z3944⟩,⟨(R Z941 u17 17),(R u98 Z1942 98),Z3087,Z4139⟩⟩,⟨⟨Z288,Z1186,(R u105 Z2309 105),Z3577⟩,⟨Z529,Z1404,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3831⟩,⟨Z729,(R u107 (R u99 Z1780 99) 107),(R u127 (R u119 Z2841 119) 127),Z3972⟩,⟨(R u18 Z981 18),(R u119 (R u99 Z1996 99) 119),(R Z3201 u61 61),(R u18 Z981 18)⟩⟩,⟨⟨Z323,Z1248,Z2356,Z3637⟩,⟨Z626,Z1453,Z2655,Z3866⟩,⟨Z784,(R u98 Z1841 98),(R u119 Z2888 119),(R (R Z4050 u32 32) u96 96)⟩,⟨Z1037,Z2042,(R u63 Z3269 63),Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1048 u17 17),Z2051,Z3319⟩,⟨Z332,Z1262,Z2362,Z3682⟩,⟨Z633,(R Z1471 u61 61),Z2682,Z3876⟩,⟨Z795,Z1872,(R (R (R Z2933 u41 41) u59 59) u61 61),Z4060⟩⟩,⟨⟨Z175,(R u18 Z1089 18),(R u107 (R u105 Z2106 105) 107),Z3412⟩,⟨Z378,(R u18 Z1299 18),Z2381,Z3759⟩,⟨Z660,Z1510,Z2736,Z3912⟩,⟨(R u82 Z907 82),Z1905,Z2992,Z4112⟩⟩,⟨⟨(R u65 Z226 65),(R Z1154 u55 55),Z2240,Z3517⟩,⟨(R u105 (R u65 Z450 65) 105),(R Z1366 u59 59),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3806⟩,⟨Z715,(R u63 Z1568 63),Z2794,Z3952⟩,⟨Z960,(R u98 Z1950 98),(R Z3096 u59 59),Z4157⟩⟩,⟨⟨Z306,Z1218,Z2330,Z3589⟩,⟨(R (R Z613 u75 75) u108 108),Z1424,(R (R (R Z2619 u35 35) u55 55) u59 59),Z3839⟩,⟨Z750,(R u99 (R Z1795 u97 97) 99),(R u127 (R u119 Z2850 119) 127),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u82 Z1000 82),Z2016,(R (R Z3226 u125 125) u128 128),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1063,Z2055,Z3327⟩,⟨Z341,Z1273,Z2367,Z3688⟩,⟨Z646,Z1481,(R Z2694 u114 114),Z3883⟩,⟨Z808,Z1882,(R u105 Z2946 105),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1107 82),(R u34 Z2128 34),Z3462⟩,⟨Z400,(R u82 Z1319 82),(R u63 Z2396 63),Z3763⟩,⟨Z667,Z1532,Z2755,Z3918⟩,⟨Z922,(R u34 Z1916 34),Z3003,Z4128⟩⟩,⟨⟨(R u65 Z237 65),(R u119 Z1165 119),(R Z2247 u43 43),Z3538⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),(R (R Z2487 u108 108) u128 128),Z3816⟩,⟨Z720,(R u63 Z1573 63),(R Z2801 u114 114),Z3958⟩,⟨(R Z966 u81 81),(R (R Z1979 u35 35) u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4162⟩⟩,⟨⟨Z314,(R Z1230 u96 96),Z2339,Z3596⟩,⟨(R Z617 u108 108),Z1436,(R u119 (R u99 Z2632 99) 119),Z3847⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u34 Z1813 34),Z2870,Z4040⟩,⟨(R u82 Z1011 82),Z2025,(R u63 Z3235 63),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1072 u81 81),Z2060,Z3335⟩,⟨Z346,(R Z1282 u81 81),Z2371,Z3737⟩,⟨Z651,(R (R Z1497 u95 95) u125 125),Z2706,Z3895⟩,⟨Z816,Z1892,Z2965,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1119 82),(R u105 (R u98 Z2148 98) 105),Z3467⟩,⟨Z404,(R u82 Z1328 82),Z2446,Z3774⟩,⟨Z671,Z1536,Z2767,Z3936⟩,⟨Z936,(R u98 Z1936 98),(R Z3016 u114 114),Z4135⟩⟩,⟨⟨Z275,(R u119 Z1174 119),(R (R Z2299 u41 41) u61 61),Z3543⟩,⟨Z517,Z1394,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3827⟩,⟨Z724,(R u98 Z1739 98),(R u127 (R u119 Z2834 119) 127),(R (R Z3966 u32 32) u96 96)⟩,⟨(R u18 Z971 18),(R u99 Z1985 99),(R Z3198 u61 61),(R u18 Z971 18)⟩⟩,⟨⟨Z318,Z1239,Z2345,Z3632⟩,⟨Z621,(R Z1446 u96 96),Z2652,Z3859⟩,⟨Z779,(R u99 (R u98 Z1829 98) 99),(R Z2883 u55 55),Z4046⟩,⟨Z1025,Z2031,(R u63 Z3265 63),Z1025⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R u18 Z1081 18),(R u107 (R u105 Z2094 105) 107),Z3382⟩,⟨Z352,Z1288,Z2377,Z3745⟩,⟨Z656,Z1506,(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨(R Z826 u96 96),(R Z1900 u97 97),Z2978,Z4105⟩⟩,⟨⟨(R u1 Z212 1),Z1135,(R u98 Z2161 98),Z3495⟩,⟨(R u1 Z423 1),Z1341,Z2458,Z3789⟩,⟨Z699,(R Z1548 u96 96),Z2781,Z3945⟩,⟨Z948,(R u98 Z1943 98),Z3091,Z4140⟩⟩,⟨⟨(R Z295 u66 66),Z1189,Z2311,Z3578⟩,⟨(R Z536 u43 43),Z1410,Z2594,Z3832⟩,⟨Z735,(R u107 (R u99 Z1781 99) 107),(R u127 (R u119 Z2843 119) 127),Z3975⟩,⟨(R u18 Z985 18),(R u119 Z2000 119),Z3220,(R u18 Z985 18)⟩⟩,⟨⟨Z328,Z1251,Z2357,Z3639⟩,⟨Z628,Z1455,Z2656,Z3868⟩,⟨Z786,Z1852,(R u119 Z2891 119),Z4053⟩,⟨Z1038,Z2044,(R u63 Z3270 63),Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1051,Z2052,Z3320⟩,⟨Z334,Z1264,Z2363,Z3683⟩,⟨Z634,(R Z1473 u61 61),Z2690,Z3880⟩,⟨Z804,(R Z1877 u33 33),(R (R Z2934 u59 59) u61 61),Z4064⟩⟩,⟨⟨Z176,(R u18 Z1094 18),(R u105 Z2109 105),Z3424⟩,⟨Z391,(R u18 Z1303 18),(R u63 Z2385 63),Z3760⟩,⟨Z663,Z1519,(R u119 Z2739 119),Z3913⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z2994,Z4113⟩⟩,⟨⟨(R u65 Z231 65),(R Z1155 u55 55),Z2241,Z3524⟩,⟨(R u105 (R u65 Z452 65) 105),(R Z1367 u59 59),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3808⟩,⟨Z716,(R u63 Z1569 63),Z2795,Z3955⟩,⟨Z961,Z1955,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4158⟩⟩,⟨⟨Z308,Z1224,Z2331,Z3591⟩,⟨(R (R Z614 u75 75) u108 108),Z1428,(R (R (R Z2620 u35 35) u55 55) u59 59),Z3840⟩,⟨Z752,Z1799,(R u127 (R u119 Z2852 119) 127),Z4034⟩,⟨(R u82 Z1007 82),Z2019,(R (R Z3227 u125 125) u128 128),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,Z2056,Z3328⟩,⟨Z342,Z1274,Z2368,Z3726⟩,⟨Z647,Z1490,(R Z2696 u114 114),Z3884⟩,⟨Z810,Z1886,(R u105 Z2948 105),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1109 82),(R u34 Z2131 34),Z3463⟩,⟨Z401,(R u82 Z1322 82),(R u63 Z2398 63),Z3765⟩,⟨Z668,Z1533,Z2756,(R (R Z3925 u32 32) u96 96)⟩,⟨Z924,(R u34 Z1917 34),Z3004,Z4129⟩⟩,⟨⟨(R u65 Z238 65),Z1167,Z2276,Z3539⟩,⟨Z498,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2488,Z3817⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2802 u114 114),Z3959⟩,⟨(R Z967 u81 81),(R Z1982 u55 55),(R (R Z3123 u108 108) u128 128),Z4163⟩⟩,⟨⟨Z315,(R Z1234 u96 96),Z2341,Z3603⟩,⟨Z618,Z1440,(R u119 Z2633 119),Z3848⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R u34 Z1814 34),Z2878,Z4041⟩,⟨(R u82 Z1012 82),Z2026,(R u63 Z3236 63),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z1074 u81 81),Z2062,Z3337⟩,⟨Z349,(R Z1283 u81 81),Z2374,Z3738⟩,⟨Z652,(R Z1498 u125 125),Z2710,Z3896⟩,⟨Z818,Z1893,Z2966,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1120 82),(R u105 (R u98 Z2151 98) 105),Z3488⟩,⟨Z405,(R u82 Z1329 82),Z2448,Z3784⟩,⟨Z681,Z1545,Z2768,Z3939⟩,⟨Z937,(R u98 Z1937 98),(R Z3017 u114 114),Z4136⟩⟩,⟨⟨Z282,(R Z1176 u95 95),(R Z2300 u61 61),Z3560⟩,⟨Z518,Z1398,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3829⟩,⟨Z725,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u119 Z2837 119) 127),Z3969⟩,⟨(R u18 Z972 18),(R u119 (R u99 Z1990 99) 119),(R Z3199 u61 61),(R u18 Z972 18)⟩⟩,⟨⟨Z319,Z1242,Z2348,Z3633⟩,⟨Z622,Z1447,Z2653,Z3860⟩,⟨Z781,(R u98 Z1837 98),(R Z2884 u55 55),Z4048⟩,⟨Z1027,Z2039,(R u63 Z3266 63),Z1027⟩⟩⟩,⟨⟨⟨Z146,(R u18 Z1082 18),(R u105 Z2096 105),Z3385⟩,⟨Z357,(R u18 Z1290 18),Z2378,Z3747⟩,⟨Z657,Z1507,(R (R Z2724 u55 55) u61 61),(R (R Z3903 u32 32) u96 96)⟩,⟨(R Z829 u96 96),(R Z1901 u97 97),(R Z2989 u50 50),Z4108⟩⟩,⟨⟨(R u1 Z213 1),Z1141,Z2235,Z3496⟩,⟨(R u65 Z437 65),Z1355,Z2459,Z3791⟩,⟨Z701,(R Z1549 u96 96),Z2787,(R (R Z3946 u32 32) u96 96)⟩,⟨Z949,(R u98 Z1944 98),(R Z3092 u59 59),Z4153⟩⟩,⟨⟨(R Z298 u66 66),Z1192,(R u105 Z2320 105),Z3579⟩,⟨Z565,Z1414,Z2598,Z3833⟩,⟨Z747,(R u107 (R u99 Z1789 99) 107),(R u127 (R u119 Z2846 119) 127),Z3976⟩,⟨(R u82 Z997 82),(R u119 (R u99 Z2003 99) 119),Z3222,(R u82 Z997 82)⟩⟩,⟨⟨Z329,Z1254,Z2358,Z3641⟩,⟨Z630,Z1464,Z2665,Z3873⟩,⟨Z788,Z1854,Z2897,Z4055⟩,⟨Z1039,Z2045,(R u63 Z3272 63),Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
