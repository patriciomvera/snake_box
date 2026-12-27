import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2576423 : Store4 := (node (node (node (node (node (lf 1138823) (lf 16443154611) (lf 843863) (lf 1138823)) (node (lf 6493974569610265067656) (lf 56630687948871) (lf 10469507100) (lf 6493974569610265067656)) (node (lf 17044175241230) (lf 5839151127) (lf 15369420854) (lf 17044175241230)) (node (lf 129205167038635) (lf 136904835915945) (lf 16241279066) (lf 129205167038635))) (node (node (lf 11208417415) (lf 16711590041) (lf 2048222) (lf 11208417415)) (node (lf 99516339626131) (lf 99740291179273090748661770) (lf 639006) (lf 99516339626131)) (node (lf 53330676293649) (lf 50583642390554) (lf 131953878499386) (lf 53330676293649)) (node (lf 15906250925) (lf 1126029114627145898) (lf 15436054630) (lf 15906250925))) (node (node (lf 11476787339) (lf 1126003273486385306) (lf 9664315408) (lf 11476787339)) (node (lf 119307280490633) (lf 62128917192783) (lf 1335374) (lf 119307280490633)) (node (lf 1482925) (lf 123710025212113) (lf 1597526) (lf 1482925)) (node (lf 35737416622097) (lf 132507057856689) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 43433863553039) (lf 1630403) (lf 10201071640) (lf 43433863553039)) (node (lf 121506572230805) (lf 116562394103954) (lf 15369355310) (lf 121506572230805)) (node (lf 11879653543) (lf 1908965) (lf 16241279054) (lf 11879653543)) (node (lf 63225878470707) (lf 1126034063570387122) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 1204363) (lf 12685058197) (lf 16712114409) (lf 1204363)) (node (lf 7674638256168252850312) (lf 14027399367) (lf 123155772080156) (lf 7674638256168252850312)) (node (lf 35736342749213) (lf 53332287348821) (lf 133053121708086) (lf 35736342749213)) (node (lf 129204361715851) (lf 9150634525732254580904) (lf 126458870415456) (lf 129204361715851))) (node (node (lf 84122371432583) (lf 1531963) (lf 3318163) (lf 84122371432583)) (node (lf 954862087250813074) (lf 14832738507) (lf 1875998) (lf 954862087250813074)) (node (lf 123705863905425) (lf 53332555816989) (lf 639040) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 132507057873069) (lf 16107143280) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 68723839311931) (lf 15369109520) (lf 13624500363)) (node (lf 1269787) (lf 62128917192777) (lf 15704809578) (lf 1269787)) (node (lf 1368103) (lf 1013431976714764496) (lf 15705071722) (lf 1368103)) (node (lf 97318524526737) (lf 132506990739632) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 79174434898054) (lf 11953940565911115726914) (lf 10201284632) (lf 79174434898054)) (node (lf 121508719730837) (lf 14832804051) (lf 133052584837166) (lf 121508719730837)) (node (lf 1450153) (lf 128108608643239) (lf 15033172054) (lf 1450153)) (node (lf 133603213615283) (lf 136905641320661) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 1597587) (lf 12282388631) (lf 16846315755) (lf 1597587)) (node (lf 14161191059) (lf 14564335817) (lf 136349911810076) (lf 14161191059)) (node (lf 35736342749201) (lf 123709622493337) (lf 13087752250) (lf 35736342749201)) (node (lf 8633913990596238000266) (lf 59380809154602) (lf 15436914790) (lf 8633913990596238000266))) (node (node (lf 900812294115631238) (lf 103916399648939) (lf 85771570872336) (lf 900812294115631238)) (node (lf 47830836387863) (lf 14027432077) (lf 16241279006) (lf 47830836387863)) (node (lf 1466531) (lf 123709890863261) (lf 1876032) (lf 1466531)) (node (lf 25841342136334) (lf 1067481769849749676) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 95118293049483) (lf 103916399599773) (lf 133050571571216) (lf 95118293049483)) (node (lf 50031738740763) (lf 132506252353737) (lf 100067235512366) (lf 50031738740763)) (node (lf 127004935774343) (lf 1013430876934635680) (lf 1597564) (lf 127004935774343)) (node (lf 132503030849681) (lf 1990771) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 79724190736521) (lf 1679561) (lf 131951596797976) (lf 79724190736521)) (node (lf 8117414157133615939732) (lf 16443449557) (lf 12214337590) (lf 8117414157133615939732)) (node (lf 1908905) (lf 1044962122311188646) (lf 16107044950) (lf 1908905)) (node (lf 133602945163411) (lf 1117027413064843444) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 11208302727) (lf 16711606453) (lf 68727262249052) (lf 11208302727)) (node (lf 12013756563) (lf 15638012041) (lf 12214255646) (lf 12013756563)) (node (lf 35736342732825) (lf 136904298930329) (lf 123157785346106) (lf 35736342732825)) (node (lf 11611234445) (lf 1126029664987136202) (lf 16644874360) (lf 11611234445))) (node (node (lf 10403029131) (lf 138001260109995) (lf 100065222246416) (lf 10403029131)) (node (lf 100615582834823) (lf 43985767317518) (lf 12215148598) (lf 100615582834823)) (node (lf 1482915) (lf 53332488683552) (lf 16241279040) (lf 1482915)) (node (lf 96768768688270) (lf 62129655578672) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 918828891648401546) (lf 4362567712) (lf 10200793112) (lf 918828891648401546)) (node (lf 102265051635858) (lf 1008921229187940496) (lf 11677581358) (lf 102265051635858)) (node (lf 127005875298439) (lf 8929260084949279064226) (lf 1876046) (lf 127005875298439)) (node (lf 1080961229026328720) (lf 138005018599603) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 114910844559503) (lf 1876173) (lf 10469228572) (lf 114910844559503)) (node (lf 17044242358287) (lf 16443416725) (lf 12214517814) (lf 17044242358287)) (node (lf 102816082665643) (lf 136905372803303) (lf 15033172058) (lf 102816082665643)) (node (lf 8929061900174174208146) (lf 991287) (lf 8929061900174174208146) (lf 8929061900174174208146))))) (node (node (node (node (lf 1204359) (lf 1548469) (lf 843831) (lf 1204359)) (node (lf 7674566190327676371080) (lf 127007083520135) (lf 10469621788) (lf 7674566190327676371080)) (node (lf 1318945) (lf 5839052823) (lf 126456051843126) (lf 1318945)) (node (lf 129204227498123) (lf 136905372803273) (lf 16643981402) (lf 129204227498123))) (node (node (lf 13355901063) (lf 16711491737) (lf 3227973) (lf 13355901063)) (node (lf 99516339658901) (lf 129206375243915) (lf 704542) (lf 99516339658901)) (node (lf 88521223381137) (lf 50033282596890) (lf 136351925076026) (lf 88521223381137)) (node (lf 12684992653) (lf 1941613) (lf 131957099724906) (lf 12684992653))) (node (node (lf 13624270987) (lf 1126002723126591642) (lf 9664380944) (lf 13624270987)) (node (lf 14563877013) (lf 53331750412305) (lf 1335382) (lf 14563877013)) (node (lf 1876141) (lf 123710025212065) (lf 1597530) (lf 1876141)) (node (lf 62126769446959) (lf 132507057660081) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 43433863667727) (lf 1663171) (lf 13087473688) (lf 43433863667727)) (node (lf 103914386186381) (lf 133055068520594) (lf 126455514972206) (lf 103914386186381)) (node (lf 1384615) (lf 1941733) (lf 16643981390) (lf 1384615)) (node (lf 102816619602099) (lf 1126033512673722546) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 16712114393) (lf 1335435)) (node (lf 7674638256168252833928) (lf 14564270279) (lf 15369207836) (lf 7674638256168252833928)) (node (lf 18144022437905) (lf 53332287348761) (lf 136351656640566) (lf 18144022437905)) (node (lf 129205167022219) (lf 9150666052578913616040) (lf 128657893703776) (lf 129205167022219))) (node (node (lf 110510650499207) (lf 32989308665882) (lf 3309941) (lf 110510650499207)) (node (lf 954862087519248530) (lf 15906480331) (lf 15435874334) (lf 954862087519248530)) (node (lf 123156108116120) (lf 68725718605853) (lf 704576) (lf 123156108116120)) (node (lf 1433647) (lf 130307900154029) (lf 136355683172466) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 68723570860061) (lf 126453501706256) (lf 7453250302387237781643)) (node (lf 32437673631771) (lf 132506252353741) (lf 16241680498) (lf 32437673631771)) (node (lf 100617059377319) (lf 1013431976714764448) (lf 16107724912) (lf 100617059377319)) (node (lf 132503030849709) (lf 132506990543024) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 95667176464522) (lf 1646787) (lf 123155503644696) (lf 95667176464522)) (node (lf 121508719730829) (lf 16443416787) (lf 136351119769646) (lf 121508719730829)) (node (lf 11879653513) (lf 128108608413863) (lf 1876054) (lf 11879653513)) (node (lf 133602810945683) (lf 136905641320629) (lf 133602810945683) (lf 133602810945683)))) (node (node (node (lf 873787397950750854) (lf 12282290327) (lf 16846315707) (lf 873787397950750854)) (node (lf 10403111059) (lf 15638077641) (lf 10469998620) (lf 10403111059)) (node (lf 53328528793617) (lf 136903762026649) (lf 12482887738) (lf 53328528793617)) (node (lf 8633913991695749628042) (lf 58830449360938) (lf 15705350250) (lf 8633913991695749628042))) (node (node (lf 900812294652502150) (lf 103916399648923) (lf 9663922192) (lf 900812294652502150)) (node (lf 47832447000599) (lf 15906611405) (lf 16643981342) (lf 47832447000599)) (node (lf 1859747) (lf 121510263619740) (lf 15435874368) (lf 1859747)) (node (lf 97318524510375) (lf 1080994217999302828) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 112711552835723) (lf 103916332548268) (lf 136349106503696) (lf 112711552835723)) (node (lf 102814874558611) (lf 123709085524113) (lf 102266258800686) (lf 102814874558611)) (node (lf 100617059360903) (lf 1859683) (lf 704590) (lf 100617059360903)) (node (lf 132503030833297) (lf 138005152948451) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 97316511015053) (lf 1745097) (lf 133051108442136) (lf 97316511015053)) (node (lf 8117414157133615939724) (lf 14564368533) (lf 12214362166) (lf 8117414157133615939724)) (node (lf 15637749897) (lf 127558852591782) (lf 16241279062) (lf 15637749897)) (node (lf 133603213598867) (lf 991347) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 10134610055) (lf 12282306713) (lf 68727262249020) (lf 10134610055)) (node (lf 14161240211) (lf 8560262142083443769480) (lf 12482723870) (lf 14161240211)) (node (lf 35736342732817) (lf 136903761928345) (lf 15369453626) (lf 35736342732817)) (node (lf 15906218155) (lf 1126029664987136170) (lf 1876092) (lf 15906218155))) (node (node (lf 11476770955) (lf 846779546229620890) (lf 102264245534736) (lf 11476770955)) (node (lf 83573018345606) (lf 43985767284750) (lf 12483584058) (lf 83573018345606)) (node (lf 1417385) (lf 53332488618016) (lf 16643981376) (lf 1417385)) (node (lf 96768768655502) (lf 62129655382064) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 1171471) (lf 35738154827808) (lf 95667712540696) (lf 1171471)) (node (lf 102265051635850) (lf 1080978823225868432) (lf 11677646894) (lf 102265051635850)) (node (lf 6715398561535624495238) (lf 8929278099347788546210) (lf 15435874382) (lf 6715398561535624495238)) (node (lf 1080961229026295952) (lf 133605898215603) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 114908697043081) (lf 1876181) (lf 95667980976156) (lf 114908697043081)) (node (lf 17594266632214) (lf 9003002018649834406036) (lf 12214550582) (lf 17594266632214)) (node (lf 96218878664843) (lf 132506789404873) (lf 1876058) (lf 96218878664843)) (node (lf 7852236853) (lf 942183) (lf 7852236853) (lf 7852236853))))) (node (node (node (node (lf 1335431) (lf 1482901) (lf 712759) (lf 1335431)) (node (lf 7674638247921714299016) (lf 126457260597442) (lf 10469687324) (lf 7674638247921714299016)) (node (lf 18144022470681) (lf 396364601467912214) (lf 128655075131446) (lf 18144022470681)) (node (lf 102816082649227) (lf 136905372803241) (lf 1015898) (lf 102816082649227))) (node (node (lf 13356032135) (lf 100067639099544) (lf 3293509) (lf 13356032135)) (node (lf 117108525703317) (lf 112163810721930) (lf 737310) (lf 117108525703317)) (node (lf 123705863938201) (lf 1810525) (lf 12483264570) (lf 123705863938201)) (node (lf 15906349229) (lf 68727060930667) (lf 136355146301546) (lf 15906349229))) (node (node (lf 11476885643) (lf 1548349) (lf 9664413712) (lf 11476885643)) (node (lf 14563877001) (lf 62127843434513) (lf 1335386) (lf 14563877001)) (node (lf 1876149) (lf 123710025179345) (lf 1876163) (lf 1876149)) (node (lf 62125695688721) (lf 132506789224625) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 1728707) (lf 10201186328) (lf 96216999387275)) (node (lf 121506572230797) (lf 7852466261) (lf 128654538260526) (lf 121506572230797)) (node (lf 11342766217) (lf 2007269) (lf 1015886) (lf 11342766217)) (node (lf 133602945179827) (lf 2007157) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 1597579) (lf 1499191) (lf 16712016089) (lf 1597579)) (node (lf 10403094675) (lf 15638012103) (lf 126454307012636) (lf 10403094675)) (node (lf 35736342749209) (lf 66526426882073) (lf 12214829110) (lf 35736342749209)) (node (lf 6862972516324592599178) (lf 59380809351242) (lf 136354475212896) (lf 6862972516324592599178))) (node (node (lf 92919001391241) (lf 32989308600346) (lf 3252619) (lf 92919001391241)) (node (lf 1237015) (lf 13758980237) (lf 15704342558) (lf 1237015)) (node (lf 1368227) (lf 68725987057693) (lf 737344) (lf 1368227)) (node (lf 26391433527310) (lf 132507057627309) (lf 16644014200) (lf 26391433527310))) (node (node (lf 86321394720907) (lf 68723839311901) (lf 128652524994576) (lf 86321394720907)) (node (lf 50029859676187) (lf 123709085556881) (lf 16644333688) (lf 50029859676187)) (node (lf 127005338443943) (lf 1013431976714698912) (lf 16241942642) (lf 127005338443943)) (node (lf 97318524493969) (lf 132506722107568) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 95667176464518) (lf 1679555) (lf 126454038577176) (lf 95667176464518)) (node (lf 6936696433977169445004) (lf 14295916693) (lf 11677958190) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 127558852821190) (lf 15435874390) (lf 15637815465)) (node (lf 102816619585683) (lf 134706483601589) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 9597689991) (lf 100617260679318) (lf 16846250171) (lf 9597689991)) (node (lf 12013723795) (lf 14027399305) (lf 1335326) (lf 12013723795)) (node (lf 53330676293663) (lf 136904298930377) (lf 12482953274) (lf 53330676293663)) (node (lf 11879686315) (lf 130307900137643) (lf 16108003440) (lf 11879686315))) (node (node (lf 5033385995) (lf 103916399583387) (lf 10939924496) (lf 5033385995)) (node (lf 47832447049751) (lf 15906480269) (lf 1015838) (lf 47832447049751)) (node (lf 1384611) (lf 1835231) (lf 15704342592) (lf 1384611)) (node (lf 96218744414351) (lf 1974385) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 95118293082253) (lf 103915929829532) (lf 9664692240) (lf 95118293082253)) (node (lf 102814874558603) (lf 132505178546321) (lf 11677466670) (lf 102814874558603)) (node (lf 127005875364007) (lf 133606435250403) (lf 737358) (lf 127005875364007)) (node (lf 132503030800529) (lf 134706483716275) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 114908697059469) (lf 1876169) (lf 136349643374616) (lf 114908697059469)) (node (lf 8117414155484147122316) (lf 16443482325) (lf 13087719478) (lf 8117414155484147122316)) (node (lf 1400875) (lf 127008761233574) (lf 16643981398) (lf 1400875)) (node (lf 6863008549520194945170) (lf 991335) (lf 6863008549520194945170) (lf 6863008549520194945170)))) (node (node (node (lf 11208351879) (lf 16711606441) (lf 68726725247036) (lf 11208351879)) (node (lf 14161436819) (lf 1663051) (lf 524318) (lf 14161436819)) (node (lf 35736342700049) (lf 50583642456138) (lf 126456320278586) (lf 35736342700049)) (node (lf 12685025453) (lf 1062978719843958954) (lf 133056342933606) (lf 12685025453))) (node (node (lf 13624254603) (lf 1126003273486450858) (lf 9664200720) (lf 13624254603)) (node (lf 100065759912082) (lf 43435675926542) (lf 1335360) (lf 100065759912082)) (node (lf 1482921) (lf 53332220182560) (lf 1015872) (lf 1482921)) (node (lf 96218677297294) (lf 62129386946608) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 25840603766799) (lf 4362469408) (lf 100065759117336) (lf 25840603766799)) (node (lf 102264984453258) (lf 1728595) (lf 11677679662) (lf 102264984453258)) (node (lf 8486285992611741450374) (lf 958565) (lf 15704342606) (lf 8486285992611741450374)) (node (lf 1080961228892078224) (lf 1126034063570518226) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 114910844559501) (lf 1026937276964864194) (lf 100066027552796) (lf 114910844559501)) (node (lf 17594266632206) (lf 5973401683) (lf 123157516910646) (lf 17594266632206)) (node (lf 129204361732267) (lf 132506789404841) (lf 15435874394) (lf 129204361732267)) (node (lf 1482931) (lf 942167) (lf 1482931) (lf 1482931))))) (node (node (node (node (lf 1597575) (lf 2007221) (lf 136905641238745) (lf 1597575)) (node (lf 7674638256168252850316) (lf 109964519030918) (lf 10469720092) (lf 7674638256168252850316)) (node (lf 18144022470673) (lf 1777753) (lf 131953610063926) (lf 18144022470673)) (node (lf 129205167055019) (lf 8855486620552901755048) (lf 15369764960) (lf 129205167055019))) (node (node (lf 7305658333200028598407) (lf 136351522816152) (lf 3244363) (lf 7305658333200028598407)) (node (lf 810733705035423890) (lf 14027432139) (lf 15033171998) (lf 810733705035423890)) (node (lf 123705863938193) (lf 68725987057755) (lf 1597504) (lf 123705863938193)) (node (lf 15906218125) (lf 132507057873101) (lf 136355548954736) (lf 15906218125))) (node (node (lf 13624369291) (lf 35738222026781) (lf 123154966773776) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 62128917192781) (lf 15436374118) (lf 7969714099905612644488)) (node (lf 1026919682631073954) (lf 123710025113761) (lf 15436636262) (lf 1026919682631073954)) (node (lf 62126769446929) (lf 132506990739664) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 1859779) (lf 10201251864) (lf 96216999387271)) (node (lf 121506572181645) (lf 14564368595) (lf 131953073193006) (lf 121506572181645)) (node (lf 15637749927) (lf 128108608643271) (lf 737366) (lf 15637749927)) (node (lf 102816485367955) (lf 112434528969722038816768052) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 1335443) (lf 12282388647) (lf 136905574121688) (lf 1335443)) (node (lf 12013707411) (lf 13490512009) (lf 131951865233436) (lf 12013707411)) (node (lf 53328528793625) (lf 136904298930389) (lf 12482773050) (lf 53328528793625)) (node (lf 8633859947400709554314) (lf 59380809351210) (lf 15033401440) (lf 8633859947400709554314))) (node (node (lf 110511187435657) (lf 32438948806682) (lf 83572547584016) (lf 110511187435657)) (node (lf 30238650343447) (lf 15906513101) (lf 16107044894) (lf 30238650343447)) (node (lf 1400995) (lf 123709890928797) (lf 15033172032) (lf 1400995)) (node (lf 26391433494542) (lf 1080994218402152652) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 95117487743115) (lf 103916399665309) (lf 131951059927056) (lf 95117487743115)) (node (lf 50031738724379) (lf 132505178579089) (lf 1335420) (lf 50031738724379)) (node (lf 127005875314855) (lf 1013431976446263456) (lf 16644595832) (lf 127005875314855)) (node (lf 132503030849705) (lf 1085497268139327664) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 95667109314694) (lf 1745091) (lf 128653061865496) (lf 95667109314694)) (node (lf 8117288054694580748428) (lf 14832836821) (lf 102266795671606) (lf 8117288054694580748428)) (node (lf 1384585) (lf 127558852821158) (lf 15704342614) (lf 1384585)) (node (lf 133603213631667) (lf 1103514964915290292) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 10134560903) (lf 12282405017) (lf 68726792364093) (lf 10134560903)) (node (lf 14161207443) (lf 15638143177) (lf 11677319198) (lf 14161207443)) (node (lf 18143888220177) (lf 123709622395033) (lf 12482986042) (lf 18143888220177)) (node (lf 12684992683) (lf 138004481728683) (lf 16242221170) (lf 12684992683))) (node (node (lf 9597722763) (lf 102816351084699) (lf 95667175669776) (lf 9597722763)) (node (lf 100615582834835) (lf 43985767317574) (lf 11678277678) (lf 100615582834835)) (node (lf 1417379) (lf 1843297) (lf 16107044928) (lf 1417379)) (node (lf 96768768688294) (lf 62129655578704) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 112710479126669) (lf 4362567728) (lf 85772107743256) (lf 112710479126669)) (node (lf 85772310036618) (lf 132506252353681) (lf 13087653934) (lf 85772310036618)) (node (lf 127005338427527) (lf 8634112179769926238370) (lf 15033172046) (lf 127005338427527)) (node (lf 1080961229026328744) (lf 134706483585203) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 114908697059465) (lf 1745101) (lf 10201563160) (lf 114908697059465)) (node (lf 8117414157133615890572) (lf 14832803989) (lf 12214452278) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 1908841) (lf 1015894) (lf 58827831894059)) (node (lf 8929043885775664726162) (lf 991319) (lf 8929043885775664726162) (lf 8929043885775664726162)))) (node (node (node (lf 13355835527) (lf 16711606425) (lf 2056415) (lf 13355835527)) (node (lf 86321931657363) (lf 58829979639883) (lf 1597470) (lf 86321931657363)) (node (lf 53330676293657) (lf 50583642456090) (lf 128655343566906) (lf 53330676293657)) (node (lf 11879686285) (lf 1126029664986939562) (lf 136354877866086) (lf 11879686285))) (node (node (lf 10403045515) (lf 1126003273486450842) (lf 13087408144) (lf 10403045515)) (node (lf 100065759912070) (lf 1712209) (lf 1597603) (lf 100065759912070)) (node (lf 1876137) (lf 123710025212121) (lf 1597518) (lf 1876137)) (node (lf 1450033) (lf 132507057856721) (lf 1450033) (lf 1450033))) (node (node (lf 43432789811215) (lf 614467) (lf 102264782405656) (lf 43432789811215)) (node (lf 103914654638235) (lf 133604958691475) (lf 123156980039726) (lf 103914654638235)) (node (lf 8486322021408760414342) (lf 1876195) (lf 16107044942) (lf 8486322021408760414342)) (node (lf 1466419) (lf 1126034063570518194) (lf 1466419) (lf 1466419))) (node (node (lf 114910844690577) (lf 1630279) (lf 102265050841116) (lf 114910844690577)) (node (lf 17594266599438) (lf 5973401623) (lf 12214640694) (lf 17594266599438)) (node (lf 102815948431499) (lf 136904835915977) (lf 16107044954) (lf 102815948431499)) (node (lf 12685058227) (lf 942135) (lf 12685058227) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16be0e281c709a9 0x16bc21b81c30879 0x16c61aa836c8b5f 0xef22d9c1150679) (w 0x99c1cc45b5838e 0x59c1c545b784c6 0x16ee0c381bc8b73 0x9722dec0c90481)) (q (w 0xfdc2b645bf8386 0x10042ba45c187ea 0x3f22e0c5c10b3e 0xfdc26d45c381a2) (w 0x101428545c589d6 0xfe427c45c787ee 0x6b22e3c5c70aea 0x44422345c982ee))) (q (q (w 0x7cc00945cb822a 0x92412b45cd8262 0x174610383f08b9f 0xe7a2e9c0190065) (w 0x7d22eac1b90086 0x92412c45d783fa 0x176e0aa836e8bb3 0x17762a084c30025)) (q (w 0x4a2efc2d1069d 0x4a262c543098a 0x4a25ec527097a 0x6da25dc5110976) (w 0x2406c45e182aa 0xfdc2d640d981b6 0x101427840db8aee 0x101425145e38a56)))) (q (q (q (w 0x12e400945e58932 0x101428644b989ea 0x17a60aa82148bcf 0x16362b483f70b19) (w 0x130e2b584c3028d 0x133e2cd84cf028d 0x17ae28a83f70a45 0x17b625183f70965)) (q (w 0x6f22f7c3190b8d 0xd941ef45f1807e 0x8fc022823c8be7 0x10540c3839e8beb) (w 0x14ac1fe85388bef 0x17ee1aa839a8bf3 0x2aa2fec35507c5 0x2ae10482f701d2))) (q (q (w 0x6f2074c15506e5 0x91c249420982aa 0x99c1ba45ff8492 0x17c4120460184c2) (w 0x4a2f8c41f030a 0x4a301c4b709ae 0xf72260c53f0982 0x572302c35f06ca)) (q (w 0xfec2b9415d825a 0xa5c1e646078802 0xe7c1ad46098522 0x15e2305c00d008e) (w 0x1836244858f0656 0x183e0cb81a5073d 0x18461b182af0765 0xe3a309c24d04b1))))) (q (q (q (q (w 0xe9420c4615874a 0x18661b183b08c2f 0x186e0fe8203047d 0x106a30ec3a50839) (w 0x6540c8461f87ca 0x188e0df825a8c43 0x972312c24504b1 0x5dc2754627837e)) (q (w 0xd7c1ac46298a46 0x11c1d043598266 0x10c1d0462b808a 0x70c1dd462d8082) (w 0x65c0ce81b88c5f 0x139c0e0844e8c63 0x18d60d581c30c67 0xeea319c5af0c65))) (q (q (w 0x58c0ae43bb874a 0x18e612584808c6f 0xf1c1e5816d0711 0x18ee18a827c8713) (w 0xfba31ec13b044d 0x76231fc40f040e 0xe1a0ecc1db0276 0xe320edc40f02e2)) (q (w 0x10541cc464186a6 0x191631b82148c87 0x9f209ac1350025 0xd9431f464785a2) (w 0x7bc10a4649881e 0x19360e281ae8c97 0xd2a327c1ef0485 0x1072328c34d0522)))) (q (q (q (w 0xd7c1ab46538656 0xbd617a83dc86af 0x3ea32ac171081d 0x7bc1f146578162) (w 0x92411546598826 0xa4c14483728cb7 0xd2c09382da8cbb 0x197e13b82730692)) (q (w 0xe321d8c2b30761 0xde41e64661874a 0x199606880fa8cc7 0x9f2333c0d10641) (w 0x18ea334c3170622 0xb2c323463b861e 0xa7c06683208c8f 0xf1c0d083b08cd7))) (q (q (w 0xa7c1c943b1879a 0x4c0bd81468727 0x3f2336c157029a 0x104c210466f80be) (w 0x10bc08384568ce3 0x21c00a80328ce7 0x7bc1ef46758116 0x5841e683b28cef)) (q (w 0xf8c107815b0276 0xa3414482e106de 0x10441cd828704e6 0xea41c5467986aa) (w 0x19ee1f683e9028e 0x9f433d820f07bd 0xb8233ec1670822 0x8041f8467f89ae)))))) (q (q (q (q (q (w 0x19fc340c3dd07c6 0x56c33e827306fe 0x12dc1b6837502ce 0xd5420884d709c2) (w 0xe841cd82a30cf2 0x104426b84e1096e 0x7d2151c00906aa 0xf741f1818b07da)) (q (w 0x104425b83550546 0xb0c15c46798012 0x17c07f42c380be 0x7f41d481468cfb) (w 0x134233fc65503b6 0x19e633c84e30806 0x43c19c832709d9 0x116c08786568d07))) (q (q (w 0xfa41f0867f0626 0x1a1620884e1096e 0xdba343c0b501f5 0x1a2e0a7868986fa) (w 0x60c1f681470766 0x12dc1aa82a307ba 0x1a3613b841109c2 0x136a347c3270671)) (q (w 0x1a34348c4e30802 0xfd427546798cf2 0x1a12346c3e907eb 0x18ec26f849701a2) (w 0xf8433f84d704ee 0x10441f483dd06aa 0x137425b84e109b6 0xfa41f085cd09a6)))) (q (q (q (w 0x1a1626b86790822 0x13ae34283f909d5 0xe842e6819b0319 0xf82342c41107c6) (w 0x13ac26881f10d1a 0x1044342835509c6 0x12dc26b86790026 0x9dc26b8679054a)) (q (w 0x1374341849689d7 0x18ec18984df08b6 0xfa41f0867f060e 0x104426b84e1096e) (w 0xfd627183f504ee 0x51c1d981510d11 0x19e6012836e82a3 0x54409d867b06da))) (q (q (w 0x10441aa83dd07da 0x12dc27583f504ee 0x104421043ed89c2 0x13ae15f833a87eb) (w 0x63233dc18b0b99 0xada33fc1f50012 0x47c19c42b78502 0x1a161f284188d07)) (q (w 0x19fa344c377076d 0xdbc012814f0cf6 0x51c1f8838106da 0xf741f183a10402) (w 0xaac1d5869106aa 0x138425b83ed04fa 0xc7a1f6c41109ae 0xc2c341467f81a2))))) (q (q (q (q (w 0xdba185c45b09aa 0x1a361c0868382c6 0xfac13e83ab028d 0x6341d0469385d6) (w 0x1a5e0a7836e8d2b 0x7941ef46998702 0x108c134469b87d6 0xdb41c086928847)) (q (w 0xc04e828707be 0xa8a349c3550822 0x66c1d082a50002 0x1a4c17082770766) (w 0xfb434883550822 0x1a4e25b84e109ae 0xdb41b78025050d 0xdb42dc83748d3b))) (q (q (w 0x1a7e068822c8b73 0x4ec170827702a1 0xa1c1c58003027a 0xfb426b84b70d3a) (w 0x1a441aa86930b72 0xde4207469389c2 0x1a5615286948d43 0x4143815b06e9)) (q (w 0x51c0f281e90d2a 0xd54208869d06fa 0xe9c13e82eb07be 0x138425b86930752) (w 0xd541f6841109ae 0x34411743ed8d22 0x49c21b422f89a6 0x1a5605480ee8d27)))) (q (q (q (w 0xafc162869306a1 0x9a621282688d27 0xae2212c2cf0795 0x12415246a380be) (w 0x1a9e1cd83990d4b 0x1a9626b82770d49 0xe040a38181045d 0x1374340869d092e)) (q (w 0x5d426b84e10d4a 0xe641ee820103be 0x1a442fd835507c6 0x8be25b83ed0822) (w 0xd6225bc379078d 0x5942e9435984ce 0xd5e099835682cb 0x56a0fcc13103f1))) (q (q (w 0x994170415b825a 0xfbe1b283ee85c3 0xa121adc13306b5 0x984143428584c2) (w 0x7de09881f6850f 0x6420c6c12f0319 0x4bc0c74191825e 0xa9613182a4831f)) (q (w 0x57a171c26505c5 0x4c40fa415f825a 0x17461b285d083eb 0x64a1f8c36507e1) (w 0xd841c34193825e 0xe2e1b0838a870f 0xeba1d9c3630765 0x4c42eb43af86c6))))))) (q (q (q (q (q (q (w 0x175e09786208ba7 0xa822fdc4110bf5 0xd741f3425f84be 0xd76197865e8543) (w 0x182a1f3c12f0cd9 0x140a8460b8266 0x108e216842282a3 0x4a134c42904d1)) (q (w 0x4e4009412d825a 0x4ce09980128273 0x4a097c12f0025 0x4dc00941318262) (w 0x10a624a8012826f 0x4a216c4c70025 0x133400944958996 0x13262648012898f))) (q (q (w 0x51a009c4350025 0x2c0a34005800a 0x3e00781468017 0xd5a0a3c4bf028d) (w 0xd7c1ad443584ce 0x4ce133813286b7 0x10a20a3c545028d 0x151c2164429893e)) (q (w 0x12562a68494885b 0x132225fc54f098d 0x10fc00944c78a92 0x1326022860a8027) (w 0x542265c1130cdd 0x5640fa415186c6 0x151604e82e0899b 0x2741ef84090ba1)))) (q (q (q (w 0x1a74152827705c2 0xd542fd83990092 0x10441f6822f0d22 0xa7c15b422f89ae) (w 0x2c0028130856f 0x182e06886568a9b 0x63a310c29f0639 0x65c0c7465f808a)) (q (w 0x26c336c243047e 0x92412d46a58012 0x1aae068822a8d53 0xf8a17ac2e905e9) (w 0x11ea356c3df05d6 0xc9419886af8cd6 0x1ac626e849709b2 0xa7c33046b389ca))) (q (q (w 0xf340d086188d6b 0x1a2420746b7878e 0x1ae601d80ee8d13 0x139427383530cc1) (w 0x92e12586528cc3 0xd74329c63b0b89 0x139c1d2824b08f6 0x104c27684dd09a6)) (q (w 0x135c270827d0842 0x1a821aec22f09ca 0x1af62e286bb87d2 0x9f4348835d0ca6) (w 0x1aba1aec4d709c2 0x1a22329c325065e 0x139c1d285c507d2 0xcac335468989ca))))) (q (q (q (q (w 0x1a24349847b0cd7 0x138413e84e70ca6 0x137426c849709ae 0x1a4435e822f09ca) (w 0x13b426b84e104fa 0x13b420b83208ca7 0x7bc26980d10456 0x77c20284d1071a)) (q (w 0xbc41ee83e106a6 0x137414f865305ce 0x107c26d84d9092e 0x138426b827d06ba) (w 0xd421aec22f09ca 0x17c21b82cd024e 0x19ac23d86930572 0xa7c24b835d0d62))) (q (q (w 0x105e11784e509b2 0x19f2269c09705c1 0x116c21b86538162 0x11ec22dc125024e) (w 0x1acc1a881030cd6 0x125c20b84e70596 0x13941ae84db09b2 0xb143514417845e)) (q (w 0x1a261a986b48cd7 0xcc416681270699 0x1034330869c8d27 0x1714272829f09ae) (w 0x105c117869109b2 0x198631383ca882f 0x2c00780050c05 0x1a741d186408c07)))) (q (q (q (w 0xa7c2e28379078e 0x135c20b82cb09b2 0x8bc272835d0d22 0xde41d8422f89da) (w 0xde431183cc86bb 0x8be11784dc882f 0x1392311c30f0d75 0x66c1d946178c2e)) (q (w 0x7409646418742 0x13a41fe84da8d5f 0x3fa358c22f09d3 0xea41e446b38162) (w 0x334195831e8d7b 0x3cc04680a88d7f 0x138430146c181ee 0x1b0e13886a68c07))) (q (q (w 0x1b1620883550d01 0x962363c3550731 0x9c41d946c9822a 0x1b1c1d083ed0336) (w 0xa341b743ed86aa 0x4ec0ad46cb86ea 0x1b3e10583f08d9b 0xd32368c0d50481)) (q (w 0x2417046d38c8e 0x105421046d5854a 0x1a9604e86a48daf 0xeca36cc5b109c5) (w 0x1b6427246db8302 0xae415d829f0502 0xa4c144843700be 0x190a21bc2bf05a6)))))) (q (q (q (q (q (w 0x1ada272c3a10db6 0x8ba321c27106f6 0x13ac20b4437886e 0x13ae160833a882f) (w 0xdbc1b6802502b5 0x8540fe81f88db3 0x1b6e1c1827c83f3 0x1a722d9c3070b65)) (q (w 0x9f236ec36d0516 0x18fa18dc31b0626 0x180a36fc2730706 0xa4c31f460382d2) (w 0x7b410a46e184e6 0x1ac613986b08dc7 0xfbe1c3813d07dd 0x105a372c68d0db1))) (q (q (w 0x87c18546e78492 0x101426883270b8a 0xc2e26f84ed09b6 0x137226fc1ef047d) (w 0x7a41f0430b8616 0x15404046e987d6 0xf341d486028dd7 0x15141ef4603878e)) (q (w 0xdfc34846ed87ba 0x1714274830b045e 0x13b420886168d23 0xc54348840f07ca) (w 0x171418584e9045e 0xa941ca82a28ddf 0xd541f682830d4e 0x136c20084e30b62)))) (q (q (q (w 0x8bc1da827109ae 0x1bbc30b84e90616 0x1a4420783e509da 0xc2c274822f062a) (w 0x180c35b42a38b8a 0x191c1c1840f07d6 0x138426b82a309ce 0x8bc18a82710d62)) (q (w 0xa8e2e2830b09d2 0xd421f6c10308b5 0x136c24b83ed086e 0x11ec19285c5062a) (w 0x13a4185822f0656 0x136415184ed09ba 0xa8e0cd818c845f 0x5761c2837902b9))) (q (q (w 0x8fa185c21f0dc9 0x10ac15043ed812a 0x10640fd82e504d2 0x5a41e641fb883a) (w 0x6600c803084d3 0x8fa150c1f30485 0xde41b642e58b9a 0x10ae04980ba8833)) (q (w 0xd5a21bc3550b71 0xd5e0c381bb02ae 0xe8222dc1870485 0x70c12d447b86aa) (w 0xcc4197827c89af 0x3c00584b889b3 0x93c12044dd8a02 0x137600284dc89c3))))) (q (q (q (q (w 0xbc617882e707b9 0x6e2271c0670375 0x61c12044e783a2 0x13b61aa82f089d3) (w 0x6e22e2c66509dd 0xb9c17046038396 0x6ec2eb81bc8c2f 0x1a460c881b68baf)) (q (w 0x134a353c1d10375 0xaac15244d385ce 0x1372358c3a10736 0x7cc11f44dd8a02) (w 0x28406980f08ddf 0x3cc04680f68143 0x57e0b3815e8de3 0x190636383550c81))) (q (q (w 0x1bce0f483eb07bd 0x8f237ac14d036d 0x16237bc2410132 0x1be607780f10346) (w 0x3f2190c29f0641 0xfbc0ed46fb819a 0xa9c16c43ef8c7e 0x6740ff82548c7f)) (q (w 0x1bfe04a81308dfb 0xf8c1ee820103e9 0x1c0e0e386a88e03 0xdb41ba816702b5) (w 0xe8415183988e0b 0x10ee0e2843a8547 0x1c1e00e801f06e9 0xdba384c60904f9)))) (q (q (q (w 0x6a4005470b86f2 0xe6c15583a08e1b 0x16d616285b48557 0x10ca387c2f10dd9) (w 0x1102388c06100c6 0x110638884a100ba 0xef2142c285004d 0x18c07f4711858a)) (q (w 0x1c5607b80d68e27 0x14bc24e81130879 0x1c5e1d4839a8227 0x1c6627d84050acd) (w 0xe8412080470549 0x604155839b034a 0x174c32a81fd0a9a 0xd8413283df013a))) (q (q (w 0x174e1ee870f081e 0x1c3e29480630939 0x125238dc4130ba5 0x12562cb800b000a) (w 0x12ea38ec4a9001d 0x1c7e28d800b000a 0x14097812d036d 0x2a390c1470016)) (q (w 0x12391c4290952 0x1c7638e87230952 0x6e40db803f0d5d 0x1c7e007871e8d5f) (w 0x90411d841303ed 0x1abe37b86ae83ef 0x902390c00f0e41 0x1c8e0bc86af8d5e)))))))) (q (q (q (q (q (q (q (w 0x1c9624f84a90e42 0x14393c00f0979 0x1ca62988179030a 0x14c4002800b0e4d) (w 0xf7c35685d08e4f 0x1cb615786188e57 0x31a397c3c9079a 0x65c11f47318062)) (q (w 0x1b2c14347338486 0x1cde1aa83748e6b 0x8f239cc35506dd 0x58c0db473b8406) (w 0xba4170473d82d2 0x175a3a0c3e10e7f 0x1cea3a1c1bd02fa 0xca4249473b83fa))) (q (q (w 0x4b410a4745864e 0x1d2632383cc8e8f 0x1bba3a5c4150d61 0xcb42c246ef8826) (w 0x63a196c745090e 0x61c3a54745882a 0x9c413983328e97 0xcb6196860c8e9b)) (q (w 0xe3a306c74d0ca1 0x26c1f0465186a6 0x12b2377c6ef0826 0x61c397474f874a) (w 0x55c0dd4751836e 0xb4c13e47538e0e 0x840dd4755859a 0x72c38e47578036)))) (q (q (q (w 0x10441ac4759839e 0x1c921cec39f073a 0x68409d8141082a 0x5f438b4725834a) (w 0x101410f84988eb7 0x6423aec4a30bda 0x1c723afc1bb0082 0x31a3b0c1d303aa)) (q (w 0x191c3214763805e 0xf22321c27304d6 0xb5413e476586f2 0x5c414b838a8ecf) (w 0xc9c2524769881a 0xa5c14585b08ed7 0xa5e346871c8517 0x11e23b6c38106dd))) (q (q (w 0x92c0d381a501ea 0x92e25a83a30766 0xa9413b85450d01 0xd5402484110952) (w 0xa1c00182e08a8b 0xf8c35686c30edf 0x104424f83950a8a 0x1b54340454586aa)) (q (w 0x151415584a904e6 0xa1a361c3550822 0x1dce15287718002 0x10442a282ab0d86) (w 0x1dbc340454586aa 0x632361c3550822 0x5441e081e90376 0xe84363819b0c82))))) (q (q (q (q (w 0x104435682770e0e 0xa1c1b586c306aa 0x12a424f87710d3a 0x1bb20a8c54506aa) (w 0x10440a882730ba2 0x66c14b415186aa 0x9c436a86c70742 0xfac1f483550822)) (q (w 0x5441f4876f02a2 0x53433d818c8a8b 0x1c741c0836f004a 0x1b0e0a88355093e) (w 0x1b6401281f10851 0x4ec0be840906de 0x127c13e82ab0d86 0x5441f583e90952))) (q (q (w 0x1b0e1aa841107c6 0x7c43b8c4050931 0x1b0c14184a30852 0xd54208854507c6) (w 0xf7c0f287708a8b 0xa92361c41106aa 0x1d0c151876f04ee 0x1dc61aa841107ba)) (q (w 0x1c743b881ef0e35 0x9434e83810d86 0x128c21482830e0e 0x15141ee83df013a) (w 0x5441aa8411093e 0x103c1bf82868507 0x2400083dd0c2e 0xd5420881510506)))) (q (q (q (w 0x1b0e10786ca8a8b 0xaac2a283e904fa 0x79434c871d0306 0x54414184a9093e) (w 0x1c722a2c3550822 0xdfc34686e50e4a 0x19ec1cd82ab04fa 0x127c1f483eb03ea)) (q (w 0x41aa84110952 0x15140a882830012 0xd5420885450ba6 0xaac36a454582a2) (w 0x151435683e30742 0xa5a33dc3550822 0xf7c1f5867b0306 0x10440a882830a8a))) (q (q (w 0xdec13e415186aa 0x9c43204283874e 0x1ab41f582830716 0x1c1438e81e507be) (w 0x1240c481830d8e 0x1044254849f0002 0x16c41aa837502ce 0x55c0c6429782a2)) (q (w 0xf7c04e81e90852 0xdd40a0820707ba 0x104414b815106aa 0xbac20483f08a8b) (w 0xbae0a885b10a8a 0x274266c4cd0851 0x19ec17583de8cf7 0x1c740c08411052e)))))) (q (q (q (q (q (w 0xd541ba81670a8a 0x1c12175c1510b62 0xdd4266800303e2 0x133417583e2899b) (w 0x151438e817d0302 0xdd40b38411052e 0xa5e0a885b106aa 0x5040aa872503e9)) (q (w 0x10cc220864c85d7 0x524266862d010a 0x10441aa815106ea 0x7141dc4545892e) (w 0x1c1438380850866 0xbac24b854503de 0xa4c14c83f107be 0x59c1bb838b04e6))) (q (q (w 0xe8c0a885b106ea 0x69c0d08141095e 0xa5c1cd82ab0766 0x174a24bc41106aa) (w 0x16c41bf827d07d2 0x104414b82ab02a2 0x151624f84a906aa 0x126c26680470495)) (q (w 0xbb4252854503de 0xbd435683dd05d6 0x125c1bf827d07d2 0x12a424f83b30282) (w 0xe6c0a883750b62 0x104414b83a10556 0x7f4356424b86aa 0x92c38b82830e3a)))) (q (q (q (w 0xdd40b384a9093e 0xa5c1cd81510b62 0x1ab2125c41106aa 0x1c5c141871d03d6) (w 0xdd40b384a9093e 0xa5c1cd81510b62 0xbae125841106aa 0x125e13983e9086d)) (q (w 0x125c340837f04f9 0x12a424f809d07ba 0xa5c15581510b62 0xbac12583550822) (w 0xfc40a083b28497 0xf7c356827d06fe 0xe6c15582eb0496 0xd540a885b1052e))) (q (q (w 0x54620884a9093e 0x117a125c04701b9 0xb6a14bc523061a 0x106a175c27304ee) (w 0x1040db44978746 0x15160c485d4899b 0x177a266c4cd0375 0x12c22eac2710cd2)) (q (w 0x10442e945df82a2 0x19361c2872e8ba7 0xd7c21a814d0e41 0x9040c286fe8cf7) (w 0x48425346d5847e 0x13da090c5cb0866 0x13da2e5c5070582 0x99c1ad46e580c6))))) (q (q (q (q (w 0x1b1e20886c686b7 0x44a276c41109d9 0x104c15041138242 0x28612780a08243) (w 0x1bca150c00f0a99 0xd7c264454d8826 0x1b7e13a86de8993 0x1a02141c3630505)) (q (w 0x105427246058c0a 0x1906208864089cb 0x1b2326c13b0c99 0x2fa035c06b0002) (w 0xa92036c0bd0006 0x2f61cc839b0092 0x1bba05fc1470541 0x1c1ab42a183e6))) (q (q (w 0x1a0628d871e86af 0x1bbe35683f107bd 0x16c41aa8679050d 0x1bce15782d88cf3) (w 0x57e012836b02bd 0x6dc266819b0321 0x3400884bc86d7 0x1c6e15382a48dff)) (q (w 0x1c7613c83630179 0xd8c1e4471f86be 0x26c1f1472586c2 0x1c9c0bd81368ee3) (w 0x1bfe37f81e503e2 0xe2a1cbc39706b5 0x1bb23bac36f0d96 0x1240c6477785ea)))) (q (q (q (w 0x6323bcc39b0732 0x17ec3638049032a 0x1df617c80a88ef7 0x1dfe1cd82ab0765) (w 0x14005800f097d 0x1cd41ba44bf8b32 0xf1c15a86b68e6b 0x1e0604980d68d6f)) (q (w 0xca3c1c17d036d 0x1d1411f42998532 0x8ee00480930476 0x1caa3a2c4130479) (w 0xc06b478583de 0x2c00781328f0f 0x8f23c4c35f000a 0x5543ba478b82ea))) (q (q (w 0x1e360f180be8eeb 0x35a3c7c00f0259 0x1e4637b8241008e 0xe8c1d285f70a09) (w 0x98c13684e48f27 0xcac30e44e584ce 0x1e5e193861c8f2b 0x1e323ccc24d0c39)) (q (w 0x1e6e121824104a2 0x10ca3a2c1ef0e89 0xfc214479d8e22 0xe6a3cfc01b0126) (w 0x91411e47a1882a 0x90c01f86308f47 0x1e9e0a981bc8f4b 0x13323d2c7a50479))))))) (q (q (q (q (q (q (w 0x18b42dd47a9833a 0x1dfc0d0839a8f57 0x5460a884ac8f5b 0x1cf43c447af8962) (w 0x8743c447b18e76 0x1a941f047b38432 0x17c2e147b58826 0x1ee60bc86f68f6f)) (q (w 0x1eee0078005025d 0x3c00580050981 0x32c24344c18ab2 0x1ef607e85c30ab3) (w 0xe423dfc3790db1 0xa7c2bc47c182ee 0x3442ac47c38aae 0x199e14f86668ab3))) (q (q (w 0x2be05a80af08cd 0x3dc078803900b1 0x33c06884788f8b 0x126c05885148f8f) (w 0x2c427c47c988be 0x4a057c0af08ba 0x1421640138016 0x1f2e2c8800b001e)) (q (w 0x1d1224ac00f0929 0x43412c47cd8302 0x1f4603185568f9f 0x15ca3e9c05d01fd) (w 0xc23eac3ff080a 0x103a018c29500ee 0x1c3203bc36506c2 0x14da386c041006e)))) (q (q (q (w 0x75a2d7c6350b5e 0x1504334463582d2 0x1f5e2b584850662 0x75a3ecc00903e9) (w 0x5ae043808302d6 0x1f6e236810d0955 0x99c132826f0c09 0x1f760f783e084df)) (q (w 0x18f2140c2810575 0x16c2e1463d8282 0x7240e684c28fbf 0x79e0f3823e8fc3) (w 0x17723d2c1850f49 0xd542b647e381a6 0x1cd23f2c4030faa 0x54c0dd47e78e0e))) (q (q (w 0x159c124869e8fd3 0x1fae0df86a88d3f 0x1db23f6c1bf0b9d 0x1fbe1aa876d829a) (w 0x5d4251869f0a55 0xa0e14183ca8d3f 0x1fc63b2819b0e5d 0x15c234fc69f0a29)) (q (w 0xf9424b47f38c2a 0x171c3f285d30736 0x15bc295824909f2 0x1aae3558566892f) (w 0x14ac2b981e10492 0x78624b84a309f2 0xd2c24bc32f0ea9 0x1fd63498669069e))))) (q (q (q (q (w 0x100e27c84030ad9 0x1d223fbc6c90ad1 0x15ac1bc86230fda 0x1fd424247ed8a82) (w 0xa7c1c647f98886 0xf7c1a98567071b 0x15c41d2861f074a 0x1fdc2e385530fda)) (q (w 0x14ac20184a30492 0x1f5427c41e183c2 0x78628a869f03c2 0xd3c22184970909) (w 0x44408483190696 0x1f3c12c84670206 0x1b242b485410ad6 0x15a224bc2490b8e))) (q (q (w 0x45408881090ff2 0x187e2a0856b0206 0x107c25184970a55 0x43430f8466892f) (w 0x145424b81e08c3f 0xf8c35682e083c3 0x1a7e3118646892f 0x1aaa3afc75f0de9)) (q (w 0x14ac12481e103be 0x1d220f0c4a30a2a 0x1d541a843838706 0x7860f085768d57) (w 0x1f3e369830f0695 0x1aa23f6c2f301ed 0xa7c3e046a98386 0x1fde0e185708f83)))) (q (q (q (w 0xf2c30482b304f9 0x11ee208847a8567 0xd341a783310c75 0x1fe608a84a28c13) (w 0x128a04ec09d03e9 0xbbc15947fb815e 0x5543f581ba8567 0xd5439a47df8fbe)) (q (w 0x15a436484a28fd7 0x1b2628a85770492 0x1ff610c821d0985 0x1ffe0ca81a1073d) (w 0xf2c1e683ad0db5 0xb3e16787668db7 0x74c26146db8db6 0x154043476783aa))) (q (q (w 0x1b26364852a9003 0x15ca348c4cd0d21 0x189c0db480387e6 0x1a5e0b88696900b) (w 0xdee1bd82d50799 0x14ac28a85d90aed 0x202603185c2900f 0x6b2405c63b0695)) (q (w 0x187c251406180c2 0x203e403852b101b 0x204619786470c11 0x744409c0c50115) (w 0xf2c3bd8802902b 0x15d42b583a70712 0xe242e4856e8713 0x15c40a84db00c6)))))) (q (q (q (q (q (w 0x15ac18c8669062e 0x14542a981030a82 0x4342338109090a 0x128c088844305ae) (w 0xc5e36488070a56 0xdee1c1837b0b81 0xcc413e82170ece 0xb5c18b8351065e)) (q (w 0x434242844308ce 0x15ac25181090222 0x40c36481e10a82 0x136a18bc52b100e) (w 0xe9c40a856f0f82 0x15042b5866900ae 0x201c2b381030a2a 0x1b2416b83cb0746))) (q (q (w 0xcc41bd827c8707 0xb5c1c18351065e 0x434242844308ce 0x128c2a981090222) (w 0x15042b58317037e 0x14ac36488070206 0x204c10b87e0862f 0x15ac1a8866900ae)) (q (w 0x173c28a437b8a82 0x31a1c1c52b0aee 0x19c01881b70426 0x15407b8631032e) (w 0x29410d82170986 0x136c1bd83450eaa 0x15ac1c181bf0386 0x15c408181e10a82)))) (q (q (q (w 0x110c0848485062e 0x128c08684670222 0x14ac40386c9101e 0x15410d84c28063) (w 0x85c1c181bf0116 0xcbc198827d005e 0x110c23380310682 0x424088810d090a)) (q (w 0x15042b5880f0946 0x40c364852b03c2 0x4242514031900e 0x16aa18bc4850427) (w 0x1372197c3f707fa 0x1b421bdc24f04a2 0xe2620f8383830a 0x3c002800b0e8d))) (q (q (w 0x9522d5c78d028e 0x95611f8243032e 0x66c12046c9883e 0x55439a46d1834a) (w 0x1dee0e0825a8e8f 0x201e19c82ff01f5 0x16821d5c3ab073d 0x174a407c5a90eca)) (q (w 0x1d921edc3d707b6 0xeaa409c1a5033a 0xde428343ab8302 0x107c2fa48158a06) (w 0x101420085028beb 0x5e40e481b88a07 0x20663728498902f 0x2ce05780b308b1))))) (q (q (q (q (w 0x1eee0a3800b0f75 0x206e0e981d5017d 0x107c11e85f5031d 0x12562cb8494903b) (w 0xcea030c1c100c1 0x107c3684597864e 0x1dae3b584b48da3 0x123e247824d0b51)) (q (w 0x1d92403c0d1100d 0x170c29646f38de6 0x207e287849d0e1e 0x2086133826106d9) (w 0x902400c1d31001 0x3543f1482382fe 0x1e1e00087868fc7 0x123e12c85bf091d))) (q (q (w 0x107c36881810735 0x9040cc80ec904b 0x208a413c41f04a2 0x4a411c41f04a2) (w 0x2fa009c005001e 0xc06e48298402 0x15c077482b8002 0x20be017808a905b)) (q (w 0x1692418c0a501dd 0xd412f46298c52 0x97e152839e806b 0x1ac2341c1710d05) (w 0x200c2ba46b1883e 0x564099432f865e 0xe9c2124803886a 0x15741d2855e884b)))) (q (q (q (w 0x179e2f385769067 0x1672201c5030805 0x140e303856d07fa 0x15b61e481a50e5d) (w 0x167612981a301dd 0x107c1cd81970ef1 0xf7404e83de8ef3 0x26c11f409d883e)) (q (w 0x10da41ac3e3092e 0xff4295483784e2 0x20ee0ca87ba9073 0xffc24c483d82da) (w 0x3c24b483f8962 0x2fc24b4841817e 0x7fc10583de9087 0x5dc2d14845883e))) (q (q (w 0x18c24d48478a42 0x10ec29048498a26 0x11fc37d85168877 0x1ac438e87ba9097) (w 0x90a38ec789083e 0x158a426c77f07aa 0x43c230456387ee 0x47c22c410f822a)) (q (w 0x1e24421484f822a 0x2c423a4843801e 0x18c359485187ee 0x4e22480128d67) (w 0x1b1e23d819b0d8d 0x154a429c3f70985 0x10042be45638ac6 0xfdc2b3457d8ace))))))))) (q (q (q (q (q (q (q (q (w 0xfdc24248558b06 0xfdc2d348578922 0xcdc19a45a78ae2 0x3cc17b80a8866f) (w 0x87429d42f781da 0x6c325485987ee 0x217619384ea90b7 0x217e29280d10b09)) (q (w 0x2c0a380050f1d 0x21863c883a08f1f 0x1212431c3fd0945 0xca246c48d0802) (w 0xce0408087052a 0x1f720b9c1730531 0x6ac2d742958826 0x16be20287e48533))) (q (q (w 0x208a059c20d0165 0x9d432147dd81aa 0x19de20986768c87 0x1eaa374c4130dd1) (w 0x10541d547ab882a 0x8ee04a823a8757 0x1b82135c26b0ba9 0x104c3c245d584ea)) (q (w 0x1e160f987b48dc3 0x1dea3dac1230fe9 0x4443e9477b8222 0x1b6e0a186da8fcb) (w 0x1fd61aa841107b9 0x1752135c27504d5 0x1c9415942918522 0x17560e986da8567)))) (q (q (q (w 0x114a36dc19b0f75 0x12fa411c44307ee 0x6540c744bf90a6 0x219613283dc90a7) (w 0x5dc42381c50899 0xa5e14b8514838b 0x1294222810b08d1 0x211e08584308a2b)) (q (w 0x211a339c67308b1 0x1b4a423c673020a 0x1dfa1a5c34b0622 0x4b439a46d3834a) (w 0x51c002800b001e 0x4c20a3c789025b 0x1394357413183da 0x1722272c415030e))) (q (q (w 0x45c219486780c6 0x45e423867308f2 0x19ce3e385590949 0x1eea067c0cf0641) (w 0x664019484782f2 0x213c24e48698372 0x47c22f410f821e 0x18dc325486b8a1e)) (q (w 0x14cc08a84aa8c6f 0x8b6314822c90db 0x139a314c4130c9d 0x52c0db44e780ca) (w 0x176428b464f839e 0x26c170486f8b0a 0x1dc604c877090e3 0x1192439c7f90a55))))) (q (q (q (q (w 0x5a44234875821a 0x6ba423c1bb037a 0xd8c1e348778532 0x172424d487986c2) (w 0xee60e183b890f7 0x1fea43ec7030a2d 0x1e8c20d40b38166 0xe94342441b82ea)) (q (w 0x51409f82248d0b 0x10e42da85068f47 0xde436e45b589ee 0x99400887008dbb) (w 0x91412b47fb84ce 0xdae1b583ca90ff 0x10c608881090861 0x1272381c7030939))) (q (q (w 0x4162408461020a 0x149a22bc10d08ad 0xfac3504881821a 0x76e03b81da9107) (w 0x1eda3a7c74f095d 0x42422b48858222 0x188631084ac88af 0x221e2aa82c10afd)) (q (w 0x1222444c809045d 0x19fc31040cf819e 0x18860aa86a68913 0x155a33fc2890b61) (w 0x33e2c58579019e 0x11e2445c3210a91 0x41422b84590232 0x110414c81ac820b)))) (q (q (q (w 0x120c35f84a08233 0x7a40bc80be835b 0xb961c182e488af 0x115e1208457047d) (w 0x138a1aec87906b9 0x173433644e382ae 0x114069812e8cdb 0x126a446c74509be)) (q (w 0x223e2878519022a 0xe3a448c0d30265 0xe3e2b2855d1066 0x1734069812f0479) (w 0x2242172c38305ca 0x1f74005455d81aa 0x11e408d84329123 0x45424c411b8862))) (q (q (w 0x1143a2443189fa 0x1cec2d5489389be 0x1e9a2d5c73d083e 0x1ea42f847a78036) (w 0x1ea6423822e8be3 0x2192065c0cb01f9 0x2cc24c486584ce 0x98436e40b3815e)) (q (w 0xd7c32344198832 0x2cc07f46dd84ce 0x1bb41f588408167 0x225e0b48842912b) (w 0xa6e00f80150535 0x14123dec7bd1095 0x61c430484b853e 0x2266103822490c3)))))) (q (q (q (q (q (w 0x226e02f810b01fd 0x11ca44ec29f0571 0x1424359889f843e 0x15cc25885610faa) (w 0x227e086889e9143 0x12c43ea85091142 0x1cd40be835a9143 0x228e0e484e3036e)) (q (w 0x22963ea82190a11 0x554451821d0929 0x11ca24ac7d50a12 0x114410f867d0162) (w 0x14242b988a5092a 0x8bc2b084b10faa 0x1f54284889f1142 0xcbc28185390962))) (q (q (w 0xace159834e88a3 0xd3e00080090175 0x11ce25b81a10cc5 0x3da24ac0d10201) (w 0x18c08044b180fa 0x142603182bc8203 0x4a6094866906a1 0x90a29cc24d09ad)) (q (w 0x1182121c1ed0126 0x83c3d245738216 0x17c620f85f1113f 0x116a450c2c50575) (w 0xd4c1c9445b882a 0xb1415c48a382ea 0x22960aa8374858b 0x218219bc3370a5d)))) (q (q (q (w 0xe2620f874b0712 0x1d2e02d80630f51 0x22a134c38504d1 0xa921c2c19d0346) (w 0x65c3dd47a98552 0x2082430c2030caa 0xb1421e48a786f2 0x22a608686b2858b)) (q (w 0xde4455c8210d39 0x43c086852e915b 0x22c615b8546915f 0x2f202ec05d01f9) (w 0x1c8a459c399054e 0x10042ad47238396 0x22de20284f6916b 0xa241b648b982aa))) (q (q (w 0x13641a8469d8d3a 0x154045802f018a 0x22ee2e88294818b 0x2a45ec0d3092d) (w 0x1eac3188845029a 0x11ec35883890086 0x11921c4c18706aa 0x1a1c32b84f7043e)) (q (w 0x119410f88b68f57 0x154c29487ab021a 0x128428980d10ac6 0x22d42a947ab8aaa) (w 0x154c1fe8560916b 0x3a43c286168ac3 0xc1427b827f052a 0xc161838553080a))))) (q (q (q (q (w 0xc1416e8295116d 0x102c23286790162 0x12842a98319062a 0x15842b188b50f56) (w 0x20cc20d838e860b 0xd4c1aa83d50aca 0xf9445a87ab083e 0x158c2b08305081e)) (q (w 0x154c45c830a87cb 0x22d41f2836f0ac6 0x1a0c10682248617 0x103c1f588b507ca) (w 0xc2c2b08563060a 0x26c41286a48617 0x7bc2ed8659092e 0x1a0c260830b09ee))) (q (q (w 0xc1420783eb07ca 0x1eac2b1841f0ac2 0xd5433b4305916a 0x1014228855b09ee) (w 0x1eac2a9840107fa 0xc2e18285630812 0x1e2a1f2c8b70aa5 0x15940d6838f04a2)) (q (w 0xa540f7835305ba 0x13041fe84510cee 0x102418583e50432 0x158c3d5830502e2) (w 0x6b620f85550aa6 0x3ea16ec41f0e65 0x7fc1f043058602 0x137a0ffc41f0416)))) (q (q (q (w 0xa4044430b8826 0x1f8c0f3438f80ce 0x7441c1838f0bba 0x1c8c0b887ba83cf) (w 0x15ac2a086af03ce 0x20320f3c1d1079a 0x40c29581e7083e 0x18620f3c52b062e)) (q (w 0x22c0db82b5030e 0x93c261802d02ce 0x6942958213090a 0xf341e5810303ce) (w 0x21cc2b441e783a2 0x79e01881e705ae 0xe0e295810d0945 0x4a20f3c1e708ce))) (q (q (w 0xa4212808b01ca 0x80c0fe87e3103a 0xf340b884c30c36 0x107c19a82d7018a) (w 0x15ac2a084a30c3e 0x14ac01881e70206 0x14ac18b838308ce 0x79e109852a818b)) (q (w 0xb402084e10985 0x84e026808b010e 0x6c07b833f018d 0x186a039c02900e6) (w 0xc5e02b812901ca 0x93c01480730106 0x3b2039c0a3083e 0x28c03987e3062e))))))) (q (q (q (q (q (q (w 0x107c251810d08ce 0x14ac081856b0a82 0xc40628767049e 0x1ce295880d05ae) (w 0x1cc062c7f90ad1 0x79c24240738a56 0x1c4063407380e6 0x171a038c6d501da)) (q (w 0x93c26182230436 0xc4081854100e2 0x19a2038c1e7090a 0x1ba1c1c33f105a) (w 0x27c413841f00e2 0x40c08684670bba 0x128c30f81e7090a 0x20b2038c0310a56))) (q (q (w 0x1f84417438f8662 0x3bc12784d90682 0xf962b5854101da 0x3ac01786d5018d) (w 0x58c0dd440b89b2 0x102c05084c30fc2 0xc4413841f07ca 0x15042b5838300e2)) (q (w 0x119c2ee809f0c3e 0x121429584a3021a 0x3c2050c10303ce 0x106e04f840b90fe) (w 0x3ac017823b018d 0xc4413841b09b2 0x119c2ee809f0706 0x40c0f38485021a)))) (q (q (q (w 0x15c40e185410ad6 0x128c30f80a109b6 0x5aa075c0730a56 0x28407580ef0682) (w 0x27c413838300e2 0x40c2b585410bba 0x1cc0f384850062 0x128c08684670c3e)) (q (w 0x18d410940718a56 0x40c07783e50682 0x434233841f00e6 0x79c24287dd009a) (w 0x14ac251861f0062 0x84c0e686348143 0x29405187550986 0x150403887dd0142))) (q (q (w 0xc403981030ad6 0x119c20f81e7090a 0x14ac251861f021a 0x1d54061835080e3) (w 0x43423380a50143 0x79c242852b0946 0x30e081856b0a82 0x2ac12081950c69)) (q (w 0x20c04580670186 0x107c01880730206 0x1c401480030c3e 0x43423380a50eaa) (w 0x79c242852b0946 0x4a2055c56b0a82 0x1d54055805701ce 0x12142b58541014a))))) (q (q (q (q (w 0x128c086846703ce 0xd0420540ab8a56 0x5a426d80890386 0x8400d84c3108e) (w 0x209c1c180c70c36 0x119c03880290156 0x128c30f810d083e 0x15c4081856b0a82)) (q (w 0x1214295803100e6 0x93c07b407183ce 0x8bc3ab884700fa 0x2b4010801b0202) (w 0x40c2b58345018e 0x187c03981ad0192 0x128c08684670052 0x121403887e30a56))) (q (q (w 0x18d2010c03103ce 0x22c07b806704a2 0x8409480570106 0x1cc081856b0a82) (w 0x128c08684670052 0x121403887e30a56 0x20a010c03103ce 0xd0407280c70036)) (q (w 0x187c08180210fae 0x128c08684670052 0x121403887e30a56 0x282010c03103ce) (w 0x119c01080a501c2 0x150403884a3021a 0x121429581030ad6 0x8629580c503ce)))) (q (q (q (w 0x110c25181110a55 0x13641a540218042 0x8412c407184d6 0x1f602d80fc80e7) (w 0x286295802104b9 0x15c2055c29f0585 0xdf41e640c38b7e 0x3860b48088818b)) (q (w 0x1772072c2210b8d 0x1412075c0650f72 0x4e2094c56f080a 0x75a0b5c6e90136) (w 0x185a0f3c13d0282 0x7c14342138542 0x1f541aa868c8477 0x9ae20185c709f2))) (q (q (w 0x6fc295864d0fed 0x171c050822f04d6 0x179c32687f284d7 0x1bd4094835302ea) (w 0x100c13587ef0eda 0x6fc27c87d50b8e 0x2264207426b8142 0xa842fa81388587)) (q (w 0xd2e1f581e90406 0x179c09487950e31 0x9440d284850bf6 0x5e440b80eb048a) (w 0x110c271834b0986 0x2840df8541038e 0x9ac29584130842 0x100c2e384f90faa)))))) (q (q (q (q (q (w 0x204c39140eb83c2 0x220c1738708838f 0xabc0e384c30dd2 0x15ac2a087650cc6) (w 0x3ac2b841c78826 0x13e43ea826b038e 0x2840df81e10b8e 0x70c29540eb8806)) (q (w 0x71e075822f0142 0xf54350831b0449 0x204c36d83ad047a 0x71c2b887bf0eca) (w 0x100c2b585410986 0x13e43ea84130b8e 0x9ac05081bf03c2 0x80c40e40a181d6))) (q (q (w 0x7a40a084130842 0x3ac050854d0b5e 0x13e40f085c70faa 0x3ae20486d88143) (w 0x104c0f488451069 0x6940d084e4838f 0xdc4144823a83c3 0xdf40a680c50376)) (q (w 0x1c609280708477 0xa8420981e90e81 0x8fc32f823c84d7 0xfac10986e8847f) (w 0x16d427842139106 0x6c40e2843a8543 0x92420e41af835e 0x716058889a8363)))) (q (q (q (w 0x1a8a18dc3550d61 0x1c1c104434b853e 0x6f403281dc86e3 0x1242032c185099a) (w 0x1bd21c1c53b0212 0x24c1f643e5839e 0x102e17680f487db 0x16ea091c1230ec5)) (q (w 0x106e0c381b902c2 0x12c2021c0430e35 0x20ec3b2407f80fe 0x6dc0e580be883b) (w 0x22ca212c1e30c9e 0x12ba21dc41f0c22 0x69c1cf44b18f3a 0x11ac45784a68983))) (q (q (w 0x70c1dd410f821e 0x136e1fe84508777 0x136434981271015 0x2140cc818e89c3) (w 0x10960c2842489cb 0x6a227cc4150e2d 0x14e4294455b82fe 0x14e62af84830aca)) (q (w 0x15862d481c30a79 0x44a2b4c76b094d 0x112a2d7c1030102 0x16d629984ab0ef6) (w 0x13e000804f0065 0xf2c16b8259066d 0x224440d86d1020a 0x78c10e821f017e))))) (q (q (q (q (w 0xfc120824500d6 0x21e2020c41f0082 0x1ac020872500f2 0xdbc30387ca8083) (w 0x1e61af814306c2 0x32430380fd0955 0x904264836f066f 0x6740d083c50882)) (q (w 0x4140bf841f03a6 0x10241b985028c2f 0xd0414382e305f6 0x416586470c76) (w 0x8cc2ad42e3801a 0x18fc1d680530096 0xb8c095804f05b2 0x5fc02082910c2e))) (q (q (w 0x1e444880a7017e 0x87c0f6820f045e 0x12e0f181ef043a 0x69c0428441066d) (w 0xf341e581730da2 0x11cc10f81050002 0x110419b824080a7 0x11cc02981d3033a)) (q (w 0x22440bf81050096 0x8bc0208079017e 0x87420f821f041e 0xb62020c1ef03c6) (w 0x9e403b8879068a 0x83c212404b84ea 0x1040c284e70096 0x4fc10780648083)))) (q (q (q (w 0x8440c285f10b56 0xdbc30385908097 0x8743d980bf06c2 0x14e10781e303de) (w 0x127423086b30a55 0x1960828539091e 0x14c3ee821f045e 0x1e82020c0410096)) (q (w 0x107c3bb404b830e 0x1e60aa878280a7 0x162a053c1750c29 0x33c28c412b913a) (w 0x208445840cf865a 0x6162a4854302ff 0x15840e183a50a69 0x1afa0f1c3bd076e))) (q (q (w 0x1072108c0cd060a 0x1e1c0b5821d0db6 0x104c18587451126 0x122c122824908fe) (w 0x5ae2478259114e 0x84630982110939 0x10f429480ab0a5d 0x149c29882cf0c8e)) (q (w 0xa54403850e8157 0x1aec29782e7064e 0x12dc055862307d2 0x2ae1d183a50a6e) (w 0xb7c174824b01e9 0x10443fa86ed05da 0x1c3c2e1424b86aa 0x8bc287849d05b3)))))))) (q (q (q (q (q (q (q (w 0xb8e420817d0302 0x17ec1aa86990d36 0xe8c05585350822 0x13c41fb853b09b6) (w 0x14cc24e8531080a 0x14c417140ab8802 0x14ec1aa869b0d32 0x104420284f107ee)) (q (w 0xb8e26d84010a66 0x14a413f8509045d 0x9f41bf85b10bb6 0x6943e6824b07d2) (w 0xb8c1cd82ab034e 0x1a6c42086c7053a 0x136c20883550d32 0x101427883f70a76))) (q (q (w 0x14cc24e85270a62 0xc9c403424b8802 0xe4414f852885c7 0x13c429a820902ea) (w 0x1f42008533080a 0x1f606882d909aa 0x210c39482510e89 0x104c298821d0432)) (q (w 0x5d4328849685b3 0x104c26f874501a6 0x1c9a173c4db03de 0xb9a174c23f049e) (w 0xb6410e82e904a2 0x1f4287841303de 0x1274055824b0a6a 0x101429d848109e2)))) (q (q (q (w 0x1f610883f709b6 0x5d430a83930abd 0x7bc24b83530e8a 0x136c20984df01a6) (w 0x2ac2df85a28157 0x1b6c41d822f0eca 0x9443e6874502f2 0x136c0a1813b0282)) (q (w 0x17a43d287808157 0x92c0b5822e8497 0x1f410880ab04aa 0x136c0f781410826) (w 0x137c21a88bc8157 0x104c24682510f9a 0x192a0b5c4db03de 0x22340ac82270172))) (q (q (w 0x2ac248854f04a2 0x104c10883f702d6 0x2ae09d814109b6 0x8920b5c84b0cd5) (w 0x5042ea86bb0626 0x109c01a424b8276 0x108c18e831f074a 0xb2418482fd03f6)) (q (w 0xcec19c84eb058e 0x13fc27983f707fa 0x11ca01ac327080a 0x4a20fdc1430d3e) (w 0x136c14e829f0d8e 0x3e415e42558806 0xc0427b82550646 0x3e620284990606))))) (q (q (q (q (w 0x17c11788170871 0x3fc27b805b00c6 0x1014055849901f2 0x15343b688408157) (w 0x1ad428240f98826 0x104c21084f70712 0x1014280840309b6 0x13741bd821284ab)) (q (w 0x141c40a872f039e 0x3e41a9835504aa 0xfdc285840109b6 0x84e20285010806) (w 0x1cbc44b82210165 0xfdc285849906f2 0x100c26d83550a02 0x49405740b3880a))) (q (q (w 0x6b415f860901fe 0xd435a83bb09fa 0xd5428280b30a0e 0x142c24c84db06a6) (w 0x13d4280840307ee 0x1a344214035880a 0x84c11780350a9a 0xfdc28584db0826)) (q (w 0xd620285010806 0x1d42057c6e5045d 0xe04057814d039e 0x6f405385048167) (w 0x3e40a6841b06a6 0x141c02d850109b6 0xfdc28584030166 0x29e20280af080a)))) (q (q (q (w 0xd540f48413047d 0x189c1ab40af8a9a 0x153405782e5047a 0x29c26e837b03d2) (w 0x100c27a803500b6 0x101424c850b08fa 0xd626d841307ee 0x10d40aa86270375)) (q (w 0x174410e8894814f 0x104c33b86ad06ca 0x54c2ae40af83de 0xd542dd845b091a) (w 0x29e26d81ef014e 0x136c1aa87b30b81 0x2cc312823e8167 0x7bc209805b014e))) (q (q (w 0x5642ae40a789b6 0x10043d9859f0922 0x2ce26d80af07ee 0x1ecc05680ff0965) (w 0x29c1fb80b30c96 0x1eea053c4db015e 0xc2a057c1630c36 0x2ac01a80a70c4a)) (q (w 0xd603e821109b6 0x7ec15f85970a31 0x144a053c51108e6 0xd4c05385210d6a) (w 0x148c3d983550a3e 0x13bc200851d07ee 0x29e26d8035080a 0x1a7410c84730d01)))))) (q (q (q (q (q (w 0x2ae34583790a22 0x144c359821f08bd 0x8bc291849b09de 0xfdc200851d0bb6) (w 0x1d0a059c40509de 0x55439a80010e0e 0x142414e86c681f3 0x3fc1d283030a3e)) (q (w 0x3e411788490772 0xddc1c086810a26 0x2ac29082190166 0x147424d8523014e) (w 0x136c202803509de 0xd603e83f70802 0x1704305821f08d9 0x100425584010806))) (q (q (w 0x1c840a5869080fb 0x1f603e857c814f 0xfb2055c01d10b5 0x1282059c243032e) (w 0x1e242f940f990ea 0x18a40cb80af0297 0x80c0b181ef0826 0x96407e849c815f)) (q (w 0x854057830a83d3 0xd8c36d40af83de 0x52e0a587ba8427 0x120424e81070879) (w 0x104c44941078236 0x8fe20a84e88237 0xe3a121c18109f1 0x229c0fd4255824e)))) (q (q (q (w 0xa7e209888c83f7 0x12a15ec41308ad 0x4ec027404b83c2 0x78643c83b0809f) (w 0x92a163c8210d39 0x104c336424b914e 0x8ee0e7823a8593 0x21a216cc07707dd)) (q (w 0x90c02542e58276 0xb9e088867c8097 0xb92174c07710c1 0x92c39642e58392) (w 0x1112125c7650cc6 0xc062b384690ca6 0x852181c0b108d1 0x1e3c00280bf0176))) (q (q (w 0x1c7c005400f801e 0xdd2005c41f0e3a 0xddc38840bb872e 0xc163e186a2817f) (w 0xc2625584010945 0x155c2538305088d 0x1f428e43058b16 0x10042da431d8802)) (q (w 0x21ac3e48712863f 0xc8e28985190936 0xc7e16b831f0061 0xc7c19185af00f9) (w 0xf240b983cb0062 0xf2c38d80010086 0x87c0d18245073a 0x204c0cb81a5033a))))) (q (q (q (q (w 0x18a41ac824280fb 0xe7438d804700fa 0x6741e58813032e 0x10c301822f034a) (w 0x204c0ce839d0796 0x146203ec1a5032e 0x8ec005417390d6 0x1bba11dc41f0eb6)) (q (w 0x5f4025831b0fb2 0x8ec20f800b0eea 0x1c6c1cf423b86aa 0xc8e1d980bc863f) (w 0x22cc1e5883d078d 0x7da193c2ab074e 0xcde20f86b10c56 0x37406c803901ed))) (q (q (w 0x3662ce80f08073 0x12d42c288090a49 0x2024290433b8aca 0x5f418d43578afe) (w 0xad4156839882fb 0xfc06e42ad883e 0x175c0bd81bc856b 0xc004806882f7)) (q (w 0x6e21bdc0a90637 0x4ac2ab43818636 0x1f44253412b8af2 0x10d433d875e871f) (w 0x93429243918276 0x3c21cec5ff08fe 0x84c1d040398072 0xb0429043998732)))) (q (q (q (w 0xd5434683988743 0xfac34d85d28747 0x11e21d6c399074f 0xb4c27043b18f32) (w 0x41430943b38c12 0x12d21dbc49d08f2 0xc941bf840f0d0a 0xec425a43b982a2)) (q (w 0xc9424f84a909b2 0xc541dc43b1893a 0xc242f681510762 0x87c1db4151895e) (w 0x12a424f84b509b2 0x13ea1d8c5e50bda 0x10e21dbc58107fe 0x1f540b5c50702d6))) (q (q (w 0xee43ea84f68773 0x11fa1dbc3b7107e 0x156428b80cd0f8e 0x120c12385288773) (w 0x13c408884388777 0x1bdc1ea8336878f 0x20c0ec4337847a 0xc3422c4083833e)) (q (w 0x3e429443c98966 0x68c0cc874481f3 0x14ec12382588347 0xc21e6c4910a46) (w 0xf4436f43eb8d0e 0x7c404985e887db 0x176088805c87df 0x5ce12e85cf02e5))))))) (q (q (q (q (q (q (w 0x14ac20dc4010a65 0xf1e1e38498883b 0x149c21e80710ae5 0x112403844238a62) (w 0x434088842f087e 0xa2c13e44238846 0x214c272428b89da 0x8540b8878c884b)) (q (w 0x434259442786c2 0x100428e443f88ea 0xc2115c22b0062 0x21ec256431d863a) (w 0x26c04b80ae888f 0x11260f78659092e 0x54c0bc81cb036d 0x604264825e82a7))) (q (q (w 0x97e1d484150b62 0x1dfa1cdc6d30735 0x12ba025c1870096 0xc842d244578e06) (w 0x11fe31186dc8643 0x123e3c787890e15 0x834248c4050141 0x12a642e852c841b)) (q (w 0x8c0fc82390429 0xe5c05d87350006 0x8e60f284968177 0xd32025c4150095) (w 0x7f42f442b38566 0xe5e1bc87f0869b 0x1ec2255c1550dc5 0xa1c07444b3833a)))) (q (q (q (w 0x1cec39344c989c6 0x5540db83e50396 0x6dc259823c87cb 0xa7416244b382aa) (w 0x5a43c687ff0392 0x6dc2dd805b0a62 0xf9429b81550a52 0x12f2162c187082a)) (q (w 0x12cc04987a70c56 0x105416285e908b6 0x125429642c5830e 0x2b4162850f093a) (w 0xb162f4820900b6 0x12f404b85fd0bf1 0x25e2f482c50312 0x55404b84110175))) (q (q (w 0x1cdc2fc4097858a 0x5542f480970046 0x1d4c0b886fe812f 0x17ea05dc155036e) (w 0x5b441d87270342 0x1ce41aa81e50176 0x17e404b81550a62 0x2dc31e409789aa)) (q (w 0x1cd205dc191026e 0x14aa0f2c35b06e2 0x1bca162c53b07ee 0x11cc0e581fb0cba) (w 0xb1410c821d091e 0x17e426a81550a62 0x12ce30a853c87cb 0x5d425e875306a6))))) (q (q (q (q (w 0x13540aa81b7099a 0x137e29b80970a6a 0x2fe21e80bf0a6d 0x2fc074827f1141) (w 0xf9429b84d5037e 0xc6c26f843d0a52 0x5a40ee40bf87ca 0x2fc0dd8209032a)) (q (w 0xb12074c4d502aa 0x73c1f2c7270432 0x8240dd819501d2 0x2fe26a8155017e) (w 0x10f424e805f0a51 0x7341f240bf817e 0x3a605f84d50392 0x2ec11384130c35))) (q (q (w 0x1d942598536832b 0x14d40ca82190426 0x2dc04b83ef02ea 0x7c439a83530bd2) (w 0x6dc26685f9097a 0x3a427181550a4e 0x14ea05fc4d5017e 0x216405f40e987ee)) (q (w 0x87416240bf8a56 0x73e0e18866832b 0x11421f2c3f508a1 0x213c23543ef8e6e) (w 0x12943e9844487eb 0x4a40bb84ee8967 0x114225ec0a1080a 0x19c422844138826)))) (q (q (q (w 0x137e1b2882889ab 0x151a1f1c3e308a1 0xd543d644e19042 0xe1e1aa838689cb) (w 0x1142273c5c509f5 0x2dc2e341218242 0x11f2274c09f018e 0x215c0108405043e)) (q (w 0x13ae082875d0212 0x13b62398883091d 0x17b401083f70705 0xe0c10f85e28707) (w 0x14f21c1c10509d6 0x1204295852d0422 0x8442a944eb8706 0x120e2b285550906))) (q (q (w 0x10d411786210885 0x16c031805f0ae2 0x15bc07e861d0892 0x93419580310142) (w 0x20ea02fc0cd0422 0x55410481bb0432 0x16c031822f043a 0x10042d086fb019b)) (q (w 0x166c2f380db0aee 0x161202fc41f00be 0x120c275805f0c26 0x3342e1405f8706) (w 0x124c202803508fa 0x123442b8485090e 0xe0c241805f0916 0x129410884b480bf)))))) (q (q (q (q (q (w 0x17c104c4790946 0xe0c104405f8706 0x7bc30d86c88413 0x3241dc824d883e) (w 0x7a2195c4030412 0x1ec4122863100b6 0x17c1c181870e8a 0x107c20184490656)) (q (w 0x87c215863683d3 0xc74126878703d2 0x7a61c184030b82 0xfdc07e80cd0799) (w 0xc438f83830906 0x7a41aa84490772 0x7a6104841f00be 0x16e405e83c10371))) (q (q (w 0x9cc13b81890c5a 0x8040f586ed0272 0xd5420f871f0476 0x4e63f5815f029a) (w 0x107c38f88370645 0xdf4421415f86aa 0xd540e3841f0486 0x1c64108847c8313)) (q (w 0x7a405084050bce 0xfd423041e98706 0xeb409d843a8413 0x76c1f4875504ce) (w 0xb5c03b841f0746 0x11c418421185a6 0x98c152803d0eaa 0x1854283423b859a)))) (q (q (q (w 0x101409485e7097a 0x11fc318822f0142 0x27401c8353086a 0x210c02f87dd014a) (w 0xfa4110821f0caa 0xd1c1a28341083e 0x136c018409d8012 0xd6c45685028253)) (q (w 0x100a121c2eb04e6 0x90c311824d843e 0x1d94126424385d6 0x884121800b0752) (w 0x282121c2eb0446 0x103c1f4824d89b6 0xbac12183c5043e 0xadc2634243868a))) (q (q (w 0x14fc2a188b309c2 0x1c00680110a82 0x191c36e83c50786 0xd1403b82bf083e) (w 0xc8e1638402856f 0x10e41e387b709dd 0x8f420285e50e32 0x6b420f832307aa)) (q (w 0x20ec421819d0142 0x192420782210446 0xd1403b841f043e 0xe32191c243056e) (w 0x1414283850d0f26 0xd4c0fa840509f6 0x6b420f86ed07c2 0x136c195c2e10142))))) (q (q (q (w 0x234398437d8142 0xd141be80030126 0xa9c20f839f068e 0x23614982db055e) (w 0x23407981e9076d 0x7640ee839f033a 0x107c11084091076 0xd1403b83470682)) (q (w 0xac415382af02da 0xadc191829305b6 0x1522046c21f0486 0x14fc2a185b71162) (w 0x107c3238379077e 0x24e1a28077057e 0x1f920b6c21f0499 0xa8429b844f016a))) (q (q (w 0x28414c83bd0962 0xc6c0dd40b5835a 0xda405a822f0656 0xb6c37682a706aa) (w 0x107c1bb82930812 0x13ba05ac1fb057e 0x126427d83c70b86 0x16c0348891080a)) (w 0xecc1e90142 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1058468520059568296),(7,8412539555310954938520),(9,810742502202146832),(12,900812295659192457),(16,704545),(24,1523798),(25,435805674616520401644369838214),(26,562999987039322144),(28,66497856892333821558685842),(32,9187482954240879911051),(33,14027415695),(37,1080993118353318063),(39,53199119357152700186869899),(41,1099011914909606109),(46,292759816382922769),(47,133606368075932),(48,355820107844632593),(50,131951865561135),(53,11678122127),(54,12215058583),(56,72846193360510994301034649),(57,5771894844),(59,16711983320),(60,8671010146774538379437),(62,9187564045422854332589),(63,66498631664601462463430801),(65,594274089530533616215502471304),(70,75263934310261463171932304),(73,616566985941947329182124613719),(75,1058472918306521134),(78,338961617500275092351871135311903356731531),(80,1491030),(83,579424854020289055635369484460),(85,1094477526070321287),(87,1094477526070411414),(89,9224214310602019102867),(90,22747329088685350128043825352539636167585436115088),(93,5030616996283765087465256223064198),(94,1126029664987136204),(95,127005874454574),(97,1080911193931374624),(98,1085494517749383337),(101,265729972281516046),(102,75264155693694045594574863),(103,1053965470590533728),(108,66497783078335928956305556),(109,2031740),(112,7674606730970861256840),(114,12215296153),(116,16643711040),(117,75264672216062554757513384),(124,10201186337),(128,355810211166109718),(130,10470228001),(131,10470162465),(135,15033630753),(137,15033565217),(139,85772108693537),(140,131951059394602),(141,1094478076094898315),(144,842266599142613106),(145,65289410557456870878118033),(148,1982650),(149,1053965464550113294),(150,8523422707025748263080),(151,873792345753075846),(152,7158178974346951868550),(153,124804368777350),(154,873791246241448070),(155,873793445264703622),(156,337600488052886129315450804947581706559622),(163,1040456870329155752),(165,75566829654279947266908328),(168,1094506665947668510),(169,8892172917275381571719),(173,819750800968704134),(174,9187564044322335940742),(175,614091710584585833373905764524),(178,109962371203209),(181,594281947732693398967999184927),(182,16712089753),(185,8264979098123842887728),(189,8633913992245639692430),(190,73450914551757487067209866),(191,70124892249772432604921935),(194,8634121168817842946127),(196,601711705544345775374312661179),(198,837765199746654346),(199,1053937981860438154),(200,1053944578930204810),(201,1053944579064422538),(202,12282306624),(209,1094477526070567053),(214,131956496654414),(215,72544183090852945235066894),(216,563009333223759931),(226,391856600371109905),(227,1094498969231777973),(231,34156102363165156679475231),(236,4929190101749599915523244398076038),(237,9187577558973267247304),(240,1085496168627806416),(241,8855491059822776418351),(242,73148646203343692121850022),(243,131953543487662),(244,16309280924),(250,837769598330101906),(251,56826413423925238221193362),(252,8929061901822569136274),(253,9187573055923462873261),(255,1094497319091937461),(260,123155503128600),(262,55),(264,41377150576239022669746815333448450193),(265,130304208887976),(277,1035930172903538714),(278,614088988508968559886526275610),(279,1425454),(284,9224466535821323182226),(285,4624946529148891009929788924305553),(287,1058449279075868826),(289,75263934310263664342671504),(293,616567590700045578468744102033),(294,1982646),(298,8301958157414907936913),(303,40047760313751450884016660335352455323),(308,136905372598441),(309,9003105604188365086901),(311,137455598461123),(320,463918595744325646),(321,596758131924678838390158278832),(322,69520614073150672412409991),(323,13423403142),(325,73450914551760238665105602),(328,136905439715529),(330,1099011913835569335),(331,1116994972370542650),(332,131951059410991),(333,8560262142083443318919),(335,73449401725068868234485894),(337,75566534713553545852207242),(338,13691871370),(341,1126029114627170474),(342,1058470172212961421),(345,72846082666528056580374688),(346,102264984453263),(347,75264524615086720062988465),(350,73450656103665879947215002),(353,9187523502580377649304),(354,2031680),(355,127558852821201),(356,601709588411321238805166506118),(359,8892357580805304238225),(364,75264561576132710451806408),(366,1004405533187612826),(368,14228807826),(369,37782510941182860168790047),(370,52896887902249042893193350),(371,355820106770726929),(372,1121530462130905259),(373,131955691233424),(376,1126033512673779925),(378,1126033512673812693),(379,465519862336850895076083253388),(384,5608458766237370155039),(385,684596627222290455),(386,1053965467771469904),(388,1884190),(389,1094478076094898330),(395,340320254482875536083523078346412607545485),(397,9866182799),(398,15436562464),(399,9224435015573478654090),(400,74962034432816043828830234),(403,75566756115029123348930740),(406,15033663581),(407,2031858),(411,41543344660341407400189647196272361642),(413,102262903267360),(421,3948013103325701726225),(422,1040432131384664214),(423,10201784459),(427,72542411870119762564743199),(428,16242229475),(429,16242262243),(430,9187564044875917402320),(437,72846414644858892733243558),(440,8523413676186657964167),(445,7822230218758660685967),(448,792729753094348944),(449,1277985),(450,7674696810111240904840),(451,73451099037218123720229032),(452,73450914551760239067619503),(453,1117024664621220008),(455,123151745146895),(456,70730536107033769406750889),(457,481939042305957930),(459,9187564044875917033643),(460,9224430507025579278504),(461,9224453029973129142442),(462,102265050898493),(464,8855274878243026100282),(467,9224493566768426270901),(469,1058458625931436205),(470,75567051298966948011393192),(471,131957302051020),(472,123709890822174),(473,616563056637872149712663191697),(477,85767141957691),(483,100065222246433),(484,1116976276444995614),(493,9187573052623585460403),(497,1126024165750882418),(498,15772401778),(499,571997214079711165617330774162),(501,837699769408413722),(502,1121528812863561843),(503,1058472919313989746),(504,136355885252788),(506,1008889883777048600),(513,1884342),(517,66498779342142890883367052),(521,16845856882),(523,616566985867583820107105140768),(524,1121528813870399705),(525,15435751488),(526,1884224),(529,72846082666500015677251615),(530,579418808948415062281202778248),(531,8597025012095827361942),(532,80273610948638),(534,1035908187906162790),(536,1008906376451637281),(538,15705358563),(539,614091710584585833374241325254),(543,1116976278525190177),(544,9664061455),(547,8633913922418194497550),(548,1126033512673534135),(552,1982578),(555,8855000137771746836497),(557,1058448728716075162),(569,1121528813870252205),(573,1094503917571096746),(575,75264598474125007992398033),(580,8633490607695070879803),(583,75264524642111064458494120),(584,1490999),(586,409860003764289550),(587,1126033512673460370),(596,4612194978516896841760),(597,8523238035801190350995),(601,648567827518980118),(603,1121528814205984976),(604,819735405792378934),(605,837749804301860922),(607,136351522848936),(608,9224430493829493506189),(609,98967590600790),(610,80273610948698),(611,1053922586415644778),(612,70126220834231088546439313),(613,436892596644823057),(614,96768768655499),(615,98967590600828),(617,14564352151),(618,14899699826),(619,508942496047685664),(620,8412728729037172129949),(621,1982551),(622,819754099772031030),(623,134702188298408),(625,1040428282691068039),(626,75566829924527264950001834),(627,6863008480241096318998),(628,74961370530209113669001352),(630,616567590700032066022876512424),(641,1982694),(650,83572548124705),(674,9224435015571264102539),(686,1022419930287661190),(689,2031694),(692,15033147422),(694,1085496168627544240),(702,1884250),(710,16644833376),(715,563003285842821152),(723,16644964464),(728,1094503917638443206),(729,977334450822586399),(730,1035907085978009647),(733,1058448728514674830),(734,1126003273486385179),(735,62126769430560),(736,2031846),(737,409860003831472142),(739,2031798),(740,481917598943272974),(741,1080963972637270070),(742,8965991420966902775942),(743,68723839295536),(744,16645005524),(745,9187577560622870315190),(746,9187564032778806075537),(747,8633913992245169733770),(748,68723839295520),(749,1044962122311065775),(750,80273610948694),(751,129208119345182),(752,1040432131049119914),(754,1490974),(755,1491068),(756,1040432131183337622),(757,16644522042),(758,2031646),(759,123709622239385),(762,1004406083547447435),(763,1062978718233223343),(764,1982528),(765,1094504467595583658),(768,15503745190),(769,1085463729074946190),(770,9224489063168194805970),(773,3357699267020460384281),(774,1013431975439237276),(775,1126029113016426669),(776,131957301846188),(777,68723839074333),(785,9187573055923462873301),(786,12684107808),(788,1094477526070542490),(789,1126029114626760843),(791,508966136890007599),(792,103915594293390),(793,1080959577744744497),(796,702630265642000443),(800,8966198612941531087050),(801,1085496168560730313),(802,8486326530506415587462),(803,8892357587952331268290),(804,1121529363693240532),(805,1094477526070509718),(810,136905573990569),(811,391830761847865369),(812,1094498968359362743),(813,562985691509047322),(814,127007620407462),(816,1085497266527543328),(817,1121528813870252208),(818,409860003831472150),(819,3948017612972643278879),(820,8412728726838417309849),(823,355801964828901393),(825,10469466139),(826,515043509127709532471063355532),(827,1099011914909311159),(828,1094503917638443208),(831,8966176093294126833865),(833,15503999145),(836,8375384821547146109007),(838,136904701657257),(839,563003285842886688),(842,4462655053787590042416666524139660),(843,127008761110697),(848,1121530463808970968),(851,1085463728604979342),(852,4612194960923368480800),(853,564568668109027014758045581457),(854,1126033512673747122),(856,1058470172212674698),(858,4612194984015730270287),(859,1085496168627699853),(860,66497229585940075653529739),(861,9187573055923462799573),(862,1085496718383251629),(864,544757697290793403921059741836),(865,1040455772226904243),(866,74962366992199753001500882),(869,127008761258150),(870,819750801304248454),(871,136355885252797),(875,15772401851),(876,8560329705972183711912),(878,1085492319867273425),(880,1117026313418793143),(881,842273746773524627),(883,5050916748228279694518374927654944),(885,53199119357155448965939336),(886,1126034063570518228),(887,9224489063168194543794),(888,8117414157133615882380),(890,1040428282691272873),(892,544755278406032920444406988938),(894,103915862761628),(896,75566829861463123251609746),(898,8523413684433464967302),(899,127008760782983),(902,584376614251204040031361687691),(903,4295352335),(906,544750442702745451429784289418),(907,9224457533572756381866),(908,1491034),(909,14027415690),(914,16175112368),(915,98967590600768),(917,1126036262593773746),(919,1085496168627437740),(922,127008760971398),(924,1094503917638443174),(926,11745444009),(927,14832787602),(929,6862977020473640075402),(930,1094478076094898346),(931,1040455771018879110),(932,72846340947976033335263408),(933,68915671611056628024205327),(934,14832705692),(935,1080992561818869790),(938,8412728724089973784721),(939,96768768532615),(940,1085466478122491934),(944,1085466478122246174),(946,1121528814205984944),(948,16108036313),(951,116562394153159),(952,1126033512673271955),(953,112163810771143),(954,74962256293718160435437736),(956,71335294344913888814252206),(957,292766964282286097),(958,1103480874954039442),(963,10470252679),(964,124806650757288),(967,1026919682631073959),(968,9224286370945775779996),(971,4612194984015663161404),(973,619038935314314707081465405594),(975,85222285762590),(977,15369420952),(980,14832722058),(983,127001244287006),(984,9224394456786271568042),(985,136904432869548),(986,68917073752772812697968785),(987,3357663238223441420305),(989,1026919682631098536),(990,837755294745616398),(992,3984978655114472939567),(994,544755279439118145865691332752),(996,102264782405655),(997,1035926881885814886),(998,8966176069101918019757),(999,616566985757479887895810031776),(1005,1035911484024561697),(1007,4685689757393031021134186086137887),(1009,842259452384034902),(1011,127008760971407),(1012,824255500577259655),(1014,66498926925102680015872140),(1021,1126033510593151158),(1022,136901479989334),(1023,1126029113016328365),(1024,72845455256526777952116878),(1025,8634098644228005576842),(1026,788223404418801696),(1027,29319845736439718850330655),(1028,3357663238224448061471),(1031,9187541494984761802854),(1032,5050916747325275241643025536123037),(1033,1121528813870096557),(1036,100059182391311),(1039,102258876735520),(1040,15571148995),(1041,16644177936),(1045,12483518599),(1052,942144),(1053,1026919682966642856),(1057,9224466536920633409704),(1059,8412557569709665730702),(1060,102258474082319),(1062,5071209064983266479514344653930650),(1064,1116976276310319127),(1066,2031706),(1071,102262903136283),(1073,942110),(1074,137455330025667),(1078,126450683093025),(1079,102260621713440),(1080,14228807835),(1083,1080943078560546830),(1086,56219662807054924290195473),(1088,107204598554649),(1090,3357663241523788242961),(1091,131947905630289),(1092,6419876808651683659807),(1093,8633954479007049834522),(1095,123157785034785),(1096,68916999808162835058630795),(1098,619045284241105712912612556968),(1102,481935193277063182),(1103,75564763632452841478873227),(1105,1022411130838671439),(1106,1040455772025577647),(1107,136905372786883),(1108,3210089288933306523673),(1109,127558852821192),(1110,1121528813870399688),(1117,9150679551831715569847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576423,get4 s2576423 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576423 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c40eec6f107cd 0xa1c1b981d90372 0xd1c1a082710562 0x208420f884303d2) (w 0x18c40cc81dc8543 0x9f432e81d90372 0x7a41a383410542 0x6e6410841f1086)) (q (w 0x56c1b9865d050d 0x110415d41b98372 0x9fc00f81bb045e 0x21da0ecc1ad06e6) (w 0x5240ab822f0882 0x7ec05a81b903b2 0xafc20f816d1086 0x234121834500ee))) (q (q (w 0x100c1118221043e 0x101427a408d843e 0x37205ac0a10eaa 0xb7c12882b5013a) (w 0x29417d80ef01ee 0x15410880b507d2 0x88c42181e90476 0x2340b68221043e)) (q (w 0x1dc1a38341083e 0x1954112808d868a 0x4341ab409d868a 0x6b40f1853708e2) (w 0x12bc3a7862e816b 0x8bc05a849d096a 0xafc0ce82e90bc2 0xd142078377011a)))) (q (q (q (w 0x148406685c8816b 0x8bc0f184af0b46 0x20ac02782e5037e 0x1bc407982b501ba) (w 0xd1c1a082bf016a 0x76c0d6808d00ee 0x103c1bb82d705a6 0x2d60f48055068a)) (q (w 0x94414a82ed01ed 0x2740f48055016a 0x107c1f486551086 0xd1403b83470682) (w 0x1524204817e813b 0x1d542a0854310ca 0x1dc15f841f013a 0x27616b81ad068a))) (q (q (w 0x19540ed84e50065 0x9f4000804907d2 0x98c38d8043007a 0xb4c166809d0422) (w 0x1dc1a3841f05ae 0x37204ec08d068a 0x1bc40d480f30306 0x664028831e816b)) (q (w 0x1f40f487cd016a 0xbac1e283a9044a 0x27404683470682 0x107c32a8843081e) (w 0xe1a03ec34500ee 0xa4c03e86ed0c8e 0x107c432840f0caa 0x7a203ec34500ee))))) (q (q (q (q (w 0xeac3ff860f016a 0x107c15782a70562 0xc7205ac3470682 0x11c07940dd822e) (w 0x107c3ff819f0e36 0x3ca0b6c3470682 0x11e38d804700a2 0x11c36081990981)) (q (w 0xd1c1a0841f01ba 0x8bc22082b8808f 0x69414e871b0a8a 0x107c023819d0c1e) (w 0x7a2023c1ad057e 0x1f3419b405184a2 0x37620f818100a2 0x11a0bfc2b70d79))) (q (q (w 0x3740bf82db0cfe 0x11e1f4808d016a 0x1f1402c80090151 0x16d202cc6c10562) (w 0x6b411784410502 0x4418d87490b76 0x58c39c8169057e 0x1b7430840b58142)) (q (w 0x8cc11a8497073e 0xd0420f871b0df2 0x1d24426417f868e 0x107c006818b01aa) (w 0x2d4054817e8307 0x94c0c18245043a 0x7a41a0808d00b2 0x107c4218169068e)))) (q (q (q (w 0xfa4204809d008e 0x2a61a2807700fa 0x17dc0ba8119045d 0x2a416582af073e) (w 0x16412981830e36 0x11c421816903d2 0x107c03e83e90812 0xd1403b83470682)) (q (w 0x3ba023c09d011a 0x63c11a81bb06f6 0x1f61a0834700b2 0xb22054c1d90509) (w 0x1ac054813501a6 0x58c15f807d0e7a 0x5c439781e902de 0x9b4138806d02d2))) (q (q (w 0x35434a407d8562 0xd04158807d0012 0x100a03ec1e9068e 0xfa403e82db0cba) (w 0x5a432a821d0e5e 0x107c421817102c6 0x274046834500ee 0xbac360407d808e)) (q (w 0x11240d1843508fe 0xd0420f81e9044a 0x11c04e808d068e 0x1f603e80510276) (w 0x101424c816b09f5 0x324122822a8153 0x7c417680d90072 0x10d435683dd03be)))))) (q (q (q (q (q (w 0x107c17583e90c46 0x11c04e83470682 0x4ec11281e900fa 0x61429f4039811a) (w 0x1dc15f86470126 0x2c41734093868a 0x11bc2268535016b 0x33444e40d5895a)) (q (w 0x118206cc1ad0896 0x3640e2845f110a 0x115a06cc1ad0062 0x12d4219849b023a) (w 0x15fa08cc459093a 0x161428a844510fa 0x100406c41358a5a 0x6b406a8119026a))) (q (q (w 0x4ec11280390126 0x2341a28077057e 0x1f40188047013a 0x94c1f480588073) (w 0xe4421865503d2 0xd0420f809d00fa 0x2341a28077068e 0x892023c1290073)) (q (w 0x874126400f801e 0xd6a03ec03900b3 0x19140ae82c704be 0x2cc14382dd0dc6) (w 0xa4420f800303da 0xea41ad40938596 0x27628188ad0eca 0x17e2059c2510d81)))) (q (q (q (w 0xac4059811704ba 0xd0417582db0532 0x8bc148808d068e 0x10417c87148167) (w 0xf14120823d081e 0xadc41d819f033a 0x107c0598093013a 0xd1403b83470682)) (q (w 0x227c03440938522 0x54c0e58603036e 0x79204ec179083e 0xb6415383ab02aa) (w 0x5e404e82eb05b6 0x3c0498291068a 0x1dc023807d044a 0x11e01c808d068a))) (q (q (w 0x10e38d8043009d 0x91426d80730bf1 0x1ce3f482e4809f 0x2040cc823d0251) (w 0xd1c20f8165041e 0x85411b882a80fb 0x3cc0d48033002e 0xd1c1a080550dd6)) (q (w 0x8bc03e80650276 0xb341d7834700e6 0x1c1c281403385ae 0x4a2032c35b00de) (w 0x1c340d4806502f2 0xd1403b803300ea 0xb341d7813b044a 0xa44023804f05ae))))) (q (q (q (q (w 0x30a019c08d0072 0x8bc26d85f90042 0xe401981c9009f 0x4a2019c04705ae) (w 0x6743ff816d0f22 0xd1403b841f1076 0xb5c02740658276 0xd6403c80470072)) (q (w 0xcc03280430732 0xd1c20f813b044a 0xce0238039011a 0xe40198059001d) (w 0x3e046834500ee 0x1ec04d80270265 0xda41b3804d00ea 0xf7c1f080f701e2))) (q (q (w 0xd1c1a0841f03d2 0x7f416b81db09b6 0x1b40508203040a 0x103c149808d0432) (w 0x9e1a2800f040e 0xac407b81e909b5 0x8141a3834105b6 0xa4c10c80a10406)) (q (w 0xd140078207081e 0x1a842014027804e 0x3c1038219004e 0x674360400f868a) (w 0x1edc2274027833e 0x10cc086842e8067 0x47408884588073 0x3c2f640398072)))) (q (q (q (w 0x19bc06888548087 0x11c08880e8808f 0x6410a40478062 0x208a00cc21b018e) (w 0x158c0078043008e 0x11e00785eb001e 0x158a027c00f0b8d 0x1ae43144059801e)) (q (w 0x2e405b81330aba 0xb4432380a50032 0x9bc1a383450682 0xd7c0f781e9001e) (w 0x13c20f80470892 0x1b3c17082948033 0x196057830b016e 0x19406982e11175))) (q (q (w 0x3c0f4801905d6 0x3c197804f008e 0xd541a5856e8033 0xcbc06d8449006a) (w 0x107c41182290b82 0x1641628039008e 0x6415f800f009e 0x6416280390602)) (q (w 0x660218059001e 0x10e01884490141 0x170416386830715 0x6416982d7001e) (w 0x17041aa832e808f 0x1660078047009f 0x159c2b886b50add 0x6416b81ad06a6))))))) (q (q (q (q (q (q (w 0x1692032c04700b2 0x6b41a986b507ee 0x164007801905ae 0x3c42a8065008e) (w 0x3c00c82d70b4e 0x1142007c00f01b6 0xd541d340198bf6 0x7ac22840478822)) (q (w 0x1961ee845080b3 0x1142036c3e108a1 0xd5422840738822 0x1e62e6845080eb) (w 0x114203dc3d106b5 0xf64228407d87aa 0x24e1e98450811b 0x114204dc3d708a1))) (q (q (w 0xfa4228409d83de 0x2ce0f98450815f 0x192205bc1f108a1 0x196422840d987a2) (w 0x45e302845081e3 0x114208cc64b08a1 0x1aec228411d8d8a 0x4ce2d884508253)) (q (w 0x114209ac2f508a1 0x1bb422841538d5a 0x58e21b845082bb 0x7e20b2c2f108a1) (w 0x174c228416b87a2 0x5fe320845082db 0x11420c1c72b08a1 0x1bbc22841858dc2)))) (q (q (q (w 0x68e33c84508317 0x11420d2c67708a1 0x9bc22841a98e8a 0x71638084508373) (w 0x11420ecc49708a1 0xf4419741db88f6 0x78e1e8850283bb 0x11420f2c77108a1)) (q (w 0xa7c228411b8236 0x7b615e845083d7 0x11420f7c7fb08a1 0x18a422841f187b6) (w 0x7e6421845083e7 0x1142107c89508a1 0xe2422841c7838e 0x89639c84508423))) (q (q (w 0x1142115c26b08a1 0x7fc22842338616 0x8d61e884da83ff 0x114211dc24b08a1) (w 0x7ec228405380a6 0x52e0a5845083f7 0x1142055c0ab08a1 0x5f4228415182a2)) (q (w 0x90e1d6845082fb 0x114211cc23908a1 0x1124228424b8516 0x97e2768450849b) (w 0x114202fc05f08a1 0x57c22841398272 0x6260c4845082bf 0x11420f4c1e908a1))))) (q (q (q (q (w 0x374228405180a2 0x10e021845081bb 0x6ba023c04708a1 0x1a3c23b41af8882) (w 0x47e08f83f484d7 0x1262136c3fd0141 0x42623e84f10212 0x19a2137c43109e1)) (q (w 0x264036425584aa 0x29407386aa8133 0x9fe0b4808a81cf 0x140408484f50f69) (w 0x29406086aa8503 0x9ba060c02f09b2 0x382140c3c70502 0x88c27440e1805a))) (q (q (w 0x15c02686690972 0x3c01681690116 0x40c084826f0502 0x31a026c50109ea) (w 0x9fc02b866901ce 0xb4070804d0036 0x42408184f50a02 0xf1c140826f001e)) (q (w 0x13bc2fa806e805b 0x103c2e4829b00fa 0xbc1bf80830db2 0xd4400c84d90a0a) (w 0x17bc2e3840307fa 0x75c0ce81a11076 0x13d428083b503ce 0xb4050800f0206)))) (q (q (q (w 0x206408483c7037e 0x66140826f09a2 0x3dc438826d03fd 0x19a4188825500ae) (w 0x39426e404d867e 0x6428381d300af 0x13200cc3c7005a 0xa0408184f50a02)) (q (w 0x42405183c704de 0x640e48056809b 0x13ba00cc3c7005a 0x2b418b805b092a) (w 0xbc091808b0112 0x28c026835109b2 0x42408184f50a02 0x13ec24c800f083e))) (q (q (w 0x641e3828104de 0x12e44388098809b 0x9b418883190d9e 0x3bc1a880f7007e) (w 0xbc01480c109b2 0x137402a808b010e 0xb41e38019009a 0xa0420f826f001e)) (q (w 0x42408184f50a02 0x126408684f08033 0x143200cc01908ba 0x13bc00c84f10bb2) (w 0x6401a80a08053 0x13ec28680290452 0xbe02586d8805b 0x22a025c86d0b11)))))) (q (q (q (q (q (w 0xf8a026c1d300aa 0xd8445540578122 0x61c03d407d84ea 0x21e0b486830dea) (w 0x1f9a03ec35f00f9 0x6dc0dd818700f6 0x8643d9812c8117 0xfb203ec07d043a)) (q (w 0x14f2048c8ad0832 0x164204cc39d0c72 0xb5c00940a38bb6 0x5140df81c1079e) (w 0xd8c1b08143027e 0x146a009c1c30b2a 0xff40d284cf0b9e 0x176c11780130986))) (q (q (w 0x1c9c1b0836506be 0x4e0a28143027e 0x4c3e584010ad5 0x4e0a1813f028a) (w 0x1de3d1831900ed 0x140403b83f90b31 0x47c34740138026 0x166406c821f060e)) (q (w 0x9ec1ff83f30a02 0x4c2c3872706c2 0x5140a1813f099e 0x104c0ae40778af6) (w 0x9ec1b2835f00ee 0x133c2e787268183 0x6fc0a28143027e 0x306060851b0e4a)))) (q (q (q (w 0xffc1fd80a30a01 0x8bc0e182568147 0x133c12480c10b2a 0x50c0a2813f0e4e) (w 0xd7c05140c78a36 0x1cc05e40a386c2 0x9e41af80c70146 0x1e5c2bd40a386c6)) (q (w 0x3042ca80130b0e 0x4fc39384cf0492 0x164c28d8143028a 0x1dc0d240138146) (w 0x4e009836506be 0x4c28084050ad5 0x1de11685ea8027 0x26604c839d0a1d))) (q (q (w 0x9f2051c013064d 0x4c1f340c18026 0x366009811c818f 0x58a002c0130009) (w 0x4c3a440e18026 0x39e009879a81cb 0x1eea077c0130f69 0x4c42340f78026)) (q (w 0x47600981ec8213 0x136208fc0131121 0x4c3a5412d8026 0x50e00982ce827f) (w 0x83a0a2c01303f1 0x4c03841638026 0x686009821080e3 0x29a0d2c0131075))))) (q (q (q (q (w 0x4c3c740a78026 0x79e00983b28383 0x123a0f6c0130495 0x4c3e741f98026) (w 0x626009818883ff 0x3320a3c013028d 0x4c12f40cd8026 0x4e0098810841f)) (q (w 0x612051c0730145 0x3c21041858f62 0x137c06e81f48423 0x62415140dd8402) (w 0x9cc13b80e1054a 0x10840ec80dd02ba 0x4cc0b3807500e6 0xc1f7815702b2))) (q (q (w 0x3740ec40e18002 0x30415382a90692 0xdfc12180af080e 0x1d403980e102da) (w 0x1c001813302ce 0x4e2057c3ef02b2 0x1d40e281d903e2 0x57a06ec07303de)) (q (w 0x16402381530506 0x5f4358800b0366 0x6840f780dd0012 0x1cc38283e5001e) (w 0xfbc099816700ea 0x15c07a400b815e 0xab43bc80b703ca 0xa943d48395025e)))) (q (q (q (w 0x93415186b104c6 0x1cfc205405780e6 0x4943be405985c2 0xfc206ec0f301ea) (w 0x37409a812d06fe 0x1c5c1cd805900ca 0xe640e0803d0092 0x34004862b0472)) (q (w 0x1d403981e900ae 0x554057813302ce 0x2e1f283ef0016 0x1cc15586c30181) (w 0x83c017403d80ea 0xf40e280d90d1a 0xa9400481d905c2 0x76c0608289051a))) (q (q (w 0x1cc03a82ab03da 0x76a017c00b04c2 0x9cc00582ab0ee6 0xbe03a8073005e) (w 0xf6105819704a5 0x1cc0ae84090345 0x1dbc06c404980ea 0x2f413880498092)) (q (w 0x15e005807500e6 0x1cc02b82770179 0x6ec151405780ea 0x1c1c01283c10312) (w 0xd2414381a30002 0x9dc0bf82730016 0x4d40178057072a 0x84403a807302ca)))))))) (q (q (q (q (q (q (q (w 0x124005405980e6 0x240c6404980b2 0x137c36c81d9049a 0x3940ae81610366) (w 0x9c4365828d02fe 0x2c130807500e6 0xbc02b819b072a 0x1b32005c04900b2)) (q (w 0xbe0c9818f049a 0xbda024c68d02b5 0x7a406e8343043e 0x1084024824d007a) (w 0xb841008117018e 0x24022803b03b2 0xee0ae8001001a 0xf612681550325))) (q (q (w 0x5740c7813b01d5 0x472022c00b007a 0x8dc1188045029a 0x7641708117038a) (w 0x116005803b007a 0x71c05982dd0295 0x1024455405783ca 0xd0c076833280b3)) (q (w 0xa3c04280a880cb 0x6b402c837f06da 0x66c0cc83f1096e 0x6d402b81910282) (w 0xc017814d0366 0x1084007803d008a 0x574021800b0076 0xee1bf82c2805f)))) (q (q (q (w 0xf600880b70182 0x10a426386670975 0x1160e28159098a 0x194091819f0701) (w 0x44060833f013e 0x3041bf82c30662 0x4404a80b702b6 0x137c0d680450006)) (q (w 0xf8c08b868d06ba 0xcfc192800f0016 0x174202bc2410662 0x196029874d00b2) (w 0x6ba014c4050051 0xdb414780830112 0x8bc037840902c6 0xa40aa814f0306))) (q (q (w 0x484032812d0c86 0x2439a8149005e 0xb8404d88710006 0xd0c007813504ca) (w 0xa600580530086 0xf4318812300d1 0xbc198812d00ae 0x2dc39a804900ca)) (q (w 0x240f2808f012a 0x8040a380030022 0x45c346805307c6 0x2619f81350052) (w 0x7dc01786cb00b1 0x1e1a017c14700a2 0xf63658735025a 0x1e2024c05900a5))))) (q (q (q (q (w 0xdfc08f836d004a 0x80401e80490e9a 0x150a012c68d00a6 0xbc06480251116) (w 0xf8c1008325038a 0xd740d6868d00a6 0x3c09a8029022e 0x1802012c0090016)) (q (w 0x7a4096800d008a 0x24012824d0d86 0xf8c08b835d035a 0xc94007800b0052) (w 0x105403d4009826a 0x6740eb40258826 0x87400240298cea 0x34c2ae81d8805f))) (q (q (w 0x208a01ec09d0826 0x2040ca85ed0ef6 0x6140b4816f045e 0xf4055802f000a) (w 0x37c071824f04a2 0x1620981a9048a 0x14b4234810d0949 0x10f4085849c807b)) (q (w 0x118a022c03908c2 0x1f6a024c49f1102 0xb2028c41d0802 0x15e10e80538922) (w 0x46406980751005 0x104c08d8233049a 0xba02cc1eb0172 0x84c1e5402f8432)))) (q (q (q (w 0x512032c1cb0c06 0x107c0f5824f04a2 0x1600281f280df 0x1ec203cc7e30061) (w 0x104c1264081804a 0x21609e83908107 0x7fa013c141004d 0x5640b540138026)) (q (w 0x23e06584808113 0x2560898423020d 0x10d204dc2350061 0x133c0c0819700b2) (w 0x87c10b821b0316 0x4341c18477000a 0x14f404e84130aa2 0x91412c853c80b3))) (q (q (w 0x10042df880e813f 0x694117853d0aee 0x86410e81a90426 0x8f204fc09f01b6) (w 0x87426781790c4a 0x27420980db0432 0x12d204fc09f0a7a 0xc8202cc09f00b2)) (q (w 0xfdc2f6885501a2 0x1da41a883250bd6 0xdcc018800f035a 0x7f41138125003e) (w 0x5ac0f4813b042a 0x27e001801b003a 0x13403581cb06d5 0x3c1138125013e)))))) (q (q (q (q (q (w 0x7a410a81fd002a 0xc00d801d02d6 0xcc2bf404d8276 0x1112019c521095e) (w 0x27e23484a5016a 0x27c1c981751009 0x1ac06a81ab017e 0x4b41a88103024e)) (q (w 0x103410f837f035a 0x10d41b9804d06f2 0xc4007800706a6 0x740b581e9003e) (w 0xc72026c0030036 0xe1417b406b808a 0x1ac054c055024e 0x1702057c00f00d7))) (q (q (w 0x1341ba80af043e 0x7f400a801f1056 0x740b581e9042a 0x1702026c0030036) (w 0x5ac02680af8016 0x2ce001801b003a 0x2c059821f00d5 0x54415800f009a)) (q (w 0x5ac0f4821503fa 0x56001801b003a 0x5c402b83730b81 0x5ac0fe8015028a) (w 0x7400f801b042a 0xc200ac41f0006 0x73c117401d81d2 0x169c00585d70b4a)))) (q (q (q (w 0x6b401881dd07ee 0x17040ac80150002 0x7e2f685eb003a 0x13601883f7087d) (w 0xc4026885101f5 0x174229404d81a2 0x194092822f1002 0x22425f81e907ee)) (q (w 0x13410d80b9042e 0x3c00185ed01a2 0x7400f80150062 0x7e2e088550bd6) (w 0x22a422f404d843e 0x7a02ec5130936 0x1f043e440658432 0xcc07f83a5013e))) (q (q (w 0x8bc031803101aa 0xac01482f68067 0xc09380a900aa 0xcc22340038282) (w 0x114319833b0882 0x2c0fd81ad0006 0x7a4026882b001e 0x7c01883fd00ae)) (q (w 0x540008743045e 0x10043ed831c8007 0x1940a340158062 0x15c00a81590006) (w 0x2fa001c04d003e 0x344058841b0202 0x14a424e852d08c2 0xc402680030a1e))))) (q (q (q (q (w 0x1421280448007 0x7a400580170172 0xff401a81190156 0xc114800f0002) (w 0x14b4295853d02b2 0x30a00ac0bf0356 0x774010802f08e6 0x7e00a800f07fa)) (q (w 0x4fc0ce85bd01f9 0x21c10c802f034a 0x218c0ee80210aa6 0x564045841f07fa) (w 0x7e001801f045e 0x134c1a8810304b9 0x80c103806d0456 0x107c3ab8109037e))) (q (q (w 0x2ac04e8015001e 0x7c00181590232 0x3fc01a84a2802b 0x109422080450966) (w 0x5c05c8015045e 0x7a40058005015a 0x7c02c81190156 0x8a4007800102b2)) (q (w 0x78c04140018006 0xbc0274015886a 0x20c0f480050302 0x4001801503c6) (w 0xe03386a68003 0x5621684010bb9 0x8ba00bc1d50189 0x5a40d2401f8bae)))) (q (q (q (w 0x14ea014c1bb037a 0x744117402b887e 0xce1c7812a805f 0x8ba020c0410261) (w 0x5e4117404d8396 0x16610c80a0809f 0x62032c2350041 0x32432b4067880a)) (q (w 0x14ac309848480d7 0x130c03cc2dd00f2 0x1642bb821d0082 0x40ee80310a82) (w 0x1661368235066a 0x162043c60b0a25 0x18940f5405980ca 0xc400081e90a56))) (q (q (w 0x107c02c81b90142 0x199414b4089866a 0x16b2045c5830792 0x8a41868583006a) (w 0xc341e480b10116 0x1bc0f440898112 0x28401885410002 0x27e06680fe8117)) (q (w 0x2c404380a9863a 0x16404480570116 0x27c2be4087866a 0x22c05880870aaa) (w 0xcd402c808900ae 0x22c20284e6810f 0x22c058808700ae 0x22419a805900ae))))))) (q (q (q (q (q (q (w 0x12d42ec849c810f 0xb72043c0870936 0x20c0f481450aba 0x107c0008219013a) (w 0xd42f340ab80ae 0x2ac11480570116 0x21c05587190167 0x21e02c83350112)) (q (w 0x119c044c3f708e9 0x2a422e40b5810e 0x1164233840505fe 0x2cc05a808708ca) (w 0xcd40438469016a 0xc34015408780b2 0x1222054c0870042 0xbf420085330016))) (q (q (w 0x8407c803d0a1e 0x3c0818351064a 0x43402c8335060e 0x17540a840b3810e) (w 0x107c10c8045028a 0x127c054805900ae 0xd4405983b104e6 0xc1c00780870206)) (q (w 0x2ce05985e5066a 0x2a405980ab00cd 0x21c010833500b2 0x21c04480208153) (w 0x122422f40898152 0x6423680ab0016 0x16420282fd0802 0x40c1a883250042)))) (q (q (q (w 0x11a4183800f010e 0x22419a80a908ca 0xcd40ee80ae810f 0x17c45180048113) (w 0x154c2b783f30086 0x2842ba80310ace 0x176401a4043883e 0x14ec2d6858300bf)) (q (w 0xfdc04480430056 0x9aa021c0890086 0x11b2043c469010e 0x1ff405040898802) (w 0x402080788153 0xc40508043066a 0xff405485770a82 0x22c19a40418086))) (q (q (w 0x1040508043043a 0x22e10c804280f3 0x1f40fd809f0359 0x1040218335063a) (w 0xb7204fc0790162 0x107c045814500d6 0x274021821d00f2 0xd2020c041013e)) (q (w 0x104016406b85c6 0x128a020c079080a 0x129425a849d00be 0x17e03280418082) (w 0x10c010807d00cd 0x33424a850e80cf 0x1e6010810d0162 0xc5418780270ce9))))) (q (q (q (q (w 0x542013c05506a2 0x15c000806f00f2 0x9c19f812d0076 0x3c07c806708e6) (w 0x43c08280450092 0x15c020803d0206 0x1fb201dc04300be 0x1754409812905de)) (q (w 0x144010403d80aa 0x11aa01dc03b0082 0xec104803b010e 0xec1fe84668083) (w 0x117406685c280a3 0x119c0218405006a 0x119422c847708d2 0x1a2423840358076))) (q (q (w 0x19c01381fb0012 0x11bc01a8103008a 0x11a4007841f0016 0x15c0f4846508ee) (w 0x10c020803b00a2 0x2601d84670112 0x1a5c3ba4027843e 0xee0008746806b)) (q (w 0x201a020c2170011 0x13f4277847d0652 0x10e01884050e32 0x4dc05d80b70bd1) (w 0x29c26685e100a3 0x180402c81d10006 0x138c028400382aa 0x1e240e484cd0bc2)))) (q (q (q (w 0x55430080030eea 0x196c291400380b2 0x12e200804a80a3 0x51a02ac2ff0679) (w 0x15e02080090436 0x21542f580d100a1 0x1b40ef803107ee 0x3cc052873f07e2)) (q (w 0xfc266819d01da 0x5ec18d8069006e 0x7a409280db00ae 0x16420f800b0012) (w 0x2fc0aa83350002 0xde2f680410356 0xe00181cd0109 0x2c01d8041006e))) (q (q (w 0xde2e38059066a 0x158c42a88090bd5 0xde2f68037045e 0x87c016c4050059) (w 0xc740048031006e 0x99c10d806e806f 0x16400480010106 0xdc0298001866a)) (q (w 0xa01bc05903d2 0xcd401d80590016 0x2fc08888230082 0x2410f80370356) (w 0xdc01680208007 0x34412480768077 0xfdc42a85eb01b6 0x2c00e80370042)))))) (q (q (q (q (q (w 0xec0018059066a 0xe004803b043e 0xc20180270b82 0xc000802c8007) (w 0xdc010805903d2 0x6c2013c5ed0007 0x164005835d0e9e 0xc94001849d096a)) (q (w 0x24013831906a2 0xdc0818335001e 0x1792004c0030612 0x7a4004849b0002) (w 0xa2000c00300b2 0xf92001c155069a 0x3441f540098002 0x144c2ec8564801f))) (q (q (w 0xb6001822e804f 0xde33280550061 0x8bc02d80ad0005 0x17ac40485c30cca) (w 0x742e38855004e 0x153c077802a8007 0x841fb858d1046 0x408881150706)) (q (w 0xc01080e90006 0x7600084208007 0x8ba015c035045d 0x18c07e4035914a) (w 0xe00185c08077 0x159422a885f0995 0xce406740418b1e 0xea40e04051865a)))) (q (q (q (w 0x89405180bd0d1a 0xde4023807500e6 0x156134820e808f 0x15e33181bf02e5) (w 0x7e202cc0930841 0x10402b82210446 0xb1a020c00308e6 0x1041bc86a100b2)) (q (w 0x16cc00080030136 0x11c02082bf060a 0x2062020c0030136 0x3d406480fd041a) (w 0x8140f086b700a2 0xc1c11782190406 0x5c02a81d103f2 0x11c1bc84730cc6))) (q (q (w 0x5e02080030136 0x7e4021820300fd 0x10e0e981d500fa 0xcb404c8417019d) (w 0x3ec035830280a3 0x14407a80c90066 0x13240d3822f0676 0x8ec3b2872f0ada)) (q (w 0xc4c17980310086 0x50c16a812905de 0x11c0208017057e 0xc1bc88a70136) (w 0x14843ef8888802f 0x221c01382c10b52 0x14642ec858e804f 0x1062cb85248067))))) (q (q (q (q (w 0x102021c3a10a25 0xcc013886f006e 0x3c0214027802e 0x179a019c5cb110e) (w 0x1c6401980410bb2 0x13f200bc027002e 0x5c28c8579001e 0x1352007c31d004e)) (q (w 0x436b40178002 0xce000860c804f 0x79a01bc00100e1 0x40ff40418002) (w 0x11e00082b28087 0x252009c0010025 0xcc1d840018002 0x8ba019c0130086))) (q (q (w 0x6dc1174043830e 0x1560aa822e80a3 0x8ba02bc759045d 0x8fc11740598102) (w 0x18e22d822e80bf 0x8ba033c5e9045d 0x12ac117406b86e2 0xa6014822e80db)) (q (w 0x1be25786a90969 0x126a038c1270081 0x223c039c50f001e 0x129c2b486e680eb) (w 0xce24f803280ef 0x11e16b802f008d 0x24201bc037020d 0x87c1a7407980f6)))) (q (q (q (w 0x154016801f00ff 0x3fc2e18302803f 0x20e10f810e8103 0x1262042c3fb0a65) (w 0x21e10684f1001e 0x21604380970109 0x1cc00785d90969 0x207c039c009010a)) (q (w 0x214007806e810b 0x14f2037c07300ea 0x14dc294852f0952 0x1e5c2524073801e) (w 0x127424d84b50492 0x12bc253806f095a 0xeec12d406f80e6 0x2343f340738a26))) (q (q (w 0xb602a802d00ce 0x143c24e870f011d 0x1bc038809880cf 0x21600185ec80eb) (w 0xc7405f807504b1 0x1a203ac08500a6 0xb400f801b00fe 0x7404d800900ea)) (q (w 0x26042831d00a6 0x1ef200dc07100cd 0x11e200fc49b1092 0x19cc26b82470076) (w 0x6c0e18073003e 0x1bc042800900e2 0x1104040805c8037 0x70c018821f088e))))))))) (q (q (q (q (q (w 0x214029800b103e 0x110418e809b00de 0x15fa005c0090036 0x157c25780091012) (w 0x127a004c00b0a42 0x9242a8400b8006 0x14442a5803509ae 0x99c13084f50a4e)) (q (w 0x26106831d0012 0x6e020821f0209 0x64042821f0089 0x6200fc20d0012) (w 0x21410680090106 0x214081801f0036 0x6e10680090032 0x127c024821f0005))) (q (q (w 0x6c10680090032 0x26007881e8007 0x3c10680bf09e1 0x14a004c31d0012) (w 0x2404d81fb00fa 0x26001831d010a 0xe5c028400f90c6 0x8642ef805500ae)) (q (w 0x198c16b80768037 0x12d403084330ec2 0x1ebc10c801b02ee 0x126c24e84a1001e) (w 0x83418e80090932 0xca004c0850006 0x40c00181130002 0xf410d81f88003)))) (q (q (q (w 0x4c087804b0432 0x64000809b0706 0x21400481030042 0x52000c003041a) (w 0x40068011000e 0x1c453800a800f 0x1054000c0030002 0x1e02180008007)) (q (w 0x2004c04f0001 0x5c000400b81e2 0x3e0138000801b 0x2008c0e70001) (w 0x7cc000401380b2 0x5e02f8000802b 0x200cc0630001 0x1b4000401b884e))) (q (q (w 0x860128000803f 0x3da000c0050001 0x1610e80090432 0x40c02380370089) (w 0x9e0f1800c804b 0x72012c0250225 0x171c015801d8042 0x8c39a4021804e)) (q (w 0x1ec1b780350036 0x171c02a80070012 0xf043304007804e 0x94009836f078a) (w 0x1c028802f009a 0x171c0108055017e 0x1e2003c00d004e 0x4437e4009801e))))) (q (q (q (w 0xe0018019002e 0x1b2c01a806b050d 0x874028800300f6 0x1c02a8005002a) (w 0x218a001c053004e 0xe2007c05b01fa 0x4007810f00e2 0x324002821f017e)) (q (w 0x1c10c80290006 0x6013805300aa 0x3f43cf801f01ad 0x32401f8001020a) (w 0xa402d821f0006 0x14c02a80070432 0x16fc41c4001804e 0xff42b840018002))) (q (w 0x7740f180090002 0x994000c00d00ca 0x162a080008007 0x10141fe800b09e9) (w 0x1400e80030002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h92 h95 h96 h103 h107 h109 h119 h123 h126 h128 h136
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576423 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),(R u63 (R u59 Z3035 59) 63),(R u65 Z24 65)⟩,⟨Z400,Z1763,(R Z3946 u96 96),Z400⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u59 Z2186 59),Z4043,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1058,Z2682,(R Z4130 u109 109),Z1058⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1436 92),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u65 Z128 65)⟩,⟨Z491,Z1875,(R (R Z3969 u79 79) u103 103),Z491⟩,⟨Z797,(R (R (R Z2300 u47 47) u61 61) u173 173),Z4061,Z797⟩,⟨(R u82 Z1115 82),(R Z2752 u119 119),(R Z4157 u126 126),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1497 u95 95),(R Z3906 u103 103),(R u65 Z232 65)⟩,⟨Z606,Z2019,(R Z3994 u103 103),Z606⟩,⟨(R u82 Z910 82),Z2463,(R Z4082 u107 107),(R u82 Z910 82)⟩,⟨Z1190,Z2898,Z1190,Z1190⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1689 65) 98),(R Z3925 u96 96),Z310⟩,⟨Z704,(R (R Z2112 u107 107) u109 109),Z4027,Z704⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2583 82) 98),(R Z4111 u103 103),(R u82 Z997 82)⟩,⟨Z1248,(R Z2961 u123 123),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1331 82),(R u92 Z3112 92),(R u65 Z28 65)⟩,⟨Z404,(R u98 Z1826 98),Z3952,Z404⟩,⟨Z780,Z2224,Z4047,Z780⟩,⟨Z1065,Z2697,Z4135,Z1065⟩⟩,⟨⟨Z172,Z1447,Z3756,Z172⟩,⟨(R Z509 u66 66),(R u98 Z1936 98),(R Z3974 u79 79),(R Z509 u66 66)⟩,⟨Z821,Z2333,(R (R Z4067 u96 96) u103 103),Z821⟩,⟨Z1126,Z2783,(R Z4164 u126 126),Z1126⟩⟩,⟨⟨(R u65 Z239 65),Z1504,Z3911,(R u65 Z239 65)⟩,⟨Z618,Z2028,Z4008,Z618⟩,⟨Z917,(R Z2482 u128 128),Z4094,Z917⟩,⟨Z1211,(R (R Z2907 u119 119) u128 128),Z1211,Z1211⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 (R Z1729 u2 2) 34),(R Z3930 u109 109),(R (R Z348 u79 79) u103 103)⟩,⟨Z716,(R u98 Z2148 98),Z4031,Z716⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2624,(R Z4115 u107 107),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1268,Z2994,Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1370 92),(R u127 Z3161 127),(R u65 Z32 65)⟩,⟨(R u65 Z441 65),(R u98 Z1836 98),Z3959,(R u65 Z441 65)⟩,⟨Z785,Z2262,Z4052,Z785⟩,⟨Z1074,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4142,Z1074⟩⟩,⟨⟨(R Z190 u66 66),Z1478,Z3896,(R Z190 u66 66)⟩,⟨Z519,(R u98 Z1944 98),(R Z3978 u79 79),Z519⟩,⟨(R u82 (R u65 Z864 65) 82),Z2370,(R Z4072 u96 96),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2804 u126 126),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z281,Z1534,Z3915,Z281⟩,⟨Z634,Z2054,Z4017,Z634⟩,⟨Z953,(R Z2487 u128 128),(R Z4102 u126 126),Z953⟩,⟨Z1218,Z2912,Z1218,Z1218⟩⟩,⟨⟨Z380,(R u98 Z1735 98),Z3936,Z380⟩,⟨Z720,(R u98 Z2157 98),(R Z4035 u96 96),Z720⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2643 u119 119),(R Z4120 u107 107),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1277,(R Z3017 u126 126),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u92 Z1424 92),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u65 Z117 65)⟩,⟨(R u65 Z449 65),(R u98 Z1841 98),(R Z3964 u79 79),(R u65 Z449 65)⟩,⟨Z789,Z2268,Z4056,Z789⟩,⟨(R u82 Z1108 82),(R Z2747 u119 119),Z4150,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1491,Z3901,(R u65 Z225 65)⟩,⟨Z546,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3984,Z546⟩,⟨(R u82 Z903 82),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z4076 u96 96),(R u82 Z903 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2881 u55 55) u64 64) u184 184),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z3919 u79 79),(R Z296 u66 66)⟩,⟨(R (R Z667 u79 79) u109 109),(R Z2059 u103 103),(R Z4022 u103 103),(R (R Z667 u79 79) u109 109)⟩,⟨Z963,Z2538,(R Z4107 u103 103),Z963⟩,⟨(R Z1232 u96 96),Z2956,(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨Z389,(R u98 Z1740 98),(R Z3940 u79 79),Z389⟩,⟨Z735,(R u98 Z2163 98),(R Z4039 u107 107),Z735⟩,⟨Z1051,Z2678,(R Z4124 u109 109),Z1051⟩,⟨Z1286,(R u63 (R u59 Z3025 59) 63),Z1286,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R u82 Z1325 82) 92),(R u63 (R u59 Z3036 59) 63),(R u65 Z25 65)⟩,⟨Z401,Z1782,(R Z3949 u103 103),Z401⟩,⟨Z777,(R u59 Z2190 59),Z4044,Z777⟩,⟨Z1059,Z2690,(R Z4131 u109 109),Z1059⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1440 92),Z3635,(R u65 Z129 65)⟩,⟨Z497,Z1888,(R (R Z3970 u79 79) u107 107),Z497⟩,⟨Z814,(R (R (R Z2302 u47 47) u61 61) u173 173),Z4063,Z814⟩,⟨(R u82 Z1119 82),Z2753,Z4158,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1499 u95 95),(R Z3907 u107 107),(R u65 Z233 65)⟩,⟨(R u92 Z607 92),Z2020,(R Z3996 u107 107),(R u92 Z607 92)⟩,⟨(R u82 Z912 82),Z2465,(R Z4084 u109 109),(R u82 Z912 82)⟩,⟨Z1191,Z2901,Z1191,Z1191⟩⟩,⟨⟨Z320,(R u98 (R u65 Z1692 65) 98),Z3927,Z320⟩,⟨Z705,(R (R Z2116 u107 107) u109 109),Z4028,Z705⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 (R u82 Z2586 82) 98),(R Z4112 u103 103),(R u92 (R u82 Z998 82) 92)⟩,⟨Z1262,(R Z2964 u123 123),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),(R u92 Z3113 92),(R u65 Z29 65)⟩,⟨Z405,(R u98 Z1827 98),Z3954,Z405⟩,⟨Z782,Z2230,Z4048,Z782⟩,⟨Z1069,Z2699,Z4136,Z1069⟩⟩,⟨⟨Z174,(R (R (R Z1470 u31 31) u61 61) u157 157),Z3848,Z174⟩,⟨(R Z510 u66 66),(R u98 Z1937 98),(R Z3975 u79 79),(R Z510 u66 66)⟩,⟨(R (R Z826 u79 79) u96 96),Z2339,(R (R Z4068 u96 96) u107 107),(R (R Z826 u79 79) u96 96)⟩,⟨Z1129,Z2789,Z4165,Z1129⟩⟩,⟨⟨Z244,Z1510,Z3912,Z244⟩,⟨Z621,Z2051,Z4012,Z621⟩,⟨Z948,(R Z2484 u128 128),Z4096,Z948⟩,⟨Z1212,(R (R Z2909 u119 119) u128 128),Z1212,Z1212⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1730 98),Z3931,(R (R Z350 u79 79) u103 103)⟩,⟨Z717,(R u98 Z2151 98),Z4032,Z717⟩,⟨(R u82 Z1008 82),Z2630,(R Z4117 u107 107),(R u82 Z1008 82)⟩,⟨Z1271,Z2995,Z1271,Z1271⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u92 Z1375 92),(R u127 Z3163 127),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),(R Z3960 u126 126),(R u65 Z443 65)⟩,⟨Z786,Z2265,(R Z4053 u103 103),Z786⟩,⟨Z1075,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4144,Z1075⟩⟩,⟨⟨(R Z191 u66 66),Z1479,(R Z3897 u79 79),(R Z191 u66 66)⟩,⟨Z522,(R u98 Z1948 98),(R Z3979 u79 79),Z522⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2380 u109 109) u126 126),(R Z4073 u96 96),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1156,(R Z2805 u126 126),Z1156,Z1156⟩⟩,⟨⟨Z283,(R (R Z1548 u96 96) u126 126),Z3916,Z283⟩,⟨Z650,Z2055,Z4018,Z650⟩,⟨Z960,Z2488,(R (R Z4103 u103 103) u107 107),Z960⟩,⟨Z1224,Z2943,Z1224,Z1224⟩⟩,⟨⟨Z382,(R u98 Z1736 98),Z3937,Z382⟩,⟨Z721,(R u98 Z2158 98),Z4036,Z721⟩,⟨(R u82 Z1012 82),(R (R Z2645 u119 119) u123 123),(R Z4121 u107 107),(R u82 Z1012 82)⟩,⟨Z1280,(R u63 (R u59 Z3019 59) 63),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u92 Z1428 92),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u65 Z125 65)⟩,⟨(R u65 Z450 65),Z1850,(R Z3965 u79 79),(R u65 Z450 65)⟩,⟨Z791,Z2269,Z4058,Z791⟩,⟨(R u82 Z1109 82),(R Z2748 u119 119),(R Z4152 u126 126),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1494 u95 95),Z3902,(R u65 Z226 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3986,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z906 82),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4077 u96 96),(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2883 u55 55) u64 64) u184 184),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R (R (R Z1630 u31 31) u64 64) u160 160),Z3922,Z300⟩,⟨(R (R Z668 u79 79) u109 109),(R Z2060 u103 103),(R Z4023 u107 107),(R (R Z668 u79 79) u109 109)⟩,⟨Z964,Z2539,(R Z4108 u103 103),Z964⟩,⟨(R Z1233 u96 96),Z2958,(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨Z392,(R u98 Z1742 98),Z3943,Z392⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z2166,(R Z4040 u109 109),(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨Z1052,Z2679,(R Z4126 u109 109),Z1052⟩,⟨(R u18 Z1306 18),(R u63 (R u59 Z3029 59) 63),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u92 (R u82 Z1328 82) 92),(R u63 (R u59 Z3037 59) 63),(R u65 Z26 65)⟩,⟨Z402,(R (R Z1793 u103 103) u107 107),(R Z3950 u107 107),Z402⟩,⟨Z778,(R (R Z2192 u47 47) u171 171),Z4045,Z778⟩,⟨Z1063,Z2691,(R (R Z4132 u109 109) u126 126),Z1063⟩⟩,⟨⟨(R u65 Z130 65),(R (R u92 Z1441 92) u96 96),Z3639,(R u65 Z130 65)⟩,⟨Z498,(R (R Z1900 u103 103) u109 109),(R (R Z3971 u79 79) u109 109),Z498⟩,⟨Z816,Z2329,(R Z4064 u126 126),Z816⟩,⟨(R u82 Z1120 82),Z2755,Z4160,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1500,(R Z3908 u109 109),(R u65 Z237 65)⟩,⟨(R u92 Z611 92),Z2021,(R Z3998 u109 109),(R u92 Z611 92)⟩,⟨(R u82 Z914 82),Z2466,Z4090,(R u82 Z914 82)⟩,⟨Z1192,Z2904,Z1192,Z1192⟩⟩,⟨⟨Z329,(R u98 (R u65 Z1694 65) 98),(R Z3928 u103 103),Z329⟩,⟨Z706,(R u34 Z2131 34),Z4029,Z706⟩,⟨(R u82 Z999 82),(R u98 (R u82 Z2587 82) 98),(R (R Z4113 u103 103) u126 126),(R u82 Z999 82)⟩,⟨Z1265,Z2965,Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1341,(R u92 Z3117 92),(R u65 Z30 65)⟩,⟨(R u65 Z437 65),(R u98 Z1828 98),Z3955,(R u65 Z437 65)⟩,⟨Z783,Z2233,(R Z4049 u126 126),Z783⟩,⟨Z1070,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4139,Z1070⟩⟩,⟨⟨Z184,(R (R (R Z1471 u31 31) u61 61) u157 157),Z3854,Z184⟩,⟨Z512,(R u98 Z1938 98),(R Z3976 u79 79),Z512⟩,⟨(R u82 (R u65 Z859 65) 82),Z2345,(R (R Z4069 u96 96) u109 109),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2795,(R Z4167 u126 126),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z275,Z1516,Z3913,Z275⟩,⟨Z622,Z2052,Z4014,Z622⟩,⟨Z950,(R Z2485 u128 128),Z4098,Z950⟩,⟨Z1214,(R (R Z2910 u119 119) u128 128),Z1214,Z1214⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1731 98),Z3934,(R (R Z351 u79 79) u103 103)⟩,⟨Z718,(R u98 Z2152 98),(R Z4033 u126 126),Z718⟩,⟨(R u82 Z1009 82),(R (R Z2641 u119 119) u123 123),(R Z4118 u107 107),(R u82 Z1009 82)⟩,⟨Z1273,Z3001,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1393 u95 95) u123 123),(R u127 Z3165 127),(R u65 Z115 65)⟩,⟨(R u65 Z446 65),(R u98 Z1838 98),(R Z3962 u79 79),(R u65 Z446 65)⟩,⟨Z787,Z2266,(R Z4054 u107 107),Z787⟩,⟨(R u82 Z1103 82),Z2736,Z4146,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1481,Z3899,(R u1 Z212 1)⟩,⟨Z531,(R u98 Z1950 98),(R (R Z3980 u79 79) u126 126),Z531⟩,⟨(R u82 Z901 82),(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),(R Z4074 u96 96),(R u82 Z901 82)⟩,⟨Z1167,Z2859,Z1167,Z1167⟩⟩,⟨⟨Z287,(R (R Z1552 u96 96) u126 126),(R Z3917 u126 126),Z287⟩,⟨Z652,Z2056,(R Z4019 u96 96),Z652⟩,⟨Z961,Z2525,(R (R Z4104 u103 103) u109 109),Z961⟩,⟨Z1227,Z2947,Z1227,Z1227⟩⟩,⟨⟨Z383,(R u98 Z1737 98),Z3938,Z383⟩,⟨Z722,(R u98 Z2160 98),Z4037,Z722⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),(R Z4122 u107 107),Z1023⟩,⟨Z1282,(R u63 (R u59 Z3023 59) 63),Z1282,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u92 Z1429 92),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u65 Z126 65)⟩,⟨(R u65 Z452 65),Z1852,(R (R Z3966 u79 79) u96 96),(R u65 Z452 65)⟩,⟨Z794,(R (R (R Z2297 u47 47) u61 61) u173 173),Z4059,Z794⟩,⟨(R u82 Z1113 82),(R Z2749 u119 119),Z4155,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1495 u95 95),(R Z3903 u96 96),(R u65 Z227 65)⟩,⟨(R (R Z561 u79 79) u107 107),(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3988 u96 96),(R (R Z561 u79 79) u107 107)⟩,⟨(R u82 Z907 82),(R (R (R Z2460 u47 47) u64 64) u176 176),(R (R Z4078 u96 96) u126 126),(R u82 Z907 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2884 u55 55) u64 64) u184 184),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z3923,Z308⟩,⟨(R (R Z670 u79 79) u109 109),Z2064,(R Z4024 u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z966,(R u34 (R u18 Z2561 18) 34),(R Z4109 u103 103),Z966⟩,⟨(R Z1234 u96 96),(R Z2959 u123 123),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z395,(R u98 (R Z1745 u66 66) 98),Z3944,Z395⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u59 Z2173 59),Z4041,(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1053,Z2680,(R Z4127 u109 109),Z1053⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u63 (R u59 Z3030 59) 63),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u92 (R u82 Z1329 82) 92),Z3111,(R u65 Z27 65)⟩,⟨Z403,(R (R Z1794 u103 103) u107 107),(R Z3951 u109 109),Z403⟩,⟨Z779,Z2223,Z4046,Z779⟩,⟨Z1064,Z2696,Z4134,Z1064⟩⟩,⟨⟨Z139,(R (R u92 Z1446 92) u96 96),Z3665,Z139⟩,⟨(R Z506 u66 66),(R u98 Z1932 98),(R Z3972 u79 79),(R Z506 u66 66)⟩,⟨Z818,Z2332,(R Z4066 u96 96),Z818⟩,⟨(R u82 Z1121 82),Z2782,Z4163,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1503,Z3909,(R u65 Z238 65)⟩,⟨Z613,Z2025,Z4006,Z613⟩,⟨(R u82 (R Z916 u66 66) 82),Z2470,Z4092,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1202,(R (R Z2906 u119 119) u128 128),Z1202,Z1202⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1695 65) 98),(R Z3929 u107 107),Z332⟩,⟨Z715,(R u98 Z2145 98),Z4030,Z715⟩,⟨(R u82 Z1000 82),Z2623,(R (R Z4114 u107 107) u109 109),(R u82 Z1000 82)⟩,⟨Z1267,Z2989,Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1369 92),(R (R Z3118 u123 123) u128 128),(R u65 Z31 65)⟩,⟨(R u65 Z440 65),(R u98 Z1829 98),Z3957,(R u65 Z440 65)⟩,⟨Z784,Z2261,(R Z4050 u96 96),Z784⟩,⟨Z1072,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4140 u126 126),Z1072⟩⟩,⟨⟨Z185,(R (R (R Z1473 u31 31) u61 61) u157 157),Z3895,Z185⟩,⟨Z518,(R u98 Z1943 98),(R Z3977 u79 79),Z518⟩,⟨(R u82 (R u65 Z862 65) 82),Z2368,(R Z4070 u96 96),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2800 u126 126),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z276,Z1532,Z3914,Z276⟩,⟨Z628,Z2053,(R Z4016 u126 126),Z628⟩,⟨Z952,(R Z2486 u128 128),Z4100,Z952⟩,⟨Z1215,(R Z2911 u128 128),Z1215,Z1215⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1732 98),Z3935,(R (R Z352 u79 79) u103 103)⟩,⟨Z719,(R u98 Z2154 98),Z4034,Z719⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z2642 u119 119) u123 123),(R Z4119 u107 107),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1274,(R Z3016 u126 126),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u92 Z1423 92),Z3197,(R u65 Z116 65)⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),(R Z3963 u79 79),(R u65 Z447 65)⟩,⟨Z788,Z2267,(R Z4055 u109 109),Z788⟩,⟨(R u82 Z1107 82),Z2744,Z4148,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1490,Z3900,(R u65 Z221 65)⟩,⟨Z541,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3982,Z541⟩,⟨(R u82 Z902 82),Z2435,(R Z4075 u96 96),(R u82 Z902 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z3918,Z288⟩,⟨(R (R Z666 u79 79) u109 109),Z2057,Z4021,(R (R Z666 u79 79) u109 109)⟩,⟨Z962,Z2537,(R Z4105 u103 103),Z962⟩,⟨(R Z1230 u96 96),Z2948,(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨Z386,(R u98 Z1739 98),(R Z3939 u126 126),Z386⟩,⟨Z723,(R u98 Z2161 98),(R Z4038 u103 103),Z723⟩,⟨Z1038,Z2647,(R (R Z4123 u107 107) u126 126),Z1038⟩,⟨Z1285,(R u63 (R u59 Z3024 59) 63),Z1285,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u92 Z1430 92),(R u127 Z3255 127),(R u65 Z127 65)⟩,⟨Z486,Z1866,(R Z3968 u79 79),Z486⟩,⟨Z796,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4060,Z796⟩,⟨(R u82 Z1114 82),(R Z2750 u119 119),Z4156,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1496 u95 95),Z3905,(R u65 Z231 65)⟩,⟨(R (R Z563 u79 79) u107 107),Z2011,Z3992,(R (R Z563 u79 79) u107 107)⟩,⟨(R u82 Z909 82),Z2462,(R Z4080 u103 103),(R u82 Z909 82)⟩,⟨Z1182,Z2897,Z1182,Z1182⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1666 1) 34),Z3924,Z309⟩,⟨Z700,Z2100,Z4025,Z700⟩,⟨Z967,(R u98 (R u82 Z2577 82) 98),(R Z4110 u103 103),Z967⟩,⟨Z1235,(R Z2960 u123 123),Z1235,Z1235⟩⟩,⟨⟨Z399,Z1746,Z3945,Z399⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u59 Z2180 59),Z4042,(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨Z1057,Z2681,(R Z4129 u109 109),Z1057⟩,⟨(R u82 Z1319 82),(R u63 (R u59 Z3031 59) 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
