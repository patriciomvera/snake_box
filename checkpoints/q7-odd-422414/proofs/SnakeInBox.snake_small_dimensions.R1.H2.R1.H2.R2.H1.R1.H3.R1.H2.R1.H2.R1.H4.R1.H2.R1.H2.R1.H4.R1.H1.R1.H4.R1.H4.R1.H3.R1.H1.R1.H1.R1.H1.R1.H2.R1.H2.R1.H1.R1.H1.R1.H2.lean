import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443220149) (lf 68725987057755) (lf 136349643374616)) (node (lf 114910844559503) (lf 68723570860061) (lf 1126029664382959786) (lf 105565599039546)) (node (lf 12550627475) (lf 963880284776317062) (lf 139104933028053) (lf 16643981414)) (node (lf 15637749897) (lf 132505178579089) (lf 1007679) (lf 15637749897))) (node (node (lf 10134610055) (lf 1515577) (lf 6510338139) (lf 138548935098396)) (node (lf 14161436819) (lf 139100905971869) (lf 1135039063399170220) (lf 12885737536)) (node (lf 10403111055) (lf 13893214411) (lf 2039929) (lf 10403111055)) (node (lf 15906349229) (lf 963886882651390098) (lf 8657969249) (lf 15906349229))) (node (node (lf 10403029131) (lf 106115288604825) (lf 133056142262434) (lf 16241680498)) (node (lf 12282175639) (lf 4722659250934311682080) (lf 4722875450107926020144) (lf 16913031292)) (node (lf 53330676293649) (lf 8707854109071898132620) (lf 8255135803) (lf 53330676293649)) (node (lf 132503030800529) (lf 531476438915268630) (lf 3187075) (lf 132503030800529))) (node (node (lf 918828891648401546) (lf 138001394393267) (lf 136904835670185) (lf 16643981358)) (node (lf 101715094462613) (lf 1646787) (lf 138005018468531) (lf 136353804124246)) (node (lf 30239724216359) (lf 44535523123217) (lf 139104664527037) (lf 30239724216359)) (node (lf 102816619585683) (lf 15101239449) (lf 136349106503696) (lf 102816619585683)))) (node (node (node (lf 1597575) (lf 4353710855362368126998) (lf 139103322218709) (lf 100066027552796)) (node (lf 792713258540826760) (lf 106115557187741) (lf 68727060930605) (lf 12482986042)) (node (lf 3394471143134332141580) (lf 1646791) (lf 1135041812513849524) (lf 138554572243056)) (node (lf 102815948431499) (lf 132506252353681) (lf 909375) (lf 102815948431499))) (node (node (lf 13355901063) (lf 66524816023577) (lf 6376087631) (lf 12215148598)) (node (lf 86321931657363) (lf 9298010295745849426076) (lf 7584210991) (lf 138551351017536)) (node (lf 1261710) (lf 1679437) (lf 576527280676700216) (lf 1261710)) (node (lf 4058562945784431820814) (lf 14832804051) (lf 3293443) (lf 4058562945784431820814))) (node (node (lf 11476885643) (lf 9150449853405433594024) (lf 57731273252903) (lf 12482723886)) (node (lf 118209782161559) (lf 106115490054320) (lf 132506789224625) (lf 13825253454)) (node (lf 1400995) (lf 4058707078016750108686) (lf 2056435) (lf 1400995)) (node (lf 1080961228892078224) (lf 14430036119) (lf 9664053264) (lf 1080961228892078224))) (node (node (lf 43433863553039) (lf 138001260109979) (lf 16040960227) (lf 12214362166)) (node (lf 12416393367) (lf 1745097) (lf 1126034063570387122) (lf 16107044954)) (node (lf 92370185240710) (lf 62128917192721) (lf 1139548161054703804) (lf 92370185240710)) (node (lf 6863008549520194945170) (lf 16711950489) (lf 10200924184) (lf 6863008549520194945170)))) (node (node (node (lf 1335443) (lf 101717107957911) (lf 139103322218653) (lf 113260167282716)) (node (lf 936845489248239752) (lf 103916399599773) (lf 16175177901) (lf 133053390143546)) (node (lf 121506572230797) (lf 15638077641) (lf 8121147479) (lf 121506572230797)) (node (lf 7315267629) (lf 50033618231379) (lf 2048238) (lf 7315267629))) (node (node (lf 84122371432583) (lf 106115288719529) (lf 436900847076114464) (lf 13825064995)) (node (lf 954862087519248530) (lf 4362592303) (lf 1974511) (lf 14362894422)) (node (lf 35736342732825) (lf 15906480331) (lf 16712016057) (lf 35736342732825)) (node (lf 62126769446959) (lf 1745045) (lf 3178821) (lf 62126769446959))) (node (node (lf 24740957921293) (lf 9150449853405299277976) (lf 4353927053985891008550) (lf 13825065006)) (node (lf 12282159239) (lf 614467) (lf 1085498367650955440) (lf 136353267253326)) (node (lf 1384611) (lf 113813078204559) (lf 68727732019293) (lf 1384611)) (node (lf 32439284441139) (lf 14430150809) (lf 13087408144) (lf 32439284441139))) (node (node (lf 13892722831) (lf 1126003273486450842) (lf 16846266571) (lf 12214550582)) (node (lf 1269787) (lf 47834058006599) (lf 2007157) (lf 15033221216)) (node (lf 12416524455) (lf 123709085573321) (lf 1056891) (lf 12416524455)) (node (lf 12416622771) (lf 1117010369560772760) (lf 13087473688) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 101167352135830) (lf 1008927826794610844) (lf 10469818396)) (node (lf 12013723795) (lf 139101174472885) (lf 139104396091597) (lf 113262583201856)) (node (lf 990878240020267148) (lf 15638012041) (lf 7986896951) (lf 990878240020267148)) (node (lf 12685025453) (lf 63228026183699) (lf 8658067521) (lf 12685025453))) (node (node (lf 900812294115631238) (lf 136901614297257) (lf 15101305041) (lf 1335386)) (node (lf 10268893331) (lf 1581121) (lf 62129856946257) (lf 16107724912)) (node (lf 53330676293661) (lf 14027432077) (lf 8389615707) (lf 53330676293661)) (node (lf 132504104607917) (lf 1761367) (lf 3309923) (lf 132504104607917))) (node (node (lf 95118293082253) (lf 4501284810151336230938) (lf 66528037642281) (lf 827438)) (node (lf 7896026202252887867526) (lf 1663171) (lf 4501537042520552914994) (lf 14362124374)) (node (lf 1482921) (lf 1071971074416656526) (lf 4722929499900524331068) (lf 1482921)) (node (lf 100617462112403) (lf 16711868617) (lf 123154966773776) (lf 100617462112403))) (node (node (lf 1187857) (lf 35738222026781) (lf 1126030764565872842) (lf 131953610063926)) (node (lf 10537361547) (lf 118211393167559) (lf 136905641320661) (lf 138553498501216)) (node (lf 11879653513) (lf 123709085573265) (lf 1056831) (lf 11879653513)) (node (lf 12685090997) (lf 4501428942933745811482) (lf 123155503644696) (lf 12685090997))))) (node (node (node (node (lf 1138823) (lf 16443154581) (lf 53332555816989) (lf 138548666662936)) (node (lf 97316510998665) (lf 68723839311901) (lf 1126030763894587562) (lf 13087752250)) (node (lf 12550627467) (lf 1646665) (lf 139104933028021) (lf 16912449638)) (node (lf 1400875) (lf 132506252353737) (lf 974943) (lf 1400875))) (node (node (lf 11208351879) (lf 35737953558553) (lf 6510338135) (lf 376867)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 1957999) (lf 131954281152576)) (node (lf 10335993998) (lf 113813212455051) (lf 66528440393785) (lf 10335993998)) (node (lf 15906218125) (lf 1089987672217763986) (lf 8657969217) (lf 15906218125))) (node (node (lf 10403045515) (lf 136902151184553) (lf 827491) (lf 16644333688)) (node (lf 14429659287) (lf 4722659250934043246624) (lf 4722875450107657584688) (lf 117661569302606)) (node (lf 417827) (lf 1695823) (lf 16980599027) (lf 417827)) (node (lf 132504104607889) (lf 4353854987594686316566) (lf 83572547584016) (lf 132504104607889))) (node (node (lf 918828892453707914) (lf 103916399583387) (lf 131957033337000) (lf 16912449582)) (node (lf 10268893333) (lf 1679555) (lf 133605898215603) (lf 138552827412566)) (node (lf 30239724199943) (lf 62128917192783) (lf 139104664395965) (lf 30239724199943)) (node (lf 133603213631667) (lf 16711852185) (lf 138548129792016) (lf 133603213631667)))) (node (node (node (lf 1204363) (lf 4353710855362368028694) (lf 123709890928797) (lf 102265050841116)) (node (lf 936828446616682632) (lf 139101174472891) (lf 13429788191944442740780) (lf 123157785346106)) (node (lf 103914386186389) (lf 15638012103) (lf 1135043461982617780) (lf 136355683172466)) (node (lf 12550774955) (lf 8855446076609906966728) (lf 778303) (lf 12550774955))) (node (node (lf 13356032135) (lf 106115288719541) (lf 6376054863) (lf 12483584058)) (node (lf 99516339626131) (lf 9298023808193998979228) (lf 7449927759) (lf 13825065027)) (node (lf 1228942) (lf 7315628109) (lf 576527280676601912) (lf 1228942)) (node (lf 4058562945234340462606) (lf 16443416787) (lf 3350935) (lf 4058562945234340462606))) (node (node (lf 13624369291) (lf 9150449853405433594008) (lf 4353927054535982596166) (lf 12885426222)) (node (lf 12282159251) (lf 12953551032) (lf 1085498367919587536) (lf 13825261646)) (node (lf 1466531) (lf 114912858300559) (lf 16846315707) (lf 1466531)) (node (lf 1080969475564863632) (lf 118211594469526) (lf 100065222246416) (lf 1080969475564863632))) (node (node (lf 9731956875) (lf 138001260044443) (lf 16040960171) (lf 13087719478)) (node (lf 12416393365) (lf 1745101) (lf 1099011914909499570) (lf 16241279066)) (node (lf 100066766635142) (lf 123709085573325) (lf 1139548161054572732) (lf 100066766635142)) (node (lf 8929043885775664726162) (lf 16711753881) (lf 100065759117336) (lf 8929043885775664726162)))) (node (node (node (lf 1597587) (lf 100617327796375) (lf 139103053717661) (lf 117658213859356)) (node (lf 10134659219) (lf 139100906021037) (lf 16980484301) (lf 136351925076026)) (node (lf 121508719730843) (lf 14027399305) (lf 8121147447) (lf 121508719730843)) (node (lf 11879686315) (lf 63228026200147) (lf 8658067577) (lf 11879686315))) (node (node (lf 92919001325703) (lf 106115288719513) (lf 576514084926357536) (lf 13825761358)) (node (lf 1237015) (lf 4228341815) (lf 16175194319) (lf 1597530)) (node (lf 53328528777241) (lf 13758980237) (lf 136905574121656) (lf 53328528777241)) (node (lf 62125695688721) (lf 16443482325) (lf 3227973) (lf 62125695688721))) (node (node (lf 86321394720907) (lf 1531963) (lf 1908841) (lf 14362001454)) (node (lf 14429642887) (lf 680003) (lf 1085497268139327664) (lf 138552290541646)) (node (lf 1417379) (lf 131405532684431) (lf 4722929499901061333084) (lf 1417379)) (node (lf 32439284424723) (lf 15101255881) (lf 113259361976336) (lf 32439284424723))) (node (node (lf 13892706443) (lf 1126003273486385306) (lf 15906463915) (lf 123157516910646)) (node (lf 50031738724379) (lf 56630151028807) (lf 68727597867123) (lf 131956428636256)) (node (lf 11342766217) (lf 132505178595529) (lf 1056887) (lf 11342766217)) (node (lf 12685058227) (lf 1117015867118911640) (lf 113259898847256) (lf 12685058227)))) (node (node (node (lf 10134560903) (lf 828762948696850582) (lf 1135030266232471708) (lf 131951865233436)) (node (lf 14161207443) (lf 106115557073053) (lf 139104396091565) (lf 117660629778496)) (node (lf 990895282651873428) (lf 1663051) (lf 7986798679) (lf 990895282651873428)) (node (lf 11879686285) (lf 133605092925651) (lf 8658034801) (lf 11879686285))) (node (node (lf 900812294652502150) (lf 136901614297241) (lf 15101296848) (lf 15033720928)) (node (lf 100615582834835) (lf 2398355985748246003744) (lf 62129856716849) (lf 16241942642)) (node (lf 35736342700049) (lf 15906611405) (lf 8389615675) (lf 35736342700049)) (node (lf 132503030833297) (lf 52232641470487) (lf 3342691) (lf 132503030833297))) (node (node (lf 112710479126669) (lf 4501284810151336165402) (lf 136905372803273) (lf 835630)) (node (lf 1253401) (lf 1728707) (lf 134706483716307) (lf 14362132566)) (node (lf 1482925) (lf 1071971074416623758) (lf 139105067180221) (lf 1482925)) (node (lf 133602945179827) (lf 14430052505) (lf 9664512016) (lf 133602945179827))) (node (node (lf 97316511015053) (lf 68723839311931) (lf 1126030764565872810) (lf 133053121708086)) (node (lf 12550643867) (lf 113812943986823) (lf 136905641320629) (lf 16643981413)) (node (lf 15637815465) (lf 132505178595473) (lf 1007735) (lf 15637815465)) (node (lf 12416622741) (lf 4501428942383386017818) (lf 10201382936) (lf 12416622741))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 68725718605853) (lf 10940022812)) (node (lf 114910844559501) (lf 106115557187765) (lf 1941613) (lf 113262180548666)) (node (lf 837755303000948874) (lf 7047028807) (lf 1135043461982863540) (lf 133057014022256)) (node (lf 32438747504683) (lf 123709085524113) (lf 974911) (lf 32438747504683))) (node (node (lf 13355835527) (lf 66524816023607) (lf 6510338127) (lf 1335342)) (node (lf 15944596496403) (lf 7084401006900703232156) (lf 7584211047) (lf 133053792796736)) (node (lf 10335993998) (lf 13893197963) (lf 576527280676700264) (lf 10335993998)) (node (lf 4058562945784431853606) (lf 1744981) (lf 8657838145) (lf 4058562945784431853606))) (node (node (lf 11476787339) (lf 136902151184537) (lf 860261) (lf 16912769148)) (node (lf 100615582834823) (lf 106115557171377) (lf 132507192107217) (lf 13825163342)) (node (lf 811043) (lf 44535523139655) (lf 2072827) (lf 811043)) (node (lf 864788446778294416) (lf 14430134471) (lf 85771570872336) (lf 864788446778294416))) (node (node (lf 1171471) (lf 138001394393243) (lf 136355079848104) (lf 102266795671606)) (node (lf 101715094462601) (lf 1745091) (lf 1126034063570518226) (lf 15033172058)) (node (lf 56628540203047) (lf 53331750412305) (lf 139104127525053) (lf 56628540203047)) (node (lf 133602945163411) (lf 16711950537) (lf 85772107743256) (lf 133602945163411)))) (node (node (node (lf 1335435) (lf 4353710854812276670486) (lf 139103322218701) (lf 105563585773596)) (node (lf 936845489248256140) (lf 103916399665309) (lf 16980517101) (lf 12483084346)) (node (lf 121506572230805) (lf 13490512009) (lf 8121147507) (lf 138554706460786)) (node (lf 12550758539) (lf 8855378520966094717072) (lf 4722915986902753198142) (lf 12550758539))) (node (node (lf 13745036271623) (lf 101717107974297) (lf 1843297) (lf 12886237248)) (node (lf 99516339658901) (lf 4362592315) (lf 7449927727) (lf 13826023502)) (node (lf 10335993998) (lf 14027432139) (lf 16712114409) (lf 10335993998)) (node (lf 1450033) (lf 1810645) (lf 3178789) (lf 1450033))) (node (node (lf 13624500363) (lf 9150418326558640242840) (lf 4353927054535982596134) (lf 548910)) (node (lf 14429642899) (lf 12953551024) (lf 1085498367919587504) (lf 131955220676686)) (node (lf 1859747) (lf 114912858267791) (lf 2056379) (lf 1859747)) (node (lf 1080969475564830864) (lf 15101255893) (lf 102264245534736) (lf 1080969475564830864))) (node (node (lf 113809185431691) (lf 846779546229620890) (lf 15906660555) (lf 113261912113206)) (node (lf 12416393353) (lf 116561924391106) (lf 9224471048769685307570) (lf 16643981402)) (node (lf 1384489) (lf 132505178595533) (lf 1139548160517701820) (lf 1384489)) (node (lf 8929061900174174208146) (lf 1117015867253227720) (lf 102264782405656) (lf 8929061900174174208146)))) (node (node (node (lf 873787397950750854) (lf 828762948696850582) (lf 139103053652125) (lf 10469720092)) (node (lf 10403094675) (lf 139100906021021) (lf 16980484269) (lf 138550948364346)) (node (lf 121508719730829) (lf 1908937) (lf 7986896999) (lf 121508719730829)) (node (lf 12684992683) (lf 63228026216531) (lf 8658067569) (lf 12684992683))) (node (node (lf 92919001391241) (lf 136902151184567) (lf 4722803383716721328160) (lf 14362001443)) (node (lf 47830433718291) (lf 4228341807) (lf 1958095) (lf 15033983072)) (node (lf 35736342732817) (lf 14832771277) (lf 2056315) (lf 35736342732817)) (node (lf 62126769446929) (lf 14832803989) (lf 3342661) (lf 62126769446929))) (node (node (lf 112709673787531) (lf 33539064487979) (lf 66528037642343) (lf 737326)) (node (lf 14429905047) (lf 811075) (lf 1990771) (lf 14362034262)) (node (lf 1482915) (lf 1071971074416656582) (lf 4722929499901061333052) (lf 1482915)) (node (lf 63225878470707) (lf 16711950551) (lf 117657408552976) (lf 63225878470707))) (node (node (lf 13892706439) (lf 1126002723126591642) (lf 16040878251) (lf 12214640694)) (node (lf 50031738707987) (lf 56630687948871) (lf 68727597867061) (lf 133055940280416)) (node (lf 15637749927) (lf 114912858284177) (lf 1056879) (lf 15637749927)) (node (lf 12148170901) (lf 4501428942933745877066) (lf 117657945423896) (lf 12148170901)))) (node (node (node (lf 11208302727) (lf 101167352037526) (lf 1135030266232406172) (lf 133051376877596)) (node (lf 12013756563) (lf 139101174472877) (lf 132507057627309) (lf 12885639232)) (node (lf 990895282651873420) (lf 50033081294923) (lf 7986798647) (lf 990895282651873420)) (node (lf 15906250925) (lf 118211795902611) (lf 8658034785) (lf 15906250925))) (node (node (lf 1138699) (lf 106115288703129) (lf 1859683) (lf 1335398)) (node (lf 118207768879251) (lf 4722659250934311747632) (lf 4722875450107926216784) (lf 16643981379)) (node (lf 53328528744465) (lf 14832738445) (lf 8255332443) (lf 53328528744465)) (node (lf 106114751733905) (lf 531476438915366982) (lf 3244397) (lf 106114751733905))) (node (node (lf 112711552868493) (lf 103916399648939) (lf 136905372803241) (lf 16107044910)) (node (lf 252219172996694036) (lf 1859779) (lf 134706483716275) (lf 131955757547606)) (node (lf 98967590600866) (lf 1071970524325265550) (lf 139105067049149) (lf 98967590600866)) (node (lf 102816485367955) (lf 16711868569) (lf 131951059927056) (lf 102816485367955))) (node (node (lf 114908697059469) (lf 68723570860085) (lf 1071986468854513834) (lf 136351656640566)) (node (lf 102814874558611) (lf 118211393151111) (lf 139104664576213) (lf 16107044966)) (node (lf 12416524425) (lf 132506252353741) (lf 1007727) (lf 12416524425)) (node (lf 16443187381) (lf 1810525) (lf 131951596797976) (lf 16443187381))))) (node (node (node (node (lf 1335431) (lf 4353710855362368127014) (lf 68725987057693) (lf 10469359644)) (node (lf 114910844559497) (lf 106115557187757) (lf 68727060930637) (lf 117660227125306)) (node (lf 1286173) (lf 14027399367) (lf 1117027414004367540) (lf 136355548954736)) (node (lf 32438747488267) (lf 132505178546321) (lf 909407) (lf 32438747488267))) (node (node (lf 11208417415) (lf 66524279136281) (lf 6376087639) (lf 12214255651)) (node (lf 46731190542357) (lf 9298023808194401697964) (lf 7584211023) (lf 136352327729216)) (node (lf 1261718) (lf 927853687049044106) (lf 4722911483303528562744) (lf 1261718)) (node (lf 4058562945784431853582) (lf 1745107) (lf 3162371) (lf 4058562945784431853582))) (node (node (lf 13624270987) (lf 136901614182553) (lf 65427989127207) (lf 12214255662)) (node (lf 118207768879239) (lf 106115490054320) (lf 132507192107185) (lf 123159127523406)) (node (lf 1368227) (lf 4058707078566841466894) (lf 16980598971) (lf 1368227)) (node (lf 1080969475564863656) (lf 14430134423) (lf 10939924496) (lf 1080969475564863656))) (node (node (lf 25839664226311) (lf 102816351084699) (lf 1117024664621220008) (lf 105565330604086)) (node (lf 10268893321) (lf 1679561) (lf 1126034063570518194) (lf 835674)) (node (lf 100616656707719) (lf 62127843434513) (lf 1139548161054703836) (lf 100616656707719)) (node (lf 133603213598867) (lf 15101141145) (lf 10939990040) (lf 133603213598867)))) (node (node (node (lf 1597579) (lf 101717107957927) (lf 123709890863261) (lf 13087506460)) (node (lf 936845489248256136) (lf 139100906021045) (lf 16175177933) (lf 131953878499386)) (node (lf 103914386186381) (lf 1712329) (lf 8121147495) (lf 138555109113976)) (node (lf 837764100167843978) (lf 1728595) (lf 2056431) (lf 837764100167843978))) (node (node (lf 40133852274697) (lf 136901614297269) (lf 576514084926357584) (lf 1597603)) (node (lf 954862087250813074) (lf 4362592311) (lf 7449731119) (lf 14362001475)) (node (lf 18143888220177) (lf 14832738507) (lf 16712114361) (lf 18143888220177)) (node (lf 35737416622097) (lf 2007253) (lf 3326245) (lf 35737416622097))) (node (node (lf 15944059559947) (lf 9150449853405433495704) (lf 4353927054535982366758) (lf 1597486)) (node (lf 118209782145171) (lf 12953518256) (lf 1085498367919390896) (lf 133054732320846)) (node (lf 10773348927599370633250) (lf 131405666967695) (lf 2072701) (lf 10773348927599370633250)) (node (lf 1466419) (lf 16711868629) (lf 105562780467216) (lf 1466419))) (node (node (lf 9731956871) (lf 1126003273486450858) (lf 15906660523) (lf 117659958689846)) (node (lf 828746454143238280) (lf 1630279) (lf 1126033512673722546) (lf 16912449626)) (node (lf 11879653543) (lf 114912858316945) (lf 1139544861982818492) (lf 11879653543)) (node (lf 1482805) (lf 1008923978503880856) (lf 105563317338136) (lf 1482805)))) (node (node (node (lf 1105927) (lf 101167352135846) (lf 1135030266232471756) (lf 123155772080156)) (node (lf 10403111059) (lf 106115557138589) (lf 15906480301) (lf 13087801408)) (node (lf 846763051944411276) (lf 1646729) (lf 7986896983) (lf 846763051944411276)) (node (lf 15906218155) (lf 50033618214931) (lf 8658067553) (lf 15906218155))) (node (node (lf 110511187435657) (lf 101717107875993) (lf 576514084926259232) (lf 14362632278)) (node (lf 47832447000599) (lf 4228309039) (lf 1974385) (lf 1597542)) (node (lf 53328528777233) (lf 15906513101) (lf 8389615731) (lf 53328528777233)) (node (lf 106114751766673) (lf 16443416725) (lf 3318163) (lf 106114751766673))) (node (node (lf 112710479093899) (lf 4501284810151336230954) (lf 66528037642313) (lf 15033172014)) (node (lf 118209782145159) (lf 1630403) (lf 4501537042520553046066) (lf 123159664394326)) (node (lf 1417385) (lf 936862535504150670) (lf 4722929499901061201980) (lf 1417385)) (node (lf 102816619602099) (lf 15101255833) (lf 9664413712) (lf 102816619602099))) (node (node (lf 927820697673220230) (lf 1548349) (lf 15235375275) (lf 12214648886)) (node (lf 10537361555) (lf 47834057990151) (lf 139104933028083) (lf 136354475212896)) (node (lf 12416589993) (lf 132506252353743) (lf 1056863) (lf 12416589993)) (node (lf 16443154611) (lf 4501428942933745877018) (lf 10201284632) (lf 16443154611)))) (node (node (node (lf 13355786375) (lf 100617260679318) (lf 1135028616360984732) (lf 136349911810076)) (node (lf 14161240211) (lf 139101174472861) (lf 139104127393965) (lf 123158187999296)) (node (lf 990895282651824268) (lf 50033081278475) (lf 7986667575) (lf 990895282651824268)) (node (lf 12684992653) (lf 133605092909203) (lf 8658034753) (lf 12684992653))) (node (node (lf 9597722763) (lf 136902151184565) (lf 13060754226330580041762) (lf 16107462768)) (node (lf 10268893319) (lf 4722659250934311747616) (lf 4722875450107926216752) (lf 16644595832)) (node (lf 53330676293657) (lf 15906480269) (lf 8255332411) (lf 53330676293657)) (node (lf 132504104607913) (lf 531476438915366934) (lf 3252619) (lf 132504104607913))) (node (node (lf 112711552966797) (lf 103916399648923) (lf 132506789159081) (lf 16241279022)) (node (lf 252219172996694024) (lf 11953940565911115726914) (lf 134706483585203) (lf 133055269191766)) (node (lf 1368103) (lf 1712209) (lf 139104664527069) (lf 1368103)) (node (lf 133603213615283) (lf 16711950549) (lf 133050571571216) (lf 133603213615283))) (node (node (lf 97316511015049) (lf 68723570860077) (lf 1126030764565676202) (lf 138550679928886)) (node (lf 102814874558603) (lf 927851487757353094) (lf 139104664576181) (lf 16241279078)) (node (lf 15637881001) (lf 123709085556881) (lf 1007711) (lf 15637881001)) (node (lf 12685058197) (lf 53332555817045) (lf 133051108442136) (lf 12685058197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c460d981b50c95 0x1c442e481b10b9d 0x129425386ca8e23 0x1c5618782ec8e27) (w 0x196a225c50f0895 0x197238bc6fd0952 0x1c5e38b84a5095a 0x114238cc1af0585)) (q (w 0x115437b445182ca 0xdbc1ac471b8de2 0x1c7e0da82c28e3b 0x1492390c3db05d9) (w 0x191a391c4550a1e 0x130a392c2b1055e 0x15042c64727836a 0x1bf41b485da8e53))) (q (q (w 0x1cb60b882188e57 0x143c397c4a50b19 0xabc11282068e63 0xb6416e84788e67) (w 0x1cde11082188e6b 0xd6c39cc32d0e29 0xdbc1ba82ec8e77 0x16cc2df85bc86eb)) (q (w 0x692245c2df0916 0x136c23c45b382ca 0x16fe0d882c28b7b 0x1cf637484030c35) (w 0x4aa39fc2790c35 0x114c2924741817e 0xda409e84368e87 0x1d1e15a864a8e8b)))) (q (q (q (w 0x1d2615682af0cc9 0x1d2e28785110db5 0x1d3621084230da9 0x1d2c380851b0dc1) (w 0x1b5c21386e48e9f 0x1444329474d8e9a 0x147c33e47518cc2 0x144c33747538a22)) (q (w 0xd723a9c7530dc2 0x144c33b473b8e76 0x147438047558a1e 0x19223aac7550cfa) (w 0x523abc2b1055a 0x4b23acc14b03ce 0xc2c232475b81aa 0x1d7e13d82bc8ebb))) (q (q (w 0x6923b0c1fd0a15 0xcdc26647638362 0x113a3b2c58f09a2 0x1154295476788aa) (w 0x1dae28785930ed3 0xc1c17f836d05d9 0x1dbe0f881e88edb 0x132a3b8c27b057d)) (q (w 0x123423c4773891a 0x1dde11e815c8eeb 0x49a3bcc0c30255 0x1df6329877b8186) (w 0x49c06080c30cdd 0x1ac431b80148eff 0x1e0e15682c08f03 0x47a3c2c1bf059d))))) (q (q (q (q (w 0x14e434a4787853e 0x169434547898d12 0x166437c478b8d02 0x1b942d2869c8f1b) (w 0x1acc31c80148f1f 0x1bbc21386e28c73 0x191436080148f23 0x1a5c31680148f27)) (q (w 0x18ec35a80148f2b 0x1a0c31580148c77 0x1e5e07b80f90c57 0xb3c3ccc1990551) (w 0x16ac2da479b8596 0x10ea2dac5af05be 0xbb4206879d86d6 0xbb23cfc3e707c2))) (q (q (w 0xb323d0c40d0812 0xa742b687a3833a 0x1dde12087768f4b 0x1b52390c3d10e41) (w 0x1b123d3c4290856 0x1b1a3d4c63900e6 0x82a3d5c63b00e6 0xdac17647ad8442)) (q (w 0x19c23d8c6990f5f 0x9623d9c66f084e 0x147c33347b5839e 0x18a400a47b78d36) (w 0x30407747b98cd6 0x89437047bb8466 0x1bda3dec69b0cde 0x1efe339869f044a)))) (q (q (q (w 0x4a23e0c23b0431 0x1f1608187c380e6 0x19ac336879f0cfd 0xa2c32287768f8f) (w 0xa1c3bb47c9850e 0x523e5c6650c52 0xadc32447cd8206 0x1f1400a47cf8cca)) (q (w 0x18a633586290cda 0x5723e8c5370aad 0x52c13747d38c6e 0x1dde2a387770292) (w 0x1ddc322c64502b9 0x198a3eac23d0482 0x1d4a3ebc67f056e 0x16ba3ecc3d707d2))) (q (q (w 0x49a2d5c14f0b56 0x1f6e08085af8172 0x1f323eec5470b21 0x9c231bc6370d62) (w 0x11413a47cd8516 0x1cc3ca47df8252 0x1f8e03986508fc3 0x1f960a3814b043d)) (q (w 0x1f9e08181010c71 0xf2a3f0c7e10d31 0x192a3f4c2d705b6 0x1c943f5c667056e) (w 0x1a9c28686a48fdb 0x1a6c28b86a48fdf 0x10c04e80148fe3 0x35409581270432)))))) (q (q (q (q (q (w 0x1fd625185908fe7 0x1a9a3fbc4f709cd 0x1c223fcc5990b26 0x1a9a3fdc6d306ee) (w 0x10ea3fec59b0b46 0x1a8c17687a106fa 0x1bda3ffc6970d52 0x1bda400c5970b26)) (q (w 0x1a9a401c59b0b42 0x1bda402c69f0b3a 0x201640285a50b3e 0xa74403c1b90599) (w 0x180c2ca85fc9013 0x203616b83009017 0x203e35b84a50d71 0x204604a810b0161))) (q (q (w 0x1eec09383b103fe 0x204e11982cb0182 0x205637f83950dcd 0x205e13d82790c41) (w 0x186240cc5370b19 0x198a40dc68d04f2 0x1a6240ec6070506 0x2086325881f895e)) (q (w 0x208e312864f0029 0x209634d84270d39 0x209e3f487e50029 0x2541da810d0161) (w 0x1ab431980149053 0x20ae0a381688c67 0x133c266831108c9 0x146c28a86de905b)))) (q (q (q (w 0x1bcc2ce8706905f 0x78410c48039006 0xc3c18a84d09063 0x1be420286e49067) (w 0xcdc25048358c2e 0x20e605b820a906f 0xafa41dc4f30a51 0x564125483d8506)) (q (w 0x56c126424b849e 0x15dc38c424f82ae 0x75412c483f8b16 0x55c0ad82489083) (w 0x211600281049087 0x1954038883f0bad 0x109421086c50d3a 0x19c40b286e6907f))) (q (q (w 0x21260ea84d6908f 0xaa2425c4210f51 0x6b40d3484d83f2 0x34c0668014909f) (w 0x7c40fc827090a3 0x21560ea820c90a7 0x215e36384290dc9 0x16b42d3c5c10b4d)) (q (w 0x175a2d6c14f0002 0x135a2e0c7e700de 0xeec10444d78afe 0xeee2c5857f09b2) (w 0xb3c42cc1ad0351 0x1fc077485b82ca 0x217e1d880b090bb 0x69a430c3170071))))) (q (q (q (q (w 0xa043e84863835e 0x219e183880c90cb 0x21a606880cb0029 0x82a435c2270415) (w 0x219c1ac486d8446 0x15dc3b8486786ba 0x73c104486f8b16 0x21ce0d682c290e3)) (q (w 0x21d611182250c01 0x1b1243bc2a90591 0x215e42b8421084a 0x14a243cc1650415) (w 0x101c2ab487b844e 0x21fe1b982ec90fb 0x1102440c1650355 0x1d40954441829a))) (q (q (w 0x11402384829107 0xeee27983ba910b 0x11ea443c2250585 0x5941034889891a) (w 0x223613c82be9117 0x81a447c58b0aee 0x12342b3489183aa 0x225603281a69127)) (q (w 0x225e02480450251 0x6a244cc3af0a0d 0x754104489b82ca 0x227e0fb856a913b) (w 0x15b42b382010a0d 0x228e0de80889143 0xb02452c37306b5 0x108437348a784ee)))) (q (q (q (w 0x212c3d548a98de2 0x212e42b834300ea 0x40434484210d15 0x22b61d9856c9157) (w 0x208a457c4f30da5 0xc5c04848b180ea 0x162c2bb871e9167 0x22d6145856a8e3f)) (q (w 0x22de32e81af0bb9 0x1c4445b48b98362 0x160c2bb8768916f 0x22f626586a29177) (w 0x1a9a45fc7110351 0x22fc35148c1844e 0x230e19082ec917f 0xbb2462c3cd07a6))) (q (q (w 0x231e1e582f9079a 0x232641286971189 0x1a64465c4290d39 0x1a72464c8c9119b) (w 0xe9c17648cf8842 0x234e1e988c711a3 0x232646788c90d3d 0x1ec4467c8cf0d3d)) (q (w 0x1a5c1a18357061e 0xf2c1d380231192 0x235601388250056 0x1d9445f48d7919a) (w 0x20ac2c8816f02ea 0x19403883530c96 0x57c2c58587025a 0xf2c34b88c711ae))))))) (q (q (q (q (q (q (w 0x209406a88cb0d32 0x1d9634e84210d3e 0x274396c72d1055 0xd6245fc0d50fc2) (w 0x1d9445f88d9896a 0x232434b88c706d6 0x354465869911ae 0x1a74210869f104a)) (q (w 0x27c3f0812a8ecb 0x35446588d70eca 0x5c40b448bf904a 0x4b43f080a10432) (w 0x18b406a8765117e 0x5a646588d7104a 0x1a6434b83710f61 0x1ec6140860c8ecb))) (q (q (w 0x5aa45fc4550a4d 0xf2a0b4c1690c5a 0xbb20b5c0270056 0x1d43f048c9875a) (w 0x89c45d47e18d32 0x236e2f786a711af 0x22f20b4c8d502d1 0x22f629588bb08a6)) (q (w 0x11920b4c1691199 0x235626584cf02f6 0x1a6a46ec3af05d9 0xf4c17648df8796) (w 0x87433348e1879a 0xf2a471c221044e 0x160c43548e585fa 0xf9417648e78b16)))) (q (q (q (w 0x1a6c19088d291d3 0x233c34b869d084e 0x23b60ab825091d7 0x2382466c8eb1199) (w 0x23be1ab88eb86d6 0xf5c1ea88db0ccd 0x1a84259821f0d46 0x2841ce876506aa)) (q (w 0x1a7c47787e102d2 0x2334213869b0842 0x1a7421486990d2e 0x1a74213869b0796) (w 0x160c2bb88bc873b 0xcec2f786a711c6 0x1a5c47083d707aa 0x1a641a986a102d2))) (q (q (w 0x1a6c21d8429073a 0x49a0b4c69d084e 0x22f610f839d813a 0x10a434c816911b1) (w 0x72a0b4c8cd0d3a 0x1d920e5c1cd02ae 0x20940b481cd879a 0x11320b4c8cf1196)) (q (w 0x13623b2c45302ca 0x115425f48cb83aa 0x23360b288e6897f 0xf24470832306ad) (w 0x2144210869f0d32 0x10a43f0862d0d2e 0x7340b4869d019a 0x1a7421484210d3e))))) (q (q (q (q (w 0xdc43d74169904a 0x20dc0d087a2839b 0x12cc1bb83548647 0x1e8e2a684788c5b) (w 0x1afc11388bb0d6d 0x30c1ea866b0be2 0x18b435c87e901aa 0xb5c35984270d62)) (q (w 0x18e421387808f5f 0x20de0b8882a904b 0x274467c72d043d 0x238e065812711b7) (w 0x179e2f885e70029 0x1eba466c8cd0c79 0xf5432147af85b2 0x1ee43d78015119a))) (q (q (w 0x10a431988230bce 0x30c06a80b30c72 0xf2447748cd819a 0x3c03981290096) (w 0x23be45d86e691cf 0x1bb411388f18852 0x10a437486710bee 0xb3c0fc82cc91e7)) (q (w 0x5640ad81c911eb 0x23e645d86ca91ef 0x17cc36886cd044e 0x3541be88f30cda) (w 0x239c17683d50186 0xf4c466800f079a 0x6f401d808a91e7 0x1ba247dc06b011a)))) (q (q (q (w 0x23c621488f10962 0xb7c00085a70b61 0x294017802d05bf 0xb606e80df014e) (w 0x17dc376822711e1 0xb2017c4290ce2 0x1b443088227025e 0x1b2433685f30ba6)) (q (w 0x23ec01786310d56 0x23cc21d840f067a 0xf341e982ed0652 0x30c06a80b307aa) (w 0x2334473803d001e 0x7a40f982ca805b 0x74c2d6402f8ede 0x804285403d83a2))) (q (q (w 0x572053c563014b 0xb2c12781fd02ee 0x1bb206ec0a7059a 0x72206fc6d10852) (w 0xb341658177049e 0xa2c144841e83a3 0xca63f488e083a7 0x1da0a8c1510029)) (q (w 0x10c1a7832906fe 0x18e42148632869f 0x16c627988648b4f 0x1bac34486ef0c2a) (w 0x16c434246318aee 0x10a436786d30c22 0x27406e84e90c62 0x169c008809f0202)))))) (q (q (q (q (q (w 0x37c19487a1081e 0x10c3f4858f0aee 0xf5c21d83ad07fa 0x4ac093834f07a6) (w 0x235c31f40dd805a 0x179c3dc86430c7a 0xd4c1e5809f002a 0x1fa41eb80dd0966)) (q (w 0xb409581270086 0x8c4415821e81bb 0x1f943f9809d069f 0x49c02187e9104e) (w 0xf5406e45b18256 0x932016c02d0b62 0x37616682cb02ee 0x4a22d8c38305d9))) (q (q (w 0xa6c08f463180d6 0x78c0ae81050d57 0x1b2610e821f0462 0x1f9633884290cd9) (w 0x1b323f9c8ef0dd1 0x17da466c42911f2 0x1fca46bc5f30852 0x1fce11388cd044e)) (q (w 0x23dc05786c90fca 0xc21d833906fa 0xe8c1ea80df024e 0xf2c46b88e1074e) (w 0x1c004802300de 0x1d401283d7000a 0x1b2601680d30256 0x12c446b87f301bd)))) (q (q (q (w 0x23360f1821e8fe7 0x103c08287f30fca 0xf5c1d188e10d92 0x941e583a707aa) (w 0x4ac09380750046 0xc002800901a6 0xbac1f8402d805a 0x109c36146c985ce)) (q (w 0x12d43f9c7a70d8a 0x1154261402d805a 0x23be0d981a891cf 0x25c09548f18baa) (w 0x1ce421d48f38252 0x23e60f182748e73 0x8c416548fd8b1e 0x24060ae82a911ff))) (q (q (w 0xb2a0a7c5b5029d 0x240e16785b58332 0x155a482c3670981 0xc3c21d490789e2) (w 0x242e1d785669213 0x163c1be84c505da 0x240c0bd81c8898b 0x194a486c2cf0a66)) (q (w 0x832487c6510856 0x109c344491182ca 0x3cc30949138d0e 0x15dc16149158daa) (w 0x109c37349178b16 0x109c32a49198db6 0x109c2fb491b8ca6 0x109c374491d8bea))))) (q (q (q (q (w 0x109432b491f8dba 0x169435449218ca2 0xbac20e49238b2e 0xda421b441b8836) (w 0x2496039812a883b 0xafa493c2790f05 0x10ca494c5810ae2 0xf2a495c57f0ae2)) (q (w 0x15ac331492d8612 0x24c62a086e8925f 0x24ce2a581e309dd 0x167c37983d50e0d) (w 0xdfc21d49358b4a 0x24e6286858c926f 0x108449dc5970b19 0x24fe1ca83f6927b))) (q (q (w 0xc7c16f49418a82 0x166441e4943863a 0x7dc26f8506907b 0x251e2cf82be928b) (w 0x14924a4c5a30b19 0x6fc266494b89e2 0x7c186803a929b 0x253e2c788a0861b)) (q (w 0xb7e1cb839105bd 0x25461f383e105d9 0x16c2474c3df11d1 0x80413745b186fa) (w 0x152c2c8495383ee 0x255e2a1856692ab 0x24404680190075 0x256e257858c92b3)))) (q (q (q (w 0x16324aec2290a55 0x124c23c495f8a1e 0x1c41ad49618642 0x2596038812a92c7) (w 0x19524b3c1e309cd 0xd8c25e49698a72 0x25b60e784e892d7 0x25be2f480b70781)) (q (w 0x13a24b8c06b0245 0x13c44b6487190e2 0x25ce201843292db 0x25d609980f90c0d) (w 0x23e62a4818d11f1 0xb3a4bbc4010865 0x5bc4154979837a 0x25f614f82ca92f7))) (q (q (w 0x10ca4bfc2f50781 0x12ac2c64981880e 0x181a4c2c65b1307 0x10042018663052a) (w 0x59c11b821c930f 0x262e14482ca9313 0x19724c6c53b0b19 0x15242c847238e46)) (q (w 0x16424c8c4b5131f 0x11542254993896a 0x2224cac65d0e2e 0x265432d499781ca) (w 0x2666039812c932b 0x10ba4cdc35f0869 0x267e331899d8802 0x13944d0c4690b21)))))))) (q (q (q (q (q (q (q (w 0x269629c858c9347 0x268a4d3c18d0eb1 0x196a4d1c549075e 0x4fc21947238e46) (w 0x265417a86509353 0xd6401283549357 0x26be1af842e935b 0xb3a4d8c221059d)) (q (w 0x89c29549b382fe 0x26de40e8946936b 0x19742d088e90cad 0x13c42a949b98c9e) (w 0x198c2ca854909ca 0xd544d683009377 0x15244d089ba8603 0x14e4247865d090a))) (q (q (w 0xbb424986630802 0x13024ddc64f1346 0x10ec32b49bd86c6 0xbb419d83371376) (w 0x20aa4d1c9a30c9e 0x85c10c89bb804e 0x8640ac89ba937f 0x268c32a49bb842e)) (q (w 0x19742d0842e9347 0x19744c8865106c6 0x108424986630802 0x195c4d1864f11a2) (w 0x25ae2d0896a9383 0x23424e1c2f50779 0x268c32789c1091e 0x271625a83009383)))) (q (q (q (w 0x191a4e0c9c10ca9 0xcec21d49c7936a 0x23424e0c9c1066e 0x23464d189c10c9e) (w 0x10ba4d1c4b10b21 0x272632889c186c6 0x26724e5c0f107ed 0xff4217499d8842)) (q (w 0x198c27b8957139b 0xd8c21088d1133a 0x273e25a865d0ca2 0x267c4e8c4f712ad) (w 0x193c3128850933f 0x181c099843290a3 0x274e4e883fd082a 0x273e32a89cf131d))) (q (q (w 0x273e4e783d50cad 0x27424eac52f0431 0x168433186570f42 0x27224ebc64f0b2a) (w 0x194c211865d1326 0xd8c211842e93b3 0x27760bd846293b7 0x10044ec49df859e)) (q (w 0xc8418049d98caa 0x278617684b5039a 0x25ba4f1c7170b19 0x196c17a851b07d2) (w 0x243c32886470ca6 0x15244ec865713c2 0x19744eb89cf0c9e 0x272432b496f91a2))))) (q (q (q (q (w 0xcd420689c51236 0x198c4e883fd065e 0x273c32782ed12de 0x25be468865d13ae) (w 0x19424e4c17508c5 0x275c4c889d993b6 0x100432988d10cba 0x19744eb89cf0caa)) (q (w 0x275c4f149db91a2 0x196c28d88d10cba 0x21a410c49e58a72 0x13a413a852f0206) (w 0x152449981e308ea 0x13ec0ed84e893cf 0x8d4481890093d3 0x18944f387570c96))) (q (q (w 0x15242c889e90c9e 0x241a480c54f081e 0x8d4165890d04ee 0x279c1bf87570c96) (w 0x164432786250876 0x19744eb89010a92 0x2bc08c490191a2 0x87443480cb01f2)) (q (w 0xb3c48181c902de 0xce43ab864b046a 0x10ec1f489e706fe 0x24041fe84050c0e) (w 0xbb4312859113ca 0x243c2a4896f13d2 0x193c4ed865713c2 0x19744eb89cf0ca6)))) (q (q (q (w 0x21a632a853911a2 0x10344e289d90cad 0x27441fe832f066a 0x193c17688690cc6) (w 0x19744eb89cf0ca6 0x272410e486991a2 0xf2c06483f29203 0xd8c2cd842e920f)) (q (w 0x25be2008654921b 0x194449089cf921a 0x198432e86571322 0x7dc28549d990d2) (w 0x19824edc4e509de 0x153c4ed843d132a 0x3544e349e58a92 0x166c4f282ef0796))) (q (q (w 0x197433084550a1e 0x27641eb85e90cb6 0x26bc4e249c790d2 0x100448686510642) (w 0x109c330859b0c9e 0xbd4225490d8ca6 0x243432b89e10ca2 0x115438b864f05da)) (q (w 0x10f432d865d0cc2 0x1524434854f13b6 0x112e32a89c70ca6 0x152421e894b09c9) (w 0x196c22a850f0b36 0x30c1e5490d8cba 0xfcc486899505de 0xafa4e3c8690cc2)))))) (q (q (q (q (q (w 0x252c4ab49d98262 0x193c46889c70f42 0x198422a850f0b36 0x198c32d865d10d2) (w 0x24344ca444b8896 0x196c4c9865105ea 0x24362a486530cc2 0x1154287859b0a49)) (q (w 0x21a4225890c9297 0x6460c8848a8897 0x10ba245c9cd0ad9 0x263a245c48b130e) (w 0x112e22588698962 0x10d2486c5990b19 0xeb44cf49c78802 0x194432e89b906c6))) (q (q (w 0xbac46884b50962 0x23a432b891b131e 0x112c175864f079e 0x12c446a499f8caa) (w 0x27961d7844a9373 0x164425889cf0cb9 0xf3432b89930ca2 0x159c331899f0cc2)) (q (w 0x27942a4844b075a 0xbd44ca49cf91a2 0x12d425889aa932b 0x1524272843d0cb6) (w 0x19844e786530b22 0x267e2a489e5133e 0x243a4d5c2b30c91 0x267c4c98921079a)))) (q (q (q (w 0x1c92225c44b0a92 0x10ca490c75703c6 0x134193499f826e 0x1c924e7c47b08f2) (w 0x10244ab49e581aa 0x159c33149e789fa 0x10ea4f4c3fd0802 0xa2413849eb875a)) (q (w 0x114c26649ed81f6 0x27c63d0895693df 0x27ce12e8195031d 0x12c432d89950ca5) (w 0x19524cac4b50ca2 0x195421481271396 0x16324e5c4b50ca2 0x10c09549f58b2a))) (q (q (w 0x272a4fcc12713ef 0x19244f68607080a 0x191c39282b30c96 0x15240958023043e) (w 0x193c00a86550a72 0x198c271838f0c4a 0x193c46884db13e2 0x163422583c7073e)) (q (w 0x10a432d850f0946 0x14e44ca84b50ca2 0x27c433185950caa 0x197432788d109b6) (w 0x272e225843d0962 0x26544e583c713f1 0x270a4cac44b087a 0xf54329890f0a36))))) (q (q (q (q (w 0x112c1c789950cc2 0x243e25a86510cb6 0x49a4cac3a70895 0x26541d0809b013e) (w 0x251a4cac44b0c9e 0xcbc39c49cb8452 0x243c46885490902 0x112c4ca839b05da)) (q (w 0x99c08249fb8c9e 0xf1c4fec9f9024e 0xe6c176840f073e 0x1c8c33049ff8c9e) (w 0x280627384f107aa 0x243c258854913fe 0x27fe4fd844b132a 0x2bc19c89f3023d))) (q (q (w 0x23dc21d89fd13f2 0x1894490864b126e 0x143c1e383d70b1a 0xf5433186610a72) (w 0x128c32d84df13e2 0xbb41cf86550852 0xb0a312c64f0736 0x189450049f38446)) (q (w 0x15244ca89fb13fe 0x1944258844b11a2 0x1982312c90f096a 0x197431289d70b36) (w 0x18964c788d10962 0x1102487c2dd0881 0x52c0f6444185ae 0xe8616d83a083db)))) (q (q (q (w 0xe8a0f5c14b03d5 0x5240c743a385b6 0xc9e16c8326831f 0x7a217fc2d705fd) (w 0x52c3b741e98296 0x22de15c88b68edf 0x29a458c0731161 0x168c49a40a78766)) (q (w 0x5160a2843e926b 0x262221fc2330f95 0x16843a240c5818a 0x1db616b876c8e8b) (w 0x1f523afc2ad0ebd 0x8cc3e747c98f92 0xbe0a5802e8f97 0x1ce23eac5a10839))) (q (q (w 0x14441dd473985b2 0x135e28c84d68777 0x83249ec5391279 0x1fa446349898566) (w 0x265621183c0918f 0x1312168c2d11285 0x169421944c58872 0x275e21284369287)) (q (w 0xb7a4bbc42112ed 0x129425e42d385a6 0x27ee21083f685bf 0x234a4fec5991031) (w 0x16743b448d38fd2 0x280628f858c93ff 0x62db85a90001 0x520a3c1470029))))))) (q (q (q (q (q (q (w 0x53400a415582aa 0x5260a48014829b 0x520a5c14b0029 0x18f400a415382a6) (w 0x16de32080148b53 0x5231ec63f0029 0x190c00a46058c0a 0x562e380148c7f)) (q (w 0x572003c00702b9 0x440ae400d801a 0x576317815c8023 0x51622182d50289) (w 0x25120bac1750eb9 0xb740a642d58756 0x110e35b85a8829b 0x18f22d4c6bb0b6d))) (q (q (w 0x183c30245b78d72 0x181635f863e8b8f 0x1d7a00ac5d10029 0x144c399462f8b32) (w 0x18fe14587768c7b 0x25da262c3830989 0x109c4a046418b2e 0x1cce28789fe8c87)) (q (w 0x191a3aec2ef06a9 0x1d7e159864b046a 0x1dde15980d50c8d 0x87a4a0c5430b21) (w 0x1c0a549458046 0x3cc30349ff801a 0x281619d84ce9407 0x86410b80d112f5)))) (q (q (q (w 0x282641b821e940f 0x282e002809b119d 0x46a506c27b0f05 0x2352507c28901f6) (w 0xeac2774a118932 0x8a415f43ab89ce 0x194421486549427 0x4a401f8118942b)) (q (w 0x32c0a64a1781f2 0xa6c1664a1981a2 0xe8250ec0071437 0x2841d04a1f8136) (w 0x24c0ff80ae9443 0x288e0938119023a 0xb02512c40f126d 0x21cc2674a278506))) (q (q (w 0x28a6289858c90e7 0x3400880071045 0x90411e81b91457 0x13a2516c2cb059a) (w 0x28c60e78a2f871e 0x1b22519c0f107f5 0x86251ac0d50182 0x1cda51bc1e50196)) (q (w 0xa2c2b64737839e 0x6b413b82cc9473 0xe661cc82d09477 0x28aa51ec4b30b21) (w 0x133a51fc23f0486 0x26c2520c559090a 0x15343244a43835a 0x1922522c5570502))))) (q (q (q (q (w 0x1d5c3af4a478eee 0x3cc1fb475f8c92 0x292e29e858c9493 0x2322526c32506b1) (w 0x1f241654a4f8c9e 0x1014141855694a3 0x32c4114a538a7a 0x294c3254a5581a2)) (q (w 0x22c2529c66109e6 0x3ec09381290196 0x295e32587570e4a 0x163252cc2950ad5) (w 0x14344e14a5b894e 0x29761ca86510cb6 0x2972391c4f30e45 0x189432f8591096a))) (q (q (w 0x193c17683cd0ca6 0x297e286883a94bb 0x1982530c53d1271 0x8a43b44a5d94ba) (w 0x270a532c65b14c7 0x1bc09549c3872a 0x29a62868a5a94cf 0x1952535c53f0b19)) (q (w 0x8a438f4a5d94ba 0x29b61e6891a8e3f 0x297632782ed14ba 0x14d427984051489) (w 0x29be2a28662948b 0x49a432c40510c9 0x2cc05a82d11466 0xef41df82f705e2)))) (q (q (q (w 0x14d428686230cb2 0xe943288653072a 0x29741f085e90cc2 0x197c32782ed079a) (w 0x121c0a740b58c4a 0x8c4415414f8912 0x4ac10c821f00ea 0xefc26c80b3039e)) (q (w 0x1434279887b0c8e 0xf842f485350cc2 0xbb41e68653072a 0x2d4312865f0c9e) (w 0x6640e442f194ba 0x29ba17bc2cf0596 0x198a178ca5d05e2 0x1d5c303854714a6))) (q (q (w 0x197c178864b14ae 0xbc652e80b50c4a 0x14d432f89390cc1 0x4ec16144878e2e) (w 0xddc17884868913 0x297421d8625016a 0xbb205ac655149e 0x2d605a864f14da)) (q (w 0xb32178ca5b0cb9 0x2d2243c1b9050e 0x2d632782ed07be 0xb02519c5170b19) (w 0x8c40e44a4f84f2 0x282e0508a0a94a7 0x196a52bc2010ad9 0x197452ec4f31296)))))) (q (q (q (q (q (w 0x1644258865f0cc2 0x29be11982ca94db 0x29c609380e30231 0x47c08e8095015d) (w 0x29b63128a6c94e7 0x164421d8337129d 0x18945368663081a 0x197a4a7c0b505d6)) (q (w 0x103c3038a45948a 0x18944a78655016a 0x29143304a6d8cc2 0x6640bc81c8948b) (w 0x204c11982cb059e 0xacc325864714eb 0x29c253bc6490eae 0x29ee53b8a7981f6))) (q (q (w 0x4ac53ec0250795 0x3e41d18a471046 0x1b2451180f701f6 0xdf4522860714f6) (w 0x29b421d837f0672 0x195405a82eb0c4a 0xe8c1e54a45929e 0x10c03b8005004a)) (q (w 0x1b2451a81270256 0xdf41598a770c8e 0x151c21d864906fe 0x253c5228663081a) (w 0x253e05a82eb0c4a 0x129c32e87430995 0xcec19a8a610946 0x19723a1c4f30a1a)))) (q (q (q (w 0x14f421d837d14d2 0x197c05a86510e86 0x2d23a1c6610c4a 0x15144504a358926) (w 0x103431282eb146a 0x253c3a18663016a 0xcbc23c47438caa 0x28d609c8942929f)) (q (w 0x29161fe89870ad9 0x2352534c9c10cb9 0x193c4e78479065a 0xbb2536c4b111a2) (w 0x196a53bc413082a 0xeb44854a7b8a1e 0x273a53fc8a11217 0x70c1664a81921e))) (q (q (w 0x1724303829f1507 0x4fc09e81330c96 0x273e17389ce950b 0xc1e18583070995) (w 0xc4626783110999 0x2612543c22d0431 0x1392544c66114f6 0x2a2e2a184fd0736)) (q (w 0x1dca546c4ff09cd 0xcac0c847738962 0x64622a84bd0986 0x2552195c363086d) (w 0xa2c13944bd91fa 0x142c3b089ba91fb 0x12342de88929377 0x15ec1de45bd8962))))) (q (q (q (q (w 0x2a4617a865a951f 0x224c26d89cf14d9 0x29a24e7c64f091a 0x2a2429a8a699346) (w 0x7cc0f54a6d87fa 0x9d454ac2731527 0xc3c18a8772952f 0x10bc1ff81909533)) (q (w 0x196c32e83630323 0x196422583031532 0x197c33186550c9a 0x273e25889ce87ff) (w 0x150432485350915 0x23441b185390cc6 0x15f41ff89cf0cba 0x197c29c86630cc2))) (q (q (w 0x2a2429a86550a7a 0x64432d448b8686 0x19741b1848b0606 0x193432c83ff139e) (w 0x15f429a86610686 0x14e4331853d0cbe 0x9ca0c8ca890caa 0x27321ffc18d01fe)) (q (w 0x29b40c8448b86c6 0x28e05480a28323 0x10ea326c09d0431 0x3c43da48d18b62) (w 0x25a43a889848f6b 0xf3446849698cc6 0xd0c1e98742939f 0x25a60c8865712d2)))) (q (q (q (w 0x1d0a536c3d30c49 0x2a6417847439212 0x14f4330850d12d2 0x193c3a187a10caa) (w 0x64432b89690686 0x12c454047438cbe 0x1892540c545091a 0x64432b87431532)) (q (w 0xbc6178896992d2 0x1972544c1e3042d 0x8842954a6594ca 0x299432581d30596) (w 0xf9c2f4865b08aa 0x198417885410c92 0x242432a82e905ce 0x64432b87430c4a))) (q (q (w 0x198453d89690cba 0xbc61498a2a8323 0x10d23a1c1c3059d 0x4f42e4496986c6) (w 0x4a442885e900d6 0x1df632981270efa 0x260e32d85151305 0x7b2532c2350591)) (q (w 0x29ee10f821d03e2 0xbb254dc45b05d9 0xbb254ec3d9079e 0xb3a54fc3eb07c6) (w 0xcd438a4aa1848a 0x123c2654715875a 0x140c11785329547 0x1254149856c954b))))))))) (q (q (q (q (q (q (q (q (w 0x140c147856a954f 0x9cc04e81ea9553 0x145432d4aab84de 0x2abe0f0821e955b) (w 0x15b2558c2010a11 0x2ace2a284950546 0x197c32a853d1305 0x2ad60c981c49307)) (q (w 0x2ade17482eb0169 0x1dca55cc0b70c8d 0x151c5224abb8b62 0xe4e1c98398948b) (w 0x16421ccc54d0b21 0x2acc3034abd8a8a 0x270a55fc3fd0806 0x16c45514ac18a2a))) (q (q (w 0x164425889009547 0x14743298647078e 0x139a480c65b0a36 0x152453449d593aa) (w 0x198c32a84011306 0x24042254a698cae 0x24062a48531062a 0x10543248a0313f5)) (q (w 0x15a44f4838f0526 0x124c2258a2b13a2 0x2a741ec8aa50472 0x146c28e86530c8e) (w 0x193c48085330cb6 0x195c27b85490af6 0x6444c18a690caa 0x27a609f89429203)))) (q (q (q (w 0x47a501c1bb09a5 0x78c1384ac38336 0x26164808984958b 0xf7424989d30bd1) (w 0x64432b864f153a 0x2ae24e9c98314d2 0x13a41f585e903c6 0x19244ca838f0896)) (q (w 0xbd44c28541151e 0x13dc48086570cb6 0x260c53485430322 0x240632a89d30ca6) (w 0xbc24c2c49b0ad1 0x288427342f183f2 0xa1c16449d389ca 0x29a60f189be9443))) (q (q (w 0x1892547c51d0b19 0x24044c18ab987ca 0xc6c3ae41918322 0x64c022818e8ebb) (w 0x123c26787a308fa 0x12d41ac890f0e2e 0x1c409449018642 0xef43ae83f49307)) (q (w 0x2b1e24782ec8ebb 0x25d403888510255 0x1df609e877d0b92 0xc02428c3950779) (w 0x1df24bac3550612 0x1df62f484330772 0x195c0c8865107ba 0x26bc251875c9593))))) (q (q (q (q (w 0x194c28b83950b1a 0x644328853d1592 0x2b2632a865f0cae 0x63a556caad0cbd) (w 0x128c55e4acb832e 0x2b3e22e882a959b 0x10d2568c4950ad1 0x9c2569c369026e)) (q (w 0x14f44f14ad58132 0x1df6390877c95af 0x151417684931141 0x2b66530865e9143) (w 0x26bc32789010ef9 0x644328866115b2 0x240602283588efb 0x1d723bec77d0ca9))) (q (q (w 0x194c1ca89af096a 0x195c32a853d0efa 0x197c56486610a1a 0x1f423bec1910ca2) (w 0xa6451549af89e6 0xba420c4ac9853a 0x2b6e1458a5095b3 0x13cc21784b90aa5)) (q (w 0x154e564856a8973 0x64432889910ef9 0x2b7611a82ca8efb 0x232256fc2450595) (w 0x6dc3e44ae1865e 0x2b8e14582cb059a 0x21fa38ec3210e39 0xc844e2487f86da)))) (q (q (q (w 0x242c17649c585ce 0x4a2572c48d1532 0x2ba61ae8ae78096 0x9d2575c1f303d1) (w 0xa7c5164aed83ce 0x50409b864b0c0e 0xe2542ca850bd2 0x25bc3314aef80fe)) (q (w 0xe8a4b7c77d0cae 0xc940c74af1874e 0x2afc522847908f6 0x2b5c2598545091a) (w 0x1954556865f121e 0x19443be896f0cae 0x12d44b789410322 0xefa3bec1910ca2))) (q (q (w 0x3dc092496f872a 0x2afe3a7858c955b 0x1df455b81cd0875 0x2b5e32781910ca2) (w 0x21ea579c0cb024d 0x263c32f487b89e6 0x3dc579864710f6 0x17a433086631162)) (q (w 0x23a4470875112a2 0x103c05a830906b6 0x1df455b81cd15ae 0x1d4632781910ca2) (w 0xf5433088d50e45 0x19443be8ab7039a 0x1d72391c64f0322 0x1c8c32983950a2e)))))) (q (q (q (q (q (w 0x10ec20f82e70676 0x19443be8ab7039a 0x101429b864f0322 0x1d4430386630caa) (w 0x1d7620285568e47 0x2adc0e6841f0875 0x1d4432781910ca2 0x1c8c32f862505ce)) (q (w 0x64432884b50efa 0x1d463d088a08e47 0x194425a8abd0e45 0x2b2416541918322) (w 0x132c0bd85310e47 0x28fc165477d899e 0x1df42adc49b0ab6 0x167433085970cc6))) (q (q (w 0x168432e85a50c96 0x14b456485688efb 0x22863b9848d08ba 0x154e22e852d0aa5) (w 0x28ac56485030ad5 0x132c268849b037e 0xcec2b448b18aa6 0x117429682ed1592)) (q (w 0x2b5e1d6864f062a 0x157c24d8a3f0a65 0x192c4588ad70996 0x19742ce86610b4a) (w 0x1df42cb86630b42 0x117456482c88abf 0x15ba3bec4c90a62 0x6e45648a2b0a06)))) (q (q (q (w 0x1c543be84cd129a 0x2b222adc55b0c9e 0x197a3bec56d129a 0xebc29948b19386) (w 0x126424d82ed147e 0xc3c38a85530efa 0x19842d2864b0c9e 0x198c2d0865d0b3a)) (q (w 0x157c2ad855f0b2e 0x167433085a50c96 0x165c33185a10cba 0x168432e84b10cae) (w 0x2b0432945538cae 0x157e32f865b07aa 0x164c330845b0c4a 0x19540c885950cba))) (q (q (w 0x1df60c885530ca2 0x1df447483df1545 0x165432e85530c9e 0x198c0c885930cc2) (w 0x270e07986428efb 0x1e8256bc3df0b61 0x2bde21d8af587ca 0x15aa3becabd0ef9)) (q (w 0x13fc2b44af989fe 0x2b962a28ae495f7 0xf5431288b10ca5 0x164c330857307ca) (w 0x2bda458c1910cb6 0x22c645886630c9e 0x19842cd84b10cb9 0x6442a9877d1162))))) (q (q (q (q (w 0x1982458c6550ca2 0x16542c9865d15ae 0x198257ec1910c9e 0x189432e859b0abe) (w 0x644327830f098a 0x1df44588afd0cc6 0x19540c886510aa6 0x154e2a288a0898b)) (q (w 0x157e176833b0995 0x19842d285530c95 0x19742cb86630b3a 0x100c21845538b42) (w 0x15ac14f86070863 0x17241768a850a02 0xdb41b987150ab6 0x193c2a9835f06f6))) (q (q (w 0x19842d2864b0caa 0x12cc2cb86630b3a 0x13140c885a10cba 0x10ec197897486e7) (w 0x198432788e907aa 0x19741bb84b30b26 0x195c26281910b2a 0x1e722a9c66306e6)) (q (w 0x156e1f288e90f42 0xdcc32b84c50c9e 0xddc21d477d8aa6 0x1984262859b0cba) (w 0xdcc32b81910efa 0x166c32e8a990f42 0x644327877d0cc2 0x6462a983730cae)))) (q (q (q (w 0x132a1b9c36b11d1 0x6742b444c58a5a 0x14c418a89de8aa7 0x119c0bd89b28efb) (w 0x1422233c77d062a 0x1df62998509875e 0x7b23cec2010a65 0x228610b821d0196)) (q (w 0x192415988b18c8e 0x181c203899e93bf 0x6f42e489df0512 0xb3c0cc8a2b02de) (w 0x6443ce86630af2 0x265454887e2933f 0x194c41180f90252 0x8743bb80b301a2))) (q (q (w 0x19241598647146e 0x5bc43e86070512 0x13c416781991456 0x9dc3ce899f0a66) (w 0x16142c085790596 0x119c32b86630322 0x6dc3a285c888cf 0x91414385e9059a)) (q (w 0x644233875f147e 0x22c2233c6570cba 0x192451582b302de 0x1dde0cc8289052e) (w 0x1f4243ec0c10255 0x13cc3bb8607080e 0x9dc0c885790cbe 0x196c1b188e68eef))))))) (q (q (q (q (q (q (w 0x15e43bb89910ca2 0x64416781ad0b12 0x1dde33086570596 0x1972458c43d0899) (w 0x15e441d47778eee 0x15e4295499f8b0a 0x277e11081910b0a 0x196a542c579135d)) (q (w 0x1ddc32e89df08aa 0x119e33184670cc2 0x1d7e3af8287147d 0x19c23bbc0d30259) (w 0x10044a149df8a72 0x2bf620189429523 0x69a57fc0f70f71 0x101c4a14b018306))) (q (q (w 0x2c16114867c9607 0x53a583c133086d 0x2bfa0a7c45708b2 0x14ec332445781f2) (w 0x2bfe0d882c088b3 0x2c26207840b05d9 0x29aa585c4031469 0x343dc4a6b8a2a)) (q (w 0x12ac33b4b0d8022 0x2c4620189fa961f 0x1392586c0071619 0x19da589c3af074e) (w 0x191a58ac679094a 0x15b258bc677095a 0x2c3c3364b198a8e 0x2c762a288929637)))) (q (q (q (w 0x203258fc0fb0251 0x287a590c3090052 0x15ac33f4a1f874e 0x2c960ef826e9647) (w 0x2c8e1fe84051645 0x2c9e08181010f71 0xb3a594c3790875 0x2cb60de8b2b8482)) (q (w 0xa5c597c23d0595 0x286e0db8a1a9663 0x12a4599c2b50b19 0x2cde0f38270966b) (w 0xc3259cc2970595 0x2cee045808d02f2 0x2cf614d82971619 0x2cfe08e8095023d))) (q (q (w 0x2440c0831912b1 0x2d0e2c285289683 0x12c433c87690ced 0x2c325a2c67d0b0a) (w 0x9ba5a3c287050a 0x133a5a4c273013a 0x145c4b74b4b8332 0x8f41208b0c92df)) (q (w 0x1a2c0f186f4969b 0x17e25a7c53b0a6e 0x2d4611187bf07ba 0x7aa5a9c15f0351) (w 0x840a54b5583ee 0x14c42324b578132 0x161c2c581a896b3 0x15dc11182be96b7))))) (q (q (q (q (w 0x7cc1554b5d8b16 0x2d7613c8b5c96bf 0x1d345b0c0d30c75 0x4ac09488ab0206) (w 0x2640a54b638d16 0x13940fb81e896cb 0x3e40944b6789de 0xbfe18482fe96d3)) (q (w 0x15dc4f94b6b8796 0x162c4364b6d8b16 0x1cc574486d8b06 0x34c066863895d3) (w 0x1ba41bd85d696df 0x212a5b8c1b1035e 0xf743764b73813e 0x1d3411182250bee))) (q (q (w 0x1a245ae861496eb 0x2dbc3f385f701f2 0x20fc09581290186 0xf244b2483f8572) (w 0xbf441f81410bae 0x2dde09f85f685fb 0x20fe06980c3107e 0x4ac0938b730795)) (q (w 0x215c5ba82fd107e 0x236a17ec6e50e9a 0x4ac093884b00ea 0x20fe3a6885701aa) (w 0x1bb426888bb0dd1 0x884121817702fe 0x236e0d98b5a9177 0x22ec46d87850dd1)))) (q (q (q (w 0x162c42d48bb82ca 0x236a42dc6550b0e 0x2d6426848db82ca 0x236c37481a9035a) (w 0xd4c1a688bb10b6 0x49c04f83cb05f2 0x212c0388b6f0bae 0x161c2c5806500e6)) (q (w 0x19540b2874d10ae 0x19c417e81691152 0x264437542fd907e 0x1f9c344898903aa) (w 0x4ac09480b301a6 0x20fc338816505fa 0x215c2c186551152 0x264437a42fd8e9a))) (q (q (w 0x160c4c4883f83aa 0xbf42108b6310ae 0x1d3406980cd0f56 0x195c0b288570686) (w 0x8323d5c2fd0842 0x49c42588ab107e 0x160c2c587ab0256 0x108432b816510ae)) (q (w 0x20fc12c47ab85fa 0x1bd22bfc57f0b16 0x8842a1820703aa 0x9dc14082cb0df2) (w 0xf2c1a985910afe 0x22ac07b809f0c2e 0x4ac093884b01e2 0x162c0b287ab0166)))))) (q (q (q (q (q (w 0x195c3a688570b06 0x4aa103c2fd0842 0xd3c10c457f81a6 0x49c4258075013a) (w 0x1d3442b80d50256 0xd3c1038672869f 0x81e17e84211152 0x185c1a7c13116b9)) (q (w 0x18ec2fc867301f2 0x2d8c06980c301aa 0x1d34425812b0252 0x81c0b482fd0842) (w 0x6bc09a89268f57 0x22ac07b85d90c2e 0x334095812700e2 0x1d3442b85770f56))) (q (q (w 0x5a417e84210cae 0xe7c0514207840e 0xbf65a886728147 0x245a3a6c3a711c9) (w 0x7b23d5c1af0276 0x20fe10f821d0456 0x212e0e481770595 0x215e2418acb08f1)) (q (w 0x179a42dc0cd024d 0x862454c5f5019a 0x20ac0ac817103da 0x2bc41e548ab94f6) (w 0x236e25a8abc9177 0x15ac2b4833b0831 0x144c883a2922f 0x1e0a3a6c8e50e9a)))) (q (q (q (w 0x6cc2e649278362 0x2d4625a83989597 0x113a5acc1b113e5 0x6e45104b5b82ca) (w 0x2d8e03481a896bb 0x2ac25b9c4b110ad 0x9417f4ab18ac6 0x8c53d42ff8796)) (q (w 0xb542b44b759156 0x2de6139827108d6 0x233a5bdc1b1034d 0x32c3c04b7d83ca) (w 0x2c06c4b7f81a2 0x3445b24b818006 0x1bc25c1c21d042e 0xbec4524b8582ca))) (q (q (w 0x5bc43b48a58966 0x344415815902ae 0x2db243bc219042e 0x2fc31c4b6d8276) (w 0x103c21d4b878172 0x81c1f08951039a 0x4d45134b898d66 0x1e7c3778b890c2a)) (q (w 0x162c2bb8b6d0bee 0x109c35987f3040e 0x2e2e5c3812a9713 0x2dc4364b8d80e2) (w 0x2e242eb8b8d123a 0xc32436c4270fe6 0x1344047835b0302 0x247c0388b8d0966))))) (q (q (q (q (w 0x6bc0d88b710bae 0x109c3f9886d035a 0xa404b8824861b 0x1fcc095812906b6) (w 0x6a2436c207005a 0x161c2c5886d00ca 0x21aa436c2cf035a 0x1bb448e886b816e)) (q (w 0x160c2c5837312a2 0x81c1b584270d66 0xc3434e886d0fe6 0x59448c430d884e) (w 0x26443f9430d861a 0x264444e86ea90db 0xb0244ec5830b16 0xe7410c4b71835e))) (q (q (w 0x9c095439d8196 0x2e0c1ce863900ea 0x1acc3f9830d0ce2 0x32c412430d884e) (w 0x4d4447482581a2 0x274504830c911f 0x109c3d387a9024e 0x1fcc412812b00ea)) (q (w 0x1bac27986ee9413 0x244c44786149713 0x1d43d487e701ee 0x1fcc3d3812b024e) (w 0x1bac0ea89128f4f 0x223e3f9899116a2 0x1e9c5c38b6d1239 0xc341108427035e)))) (q (q (q (w 0x1e9e0b48a090f66 0xcbc19e8b3b06ad 0x10ec1258b6d91d2 0x175c0388379171a) (w 0x1acc3f982070f4e 0x92e504830d084e 0x223c37583bb0ddd 0x109c3f989910a8a)) (q (w 0x247405b889c8777 0xeec48986ed07d2 0x109c3f9820716a2 0x92c01685910442) (w 0x28243d9830d040e 0xc364198ac68497 0xdcc21d43bb899e 0xdc440647a7840e))) (q (q (w 0xc94103835906ba 0x20321b8c003096a 0x1cc1b847b38616 0x92e48d824b0fe6) (w 0x13e02780510b59 0x1462a384f712cd 0x7cc240825d03d1 0x124c4ab8569065e)) (q (w 0xb6c54e89d286e3 0x139c27280a106e2 0x120a1b8cb1309ee 0x1c9a2d6c47b0662) (w 0x1c9e25385a306ce 0x2c1a406c5951319 0x17bc306892306c6 0x1904362488f8d3e)))))))) (q (q (q (q (q (q (q (w 0xd1a44ec6c70da6 0xd8c2e9491385ea 0x246e49184c306d2 0x69a504c3670985) (w 0x34c50f4ac78e22 0x6ac032812d160f 0x1c5c33c86fd02ca 0x1bc0328717158e)) (q (w 0x2b1e2728b07025a 0x2b1c0c88625040d 0x97416487ed062a 0x14c40c18267134e) (w 0x5640f4817b05b6 0x1394050831508c6 0x19043794ac789ce 0xaaa583c7090dd2))) (q (q (w 0x26925c6c119059e 0x1bc437285950a3a 0x2c1c4b586730df2 0xcfc5c6496b913a) (w 0x1fb44b54b8f8676 0x2e46320869c92d7 0x17625c2cb850ce5 0x16841954b9386ce)) (q (w 0xcbc1998b8c8657 0xf740578b8f0902 0x14c41b8827313a6 0x5640f4817b02ae) (w 0xbb427380a108c6 0x139416d8b13062a 0x2e3e58989d2971b 0x1be4372853907f5)))) (q (q (q (w 0x12144b543fb8656 0x2c1c1fd831b0902 0xdc45c783d5113a 0x12d42518453071e) (w 0x2e3412f82c901e2 0x139c050815903d2 0x16b4298846302f6 0x2c4c18a82ed158e)) (q (w 0x1f821fdc4e505b6 0x130a447c6a3111e 0x246c363891b1726 0x17740a086f2913b) (w 0x223c45b8935113a 0x10c0a580fb00de 0xf541ee83c70256 0x2c4c16d837113a6))) (q (q (w 0x1394050815903d2 0x128c22983fb09ce 0x2e3412f82c9096a 0x139c050815903d2) (w 0x16b4298846302f6 0x2c4c18a82ed158e 0x274a1fdc4e505b6 0xfec447c20707aa)) (q (w 0x2c4c44743fb9626 0x227605b820c911f 0x119a45bc88b0321 0x147445b87ed056e) (w 0x49c2e0812a916f 0x49a48dc5f70e8a 0x100c310893581f6 0xd8c217891b0802))))) (q (q (q (q (w 0x19e4339891b8b42 0x1bf24b5c76f0cda 0x22dc36586f11236 0xf741e3899112d6) (w 0x1dbc44789d307aa 0xdc41fd85330442 0x139c27280a1039e 0x11ea1fdc9a31626)) (q (w 0x1c223b7c4b10922 0x152c1fd488f8b46 0x246e2a38a38916f 0x25ae00680070b51) (w 0x28e600680070c55 0x2c34563c2b71455 0x2c1e11e82410466 0x2e3600680070c71))) (q (q (w 0x191a4d5c2b71355 0x26ac21f8b8f856a 0x16041fc443f8466 0x13cc4324b938b16) (w 0xb34143843e972b 0x100c338443f960e 0x2e5e1ca89fa960f 0x2b1e5a38287158d)) (q (w 0x2e3a5ccc0111471 0x2e761198b9b8566 0x9cc136854b03d5 0x2e861f38624973f) (w 0x195c2338a4515a5 0x153413781eb1742 0x2e7c07d86550c0e 0x28b432e858b0af2)))) (q (q (q (w 0x6740db85c90fb6 0x19da516ca2b0326 0xadc2c4857911ce 0x2fc441866d06ce) (w 0x172c3ed8b9f164e 0x64c24381b70cf2 0x28b415b8b4d0cfa 0x6b41628b9d0f96)) (q (w 0x91411e8233087e 0xea41d1443f8482 0x15a41d985068f97 0x34008879491cf) (w 0xeac3b04a2d800e 0x101c5424a4589ce 0x2e4080812c973b 0x233426c86a49743))) (q (q (w 0x20aa26cc5850b02 0x40c3ca4ba38046 0x6541384ba58202 0xd9421a4ba784ea) (w 0x1d1e3a386809753 0x1fb25d5cba5024d 0x9d25d6c43f10fa 0x2ebe1078023174a)) (q (w 0x941c7839511bd 0x1a945d284d90d3a 0x136610f81cf119a 0x1a7446fc4051509) (w 0x9cc148860d04ee 0x233435284f309b2 0x2eb45d7823b0d4e 0x8b4516854d0316)))))) (q (q (q (q (q (w 0xad434087ed046e 0x1a6a148c43f0c96 0x1fb226cc6a105ea 0xa4621f82910182) (w 0x2a9a5d7c1f904dd 0xa4c24a854511ce 0xa4c13781e311cf 0x8dc3408a2d0316)) (q (w 0x1fb415a822d0476 0xa4435485450c96 0x16045cb4291887e 0x2ec61498aaa887f) (w 0x141a5d9c3a90741 0x125423d48ad915a 0x49c0608646976b 0x2ede14882af0562))) (q (q (w 0x27ea5d7c1f1175d 0x1c941484bb9871e 0x141645685048e4b 0x22b61b283690d99) (w 0x2eee20084030c41 0x1a2c08181010c75 0x2efe248882c977b 0xbc42a3849f0ad1)) (q (w 0x141c4a88a5f0cc6 0x19843278221156e 0x2ee417f42f18cbe 0x195c201843f0ca6) (w 0x8c466865f05e2 0x3c42c0857900ea 0x8ec0608237045a 0x40c41186550e4a)))) (q (q (q (w 0x1d5c07d86070202 0x2eb414882b1176e 0x10fe1588a2a85e3 0x8dc116829105e2) (w 0x8c09542918e4a 0x1c9639986a285e3 0x4aa52fc58b0fa9 0x25cc3444bad81aa)) (q (w 0x4cc2f449738c16 0x2e8c5d64bb78c0e 0x209c04e821f02e2 0x16041fb4ba381aa) (w 0x27dc5d14bb98b16 0x1d5c3a349f781aa 0x2e8e1b383468e8f 0x49a5e0c7330cb9))) (q (q (w 0x1d1a4fbc0d513ee 0x2f0432b4bc38462 0x47a5e0c6610cb6 0x28e4470819b081e) (w 0x28e61e98625056a 0x1c0c9819d0901 0x28e41f982e7064e 0x4140578a1d058a)) (q (w 0xbfc27084e30736 0x20fc441812b024e 0xc3f48291043e 0x2f0c3a3822b000a) (w 0x35417880d513ee 0x8d43a3483f93ee 0xacc333483f907e 0x13323a4c7490d02))))) (q (q (q (q (w 0x27c5b549f7891a 0x20fc5c74a1d824e 0x3dc42d42b38566 0x10ec19c811e9473) (w 0xe7c5b54b8f881e 0x20fc15987ce9787 0x1f3e080885a8567 0x1a41fc0d5104d)) (q (w 0xaca42dc23f0486 0x40c0934bc58a9a 0x9b40f88b9e978f 0x10fe21f8a2c9793) (w 0x195432b898713f5 0x2c4430649878b02 0x261c158869d0d3e 0x209c0b5838f07aa))) (q (q (w 0x3c4081810101f6 0x2ebc13a826f04a2 0x16040b8820f178a 0x1fb406a82910566) (w 0x261e12f8126841f 0x354035806f104d 0x28b657882fe93f7 0x40c4138b1180ea)) (q (w 0x2abc4668127178b 0xacc3f680d5041e 0x83e3f680d50256 0x2f2e0228025104d) (w 0x99c413816b043d 0xf2c5e5875b0206 0x10fa0b5c7cf01aa 0x1fb40f08ba710a6)))) (q (q (q (w 0x40455781710a9a 0x2e9e15987ed01aa 0x8c1d388cd0745 0x3540968045104e) (w 0xacc3f6820f02d6 0x11d44aa4bcb974e 0xa4412881fd09ce 0x8bc0c5843e979b)) (q (w 0x5c41d383a3179a 0x2f2c1358267043e 0x354107816b174e 0x28fa0b5c2b30fda) (w 0x8fc11a8b0d056e 0x138c45b420f8486 0x14bc1d1854b04de 0x4ac01283cb074e))) (q (q (w 0x208a21fc7cf01a6 0x40c21f8b27056e 0x1f3c1668193173e 0x83c143823f046a) (w 0x19c221fc16b0566 0x1ee245bc655056e 0x19ca5d3c823056e 0x2cda5e5c657056e)) (q (w 0x2d4403b4b378a96 0x9bc23a8a44979b 0x2f3e2a581e312aa 0x2eec30a84070ddd) (w 0x22be45786ce9777 0x15a25e8cbbb0865 0x9340e481fd098e 0xe9c1d188cd049e))))))) (q (q (q (q (q (q (w 0x1bc01280230796 0x151c3e780d30256 0x20fc5d344c782ee 0x4a4022827297a7) (w 0x131c2c84bd58206 0x151c1668bd517a6 0x10fc0b582910516 0x2bc2263c2b30f9e)) (q (w 0x2ebc06e83cb179e 0x1f3c21f816b0522 0x34c0958025098e 0x268c0e44bcf8566) (w 0x2f3c16681770326 0x34c095806f02d6 0x22ee2a588ba979f 0x2d12536ca6d08cd))) (q (q (w 0xe8c2588a6d056e 0x16441e5821f074e 0x2f5e110858b0af2 0x198c33088df0cbd) (w 0x97c5eb4bd98c0e 0x9401188bb179e 0x5ac069812b024e 0x131c15987cf087e)) (q (w 0x8842bc8b44804b 0xadc2588a6c968b 0x9d40f58591168a 0x10fc0b5858b10a6) (w 0x3540948045098e 0x945e98103024e 0x19ea5e7c2b30f9e 0x182433e867f11be)))) (q (q (q (w 0xa2446fcbd9056e 0x10fc263816b04ee 0x3545e788b70a96 0x945e98103024e) (w 0x9b20b5c2b30f9e 0x5ac5e4443f83e2 0x49c09480d5008a 0x1f3c0128bd30206)) (q (w 0x153442940258566 0x16142bc887a82d7 0x131e5db84328567 0x21ee32f82b70cf5) (w 0x2f261c7839509da 0x2f3e33c82b70cb9 0x2f4e33782b70ca5 0xe3c1ca84e90cbd))) (q (q (w 0x24ba5ebc8b717a6 0x2f5c5dc83fd080a 0x19b2497c8b70c0e 0x11dc1ae867712fe) (w 0x2c8c5dc8bc908ea 0x9ac49782b70c12 0x2cc5e9858b0b0a 0x22dc09080fb01e2)) (q (w 0xa604b80d90052 0x1014135c3951771 0x11de304867f0cf6 0x198433182b30cbd) (w 0x152c23b82b70bd2 0x22dc014826f0a8e 0x8fc0b580f101f6 0x2f4c3f681f103fa))))) (q (q (q (q (w 0x2ee2014c0250522 0x3c407d8607080a 0x2d5c13642b38cc6 0x64c15984778252) (w 0x197c0bb83951456 0x193c2a3854b059a 0x4a45ab8270925f 0x121c55c846692ff)) (q (w 0xb340bb824d1456 0x2ae63f682910b16 0x93451584f70aa5 0xa4455c82cd02ee) (w 0x64c51545538fda 0x7ac13782cd02ee 0x24bc4bf80970aa6 0x945c08bd30fda))) (q (q (w 0x22dc32782910052 0x2ae627b8568925f 0xd9c5abc069068d 0x2f262c5858905ea) (w 0x19dc5e489930cd9 0x9a65e78269056e 0x19fc33d8405127d 0x9a413785470a96)) (q (w 0x11dc07880fb0c12 0x64c0db85cb116e 0xb340bb8b0d090e 0xa449782b70cd6) (w 0x2f4c3f6858b0b02 0xa601282911702 0x9a61368099173d 0x16240dc8ba30cf1)))) (q (q (q (w 0xd841a344778b16 0xef21b0c58b0b12 0x2e4c18f831d05a6 0x1c0fe8b2306c2) (w 0x162c2c282f508ee 0x5dc00b86750c4e 0x945e987ed0cee 0x3ec3048b2701e2)) (q (w 0x19b42a685cb0ce2 0x4ac441806500de 0x2c9c3f68029059a 0xe5c027810886c3) (w 0x189c334812f1772 0x18a027c0170cea 0x1bc044808f0672 0x2d0c27a804f0b96))) (q (q (w 0x5b40be84050cfa 0xa1c5a3867f10b6 0xd8413b82c50516 0x2c9c07d86090ce2) (w 0x1fb42bc80f10206 0x17ac0128bd30442 0x1da433c404f8522 0x13b42378677129a)) (q (w 0x2d0c2a584f115da 0x16142bc8b4511be 0x19ac5b282770442 0x5fc14582891702) (w 0x8406c809b168e 0xa1c107867d0252 0x1fb402781270052 0x13e45b80250522)))))) (q (q (q (q (w 0xa442c58579098d 0x42602782b701f6 0x724107c48d0ad1 0x1bc2a9815b03fa) (w 0xa4166812b02ee 0xb9c484841f03a6 0x40c41180fb0c4a 0x15e455b87ed0202)) (q (w 0x197a0e9c04f056e 0x945e981d304d6 0x13c45b82b701e2 0xaca084c1091796) (w 0x152c2a3865f072a 0x945e982b70212 0x2262084c04f116e 0x15ac0e98a3f03fa))) (q (q (w 0x2f2c2a3828b0f4a 0xff420284030cc6 0x3ec45b86070212 0x42602782b70fda) (w 0x253420f890908cd 0x112c23782e705d2 0x2bb427884ed08ea 0x5fc5ec8b430a96)) (q (w 0x2d943308a2b0136 0xa2c143828501b2 0x8413b875f0512 0x49c0948b810052) (w 0x8843f6858b0af2 0x13c15b864f004a 0xadc32a81090522 0x2f544bf4029809e)))) (q (q (q (w 0x1fb41428ac6809f 0x1fb40de8bcc8213 0x1fb402782cf0212 0x15345d380130052) (w 0x4a20e9c129024e 0x19f2135c1270042 0x15e4261845507aa 0x10d433986770b12)) (q (w 0x2f4c3bf85eb025e 0x1824202858b0af2 0x2f245e788b706ce 0x191c2e5866d0cee) (w 0x4a40398bcf0512 0x1f5c08481bf037a 0xa416781ad0516 0xd8613581d30fda))) (q (w 0x189453683e701b1 0x119c2a6827503d6 0x4a40228361056e 0xa42c582cf037e) (w 0xa2c13581d30016 0xb2c08487ed050a 0x74e09380290fda 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(18,14429921343),(20,102816753827903),(22,131406740594783),(23,869296994879168658),(30,16616688732438838669006218255830958086),(39,9224245838549129314455),(40,9335174031210079281335),(81,601703845423247139973876596883),(82,1135043461982617789),(83,136355885326525),(90,1013422079767216174),(98,100616656593031),(110,9150454358654328406168),(111,136353267253343),(132,851283146125410367),(162,23757373539),(163,873790146729820294),(164,873792345753075846),(165,873796743799586950),(166,124804368777350),(167,20771641885508748347590385332159676450),(168,873791246241448070),(169,873793445264703622),(170,873797843311214726),(174,107214464712872),(180,12885680192),(181,102816753819802),(186,136355079839911),(199,102266125508746),(200,6308741166),(229,131954281685136),(230,1013426478418354370),(232,74962256122560483807133840),(233,102816552271935),(244,837769598330101906),(245,1089971177462849682),(246,1089973376486105234),(259,1835103),(263,1139548161054744764),(293,14362075223),(295,1116994424628682904),(308,56826413423925238221193367),(328,12416393279),(345,76169226416113180903727150),(360,2028466290842674116885172300431366),(361,2028466291749516060052333485178886),(362,136355885244595),(367,4722875449008146145360),(376,11208409223),(379,1080970025790406800),(382,67707778863162119346987065),(383,968389382431228047),(384,71938982410396519087276226),(387,1085498367919333575),(390,8892402630545674617008),(392,1085498367919333552),(401,1135039063399211201),(403,113263389532298),(404,123709488201878),(405,508960090515693600),(423,3505174140419878133785),(440,9335178538109382705334),(441,1121520016300826818),(442,954878033860771985),(457,2332724719933924086383570313297926),(460,1949883),(462,12349530259),(464,117661972979858),(465,133055135768722),(469,1126033512673747122),(477,8892402616801510834352),(509,9224493567318718955702),(511,1126003273486278795),(525,138553499295900),(526,4722875442960160522257),(536,3579091738697773875229),(543,6936818046562083356826),(544,16242204871),(545,80273610948710),(552,35667370426252419142180911),(555,819741454247182390),(556,837769594638655542),(563,9298240000218438025262),(579,132504104689837),(580,38688024583651682276286481),(581,8154037403460842537039),(604,21270183535853054260200140719312846940),(606,1094477526070542490),(607,38690090848701209583083568),(610,9187582063123187466448),(619,4280162592940209135666),(620,963875878675734592),(642,75567014414489848808702132),(644,138554908754100),(685,1139547610023583938),(687,596759038582105025218346549442),(703,14429569159),(723,927821796849270879),(724,1089951383434608754),(725,15089887040847405711394),(726,1126030763894612138),(727,10336018579),(728,1085491219483205826),(729,33249260347934903160397866),(730,106115221561517),(731,1080944184179867760),(734,76473782557169365443829962),(735,38689795484596856347287584),(736,842258352066740240),(739,702641815480746012),(755,684627416971264024),(770,1116972981198831736),(786,133605763907630),(788,6899902018972895789110),(789,837749804301860922),(790,1085491219147604166),(791,562985691509096496),(792,10335953035),(793,927821796849270862),(795,7896048721899956518998),(796,80273610948698),(797,1008886590141939808),(798,544971292731129894),(799,9334921798841869369497),(800,68725987041312),(801,4243165518152532975642),(802,1135006073687965820),(806,828762947153215635),(853,8117436682278578323596),(868,136353804820632),(904,105562780868657),(905,13825351791),(906,14832771266),(907,1966191),(908,38688024583651682209234961),(909,1117015860474355808),(910,1071970524526157966),(911,36574175435380891769315345),(912,118211191783577),(913,1139516820946223150),(914,72542633271594241220935736),(915,508963937799643153),(916,38689980154717171209453627),(917,1080943082252017745),(918,824256599552082054),(919,38690127764709004070862910),(920,38690127778219802952974398),(921,544997684231807032),(922,137454927315139),(923,100615380738099),(924,123709823811787),(925,8781605056019491733646),(926,1080949679992873053),(927,8855139778499468304443),(928,10268819591),(929,132504104665233),(930,508960090515251217),(931,12886425663),(932,105565600006207),(933,14362288247),(934,118211392749703),(935,16644751479),(936,76473708765680674348269762),(937,136353804632183),(938,16644489335),(939,12482781247),(940,8965991420966902775942),(941,118209782169742),(942,38690238463189493299511325),(944,1135043461982617785),(945,34156212980577554080808998),(946,70424282919606135317520431),(947,36574359983911165934223398),(948,4722911483303327227960),(949,563016481458937912),(950,1085484072456216710),(951,1126032413161791658),(952,38690238206454625577926688),(953,139104396050640),(954,9335178533711000649930),(955,118207835914375),(956,14429659278),(957,14429667481),(958,9298280542513306992820),(959,84672663699510),(960,963850593868234838),(961,4722659249834732945440),(962,132504104665257),(963,9335043399328464011404),(964,138550948356154),(965,1008911882130563130),(966,1135030260057505857),(967,123158188269658),(968,138552827412575),(969,1134987379708313724),(970,864771402066083904),(971,837755852756664378),(972,9298010295745849467036),(973,9298028310144627409052),(974,1121523863249158325),(975,1139534414675984537),(976,1139534415615557826),(977,1071986468854513851),(978,1139548159443738797),(979,1121517267387433055),(980,657604169670803534),(981,3505174138770073788433),(982,6825826766117115576342),(983,123708951257183),(984,7084252354570109820987),(985,128107467563142),(986,6604632503404632440891),(987,963875885588340800),(988,819735405792378934),(989,869295343665315976),(990,9150548936445525671993),(991,9150593972441799458873),(992,1121496924475826326),(993,13892796555),(994,13893066891),(995,8301854572422441320502),(996,7121285487298574753916),(997,133055739748498),(998,9335178507319298637978),(999,14429937811),(1000,4722929496602459209788),(1001,963869287847886934),(1002,508960090515308561),(1003,138550679928895),(1004,123707273191543),(1005,12550611091),(1006,16980492475),(1007,1126002723126460555),(1008,864771402401169472),(1009,78624410157102),(1010,113261912252470),(1011,102814740168794),(1012,14430003350),(1013,105565330604095),(1014,12886392895),(1015,1117025761380720704),(1016,1089988770453708864),(1017,14362984543),(1018,2048111),(1019,9335178538109382705330),(1020,136352327803005),(1021,9298172437973059895374),(1022,136352327802993),(1023,68009899673635630839889984),(1024,136354475286653),(1025,136355549806721),(1026,136354475802753),(1027,132504104698029),(1028,139104395731117),(1029,1135039057694302232),(1030,37783285803525794504884283),(1031,16107724911),(1032,954867036932235413),(1033,106115154256008),(1034,133047752777811),(1035,1134992872366907451),(1036,38690238445174546309562430),(1037,837755299443515453),(1038,1134992872366907438),(1039,927847083804196911),(1040,113262583472192),(1041,80273610948654),(1042,963870935705796703),(1043,7932924192900087103622),(1044,121508115734677),(1045,11275657350),(1046,9150670558927856730280),(1047,133055269232743),(1048,842274297670189203),(1049,132507124703408),(1050,1135030261869445213),(1051,12416508038),(1052,35666521691354353029660697),(1053,4722929499351439794232),(1054,4611978786491785805853),(1055,968374534997622918),(1056,36876480528639309231087642),(1057,1116998273120780461),(1058,837755303000883335),(1059,100061598310439),(1060,36876591452328370553446455),(1061,8855306453474639970448),(1062,9298010295746184970396),(1063,6530642832140206948366),(1064,4353949567035755913286),(1065,1126002723596443802),(1066,35667554709024130031992854),(1067,9224444017824461439114),(1068,6530642832140206915598),(1069,1121502422503882887),(1070,55617118538808251510825103),(1071,98966516703378),(1072,92368641532038),(1073,33247858395380902785064974),(1074,38690238436167345779466269),(1075,8781614063219014484102),(1076,1990897),(1077,36574359866791184122036249),(1078,16309207135),(1079,4612113896130075885600),(1080,5071206589102080577119488617930774),(1081,4888650045273050192476414616731680),(1082,1116976274834137143),(1083,76169447916704787936460956),(1084,35667111987164711735386134),(1085,133053121708095),(1086,12282175630),(1087,1085484072456282306),(1088,33249260347934903093248014),(1089,13892763783),(1090,1126030763894104203),(1091,38690090632502035633012768),(1092,9335178533711000649898),(1093,35667111987164711735410735),(1094,38688024583653332080656413),(1095,1135039056150757441),(1096,35667554709024130099240998),(1097,1139548161054744796),(1098,5276264235128024588330),(1099,1400971),(1100,136355885498548),(1101,33249260347934903160397838),(1102,35666521691353802938302489),(1103,9335178522162772746419),(1104,8929061902373466046630),(1105,7121204400513036157064),(1106,1085481323139809415),(1107,6973445756352802979872),(1108,5608490317826732245016),(1109,8929061901821495361670),(1110,1080977166776803345),(1111,9298248997517256466510),(1112,8375353294700285845542),(1113,936859235224002700),(1114,9335178535359059861691),(1115,12214550591),(1116,1080943079768596527),(1117,9261233907786281304210),(1118,100616455241875),(1119,38690090871222506590363704),(1120,9150449786876590481433),(1121,954876934080757954),(1122,1013428127551545538),(1123,8302003222551797006486),(1124,121509726716098),(1125,36876591452328369479704631),(1126,1094477526070509718),(1127,100617260548230),(1128,1085491220020101314),(1129,1013428127551553686),(1130,9150670558927856992456),(1131,113259898986520),(1132,114363102478478),(1133,2072783),(1134,134703866249410),(1136,123709488201922),(1137,12282126470),(1138,968389382498336903),(1139,9335169527058078793901),(1140,136904298823874),(1141,1013428127685796034),(1142,9150449853405299318936),(1143,34156212967058508257304590),(1144,4340792216068984735397028978540558),(1145,1204366),(1146,12953493680),(1147,131954348826768),(1148,1094477526070411403),(1149,515043509754826765136007618694),(1150,9335178507319298572442),(1151,106115490046121),(1152,8781587041621250498699),(1153,12953518253),(1154,38689795687284129889910801),(1155,614085967264501865862003212471),(1156,15101296841),(1157,139105000063189),(1158,37783433399996382318174270),(1159,1982691),(1160,35667111987164161644027926),(1161,33249260492067685570043918),(1162,963856087936098331),(1163,76473782561663618685304988),(1164,14362132575),(1165,1139540462862344379),(1166,117657945497624),(1167,131955757547615),(1168,133602675793983),(1169,138551351058529),(1170,13892763787),(1171,38689795484595757036986400),(1172,553978492321464352),(1173,67626475421728),(1174,118211594494102),(1176,131949650640955),(1177,1094498968359362743),(1178,12550643862),(1179,123709823754385),(1180,38690127778220902934364222),(1181,37783433399996382519738430),(1182,4612217503663067455550),(1183,36876480672772091640733722),(1184,16980533486),(1185,436900847075991584),(1186,824256598411174023),(1187,4464404833902378024992),(1188,36876591438814822623879230),(1189,66528239034471),(1191,9224444023323630477517),(1192,123708749922457),(1193,1126034609567867050),(1194,16309403835),(1195,1139544862452711644),(1196,62871522110316104501043340),(1197,38690127764698557099524143),(1198,4722911483302722936857),(1199,38690127778218153685532734),(1200,9335178532060927746253),(1201,1071971074416623761),(1202,13892763793),(1203,9224471048769685119159),(1204,38689795628729639025369120),(1205,8929034874177625145458),(1206,1126033511599218739),(1207,517965640301731862),(1208,84672462856331),(1209,56220806572745338930020384),(1210,8781614063769106333890),(1211,576529478290464800),(1212,106115221495953),(1213,11879637126),(1214,139101174431901),(1216,4722929486155688968221),(1217,13892796561),(1218,9335178535360469106861),(1219,103916399648918),(1220,4353697344013394558998),(1221,106115422945437),(1222,38690238445171796456489019),(1223,1990894),(1224,1990863),(1225,2048207),(1226,531478088182710294),(1227,55919313100224310939861132),(1228,113809789468811),(1229,7711315536895518933024),(1230,576529478290464848),(1231,563016481592827960),(1232,16779157731),(1233,2048241),(1234,38690238445171796456726590),(1235,8965991420966903046278),(1236,4722803383716721205273),(1237,12482764855),(1238,1071971074416656519),(1239,4722929499351238279228),(1240,12953452601),(1241,128106058088617),(1242,4722911483302722854937),(1243,623968932371201462989081657376),(1244,1117025214578426056),(1245,9298276040561604878514),(1246,38689795687284131098124336),(1247,101167352135848),(1248,4722875442960161013839),(1249,4243165518152532975645),(1250,963884683359789250),(1251,38690238350587407987507232),(1252,131957033336999),(1253,4464404833902377828377),(1254,995365892903387216),(1255,1085491220020125890),(1256,1139547611231781084),(1257,9224471048769685340372),(1258,75567051298961997323190422),(1259,576514083986726944),(1260,38688024583653881836445721),(1261,76171551124784806201295058),(1262,131957033337009),(1263,100063947743286),(1264,8301998720051681231042),(1265,8855013683211017109566),(1266,118207633956927),(1267,1139544312227045589),(1268,436900847075991577),(1269,15101239504),(1270,1126006022265520285),(1271,1085498367919128681),(1272,76473561196237732485595330),(1273,38688024583651132520529945),(1274,37783433399998032659595326),(1275,1139543212849692848),(1276,1228939),(1277,968374534997680271),(1278,37783285812532993759649854),(1279,7158147446950067503250),(1280,38690127728669760617431095),(1281,8892393620597372199057),(1282,8892402621749313249456),(1283,101167352135857),(1284,38689795687281930866655249),(1285,14161469587),(1286,4722929468561154244640),(1287,990898033444233364),(1288,76473708761184221278085320),(1289,38690090632502035968426009),(1290,13825204270),(1291,120956816359563),(1292,124806851911818),(1293,106114483200145),(1294,968387179649851526),(1295,14363025559),(1296,869297544769175725),(1297,8117522241875204046988),(1298,123708816728209),(1299,38690238206454624839532573),(1300,38690127778218153081290807),(1301,98967590600750),(1302,8929192518855072825487),(1303,1126034063570124883),(1304,1126034063569346611),(1305,38690127751196555317272638),(1306,436900847075991581),(1307,133603012305043),(1308,14429692051),(1309,12952510513),(1310,16779190479),(1312,4888650036809388863586282358145084),(1313,12952477745),(1314,76171551124784806201073842),(1315,968376184599994414),(1316,36875705900513246224801821),(1317,38689980177243965640892478),(1318,1071971074416165003),(1319,38688024583653331543785501),(1320,7121289991997713752188),(1321,72542670453356750626455696),(1322,100615448510510),(1323,9335178535909889638581),(1324,9335178535359059812509),(1325,38690127764709003466760254),(1326,563016481593237550),(1327,508960088434933777),(1328,38690090857708407898202174),(1329,38690090871220856651522073),(1330,1121502422705299632),(1331,10067517575),(1332,1094477526137757864),(1333,38689869474257676955795515),(1334,76171292834323581870260270),(1335,106115490046105),(1336,990878240020308108),(1337,66498742345067553988214924),(1338,1080970025723175056),(1339,1139532215182966941),(1340,990894732896051340),(1341,8929061901822569136274),(1342,968389378673074311),(1343,9335178537559559864540),(1344,9335142504911834022082),(1345,132504104698001),(1346,4612231017210392862780),(1347,824258249557745814),(1348,1094477526137757862),(1349,1139544311555875029),(1350,9335178534809706602674),(1351,38690127728674708889518135),(1352,4612122919274396786720),(1353,1089975025887764626),(1354,619043166554678859631886024850),(1355,75566792792319196128297106),(1356,16980517065),(1357,9187564044324886380738),(1358,136903627735234),(1359,136902889455769),(1360,136902151110809),(1361,72846562326919316359454914),(1362,1139547610493149365),(1363,1139548159443689645),(1364,9335178538107838881973),(1365,75566792796825545340256426),(1366,86321730314382),(1367,842273746773524627),(1368,1103514964445528253),(1369,139102986281117),(1370,864788446711185552),(1371,123709353361454),(1372,9335178538109382787260),(1373,9335137996365679460546),(1374,2072814),(1375,74961296599098386415337534),(1376,4243215059397970157647),(1377,8117414166480538542228),(1378,9224466514930870706330),(1380,1139516821281767470),(1381,6862837375892594237487),(1382,2072687),(1383,1121528814004134022),(1384,1139548161054310573),(1385,38689795628729639024959505),(1386,9224218816399394660499),(1387,1121528813467607234),(1388,1008927826257715356),(1389,9334921798840996798588),(1390,136902151209143),(1391,136902151209113),(1392,121509659607234),(1393,9334921798839721664636),(1394,139104395821250),(1395,13624262795),(1396,130855776862347),(1397,851282596369686674),(1398,9224466514379973804179),(1399,7379494858986439647366),(1400,16242073746),(1401,12282183827),(1402,1139547610023698626),(1403,1139547610023592130),(1404,9335178534809304006837),(1405,9335178534810377748661),(1406,3579091738696767242269),(1407,38689795484596856615723040),(1408,6309281903255759478798),(1409,4612122919272651685917),(1410,9150404751430072582169),(1411,819708464736944157),(1412,1013431425616593053),(1413,436900847008882717),(1414,819754099772031030),(1415,100063007858742),(1416,8929192488068478787719),(1417,137455262777557),(1418,131953610055734),(1419,12214722614),(1420,1139540462862303419),(1421,113261912383542),(1422,139104597450972),(1423,12550643854),(1424,14362927255),(1426,9224466514930870689962),(1428,123709823770769),(1429,106114684625049),(1430,106114214731921),(1431,106115490029721),(1432,106115020071065),(1433,38690127764707354199154735),(1434,38690127764709003466596399),(1435,1094478076094660755),(1436,106115221594269),(1437,7674741834561635860620),(1438,7121294492848293650486),(1439,990895282651816076),(1440,8597119583838369095820),(1444,1126003273486385299),(1445,8892402629995650326701),(1446,7121276478450052571190),(1447,8264965602168368226400),(1448,1695931),(1449,6161707950666083065870),(1450,1103514961828012178),(1451,33248928387619565297066001),(1452,316946804609817446647224074265),(1453,35667370430758767548620847),(1454,1085473625619234989),(1455,9298023808193931870364),(1456,8265109701964690702432),(1457,33248374904215516744040465),(1458,873796744135131270),(1459,75566829861463123251609746),(1460,10537255051),(1461,968389382431228038),(1462,5050877131127770668281280947429518),(1463,118207634554970),(1464,38688024583653881232490513),(1465,9224457528623343550602),(1466,8929061901821495361679),(1467,684600475714592801),(1468,626473226892789870304349872282),(1469,34156212980577554080808974),(1470,1094475324832505990),(1471,963870935705796694),(1472,963870386017198219),(1473,873799495061913738),(1474,1008906378531954727),(1475,84122774093914),(1476,1135040155125456986),(1477,84122170114138),(1478,810742502202163290),(1479,1013422628717961364),(1480,864759854441955360),(1481,414381198463721498),(1482,38690238458685343916318749),(1483,36876480686282890522845210),(1484,837768498281513018),(1485,12214329403),(1486,37783396492990287110963229),(1487,56826413423925238221193362),(1488,102814606057614),(1489,34156213111191290666688526),(1490,864793943195304000),(1491,819735405792378943),(1492,38689205319407381053177873),(1493,864793942859759680),(1494,14429905038),(1495,1126002723596443818),(1496,626473226671194738295756398762),(1497,121510397894802),(1498,9335178532060927467690),(1499,702645111263445025),(1501,138548934877277),(1502,1008891537675518010),(1503,9150670558923830173864),(1504,1117024664016060462),(1505,8966086007002491936902),(1506,599227965676834866890716364943),(1507,12550586507),(1511,131953610063935),(1512,9297861645066738319392),(1513,117659958689855),(1514,137451571470475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c16982ff17a5 0xc7418f86750c4e 0x162c2c083f70cda 0x19da135c12b1726) (w 0xd9c135834705e6 0x18242e5866d080a 0x1945e7858b0b12 0xc14261426b8256)) (q (w 0x162c2c48579068e 0x29b45e942f386ce 0x162c1c982d30cbe 0xc7c31186590fda) (w 0x2e4c17983f7063a 0x181c2e48651080a 0x220c032826b056e 0x22dc2c585810256))) (q (q (w 0xb3c3eb81ad002e 0x2e4a135cbcf0fda 0x10141cb839105a2 0x196431186070566) (w 0x5c45b80fb01e2 0x74c0818101174e 0xc7416983f685a3 0x18242028b93063e)) (q (w 0xb4415b86270cea 0x1f5c00b858b0b02 0x22dc13580d317a6 0x42416781bf037a) (w 0x3c407d87ed0516 0x40c0808ba70052 0x1a42e5401783a6 0x172415b85ca85a3)))) (q (q (q (w 0x19b415b865085a7 0xbce03482f2860b 0xacc31283950cbd 0x5c18182f308ce) (w 0x2f4c5e781ad0b16 0x6fc45b826b01a6 0x2e9c07880fb0516 0xb4c0e981030202)) (q (w 0x42401482cf037a 0x264c18240178fda 0x5e0e98265002e 0x2fc019885f01dd) (w 0xa400b82ca8213 0xa1416540178fda 0x74e147826e8053 0x271a132c17901dd))) (q (q (w 0xcf4030426b86d2 0x28ba159c1170236 0x2dc4ca42d389e2 0x19c4157869c85e7) (w 0xb9c174841e8607 0xc7604c8126860b 0x242218fcbbb1069 0x90c1674361860a)) (q (w 0x152c04f84e88723 0xe141764393966e 0x1e8420c439786fe 0x112e1d98a77066a) (w 0x11fc23e8549121d 0x14cc18a89c888ef 0x130a276c509098f 0x6c425f44f58952))))) (q (q (q (q (w 0x137448744bf895a 0x188e14582c88aa7 0x19662468a571125 0x112e2b4844b0ad9) (w 0x134a33ac5411491 0x81c4f4475f88ca 0x90c31147d7885a 0x217e1ca8674906b)) (q (w 0xbb2449c5a513e5 0x81c54848b7870e 0x12cc26848df885a 0x253611a8a20925f) (w 0x200437c859d0e1d 0x248c3c6869e9003 0x29dc151856e8f1b 0x1fde2a187f69247))) (q (q (w 0x224a4bfc235042d 0x51c5c14893827e 0x288611882ce938f 0x7b245ec0cb1179) (w 0x28be0fb84df0142 0x28fe17482eb0719 0x2542524c8270f01 0xebc1864a5785ce)) (q (w 0x15241fd430d8a66 0x2284130821687f7 0x40c0808a4894db 0x2ae2548c0d50eb6) (w 0x32c4184ab98a86 0x19bc157869a9063 0x10bc2a8858c958f 0xd8c21285a10982)))) (q (q (q (w 0x2b844ba45518952 0x6fc0dc8b0c9647 0x19e41b1866c964f 0x2d0e2d084f4966f) (w 0x2d160db81bd1619 0xb025a3c8eb0875 0x1ee25c9c2790272 0xfba5d3c0b9017e)) (q (w 0x92a5dcc2e705d6 0xb4103424b8772 0x287e1e38a1e805b 0x1f2a558c3b31561) (w 0x1ebc10347cb813e 0x2aa62a38aa88f5f 0x2d325bfc0d516fd 0xb645704b4d8466))) (q (q (w 0x2e9e0608ba695c3 0x28321ffc54d07fd 0x15145534bbb8b32 0x2bb62a58aec954f) (w 0x27fa5e4c4b11579 0x150c1b849ff8022 0x26be2c989ae86e3 0x299a5e5c42712dd)) (q (w 0x12c44fb4bcd817e 0x19662a2865893ef 0x2b022dec5490b79 0x145c4284ac18852) (w 0x119e103846690a3 0x25a217ec2b905f9 0x56c47349698b42 0x28262538a0891cf)))))) (q (q (q (q (q (w 0x1c8225fc59b097d 0xabc5ac4bcf8012 0x2c0e09c8b0296b3 0xbfa5dfc157177d) (w 0x5640844bd78042 0x23ee00188fa8213 0x296a49cc5931271 0x12c45514a5b8b42)) (q (w 0x2a061708a809547 0xfd2509c59d1425 0x11140a743f5884e 0x111615881a6829f) (w 0x2de24f9c2af13e5 0x167c5314b798a8a 0x2f662ce843694c7 0x16fa449c2af1125))) (q (q (w 0x15045994bdb8562 0x12e62c384b89667 0xc9a439c59f10e5 0x2f7623c847b009a) (w 0x23f24ffc15d13fd 0x109c42848fd8a8e 0x21462128968884f 0x2c2a1c9c1e70725)) (q (w 0x109419549698842 0x2c2e2d18b588657 0x4225acc4b1177d 0x14dc49c4109800a) (w 0x10962128a5a9273 0x283252dc2e71501 0x4fc5094a0d8b4a 0x298e2878a629427)))) (q (q (q (w 0x12e2540c5a317b5 0xd945ab44b98aea 0x139a211c42305ea 0x29f25abc3ab0a16) (w 0x3dc1594a7d8042 0x2ae00582970156 0xace20180f3172d 0x4b4422c0031089)) (q (w 0x133c0d08a2a977f 0x134c18a875e97b7 0x8d451581a117bf 0xb3c16688f50462) (w 0x2f861af8b9b056a 0x88411a852b0cc1 0x178a5f1c5850af2 0xb225f2c6d306ca))) (q (q (w 0xa044d74be78456 0x94c5f0874697d3 0x1136229844c97c3 0x28aa5f5c2530e8d) (w 0x10da5f6c2310456 0x15e41678291176e 0xad45f58be10b16 0x2fbe15a8bb78cae)) (q (w 0xb3c166829b17d9 0x1b2420f88d097e3 0x8c411a800f1592 0xb340608a4714aa) (w 0x2fbc55b812b059e 0xad4129857917e2 0x20aa55bcbeb1736 0xb3a564c1ed000a))))) (q (q (q (q (w 0xbd43814bef846a 0xe0c05a4bf38da6 0x8c411a8bdb0d92 0xb3447a8291004a) (w 0x2e6c15a8579059e 0xad45f88bb717d6 0x2faa05acbeb1736 0x244c3294bb7859e)) (q (w 0x196c3288bb7004a 0x2adc03280b50966 0x2f8415a858b0b12 0x244e010821c816b) (w 0x2e8a55bc0f715e5 0x2fbc5f54ba385ea 0x5740a34bb79736 0xd8c4eb4bdb801a))) (q (q (w 0x2f86099860c93af 0x1da25f8c0cb0291 0xb1a5fac5850af2 0x2b8421d4bf783e6) (w 0x1c0c22a870e97f3 0x2ff6060812697f7 0x198405a8bf50cb9 0xad432d82b5176e)) (q (w 0x11e4026818e816b 0x26c405a4bb788f6 0x2fb416540b597d6 0x2fae0b78a6c9363) (w 0x2e6a5fac16f1141 0xad4156864b17c6 0x2ffe0f9887697c7 0x1c8e59c87230596)))) (q (q (q (w 0x6e45f681bf1456 0xab43258b9b016a 0x22925f6c2b504a6 0x8ac39148a580ea) (w 0x2824328472382b2 0x14cc33088db08aa 0x15e431289090ac6 0x5ec32e865b035a)) (q (w 0x228416581bd0b92 0x192c5f6872302de 0xad45cd80b5055a 0x195c312836104a6) (w 0x3042f4812f14be 0x5bc2e488a1043a 0x2fb4391865d037a 0x2e6c05a82ad0c96))) (q (q (w 0x297e15a860704a6 0x1c8c52f85b51455 0x2e6c05a82ad0c96 0x1f8a2dac253056a) (w 0x194c09480651746 0x8745c18a4701f2 0x28ac0de816f0b92 0x16242da82cb0332)) (q (w 0x1974327865b0b16 0xab43258bed0e46 0x94c15a8b9b016a 0x198422a8be2816b) (w 0x192c5cd80b5046a 0x2fb432e865b055a 0xff44d740b5856a 0x17641b386c6855b))))))) (q (q (q (q (q (q (w 0x14cc0fb8218856b 0x11ec2d684a08b6b 0x1bfc22a870a8e47 0x3400886048fc7) (w 0x32c3264a47800e 0xc19288668c9b 0x2dac51784c690cf 0x1e045bf87e8945f)) (q (w 0x8041654a5f8012 0x1b945e586d69737 0x1b7c27986e29747 0x2a362a18a8c97c7) (w 0xea5f6c0250431 0xcfc0314c018632 0x25360dc894c9807 0x301604b854d04e1))) (q (q (w 0x198a603c0c90431 0x2e763038657173a 0x9ba604c405135d 0x78c5224c0b8a96) (w 0x303624d856c948b 0x303e24d85051309 0x2822608c40f11c1 0x5bc5444c1388aa)) (q (w 0x13cc4b54c1594d2 0x3400886050f26 0x440a64c17800e 0x27fa60cc007001a) (w 0x440a34c1b83ae 0x307e0ae800d183b 0x308638484f30e09 0x308e30f84050dd9)))) (q (q (q (w 0x25d64ba82d706a9 0x2b4a612c02b06b5 0x1202569c58b0af2 0x78c6054c27921e) (w 0x2a2401382189817 0x306c10c4c2983c6 0x15a2615c02702ce 0x30be2828c2d8a8e)) (q (w 0xf2c3f483091191 0x62c60588e69863 0x8c48948e7850e 0x30ce0d98a089227) (w 0x155a61ac0cf0431 0x3062169c3f705a6 0x9c261bc22f0472 0x17b261cc547051e))) (q (q (w 0x11da61dc0b5002e 0x17f42e181b31602 0xd6446a806500e2 0x12d42f485870b16) (w 0xf4c4708ae10676 0x10e42f888d7123a 0x24741ea82069603 0x22a248ec2071602)) (q (w 0x179a580c3b901a6 0x179a61ec0cb01a2 0x30fe003800d0022 0x310600880070291) (w 0x8d41188c1916ad 0x3400386329887 0x2d412d4c458022 0x64405a864884b7))))) (q (q (q (q (w 0x22262a28888988f 0x2222624c54704dd 0x30640a488898962 0x574008800d000e) (w 0x312e1658299053a 0x2622626c4f70a65 0x10c43444c4f816e 0x10c6103860b0d16)) (q (w 0x314605a82b70cc9 0x27da420c53f1081 0x312e625845d037e 0x2242624c28b1891) (w 0x2e6415b851d02ca 0x110c3fb896b1892 0x2c34110814b0292 0x90c0ae8c19046a))) (q (q (w 0x30b2629cc4b047e 0x1c6294c558516 0x346258243047e 0x44625823f0486) (w 0x28ac6258243047e 0x312e6258243047e 0x312a629c51d0dfd 0x14742274c4b9012)) (q (w 0x1464104444f82ca 0x16742c6420983aa 0x18ec201863898af 0x1c31d4c598b8e) (w 0x5262dc00d0022 0x170a62ec5c7026e 0x18262fc1370266 0x18608f811b0082)))) (q (q (q (w 0x46e05a85191121 0x69a448c0b51121 0x3400a41a7816a 0x318e003844298c3) (w 0x2242632c00d0022 0xa641654c6782ca 0x25ae008896a98d3 0x31ae33e81650e01)) (q (w 0x10b434283650861 0x10c630585cd026e 0x24ba636c2070b19 0x2d4406492f86f6) (w 0x96605a8258901b 0x2a32637c1b10579 0x5dc62d4c7183be 0x2ed60c58bb498e7))) (q (q (w 0x302a63ac1830349 0xebc3b04c778316 0x31e60b2886a8ec3 0x163263dc021024d) (w 0xe544654c7d895a 0x146428f86de9197 0x22e438886a298ff 0x18bc44782bc9903)) (q (w 0x32160bb81c69907 0x321e2d1859f0e0d 0x184c20786b112a1 0x5e40e34c8987ae) (w 0x276a0e3c08d0116 0x276e16e82db05ca 0x1642645c4a91135 0x78c2744c8d805a)))))) (q (q (q (q (q (w 0x32461d783f0991f 0xd1a649c1b70599 0x23b264ac2f50956 0x12d41ad48ed82b6) (w 0x73403a82fb192f 0x4a407c878085f7 0x13e02781269933 0x20bc40c4c9b81f6)) (q (w 0x3ec4c148198dbe 0x3f607e8780993b 0x212264fc0f70b5d 0x1b8c29d86df17c6) (w 0x32861108a809093 0x1b52651c51d0db5 0x2f343c04ca58a72 0x32a607c8630994f))) (q (q (w 0x155a291c523057d 0x2332291c5230af6 0xa2464d4cab8046 0x32be0d68bba995b) (w 0x9ec2cc80b5057d 0x32ce05a858c9963 0xc8423f4cb58a76 0x2d46364cb7891e)) (q (w 0x32e6512895098db 0xe8627783ab0741 0x32c265dc0b91559 0xa6c3e94cbd844a) (w 0x330640686dc997f 0xb3447a8391197d 0x32fe14b8cbe9987 0x2622135c59504d5)))) (q (q (q (w 0xa0412c4cc58166 0x33261b58950998f 0x2432665c4a3131d 0x150436a490d8a76) (w 0x333e2cf8886999b 0x7fc077801d10c1 0x2d4394401d83f2 0x334e2d182c299a3)) (q (w 0x32ca5c9c5a51725 0xf7c4684cd58a7e 0x33661d8811e99af 0xe5a420c0b51081) (w 0x15aa66dc43b07c2 0x96266ec54309ee 0x8841654cdf83aa 0x338e2a2856a99c3))) (q (q (w 0xa743e94ce583fa 0x33a60d88bba99cf 0x194c675c4ad0db5 0x2d448686e299db) (w 0x81c3378ced1946 0xeea486c69b0d0e 0x33be1c483bb93d6 0x1b742ea8cf18962)) (q (w 0x1ac40d681b1035e 0x2434329862f19e7 0x1ef434386e30d36 0x20cc19d82ec99eb) (w 0xfa42fa4cf7899e 0x33ee3178cf98446 0xcf467ecb4109a5 0x10ec47483e90676))))) (q (q (q (q (w 0x6bc36e85d50712 0x33fe35881ad0362 0x1a6c4868cf519f6 0x1a1c37186530cde) (w 0x95e05a8256921b 0x163267ac1c3125d 0x14ec32980b519d6 0x1b5c2cb82070d0e)) (q (w 0x8844484cfb8dc6 0x8fc1654d018596 0x6e465f87d31a07 0x19ba661ccc3037e) (w 0x33ee67d8d059946 0x2cc0d48a430415 0x290e094812700ca 0x3302683c5491919))) (q (q (w 0x33ac2a489a3191a 0x342620788e89983 0x1e9a660ccc10dc5 0x10ea3d3c7f31a12) (w 0x328c6604d099a12 0x243434386530cde 0x33062568cb29947 0xeea662ccc50255)) (q (w 0x6cc36e8d0b86ee 0x1c40d485d5035a 0xb43f98cc500ca 0x12b405a86b11982) (w 0x75463f8cc182ca 0x10ea662c66f0dbe 0x1b743618377055a 0x1b8c36f84a9095e)))) (q (q (q (w 0x31fc29d80b50b1a 0x290a156c6e30b26 0xab412c858701e2 0x31fc371853b016a) (w 0x1b522c3c6df03aa 0x51426b40f581ea 0x61c07a80010b72 0x75431a86af04ae)) (q (w 0xab436f853b1082 0x14ec662858702c6 0x2f8c37185930cde 0x9dc68040018dc2) (w 0x212207ac6df18fe 0x16ac2dd8c7f028a 0x338463380f502c2 0x413b827f04fa))) (q (q (w 0x1b8c31a86d90dc2 0x633786df18fe 0x3d6371853b1981 0x96466189150d0d) (w 0x14ec07a85950dba 0x1b7c0ea8c7f0dc6 0x194c65180010cde 0x1b6c4868cfb0d0e)) (q (w 0x1ac43d389f481eb 0xa043098cc30dba 0x31fc0008ced01ea 0x14ec4868cfb1946) (w 0x19bc34380b50dc6 0x169465940018ca6 0x81c66684ad0a3a 0x3d6337869b0dae)))))))) (q (q (q (q (q (q (q (w 0x51636b85a518d9 0x3d632980f50d0d 0x1b6a0b0c50110fd 0xa6467340f581ea) (w 0x95e2268c4c82c7 0x81c05a8c570dc1 0x9f6256851d0dae 0x312c36e85a10b19)) (q (w 0x434380b504fa 0x147407a86d7040e 0x3d6329866f095a 0x1b6a13ec4fd0ad5) (w 0x25f430940f581ea 0x1a1c66680f484ff 0xab625884ce81eb 0x17541c484d7891a))) (q (q (w 0x6b40d881af0dba 0x167c05a82bd0b0f 0x6c446886dc8b57 0x15ac27e81a50d62) (w 0x75412a86df0a86 0x9dc0b284ad016a 0x16ac13c86130822 0x9561c4843a834b)) (q (w 0x6960b281a50c79 0x1b6a2d5c0b50579 0x194c37087bd034a 0x1a1c33780f50d36) (w 0x279c2d841a58002 0x1f4a2dcc48d09ae 0x6e40df816315f6 0x150c358848d0b72)))) (q (q (q (w 0x150c6468cb28b73 0x16ee33781d50dbe 0x1b7231ac3ad19ed 0x1b7c2dd859b0b72) (w 0x1b722dcc66f03aa 0x16e437045bb8372 0x43438ced0ea6 0x1b6a2dcc1a501ea)) (q (w 0x1abe33780b51116 0x17540348c8b0db5 0x6b40df81bd0dba 0x2d467082cf02c6) (w 0x17d43cf86c30442 0x19bc35786b1044e 0x3d400086530d0e 0x16e40d287530dc2))) (q (q (w 0x16e61bb84d0834b 0x32ca357c1650db5 0x9dc12c46d9895e 0x2bdc1c485d48f4f) (w 0x1b7415d86b10276 0xfa42fa85ab0b46 0x15bc28180ae8577 0x2e3c19c8337167e)) (q (w 0x342447483e907be 0x9dc13c86130822 0x2d415d45038d62 0x33e4281865319fe) (w 0x433786870d36 0x27c215dc1a501ea 0x23a41f285ab8926 0x4358884989ee))))) (q (q (q (q (w 0x224207ac1a501ea 0x1b7c3378c7f0d5e 0x245413b8840834b 0x694110897d0596) (w 0x1a1c15d80f50dbe 0x333400086530cde 0x14ec0a240018d0e 0x194c675874f0d0e)) (q (w 0x25c4037878081eb 0x3d437141458246 0x9ec20089ae81eb 0x64c0ce847e834b) (w 0x169413d89268577 0x134424e8a9a8d5f 0xe0445b449d899e 0x26fa24ec49d09a3))) (q (q (w 0x16944cd488b83b6 0x100450681ad1482 0x1b5c2d282070daa 0x1a1c371827b0a76) (w 0x7040dd87d29123 0x22462588890916f 0x28dc0a280f9194d 0x17d42ea823b0182)) (q (w 0x4e409f81410c26 0x407a86d71122 0x1b8c67486529123 0x224644886dd0d0e) (w 0x28dc10c87b50289 0x17d42ea823b0182 0x2d4448813f0282 0x1b8c13d853b0dae)))) (q (q (q (w 0x3d600080f50d0e 0x2d436d84ad14d5 0x1a1c36b85a5040e 0x1a6c32980f50dbe) (w 0x51605a8a6a81eb 0x7de26381f709d9 0x1ed62d287830d0d 0x22460fe81f90ad1)) (q (w 0x3d2486c50d0dbd 0xc544ee4915957a 0xc5453b4927989a 0x1b7a4cdcc4d19ba) (w 0xc5423149dd94d6 0x76c54649f1954a 0x27764cd89dc93eb 0x1b6c520c45509e9))) (q (q (w 0x10c3c04a438dc2 0x2adc3bf812b179a 0x17d42ea80c1040a 0x4e409f81410c26) (w 0x169452086e094d7 0xd8c32981b10db6 0x12d436184b10dba 0xb0c11089dc951b)) (q (w 0x1ed413b82790c26 0x1b7436d81b1151a 0x2d435884b10ca6 0x81c25185a50d0e) (w 0x245407a869b0dae 0x1a6c00086d714d6 0x7cc0fc821681eb 0x21be114886e8f6b)))))) (q (q (q (q (q (w 0xb0248ac74f18f9 0x3d405a859919e6 0x1b8c34d868704f6 0x124c1c649dd8ca6) (w 0x10ec4848cb9091a 0x17d4208856d0f3e 0x9dc13c82290c26 0x2d435887830586)) (q (w 0x2772535c5450b3e 0x161c5354a8d957a 0x117e22f82ec8b0f 0x29ae21d837f11d1) (w 0x1a6c32985870dc1 0x161e34389dd01ea 0x1e82546c4b11519 0x2a6e57b8a6b070a))) (q (q (w 0x1b742d185030f05 0x1a6c3438587151a 0x194a281c9dd01ea 0x1a6c281858719fe) (w 0x263c36f450381ea 0x9ec3708587935e 0x10ec1fe86870dc6 0x277634d80f506ee)) (q (w 0x2774474832f12e9 0x3d435883770876 0x2a3609d85f493bb 0x95446885d507c2) (w 0x9ec2c34aa58d62 0x1b6a2c3c69b0d0e 0x1a1c2cc80b51032 0x194c25786e3131e)))) (q (q (q (w 0x20664ee86c30d36 0x277620585b11a11 0x184c09883e70be9 0x2a9455ec4110f42) (w 0x3d434d88190d62 0x168c52148198a06 0x3d4329843b06be 0x290e40c86dd0d36)) (q (w 0x29ac1f48a8d0ba9 0x140c5218a8d8d62 0x194c0d8869b01ea 0x206640c86dd0d36) (w 0x34222c3c3fd0b0d 0x1754309840b072e 0xfa42fa813b0262 0x161c3704a438d62))) (q (q (w 0x3d434d88191486 0x22a2c3c6e30a06 0x2af440c40e781ce 0x3d434d86b10b0e) (w 0xdac3f945878a06 0x206621d86b112a2 0x4ec2ea83790fe5 0x206621d88190bea)) (q (w 0x2adc521c1350c25 0x10c03887810baa 0x3043bf812b1106 0x1cea552c7f3040a) (w 0x102c4c181111676 0x1754309837900e2 0x2a942fa813b0262 0x1ac42c388190fe6))))) (q (q (q (q (w 0x140c07a869b0002 0x2e3c2a087a68223 0x87c07586d5039e 0x1dc30980231226) (w 0x4ac078836b026a 0x1dfc4a885d513f2 0x1a1c3588cdb0182 0x3d4281843b040a)) (q (w 0x1e022c3c0010d36 0x285c55b8b7f14ce 0x4c41d885d50c26 0x161c2fa83f10276) (w 0x3d40008909151a 0x22f22c3c5030d36 0x1439dc64d106e 0x32240838819820a))) (q (q (w 0x814060877f13f2 0x18ba546c0f50002 0x194c36e8aa58362 0x342437082290962) (w 0x104420586e3072e 0x4ec09885d50c26 0x1ac42c38a8d0bea 0x1a6c08880f50d0e)) (q (w 0x7410a40f58a06 0x133200ec1f302b2 0x324c3e94111861a 0x3d41158231197e) (w 0x6f465f430d8002 0x3d418682cb059e 0x140e11a89be861b 0x8c43e981631925)))) (q (q (q (w 0x161e00080f50456 0xb2c16781bd02c5 0x1aa22c3c0f50b0e 0x14dc3754a8d9722) (w 0x144428b870a957b 0x2e460d78886967f 0xb4a5f1c6410c71 0x14e42ab42d38a72)) (q (w 0x125c23f45578802 0x319e4288678892f 0x114255ec5391579 0x138c1fd445185ea) (w 0x14f437744e389be 0x62c24b4c6d8e1a 0x31fe29c869c892f 0x22b42e983630bb9))) (q (q (w 0x2af655e8c6c915b 0x12bc636c4ad0d95 0x2b4e2038ad29917 0x19da651c5950de5) (w 0x31b2653c51f0a36 0x24a2636c58d12b6 0xd943624cc18446 0x330e21984370802)) (q (w 0x2c1643a8b050bd5 0x21d643a88c10bdd 0x23062f782b10bd1 0x31060ae800d1881) (w 0x230a431c18310c5 0x16a2461c7a305b2 0x226a1ffc53d07fe 0x8942df489b895a))))))) (q (q (q (q (q (q (w 0x12a424686f2998b 0x6ae03281aa999b 0x10da4dec1b11379 0xff42194ce1915a) (w 0x33a61498c0c99cf 0x33ae25784a90d99 0x33b62f082250b95 0x33ce16082bf035e)) (q (w 0x33de34c80690b9d 0x33e641182b10f29 0x194432f8ac10cb5 0xedc0584cfb8caa) (w 0x10042eb43b7812a 0xa0c3844cff8bc6 0xbd45ad4d018c36 0x30361518c0c96b7))) (q (q (w 0x343636280f30c21 0x1bba687c0f304b1 0x293c30a4d118a76 0x344e0c18444949f) (w 0x187268ac14d0741 0x306c4df4d178806 0x3f607f80fc9a33 0x3fe15f85bf1a01)) (q (w 0x346e0068c1b1871 0x3186003801118c1 0x1a3a68ecabd0b19 0x2b40774d1f931a) (w 0x34462a08d109a43 0x2ae2691c29318ed 0x301a692c4950546 0x3312693c22d03b6)))) (q (q (q (w 0x53c27a4cc58b3e 0x34a62a086e4829f 0x18f2695c95f0de1 0x5042e24d2d82ca) (w 0x24343704d2f8272 0x894295490d967e 0x147c2284b3f8b4a 0x3c009844288a3)) (q (w 0x1c2429c86e89a63 0x34d638a81189a67 0x34de33682250da1 0x2142653cca71a09) (w 0x442e34d058806 0x1bfa69cc00d000e 0x20be41786db0a2e 0x51a69dc2b10581))) (q (q (w 0x3e44b84d3d8206 0x1c00885b692e3 0x4e43084d3f801a 0x3c16c8b729a83) (w 0xcbc2b64b7385ba 0x31fe63f86a89a87 0x1a7227dc4fb0a65 0x2f2c34e4d458a7a)) (q (w 0x35263a3858c9a8f 0x18326a5c4ad12bd 0x6842664d4d8806 0x353e0c98c40899b) (w 0x145433b4d5182f6 0x314c33d4d538a32 0xa746074c539aa6 0x355e3aa858c9aab))))) (q (q (q (q (w 0x1a3434788bf0d25 0xa7414c8c18917f 0x2d342898a469ab3 0xe826adc23d0482) (w 0x20c1a04d5d93fe 0x165c3844083810e 0xa6459740878b42 0x5bc060821c9abf)) (q (w 0x5640ad81c89ac3 0x2b2e565868e9ac7 0x359600b8c51188d 0x16343c4cd110f11) (w 0x359e4c687089a23 0x35a629f853b0e19 0x35a434a85370d21 0x35a629c85d68a6f))) (q (q (w 0x178a6b5c5390dcd 0x32943714d699ad2 0x35b625485b6994b 0x324a4efc9df0cfd) (w 0x4fc3514d6f850e 0x15043484d718bfa 0x14fc3754d738a7a 0x17b26bacd730d12)) (q (w 0x1c1a6bbc5f70a82 0x17ea6bcc6790a26 0x17fa6bdc5eb0a3a 0x19926bec5f70a7a) (w 0x35726bfc6710a82 0x2e326aec0111832 0xbd437e4b8d8022 0x318e0068c629b03)))) (q (q (q (w 0x306c6c1cc411891 0x17d409e85d49b0b 0x179409e85c49b0f 0x4cc69c4c5f98be) (w 0xa746494d89987e 0x10cc2008be49b17 0x70c69f4be5886e 0x6f41c84d8d836e)) (q (w 0x5ec544877c9b1f 0x2a26118815902de 0x1e126c8c8510dd1 0x146c38147858462) (w 0x1a42eb4d938dc6 0x175c4778d958d8a 0x1842477cceb0dd2 0x180a6cbc5f30266))) (q (q (w 0x33fc09e85f70802 0x366e456842f1b33 0x1c1a6cec93912d5 0x186a6cfc6dd0a22) (w 0x9ca6d0c5fd0266 0x1ed44504da381f6 0x369e42886a29b4b 0x45c08e83b5015d)) (q (w 0xb1e0db82c69b53 0xfba6d5c9ff0fed 0xfbe6268b1308c2 0x2eda230c15b1aa9) (w 0x243c589c4b1091a 0x2214433446188c2 0x11862a28460910b 0x23326aac28718ed)))))) (q (q (q (q (q (w 0x25dc3814dad8042 0x150c1f749778dce 0x36be200885087df 0x2f9467f8cc30ddd) (w 0x27fc6214be58866 0xa6c1634cc38456 0xb2c14b8bda9b63 0x143c3494bdb9b62)) (q (w 0x8ac6214db38d1a 0x33c06b814c9887 0x19146ce8a469b6b 0x143428786fe9b3b) (w 0x36e628a870a9b6f 0x29ec5ba8c251155 0x8d44a68d18984b 0x36ee3208b8c929b))) (q (q (w 0x36e66db8db90e01 0x145437e4dbd8b1a 0x1b2c28a86ce9b7f 0x27fc00388ce9b83) (w 0x5740038c1c9b87 0xa745684c1d801a 0x1a142a086c495a3 0x371e498868e9b8b)) (q (w 0x37261e5830907e5 0x227e0f68299113d 0xa7424a850515a1 0x30a40a445058a8a) (w 0x310416d8a0b0462 0x355423a89f51266 0x151c0f182710092 0x306a4fac28b1816)))) (q (q (q (w 0x188c10c821d02de 0x370e1188dc29b97 0x24e26e6c50f0849 0x51c4bf4dcf8952) (w 0x5744ff80070022 0x2cc414d8dd1801a 0x37560ce81c89ba7 0x375e30f89af0c39)) (q (w 0x18026e9cdd30595 0x180c2fe85ff1b9e 0x376629b858c9b9f 0x53e254814f0981) (w 0x1df46e9817b1541 0x13b445044c19662 0x2636287898c9bb7 0xaa26eec02b1055))) (q (q (w 0xb3c48181bd1116 0x2b24450488b8596 0x6f469c4ac9937e 0x292e52586e89bbf) (w 0xa1c1634de18e0a 0xa141438dde858f 0x2f426efc2cb059e 0x6fc5644de398be)) (q (w 0x21a46f18b39059e 0x379e6598b989bcb 0x17b42e687450d1d 0xda430d4745816a) (w 0x366c21b4de98b8a 0x37944c88d9b915a 0x37b607c87c29bd7 0x37be37e851b0db9))))) (q (q (q (q (w 0x37a621b89811bd1 0x37a42f1841d0e11 0x225c0c7441d98be 0x36e438b8dd8912f) (w 0x379459c8ddb0e8a 0x358c5fb47459bd6 0x1c5c6de8ddb10ee 0x1d146f585371bca)) (q (w 0x182c569868e90ef 0x21dc05a86950b9a 0x271a3a2cde50e8a 0x49c09580f91226) (w 0x2adc06a87e910ef 0x21dc06889c695a7 0x6f40ae4877946e 0x32a443b82cf1672))) (q (q (w 0x36c64458bf79b62 0x1ac5734ddb8e8a 0x37960688a6695cf 0x16a45698a330619) (w 0x3794654862b016a 0x32a42db84a9156e 0x1d146f28743156e 0xaa2519cddb0a6e)) (q (w 0x2b7416781b717fe 0x181420389ae97ff 0x101e2d487930b8e 0x10cc0998dd70c41) (w 0x373e216831f1b9e 0x1a4c3058c090d11 0x373c05a86950d22 0xb2c16782770386)))) (q (q (q (w 0x1d146ed8a3317fe 0x171c14084068e8b 0x2eb2203c62b0f26 0x10946cb4a3393f6) (w 0x2a825d6c4331b42 0x2a843cc8dd302de 0xb8417283ed15ba 0x244c4e381db104e)) (q (w 0x10c51b8219043a 0x2ffe06081270256 0x2b4c17082e507d9 0x4ac0218913138e) (w 0x130455b80c1024e 0xb3c00e87988983 0x3045ff84c10596 0x28dc5fb8104803b))) (q (q (w 0x171c0e78cc68f33 0xe7410c862b0f26 0x49c095804301e2 0x2f343cc84c10a6e) (w 0x49c0958043003a 0x7621687450182 0x543c9813d17c5 0x2adc00e82330bce)) (q (w 0x36a414d800c8983 0x8ac07c8129007e 0x1d1655b82310466 0x220c11988691b35) (w 0x743a284c101a2 0xa6c56182cc8983 0x317c4c88be48e8b 0x130600e82330982))))))))) (q (q (q (q (q (q (q (q (w 0x13360dc84cd0599 0x1e66002882b1179 0x4ac45ec0430209 0xc4c01d4ac3824e) (w 0x18aa189c089011a 0x36246dd4be39966 0x10418981b70c8a 0x2f8c0358ca90252)) (q (w 0x28cc3a788690e2e 0x13046f287890f32 0x8c411a82330456 0x2d449c44c1803a) (w 0x16a4302862b0f26 0x1a444cf869297c7 0x1da4cfc0b50d2a 0xa6c4034be5808e))) (q (q (w 0x2fde07c8126900f 0x2ffe00e82331bc5 0x3672663cd6d17c5 0x33ac14d8b99016a) (w 0x4a401f80731b52 0x331e55b8cc701f2 0x2d42c684ad18c5 0x8ac55b88071732)) (q (w 0x13046dc85370462 0x2ffe5ff801d046a 0x3543cc8b750255 0x3444418d9a98c7) (w 0x8ac5ff841d198e 0x7411882350466 0x12b42214bff8982 0x379455b8ca917c6)))) (q (q (q (w 0x128c3cc8be29adb 0x684189882d00d6 0x70c6b6884d033e 0x8c411a82331506) (w 0x2ffc6f284c1003a 0x331e6f28cc697c7 0x4ac18f80711759 0x331c4cf85370196)) (q (w 0x8ac1188bff17c6 0x2434119842d0442 0x35b6260801d046a 0x6dc6c684a91b39) (w 0x1ac09480410626 0x267c6f28d6d080e 0x8c45ff8be3198e 0x8cc11a84c10456))) (q (q (w 0x1304631801d0442 0xe6200ec01d0462 0x60460044078962 0x267e0d18c028983) (w 0x2fb2101c203076d 0x152c64743b781aa 0x2c060618b0097c7 0x356a5f6c0c11879)) (q (w 0x6f46c64bff848a 0x2b462a28ad09803 0x2a4252fc00f14bd 0x152c4b34a918772) (w 0x10ae2158c9492cf 0x32da38ec4b50e39 0x333432b4c03896a 0x125e2a68496987b))))) (q (q (q (q (w 0x2712282c15b0a09 0x8bc2da49c585c6 0x301604c8c048b6b 0x2aa211c4af0845) (w 0x12d443340ab82b6 0x295e1708a5690cf 0x140a647c5110a51 0x1084135450388ba)) (q (w 0x1c66158871884d7 0x114264ac513167d 0x151458944518956 0x29162a58a449627) (w 0x21aa607c15b181d 0x151c617486b8a26 0x232e29e88ca985f 0x26f2641c0b51905))) (q (q (w 0xffc6b949bd895e 0x2e461588b9087ff 0x2d6a44dc2b71135 0xadc6624b5b8956) (w 0x331615882bc996f 0xf2443c2af110d 0x10844b7403d8286 0x25be287852a8287)) (q (w 0xbea663c2350ef9 0x15cc29142fb85d2 0x53e2c9814e8a47 0x3592210c42114c1) (w 0x4c52f4ccd8b16 0x2a8e1718aa294bf 0x155a104c0b50411 0x147c46545578b2e)))) (q (q (q (w 0x26f62d189bc9197 0x2d6a5c8c59f1721 0x15f425c4b5b8a36 0x2e4e05a8b928973) (w 0x1272443c59f110d 0x1614291449d8376 0x356e203801c8a47 0x1f3c0938bc50255)) (q (w 0x359623a8b56978b 0x2faa5f8c0d117e1 0xb2c16782f7050a 0x2fb409985c697d7) (w 0x4a40938af300d6 0x42417b4d6d9bca 0x1f6c093810318ba 0x262c5e88c5f0182))) (q (q (w 0x16a25e8c01d1ab6 0x4043f38781127e 0x10cc6b680f10206 0x3794216831f157a) (w 0x2f4600e898b17a2 0x271c6b6c10311f1 0x28dc614854b13b6 0x366e60a82ce9b1b)) (q (w 0x7225e8c01d17a2 0x2adc6d482cd0336 0x8ac11880fb0512 0x356c20e8d9d8466) (w 0x107600e8bd10466 0xc7c2198d6f1b11 0x8cc1158231085a 0x107620e801d17a2)))))) (q (q (q (q (q (w 0x3ec4f68211024d 0x2f4400e854d083a 0x2f466aa8c42883b 0x1c5c6adcdb91a39) (w 0x3545e2801c9b77 0x2f4410c4bc5883a 0x3545e2854b03c6 0x171200ec01d083a)) (q (w 0x1f5420ec5d70806 0x31025e2c4330e7a 0x2e5c2d44197832e 0x10b43f38c590f02) (w 0x360a5cbc10301e2 0x8ac4738bd193fe 0xa2c1658add0462 0xacc5cc4d83803a))) (q (q (w 0x2e343e9896b1a72 0x742308bc48567 0x254414889e978b 0x1eec0608127042a) (w 0x5bc0bc8c5f14da 0xa64167897d037a 0x6f45e2489f8596 0xaca536c01d12fa)) (q (w 0x29b45cc896b0a7e 0xb3c4be8d830a0a 0xace00e82cb0532 0x2e644b584a919a9) (w 0xacc44f8a6d9a7e 0x24346c182cb0532 0x29b2159c01d0a0a 0x141415982310456)))) (q (q (q (w 0x11844868d83003a 0x2f9a159cd83003a 0x2b2244fc2991ac6 0xb3c14c88a102de) (w 0x360c159823515ba 0x6f451042b3803a 0x2f161158c689443 0xb3c17b8d6118bd)) (q (w 0x27345594be792fa 0x317c14f82cd0392 0x33845f382310466 0xacc5e48991115a) (w 0x15045c64be7803a 0x28845cc80b50b1a 0x1d3c4fa8be71b16 0x2f1415989410946))) (q (q (w 0x249c1674be7803a 0xacc5f382351896 0x370c6e542b3803a 0x2efc5b54be791ce) (w 0x27ec5294bbf85fe 0x1f3c16582cd033a 0x294e5e2828b185e 0x318c5ba82310739)) (q (w 0x294c631c0d50256 0x2f9a529c0d50256 0x209a5f3cbc501aa 0x4ac021839d1226) (w 0xb32634c0d5024e 0x137c14f85691baa 0x29f4011821f020a 0x4ac02189fb104e))))) (q (q (q (q (w 0x31a411880d5024e 0x2f9c6b0c7990a86 0x2f24634823114a6 0x741598c69046a) (w 0x294e1108c8e8567 0x2f9e2e685410bad 0x13926c1c0690855 0x252c37b4dc385b6)) (q (w 0x1bd437c84f30de6 0x372e15986f10dee 0xa26e7cca90c75 0x121c62d8dd38456) (w 0x219430b4dd78f0a 0x66462d8b390dca 0x1be427982cb059e 0xacc6eb868b0f0a))) (q (q (w 0x1be42798dcb14a6 0xacc37b86d70dea 0x2d445f28c2694a7 0x97412f80d10252) (w 0x1b242508217043a 0xb3c17b828702de 0x24e210bcbeb0596 0x291c5c68405150a)) (q (w 0x128613b82871a72 0x2d446138bd5064d 0x7240c98dd50a9a 0x1b2438b84a1059a) (w 0x85c6ce822b0462 0x2a165fd852a8943 0x14aa5f2c70f0e12 0x128438587050fc6)))) (q (q (q (w 0x243410b822117ca 0x12864f583f0842f 0x128210bca75042d 0x2fd23f1c6c9071a) (w 0x85c16782f71ac6 0x2fae659868e97cb 0x4a26ceccb30d29 0xd2c3cc8dcb820a)) (q (w 0x64c6ebc47d064a 0x375a6edc4b50392 0x376c166884d032a 0x12841c68323096a) (w 0x8c453a86c906c2 0x11ec25a83268647 0x3444414dd7984e 0xb6419381531bb7))) (q (q (w 0x3e46eb858f08fa 0x37540cd81931b52 0x19126f1c2cd0392 0x2e6452380b51272) (w 0xc8c55b8de30536 0x85c5298a750d92 0x8ac1188717121e 0x32cc348432397ca)) (q (w 0x243438b832314eb 0x1a4a10bc2170a6e 0xc8e41d8707166a 0x32fc41dcc090c25) (w 0x2cd637186e10daa 0x2e325f2c4a90351 0x25ac3228a471812 0xa241428ddf1813))))))) (q (q (q (q (q (q (w 0xb1e16382cb04ee 0x305c5238c8f0fa5 0x377e110822b182f 0x85c6b78a21058e) (w 0x4ac03f82ce858f 0x1fe06082331026 0x379441587b51591 0x85c16582c71442)) (q (w 0x1a24202860a9bc7 0x217c3494de99966 0x379a42fc6ed1846 0x12a4611c537121a) (w 0x379e1668c931802 0x14dc48683231b39 0xc8e1638de30442 0x34fc038819f0625))) (q (q (w 0x29d26cec4a919d6 0x379c1628d9d0646 0xb1c29b8de30456 0x85c6f28a2100fe) (w 0x302469c4217921a 0xb2c13b8289050a 0x1fc01c42c79bbe 0x295c409812b0032)) (q (w 0xb1a03fc7850182 0x305a163c785090e 0xb34110822b0372 0xc8e10b87850596) (w 0x128417d800d0885 0x12bc2568c4506ee 0x2e6455b80b514c2 0x5745238b8d0552)))) (q (q (q (w 0xb3c0cc807f0f0a 0x30266f489ae94eb 0x1bbc60bc0b514c1 0x1c3a604cc090d2a) (w 0x302242fc61f10be 0x4aa6cec85f04ee 0x378e0688ddf9226 0x1b1445788650c21)) (q (w 0x1b4436988658d0a 0x14dc4868d9d095e 0x1b8441d86d49b3b 0x12841bb8d9d0dc6) (w 0x1fc53a8b3906c2 0x85c163832304ee 0x1b64367483b94a6 0x2ce41b084a106ee))) (q (q (w 0x66441d869112d6 0x1fc3c2890d059e 0x294c10b82c70a6e 0x302442f46d98646) (w 0x14dc4868c23100e 0x2194368483b84ee 0xd8425083770ff6 0x20cc25047fb896e)) (q (w 0x1fec4038c4506ee 0x2cd441d84a3095e 0x256c36747fb84ee 0x201c1b084a106ee) (w 0x1fec348896b016a 0x1e14486822b058a 0x85c163853700fe 0x85e36c832314a6))))) (q (q (q (q (w 0x291a163c40b19b1 0x2342191c287050a 0x2a246e846d987c2 0x331a3fdc199050a) (w 0x2f6a419c15902f6 0xaa445080070022 0x217e0f989be9077 0x1fec0cc82f71076)) (q (w 0x8d4167883315ba 0x140c299483b842e 0x140e11a81f30402 0x1fec419883b1592) (w 0x85c11a8add059e 0x2f145fa82ce842f 0x20ee10b82cb0516 0x29b2432cd750b19))) (q (q (w 0xb2c145829d1076 0x20ee4868217178a 0x12540cb8c1b1891 0x305c5c6495b985e) (w 0x294e523896b1732 0x294a536c89919c5 0x20ec118895b0a0a 0x2e62529c217178a)) (q (w 0xa2c14e896b19aa 0x20ec118871714a6 0x20ee4868217178a 0xe546c286751731) (w 0xff42088b8d1a72 0x25ac1598c5b14da 0x24365e287851012 0x2434230c28b08c1)))) (q (q (q (w 0x20ec40487850fa6 0x307241dc217178a 0xa2c14e88a102de 0x20ec11a8add059e) (w 0x310a10bc217178a 0x78c2a58c0b0326 0x34fc4068b989077 0x1a12486c22b0c8a)) (q (w 0x2644529c68d1826 0x2d4349868f0b9a 0x1a3c52985cc94db 0xd9c2154a538d26) (w 0x2fec50486d294eb 0x163429d8a898bc6 0x29b44c88a531ace 0x20ec0d6890d036e))) (q (q (w 0x85c47f82cd0596 0x21a410b8ccb0e9e 0x1d3c40648ff842e 0x28845298a89121b) (w 0x23fc1628c151322 0x2d46b381ad042e 0x30540d68a2114a6 0x1d3c4c888ff058a)) (q (w 0x36c417b4a6d842e 0x85c1628c1514da 0xa1c6214a6d91fe 0x1a32544c1e30a96) (w 0x1da63a786930ed2 0x2a12459c8b312b1 0x1c3a486c74f121a 0x8843b4890d101a)))))) (q (q (q (q (q (w 0x23fc53682cf1512 0x1a3a3b4c2170e9e 0x1d3c3b48709196a 0x85c53682cf1512) (w 0x21a410b8ccb11fe 0x3cc3734769842e 0x304c36248ff8c32 0x150437686e90dce)) (q (w 0x25042518cb317ce 0xb3c0d68a530e9e 0x26444fa82311442 0x24363b482171282) (w 0x6b45cc81b714a5 0x1b5464786ec92b3 0x2b442788abf0a82 0x3572529c0b50392))) (q (q (w 0x8844ac8a53036e 0x2f142a182cb059a 0x25044c889f50946 0x25664868769042e) (w 0x158405387390901 0x31044ff83ab09ce 0x256414e8d5918b6 0x85c2a182b3121a)) (q (w 0x25042588769178a 0x1b3210bc2170ed2 0xeae38986fd0956 0x297433145618b1a) (w 0x1c4e32f865d0cc2 0x28aa39cc4f30c05 0x1da66238285050e 0x243632f8b9d0321)))) (q (q (q (w 0x256637884ab0d8d 0x26c2389c2170e25 0x311a3b4c7850ed2 0x85c3898769090e) (w 0xb2c41d82cc8e27 0x20ec5448d9a9077 0x1c4e3898217188e 0x1c4a41dc52b0d25)) (q (w 0x1f3c51649b198d2 0x2d4438980d50256 0x35546218d8c9457 0x28ae51581e30a96) (w 0x294e16b82e5120d 0x1b9a3e8c4050fa1 0x1ba252ec619172a 0x1f4630d82810fa2))) (q (q (w 0x222c48188f70551 0x13cc45f488b8596 0x28ac6dc82210d22 0x22fe6dc880d1362) (w 0x28ac29b8db917d6 0x1bfc52e868c91ef 0x30843e8868e94bb 0x23dc52e84a50e0a)) (q (w 0x12940a247d19456 0x1c2438186950e1a 0x1f4651587d111ef 0x1a3452ec7890e61) (w 0x2a1639886f094db 0x28c433a4a898a76 0x1d743734a3184b2 0x1d7630c82810a76))))) (q (q (q (q (w 0x1d7420284f11461 0x186414088ff0dce 0x29b429d880d0a1e 0x15244d880251996) (w 0xa0651587d10e26 0x1d7637e898d0d1d 0x26c40128ccb0502 0xa0651587d10e26)) (q (w 0xa043848a5d0e05 0x28ac38989b1004a 0x1f4638b88be8503 0x1f4434780b513c5) (w 0x23dc51585371b72 0x143c40647d19456 0x1bcc544868a917f 0x2bc5c788e091ef))) (q (q (w 0xb340cd82c7156e 0x22fc63282c78536 0x8ac2a489db14da 0x1c4c01282310466) (w 0x31a401288f70eba 0xacc3898ccb0502 0x1d7651587d1188e 0x19140de8a090bc5)) (q (w 0xb3c4818297035a 0x6b450448f78596 0xa6c50d82cd0bc6 0x1b4c47b82311986) (w 0x26443ae870917f6 0xa0614087d10a92 0x1c1c38084a51b79 0x28ac349853b016a)))) (q (q (q (w 0x2b0a3aec2810e1e 0x222c11880d50f32 0x1e66515875d0e26 0x8cc11882c71985) (w 0x1bdc3cc8c690456 0x1d742a48c470566 0x1c4c51582810d7e 0xb1e1bf83288503)) (q (w 0xca633182b30df1 0x318a3aec22b1671 0xa0443487131456 0xb2c118895a8503) (w 0x1c4e140828b1ba6 0x1c4c3ccc9f512a9 0x318c10b47138502 0x1b9a3e8c713188e))) (q (q (w 0x85a445c68d0a82 0x23de3898c4718d2 0x1f4447b82311ac1 0x1c4c1408c47042e) (w 0x1a3c252868c842f 0x1a2c29f86f48e27 0x23de29f868e8fa3 0xa024adc4030dd9)) (q (w 0x30d210bc2171792 0x94634498d83c2 0xb8416d8a529363 0x1c8e0a4872293c7) (w 0x372241dc4551075 0x79406784e9075e 0xd8c21549f5873e 0x294e54286f29457)))))))) (q (q (q (q (q (q (q (w 0x2a0252ec74f1a39 0x16dc2f38a6d8452 0x1f542e74a858f2a 0x2f02544c2b10d46) (w 0x10b4544864b0452 0x26043064a899182 0x207448649818d52 0x2a2465489810562)) (q (w 0x1ac2e7490d885a 0x243409e813f0252 0x243667c88c10206 0x29720b9c1731055) (w 0x260610b890d0e2e 0x260252ec13d0b9d 0x1d1c6ec49819062 0x32c5574b358e2e))) (q (q (w 0x356c41b8217121a 0x85c38b8b351302 0x4fc2f649818e9e 0x20dc4664b358d02) (w 0x35b467c8a370196 0x2e564c08217106f 0x2e760f1872d1199 0x12f25e0cd6d1509)) (q (w 0x282c04b893308ea 0x6445ce8bc117b7 0x260410b8955172a 0x17b41148732972b) (w 0x2d4340868f0d1a 0x1c5c6884733842e 0x1d3c5ca8bc18e66 0x2fb409f8794972b)))) (q (q (q (w 0x2fae5ce80cb1ada 0x2d4665874f1a21 0x2e544c08beb166a 0x7844864981842e) (w 0xede4c08217076e 0x784486c0cf119d 0xede1db8dba972b 0xedc0f180d5119d)) (q (w 0x9ec50943b79302 0x2f061db8bc09303 0x1c0c35089810bf5 0x85c5e08db30a1e) (w 0x33e21dbc3b70e66 0x3041488bc71062 0x20c610b83b70e67 0x260635182b10cb9))) (q (q (w 0x9c2418c8311b75 0x32452448a7914e 0x20c40608b9c8193 0x22fc34043b7876e) (w 0x1c0a418c6a10d52 0x16346d9850f0d5e 0x110a357c2171062 0x18642ed88e31952)) (q (w 0x1abc09c814112be 0x1e2462382171062 0x85c1db87470e2e 0x143c38b8d1e8d5f) (w 0x1d1c35787090dfa 0x1a6a1dbc3b7042e 0x1abe05980d50286 0x1cb60f0872d155d))))) (q (q (q (q (w 0x20c6096806b19f2 0x2a2441886af0d39 0x1abe10b8ba50d4a 0x4a42e7806b19f1) (w 0x2e94357813d11c6 0x2e945fe82171182 0x257446046af842e 0x196c22a82170b0a)) (q (w 0x85c39986af0562 0x346a357c217106e 0x1cce2a382730526 0x1d1a418c1430d39) (w 0x85c4c082170d5e 0x1a6c41886a48d5f 0x32c06a879511f2 0x1a82418c0b3174a))) (q (q (w 0x2e743528d450e62 0x1c409648319062 0x1ccc0c48d1a906f 0x1abc10b88308e67) (w 0x1f5411485c29063 0x50c2fb48bf9502 0x2a0411485f50bfe 0x50e05980d511f2)) (q (w 0x50c096806b117d 0x50e41886af0322 0x229a4aeca6d0bf5 0x85c0a18a8503c2) (w 0x20c40d883b70a8e 0x17fa0a1c6af0322 0x2e7453685f70842 0x50c0818a85012e)))) (q (q (q (w 0x1abc0c88717042e 0xa5464d41439062 0x4fc2f285f10843 0xedc2a381430272) (w 0x1cc67041439062 0x229e68982749063 0x9cc13881e10291 0x2a265fe8142950b)) (q (w 0x14f45cb4bc18206 0x1f9c07d88270b52 0x2f040608b9d0202 0x1b120a1c1431512) (w 0x171a544c6cf0a7a 0x40c5cbc10101f6 0x2fae5e586e89783 0x35436e88f90e0a))) (q (q (w 0x143c5254bf58166 0x1abc5fa8b9d0e0a 0x292e0a186fd0e2e 0x2ec5facb9d1bc1) (w 0x2a1413b8a130bfa 0x1c5c52585b70026 0x1a8c1db85470d5e 0x50c37e850f042e)) (q (w 0x16dc04b8bf49427 0x1abc38b8a130206 0x50e0a186fd0a1e 0x219c34c84d91329) (w 0x2cc3ea85cf00d6 0x257a509c0d501ea 0x292e54082291aee 0x1b9c5fac9690c31)))))) (q (q (q (q (q (w 0x284c45f8ca91496 0x1c5c10b80d50e9e 0x22fe0a186af0322 0x1a0428787290d39) (w 0x22fa604c6a11427 0x1c5c60448bf8182 0x257452581909813 0xc9446c495d8322)) (q (w 0xd8c6e2806d80da 0x25245f384f506be 0x115428781b10faa 0x22fe45f81269827) (w 0x4fc5fe86310b85 0x17ba60bcc090282 0x2ff43188c2194ba 0x85c60b88be9847))) (q (q (w 0x284a45fc1430d5e 0x1abc10b86a1042e 0x18e2509c1430e2e 0x3ba60bc62b0a82) (w 0x15045274c358152 0x86c0b98c3512e6 0x35dc60b81e50176 0x2a0411082291aea)) (q (w 0x6444af80bb8362 0x27d40f280a282e7 0x1d2c6db80cf0a86 0x1b9c346842d0e52) (w 0x5cc22186e717ea 0x22fc0a18717076e 0x179a051c6af1426 0x4fc579817397fa)))) (q (q (q (w 0x28e45f8a130146 0x17ba10dc5410d39 0x4ac30680c10266 0x20a394c04301f2) (w 0x71c53b82ed033a 0xd5c17c808d0116 0xd7c1b1872b0d96 0x16343a5843707a2)) (q (w 0x1b9c4b4861912ba 0x10c020804b001e 0x85c0518c0912be 0x50c1db86af0e2e) (w 0x20c609888a8107 0x50c60481910e2e 0x110a041c2170d5e 0x28c38b895f0e76))) (q (q (w 0x6420e3c0830d5e 0x302404181c70176 0x20e10b86af0286 0x2ee07c80c10bc9) (w 0x4fc09c81c78256 0x50c604808306af 0x28c02182170d5e 0x110c07b8618876f)) (q (w 0x20c1db81390e62 0x1abc0a180a31812 0x10c0e343b7842e 0x22fe4718c16838f) (w 0x4e409f83b7038e 0x85c0518c090106 0x257a041c1430d5e 0x1a3c35787171262))))) (q (q (q (q (w 0x20e04186fd0286 0x2aba051c39b09d1 0x3242f34143819e 0x10dc25d82c28193) (w 0x55406d8250838f 0x278c06489c702a2 0x86c34040c98772 0xede29f86848437)) (q (w 0x163225dcd4d0d39 0x4fc0b941c7838e 0xa5454241738f2a 0x218407746af8a8e) (w 0x129447c8dbc90c3 0x24c638382b10e02 0x19824aec2b10e5d 0x2e5455f49319262))) (q (q (w 0x1c0425289310c0a 0x24c638386610562 0x1c1c4aec95d0cc1 0x2e4a4b4c2170d4e) (w 0x25ce34986610362 0x1b4461984470351 0x1d6c2f0806500e6 0x6c415884a51952)) (q (w 0x25a43a782170d4e 0x25cc30f87010cc2 0x1c1c10b86a71262 0x257435349318106) (w 0x33c5be495d842e 0x18144ae874f1b72 0x20c38087071262 0x1a4c47c870a9263)))) (q (q (q (w 0x257637685410a7a 0x1c3c3578afd0c3d 0x1bb42a085390d26 0x20c353895d0d7e) (w 0x1bb2498c931042e 0x24c24aec6930a82 0x25cc30f49698206 0x24c410b86a701f2)) (q (w 0x25a604189690e0e 0x20c4b4873b0c09 0x150c3b049319262 0x18123b0c4ef09d6) (w 0x187c2f08ab71952 0x1a9c49881390282 0x1b3a041c2170106 0x134480493185ea))) (q (q (w 0x24065ca80c8809b 0x1d1a4b4c4070105 0x24c437f4973842e 0x2212498cbcb0782) (w 0x12bc36589770a8a 0x311c487858d095a 0x2bc45b548858962 0x221406a88aa92ef)) (q (w 0x25a44b98db90016 0x284417648858106 0x148e13d852292e7 0x31f434649e38802) (w 0x85c3a38c471b66 0x311c63e870293eb 0x19044b482170e8e 0x25ca508c0831792))))))) (q (q (q (q (q (q (w 0x136c54c89070eda 0x186427e8ab31626 0x10b41fe8403163a 0x278c38184330962) (w 0x28443a5850f0d42 0x3c4b4821713ea 0x303a26dc083110a 0x15145898889032a)) (q (w 0x1bfc0d287028e97 0x352425686a10d1a 0x243c6dc874b188e 0x696041821712d2) (w 0x352425686410e05 0x2d5a3b6cbc9188e 0x5240aa814b1112 0x1db2442c549029a))) (q (q (w 0x25a404182170e9e 0x2dcc44281e5121a 0x25a404181a50a92 0x352c37341a589b6) (w 0x6946238689016a 0x2f243c441a592d2 0x2c4a3b6c08309b7 0x1db2442c889032a)) (q (w 0x69604181a5080e 0x1db634684ab0d09 0x1c0a26cc4d90d31 0x36cc28786a10a46) (w 0xd2e1a583268a47 0x241e0a0813f0b85 0x5cc61180c10c62 0x69410b8af3024e)))) (q (q (q (w 0x40c09c8b9682e7 0xd5c394490d974a 0xdec03643578086 0x32448a844280db) (w 0x238c3a38c47117e 0x10b410b890d06ae 0x173a064c1a502e6 0x5ce697860d026e)) (q (w 0x69615f873704b1 0xc3f988251105 0x1ca610383d506af 0x26b239bca451851) (w 0x2410384b5039a 0x22fe22a8726904b 0x245600488e1040d 0x8c53e84e1043d))) (q (q (w 0xd5c06b812b191a 0xd5c06b812a89c3 0x278e0028b1092d3 0x209617583211049) (w 0x1b322d5c2e70b55 0x17124fac6e90852 0xa9c09d8131171e 0x23b42d580af1502)) (q (w 0xf5c16a81db11ae 0x29f411088cd043e 0x18944b489130046 0xb9c0048005040e) (w 0x5a46f2872905d6 0x245441289f509c2 0x4aa16ac35701ae 0xd5c06b82d513c6))))) (q (q (q (q (w 0x138621485d685ab 0x14a445784291711 0xb5643482d48a53 0x35c16a89e312d1) (w 0x13f405142d586ae 0xd5e06a886c8147 0xdac0e6839b118d 0xe7c4fc8a488e53)) (q (w 0xd5c125886d16d6 0xd521abc99105aa 0x942412c2d705b2 0x52c4e3821f0182) (w 0x51e0aa8151028e 0x238a128c07310cd 0x94416a878105aa 0x238c41348678496))) (q (q (w 0x249443380d505aa 0x25da413c86701aa 0x1fcc06a8b6b1416 0xb5616a8357104e) (w 0xd5e34284290d11 0x209e37784290da5 0x174a433c0731499 0x10ec10344e189c2)) (q (w 0x1844214861490db 0x238419b8a7e8853 0xb6446248af87aa 0xb5c24788e0918b) (w 0xf4c462862d11aa 0x1afc17648c7896a 0x235248ac3d507a6 0x4c2d349698676)))) (q (q (q (w 0x251a508c009001e 0x284e2fe8d010262 0x299a522c1350b85 0x21bc3054a4981a6) (w 0x20f2437c6210bca 0x1f92526c58b0262 0x15242944a4f85aa 0x89c2c18577191a)) (q (w 0x1e841eb891d01be 0x21b452782071422 0x103c526842894cf 0x209c533816911c2) (w 0x37c1138a110f42 0x293c10383d7123a 0x1712413c7f310da 0x1bf22e2c1310276))) (q (q (w 0x1792436c6791a5a 0x4ec2fe4a45948a 0x1eac3304a4d8bba 0x209a527c6010bc2) (w 0x29b45094a679322 0x17142c5886f136e 0x2c2419d89691186 0x81c3a884b5123a)) (q (w 0x299c48788270f5e 0x238421d82d5160a 0xd6403887af079a 0xf5c41384b5118a) (w 0xb545828a4f040e 0x23141ac807107ae 0x162e41384b5040e 0x225c0ad824f0f35)))))) (q (q (q (q (w 0x10ec584833b08fa 0x243c2c5816916a2 0xb5446288e10ea2 0x299c41384b50f5e) (w 0x162e10383cd07ae 0x1e02391c1530e45 0x21be1ac89ad00e6 0x247c48c87bd0ed5)) (q (w 0x2b8443784b3005a 0x81c250843b0fb6 0x1b8416a8001104e 0x10ea016c58b0496) (w 0x1ac401687910f42 0xb62c5824b040e 0xb2250c0bf1105 0x1fcc016c20707a6))) (q (q (w 0x1dae5a880008b17 0x162c12582d5005a 0x162e0a68722805b 0x22c047819b00c5) (w 0x1e46436865c8e47 0x1daa3dec13b0029 0xf543f982d50496 0x169a016c207005a)) (q (w 0x169e3f980cd01a6 0x343a38fc13b0e3d 0x40c2db476b84ee 0x93c42648278202) (w 0xbb2127c2cf059a 0x4c5b3484d8d72 0x81a436c2dd05b6 0x1382437c02d0872)))) (q (q (w 0x81c1e683970e3e 0x341c0b48a11005a 0x81c4e789f50fe6 0x14a406f8a110fe6) (w 0x160c2bb80df044e 0xb543f288d710de 0x37e10387f307aa 0x3312294c1030c61)) (q (w 0x1ebc470458384ee 0xb410380df06d6 0x1c7e16a824b0002 0x37a3d7c0750259) (w 0x81a06fc71f16a2 0x37c38fc7f307ae 0x81c1eb80de918b 0x1233))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,12550848575),(14,76169447903163196956721199),(18,14429921343),(20,106115422945461),(22,1704031),(23,869296994879168658),(30,2028404386284037923462673126735878),(38,1071971074416402571),(39,1126006572088516762),(40,9335174031210079281335),(48,66498447197157976588845200),(54,132505043869835),(63,1085491218207924377),(65,74962256077494797095149662),(67,138554572284001),(81,9335178534808968667314),(82,1135043461982617789),(83,136355885326525),(85,869294244422115472),(90,516155),(93,6752206471942394576920),(98,100616656593031),(100,74960152927990713460465758),(110,9150454358654328406168),(111,16912679007),(115,7674534668429021003916),(122,117660630597718),(126,7896048723000072126550),(127,5111761478491907553588130760482848),(132,828755250638954631),(136,75264524673638461812965552),(141,517946396499173414),(161,968376736504135827),(162,4722884457306845331515),(163,74960559017599351705911430),(164,873792345753075846),(165,873796743799586950),(166,124804368777350),(167,20771641885501191638727450233615540258),(168,873791246241448070),(169,873793445264703622),(170,873797843311214726),(174,107214464712872),(176,76473745672688416541237442),(177,9335016377732847435862),(180,12885680192),(181,102816753819802),(185,864776900026572833),(186,136355079839911),(199,102266125508746),(200,6308741166),(203,130304208887976),(210,30409133081970023036149760904057323546),(211,4058549434985549742094),(213,5276264235127957438502),(227,21270122678718304475098217082436124704),(229,131954281685136),(230,1013426478418354370),(232,74962256122560483807133840),(233,9335178504020361101482),(244,837769598330101906),(245,1089971177462849682),(246,1089973376486105234),(251,76171514204273408931684519),(257,134700644655253),(259,1835103),(260,517946396499173398),(263,1139548161054744764),(267,1116998822741934174),(269,105565599522880),(293,778327),(295,623996740321928747607938793624),(296,14362992779),(298,132506252443793),(299,5132066197312469211528637899882534),(300,549472143847866394),(301,549472143847800858),(306,6789199049178161004692),(308,56826413423925238221193367),(309,4612194978517701885969),(318,9335178534809304211644),(319,9335016377732511219740),(320,9298276011972355948638),(328,12416393279),(342,132506990543024),(345,7121267441558950232111),(346,8265069165717538734161),(349,1126030762283770029),(355,1013428127685329041),(360,6715263404610951700495),(361,41543303934557652608089443189505097754),(362,1499231),(367,4722875449008146145360),(376,11208409223),(377,4353868498392762998809),(379,1080970025790406800),(381,1013423729102307463),(382,8265109719003764891705),(383,968389382431228047),(384,71938982410396519087276226),(385,105565330817087),(386,138553297805468),(387,1085498367919333575),(390,963872585375948886),(392,1085498367919333552),(393,53198934853679317580349574),(398,12013748371),(399,138553498763357),(401,9150454359204419666040),(403,113263389532298),(404,76170591646362001873010782),(405,62128917176352),(421,941364485930737802),(423,3505174140419878133785),(427,113262180687930),(432,138553566240924),(440,1139547611231699126),(441,1121520016300826818),(442,954878033860771985),(456,136902151110825),(457,1099011912359174291),(459,1013426478418247825),(460,1949883),(462,12349530259),(464,9224466535823403532434),(465,133055135768722),(469,16107815023),(475,927843786075037774),(477,8892402623948336414896),(503,5132066197314019215469570044534936),(506,4501419935184466886730),(509,1121530463943147702),(511,73146948769602194700722267),(515,1974459),(525,138553499295900),(526,702640713217318928),(528,1139548157698859165),(529,3800466176182080364561),(530,4501537040870077489214),(531,63228026216518),(532,113260167421980),(533,463918595744325646),(536,7600896313670597615674),(543,6936818046562083356826),(544,16242204871),(545,80273610948710),(546,4058576456583313965070),(549,76473782525626574523875516),(550,8596714223584733315110),(551,4058752127206894788655),(552,3800470679781707800623),(555,819741454247182390),(556,837769594638655542),(559,8892380098803105546409),(560,9335169527061702779069),(563,1135039062526664750),(571,130857723052202),(579,132504104689837),(580,38688024583651682276286481),(581,8154037403460842537039),(587,1071969424813547693),(590,75264524673627466696597649),(592,13892788359),(604,37783396492999086425514076),(605,864776896872423488),(606,1094477526070542490),(607,4464621031976145002543),(608,128103306305670),(610,9187582063123187466448),(611,1121530463741477031),(614,1085498367650832557),(616,1085484072456175761),(619,139104395854000),(620,963883582840430656),(621,16174760059),(624,113259362115600),(625,1121529912039489715),(630,76171514204273408931692711),(634,4722875446807511826479),(637,1121529913448792245),(641,9187564022333110149301),(642,1139547061408506029),(644,138554908754100),(657,623996740285035225921589313568),(660,12550545547),(667,138554706968699),(680,309520677302424753542518931503),(681,16443531443),(683,563013731606028348),(685,1139547610023583938),(687,596759038582105025218346549442),(688,72543149811963949249970238),(703,14429569159),(705,6973445756352400326703),(707,1139528365952344150),(709,623997346519066691626903617670),(723,113259832229983),(724,1089951383434608754),(725,9335151513211875467458),(726,1126030763894612138),(727,10336018579),(728,1085491219483205826),(729,33249260347934903160397866),(730,1121523862846480534),(731,1080944184179867760),(732,8892402627797768069296),(733,7896075755594160406614),(734,9335147008512400974026),(735,38689795484596856347287584),(736,842258352066740240),(738,702640711069343769),(739,702641815480746012),(755,684627416971264024),(770,1116972981198831736),(785,1139516821147680944),(786,133605763907630),(788,6899902018972895789110),(789,837749804301860922),(790,1085491219147604166),(791,562985691509096496),(792,10335953035),(793,927821796849270862),(794,8892402621749313159344),(795,7896048721899956518998),(796,80273610948698),(797,1008886590141939808),(798,544971292731129894),(799,9334921798841869369497),(800,68725987041312),(801,4243165518152532975642),(802,1135006073687965820),(806,101167351947411),(812,139104395952309),(826,3468402267056396263453),(853,8117436682278578323596),(855,626456299680560257235109888134),(868,136353804820632),(876,1085491220019953817),(904,105562780868657),(905,131953878491194),(906,14832771266),(907,1966191),(908,4722659247634904252433),(909,1117015860474355808),(910,113813211979918),(911,13825679455),(912,118211191783577),(913,62871669594184056575180936),(914,72542633271594241220935736),(915,508963937799643153),(916,73450545544810724404510870),(917,1080943082252017745),(918,842273745699758214),(919,38690127764709004070862910),(920,38690127778219802952974398),(921,9334894775043940892811),(922,137454927315139),(923,76171477315281164759916679),(924,9297843626821280489496),(925,100615717019782),(926,1080949679992873053),(927,8855139778499468304443),(928,10268819591),(929,132504104665233),(930,990898032504709268),(931,12886425663),(932,105565600006207),(933,9335169527061703049402),(934,118211392749703),(935,16644751479),(936,76473708765680674348269762),(937,136353804632183),(938,16644489335),(939,12482781247),(940,8965991420966902775942),(941,118209782169742),(942,106115154485405),(943,74962293209714411527602344),(944,9150679559528296947890),(945,34156212980577554080808998),(946,70424282919606135317520431),(947,36574359983911165934223398),(948,8892199938872943820846),(949,6973418749048488607773),(950,113262180819002),(951,1126032413161791658),(952,38690238206454625577926688),(953,139104396050640),(954,9335178533711000649930),(955,118207835914375),(956,14429659278),(957,14429667481),(958,9298280542513306992820),(959,84672663699510),(960,963850593868234838),(961,4722659249834732945440),(962,132504104657065),(963,9335043399328464011404),(964,16912957563),(965,1008911882130563130),(966,138553499058305),(967,123158188269658),(968,8855256877040736411698),(969,1134987379708313724),(970,864771402066083904),(971,837755852756664378),(972,1139544309341053111),(973,9298028310144627409052),(974,1121523863249158325),(975,1139534414675984537),(976,1139534415615557826),(977,1071986468854513851),(978,1139548159443738797),(979,851247403742150682),(980,657604169670803534),(981,3505174138770073788433),(982,6825826766117115576342),(983,113809789468807),(984,7084252354570109820987),(985,128107467563142),(986,103916131229862),(987,963875885588340800),(988,819735405792378934),(989,869295343665315976),(990,44131105699797613446176793),(991,9150593972441799458873),(992,1121496924475826326),(993,13892796555),(994,13893066891),(995,8301854572422441320502),(996,7121285487298574753916),(997,133055739748507),(998,9335178507319298637978),(999,14429937811),(1000,1089994267609227360),(1001,963869287847886934),(1002,508960090515308561),(1003,53332488495129),(1004,123707273191543),(1005,12550611091),(1006,16980492475),(1007,1126002723126460555),(1008,864771402401169472),(1009,614090803336724210853124178064),(1010,113261912252470),(1011,102814740168794),(1012,14430003350),(1013,105565330604095),(1014,12886392895),(1015,1117025761380720704),(1016,1089988770453708864),(1017,14362984543),(1018,2048111),(1019,1139547611231699122),(1020,136352327803005),(1021,76171513983568989845381297),(1022,136352327802993),(1023,68009899673635630839889984),(1024,138555109933185),(1025,136355549806721),(1026,136354475802753),(1027,132504104575133),(1028,139104395731117),(1029,1135039057694302232),(1030,4612217505313207337019),(1031,16107724911),(1032,954867036932235413),(1033,106115154256008),(1034,133047752777811),(1035,1134992872366907451),(1036,837770146475106442),(1037,837755299443515453),(1038,1134992872366907438),(1039,927847083804196911),(1040,113262583472192),(1041,80273610948654),(1042,130855844044995),(1043,1080966725309087856),(1044,121508115734677),(1045,11275657350),(1046,9150670558927856730280),(1047,16242098295),(1048,594254745462883534406259818528),(1049,76171514204247570341306537),(1050,9335174003719671251113),(1051,113809789468817),(1052,35666521691354353029660697),(1053,5030498134090319297822037444608056),(1054,4611978786491785805853),(1055,968374534997622918),(1056,517946946456313882),(1057,1116998273120780461),(1058,102265051635847),(1059,100061598310439),(1060,1139547611231690946),(1061,8855306453474639970448),(1062,1080980472493310064),(1063,6530642832140206948366),(1064,508960090381475872),(1065,1126002723596443802),(1066,35667554709024130031992854),(1067,9224444017824461439114),(1068,6530642832140206915598),(1069,1121502422503882887),(1070,55617118538808251510825103),(1071,851281496925184168),(1072,55616786497414924738887814),(1073,51685637364989677113843726),(1074,73146874852006115895132222),(1075,130855844044939),(1076,1990897),(1077,4464503913093844484121),(1078,1126033510593151158),(1079,1810527),(1080,5071206589102080577119488617930774),(1081,4888650045273050160951217225138208),(1082,1116998270905163831),(1083,8965991419317903925386),(1084,35667111987164711735386134),(1085,133053121708095),(1086,12282175630),(1087,1085484072456282306),(1088,33249260347934903093248014),(1089,13892763783),(1090,1139543212044034234),(1091,544971292731113504),(1092,139104396001450),(1093,12483256422),(1094,38688024583653332080656413),(1095,1135039056150757441),(1096,1139548160517415093),(1097,436884901674221593),(1098,5276264235128024588330),(1099,12483657899),(1100,136355885498548),(1101,463901001410535438),(1102,35666521691353802938302489),(1103,9335133471322756522128),(1104,8929061902373466046630),(1105,7121204400513036157064),(1106,132505044328583),(1107,5071065444290491403667022270554126),(1108,5608490317826732245016),(1109,8929061901821495361670),(1110,1080977169931051089),(1111,626473226671365895974666510530),(1112,8375353294700285845542),(1113,7674638260566769148044),(1114,9335178535359059861691),(1115,8892294512816187121750),(1116,1080943079768596527),(1117,9261233907786281304210),(1118,837755303000948879),(1119,4464621029225755320337),(1120,105563317329944),(1121,71939794148203304714830011),(1122,16913121375),(1123,9150670551779622125775),(1124,121509726716098),(1125,4280162589091381600311),(1126,1094477526070509718),(1127,100617260548230),(1128,1085491220020101314),(1129,1013428127551553686),(1130,9150670558927856992456),(1131,113259898986520),(1132,114363102478478),(1133,2072783),(1134,134703866249410),(1135,563003285842698272),(1136,123709488201922),(1137,12282126470),(1138,968389382498336903),(1139,9335169500120043937965),(1140,136904298823874),(1141,1013428127685796034),(1142,1116998273120706712),(1143,72543149884003947343372326),(1144,4340792216068984735397028978540558),(1145,1204366),(1146,12953493680),(1147,1080966173405634672),(1148,1094477526070411403),(1149,62871522186868501603516555),(1150,1139516821147566234),(1151,85768752554011),(1152,614085967264411781223930740870),(1153,12953518253),(1154,38689795687284129889910801),(1155,684626314707607585),(1156,15101296841),(1157,139105000063189),(1158,7084391982655930638369),(1159,1982691),(1160,35667111987164161644027926),(1161,101167351849095),(1162,1013428127887097976),(1163,76473782561663618685304988),(1164,16913195103),(1165,1139540462862344379),(1168,133602675793983),(1169,76473561164692741804105885),(1170,13892763787),(1171,9335174031211018780849),(1172,553978492321464352),(1173,67626475421728),(1174,118211594494102),(1175,1085495067438088337),(1176,73147612676719872588832790),(1177,1094498968359362743),(1178,12550643862),(1179,123709823754385),(1180,4612231017211601076286),(1181,37783433399996382519738430),(1182,4612217503663067455550),(1183,36876480672772091640733722),(1184,16980533486),(1185,436900847075991584),(1186,824256598411174023),(1187,4464404833902378024992),(1188,36876591438814822623879230),(1189,66528239034471),(1190,9187564022332975931560),(1191,9224444023323630477517),(1192,123708749922457),(1193,1126034609567867050),(1194,16309403835),(1195,1139544862452711644),(1196,123159127646304),(1197,1116958684795871261),(1198,136351925100664),(1199,38690127778218153685532734),(1200,9335178532060927746253),(1201,1071971074416623761),(1202,13892763793),(1203,1099011914909311159),(1205,1089970077414260850),(1206,1126033511599218739),(1207,576527279737069624),(1208,86321730297995),(1209,626472622171621142909299523778),(1210,1071974373018689738),(1211,8929192518855072825478),(1212,106115221495953),(1213,11879637126),(1214,139101174431901),(1215,1121502422369714342),(1216,131954281152575),(1217,13892796561),(1218,9335178535360469106861),(1219,103916399648918),(1220,4353697344013394558998),(1221,106115422945437),(1222,968376736571383955),(1223,1990894),(1224,1990863),(1225,2048207),(1226,531478088182710294),(1227,55919313100224310939861132),(1228,113809789468811),(1229,76473745663655377353769117),(1230,576529478290464848),(1231,130302598029450),(1232,16779157731),(1233,2048241),(1234,38690238445171796456726590),(1235,8965991420966903046278),(1236,4722803383716721205273),(1237,12482764855),(1239,563016481593065532),(1240,14429904959),(1241,128106058088617),(1242,4722911483302722854937),(1244,1117025214578426056),(1245,9298276040561604878514),(1246,4169450602749730758703),(1247,101167352135848),(1248,4722875442960161013839),(1249,4243165518152532975645),(1250,117661704511693),(1251,7158165463545855164550),(1252,131957033336999),(1253,4464404833902377828377),(1254,995365892903387216),(1255,1085491220020125890),(1256,1139547611231781084),(1257,9224471048769685340372),(1258,75567051298961997323190422),(1259,576522881220599840),(1260,38688024583653881836445721),(1261,1135044561695826115),(1262,9187564039927443767453),(1263,138550679920694),(1264,8301998720051681231042),(1265,1089989317391147143),(1266,118207633956927),(1267,1139544312227045589),(1268,436900847075991577),(1269,15101239504),(1270,1126006022265520285),(1271,1085498367919128681),(1272,9335174029557926109352),(1273,4722659247085215547417),(1274,131955220676703),(1275,139104396050608),(1276,1228939),(1277,968374534997680271),(1278,37783285812532993759649854),(1279,98968060395688),(1280,38690127728669760617431095),(1281,8892393620597372199057),(1282,8892402621749313249456),(1283,101167352135857),(1284,4722875446807444717585),(1285,14161469587),(1286,4612122903329330561056),(1287,990898033444233364),(1288,13826023519),(1290,13825204270),(1291,120956816359563),(1292,124806851911818),(1293,106114483200145),(1294,968387179649851526),(1295,1728663),(1296,106115154387089),(1297,8117522241875204046988),(1298,123708816728209),(1299,38690238206454624839532573),(1300,38690127778218153081290807),(1301,4169428084752130891790),(1302,8929192518855072825487),(1303,41377089679486866380473969869543620742),(1304,340322913303737522867591091067267773079578),(1305,118209782104209),(1306,436900847075991581),(1307,133603012305043),(1308,14429692051),(1309,12952510513),(1310,16779190479),(1311,1080981022584717456),(1312,38690090848697359412887599),(1313,7895909072372920229905),(1314,5756068777309939965976),(1315,1116991675178483832),(1316,14429593735),(1317,2074176216412538266677001488687824433955856416),(1318,8855121781696299016225),(1320,7121289991997713752188),(1321,594278923425796939736444289086),(1322,100615448510510),(1323,15101141145),(1324,9335178535359059812509),(1325,1139543762806620361),(1326,7084198295981418356761),(1327,13087727702),(1328,38690090857708407898202174),(1329,544997684231544857),(1330,1121502422705299632),(1332,1094477526137757864),(1333,1121520017038917777),(1334,4464621008332886638617),(1335,106115490046105),(1336,990878240020308108),(1337,66498742345067553988214924),(1338,4169428079254035374094),(1339,1139532215182966941),(1340,990894732896051340),(1341,8929061901822569136274),(1342,118211594018951),(1344,508942495779250208),(1345,132504104698001),(1346,619028659481759492425294889094),(1347,824258249557745814),(1348,133054732394574),(1349,1139544311555875029),(1350,1135012665723715616),(1351,38690127728674708889518135),(1352,968376736503939206),(1353,1089975025887764626),(1354,619043166554678859631886024850),(1355,75566792792319196128297106),(1356,16980517065),(1357,1139547610023477393),(1358,136903627735234),(1359,136902889455769),(1360,136902151110809),(1361,1085495068646342861),(1362,4612194960923368554543),(1363,139102986395821),(1364,1139547609687875765),(1365,75566792796825545340256426),(1366,86321730314382),(1367,842273746773524627),(1368,134706416558269),(1369,139102986281117),(1370,864788446711185552),(1371,12282208403),(1372,1139547611231781052),(1373,9335137996365679460546),(1374,16913416315),(1376,517970588104056911),(1377,102265051594898),(1378,9224466514930870706330),(1379,963875885588070463),(1380,8929061902373466046632),(1381,8855274904080005603375),(1382,2072687),(1383,1121528814004134022),(1384,139104597057709),(1385,118209849516189),(1386,9224218816399394660499),(1387,1121528813467607234),(1388,1008927826257715356),(1389,9334921798840996798588),(1390,136902151209143),(1391,136902151209113),(1392,14832722120),(1393,9334921798839721664636),(1394,139104395821250),(1395,13624287371),(1396,130855776862347),(1397,851282596369686674),(1398,1094477525197996179),(1399,7379494858986439647366),(1400,16242073746),(1402,1139547610023698626),(1403,1139547610023592130),(1404,9335178534809304006837),(1405,9335178534810377748661),(1407,38689795484596856615723040),(1408,118207634554904),(1409,563003286044024861),(1410,1116992773347090489),(1411,819708464736944157),(1412,1013431425616593053),(1413,4169256924873861890073),(1414,819754099772031030),(1415,100063007858742),(1417,1139543212044009644),(1418,131953610055734),(1419,12214722614),(1420,1139540462862303419),(1421,113261912383542),(1422,139104597450972),(1423,12550643854),(1424,14362927255),(1425,71939240691835698876580034),(1426,9224466514930870689962),(1427,8892199938323725557814),(1428,123709823770769),(1429,106114684625049),(1430,106114214731921),(1431,106115490029721),(1432,106115020071065),(1433,38689980154717171209429039),(1434,7084387477404552478753),(1435,8855364996965891448886),(1436,106115221594269),(1437,7674741834561635860620),(1438,7121294492848293650486),(1439,4464643547774855946295),(1440,8597119583838369095820),(1441,4169432588351288246319),(1442,7121262966551994310710),(1443,1013430876867518658),(1444,1126003273486385299),(1445,8892402629995650326701),(1446,869296444452053046),(1447,8264965602168368226400),(1448,1695931),(1449,6161707950666083065870),(1450,1103514961828012178),(1451,76171551124784806201032882),(1452,136355616522413),(1453,3837386685927263756335),(1454,1085473625619234989),(1455,9298023808193931870364),(1456,8265109701964690702432),(1457,33248374904215516744040465),(1458,873796744135131270),(1459,75566829861463123251609746),(1460,10537255051),(1461,968389382431228038),(1462,5050877131127770668281280947429518),(1463,118207634554970),(1464,38688024583653881232490513),(1465,137455128305850),(1466,8929061901821495361679),(1467,684600475714592801),(1468,76473708752162177274044570),(1469,34156212980577554080808974),(1471,100615448510550),(1472,963870386017198219),(1473,873799495061913738),(1474,1008906378531954727),(1475,84122774093914),(1477,84122170114138),(1478,98967590600794),(1479,1013422628717961364),(1480,4464404830053214715921),(1482,968376736503980166),(1484,837768498281513018),(1485,134703127920821),(1486,1094477526070378630),(1487,56826413423925238221193362),(1488,102814606057614),(1489,1008923971993468950),(1490,864793943195304000),(1491,84122774093878),(1492,38689205319407381053177873),(1493,864793942859759680),(1494,326705303029424657140298002605847610097726),(1495,1126002723596443818),(1496,626473226671194738295756398762),(1497,121510397894802),(1498,9335178532060927582381),(1499,9224444023323630190764),(1500,123159665287320),(1501,562985691509030944),(1502,1008891537675518010),(1503,7933045820879036186774),(1504,102814740168732),(1505,8966086007002491936902),(1506,139101174423733),(1507,12550586507),(1508,2072817),(1509,63228026216470),(1510,10268844167),(1511,118211191447687),(1512,9334921798841533825192),(1513,117659958689855),(1514,137451571470475),(1515,968389382431170695),(1516,544988887534665760),(1517,8966194082950402990227),(1518,9224444023323630354636),(1519,9150670557826466054312),(1520,7084252339176946802713),(1521,1099011913835569335),(1522,4169243410226689130510),(1523,102264246067216),(1524,4612231017210392829981),(1525,1080927140004421654),(1526,100615448510488),(1527,136902151168176),(1528,873798944500670602),(1529,1135020364117237831),(1531,10537320587),(1532,123709018431688),(1533,1135043453861634153),(1534,12282183833),(1535,869296444452053111),(1536,869293696008462448),(1537,1126032411886985386),(1538,103366643605651),(1539,968375087236792473),(1541,1094478076094898346),(1542,9335178533709792256157),(1543,76473782579687914745594029),(1544,1013431426623226013),(1546,1094477526137757873),(1547,837749804301860987),(1548,124806650757288),(1549,842273747646120104),(1550,98967590600871),(1551,810742502202335366),(1552,7084234350619175419937),(1554,599234917775169005539973841042),(1555,1126032963588931754),(1556,1094477526137757831),(1557,6899911046515666509959),(1558,1139544861982556347),(1559,76473708765686720051503284),(1560,995413729243398294),(1563,1121521114201645228),(1564,1139513522210095258),(1565,100065759191064),(1566,1139541012885921888),(1567,810742502202212376),(1568,98967590625448),(1570,927840490828922958),(1571,12483018798),(1572,1139516821147631786),(1573,139104932995265),(1574,1139547611231748280),(1575,35666521677843004056191001),(1576,102266795712559),(1577,16241836151),(1578,1139544861982597307),(1579,36876702141797263219605566),(1580,8264843986837359870045),(1581,1008905284121591904),(1582,47153494062834282639663137),(1583,702645114417979425),(1584,810742502202146832),(1586,98967590600806),(1587,72542264228620327451017248),(1588,14429913271),(1589,1116992771199459367),(1590,62264402626140304176562223),(1591,38689795484596856615796783),(1592,1139544311555645621),(1593,8264974609920868843616),(1594,6309281903255759478822),(1595,1094478076094898349),(1596,299617156619161784526542594073),(1597,10335936647),(1599,138551351009344),(1600,1080969473349263407),(1601,76171181365643983679062064),(1602,1080969476101775532),(1603,136355549028417),(1604,1013431422461591580),(1605,13825335343),(1608,1117027412125221016),(1609,106115489964177),(1610,544992736026566711),(1611,114363102445710),(1612,7895913608963064643670),(1613,1126006572088516765),(1614,113812004118673),(1615,10537345171),(1616,833228057832972320),(1617,1080987064529297504),(1618,138552827404374),(1619,14362787959),(1620,10537279627),(1621,8965959893568541810823),(1622,1126006572424061085),(1623,797205857883873312),(1624,562985691509096480),(1625,4722915986902753198139),(1626,4722929497701635309627),(1627,4464621008333423632416),(1628,1013416579323601041),(1629,86321931640974),(1630,4612230989720387510304),(1631,7896075762190894997590),(1632,4538191809097368862745),(1634,4722659249834531618863),(1636,1013424829016588441),(1638,1491007),(1639,4464404833902042415136),(1640,4722897968105123438651),(1641,4169256928722756698144),(1643,1121528813467697346),(1645,1013430875457790097),(1646,1139547611231649980),(1647,4501523500931586908186),(1649,139104597278908),(1650,1139531664621772981),(1651,995365892903387168),(1652,9335178533709792370861),(1653,131955220668463),(1654,9150404794861318774800),(1655,8892402623947396743313),(1656,1085491218274975889),(1657,5030488235405966308936566201245728),(1658,1085495067438227601),(1659,7600923328665922953231),(1660,864771402066083903),(1661,133054732099630),(1662,72846488431829688402452620),(1663,1134986277444886544),(1665,136902151209141),(1666,4169401059855294529565),(1667,16309035103),(1668,1121520016233611421),(1669,8892402623948269306032),(1670,927827290380263451),(1671,4501415414540529975325),(1673,6309281904905026920462),(1674,75566829807402332852404358),(1675,8928926755895965884507),(1676,842274297670369448),(1680,6789217056979600720008),(1681,1139544308938367149),(1682,1139547611231264925),(1683,1094492919233421465),(1684,123153557487675),(1685,554635827727628581308023423038),(1686,4464575972337149952047),(1688,13087326310),(1689,138554572234864),(1690,7711612807460301209740),(1691,9150512902143969075257),(1692,810742502202245148),(1693,4722659249833994739744),(1694,7158178965549248299142),(1695,1080962878159519856),(1696,7600761173241754034209),(1697,9335178530960006799548),(1698,105561371598912),(1699,864754356212727830),(1703,98967926169768),(1704,128105185681579),(1705,12214788211),(1707,74960116007477669004034110),(1708,1139535513248047272),(1710,9224466529224052015272),(1711,139101174407321),(1713,131953543487632),(1714,623997346814237139545686950059),(1716,138548129783824),(1717,8389615718),(1718,133603213631627),(1719,106115422855313),(1720,8855301930079440609313),(1721,133053390217307),(1722,16241868923),(1723,102264782938136),(1724,1117024661198004336),(1725,100065759649816),(1726,133051108515864),(1727,102266796204086),(1728,1080925489059192903),(1729,3800421136337515962385),(1731,7895891089862395871265),(1732,54408008319310178454085665),(1733,139101174341777),(1735,136902151053457),(1736,8854874055128015036448),(1737,138552827412599),(1738,927820694115704847),(1739,7600761203479598972961),(1740,9297843639464321851425),(1743,1117024663345487984),(1744,8855139800492855271457),(1745,1126003273486385309),(1746,8929075414271926919334),(1747,72542633163501801642131488),(1748,56826155056903920744022156),(1749,76473745663672969002844328),(1750,8965959893569615552647),(1751,4612194978517702271008),(1753,136351925067834),(1754,1022435325195247754),(1756,16644980855),(1759,131949382230128),(1760,133054732361806),(1761,1126034063570518211),(1762,113262180917326),(1763,131953878589552),(1765,837755302396936330),(1766,36876702119275416791932990),(1767,8264848490437457002592),(1768,9187347844052834156712),(1769,106115422937269),(1770,1080994214576455824),(1771,75566793013019769407094922),(1773,13893034119),(1774,13356040359),(1775,101167351906439),(1777,12349530247),(1778,12282110087),(1782,13892821131),(1783,131955757604976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15343ed87c50b15 0x128448c80010d62 0xddc25a80df05aa 0x92c0168207118a) (w 0x92e2468bdc81bf 0x10a409d8ca909c1 0x15dc2d3834f13e6 0x5a425889f50362)) (q (w 0x1f944a08a151a0e 0x13821a7c0df05aa 0x88c01682c70f56 0x285446b8d0702d2) (w 0x81c16a87e50fe6 0x40c31884e08853 0xd3c4f983570276 0x28540d884290b4e))) (q (q (w 0x341c258816913ea 0x1f9406f85771282 0xb20b4c8d705aa 0x37c2a28207115e) (w 0x28443f9816910de 0x236c06f402d8e3e 0x1714522402d805a 0x17b4098860a81bf)) (q (w 0x81e0168a2882d3 0x199a16ac02d0b19 0x164c384434f90ea 0x165438343578b36) (w 0x143c36544298b26 0x147435044e18da2 0x5042e945778cce 0x1a722d3c6c70d32)))) (q (q (q (w 0x1dc238fc5d70282 0xa5c6814771816a 0x1f9654786728f57 0x1fce2fb81310c29) (w 0x15da406c02d1019 0x1a72437cd7b027e 0xb421948c596ee 0x24660698b6491af)) (q (w 0x247601680b51349 0x247e17382e9082d 0x17624b4c02d1751 0x241e48385f90276) (w 0xe424d6ccaf099d 0xb465949b7837e 0x7040dd8b8c93eb 0x281619a8a049423))) (q (q (w 0x284e19a833b1371 0x285619782bb1409 0x26dc40387ab18b5 0x134c5508b409453) (w 0xcf419d83350386 0x293e28e8670948b 0x1a8249dc02d1275 0x32ca533c6a70a1e)) (q (w 0x29fe01686c5094e 0x1e2453f850f0dcd 0x1bb4374842904a6 0x1b2c28e866c94ff) (w 0x2bce11d8c06957f 0x2bf62ca85990d45 0x2c4637e851d0cf1 0x1c3a5a0c51d0b95))))) (q (q (q (q (w 0xe7c5614b6586ae 0xf4c1ea89b896ef 0x8a40988cb096fb 0x1a8c38385fd0c36) (w 0x311c5828aa49713 0xb41298bbf01aa 0x2a9450f8b76954b 0x143c48e4aa584a6)) (q (w 0x2dde3fc86a70d42 0x2ddc1eb8aa51711 0x2a965be83d50756 0x185411481310ee1) (w 0x2a9437685f70d3a 0x10e41d6841f0676 0x30441ea87f907ae 0x128c46a83aa954b))) (q (q (w 0x2df610b8d5696ef 0xb45c4cb77016a 0x2e4c4dc84289727 0xf4c55288e10676) (w 0x94c3c4843907aa 0x2e4e28786fc954b 0x2ddc270878d1239 0x294a5cbc33b066a)) (q (w 0x176a5d4c02d016a 0x4ac55b89fb0282 0x27d43aa85230a1e 0x3734350452384a6) (w 0x2d45d485230d46 0x270437b45238f1a 0x2ea6016878d0e0e 0x26e45d483ab0a45)))) (q (q (q (w 0xeb41f983fd0186 0x148e19d8335172e 0x1e2429189b914fd 0xcd448f841b04a6) (w 0x2a941d684170676 0x1a644d485f28a47 0xbf253fc02d0d8e 0x28ca5cbc22118d2)) (q (w 0x2e5c6414ba9956e 0x268c3798c470362 0xb4129869f04f6 0x2fd62588634972f) (w 0x35c42128ba910dd 0x235c483886f9346 0x301e1ee80b507fa 0x2a3409e886f0b9d))) (q (q (w 0x2d45cb8c070bde 0x1e341ee8a7f0836 0x2a9429183fd0f12 0x242291c54904a6) (w 0x2b4a01ac75f006a 0x2704588486f846a 0x1ba253fc02d0b2e 0x20045c44ad39382)) (q (w 0x2e2601682530f12 0x21bc01680b50fc9 0x256451486f30b2a 0x2e2412987890de2) (w 0x247c20b83350676 0x148c1d68aa50836 0x2d455f858c8fcb 0xb52437c02d0b2e)))))) (q (q (q (q (q (w 0xeac05a886f14fe 0x311c01685970566 0x1e24016825310d2 0x94c29183fd0fca) (w 0x1f960f882ca8a47 0x1c22437ca4f0dcd 0x284c38183570e62 0xf541e988e10e1e)) (q (w 0x148c1298789016a 0x26e43844731805a 0x1c3c381850f084a 0x1b4c1298789016a) (w 0xcec48f86f90e2a 0x1cc429183ad082e 0xf744d4860292b3 0xff4354878d12b2))) (q (q (w 0xb439885230df2 0x26e628e867e9353 0x1b4c25582d50652 0x69a194c0b5005a) (w 0x6b433180690306 0x12c45fa85e308fe 0x1c541948087148a 0x12ac19d8ae10df2)) (q (w 0x26a44ac87030da6 0x148c398891f082e 0x94c2a48789075a 0xca601683f6834f) (w 0xfde3fe8c870d45 0x148e01684330dc9 0x148a398c9e90be5 0x2e4c3834523918a)))) (q (q (q (w 0x25660168cd08ffb 0xc4624684b10621 0x2b624b9c4b112e5 0x322c62349a985ce) (w 0x19d430b49e9805a 0x4d42eb4a29805a 0x1a7c66986f2948b 0x16842d286a2949f)) (q (w 0x241c610869e94ff 0x2b6628e8672954b 0x2e26368859b0d99 0x2e4e376859b0dd1) (w 0x2e5e62d859d148d 0x301e380859b0df9 0x1782604ca9905d9 0x1e82609c59b06ce))) (q (q (w 0x8944394c2187a6 0x30ce6a086989847 0x106461ac9a91425 0x310e0d383ad1842) (w 0x148e37287210a45 0x69c621841515c9 0x1a8c09c861a9887 0xb42198c33084a)) (q (w 0x1cfe39f86a298c7 0xe3c4a5896d04b1 0x28a437880f304f2 0x1bdc34f86170de6) (w 0x2704270496d8a82 0x25b463189c18ffa 0xfdc05a83fd0a82 0x15240d38c211886))))) (q (q (q (q (w 0x28d430a496d805a 0x30844b6869d0dca 0x25b601681a707fa 0xfdc05a8a530ded) (w 0x69c4b684111886 0x1a62514c02d0a82 0x10cc6b884250e62 0x1cc6390802d07ee)) (q (w 0xb41fb83fd1381 0xff42a08a290e62 0x25b420a8c43016a 0x104420a8523034e) (w 0xff462183f712da 0x105461a4523834e 0x2d4695473195ca 0x129c40186f70a82))) (q (q (w 0x308436387310de6 0x2df24b6c02d034e 0x2ddc016842d1006 0x106419a833b186a) (w 0x148c1d680b51352 0x27064b6842d0a82 0x22440f8846909cd 0x25f44a080dd09fe)) (q (w 0x200c10b8a29853e 0x2b94390802d085a 0x15244b689c1082a 0x2b4a291c523034e) (w 0x3084372859d0e62 0xff429186c50dda 0x35c2291c02d034e 0x10cc2178c3306c6)))) (q (q (q (w 0x28c24b6c02d14fe 0x1e3c21949c181e6 0x1b941fe86150266 0x148c1ee85f707aa) (w 0x270430b4433805a 0x150413b84f707aa 0x28c4308478f805a 0x28c601685411a1a)) (q (w 0x270601685411381 0xf743c789a312d9 0x13dc4e086168f1f 0xacc28e860892db) (w 0x186430d85a1084a 0x150405a8a311382 0x312c4b68c47005a 0x13dc1ea82530f1e))) (q (q (w 0x10cc3c7c02d04ee 0x69c27b83ad122e 0x148c1ea83fd0a92 0x10cc6258d908867) (w 0x1b942fb86150266 0xff448b878f0d8a 0x13dc1ea83ad0a92 0x29dc29183dd034e)) (q (w 0x69e0d3852307b2 0xb944ed83d5082d 0x297c436443385c6 0x15241dc8253034e) (w 0x1c3c2cf86a8834f 0x78c4dd45238ff2 0x14a42e1478f92ce 0x1fe609881350bce))))))) (q (q (q (q (q (q (w 0x171c08186310b89 0x37a2e2c7f90bca 0x1714069812b00de 0x284c47045c58f9e) (w 0xb43a4858c8ff3 0x49c1cf88bc92cf 0x35445ec12b177e 0x69c6d9878912ce)) (q (w 0x106c3fc83ab0a46 0x5c2c64967860a 0x25b601685230eaa 0x35b40958cab028d) (w 0xeac3e7896d01aa 0xc1420d89670ff2 0xf5c536860292db 0x14e4699870f0d52))) (q (q (w 0x106c31287f912da 0x5c397496d860a 0x14e409785cf1466 0x17bc3068a670d42) (w 0xf5c2e286a90d46 0x25b401685230f9e 0x106c18287f912ce 0x25b61588afe92cf)) (q (w 0x1de406185c1024d 0x25b409881350bee 0xa0c3fc86e90c4a 0x1bbc34486150d3a) (w 0xc140d3852312ce 0x26cc26949678836 0x10a45b244d38ebe 0xb44d5872e8853)))) (q (q (q (w 0x1e24346868f0cca 0xb421482810eaa 0x5c3aa85609367 0x158601684290502) (w 0x2fec30189b50cfd 0x158429c8d330e1e 0x10a4140875507ae 0x69c4b387f91366)) (q (w 0x158601683050836 0x11541eb89b50bed 0x1bb437386e90ce2 0x10a414087550ac2) (w 0x106c18289670ff2 0x166434e4305805a 0x5942e545618dde 0xf5418247f98bb6))) (q (q (w 0x1fb416a43058836 0xbf438c85d892cf 0x19b444985f29367 0x26d650f89d49127) (w 0x1bc24ddc0fb0ef5 0x2c1466249c195b2 0x28c665485e693ab 0xbf634f82fd149d)) (q (w 0x19b42f9813f1615 0x293e36386990d9a 0x24ca21ac02d0869 0x1dda4dac1e3136a) (w 0x223c354477781f6 0x36cc2c6488f95fa 0x1a5434985930f12 0x69c3428c47095e))))) (q (q (q (q (w 0xc12529c02d0e8e 0x31442c64ad39822 0x2b4c3458db3003a 0x164c62384af14a6) (w 0x1a1434a87890d26 0x105a529c02d034e 0xb46364ad9875a 0x9d41468d6495fb)) (q (w 0x26ec1f94b6584e2 0x247c5298305075a 0x349c60c4a5395a6 0x36d446683f302ce) (w 0x125c23f818d1202 0x11d40898c0a892f 0xcec197849716ca 0xc141d684170f1e))) (q (q (w 0x125e0f18549123e 0x1e3e1d483b317c5 0x281423f81ad18e9 0x2406197833b0962) (w 0x1a343328749151d 0x1e340d387890eda 0x19e2547c02d15a6 0x26ca5b2c6fd02ca)) (q (w 0x53465489071062 0x1204093812901a6 0x20c601680fb15da 0x20c40c18895163d) (w 0x15dc01681910362 0xf743f689671622 0x1fb40c88c8b0f1a 0x31d42404577805a)))) (q (q (q (w 0x225609f88509063 0x1be444a83dd0c05 0x14e469986d30d52 0xc141fe88690aee) (w 0x2a3c197833b14a6 0x2b4c2a483ad082e 0x14744d5858c8aef 0x19943458597005a)) (q (w 0x1a543c4876d0d1a 0x1be22c6cad3034e 0x1632043c0871946 0x15241828577195a) (w 0x16362588a148aef 0xb4342848b0d1d 0x1e340d3868b10d2 0x30dc60a448b95a6))) (q (q (w 0x12c4502858d08f2 0x12f24b3c32f0676 0x26d423a8c0b0226 0x294c2bb83050732) (w 0x122e24581138a92 0x311a4d5c8510d1d 0x1a543458597003a 0x15dc2458113005a)) (q (w 0x17da089c1a715a6 0x122e34e88951376 0x59424589010dd1 0x12ac34483fd0caa) (w 0x2b4c37286e715b2 0x1b1418285490606 0x32b40898671034e 0x44c34483050a92)))))) (q (q (q (q (q (w 0x259c3744303834e 0x125c57988c510a2 0x152437281e307fa 0xc1460884170d8a) (w 0x69c34483030f1e 0x165c00e448b8226 0x304437286550916 0xc1408986ef0606)) (q (w 0x44e610801d805a 0x1a2c305813919cd 0x30d44d54303805a 0x182c09c868507fa) (w 0x1062182c1a70d16 0x1a040898305075a 0x2cd45254305834e 0x311c39887210d1e))) (q (q (w 0x1d2434086930b3a 0x1a3400e841513d2 0x69c089868b060a 0x5f4048448b805a) (w 0x362c14c8b99059e 0x130c0d68acb059a 0x1a3c22a868f06c6 0x311c19a833d186a)) (q (w 0x167434283ad0832 0x1a343b6868b0d26 0x44c01681a7003a 0xf6c51444978916) (w 0x122c24b854914ee 0xc0c340448b803a 0x105454e43038f16 0x2732181c303092f)))) (q (q (q (w 0x312c34783630b42 0x122c181802d0d16 0x740d386850226 0x122e0168c568607) (w 0x15de204840d1811 0x1d262e78c8116c5 0x1db669b8a810d99 0x20141fe88d70de5)) (q (w 0x32dc42886f68f17 0x1e2e3b683fd0f16 0x1db43c58c670ce5 0xeb420c8191186a) (w 0x1db6016811307fa 0x1bca3c5cc330d8d 0x49a3c7c61b0272 0x17640618bcd177a))) (q (q (w 0x185c09881350bf2 0x6a40b28608900b 0x18642f2877900ca 0x6c44028139027e) (w 0x2f240c883ab0f1e 0x44c00e81a70eda 0x30d46d3476d805a 0x1a641fe83ad0832)) (q (w 0x2f345d548058d3e 0x4dc2f785cf0186 0x183434f88050266 0x1fb408983030eda) (w 0x1bdc65b86f28edb 0x2de453e8b1e900b 0x9cc1388941134e 0x1524181829501f6))))) (q (q (q (q (w 0x31523b6c01d0eda 0x11d42348c4909ba 0x294414580dc9203 0x12040c5828b0a9e) (w 0x2a2c20c833b065e 0x15244808c710226 0x743b683031282 0x1524181876d195a)) (q (w 0x1db60bb89268227 0x44a480cc191b55 0x241c17e496787aa 0x250c6d342fd8d3e) (w 0x293c64082fd18be 0x60404882fd805a 0x269e19e833507fa 0xb43f682fd0321))) (q (q (w 0x269c626817d0122 0x6441fe89a30eda 0x106419e83350fda 0xa3c1498c1907ba) (w 0x15244b383ad122e 0x7427b83710606 0x132a17ec02d0226 0x2a724b3c4b108ba)) (q (w 0xc0c17e8c550676 0x125c00e811309ee 0x20ea089c01d0226 0x1cc42f6868f0452) (w 0x3243468db3179e 0xc1420a84110d16 0x1a042cf8113003a 0xbf601681a70d26)))) (q (q (q (w 0x35446682f11739 0x1a2a178c11305fa 0x1a4c10b859d1842 0x44c178801d005a) (w 0x741788799034e 0x28d434542f18226 0x1a041fe860b1842 0x125c016801d034e)) (q (w 0x86217ec01d05e2 0x2f8c6918c37143e 0xc0e27b805103c6 0x1a2c2d082b3188d) (w 0xbf4625868f1842 0x7408982f10606 0x193a00ec02d034e 0x1ee434b8d311a5a))) (q (q (w 0x2400780131266 0xb7416d84ef039e 0xf5c06e41138d7e 0xfcc074898a85e3) (w 0xb843f482f10832 0x13dc08982e305ca 0x31c449984e50ac6 0xb7416d86830866)) (q (w 0x762a481a7003a 0x44e28985190e15 0x44c33d850d0cf9 0x69e01683bc8227) (w 0xfe2170c02d086d 0xb421742f1805a 0xc0e01683c085fb 0xefa182c02d0785)))))))) (q (q (q (q (q (q (q (w 0xb41a343bd805a 0xd260168348868f 0x250a1dfc02d13f9 0xb43ea43c1805a) (w 0xfce01689388787 0x29821fcc02d1401 0xb40a2442f805a 0x6460168190828b)) (q (w 0x2cca219c02d1605 0xb433a4437805a 0x158e0168bd8892f 0x311a33ac02d1469) (w 0xb44d24731805a 0xb4e01682d28fab 0x252241dc02d1969 0xb44af4939805a))) (q (q (w 0xace01682b29287 0x24fa397c02d0e5d 0xb4432493f805a 0x1da6016876890cb) (w 0x85a4a4c02d1759 0xb41404217805a 0x32601680c88503 0x20a498c02d1261)) (q (w 0xb40e34083805a 0x1c14625870c805b 0x2c8a0e3c5a10b2e 0xddc25986bb07aa) (w 0x257e1f283770876 0x19ea4c5c17712d5 0x24c405980b70432 0x15bc0cc896b03e6)))) (q (q (q (w 0x1bac22e852d0a62 0x12642ff84cb099e 0xf5436f88e907d2 0x1aec2b983e50f42) (w 0x225c23b493192be 0x25ac29882cb050a 0xcec0df81b90996 0x23a41f2863515c2)) (q (w 0x166435286bb0876 0x25aa498c9310e1a 0x257e4db88070f56 0x12c435d8ad71261) (w 0x269616e8dc29263 0x1a6a1dec5730779 0x69a4d3c6e30b32 0x76c4ff41a78ae6))) (q (q (w 0x26ce16e85b09357 0x26d636085990d2d 0x15cc4e6c0b70605 0x1b4c2cc869893d3) (w 0x124415d84ce93fb 0x24c643489308577 0x2bd2500c2f50609 0x28162a184f7134a)) (q (w 0x2b2250ac5730605 0x25364a689bf03e6 0xc0a514c2f513d1 0x1942154a3585ea) (w 0x34fc2ca86449497 0x294e121823f14a3 0x2ec2530c02113c5 0x1dc43484a8b8a8e))))) (q (q (q (q (w 0x34c06685a88ee3 0x314a547cb690256 0x6644b54acb840a 0x8d45108add059e) (w 0x2b5e14587fa95a7 0x23ea56cc3d5105d 0x2bb61b088e906fe 0x16a256ccad91b71)) (q (w 0x35410c49e393c6 0x2c0e159819095e7 0x19ec2c285730d4a 0x2c8e56c86f51596) (w 0x2b2c33d80d5105d 0x1dc62b987709667 0x2d2a4c5c1931315 0x10cc30e4b4b8936))) (q (q (w 0x282c45d8c248867 0x1dc459143c5878a 0x2a4403985a88ee3 0x2ccc565867b0e5a) (w 0x2b3c29948bb905e 0x76411085091706 0x22ec61287710016 0x16441e288e5119e)) (q (w 0x2ccc35d84b310fe 0x20bc1e78acb0cf6 0x2daa1e2c54f1b72 0x692284c0051416) (w 0x9ec5ba812d01e2 0x15ec2c285730d22 0x20bc1e285091646 0x1dc6565867b1666)))) (q (q (q (w 0x177c38cc2210e31 0x2c8c2b989fb1226 0x22ee565867b0cbe 0x1bd445d87770865) (w 0x1dc44bb8b2315b2 0x19ec59983c50a12 0x16a21e2c82f1596 0x19ec59988ab178e)) (q (w 0x22ec09544339596 0x10ce41784331666 0x132c22e85311591 0x233c259887f03b2) (w 0x10cc002872d0a12 0x2a741e2870d0932 0x1aec4178db9079e 0xf16565867b1666))) (q (q (w 0x177a219c57305c1 0x1c1459983c312ca 0x126656c86f5078a 0x1264298c9d70d9d) (w 0x1bd42b983c50e0a 0x2f342d443c595b2 0x177c4b88bfd01ee 0x4e40a085ff0c3a)) (q (w 0x2c8c59983c5027e 0x2b2c33d8ad90dea 0x49c07b85a8878b 0x16a224cc971179a) (w 0xb523b8c06f00d6 0x12642ef47778952 0x17fc09c861d0282 0xf1416a4499827e)))))) (q (q (q (q (q (w 0x282e25782d49177 0x32a42d44a918d9e 0x177c24c80b9017e 0x4e40a085ff0c3a) (w 0x226c37f4499827e 0x122c3858aa1035a 0x32b46ba4acb878a 0x333433d8acb0a6a)) (q (w 0x1b3c2ff84af0182 0x194039813d0cbe 0x1aec6548b690bbe 0x16a2565c4990d4a) (w 0x1bfa567c0bf0172 0x2c8e2d08ad98e5e 0x35d45418705078a 0x4a407d8691016a))) (q (q (w 0x43c451896a9667 0x2ccc451c29b052e 0x1dc42d481290036 0x4f42ef84990d4a) (w 0x2cce5658acf0bfe 0x2d8e08b807b0599 0xa7c38685371275 0xadc1e28b630512)) (q (w 0x260c367865f095e 0x32c04b867b0252 0x4f42ef8b330126 0x1a945658acf0bfe) (w 0x265c3a14acb8932 0x2c8c38249978386 0x35cc34880b5132e 0x4a437581030082)))) (q (q (q (w 0x17fc2ef8acf00d6 0x2b2c30e8133026e 0x265e24c86a5078a 0x25aa565c1bd12d5) (w 0x49a591c241047a 0x1c540484b33932e 0x25f449d870c96c7 0x122c385493b878a)) (q (w 0x1b3c257893b048a 0x35d403a80b50cbe 0x3dc07d85a90d22 0x24ee0958043078a) (w 0x362c550880105a9 0x12bc21683c5036e 0x1c125bbc0b50cbe 0x2ddc5918743084a))) (q (q (w 0x4043488d75016a 0x177c03887710d9e 0x4ac49d861d026e 0x126435283c51666) (w 0x1dc40954499932e 0x187449dc12701ee 0x17fc09e81330bbe 0xb3a24cc9970932)) (q (w 0x265e50d8b391596 0x1ee03d82c5022d 0xe2412a81150121 0x1c1440686909597) (w 0x1c340be8acb0512 0xb3447a829f12d6 0x1b3c04984af00f6 0x48403887710cbe))))) (q (q (q (q (w 0x24e4cb8a1b078a 0x197c254859b05a9 0x228c3858a830e0a 0x35d400d885b016a) (w 0x23cc58f85a90d22 0x24ec4cb80930252 0x1bd41e28ca91436 0x21408f40938932)) (q (w 0x228e4fa8690810b 0x85c0e883c50512 0x104425b8357157a 0x10ec35d8d090e16) (w 0xd5e24c86f50126 0x162449dc4a90321 0x278a1abc357132f 0x288c07b80f90242))) (q (q (w 0x2a3c47083cd0672 0xd5c38a84990dea 0x283c43249e38d76 0x1c2c1f8859b0762) (w 0xc3c35d8715078a 0x265e4f1899706ae 0x225c613858f08ed 0x3ec0578b8f0536)) (q (w 0xcdc19c8a2301ee 0x1eac47483df065a 0xd5c38a84990dea 0x283c3484a8f8d76) (w 0xfc44cb83b1016a 0x1c5418789e3151e 0xfe21abc6bb06ae 0x19ec0c880b5095e)))) (q (q (q (w 0x1c3455e87850b26 0xa5c14f80b512d6 0x283c03086cf0d22 0x1b7c36483b106ee) (w 0x1aec4e788d10876 0x1c144af870b100e 0x24c24c86f506ae 0xec60df8bf480c3)) (q (w 0x2a424cbc4a305a9 0xadc2c989e3878a 0x229457485a8941f 0x197c15b8997141e) (w 0x19ec1d8896b0156 0x2af41848593042e 0x10e42088b090e1a 0x257c403870b00c2))) (q (q (w 0xf1435d83570e0a 0x18604984990dea 0x85c049c87b05a9 0x228a1abc4a7078a) (w 0xf1411f82cb050a 0x2b4c04948a3894e 0x153c55e83571146 0x187409785df078a)) (q (w 0x1b3c25380610bfe 0x19ec43d83f886af 0x3084451c2170dbe 0x1bd435d843b15ee) (w 0xf34451495f8932 0x1aec4af839707be 0x4bc2ef84990dea 0x129c2ff80610c3a))))))) (q (q (q (q (q (q (w 0xa2c6ba48a38e1a 0xe5c20483af0ad6 0x177c24c86f50d76 0x1842ff861d025e) (w 0x1dc4045495f8a6a 0x2f54507c10100c6 0xc5c6ba828b009e 0x257c21d87a1081a)) (q (w 0x1c346c588a30a6a 0x126437a86bb06ae 0x18430e812f0bbe 0x1c321abc6cf0bfe) (w 0x166c2ca870b1536 0x228e24c86f50d76 0x308410b82fb01b1 0x2b6217dcaf70f42))) (q (q (w 0x2db41e2821710f6 0x23cc09582fb157a 0xd5c03883791652 0x126437a86bb1146) (w 0x18430e812f0bbe 0x67c45942fb8bfe 0x2a0c47a83b112d6 0x1c140e1838904aa)) (q (w 0x187409785df05f6 0x1bd435d85ff00c2 0xf144cb40618932 0x1cc56780ee85f7) (w 0x278c25083590072 0x197c16581ff05f6 0x6e40df8b2312d6 0x85c43d84d30386)))) (q (q (q (w 0xcec55e870d0b26 0x254457087a10e16 0x295c35d843b07d2 0xe603084990dea) (w 0x16c217dc9e30cbd 0x1bd435d803907c2 0x2af201cc0610932 0x166c49d82d50a0a)) (q (w 0xf1414882450e16 0x240c01c870500c2 0x40c2a687de86af 0x38c2078a168fbf) (w 0x18c46b182a912a2 0x11f4220835c81c7 0x128c25384850d9e 0x1bac20282d50ab2))) (q (q (w 0x12c07c80490c3a 0x1aec3ef80e30086 0x21ec13b82cf078a 0x2c8c16580b91526) (w 0x30424c86f506ae 0x1c3401c87050b36 0x12e0308acf157a 0x1e7c1458d7505f5)) (q (w 0x1aec385859b0096 0x2c8c16580390e0a 0x21ec24c86f506ae 0x1841f480610182) (w 0x2bba01cc4990dea 0x25ac0ff80ef0032 0x5e440880ee8097 0xf9c1f0804b02b2))))) (q (q (q (q (w 0xb2c01c812b024e 0x1bd41ab8b23059e 0x309a01cc0610932 0xf9c3d0404b866e) (w 0x126437a86bb00c3 0xbee1f38b0881c7 0x1bd435d81350c3a 0x177c01c86a50932)) (q (w 0x2af4060809286af 0x16641e2806b0256 0x1a94071870d06ae 0x2192049c4a70072) (w 0x16a409381010eae 0xf142538093159e 0x1c341ab8bcd0b32 0x24e01c86a501c6))) (q (q (w 0x4ac567804101cd 0x1b3c03883790252 0xd5c24c86f50126 0x4ac39d87708127) (w 0x89433d8bfd0182 0x1bd41f4870b179a 0xd5c01c86a50932 0x6b4662865e86bb)) (q (w 0xcec19e835d006a 0x18741f489510506 0x1c1452b83891972 0x1c342cc83570126) (w 0x126437a86bb01c6 0x336a01ac0390d4a 0xd424c86f50d76 0x187419c8a708127)))) (q (q (q (w 0x254404985df026a 0x126437a80350d76 0x1bd421d80390d4a 0xb52071c0350932) (w 0xdf41b5859f19d6 0x10ec1f489510e16 0x126437a83c50d76 0x1a4405a8d75006a)) (q (w 0x1874071865f01f6 0x1a9404985df026a 0xac432f40358072 0x95449c87048127) (w 0x1bd404983c50822 0x187409d85df0932 0x1a9401a85ff0262 0xb52071c4a30072))) (q (q (w 0x128c071870d0b32 0xe43528093078a 0x166404988ba81c7 0x1b3a19dc0390d4a) (w 0xc2419d84af12c6 0x1aec2058b09072e 0x4ec2ef84990dea 0xd42ff81310c3a)) (q (w 0x38e07180390d4a 0x95438284a90675 0x177c24c86f501c6 0x1a9401a85ff0276) (w 0x168c3bb40e38072 0x1c3420882550e0a 0x1bd404983c501c6 0x187409d85df0932)))))) (q (q (q (q (q (w 0x1a9401a85ff0262 0x1a9404981910072 0x104455e80938072 0xd42ff81310c3a) (w 0x126437a80390d4a 0x14c07c811881c7 0x15ac14a8d748677 0xebc0498535157a)) (q (w 0x1874071843b072e 0x17fc09d81310bbe 0x1bd401c86a5006a 0x326a01ac6bb0932) (w 0x2af201cc6bb0a6a 0xe66ba8039052a 0x24e2049c46b0fb9 0x1c443e40e38562))) (q (q (w 0x8a436785ff06af 0x32dc01689d70cf6 0xac42cf8035078a 0x4a40818d74805b) (w 0x259453685ff159e 0x14c432f8071006a 0x1c2c2cf8035005a 0x22d4352402d8cbe)) (q (w 0xd7605a82b10d22 0xb541e080391a2d 0xd7425485a3078a 0x126437583af075a) (w 0x9dc11482bc8073 0xf842b5870b0bfe 0x6c401c86f507be 0xebc1d6835d0b46)))) (q (q (q (w 0xe458e87048073 0xa0201cc3ad075e 0xcb41a5435d87d2 0xdec4878bdc8697) (w 0x12c424684d70702 0x6bc0d885df0e0a 0xdae55e8535035a 0x1c2a071c4a901c5)) (q (w 0x1a920e3c59d038e 0x2e943ca88f91a8e 0x35406580d10d36 0x251446743818166) (w 0x11061ca83048817 0xd1a182c0b30609 0x1214482449986ce 0xb4e20282d28a63))) (q (q (w 0x1a022acc0c90d4d 0x1faa2cfc0b50a9a 0xe0605a86810702 0x2eac34045ff8256) (w 0x29d42e74691816a 0x1a8c348806f0e77 0x7843f0859f1346 0x1a842ff80650816)) (q (w 0x1fb41c080b50d02 0x167e4d880168703 0x17fe06980cd0f29 0x1a041c0859f0d35) (w 0x14f416a4381816a 0xbac1be89728b3f 0x117c55d469185ce 0x1d5e0fc856a88bf))))) (q (q (q (q (w 0x1dc60cc819f0121 0x12cc468832f0601 0xdf41ef83e507aa 0x223c29189b511d2) (w 0xe540d343018f1a 0xf544d389310ac2 0x2fcc3c6888f0a46 0x148c18083d5134e)) (q (w 0x2b044fe41a78f1a 0x24c42b086a113c2 0xf544d383df07ca 0x1e344478523136a) (w 0xc9a0d3c1a70b32 0x168c34f4301865e 0x69a291ca7f0de6 0x168c352456191b6))) (q (q (w 0x2ebc55545998e0a 0x1fae5e481a68f1b 0x148a408c90f1111 0x1392432c3f707ca) (w 0x1a5c17644e58a86 0x2f2a447c84d0b46 0x168c37448a3816e 0x168c36e48f98d3a)) (q (w 0x1fac29149058d36 0x24e60ea8d0e8a47 0x25162f780b70ccd 0x21021a7cb05069d) (w 0x168c37e495f84f2 0xef61ca83bc92e7 0x10ea4b9c9730d41 0x168c3664997872e)))) (q (q (q (w 0x25ca2b0c5610d32 0x27442cc88f91582 0x10341ea89050926 0x21941fb83df111e) (w 0x1fac2b081a70a46 0xfde0348190834f 0x148e2a284b10e69 0x158600780130029)) (q (w 0x248c2c785010939 0x1cca24ec49b181a 0x151c5a445998206 0x1fae0d382d48e67) (w 0x185a432c51b05a9 0x69c34f868b111a 0x223e0d38434911b 0x112e24687350895))) (q (q (w 0x1a7a47cc7ed0321 0x29ea482cc5f120e 0x2f724b9c00501a2 0xb524d3c479065a) (w 0x35ac38149b58562 0x27862ca86d293af 0x194c0d484490db5 0x129c0d383471412)) (q (w 0x12cc267444986ce 0x152c56249e386f6 0x28263a982d493fb 0x1a6a53fc1390869) (w 0x290e142828d1486 0x4bc34d8b2f0be9 0x1ac464d4a8f826a 0x1b842c982809523))))))))) (q (q (q (q (q (q (q (q (w 0x70c37182cf046a 0xa0607a80010b0e 0x1b5c1c483b104a9 0x184c12085f50266) (w 0x23d416782890fa6 0x1ac40e18d6f1506 0x33c436b43b18502 0xec434d86b1027e)) (q (w 0x32a43ed87809577 0x14a43c04ac5979a 0xa04294c7db179a 0x2aee55d8acb8bea) (w 0x22dc146854d1521 0x17d2140c2811576 0x22de36b813f158a 0xa0430981311595))) (q (q (w 0x2140c3b10d36 0x165434380b51606 0xa0436e85870dc6 0x18c40208aec8763) (w 0x379411a839d0f02 0xec436b821706ba 0xc342c386e30b2a 0xa0436e86b10002)) (q (w 0x28846e987d2861b 0x1b521d8c30d1ade 0x166c25485878faa 0x22a548c6e30dc2) (w 0x267c18b878100de 0x2f5438a87a10202 0x151c2b4856b1872 0x5c14086dd1522)))) (q (q (q (w 0x1d4c0fe81f10ca6 0xa141d882cb047e 0x1ea548c6b1061a 0x23d45488b1f01f6) (w 0xc3414282cb03f6 0x184c07d816a80f7 0x17d403d86d70266 0xc3414282cb047a)) (q (w 0x194c675858680f7 0x1d4c00b812900e2 0x1b74370859b0762 0xe4414586e30502) (w 0x1ec3e981bd059a 0x2220b5c30d1ade 0x404031878100de 0x5f4364816b0206))) (q (q (w 0xb3416782890482 0x1ec3e981bd0722 0x17d203dc30d1ade 0x1a6c07a81310a52) (w 0x9dc4ea416b80f6 0x6c43c08c050ca6 0x194c0378b7f11d2 0x2c7c3188935144a)) (q (w 0xa0436e86b11972 0x1ec34d80f5034e 0x3d407d816b0c26 0x22dc0b5861300f6) (w 0x3d434d816b0c26 0x32ec64c407b80f6 0x361c2ea81370c26 0x2e7a0b5c07b0dae))))) (q (q (q (q (w 0x2ff400082818512 0x5ac3c08043008a 0x4dc3098c9f1662 0x361c2ea81410d36) (w 0x29ba0b5c07b0dae 0x6400087bb0216 0x2fc093812b01f6 0x361c34d861302d6)) (q (w 0x175436b8141026e 0x204c000416b80f6 0x49c00c80fb01ea 0x1b0a186c0bf0256) (w 0x103448d43b19416 0x166c1d885390dc6 0x25440ce81b90dba 0x90437087530fa6))) (q (q (w 0xb341658adf165e 0x400b816b0d62 0x1f4c12081088a53 0x1b542948a43050e) (w 0x194c00c88130002 0x1a6c05f84a10256 0x17541868613026a 0x31ec58f430d80f6)) (q (w 0x166c2dd452981f6 0x161e37082170fa6 0xb341658add0462 0x1a6c29480010eba) (w 0x17d409786130276 0x16ee03d85d5061a 0x16ec65f82311225 0x14a40008b7f0256)))) (q (q (q (w 0x4ec097869b0c26 0x1754001830d0bea 0x28fc511430d80f6 0x1cc10b8d090872) (w 0x16545b48043007e 0xa7c55b86e30f02 0x204c2fa812f0c26 0x5ac03d85d50d62)) (q (w 0x5e43c286dd061a 0xd722ddc231059e 0x17d403f83e90852 0x32fc0b18613025e) (w 0x5ac03d85d50b76 0x8c4115858680ff 0x1fc16682cb15ba 0x3ec134812680ff))) (q (q (w 0x17d46a7812f0c26 0x1ec2ea8245047e 0xb2c0bb807f0002 0x40c5cf4163859a) (w 0x418687db0f02 0x5dc03f80dd1a9e 0x58e0b182cd0596 0x3f409380ab01b1)) (q (w 0x58c11e8a8f0c26 0xc3403d85d50596 0xec206cc07f0002 0x4a403986d50a72) (w 0xfa43ec81030852 0x2cac3c08653037e 0x1b8c09785f50fb6 0xa1c14586130fa6)))))) (q (q (q (q (q (w 0x5c06c82891486 0x1ec2ea807f0002 0x1b6203fc30d02d6 0x1b7206cca571612) (w 0x1b0c0d780d90892 0x1940398653158e 0x1f6c58f8bfd0f02 0x4d42fa861301fa)) (q (w 0x1fc07a869b0276 0x1ec2ea816b061a 0x85c000407b8d62 0x166c19c8a7901ea) (w 0x254464486e10876 0x1ac406c86dd07d2 0x2ff4000407f820e 0x1b5420086e281fb))) (q (q (w 0x58e1fe811d052a 0x2e7a0b5c07b111d 0x58c0b582891662 0xfc02286c306ca) (w 0x175405f878100e6 0x2b145fe81270252 0x1fc36b80fd0fb6 0x2dfc1198dde80ff)) (q (w 0x3dc07a80010f02 0x1fe03f80fb01f2 0x3f629781fd0491 0x1e7203ec07d1a69) (w 0x2c2c2fa416383f2 0x8ce1b4843482d7 0x1f4a134c23f09f5 0xb52186c285050e)))) (q (q (q (w 0xc34165435d994e 0x1ec0b5430d92f2 0x2f3431b812882d7 0x100c21a43b19742) (w 0xda436a85a100f6 0x1fc30983b10baa 0x194329866f02d6 0x100c13f407f8002)) (q (w 0x1ec13584350dc6 0x17520b5c3690b42 0x1a6c36a816b061a 0x2a0203fc00100fe) (w 0x16543ea416b80f6 0x9fc14586e284ff 0x194c25482cb0daa 0x1ec51386e284ff))) (q (q (w 0x184c34d81b1034e 0x13ee4f985f48893 0x2c7c36184490f3e 0x1ec35885d500d2) (w 0x1a6c0d881a700ca 0x1ec1d884fa8893 0x69c34d81b10892 0x19403f86d704fe)) (q (w 0x19bc5e98ca70002 0x6c444d407f8ca6 0xc34329866f0d36 0x1fc478807f0002) (w 0x12a45e9866f02ca 0x336a03fc6db0ca6 0x5ac329427f80c2 0x12020b5c07f0442))))) (q (q (q (q (w 0x2fc44185530602 0x6743c08c4918aa 0x1e943ed8bd50326 0x153c03f87c9059a) (w 0x5ac34d828b0a8e 0x11bc273430d8002 0x7c44488baf03fa 0x4145854701ba)) (q (w 0x1b7c21786d48763 0x2f4c370859b0762 0x1a6c186807f0952 0x1e32186c65302d6) (w 0x151c0c9819d1572 0x8fc3e982cd0763 0x1a6c145830d0486 0x1fe03f800102d6))) (q (q (w 0x194c2548bd306b9 0x5ae03f86e30b2a 0x1fe0b5807f1949 0x151c14789531859) (w 0x1b74203800082d7 0x8944a3400180fe 0x151c246889080ff 0x13a41c98bb2861b)) (q (w 0x12b416a435d916a 0x112625685b28727 0x5e05a80170cc9 0x353a27dcd450d49) (w 0x154e16682cb02ee 0xb522c3c2b90fd5 0x115c09345b38956 0x4ac5908c968b77)))) (q (q (q (w 0x17541e48c968bab 0x2b8231bc12b0bab 0xd641ad866f8612 0xd6c337843a8d87) (w 0xd14178466f86b2 0x1b745c98a1505e3 0xff42b883d307ca 0xc0c2b882f0868b)) (q (w 0x1ba41ea86dd05e3 0x3c41a287a10852 0x4ac09486cd0166 0x15cc1af86b90c6e) (w 0x3424214463787fa 0x1b5621d86b90822 0x1ae41ea8c210851 0x102c0f281048db7))) (q (q (w 0xbd421387050f32 0x49c4fc86cd0dd2 0x2cc05b86790dfa 0x69c25a86cd068a) (w 0x1b5431b86db0dba 0x10ec3d083e70bfa 0x13a1a2c35f0d72 0x3c4079868f0516)) (q (w 0x163c0d386b9068a 0xd7c37486d50c36 0x2ac44c88076868b 0x30043fd85331702) (w 0x34fc529839102f6 0x1ae40278285050e 0x84214858f034e 0xbc43664287824e))))))) (q (q (q (q (q (q (w 0xa1c34780f3096a 0xff42b981270166 0x1b6c36e86e90c36 0xfa421d86d50c6e) (w 0xa1e1af83450852 0x233c17a89e90cf1 0x10ec36d86dd0dfa 0x12d436683e90bfa)) (q (w 0x1b540828845013a 0x273433c42f18086 0xbd42138705119a 0x1d401186cd0dfa) (w 0xa1c09082f1104e 0x1b6c36e86e90ae6 0xfa42fe843b0c6e 0x1bcc1af83450852))) (q (q (w 0xbc636d843a850f 0x1bf44ba8a290d99 0x90c1cc879a868b 0x240c0d34427834e) (w 0x19e41a286dc8c6f 0x109c69f8637046a 0x2bdc36a81a705e2 0x23a419783e90bfa)) (q (w 0x1c121a2c43b0d72 0xff40798643131e 0x2f2c38244278dd2 0xbc421386dc8c87) (w 0x8fc16582850d1e 0x186c21d8345034e 0x243c23d43458daa 0x15741458565112e)))) (q (q (q (w 0x2f1469f82310596 0x226421d8ad11282 0x190a213c941178a 0x109c33c80b71282) (w 0x10a420689510bfa 0x1b7421d86e9068a 0xd7c35c828705e2 0x85a143c6f3034e)) (q (w 0x89434042f1846a 0x63454a43458d26 0x19444d44278fbe 0x55c24d882c88f7) (w 0x2b743fd82ce8abb 0x14541e24643846a 0x1c14498870a8db7 0x15da3ccc5950b26))) (q (q (w 0x25c56a479d8d76 0x6e40df896a812f 0x5dc0fe896a8f77 0x1dca3e4c2cd0596) (w 0x154a3e9c4d702f6 0xa54139897d10a6 0xffc35947fb81f6 0x3ec02780090026)) (q (w 0xffe6ba82950a6a 0x204e4b5853d1719 0x2c62416cb0b1af9 0xb0417682770926) (w 0x15c429a836b0072 0x1aec55e8d750b02 0x22d424988dc8073 0xe427d436b9236))))) (q (q (q (q (w 0x35d429a87a106d6 0xe601a8abd0d76 0xf94385803514d9 0x2a6438283e71afa) (w 0x10ea1b5c65f157a 0xdac01c488f8822 0x72450788528073 0x1e340bb898b031a)) (q (w 0xb341658505042e 0x15c429a88e9062e 0x1aec3d0879d081a 0x1e7655e8d750516) (w 0x1e843ce836b09f5 0xdae20886bb157a 0x10ea01cc03909f5 0x246a1b5cabd06d6))) (q (q (w 0x35d401c86bb0e2a 0xb323cec36b157a 0x212e20483971096 0x212c45ac7c91169) (w 0x268c1b5879d092a 0x35d429a80390516 0xe632f8abd0d76 0xffc30e84030465)) (q (w 0xb42b885df0282 0x35d432c8aa90e0a 0xe437a86eb157a 0x21444c98a88805b) (w 0xd41ff861d0806 0x1bd43758abd0a6a 0x100c53f436b8072 0xd7c14a861d07ff)))) (q (q (q (w 0x1c1424687d30ada 0x14d40c58c4106d6 0x1bac55e8d750ae2 0xdae01680390dea) (w 0x1f4c30e835f07fd 0x2a9c2b6896b052a 0x35d42b88535091a 0xe437a86eb157a)) (q (w 0x1e765a88a8887ff 0xe437a88b786c6 0xb41ff87051aea 0xffe14a8da2805b) (w 0x100c09c802d0869 0x14d41b583ff0c3a 0x1bac55e8d750ae2 0x22d2016c0390dea))) (q (q (w 0x13ec553828b0a6a 0xb66ba8abd005a 0x10d21b5c28b0599 0xff401c86f50ae2) (w 0x22dc38246eb805a 0xe437a835f09ae 0x15c421a8d75157a 0xb41fe80390dea)) (q (w 0x14d43c682ca916b 0x35d427d8abd0516 0x22dc159865e916f 0x13ec01c86f50ae2) (w 0x6f411985de916f 0xff43dd8c410e0a 0x22dc0c588b5005a 0xe437a85711aea)))))) (q (q (q (q (q (w 0x1f2462a47bb89f6 0x22dc0c58abd0516 0xd623e4c4fb1aea 0xd7c1b18a8900e2) (w 0x1f24239846b0dd6 0xe437a84b70392 0x35d445b818b116a 0xb2a239c7bb02b2)) (q (w 0x1eec2398705061a 0x2af46ba84fb0516 0xe41e086f488e7 0xd4239802d07fa) (w 0x4d41ff8614805b 0xa3c1498812806b 0x154a01ccabd1aea 0x1e32239c2cb03e2))) (q (q (w 0xa2c2b8853505e2 0xb2a178cabd1aea 0x1bae55e8d750516 0x1bac0f8855305e1) (w 0x1bae55e8d750516 0x1e40bb830d0391 0x14f42e082cd0aa6 0x14d41458271005a)) (q (w 0x35d455e8c490316 0x72442786228393 0x6442be8c490306 0x2af46ba80650b02) (w 0x27418e41c98dd6 0x1e360f881eb0dd7 0x309c03a83010ad9 0x16640c5849502a6)))) (q (q (q (w 0x2af429a80391026 0x7c4016853d0d66 0x16666ba878d03c2 0x15c403784890bad) (w 0x13ec0d8802d0a7a 0x12262c081910392 0x11c2eb8531184d 0x51c3d4818d00d6)) (q (w 0x15c429a81b10912 0x16040c886b30afa 0x14f46ba81c909f6 0x27dc3744489805a) (w 0x8dc6be84890a63 0x166411c817702fe 0x884016853d157a 0x8de3c68d7503c2))) (q (q (w 0x1ba2244ca810dd1 0x244c0a4459992da 0x1e360f086b3031a 0x175c13b803516e1) (w 0x18e43f3806b04e6 0x2af46ba85710a6a 0x16040c8802d0a7a 0x1e3448981c909f6)) (q (w 0xb429e8d7503c2 0x20b4374478d846e 0x123400c803501de 0x5ac3f385c10242) (w 0x2a4c0f5827303ea 0x3bc18b88c8806b 0x1ea646d807682d7 0x35d429a86eb0069))))) (q (q (q (q (w 0x13ec2c08191157a 0x1e3433882370392 0x111201ac02d0a7a 0x524107806f1902) (w 0x2af42be853516aa 0x1942c081910d66 0x14f43c681c909f6 0x9740c68183005a)) (q (w 0x2dea11bcd75006a 0x1942c081910afa 0x72401a818309f6 0x30bc0b089a6888b) (w 0x123448787d3041e 0x4422286e90962 0x2af429a823703ba 0x62c016853d0d66))) (q (q (w 0xd66ba803504ba 0x11e2023c0470695 0xe43e98047121e 0x2af424684b10a6a) (w 0x80c1f1891682c3 0x42407786ed0072 0x2af429a8221044a 0x2e1c3ed86390032)) (q (w 0xb429e81c909f6 0x35d407d80350fbe 0x77410a867083bb 0x229c01182c30442) (w 0x18e403785d7035e 0x6443ef8b870fb6 0xd42b880650b02 0x14d42be81c909f6)))) (q (q (q (w 0x776016853d1aea 0x80c4a8840d0ad5 0x14d408480ef0072 0x3ec016853d0d66) (w 0x77438c8abd1aea 0x15f42b88535114e 0x1bc2eb81af0032 0x1945c387db0c72)) (q (w 0x14f46ba80350fbe 0x13ec2c08191005a 0x3ec30a40398392 0x175c01c8127026a) (w 0x2e1c3ed863900de 0x72427d802d0a7a 0xe66ba80350fbe 0x1acc09884210c29))) (q (q (w 0x9bc43185c083bb 0x15f42c0853504e2 0x5842cc420380ca 0x35f40ee820304ee) (w 0x72427d80350072 0x2af46ba85710a6a 0x16040c8802d0a7a 0x6c440886e8806b)) (q (w 0x35f40ee82c08073 0xe413b85710a6a 0xa2c27d82630073 0x14f42c081911aea) (w 0xd45c58abd005a 0x4b20b0c02d0a7a 0x15c457f41c9970e 0x2f2437442038b02)))))))) (q (q (q (q (q (q (w 0x7246be81dd0406 0x14f429a87df02c2 0xd42c08191005a 0x35d414584fb04ee) (w 0x97401c4161957a 0x35d414584fb02c2 0xb429e85810322 0x3042134039957a)) (q (w 0xe40e48ba1025a 0x14f429a816104be 0xe66ba8035005a 0xd4016853d1715) (w 0x14d46ba803917aa 0x35d40c58d1882c3 0x8540b387e68393 0x59c5c1420384e2))) (q (q (w 0x80c1338a85042b 0x14f43598bf10392 0x35d401c8bd5005a 0x1acc10a41c98a6a) (w 0x2af40e487330c72 0xe45ea802d0a7a 0x2a9a101c5351aea 0x309c4878dd7065e)) (q (w 0x75c1018b8d092a 0x14f455e81c904de 0x35d401c8bd5005a 0x15c42df41c98a6a) (w 0x229446142038b02 0x83c3d183b30602 0x2f54258848d0ada 0x2c2c16584fa842b)))) (q (q (q (w 0x35f42c081910dd2 0xe40e4867102c2 0x8520e4c02d0a7a 0x2af40e48215921e) (w 0x2f54016853d0c72 0x72629a8d750072 0x35d429a81dd09f5 0x35f4016853d157a)) (q (w 0xe4165816182c2 0x40404b812c83bb 0xd429a81dd0392 0x1ba204bc0391aea) (w 0x5fc0bb89f70406 0x2d24429818b0022 0x72611085350202 0x72431c82150911))) (q (q (w 0x14f455e84fb02c2 0x2f542c08191005a 0x88429a8d750072 0x1e746ba4161812e) (w 0x212c4d4838a8393 0x124c4cf856b0116 0x22440fe8d630036 0xb342a987e7061a)) (q (w 0x1acc0c5812b0252 0x25c01c8bd5006a 0xb429e81610ff6 0xd0c29a8abd1aea) (w 0xbc404b401b8392 0x113a00dc01b02c2 0x1154298402d88aa 0x1c5431a403588a6))))) (q (q (q (q (w 0x25e24685228073 0x28043194161901e 0x145c05984b50886 0x78c2d48639072a) (w 0x7261cc81e116fe 0xb520eec01b05a9 0x145c1e242038e2e 0x23a211bc2d5042b)) (q (w 0xbd42204263944a 0xbc66a3869a84cf 0x722025c32d0095 0xe4c0c841c981a2) (w 0x15343b74301834e 0xd2e1588380865f 0x624197438b85aa 0x1df422e890f13fe))) (q (q (w 0x72410881d703c6 0x6240c688108313 0xe2a0c4c1c903c6 0xe2c32e4393834e) (w 0x280432d438b834e 0x19441ca81910b0a 0x197c32986551326 0x1ec4b644418a9a)) (q (w 0x9dc00d80e3042a 0x11040d3854d17aa 0x192c25483928883 0x110600d84410fe2) (w 0x1b7410a87170715 0x190a1c5c01b0882 0x78c0c6838b11fa 0x40c06a81890166)))) (q (q (q (w 0x8540ee41898392 0x22b415a86f28393 0xad60ed8a86842b 0x1c0a1c5c50f0e5d) (w 0x2282220c68d0a76 0xbb2222c16f0eda 0x113e1c283790d5a 0x3422244c8250d59)) (q (w 0x19ac33684fb839a 0x5c44298c408a63 0x2d45a886488ad7 0xadc32882b70b33) (w 0x16fe2a389928b53 0x18aa2ccc5990ca1 0x244c0218add04be 0x4ac11a864d016a))) (q (q (w 0x15e410b82350432 0x56441587b48b83 0x18ac2ad80f90f36 0xb3c56b86830d0a) (w 0x17040688bbd15ba 0x85c11a80b50c9a 0x1f0c31545c18af2 0xa2c32146498d0a)) (q (w 0x32c324864395ba 0x15e410b80b501a2 0xacc2e081270b82 0x19b22e0c34b0af2) (w 0x16a405a866516a2 0xb542ccc5990b82 0x17063da8adc8b53 0x5bc60f819915b9)))))) (q (q (q (w 0x8d41678027042e 0x5644154649842e 0x3692013c0270c92 0x6f40db8add1356) (w 0x19264bf8235059e 0x85a326c9911b49 0x264445046518c92 0x85c11a8a651ac6)) (q (w 0x8d432680270ca2 0x27fa013c027042e 0xb3c0b7864d8332 0x86410e8add03e6) (w 0x9e0138217046a 0x1946167816f05ed 0x1932375c7a70591 0x2b741678a2103e6))) (q (q (w 0x3c408c41f3846a 0x14ec684833904b2 0x2bc36982a91612 0x31341ef83e511d2) (w 0x36940cc817b03ca 0x2b7417b865104ee 0xfa434286ad046a 0x64415980270d8e)) (q (w 0x358c0e782170b32 0x25fa013c21717de 0x85c11a80270ca2 0xb3c0f98a06804f) (w 0x9e10b8235004e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,12214329398),(13,1982587),(14,133605495595214),(18,14429921343),(19,8855306452375530635342),(20,106115422945461),(22,36574175502955779451183151),(23,869296994879168658),(26,9334845201358951080026),(28,1085498366912643248),(30,2028404386284037923462673126735878),(35,14027415695),(37,1126032961777017002),(38,1071971074416402571),(39,1126006572088516762),(40,9335174031210079281335),(48,1139534415615508633),(54,132505043869835),(61,14362001441),(62,63173532118714787510231183),(63,4464404833902378016800),(65,9150666025084814098529),(66,66498631664601462463430801),(67,138554573062273),(73,139104127246507),(75,16980517059),(81,9335178534808968667314),(82,1135043461982617789),(83,136355885326525),(85,869294244422115472),(90,516155),(93,6752206471942394576920),(98,100616656593031),(100,9150409292967616389217),(108,1085491218274820249),(110,9150454358654328406168),(111,702645114417717281),(113,549504033309073455),(115,7674534668429021003916),(122,117660630597718),(126,1103487474238668968),(127,5111761478491907553588130760482848),(132,828755250638954631),(136,75264524673638461812965552),(137,136355683680375),(141,517946396499173414),(161,968376736504135827),(162,576523981604839483),(163,74960559017599351705911430),(164,873792345753075846),(165,873796743799586950),(166,124804368777350),(167,20771641885501191638727450233615540258),(168,873791246241448070),(169,873793445264703622),(170,873797843311214726),(174,107214464712872),(176,16980140143),(177,136904768463029),(180,6862891440529069260833),(181,66800678679089828448092308),(185,864776900026572833),(186,136355079839911),(196,1121499123834839191),(199,102266125508746),(200,507950),(203,130304208887976),(210,30409133081970023036149760904057323546),(211,1572993),(213,5276264235127957438502),(227,1089977221353717857),(228,1089941485950525502),(229,131954281685136),(230,1013426478418354370),(232,74962256122560483807133840),(233,9335178504020361101482),(238,1089941486487584830),(244,837769598330101906),(245,1089971177462849682),(246,1089973376486105234),(249,1121502422369722513),(251,76171514204273408931684519),(257,1080934287501344830),(259,4722915988552020377655),(260,517946396499173398),(263,1139548161054744764),(266,1080987069696835665),(267,136352395354240),(269,105565599522880),(281,4722875442960026304529),(283,8928800659505318387774),(293,76473782548160517324259532),(295,623996740321928747607938793624),(296,14362992779),(298,132506252443793),(299,5132066197312469211528637899882534),(301,549472143847800858),(305,1121520015293784209),(306,6789199049178161004692),(307,35667554893689309088047126),(308,1121529913448865973),(309,4612194978517701885969),(318,9335178534809304211644),(319,1139534413803233425),(320,477901379161649354257208656018),(323,1080934836585889873),(328,12416393279),(342,132506990543024),(345,869295341987176495),(346,1094475326912929942),(349,9224457535220816101549),(355,1013428127685329041),(360,6715263404610951700495),(361,5071204093573932203134266942660634),(362,576527830432464958),(367,4722875449008146145360),(368,70375254392864),(376,963875881091596310),(377,4353868498392762998809),(379,1080970025790406800),(381,1013431425213636761),(382,70375254491216),(383,968389382431228047),(384,864758206584119358),(385,64877025083414),(386,680108420758126662),(387,1085498367919333575),(390,1139543209426755765),(392,139104395796656),(393,53198934853679317580349574),(398,12013748371),(399,138553498763357),(401,9150454359204419666040),(403,113263389532298),(404,549489738181656602),(405,62128917176352),(407,1085491767561003178),(413,990878239617589387),(418,9150449853946866901047),(419,495439944778039310),(420,495439394686681102),(421,12885418031),(423,1116998272919207993),(427,113811735650449),(430,5132068673496956385384742384001202),(432,138553566240924),(437,139101174456496),(440,1139547611231699126),(441,1121520016300826818),(442,954878033860771985),(448,12885426239),(453,4722915988552222040126),(456,136902151110825),(457,864758206584176687),(459,1013426478418247825),(460,1949883),(462,12349530259),(464,9224466535823403532434),(465,133055135768722),(469,16107815023),(472,626472922447491476327232839853),(475,927843786075037774),(477,8892402623948336414896),(478,581027579957010454),(479,4612217506412718727230),(480,53332488495136),(481,62128916791313),(482,16241320050),(503,5132066197314019215469570044534936),(505,563016481593212990),(506,4501419935184466886730),(507,43434870185999),(508,4722915982503162921015),(509,1121530463943147702),(511,1139548157228957853),(515,1974459),(517,100617260548239),(525,138553499295900),(526,702640713217318928),(528,1139548157698859165),(529,3800466176182080364561),(530,4501537040870077489214),(531,75566792792319195054489739),(532,138555110064257),(533,463918595744325646),(535,4722911481653858361406),(536,7600896313670597615674),(537,65427452067872),(538,576514084792041504),(539,4722897968104921849903),(543,6936818046562083356826),(544,138550948356198),(545,80273610948710),(546,5132066196405848931071673605955753),(548,3800308532600855978026),(549,76473782548160516183359676),(550,8596714223584733315110),(551,8301989711202957271118),(552,3800470679781707800623),(555,819741454247182390),(556,837769594638655542),(559,76473450434695301386748073),(560,9335169527061702779069),(563,1135039062526664750),(569,106115490013355),(571,130857723052202),(573,644071375254192175),(579,132504104689837),(580,130855843946574),(581,4501550554418611232830),(587,414381199000559645),(588,4169459600052776476686),(590,5132066196709334836635984031096977),(592,13892788359),(604,37783396492999086425514076),(605,864776896872423488),(606,1094477526070542490),(607,4464621031976145002543),(608,128103306305670),(610,9187582063123187466448),(611,1121530463741477031),(614,1085498367650832557),(616,1085484072456175761),(617,74962293209714411527741616),(619,139104395854000),(620,963883582840430656),(621,16174760059),(624,136353267245134),(625,1121529912039489715),(626,1139544862452629714),(630,76171514204273408931692711),(634,4722875446807511826479),(637,9187491975185640734877),(641,9187564022333110149301),(642,1139547061408506029),(644,968387181864468627),(657,139104396083395),(660,12550643847),(664,75263934260707022521090102),(667,138554706968699),(680,309520677302424753542518931503),(681,106115490021547),(683,563013731606028348),(684,74960485190063720978194496),(685,1139547610023583938),(686,9335169526511745499309),(687,596759038582105025218346549442),(688,107212048482320),(689,66526963695648),(693,75564763641458391331954842),(699,1139543211977187522),(703,14429569159),(705,6973445756352400326703),(707,549504033107746878),(709,623997346519066691626903617670),(710,1126032412826509485),(716,639039),(719,4722897970854976249918),(723,8265069192107898028065),(724,576527830432464974),(725,9335151513211875467458),(726,1126030763894612138),(727,10336018579),(728,1085491219483205826),(729,4722915986902283313214),(730,1121523862846480534),(731,1080944184179867760),(732,8892402627797768069296),(733,819741453911638070),(734,9335147008512400974026),(735,16980238523),(736,1121502422369738918),(738,7932942210597533524001),(739,702641815480746012),(746,114363102060686),(755,684627416971264024),(767,968379483135492160),(770,1116972981198831736),(785,1139516821147680944),(786,133605763907630),(788,6899902018972895789110),(789,837749804301860922),(790,1085491219147604166),(791,562985691509096496),(792,10335953035),(793,927821796849270862),(794,8892402621749313159344),(795,12349448321),(796,80273610948698),(797,1008886590141939808),(798,544971292731129894),(799,9334921798841869369497),(800,68725987041312),(801,136902151200951),(802,1135006073687965820),(804,9187347845702302875793),(808,1080970025790398608),(812,139104395952309),(823,1071980420332642446),(826,53332488495133),(840,9335169526510873321666),(853,8117436682278578323596),(855,626456299680560257235109888134),(865,1071978221309386894),(868,136353804820632),(874,8855450579656489574512),(876,1085491220019953817),(877,16241320039),(885,58337459990925591380901914),(904,105562780868657),(905,131953878491194),(906,14832771266),(907,1966191),(909,1117015860474355808),(910,113813211979918),(911,864770299802632225),(912,118211191783577),(913,62871669594184056575180936),(914,72542633271594241220935736),(915,508963937799643153),(916,73450545544810724404510870),(917,1080943082252017745),(918,842273745699758214),(920,1523758),(922,137454927315139),(923,76171477315281164759916679),(924,9297843626821280489496),(925,475412500584520231465588883470),(926,1080949679992873053),(927,8855301932278463569979),(928,10268819591),(929,132504104665233),(930,990898032504709268),(931,12886425663),(932,4868253717376874633415327058616358),(933,9335169527061703049402),(934,118211392749703),(935,16644751479),(936,76473708765680674348269762),(937,136353804632183),(938,16644489335),(939,9335178535359059796149),(940,8965991420966902775942),(941,118209782169742),(942,106115154485405),(943,74962293209714411527602344),(944,9150679559528296947890),(945,34156212980577554080808998),(946,70424282919606135317520431),(947,36574359983911165934223398),(948,1085473625350701102),(949,6973418749048488607773),(950,9335174031211018723497),(952,936852637952909448),(953,139104396050640),(954,9335178533711000649930),(955,4722915986902954262575),(956,14429659278),(957,14429667481),(959,84672663699510),(960,963850593868234838),(961,4722659249834732945440),(962,132504104657065),(963,9335043399328464011404),(964,16912957563),(965,8265069192108703334433),(967,8855446047466539458593),(968,8855256877040736411698),(969,1134987379708313724),(970,864771402066083904),(971,837755852756664378),(972,1089994813539852402),(973,9298028310144627409052),(975,1139534414675984537),(976,1139534415615557826),(978,1139548159443738797),(980,1139489880159633542),(981,136902151151773),(982,6825826766117115576342),(983,113809789468807),(984,7084252354570109820987),(985,128107467563142),(986,103916131229862),(987,963875885588340800),(988,819735405792378934),(990,44131105699797613446176793),(991,9150593972441799458873),(992,1121496924475826326),(993,13892796555),(994,13893066891),(995,8301854572422441320502),(997,133055739748507),(998,9335178507319298637978),(999,14429937811),(1000,1089994267609227360),(1001,139104395853993),(1002,4722929497701635285054),(1003,53332488495129),(1004,123707273191543),(1005,12550611091),(1006,16980492475),(1007,12550815883),(1008,864771402401169472),(1009,614090803336724210853124178064),(1010,106115490029747),(1011,102814740168794),(1012,14430003350),(1013,864758206584176702),(1014,12886392895),(1015,1117025761380720704),(1016,1089988770453708864),(1017,702645110793838625),(1018,2048111),(1019,1139547611231699122),(1020,819734300173066256),(1021,1139548157631750301),(1022,136355548946544),(1023,68009899673635630839889984),(1024,138555109933185),(1025,136355549806721),(1026,614090803299299220424373952544),(1027,132504104575133),(1028,139104395731117),(1029,1135039057694302232),(1030,563014832191553595),(1034,133047752777811),(1035,1134992872366907451),(1036,837770146475106442),(1037,837755299443515453),(1038,1134992872366907438),(1039,927847083804196911),(1040,113262583472192),(1041,80273610948654),(1043,1080966725309087856),(1044,121508115734677),(1045,11275657350),(1047,16242098295),(1048,5071186776923222093738939330715686),(1049,76171514204247570341306537),(1050,9335174003719671251113),(1051,113809789468817),(1052,35666521691354353029660697),(1053,576529479699906619),(1054,4611978786491785805853),(1055,968374534997622918),(1056,517946946456313882),(1057,1116998273120780461),(1058,102265051635847),(1059,100061598310439),(1060,1139547611231690946),(1062,1080980472493310064),(1064,508960090381475872),(1066,35667554709024130031992854),(1067,9224444017824461439114),(1068,6530642832140206915598),(1069,1121502422503882887),(1070,55617118538808251510825103),(1071,851281496925184168),(1072,55616786497414924738887814),(1074,4722915982504236867646),(1075,130855844044939),(1076,1990897),(1077,4464503913093844484121),(1078,1126033510593151158),(1079,12214788186),(1080,5071206589102080577119488617930774),(1081,4888650045273050160951217225138208),(1082,1116998270905163831),(1083,8965991419317903925386),(1084,35667111987164711735386134),(1085,133053121708095),(1086,12282175630),(1087,1085484072456282306),(1088,33249260347934903093248014),(1089,13892763783),(1090,1139543212044034234),(1091,544971292731113504),(1092,139104396001450),(1093,12483256422),(1094,554655172902083275097735888928),(1095,139103322112157),(1096,1139548160517415093),(1097,62266395009596707683442736),(1098,4169401060405050613785),(1099,12483657899),(1100,136355885498548),(1101,463901001410535438),(1102,35666521691353802938302489),(1103,9335133471322756522128),(1104,8929061902373466046630),(1105,517963990765592601),(1106,132505044328583),(1108,5608490317826732245016),(1109,8929061901821495361670),(1111,626473226671365895974666510530),(1112,8375353294700285845542),(1113,7674638260566769148044),(1116,1080943079768596527),(1117,8928800659505587011646),(1118,8966086007004907929750),(1119,4464621029225755320337),(1120,105563317329944),(1122,864774697849143329),(1123,9150670551779622125775),(1125,4280162589091381600311),(1126,1094477526070509718),(1127,100617260548230),(1128,1085491220020101314),(1129,1013428127551553686),(1130,9150670558927856992456),(1131,70375254491168),(1132,114363102478478),(1133,2072783),(1134,134703866249410),(1135,563003285842698272),(1136,123709488201922),(1137,12282126470),(1138,968389382498336903),(1139,9335169500120043937965),(1140,136904298823874),(1141,1013428127685796034),(1142,1116998273120706712),(1143,72543149884003947343372326),(1145,1204366),(1146,12953493680),(1147,1080966173405634672),(1148,12886392878),(1149,62871522186868501603516555),(1150,1139516821147566234),(1151,85768752554011),(1152,9335174031206992150696),(1153,12953518253),(1154,8265006121922442952737),(1155,1008889889078911009),(1156,15101296841),(1157,139105000063189),(1158,7084391982655930638369),(1159,1982691),(1160,35667111987164161644027926),(1161,101167351849095),(1162,1013428127887097976),(1163,76473782561663618685304988),(1164,968380584526274698),(1166,4722929497701635285051),(1167,138553499295945),(1168,133602675793983),(1169,76473561164692741804105885),(1170,13892763787),(1171,9335174031211018780849),(1172,553978492321464352),(1173,67626475421728),(1174,118211594494102),(1175,1085495067438088337),(1176,1121528813466951794),(1177,1094498968359362743),(1178,12550643862),(1179,123709823754385),(1180,36876480659243698424832029),(1181,7584211006),(1182,4612217503663067455550),(1183,4501523518525920698394),(1184,16980533486),(1185,4722915988552020713534),(1186,7084369463005371957271),(1188,39881018436209064592321533521221615678),(1189,66528239034471),(1190,616567288468406004137118326952),(1191,9224444023323630477517),(1192,123708749922457),(1194,16309403835),(1195,1139544862452711644),(1196,576525630872182843),(1197,1116958684795871261),(1198,136351925100664),(1199,4243043903368260198426),(1200,9335178532060927746253),(1201,1071971074416623761),(1202,13892763793),(1203,1121528814205796521),(1204,4722803382616336891921),(1205,1089970077414260850),(1206,4722875425365692899360),(1207,576527279737069624),(1208,86321730297995),(1209,1089973376687325319),(1210,1071974373018689738),(1211,8929192518855072825478),(1213,11879637126),(1214,139101174431901),(1215,1121502422369714342),(1216,131954281152575),(1217,13892796561),(1218,9335178535360469106861),(1219,103916399648918),(1220,4353697344013394558998),(1222,968376736571383955),(1223,1990894),(1224,1990863),(1225,2048207),(1226,531478088182710294),(1227,1013430876666085521),(1228,113809789468811),(1229,76473745663655377353769117),(1230,576529478290464848),(1232,16779157731),(1233,2048241),(1234,137455330025667),(1235,9224444023323630379214),(1236,123160135016604),(1237,1094475326778867880),(1238,596759038729620383174513614880),(1239,563016481593065532),(1240,14429904959),(1241,1085492319867273425),(1242,4722915986902752960559),(1243,136905372475561),(1244,1135007169977966695),(1245,118210050629785),(1246,4169450602749730758703),(1247,101167352135848),(1248,123157517099104),(1249,4243165518152532975645),(1250,117661704511693),(1251,7158165463545855164550),(1252,131957033336999),(1253,4464404833902377828377),(1254,531472589483597849),(1255,1085491220020125890),(1256,1139547611231781084),(1257,9224471048769685340372),(1259,16912441446),(1260,38688024583653881836445721),(1261,1135044561695826115),(1262,9187564039927443767453),(1263,138550679920694),(1264,1135020364452995150),(1265,1085497266461343889),(1266,118207633956927),(1267,1139544312227045589),(1269,15101239504),(1270,1126006022265520285),(1271,1085498367919128681),(1272,9335174029557926109352),(1273,4722659247085215547417),(1274,576527830432464955),(1275,139104396050608),(1276,1228939),(1277,968374534997680271),(1278,1094478076094898330),(1279,98968060395688),(1281,8892393620597372199057),(1282,1139547611231690973),(1283,101167352135857),(1284,74961296842296065633665086),(1285,4722915986900672561199),(1286,4612122903329330561056),(1288,1085466478122246234),(1289,1117025213571768520),(1291,120956816359563),(1292,124806851911818),(1293,106114483200145),(1294,968387179649851526),(1295,1728663),(1296,106115154387089),(1297,8117522241875204046988),(1298,123708816728209),(1301,4169428084752130891790),(1302,8929192518855072825487),(1303,41377089679486866380473969869543620742),(1304,5792962266562240233496),(1305,118209782104209),(1306,531481386717667350),(1307,133603012305043),(1308,14429692051),(1309,12952510513),(1310,16779190479),(1311,1080981022584717456),(1312,38690090848697359412887599),(1314,648567828726947869),(1315,1116991675178483832),(1316,14429593735),(1317,644071377401937999),(1318,8855121781696299016225),(1319,594278926303804300747912888367),(1320,9298239976027773534337),(1322,100615448510510),(1323,15101141145),(1324,9335178535359059812509),(1325,1139543762806620361),(1326,7084198295981418356761),(1327,13087727702),(1328,133055336538247),(1329,544997684231544857),(1330,1121502422705299632),(1331,136352327721024),(1332,1094477526137757864),(1333,1121520017038917777),(1334,4464621008332886638617),(1336,990878240020308108),(1337,66498742345067553988214924),(1338,4169428079254035374094),(1339,1139532215182966941),(1341,8929061901822569136274),(1342,118211594018951),(1344,508942495779250208),(1345,132504104698001),(1349,76473487157030168680571050),(1350,1135012665723715616),(1353,1089975025887764626),(1355,75566792792319196128297106),(1356,16980517065),(1357,1139547610023477393),(1358,136903627735234),(1359,136902889455769),(1360,136902151110809),(1361,1085495068646342861),(1362,1008911879848984609),(1365,75566792796825545340256426),(1366,86321730314382),(1367,842273746773524627),(1369,139102986281117),(1370,864788446711185552),(1371,12282208403),(1372,1139547611231781052),(1375,113261912449102),(1376,517970588104056911),(1377,102265051594898),(1380,8929061902373466046632),(1382,2072687),(1384,139104597057709),(1389,9334921798840996798588),(1390,136902151209143),(1391,136902151209113),(1392,14832722120),(1393,9334921798839721664636),(1394,139104395821250),(1395,13624287371),(1397,851282596369686674),(1399,7379494858986439647366),(1400,16242073746),(1401,118209849516210),(1402,1139547610023698626),(1403,1139547610023592130),(1404,9335178534809304006837),(1405,9335178534810377748661),(1406,7600635086198767337519),(1408,118207634554904),(1411,819708464736944157),(1412,1013431425616593053),(1413,4169256924873861890073),(1414,819754099772031030),(1415,100063007858742),(1416,131953610121328),(1417,1139543212044009644),(1418,131953610055734),(1419,12214722614),(1420,1139540462862303419),(1421,113261912383542),(1423,12550643854),(1426,9224466514930870689962),(1427,8892199938323725557814),(1429,106114684625049),(1430,106114214731921),(1431,106115490029721),(1432,106115020071065),(1434,7084387477404552478753),(1435,8855364996965891448886),(1436,106115221594269),(1437,7674741834561635860620),(1438,7121294492848293650486),(1439,4464643547774855946295),(1440,819734305005428752),(1441,4169432588351288246319),(1442,7121262966551994310710),(1443,1013430876867518658),(1445,9335137999663073304749),(1446,869296444452053046),(1447,8264965602168368226400),(1448,1695931),(1449,6161707950666083065870),(1451,76171551124784806201032882),(1452,136355616522413),(1453,3837386685927263756335),(1454,1085473625619234989),(1455,9298023808193931870364),(1456,8265109701964690702432),(1457,8154334675674086867080),(1458,1080963973643624487),(1459,75566829861463123251609746),(1460,10537255051),(1461,968389382431228038),(1463,118207634554970),(1465,137455128305850),(1466,8929061901821495361679),(1473,873799495061913738),(1474,1008906378531954727),(1476,1117024662808698958),(1478,98967590600794),(1479,1013422628717961364),(1480,4464404830053214715921),(1481,136355549028442),(1482,968376736503980166),(1483,9150593965844059193473),(1484,837768498281513018),(1485,134703127920821),(1486,1094477526070378630),(1487,56826413423925238221193362),(1489,1008923971993468950),(1490,864793943195304000),(1491,84122774093878),(1492,118209782194321),(1495,1126002723596443818),(1497,121510397894802),(1498,9335178532060927582381),(1499,9224444023323630190764),(1500,123159665287320),(1501,562985691509030944),(1502,1008891537675518010),(1504,102814740168732),(1505,8966086007002491936902),(1506,139101174423733),(1508,2072817),(1509,63228026216470),(1510,10268844167),(1511,118211191447687),(1512,9334921798841533825192),(1514,137451571470475),(1515,968389382431170695),(1517,8966194082950402990227),(1519,9150670557826466054312),(1520,7084252339176946802713),(1522,4169243410226689130510),(1523,102264246067216),(1524,4612231017210392829981),(1525,1080927140004421654),(1526,100615448510488),(1527,136902151168176),(1528,873798944500670602),(1529,1135020364117237831),(1531,10537320587),(1532,123709018431688),(1534,12282183833),(1535,869296444452053111),(1536,869293696008462448),(1537,1126032411886985386),(1539,136355549028454),(1541,1094478076094898346),(1543,76473782579687914745594029),(1544,1013431426623226013),(1545,9150233649832362909775),(1547,837749804301860987),(1548,124806650757288),(1549,842273747646120104),(1550,98967590600871),(1551,810742502202335366),(1552,1139534415615680706),(1553,4888650045273050160951217225130016),(1554,599234917775169005539973841042),(1555,1126032963588931754),(1556,1094477526137757831),(1557,6899911046515666509959),(1558,1139544861982556347),(1560,995413729243398294),(1563,1121521114201645228),(1565,100065759191064),(1566,1139541012885921888),(1567,810742502202212376),(1568,98967590625448),(1570,927840490828922958),(1572,1139516821147631786),(1573,139104932995265),(1574,1139547611231748280),(1575,35666521677843004056191001),(1580,8264843986837359870045),(1581,1008905284121591904),(1582,47153494062834282639663137),(1583,702645114417979425),(1584,810742502202146832),(1586,98967590600806),(1588,14429913271),(1589,1116992771199459367),(1591,38689795484596856615796783),(1593,8264974609920868843616),(1595,1094478076094898349),(1596,299617156619161784526542594073),(1599,138551351009344),(1600,1080969473349263407),(1602,1080969476101775532),(1605,13825335343),(1608,1117027412125221016),(1609,106115489964177),(1610,544992736026566711),(1611,114363102445710),(1613,1126006572088516765),(1614,113812004118673),(1615,10537345171),(1616,833228057832972320),(1619,14362787959),(1620,10537279627),(1622,1126006572424061085),(1627,4464621008333423632416),(1628,1013416579323601041),(1629,86321931640974),(1630,4612230989720387510304),(1632,4538191809097368862745),(1636,1013424829016588441),(1638,1491007),(1639,4464404833902042415136),(1641,4169256928722756698144),(1643,1121528813467697346),(1645,1013430875457790097),(1646,1139547611231649980),(1647,4501523500931586908186),(1649,139104597278908),(1650,1139531664621772981),(1652,9335178533709792370861),(1653,131955220668463),(1654,9150404794861318774800),(1655,8892402623947396743313),(1657,5030488235405966308936566201245728),(1658,1085495067438227601),(1659,7600923328665922953231),(1660,864771402066083903),(1661,133054732099630),(1662,72846488431829688402452620),(1663,1134986277444886544),(1665,136902151209141),(1666,4169401059855294529565),(1668,1121520016233611421),(1669,8892402623948269306032),(1671,4501415414540529975325),(1673,6309281904905026920462),(1674,75566829807402332852404358),(1680,6789217056979600720008),(1681,1139544308938367149),(1682,1139547611231264925),(1684,123153557487675),(1689,138554572234864),(1692,810742502202245148),(1693,4722659249833994739744),(1694,7158178965549248299142),(1695,1080962878159519856),(1697,9335178530960006799548),(1703,98967926169768),(1704,128105185681579),(1705,12214788211),(1708,1139535513248047272),(1710,9224466529224052015272),(1711,139101174407321),(1713,131953543487632),(1716,138548129783824),(1718,133603213631627),(1719,106115422855313),(1720,8855301930079440609313),(1722,16241868923),(1723,102264782938136),(1724,1117024661198004336),(1725,100065759649816),(1727,102266796204086),(1728,1080925489059192903),(1729,3800421136337515962385),(1732,54408008319310178454085665),(1733,139101174341777),(1735,136902151053457),(1737,138552827412599),(1738,927820694115704847),(1739,7600761203479598972961),(1740,9297843639464321851425),(1743,1117024663345487984),(1744,8855139800492855271457),(1748,56826155056903920744022156),(1750,8965959893569615552647),(1751,4612194978517702271008),(1756,16644980855),(1759,131949382230128),(1760,133054732361806),(1762,113262180917326),(1763,131953878589552),(1765,837755302396936330),(1767,8264848490437457002592),(1768,9187347844052834156712),(1770,1080994214576455824),(1771,75566793013019769407094922),(1773,13893034119),(1774,13356040359),(1777,12349530247),(1778,12282110087),(1782,13892821131),(1783,131955757604976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46611a8a07059d 0x96669f859b148d 0x10a45108bc51b16 0xa740db8a648c9b) (w 0x19340f981188e33 0x8c43288119804e 0x31340bd82ce83e7 0x8c40ac81f31142)) (q (w 0x7ce4f086cc82f7 0x194635c81cd0da9 0x19442ca86c109f5 0x21c3cd83df03e6) (w 0x8c40ac802702f6 0x2e2446d842882f7 0x5ee013817b09f7 0x18da013c4fb004d))) (q (q (w 0x46417b44fb846a 0x9e013823502f6 0x4660038c1f1141 0x25fc2e0863713fd) (w 0x1ed4165417b846a 0x164c322422b8456 0x8ac2e0ca4705ef 0x122421d86350372)) (q (w 0x12cc0bd880106ee 0x6e44ff417b804e 0x8d44bf822b059e 0x5ee013817b042e) (w 0x76c2da84c91849 0x281c259821303b2 0x217c53241d9846a 0x25320ecc23503b2)))) (q (q (q (w 0x18d611a8a651322 0x76431a81b91839 0x1b0c011897a83b3 0x200425983770876) (w 0xd5231ac1d9042e 0x16e4267817508e2 0x85c40083770c6a 0x12cc51e817b03b2)) (q (w 0x1e643864175804e 0x766400821682f7 0x5d6013878502e9 0x1e144048bc5172d) (w 0x236c0ba44719896 0xddc2bb843a82eb 0x20245e28c448b73 0x18d60ba80270f0a))) (q (q (w 0x85c328c5930da1 0x140c0dc8c448dab 0x8d43c28add059e 0x9c31a86d30daa) (w 0x239c12c402782ea 0x10a4326889f0462 0x10a414582cb042e 0x8720bac027042e)) (q (w 0x62611a897f0312 0x5d6013864302e9 0x9e0ba8407004d 0x5d614282f70645) (w 0xbde622815d0b71 0x173c09e8bed1105 0x8c6d643238006 0x12f40ca856a8c6b))))) (q (q (q (q (w 0xb6c49946d58a96 0x27f2397c149029a 0x78c10c821f0daa 0x145ed8b9c8dab) (w 0x302c0d885828e67 0x2d4423a86cd0d32 0x9c0d385990322 0x8641108955080e)) (q (w 0x14bc39b458383c6 0x139c0fe80070526 0x87c10c81710a96 0x5c40038c7703c6) (w 0x152c27381fd043e 0x1ccc69e81e30432 0xb6c10f86d512aa 0x160e0f185831266))) (q (q (w 0x1cde25e8d6d0e5d 0x34523b7ca6d0da1 0x34406a87370206 0x160c39981e30a96) (w 0x56c545458392aa 0x15c411189d88e6f 0x24ac446477d8b02 0x71c0d3478d8b02)) (q (w 0x1e661758aa2838f 0x13923cec3cd1229 0x151c1ff44e589ee 0x83e2a2820e87ff) (w 0xcba3d1c54d17a9 0xdfc227432f8316 0x193632681a6889f 0x2e52051c5430145)))) (q (q (q (w 0x12d443347a7800a 0x2ee05d8bec8f6b 0x1fea2d1c5a312d9 0xadc22447bb8a8e) (w 0x8ce2d082328893 0x12623e4c54d1769 0x11c40d347fb894e 0x1d9e252876688e3)) (q (w 0x1cb2064c59d0191 0x12c415d472d800a 0x1d8e15887628577 0x5d2324c6430c91) (w 0x1447141758516 0x20461bb88c6901f 0x284a409c4ad1101 0x1514125482585ce))) (q (q (w 0x20b628b859e8497 0x122a2acc1a70ab1 0x146c2d9448b8a22 0xec60cc83b08b67) (w 0x33ca425c59b1481 0x2c213484f8562 0x3fe15880fe884f 0x692158c3810e91)) (q (w 0x1c446c41a5816a 0x69c160474986f2 0x143c3b342c18572 0x32629080c88ecf) (w 0x1d8a2d5c2e30b55 0x5d40d347638952 0xe2e2cd838a82eb 0x92a409c2b71025)))))) (q (q (q (q (q (w 0xb8c348424b8962 0x33e06785088d23 0x109a225c5450895 0x10e445744278a9a) (w 0xac625782b08873 0x1426120823d000d 0x214e3fb84750b21 0x30621aec28b06b9)) (q (w 0x762147c293051e 0x85a0ecc21708e2 0xa1a0ecc1d91006 0x166c2ee44719826) (w 0x164c2f0485f8bc2 0xa6457c48638bc6 0x23cc020810490cf 0x17040ba829f0252))) (q (q (w 0x2a0c04688f5033e 0x193451083890386 0x2f14630417583b2 0x9c3b4806910c6) (w 0x22063c2806502ea 0x220440483f710c5 0x1940ba8579004e 0x22041fb885e9103)) (q (w 0x194013857902ea 0x68467e4175842e 0xd8426943f7833e 0xb340d08809100e) (w 0x6e45ac48818372 0x8ac0d68b52911b 0x85c2bc85c111ea 0x1da4257878502ea)))) (q (q (q (w 0x2c4a3b4c027111a 0x2f1444fcc1917a2 0x1da644687850ed2 0x186a3c2c03f1b51) (w 0x1a4a446c61f0b36 0x1b82453c68f0b36 0x301c63486e18856 0x764216864d08e2)) (q (w 0x1da401381750462 0x22b610b859b042e 0x31a4457c42b0db9 0x5d41188c07115a) (w 0x764216864d08e2 0x8c63b48217004e 0x1b82456c8af180d 0x15b400e88ad0b36))) (q (q (w 0x37542a28505180e 0x8c412c829d059a 0x19342148471178a 0x10b40ba8769042e) (w 0x5d6013834303b2 0x8d422241d989f6 0x46410bc15902ea 0x190c1678bc5124e)) (q (w 0x8aa08cc175046a 0x1e6c100c201098e 0x76408c864315ba 0x4660838175046a) (w 0x85c0eccdd102e9 0x2722115c2cf178a 0x8d411542318616 0x1a42ee422b82ea))))) (q (q (q (q (w 0x18842ca861a888b 0x5bc11581d90eba 0x8d432182cf0c6e 0x2ae208cc11902ea) (w 0x1c6445082c91baa 0x8d40ad8157053a 0x8ae11581750312 0x8ac04344fb8312)) (q (w 0x6260ba81190312 0x8ae0ba811909f5 0x1c0c27dc06914e9 0x19362ca85e30dc6) (w 0xa1c36e8d830df9 0xf54143c64d0bba 0x10b42bc80270322 0x4640c4822b0c92))) (q (q (w 0x8040ec411982ea 0x2b7411a82cf0332 0x14ec2d9418982ea 0x1c2436e86fd016a) (w 0x285c43b42018d1e 0x8ae5848175046a 0x5d41f285b30d6e 0x1ac41154649804e)) (q (w 0xf943cd87890c92 0xf7c0ac8099015e 0x874419897f07d2 0xf5411a82cf02de) (w 0x4640ba86430312 0x1a3427d868682df 0x2d40b7422b8b9a 0x1cc41ea82010456)))) (q (q (q (w 0x9c32181891442 0x5d20b7c11902ea 0x27c4564418997de 0x5d411a8927042e) (w 0x5bc0c4c1890c86 0x6240ba416f82ea 0x1b5c28d880c8313 0x137c10983cb0d16)) (q (w 0x13b44df8ddd14d2 0x9c257815b02ae 0xacc37886f90de6 0x4640b7818908ce) (w 0x8060ba8235098e 0x8d44df89ab03ed 0x18ea0fbc18902ea 0x5640b384ed146e))) (q (q (w 0x5d411a820103ee 0x5bc0c484670566 0x5d411a8b830232 0x46423382b30d6a) (w 0x8720fbc18902de 0xd0c06a8219145e 0xc0ba8235004e 0x2d42d9420183ee)) (q (w 0xacc34586f10dae 0x5bc08c802708ce 0x1a2a013c2010312 0x25ea100c6f90a76) (w 0x2d3c01342178006 0x25fc23382b30df2 0x8d432182cf042e 0x6240b7811902ea))))))) (q (q (q (q (q (q (w 0x140c0ec402783ee 0x2b744db82cf0332 0x9e0138175046a 0x132a08ccb350d15) (w 0x123c4d384cf1aa2 0x14e433f416f8b5a 0x173c50685e282eb 0x2d042ed41898b9a)) (q (w 0xe7c0f384ee83b3 0x85e4dc870283ef 0x92a115c3450cc9 0x1c94353416f82de) (w 0x142a11ac69f0d42 0x6844e842b3875e 0x6242ec434599ba 0x180428985868313))) (q (q (w 0x1be2233c5ef0bd6 0x1dbc2f944c79776 0x14e437c44ed8d9a 0xa0c34a45038dca) (w 0x211a285c8170c16 0x5d64eb816502ea 0x27fa2c3c4851379 0x1e9416582cd02ee)) (q (w 0x11e40cb84828b5b 0x1f845b48794832f 0x1d2223cc343156e 0xde61b0837917f2) (w 0x1faa321c3d311a9 0x4f417046498702 0x183419184788c9b 0xc8e34f85cf026e)))) (q (q (q (w 0x1a8c23cc4a50d41 0x1b5e6c086cc8d0f 0x14fe332853f0cf5 0x157a22cc4590cfd) (w 0x22afc3ad0e2a 0x95a07ac0f5004e 0x222c21e81650486 0xdc46bf81911832)) (q (w 0x15f42c080270532 0x58a12bc01b0af6 0xa9233dc15908c6 0x13dc4d28a7704ae) (w 0x6c26d85350cf6 0x2b4433a821a84af 0x1b9430a82570dc3 0x1e8453b83fd0a82))) (q (q (w 0x6c29a84f7134a 0x6c27b86e084af 0x1c6621e87648dc3 0x35fc0c88c4d1116) (w 0x2e64013824306e2 0x182c34586e1054a 0x15f42c0867b04ae 0x29dc26d83fd0af6)) (q (w 0x14d427b89a50f42 0xeb448b42578036 0x269453b87a104ae 0x95e00d853509ee) (w 0x13dc4d288e91351 0x95c173801b0a6a 0x371405b8a3489b7 0x11b461b83551afe))))) (q (q (q (q (w 0xf6407a89d308d2 0xfac6bb830f0612 0x136c4cd84951116 0x13dc4d2857b1572) (w 0x95c174801b0a6a 0x244483892885d3 0x5dc15281150436 0x9dc00d89010486)) (q (w 0x14d42b288910442 0xf94110878c822b 0xa943b88904854b 0xc5c08a82a3053a) (w 0xff41f5830f07ca 0x176208ac2e904ae 0x5cc30b869f026a 0x45418a8c4c82e7))) (q (q (w 0x1a6208ac01b04ae 0x1a0a12bc6a306c6 0x1e22152c6c10a76 0x640954115822a) (w 0x123c4b342e9817e 0x173429d85e286ab 0x4fc694811888db 0x330426dc21b1aee)) (q (w 0x8e46bb8d7f0436 0x2a7c66e82770486 0x26944e8849311d2 0x14d408a801b09ee) (w 0x26841f745658f12 0x2a7c54e88e90aca 0x124c29a84f7134a 0x45400d878913a2)))) (q (q (q (w 0x58c18a867a87df 0x337424683ef1202 0x4543c4834513a2 0x10ac37e41158036) (w 0x4544ae41638d9a 0x15961108af287df 0x37233dcc291739 0x7d408b46e1804e)) (q (w 0x289447041f584da 0x1c9625585f284db 0x15ba3aec45516b5 0x270c35947658a5e) (w 0x1dbe1a586528ed3 0x1e823c6c6970f41 0x1e823f5c4110c1e 0x9e434c48178d06))) (q (q (w 0xa7c06e48338c22 0x279c22f48a1804e 0xe2c350445f891a 0x1a72456c21b0d46) (w 0x1832457c5f70446 0x89c1148609004e 0x1d5e0fe87568453 0x18042f0827f0ded)) (q (w 0x1afc09881350272 0x1bdc0a085e0916b 0x230e0028bc2916f 0xa2114c2290bc9) (w 0x104c13e4029847e 0x1f5c5f0427d8a86 0x17e409c85ee8faf 0x4fc25d48c78bca)))))) (q (q (q (q (q (w 0x4c430b47d78fae 0x1f5e46387d70d3e 0x10ea464c7730d45 0xe0418048d99612) (w 0x1a8433385190a7a 0x15340c5856a8603 0x1140a4898d0286 0x13541808a610d2e)) (q (w 0xd0c5164143825a 0x1b543ad8aaf0fc2 0xd0c4bb430181aa 0x50c13a81e10fc2) (w 0x35436a86a50d3a 0x1d6c18080230a9a 0x135c3e981c48287 0x7143ea86a8838b))) (q (q (w 0xc6c351835f0576 0x69c1a487fb068e 0xbd403c84af0702 0x69c43286a0838b) (w 0xc0634d81e18702 0xd265af81a10901 0x135a0e2c1c50b9d 0x190a29ec5bd008e)) (q (w 0x24f4198869f07aa 0x1a741c08047064e 0x1a7c09e8a8c808f 0x123c5e788e10bde) (w 0x14f4354804708fe 0x60c0d68c810962 0x19428e88131136 0x1a8400186970a92)))) (q (q (q (w 0x173c41083810322 0x29f403a801d00de 0x17bc09e832a808f 0x1a9c1ea83dd0d3e) (w 0xe044d186a3115a 0x15240238667119a 0x143f080230042 0x712023c06f0b9e)) (q (w 0x644023869b0a36 0x19403787e10d3a 0x1a8400283810a92 0x71653382d4808f) (w 0xcc622984551191 0x12b41c081a70389 0x253c12541c58d42 0x92e2588545091a))) (q (q (w 0x17aa29ec2851649 0x20d22b5c02715be 0xd7429e89ff0eda 0xd2c32d435d89ee) (w 0x12c422587728a7b 0x1a6e0d382e08b7b 0x472352c5390915 0x2c02980af03fe)) (q (w 0x19361b2864c823b 0x1f4e0138ddb0f29 0x1bc218ac31508c9 0x12cc1cc481385c2) (w 0x20d63b882a68733 0x1b6c16a8b510229 0x9c0d383430b32 0x8b61168d208db7))))) (q (q (q (q (w 0xa8c08f81a30add 0x21960d88b428347 0x1a2a06bc0d711c9 0x2d443c448ad9a52) (w 0x26c36a48c991b6 0x78c49983a1013e 0x17dc29c86028137 0x23965368d7691c7)) (q (w 0x12d4192804d08fd 0x11fe17a8766809b 0x26d205dc13f0175 0x26bc31044338866) (w 0x239e2a086148ecf 0x10ea478c4551929 0x273c44649059992 0x245630783d51842))) (q (q (w 0xef430e854310e1 0xebc11485e5016e 0x183c46883a707c2 0x9c30485790ae6) (w 0x69c625861f0c26 0x312c3648ae48453 0xe9e1dc81a70c1e 0x8a652b87eb0451)) (q (w 0x183c424888d074e 0x17921d3c3b90c2a 0xe9c114861d1146 0x69c01386090772) (w 0x245430942298c2a 0xef430a42298452 0x2bdc19b89d10c3a 0x18241f485e5016e)))) (q (q (q (w 0x10341ea8613004e 0x183c114888d11d2 0x29c2744229834e 0x8143aa43a795d6) (w 0x2c0409e8014875f 0xf12309c0cd01a6 0x35ea30ec51910d2 0x147c000813307ba)) (q (w 0x300a424c2050eaa 0xaec0c748718a92 0xdb42a488710642 0xd8c4ce886e831f) (w 0x15cc365861d1622 0x43aa83d50de2 0xaee28e82050a3e 0xaec10b849313a1))) (q (q (w 0x147c000801d153a 0x8143aa8519078a 0xf144c8851d0d6e 0x17c35542178a32) (w 0xaee49a874680bf 0xc1617a85850609 0x208c0ab82ab0f45 0x1cb448981d71056)) (q (w 0x23e40968219043a 0x194a0ebc7470696 0x161405989e504ce 0xd2c1c0865b0b32) (w 0x1141a487a28d57 0x1fec32e43498a9a 0x208c03785c9080e 0xe541fa831b0692)))))))) (q (q (q (q (q (q (q (w 0x102c012865305ea 0x1cb409681d700ca 0x14e426a890f0d56 0x1d1c32d88f90b32) (w 0xd2c30384050a9e 0x1b540c68bf083af 0x193c47c865f097a 0x75c18dc7470696)) (q (w 0x24842a582d283af 0x207430385790cbe 0x1d1c0eb80f10702 0x194a169c34b0a9e) (w 0x3c4169893f1362 0x14e4303840503ae 0x1d6a0ebc34b11f2 0x3543d3897714c2))) (q (q (w 0x23e42cc83430ca6 0xc6c26a87470696 0xd2c182865a85a7 0xc6c16983950b32) (w 0xaec3a381d701f6 0x9c66641d783ae 0x1bda0ebc1d70577 0xb4e33985f910d6)) (q (w 0x21ea182c34b0cbd 0x8ca182c305004e 0x151c3e643498806 0x101618288ba87eb) (w 0x1f940f5464f8036 0xc7232ec0271526 0x1b3a18ec65d0202 0x12a425787050732)))) (q (q (q (w 0xe6618283c505aa 0x197c38284a90c9d 0x197668185528c9f 0x1c34355cc490516) (w 0x193c2cd85950e16 0x45a18ec705063a 0x6c1cc464f83f6 0x151c4d143998cbe)) (q (w 0xe640e386f502f6 0x2f240bd431d863a 0x15b21ccc1c70dea 0x1c362a286bb15ea) (w 0xb2c121823f12d5 0x23a2386c70d092a 0x1b7a3e6c6bb0926 0xd7c21c85df1b06))) (q (q (w 0x1b3c1c88af7037a 0x1aec3e68bb7096a 0x151418e86ff121e 0xa7414c896b0cbe) (w 0x1c142cd870b0e1a 0x71c37a817b0732 0x71e25686fe82f7 0xf140bd82d50cbe)) (q (w 0x10120bdc01b060a 0x71c00d817b034e 0xddc337417b8cbe 0x135c188844a838f) (w 0x9c5d28142860b 0xc463c281288287 0xc763a887391295 0x180a1ccc50f0fa9))))) (q (q (q (q (w 0x17ec2fb839911b6 0x16641ea86010b36 0x20442fe84a50be6 0xe661ea85f30bf6) (w 0xf1622a859b12dd 0x149447184f10b55 0x12ac2f888e105aa 0x180422a859b0a1e)) (q (w 0x1016460839907aa 0xadc0d9806917c9 0x17ac31285c302ca 0x742028027126e) (w 0xd0c2f888e107a6 0x5ea1ccc5fb0732 0xe6430085f1063a 0xf542fd83cd07a6))) (q (q (w 0x16c42478642863b 0xf5418e85fd0962 0xc761e685f111c2 0x212a1ccc98f02f5) (w 0x242c1f844058366 0x10e62a2848d1532 0x112e2f484ad0bf5 0x32a45248a390bcd)) (q (w 0x47608e833a89af 0xcee6f28ab71461 0x14d426d842111c5 0x108615c88c70be2) (w 0x3ec14a8547009d 0x135c1fc85f4809f 0xcee19d8c3b0bd6 0xcea292cc3b05a9)))) (q (q (q (w 0x231c210844b0b4a 0xcee48385f90572 0xdd417682f912c5 0xdd61b8817a85f3) (w 0x16843008c4b0bf9 0x1c942fd44218b3a 0x165c21086028897 0x9c6bd85248843)) (q (w 0x149425685e88a4b 0x35dc2fc84210bf6 0x179c03581290206 0x15240bd45259492) (w 0x1696420817a8b3b 0x17cc257884905a9 0x35dc09580710bd2 0x179429287cf019a))) (q (q (w 0x10840138c3b0bd6 0x14962fc833b0bde 0x177e33c85a10ce5 0x1cda210c4210bf1) (w 0x3722fac0270316 0x9c16582cd0762 0x12021d8c15b0516 0x30b426e83e715c2)) (q (w 0x154c1d8819d04de 0xa2c2a387a5059a 0xfb2312c5f502b6 0x67461689a909fa) (w 0x1e9416582cd048a 0x17d414585470f76 0xd722fac3b10c4a 0x9c55c837108de)))))) (q (q (q (q (q (w 0x312c2fa828b0a8e 0x9c2a98aaa86bb 0x1aac3f285470516 0x1b921aec35d0516) (w 0x1b1a237c6e90b42 0x195c37885d91b06 0x9c0e84553842a 0x22440498bae83a3)) (q (w 0x151c01382cb01ba 0xb4a049c35d0516 0x2dc33c42d3970a 0x107446b435d8bfa) (w 0x18fc16543c38786 0x107614585f50126 0x17d652b87a10db1 0x189636085930d7d))) (q (q (w 0xd0c2ee806902c5 0x190e32886d282c7 0x9c33f85950cf1 0x165c3224651834e) (w 0x165435c465798b6 0x152c0bd465f8d82 0x19e42cd867c8a97 0x1c0a355c1a7004e)) (q (w 0x180235dc6f10b2e 0x4b2367c6030b26 0x10840d342ff85fe 0x19cc2cb867e8843) (w 0x19f236fc1a7004e 0x180a37ac67f0b26 0xfa445946ff8b2a 0x165437e4705872e)))) (q (q (q (w 0x9c37a470b8e06 0x165c34a46f5834e 0x20e4000470d8d16 0x18842cb86168e4b) (w 0x1c0c2c987008e6f 0x1ce616681a68b27 0x5ea3a8c42b0001 0x18b4356478589de)) (q (w 0x5ea16bc2d705b2 0x150c57d462d9282 0x1a3c2d0868a8d5b 0x186c2d086168f9b) (w 0x16562ca86e88ff7 0x9c1ae80b70dfd 0x316a1aec651034e 0x2e4a37fcd3f0b42))) (q (q (w 0xa7437f481181e6 0x21c0d38391059a 0x1bc42d086fc903b 0x43b488169057) (w 0xf541f2822911d2 0x1d941fe840d0822 0x69c01381771baa 0x1d961ea80008453)) (q (w 0x168635c85a10d69 0x69c14e829904b1 0x1da64798dca84b3 0x1d942bc85731139) (w 0x5ec35b81d502ca 0x1a0c01784ef0ecb 0x19ac00982db05ba 0x1972277c1a7004e))))) (q (q (q (q (w 0x121c241815d050a 0xb740d384b1136e 0xf5420e415d85b2 0x69c277815d0cbe) (w 0x15243b2868282bb 0x19ac2f8815d0a9a 0xca20aec1a7004e 0x335c58483fd11fe)) (q (w 0x15c4373881507ca 0x15cc05b81d51222 0x42a4817b0af2 0x1822277c1a7004e) (w 0x335c1fe89dd1386 0x15240bd84ef0ce2 0x13be0d380270002 0x1a1434680b704cd))) (q (q (w 0x15cc27786650d12 0x15240bd854d02ba 0x99e0d380270002 0x13be1bb89c511d1) (w 0x99e1ea815d04ce 0xef42cac5950ddd 0x99c1ea800106ba 0x9c2a2854902f6)) (q (w 0xd741de4267834e 0x88443c870a877b 0xd7432885790ae6 0x9a41f2846286bb) (w 0xa1a1f2c1a702b2 0xb3c1f28a51037a 0x264c0f9835d0c6e 0x69c1dc83bd02f6)))) (q (q (q (w 0x42ca8267085a 0x7ce0d3802707aa 0x25042348af512ad 0x69c013837109ee) (w 0x107444b804a850f 0x99c14383d511d2 0x5740f98af7034e 0xec411482cc8097)) (q (w 0x5ec025829d1206 0x7cc0ae8a9b050e 0x12e13389a3034e 0x27742f684970bc9) (w 0x268c66b854d07fa 0xc7400085f7072a 0x57449881a7004e 0x360c2f941f38096))) (q (q (w 0x156c2fd835f0b86 0x7cc4058af71536 0x574025831d0002 0x190a025c1a7004e) (w 0x6a40328069038e 0x23d40d681c310c6 0x12c40d385790aea 0x17f20aec04b0852)) (q (w 0xa6439c41c78b36 0x1ab448741f3834e 0x10742fe8b13091a 0x12c300831d0b36) (w 0x8a60d3829902b6 0x123432c87350aed 0x574133c5450962 0x15cc3d682ca850f))))))) (q (q (q (q (q (q (w 0x405b81a70af2 0xa64013840d11c2 0xa1c02586ab0452 0x3242114c1a702ba) (w 0x24dc4848ce311c2 0x358c14c804b0452 0x69c0ae81f3050e 0x1afc2cd86b882bb)) (q (w 0x576025828702ba 0x18942cd80970d71 0x70c67740978d7e 0x8a60b2859283e7) (w 0x99c025815d0dea 0x1aac0b28c0684cf 0x576025826702ba 0x12c0ae825901b9))) (q (q (w 0x69a12cc1a7004e 0xa741824267913e 0x96425882670372 0x170212cc15d034e) (w 0x57412682590c6e 0x57602581a7004e 0x9c2bc85730e49 0xb3c11086cf0dea)) (q (w 0x10a40ae81a7037e 0xe44e7424d8096 0x6fc2588097049a 0x69c0ae804b0852) (w 0x8a602586f50452 0x69a0e3c1c70c01 0x19c0d4424d9142 0x6b40de803d10be)))) (q (q (q (w 0x89c16786bd0df6 0x15d42b9820b0442 0x5940b681a70af2 0x96c0c281870d56) (w 0x5942b985711312 0x204413b86ab180e 0x9c06e828b114e 0x564126888d034e)) (q (w 0xf6114804b02ba 0x16944a084b51179 0xf405980b70002 0x9dc14588a71022) (w 0x1aac0d3802701ba 0x564114824d111a 0x118201ec04b02ba 0x6fc348830508be))) (q (q (w 0xf40e340678962 0x25c0ae822900ce 0x1d4201ec1a70096 0x217c034802707ae) (w 0x69c3cf8b8908e2 0x25c01e842904fe 0x2caa025cc07085a 0x1e644a84067837e)) (q (w 0x19c04b8a5708ca 0xfa40d3803d0096 0x8fc37f403d807a 0x1bbc2cb86e48097) (w 0x69c11f8b9a812f 0x1ad42cb86c082bb 0x12c426681a682db 0x90c11f8656830b))))) (q (q (q (q (w 0x57432b4187834e 0x14b40c28111037e 0x312c0b684b10a5e 0x1c32088c03d034e) (w 0x61c299415d90aa 0xf40d38c4b0222 0x15cc203815c838f 0x1b7c35d81650af2)) (q (w 0x57601e81a71896 0x574105c86902f5 0x8a6032812a82bb 0x21640d385710dd5) (w 0x5942bc85750452 0x3cc01e86df03aa 0x1eac39b84070e1a 0x1aec434817b012e))) (q (q (w 0xf422e8657030e 0x2cc0e381a71896 0x313c210409782ba 0x75454e8a9f0002) (w 0x9c2b983fb02f6 0x1aec0b2811102da 0xf45ae870d0dbe 0x65423b832d1896)) (q (w 0x124415684b10592 0x22c40d380970372 0x61422985750ae6 0x1b7c04b86bb02ca) (w 0x57601e81a71896 0x5b62ba85731161 0xfec386811b02f5 0x574110816d065e)))) (q (q (q (w 0x61422986bb02ca 0x312c36f8111012e 0x25e01e81a7004e 0xf404b815b1039) (w 0x69c121804a8223 0x75468787fa8097 0xb243e68277053e 0x15c4088804b0c46)) (q (w 0x25c2ef808708de 0x4460d38027007a 0x5ea08dc01d13a1 0x21c46d811b0222) (w 0x2a72088c03d012e 0x21c088815d8926 0x44601e80970b42 0x25c2d0815d010d))) (q (q (w 0x24e43e6415d807a 0x9dc14f828b0ff6 0x25c2ef80870ae2 0x5b60d38027007a) (w 0x5b42b68ae11061 0x15142bc857507b2 0x25c2ef8165010e 0x6b40d38027007a)) (q (w 0x46c0bd890f02ba 0x236c415811102ba 0x25c01e846f010e 0x46e0b186cc8223) (w 0x13dc0bd88cb08dd 0x42ef8ad109e2 0x44420e87cd004e 0x25c01e81a7010e)))))) (q (q (q (q (q (w 0x1fec3b582ca82bb 0x5ec0ea857112fa 0x1f340ae804b124e 0x177c0438111083a) (w 0x69c013803d012e 0x9c42085de82c7 0xa7c3fd80f304ee 0x57402581630592)) (q (w 0x21c088841d0f9a 0x25c01e846f034e 0x313438c882a8223 0x15cc088817b06e2) (w 0x21c01385df0aea 0x25c0ae804b034e 0x2f24401404b807a 0x64401e804b1002))) (q (q (w 0x2f2c000403d8af2 0x21e01e8a088097 0xb4204bca750ced 0x446013866d168a) (w 0xf416a415d812e 0x1bb20b6c75502c7 0x5ea0c2c70f0a72 0xf43ea41879186)) (q (w 0x69e01e8a0a832b 0x71e05b833b1289 0x179a0eac33b0bdd 0x10ac4eb4229827a) (w 0x90e01e83f8847f 0x130a126c03d18dd 0x29ca12cc03d094e 0xb2a12dc19b0332)))) (q (q (q (w 0x111436640a5814a 0xa1e29c86d284cf 0x19b433c84250ce5 0xb4601e85a88593) (w 0x81a16ac03d15f9 0x13540f64207807a 0x76e0ed817a83db 0x5ea0efc1df02f5)) (q (w 0x139c0bd432d89fe 0xd76274817a865f 0x141a1b8c4eb02f5 0x1d640bd439589aa) (w 0xef626e817a8763 0xaf2161c03d0585 0x13540f542bd807a 0xe8e26a83a283d7))) (q (q (w 0x235a170c03d05c1 0x150c0bd43d9807a 0xfe627b817a87cb 0x14aa1fdc4fd02f5) (w 0xf42934421807a 0xe6e1cd817a8853 0x5ea1cfc39f02f5 0xf42aa444589be)) (q (w 0x10d601e843488bb 0x5ea17ec03d05f9 0x13e40bd41e383c6 0x79e0f3817a88bf) (w 0xafa0f2c1e502f5 0xf43c142bf807a 0x119626a87f088c3 0x243a237c4d50fdd))))) (q (q (q (q (w 0x24cc0bd447189aa 0x125e4aa817a8923 0x5ea261c9d102f5 0x23340bd44cd92ae) (w 0xb7e01e82de89bb 0x27d226fc9e702f5 0xf421744e7807a 0x13a626a8a5a885f)) (q (w 0x5ea0a2c03d0289 0x135445544eb9322 0x13e626a8a7a89ef 0x27ca028c05102f5) (w 0x13545ba44fd807a 0x141e26a87ca89ff 0x13d221bc03d086d 0x1fdc0bd44f5807a))) (q (q (w 0x14ae5ab817a8a4f 0x5ea296c4d5181d 0x302c0bd45439852 0x155655c817a8a93) (w 0x5ea2b8c9db02f5 0x2d9c0bd4573989a 0x15de26a8c268aeb 0x5ea2bcccdd02f5)) (q (w 0xf441d43a18742 0x165601e89588b27 0x34ea2cbc4d519f5 0x1354417459b807a) (w 0x169601e896e8b43 0x36e22d4c03d1285 0x135444c45c189aa 0x179626a8dc08bbf)))) (q (q (q (w 0x375a282c4d50a09 0x21dc0bd45e789aa 0x14de26a85368c47 0x1f42312c03d1291) (w 0xf4041463789aa 0x28e051817a8107 0x692321c76102f5 0x16ac0bd41a5807a)) (q (w 0x194626a874a8b57 0x5ea32bc4d514c1 0x13544bb465d8e52 0x44e26a81128cbf) (w 0x5ea344c03d12d1 0x34940bd401d803a 0x1aae691817a8d23 0x2472356c86d02f5))) (q (q (w 0x138c0bd46bb807a 0x1af63b6817a89c7 0x20b2367c4d512e5 0x12f40bd46df807a) (w 0x1bae6ae817a897b 0x5ea272c4e502f5 0x13546ba46ef940a 0x1bee01e884e8deb)) (q (w 0x167a2d9c03d0b65 0x9a40bd459f807a 0x109e26a842684d3 0x8de26a803d046d) (w 0x6a2c1c58302f5 0x1cbc0bd401b89aa 0x1c2e429817a8dff 0x2a5a36ac6d502f5))))))))) (q (q (q (q (q (q (q (q (w 0x1354578470d89aa 0x1c96399817a8e33 0x5ea07fc03d01fd 0xd140bd46358c6a) (w 0x1ca6480817a868b 0x14fa397c86702f5 0x13540e4453f89aa 0x7dc0bd41c9807a)) (q (w 0x19ee33d817a83ef 0x5ea13ec27d02f5 0xf440943a7874e 0x1cd601e87768e67) (w 0x5ea101c03d0405 0xf42194047808e 0x193601e864c8867 0x5ea0c7c18f02f5))) (q (q (w 0x135436d409b8136 0xf426a81dc8db7 0xf601e83c283bb 0x173a0bdc2b502f5) (w 0x8941f742b599da 0x12c418243c39afe 0x135639f868e860b 0x58a39bc13f14b9)) (q (w 0x3dc0b947398a2a 0x1d2e095812700e2 0x58a3acc31f07b1 0xabc1c047618946) (w 0x1d964ad86f6855f 0x58a3b5c2af02c5 0x75c33f476d8756 0x14640b147778ce2)))) (q (q (q (w 0x1e666a981628f07 0x58a3d6c83f0f71 0xf942ba47cb9042 0x6440eb86548aeb) (w 0x98c2eb41d78cc6 0x4c409d86e50c2a 0x17dc34e86b3118a 0x1f361fe83d88cc7)) (q (w 0xcea24fc49f1245 0x127c30447d1827e 0x29246e7449f961a 0x1fbe58b81628fab) (w 0x2e9c2dd47f1802e 0x172a2ddcca9179a 0x26a432684571492 0x4cc1ec47f78ce6))) (q (q (w 0xf6c3fb85ea8ff7 0x1fec2f547f787a6 0x19f23fdc3fd07ba 0x19cc3fd8801885e) (w 0x1fee3048671162e 0x200e33e83f30cfd 0x2c5c00b83d5081a 0x2cec32685ca9017)) (q (w 0xf742f583cb0cae 0x1fec22b842f0cfa 0xcf4338880b0ce6 0x2c5c336801705da) (w 0x141c1d6866b0e2a 0x19c2217c66d0fee 0x10bc000864d8dbe 0x1752217cb17002e))))) (q (q (q (q (w 0x121422e41218242 0x4cc58383d888bb 0xf742f583d50ce6 0x24dc2e545d58c12) (w 0x167c33847f7825e 0x17540898017162e 0x167e21586768227 0x400b8b170c99)) (q (w 0x9fc2e541138226 0x19363ec81628bab 0x1fc23fdc01702c5 0xce4511480b8fb2) (w 0xf7c400481185da 0x20063388017162e 0x12e05980d30095 0x195c0008ac10ced))) (q (q (w 0x20040e6866d0256 0x19c422b804b0876 0x200440881130cd6 0x44c33589090876) (w 0x3424401404b9016 0x19ac02587150822 0x6c0898017162e 0x15bc2c784c48097)) (q (w 0x2cf416641cd8ada 0x131609f86671b1e 0x292451c8ca90f71 0x200e1c586769003) (w 0x2d1433c87ab0cfa 0x1eec1668a831afe 0x199c2e58609053e 0x5c09f813d0266)))) (q (q (q (w 0x204e6bf81629017 0x2c5c6108753083a 0x4bc33385cb1536 0x19cc20886090262) (w 0x5c33585eb1016 0xb2c14c8b449017 0x20566c58b4d059e 0x172c09b80610ce5)) (q (w 0x205e405866b102a 0x4e409a85d50ce5 0x205c33345d58cd6 0x19f240bc80b0baa) (w 0x35fc58b83eb0916 0x10443398017009e 0x19ac53b83db0002 0xfae40588170c12))) (q (q (w 0x199a245cbcd08ad 0x16ec30485d5102a 0x19dc22a82de8b77 0xd7c08984df090a) (w 0x10ec4cb86790cfa 0x4cc33982551536 0x17ac1f5866b0c12 0x33945a242df8b76)) (q (w 0x175614f897d059a 0x19f433c8d7f1005 0x19cc1318255009e 0x19ac2ea8667027e) (w 0x16ec2f583eb002e 0x3ac45042df85be 0x338c5c7852f03fa 0xe541f245bb853e)))))) (q (q (q (q (q (w 0x2cc45a6849f0f4a 0x41c33585eb0ad6 0xbac1738177053e 0x4f42dd8672872b) (w 0xb7c2e583eb072a 0xe5614f82cd12fa 0xa7c48488dd19c5 0x17ac5598b4c893f)) (q (w 0xe5424f8673027a 0x172c1f5866b12fa 0x1f64409439585be 0x19cc2f5804f162e) (w 0xe5433381410276 0xb7c2e580170cd6 0x191c088859e872b 0x43d28b4d059e))) (q (q (w 0x44c1eb8d5f07ca 0x24143e3843b06be 0x4d42f586730cce 0xe54304812f026e) (w 0x153c1f582df0b96 0x277c0b141118cd6 0x2c5c2f587d90227 0x182408880170fee)) (q (w 0xe560ca867e85bf 0x191a1f5c7431629 0x1c4269849f99d6 0x174649808d0342) (w 0x91411e8b4d168a 0x1e6a02ec2e707d6 0x56c649877101da 0x172c09985eb0222)))) (q (q (q (w 0xb3a269c609026e 0x2542698b4d10ba 0x1ee4093812b0fb6 0x4cc2f58bcd174e) (w 0x182433981370b96 0x154073812a89a7 0x4dc2e584d300d6 0xb7c33981330bd6)) (q (w 0x1de465340e78c12 0x2a843aa44d38102 0x17ac09b85cb09a6 0x129c0b186090266) (w 0xdbc268866d0cf2 0x172c338853901ce 0xbac16f8673026e 0x44433f80170cd6))) (q (q (w 0xdec58d40e78c12 0x5c0b1893b0cf2 0x44433f86710a72 0x1d7c4b282c885bf) (w 0x1dc40d0803701ca 0xb3c59582cd169a 0x19c429c80171542 0x39616f81110cfe)) (q (w 0x6dc5a683eb02c5 0x19c429c801701ca 0x329a072c1110cfe 0x336c072875507ba) (w 0x65433840e58cd6 0x19fc16fc0170593 0x1d4c58b811106df 0x19ac5358997079a))))) (q (q (q (q (w 0x3942f581330ce6 0x254433940e58c12 0x172c09781370bd6 0x39c304866b01ca) (w 0x394088841a81cb 0xfae335895081cf 0x3b616780ed0121 0xfac19a805d0c99)) (q (w 0x19fc00b86710a72 0x17607380e50222 0x6f45a2846304d1 0x7436482e70386) (w 0x44407283790096 0x1c121f5c0e700ba 0x7436483eb0722 0xbac19e83790096))) (q (q (w 0x39c07281110cd6 0x19ac474405d80ba 0x21a1f5c05d01ce 0x19e425389af003a) (w 0x107c29c89eb0712 0x44433f80170ce2 0x17407380e507fa 0xfac33e82cd04ee)) (q (w 0x39c08883790cda 0x27ac1af814e87d7 0x19a4313841f074a 0x39c07281110cfe) (w 0x70c33c81ad00ba 0xfac3238b4503de 0x19ac02e88e90cfa 0x1f64164405d81ce)))) (q (q (q (w 0x19fc072c017162e 0x172c09785eb0222 0x17630480e700ba 0x39e17583b502d5) (w 0x17ac09c80e50ce5 0x182402e86670262 0x3ba02ec1110cfe 0x122c09440e5974e)) (q (w 0x1bc3dc414f80ba 0x7be054816b80d6 0x7bc0a7806b01c9 0x47a0f7c05d029e) (w 0x9045a28b3d16c6 0x3ac02e866b047a 0x22c2688c84874b 0x28e40b543b58112))) (q (q (w 0x16c1d28843076a 0x19ac1e883dd0e42 0x20d21f5c1ef00ba 0x49408b807d03f2) (w 0x3ac074893501ee 0x7bc02e81110cd6 0x1c540cc808480fb 0x5ac044808b076a)) (q (w 0x17433582eb00fa 0x58a03ec1ef01d6 0x2a7c3a9893508b2 0x5c335807d010b) (w 0x3a458b805d0222 0x21203ec3eb03de 0x5c335807d00b6 0x3a458b805d0222))))))) (q (q (q (q (q (q (w 0xe9202dc3eb03de 0x17402d8b4d00b2 0x115c2d7405983de 0x164018805d02d6) (w 0x5e40724031829e 0xb2c59e8b2b142e 0x1d145a6405980ba 0x19da02cc05d00b2)) (q (w 0x6d433e825908aa 0x19e41f4835f0cda 0x19cc06c843b120a 0x19ac02c86670282) (w 0x16601885cb00ba 0x199c0a082fb0ce5 0xc42e5805d0cd6 0x1f0c3dc405b80b2))) (q (q (w 0x327c03ec4a108ae 0x25c33c408580ba 0x2cac072c1bf012f 0x19401f8117167a) (w 0x19b407c8b690efe 0x172c02e805b010a 0x741f640e98062 0x3bc1d68245085e)) (q (w 0x49c0958019123e 0x2140748ba70f72 0x16402d82fb193e 0x16602e81110cd6) (w 0x16408580eb0595 0x16e02e8ba7024e 0xf5c1af859f0001 0x199c0a086730876)))) (q (q (q (w 0x2e9c093810d00b6 0xc42e5864700d2 0x16e02e80590cda 0x50433980d9012d) (w 0xc42e580690cd6 0x17407c877f0c8e 0xb3c0728b3c810b 0x38404286670596)) (q (w 0x191c03481270efe 0x172c02e805b01f2 0x1f433680590062 0xc602e80590152) (w 0xb2202cc66b11b1 0x19ac131826d0ea6 0x174088867f002e 0x1d4c3f8405b962e))) (q (q (w 0x19ac608808680fb 0x21658b805d002e 0x2c5c00b89cf010d 0xb3459e8391010a) (w 0x19ac02e86710a72 0x4ec33381110cfe 0x21601885eb0b96 0x19f404288030cf1)) (q (w 0x5c1668b3d0722 0x19c429c813b0cce 0x17401885eb0b96 0x5b2042c1110cfe) (w 0x19c429c8b17002e 0x191a043c1110cfe 0xdcc000853102ba 0x21c68483d507be))))) (q (q (q (q (w 0x199c0428b270cf2 0x19ac02d85cb0276 0x16e01885eb00ba 0x116433e80171005) (w 0x2d1426280dd0512 0x4fc333813d0b96 0xc42f5805b0ce6 0x1fea042c11100ba)) (q (w 0xa2422c88010ea6 0x2d1426280dd0222 0x199c02e813d0b96 0x17ac02d8673027e) (w 0x33d43368b0f0062 0xb3c0bf80850cf2 0x2d1426280dd167a 0x199c02e813d0b96))) (q (q (w 0x17ac02d8673027e 0x23d4333405b8062 0x16c01885eb027e 0x19fc00b86a4810b) (w 0x19f440080010222 0x12a402e805b0f56 0x172c0e186790c8e 0x17ac09f8667027a)) (q (w 0x19c433980850062 0x21e3a987ee810b 0x2ce40fd8b8f11c2 0x5c33582970f56) (w 0x14e4042805b00ba 0x16e088867f0ce2 0x172c1368263010d 0x19ac02d86670276)))) (q (q (q (w 0xc42f5805d002e 0x19fc3388539010a 0x296408940318222 0x2c5c3a980170a96) (w 0xc3c64887150096 0x19ac13682631972 0x2c5c406867e80b7 0xafa02ec6650cf2)) (q (w 0x9dc14f8667069e 0xe5c02d805d04fa 0x32e400b80310712 0x12c13682630ea6) (w 0x14e403e405b8cd6 0x10ec33884110cfe 0x19ac136826300b6 0x19ac027839480b7))) (q (q (w 0xb4202ec3430b32 0x1746bf807d8686 0x30445a3405d8ce2 0x2c5c3aa805c810b) (w 0xd7c202867880bb 0xfc4323843b139e 0x16c2e5866b05d6 0x1d42043c6770cfa)) (q (w 0x10ec043835f11c2 0x174336866b1212 0x14e42d940878cee 0x30443bb867f0002) (w 0x21c338866b0822 0x21e02e866d0cee 0x19b404380690c8d 0x16e02d85cb00ba)))))) (q (q (q (q (q (w 0xce453880fb1025 0x1f641f3840f00b2 0x19ac58b805b12a2 0x329c3fd4017802e) (w 0x1c5419b84c313be 0x342458b83d511d2 0x5e025866b002e 0x2c6202cc3731a11)) (q (w 0x16e14a888f066e 0x280a02ec61d02c5 0x151c6744087870e 0x1a9c45a861e8153) (w 0x3960cc855c81c3 0x3a625885450a5a 0x1daa086c8b70d4d 0x6e410288f9095e))) (q (q (w 0x22b40a08be68227 0x12b435041178436 0x1bc2092c14102c6 0x21fc183835b08f6) (w 0x176a0a7c6b505da 0x53c0928163095a 0xfec30e81130b4e 0x3a424d83e50ad2)) (q (w 0x81447c82af035a 0x45c3b081b9022e 0x6e46a782af07fe 0x105430e815702b6) (w 0x3a41f2849b0ada 0x44e4048173060a 0x44c092c1bb0609 0x2409a85608227)))) (q (q (q (w 0xe240a7c78d0fd6 0xbb20aec3830b62 0x2a640a7c40d029e 0x44c0ae8bdf0376) (w 0x15b42b483fb1012 0x3a41f2849b02ae 0x23440ae8bde8227 0x5ae24d815709be)) (q (w 0xfdc3b880370ebd 0x1f5a01bc19902ae 0xe9c1ae809901ce 0x13441fd84cd0752) (w 0x1ab40b58173006e 0xa8c14e81990492 0x3a41f281130526 0x126c0ab815b040a))) (q (q (w 0x26660b84e6806f 0x1a2a073c5450a59 0x3a6340860b0272 0x1e2c089c1a711f1) (w 0x126c102817313c6 0xa8c62582af0c3a 0xdc14981150332 0x1acc2fa866282d7)) (q (w 0x4c42f8416d9896 0x5720bfc6970c1e 0x5fc66b8af70812 0x5ac0aecc4b07d2) (w 0x5ca0b5c0370546 0xdc625816b024a 0x6e60b08162824b 0x7be24d85550036))))) (q (q (q (q (w 0x1272043c45b010d 0x21e24d808714ee 0x2acc0fcc415153d 0x1cdc0fc81d483f7) (w 0xabc09281ef010e 0xdc0b58c4b0c3a 0x241a0fcc1251566 0x21c0fc869f03f6)) (q (w 0xabc30e812503de 0x21e01b816b1896 0xb5c35b8ac10001 0x5742088cd707aa) (w 0x5ac2aa808702da 0xde24d8205006e 0x312c157861d0371 0x16c40e640878036))) (q (q (w 0x10442b78501010e 0x21e151849b0aaa 0x1ad2092c1b90e29 0xff420a8ae507b2) (w 0x21e01b80871566 0x39e04382a301cd 0x57615788870f95 0x1dac2568c230d41)) (q (w 0x576157815d10fe 0x574667826f0435 0x132a0aec4b1055e 0x1a24368887f089a) (w 0x1bdc2f08c6b095a 0x10f41de815d0e02 0x6ec6a788f91112 0x12c41828523035a)))) (q (q (q (w 0x18740ab815b040a 0xff413e8087006e 0xf942b4856d0822 0x202424d82a301ce) (w 0x1874404876a810f 0x1f2434640e78036 0x12b447c415d8946 0x814073815d02d7)) (q (w 0x1a82073c4711012 0x5ac47f861912be 0x39c4048087040a 0xabc00d805c81cf) (w 0x1a0202ec80901ce 0x10a2073c22b057e 0x12c401c415d844a 0x157201cc3450d5a))) (q (q (w 0x2024157861d0ec2 0x5b625d843482d7 0x86c4fb845302b9 0x6e6404861d07de) (w 0x15545a584a309cd 0x5ac1a281250936 0x2024157861d0372 0x1062092c25300ba)) (q (w 0x15a41d9816b8b1a 0x4940cc856d0373 0x4962a280870936 0x1a4c0cc89ef02b9) (w 0x187424d80a90ada 0x394107415d8a8a 0x5742c6841907f6 0x49402e8545010e)))))))) (q (q (q (q (q (q (q (w 0x6e458c40e58962 0x126c07286810526 0x4942a28809010e 0xa4c0cc803881cb) (w 0x126c10280e50aaa 0x1572072c05d0a8a 0x13c44c281990962 0x66401c854501ca)) (q (w 0x39427889850526 0xe602e8545040a 0x2d64072c6ef0689 0x58a092c05d0072) (w 0x2024157861d159a 0x6e6258887282bb 0x5741f7821b0786 0x20241578037040a))) (q (q (w 0x16f20aec49b04a6 0x6640ae84c90706 0x39a092c039024a 0x1a02054c0e50152) (w 0x126c349822b0372 0x1a84198842881cf 0x15a4278807f02bb 0x4942a280e70526)) (q (w 0x16c430e8037055e 0xe4072849b09be 0x39e404820500ba 0x39c0dcc3e710e9) (w 0x39409280a90f42 0x2024157803900ba 0xafa073c205006e 0x1e8407386a70372)))) (q (q (q (w 0xe409280a901ca 0xdc40482af00ba 0xe624d8523040a 0x1a9a054c49b0a45) (w 0x16c4278861d02ba 0x15b42b483b30152 0xe413b85550a8a 0x396404805d0936)) (q (w 0x3945ac81ad0585 0x9dc2aa82af006e 0x202402e849b0072 0x202405487a10372) (w 0x9dc2b6805d0aaa 0x5ac2a2849b0072 0x9dc2b685690766 0x126c04385450072))) (q (q (w 0xe646d801c806f 0x24ec0138c3b0391 0x1760138c3b0bfa 0x30fc043c1fd041d) (w 0xb340bb805d1012 0x1760ea829f12fa 0x312c4be808701b9 0x2faa043c027053e)) (q (w 0x44405b85891276 0x58a054c07b004e 0x6c04380a90576 0x104403d805d0a2e) (w 0x8245e588ae810f 0xbc409f8ba28153 0x8140e380a8816f 0x2dc02e40a980f6))))) (q (q (q (q (w 0x376208808700f6 0x1a6421284e91ae1 0x25c43ca40e58036 0xbb40728ddb0e96) (w 0x145c09f87370d2e 0x1b1c56086f081cb 0x1b9434f890712ca 0xc406e80b301ca)) (q (w 0x17408c80b50152 0x21c209841500f6 0x333408940a98822 0x3ec037806b0d5e) (w 0x2cc05b40dd920e 0x1ad436380dd0246 0x6c48387d11306 0x2a404380fb0a2e))) (q (q (w 0x17603d841100ba 0x2a402e8697009d 0x12d417c405d810e 0x32a45248794810f) (w 0x1a7c39b80a99472 0x2de02e841103aa 0x2a0c0c887350b6d 0xa7c00d8ca91492)) (q (w 0x25f40128a390a32 0x396309863a81bb 0x392073c57f0256 0x10440738c3114fa) (w 0x104c51c83a3082a 0x174013811101ba 0xfc327831081bb 0x25f406e80f916d2)))) (q (q (q (w 0x37614f805d1472 0x2d82072c2050225 0x146407240e7819a 0xc2072c0b50036) (w 0x46436380e51752 0x4fc35a804f010e 0x3740ea80b7120e 0x1044209841500ba)) (q (w 0x2de56086a080bb 0x2dc34c8071192d 0xe5c18488e100f6 0x1e3434e812f0b9e) (w 0x10240bf860d0bde 0x2de02e87d7081a 0x181c257834b0dbd 0x4a206ec0710c22))) (q (q (w 0x396391808b0082 0x23042f484af0dbd 0x1c406e81310be6 0xc5c1cb807b01ca) (w 0x238406f87d702fe 0x103405b87a10fe6 0x1740bf87d70812 0x1464666816280bb)) (q (w 0x44456680270036 0x17da02ec05d004e 0x2de2eb8615025e 0x226044817d059d) (w 0x107434589c30dc9 0x287206ec3fd00f6 0x396073863b12ca 0x15142bb8c3d02c5)))))) (q (q (q (q (q (w 0x2d401381110a32 0x37606e8616816b 0x91411e850518b5 0x20a413241138482) (w 0xb3c14e829918b6 0x30c09381130596 0x34e206ec05d01ba 0x10c2089cc61026e)) (q (w 0x3c38a81211082 0x20a407780b918ba 0x85417e411981e2 0x4a405c8c5d00e6) (w 0x5e40df8119024e 0xa2c14c81130212 0xb2c1678277053a 0x9c088805d07fa))) (q (q (w 0x44a08cc17301ba 0x904122823d0a0a 0x1740b980dd0232 0xfa41d7816281bb) (w 0xadc02e80dd0036 0xbda08cc0270222 0x1ae40304121837e 0x46425484af0242)) (q (w 0x3741f48d5f0a0a 0x2e62030c73100ba 0x9dc5c68d391272 0x141403082cd1656) (w 0xfa401381111abe 0x2b6c02e80dd0036 0x1742a783e90a0a 0xf9c0a7406181ba)))) (q (q (q (w 0x18406e840900ba 0x3762a78ae280c3 0x1bc435081390c31 0x1c445e687948223) (w 0x4d430f41198362 0x6c02341218bc2 0x192c25786488247 0x137432b8464824b)) (q (w 0x4920a7c0210046 0x8426e814f0036 0x11a092c7e10046 0xe0433381230f06) (w 0x4943f0864b095e 0x12f423281dc8247 0x2e9425783810286 0x199c44d86a0824b))) (q (q (w 0x1ac0228c81024a 0x1f8432581230f2a 0x1aa2091c065096e 0x1c7c67f84010282) (w 0x18ec0a08794824b 0xcc0774143802a 0x142c3d886a88067 0x1f6464807c829f)) (q (w 0x57625683250885 0x53e0a7850b0d01 0x110a0b5c78902c5 0x6c3cc417d8a3a) (w 0x6ee1d1801c8373 0xbac1738b0911a1 0x16741ae41c785c6 0x6b413b8304839b))))) (q (q (q (q (w 0x1fe11282c300fe 0x11820f7c54102c5 0x11d43ee41f984f2 0x10ec06c838c83f7) (w 0x242413f879f00b6 0x165434e405b8822 0x3794654879483fb 0x3343c94209956e)) (q (w 0x7ec0fb422b81a6 0x7de00d8d330a6a 0x6340fb80d30291 0x16040d541fb8d72) (w 0x60c5b2812b0afa 0x6ae0fd85810322 0x7ec0d586350255 0x6c0c681f70292))) (q (q (w 0x2fcc4e641ab8d72 0x7ee49b88e083ef 0x4cc09786f91ad2 0x35a2124c6c10c42) (w 0x4a409d822b00d6 0x32b407d86a9024e 0x9663c485350d82 0x9e600d801d0492)) (q (w 0x15ec13c81f70dc5 0x106c1bc8d6883ef 0x9643108249025e 0xde40fb424984f2) (w 0x32b4310812f1ad2 0x9663c485350d82 0x18846b48c9d03ed 0x96435481310276)))) (q (q (q (w 0x32b435441f78f12 0x1be4099813f0c42 0x1e2429a86c103ee 0xae43aa839283ef) (w 0x9c4c042598e2e 0xabe15d874684f3 0x196215bc0b30605 0x12642e4424b8496)) (q (w 0x16642c4806500d6 0x9e409682bb0696 0x194c17a818d1112 0x16641a5865b1362) (w 0xaec157810308e2 0x63615d834b03ae 0xabc0c682130fbd 0x179c6a18576831b))) (q (q (w 0x151c149818b092a 0x63467c8c2b03ae 0x11c415d834b055e 0x62c15b821c8317) (w 0x26c432982f50b0a 0x166415d834b0cb6 0x208c081831a8317 0xabc15d834b0a86)) (q (w 0x32c396418b8316 0x9e20c5c2af0316 0x30dc186866114c6 0x26c0b886ab1832) (w 0x2304012838109ba 0x75c2a3818b0522 0x2b0415782bb0696 0xd2c2cc8a550caa))))))) (q (q (q (w 0x5c615d82af0206 0x194c0b882bb0a79 0x62c15d80250696 0x62c012876e82e3) (w 0x165c36a40258576 0x5c415785990686 0xadc15d834b004a 0x16642c2865b05ea)) (q (w 0x1fb415d834b004a 0x5c62d980258576 0x6520c5c02502c5 0x92c0b7418d804a) (w 0x65601281b882df 0x6e60038c1b03a5 0x59c69981ab0d56 0x14d40f184dd119e))) (q (q (w 0x74e00d8dc701aa 0x61a0ebc8db1a65 0x1f7c2db81d7019a 0x6ac13a41d78036) (w 0x4c415f42138a6a 0x9430d85fd0446 0xf743c786fa8447 0x9dc11183d7179a)) (w 0x14d407d826f0322 0x84c0eb81d30cf2 0x946998c490d46 0x1d78356))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,123707273224246),(13,1007731),(14,121510464962674),(18,63),(19,1581239),(20,136902151200949),(22,36574175502955779451183151),(23,869296994879168658),(24,12214255649),(25,6789163011584847675527),(26,9334845201358951080026),(27,139104395567159),(28,139103053734002),(30,702640714291093536),(35,864769752597151808),(37,123707272880182),(38,1126029663175041163),(39,139101241565341),(40,9335174021861613166706),(44,1121520016166502557),(45,9335065917878370017433),(46,1139532211961094177),(47,8117490736470296862868),(48,9335047882586253582369),(51,132504104542361),(54,132505043869835),(61,14362001441),(62,13892501614),(63,76473449966240116504977440),(65,1117024661265236065),(66,1013428127551471773),(67,7933054828629255012497),(68,7121235938904768626828),(73,1139528366422450328),(75,72542264183577182673707022),(76,56220437682920203588845627),(77,9224389968030856568946),(81,1139528917520367730),(82,9298276040561604960440),(83,136355885326525),(84,968379483538202688),(85,869294244422115472),(90,42041379126635295269290386826728005665),(91,702645114417922081),(93,55314075418129009113047068),(98,100616656593031),(100,100614307520609),(103,118211325911187),(107,968389382498607239),(108,1085491218274820249),(110,1139516821147426961),(111,702645114417717281),(112,9335169499568207233057),(113,549504033309073455),(114,8265109698665618915424),(115,1008924524165546080),(116,8265006138415385100321),(118,7674714826158548066444),(122,14362820694),(126,1103487474238668968),(127,76171181775474298347446304),(132,828755250638954631),(134,9150593972439249518625),(136,1008911880117076001),(137,54408008319310177917214753),(138,16711630971),(139,8265006138414580326433),(140,58034084702790174990802991),(141,72543149884016043649269807),(142,66498742205441671552966795),(144,9150287701274698194977),(145,7084391977708732424256),(146,9298023783449416671265),(161,67706930105748257946779681),(162,63229301415995),(163,74960559017599351705911430),(164,873792345753075846),(165,873796743799586950),(166,124804368777350),(167,1135012671697158205),(168,873791246241448070),(169,873793445264703622),(170,873797843311214726),(174,7637866357513452904495),(176,16980140143),(177,67078129041470),(180,6862891440529069260833),(181,1135009368598495294),(182,7084252339178020798496),(183,9335178533711000649934),(184,67077122220111),(185,1008911880117420065),(186,1135007169910267943),(189,824258247879999602),(190,657601420891971639),(191,878307490923741217),(194,138555109105784),(195,968387179649851506),(196,623989486730117550786159575056),(197,8188248174),(198,68727396483163),(199,8892263001363294797938),(200,507950),(202,12214755438),(203,9224444017824461389992),(209,9335151500564001693844),(210,453131393597983050157349142554),(211,549504031027347503),(213,8855405532116283252848),(220,626473224642034870290966970503),(221,8154429271061900673170),(226,1116998268891955247),(227,132506252320925),(228,63229301284926),(229,131954281685136),(230,134154512908402),(232,9150666030585996312720),(233,1080982120350834800),(234,1008911879848075288),(235,8855405532116753014896),(236,100065222778896),(237,100617462112370),(238,64878904459326),(239,102816485367922),(240,864758206047117376),(241,102816619585650),(242,100617327632498),(243,102816350888050),(244,837769598330101906),(245,819754100241612915),(246,837768498751094899),(247,531485235276660795),(249,8892402623947396882577),(250,56826413419416140163268748),(251,9297717527127064322073),(252,292766414593589277),(253,1013430876867412113),(254,864756007023673403),(256,1135030263882932320),(257,131949583581246),(259,549505682375163959),(260,864791744306356288),(261,1974386),(263,139104597450940),(266,1080987069696835665),(267,974903),(269,105565599522880),(276,45944568216195854193926161),(277,1135025313731919996),(278,6752323568832181616776),(280,131957033328807),(281,508960090381090833),(282,9150666047628694257720),(283,549502383840485438),(287,9297713003737905750030),(289,549499633517707319),(292,9298127355247474253849),(294,4169256928723025199151),(295,623996740321928747607938793624),(296,14362992779),(298,132506252443793),(299,8855365002463449587776),(300,9150666024534252462127),(301,66498742309037108775592088),(305,1121520015293784209),(306,6789199049178161004692),(307,8855364976076176875535),(308,1121523863517569138),(309,4612194978517701885969),(310,1013428126678753425),(318,1139527816330846322),(319,1139534413803233425),(320,477901379161649354257208656018),(323,1135020364050161742),(327,1139535512979595432),(338,138551552852091),(342,132506990543024),(344,72542633375163836296192038),(345,138555110105268),(346,9150449851753615007760),(350,292768064666533936),(352,292768064666468384),(353,292768064398032928),(355,1013428127685329041),(361,614085966046746478339783376943),(362,927808601366970415),(363,132506252238926),(367,819723859577913398),(368,6510215200),(372,10268778631),(377,4353868498392762998809),(382,6510313552),(383,968389382431260822),(384,963875881561735232),(386,139104395690160),(392,56826155056903920744022155),(393,53198934853679317580349574),(394,16644907176),(398,123709487775768),(399,138553498763357),(401,67707483715257492971192353),(403,113263389532298),(404,549489738181656602),(405,62128917176352),(406,139104664068210),(407,1126034062429274226),(413,1008889883777048600),(419,495439944778039310),(420,4169401059852140388369),(423,1116998272919207993),(426,1121528812326723753),(427,113811735650449),(430,1126034061355532402),(432,138553566240924),(437,139101174456496),(439,1135007169575239734),(440,1099002567986659442),(442,1139547610090487922),(444,1135030815048302737),(453,549505682576826430),(456,136902151110825),(457,864758206584176687),(459,1013426478418247825),(460,1949810),(461,118211795902578),(462,12349530259),(463,118211661160562),(464,9224389968030252286066),(469,16107815023),(471,16643973175),(472,7158178972145177116786),(475,927843786075037774),(477,8892402623948336414896),(479,4612217506412718727230),(480,53332488495136),(481,837769594503962681),(482,66528037625912),(492,6510313504),(498,16980598898),(503,12483256440),(505,563016481593212990),(506,1139516821147631770),(507,72845455328593169156866193),(508,139104933027954),(511,139100771664029),(515,1974459),(517,100617260548239),(525,138553499295900),(526,139102583791803),(528,66528373178424),(529,3800466176182080364561),(530,4501537040870077489214),(531,842273196212314227),(533,463918595744325646),(537,36876296218835554612404256),(538,53332488618016),(539,531485235276636207),(540,1139547061341569176),(543,6936818046562083356826),(544,138550948356198),(545,80273610948710),(546,134704335839346),(548,463901001410535466),(549,113259899117592),(551,1013426478417846350),(552,3800470679781707800623),(558,1067421839351775292),(559,136905641074802),(560,292766965087731744),(563,614076294640189575601580392472),(566,1135009370343432208),(567,1116998268691046464),(568,1859699),(569,106115490013355),(571,130857723052202),(572,105560700477504),(573,644071375254192175),(575,4464621029226292305958),(579,132504104689837),(580,130855843946574),(584,1017928977057505394),(587,15973441650),(591,1080977172481302582),(592,13892788359),(604,37783396492999086425514076),(607,4464621031976145002543),(608,128103306305670),(609,1139547610761887858),(611,76170591209447962200899616),(616,1085484072456175761),(618,8855301948774091194429),(619,968360241749172248),(620,963883582840430656),(621,8265006138415117197345),(622,842273746773524594),(623,1139540463198052466),(624,136353267245134),(625,1121512317907263602),(626,1139547610090717298),(627,67078129041467),(629,1695858),(630,614090802635468642497459511328),(631,9187564039926974111938),(634,508963937866612783),(635,6863013036624933077107),(636,6863013045421294633075),(637,4169428079254035619857),(638,292764215570333721),(639,6863013036624933150835),(641,138553498493024),(643,121510196109427),(644,869296444452053127),(658,67707778701016043375304728),(659,1139547610090455154),(660,12550643847),(661,76171551124775457265172594),(667,138550948356211),(671,837769594504372278),(676,846779546565165170),(677,16845856882),(680,309520677302424753542518931503),(681,8855446074956477890647),(682,1139547610761625714),(683,563013731606028348),(684,9150449852302700060736),(685,1139547610023583938),(687,8892402627797499576514),(689,66526963695648),(690,118209782366265),(696,1135044561695432818),(697,1139547610493157490),(698,76472896964804800561692786),(700,1139547609687883890),(705,102816619053134),(707,8744265651027836411951),(709,623997346519066691626903617670),(713,68727396483131),(714,64878568759355),(717,292766964349526048),(718,2056306),(720,14362271859),(721,508942496047685664),(722,66527433646136),(723,8265069192107898028065),(724,549505682375499838),(725,1139544861244498034),(726,76473782453560183587504307),(727,10336018579),(728,1085491219483205826),(730,1121523862846480534),(731,1080944184179867760),(732,1139543211977072834),(735,16980238523),(736,16643973235),(738,7932942210597533524001),(739,702641815480746012),(751,136355884990579),(754,113257684557902),(762,1139543211976966297),(767,968379483135492160),(770,1116972981198831736),(777,7932780074412939157537),(785,7158165463546593362034),(786,4868288383326301803093576500609086),(788,6899902018972895789110),(789,837749804301860922),(790,16980492402),(791,562985691509096496),(792,10335953035),(793,927821796849270862),(794,842273745229897842),(795,1008908579367706720),(796,80273610948698),(797,1008886590141939808),(798,544971292731129894),(799,9334921798841869369497),(800,68725987041312),(801,9150602989536860848242),(802,1135006073687965820),(807,6936809037162194616460),(808,9335169526510940274803),(811,118207097659507),(814,68010010394640720778674290),(815,7933027775691516592243),(823,1071980420332642446),(826,53332488495133),(829,842274297670189170),(835,131954281144384),(840,1139547606533513330),(845,105559626481696),(853,1139513522344271986),(854,1126007121710071922),(861,563014831990071355),(862,9335174029557523357810),(865,1071978221309386894),(871,837770147146031219),(874,842273745968218226),(875,1080977167783485511),(876,1085491220019953817),(877,9187410894443254759527),(879,517974436394754110),(880,1116998823077904536),(885,9224335906142623694962),(890,12483256435),(895,56524034345510701504708722),(901,9335178538105020178546),(902,75564763627946491797192819),(905,131953878491194),(907,1966191),(908,14161166451),(909,1117015860474355808),(910,113813211979918),(911,864770299802632225),(912,118211191783577),(914,1076463127560872050),(915,508963937799643153),(916,9335173996571838972018),(917,1080943082252017745),(919,9335178522163108290674),(921,123152148070432),(922,549504033309048879),(924,549502383840616510),(925,475412500584520231465588883470),(926,1080949679992873053),(927,8855301932278463569979),(928,10268819591),(932,123708951314577),(933,8265073695707928616993),(934,118211392749703),(935,16644751479),(937,136353804632183),(938,16644489335),(939,1139548159443673269),(940,1135030261869453344),(941,118209782169742),(942,36574175471421786570547247),(945,508942495175229478),(946,1117015860944019485),(947,76168082564871418391527452),(948,102265051529354),(950,1080977168454828094),(953,139104396050640),(954,9335178533711000649930),(956,14429659278),(957,14429667481),(958,4538191809097368838169),(960,963850593868234838),(961,549502383840280631),(962,1126024165750882418),(963,9335043399328464011404),(964,16912957563),(965,8265069192108703334433),(967,8855446047466539458593),(968,8855256877040736411698),(969,1134987379708313724),(970,864771402066083904),(971,837755852756664378),(974,123709488201848),(975,1139534414675984537),(977,12617998475),(978,1139548159443738797),(979,118210050842771),(980,1139489880159633542),(981,136902151151773),(982,968354193495605302),(983,113809789468807),(985,128107467563142),(986,13960339595),(987,963875885588340800),(988,819735405792378934),(989,139101174456477),(990,44131105699797613446176793),(991,9150593972441799458873),(992,1121496924475826326),(994,13893066891),(995,8301854572422441320502),(998,14831853600),(999,14429937811),(1000,1008889885924794401),(1001,932345737978658880),(1002,8265109705263225643104),(1003,1008911880117485601),(1005,12550611091),(1007,12550815883),(1009,614090803336724210853124178064),(1010,106115490029747),(1011,102814740168794),(1012,14430003350),(1017,702645110793838625),(1018,2048111),(1020,819734300173066256),(1022,136355548946544),(1023,68009899673635630839889984),(1026,614090803299299220424373952544),(1027,132504104575133),(1028,139104395731117),(1030,563014832191553595),(1031,1499283),(1032,544757698065646745701106008216),(1036,837770146475106442),(1037,837755299443515453),(1039,927847083804196911),(1040,113262583472192),(1042,136355616891085),(1043,1080966725309087856),(1049,7600923335263932358715),(1051,113809789468817),(1054,4611978786491785805853),(1055,968374534997622918),(1056,517946946456313882),(1058,102265051635847),(1059,100061598310439),(1062,1080980472493310064),(1064,508960090381475872),(1067,9224444017824461439114),(1069,1121502422503882887),(1072,55616786497414924738887814),(1074,4169432588351288385583),(1077,4464503913093844484121),(1081,4888650045273050160951217225138208),(1086,12282175630),(1088,9150670551779152240813),(1089,13892763783),(1090,1139543212044034234),(1092,139104396001450),(1093,12483256422),(1095,139103322112157),(1097,62266395009596707683442736),(1098,4169401060405050613785),(1101,463901001410535438),(1104,9335169500119573962904),(1106,132505044328583),(1108,5608490317826732245016),(1110,123157785567328),(1113,7674638260566769148044),(1116,1080943079768596527),(1119,4464621029225755320337),(1124,1695867),(1127,100617260548230),(1129,1013428127551553686),(1130,9150670558927856992456),(1132,1013424278791012509),(1133,2072783),(1135,563003285842698272),(1136,123709488201922),(1137,138548666654744),(1138,460559638333750857985344004128),(1139,85770161840156),(1140,136904298823874),(1141,1013428127685796034),(1142,1116998273120706712),(1143,72543149884003947343372326),(1144,4464621029226963279927),(1146,12953493680),(1147,1080966173405634672),(1149,62871522186868501603516555),(1150,1139516821147566234),(1151,85768752554011),(1154,1013430876330541209),(1156,15101296841),(1157,139105000063189),(1158,7084391982655930638369),(1163,76473782561663618685304988),(1164,968380584526274698),(1167,138553499295945),(1170,13892763787),(1174,118211594494102),(1175,1085495067438088337),(1178,12550643862),(1186,7084369463005371957271),(1200,9335178532060927746253),(1201,1071971074416623761),(1202,13892763793),(1208,86321730297995),(1210,1071974373018689738),(1214,139101174431901),(1217,13892796561),(1219,103916399648918),(1225,2048207),(1226,531478088182710294),(1228,113809789468811),(1233,2048241),(1238,596759038729620383174513614880),(1241,1085492319867273425),(1243,136905372475561),(1245,118210050629785),(1248,123157517099104),(1250,117661704511693),(1251,7158165463545855164550),(1253,4464404833902377828377),(1254,531472589483597849),(1255,1085491220020125890),(1259,16912441446),(1269,15101239504),(1270,1126006022265520285),(1275,139104396050608),(1276,1228939),(1277,968374534997680271),(1279,98968060395688),(1286,4612122903329330561056),(1288,1085466478122246234),(1291,120956816359563),(1292,124806851911818),(1293,106114483200145),(1295,1728663),(1297,8117522241875204046988),(1298,123708816728209),(1301,4169428084752130891790),(1305,118209782104209),(1308,14429692051),(1309,12952510513),(1311,1080981022584717456),(1314,648567828726947869),(1316,14429593735),(1317,644071377401937999),(1318,8855121781696299016225),(1319,594278926303804300747912888367),(1323,15101141145),(1327,13087727702),(1331,136352327721024),(1333,1121520017038917777),(1334,4464621008332886638617),(1337,66498742345067553988214924),(1339,1139532215182966941),(1342,118211594018951),(1344,508942495779250208),(1345,132504104698001),(1350,1135012665723715616),(1356,16980517065),(1357,1139547610023477393),(1358,136903627735234),(1359,136902889455769),(1362,1008911879848984609),(1366,86321730314382),(1370,864788446711185552),(1371,12282208403),(1375,113261912449102),(1377,102265051594898),(1382,2072687),(1394,139104395821250),(1395,13624287371),(1399,7379494858986439647366),(1408,118207634554904),(1412,1013431425616593053),(1413,4169256924873861890073),(1415,100063007858742),(1416,131953610121328),(1417,1139543212044009644),(1418,131953610055734),(1420,1139540462862303419),(1423,12550643854),(1429,106114684625049),(1430,106114214731921),(1431,106115490029721),(1432,106115020071065),(1435,8855364996965891448886),(1439,4464643547774855946295),(1448,1695931),(1453,3837386685927263756335),(1458,1080963973643624487),(1460,10537255051),(1461,968389382431228038),(1463,118207634554970),(1465,137455128305850),(1478,98967590600794),(1480,4464404830053214715921),(1484,837768498281513018),(1487,56826413423925238221193362),(1490,864793943195304000),(1492,118209782194321),(1497,121510397894802),(1500,123159665287320),(1501,562985691509030944),(1502,1008891537675518010),(1504,102814740168732),(1508,2072817),(1510,10268844167),(1515,968389382431170695),(1522,4169243410226689130510),(1523,102264246067216),(1524,4612231017210392829981),(1531,10537320587),(1534,12282183833),(1535,869296444452053111),(1536,869293696008462448),(1544,1013431426623226013),(1547,837749804301860987),(1548,124806650757288),(1552,1139534415615680706),(1560,995413729243398294),(1563,1121521114201645228),(1567,810742502202212376),(1568,98967590625448),(1570,927840490828922958),(1572,1139516821147631786),(1573,139104932995265),(1580,8264843986837359870045),(1581,1008905284121591904),(1583,702645114417979425),(1584,810742502202146832),(1586,98967590600806),(1588,14429913271),(1593,8264974609920868843616),(1596,299617156619161784526542594073),(1599,138551351009344),(1600,1080969473349263407),(1605,13825335343),(1609,106115489964177),(1613,1126006572088516765),(1614,113812004118673),(1615,10537345171),(1616,833228057832972320),(1619,14362787959),(1620,10537279627),(1627,4464621008333423632416),(1629,86321931640974),(1630,4612230989720387510304),(1641,4169256928722756698144),(1647,4501523500931586908186),(1653,131955220668463),(1655,8892402623947396743313),(1659,7600923328665922953231),(1666,4169401059855294529565),(1668,1121520016233611421),(1669,8892402623948269306032),(1673,6309281904905026920462),(1689,138554572234864),(1705,12214788211),(1708,1139535513248047272),(1711,139101174407321),(1716,138548129783824),(1719,106115422855313),(1720,8855301930079440609313),(1723,102264782938136),(1724,1117024661198004336),(1727,102266796204086),(1732,54408008319310178454085665),(1733,139101174341777),(1735,136902151053457),(1737,138552827412599),(1738,927820694115704847),(1739,7600761203479598972961),(1740,9297843639464321851425),(1743,1117024663345487984),(1744,8855139800492855271457),(1751,4612194978517702271008),(1759,131949382230128),(1762,113262180917326),(1763,131953878589552),(1770,1080994214576455824),(1773,13893034119),(1777,12349530247),(1778,12282110087),(1782,13892821131),(1783,131955757604976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f2109c5bf1a65 0x74c33c80c30efa 0x138c31e87068447 0x9dc351822316d6) (w 0xffc3d188fd0c36 0x52c0c88b65104e 0x74c33c8d330d72 0x75c0f381cf0356)) (q (w 0x6ae012801b0426 0x74e38381d30f21 0x15e40e985ad0d45 0x14d435c8919130e) (w 0x77c0e7801d1a66 0xc00d821303ae 0x12b40c541ab8356 0x75e012823683a7))) (q (q (w 0xeba0efc0250ed9 0x1cf433a41e787ba 0x9c109c6a30c36 0x371c0d2868e8447) (w 0x3dc01384d50d46 0x8de0788005104e 0x177403883ab09cd 0xf5c6cf8237026a)) (q (w 0x1a8c30d8dc70d1e 0x88c379812b004e 0x209c07b809d0f82 0x3de05c80050b5e) (w 0x88e3478dc709cd 0x10da11bc7170a3e 0x1ba401281910e2e 0x14413868f0497)))) (q (q (q (w 0x19e436e81e70b5e 0x14413823701ee 0x3de07b86790b5e 0x7be01281ef0dd1) (w 0x19e211bc2170495 0x69211bc237156e 0x32c35184d50262 0x94c07b85fd004e)) (q (w 0x8dc30d80f30a82 0x85c0f742378dd2 0x7be38b82370cf2 0x1c1a11bc02518f1) (w 0x3dc2fe870b1396 0x151c13a827104ee 0x940f7868f0202 0x92e012871703ba))) (q (q (w 0x92c0b1cd3302c5 0x58a125c0250e2e 0x1c5c12586a307ea 0x940f7868f0202) (w 0x92c0ee83b08497 0x1c5c0058013000a 0x92e01281ef0d1e 0x1f3c351809302c5)) (q (w 0x3dc2fe824b0262 0x186c0f7868f0e2e 0x1c9433c424b804a 0x1b7428f8517092e) (w 0x1a3c3e781ef0d1e 0x13c0b1427183de 0x7bc34782710496 0x58e01280130e2e))))) (q (q (q (q (w 0x90a0f7cd330315 0x940e44243804a 0x80e01282028393 0x92e470840d0875) (w 0x34cc6e381ab0125 0x6ae0d58dc68127 0x6a2138c4150f0d 0x9416141a9804a)) (q (w 0xa4601282c084f3 0x832157c0250579 0x941df420d804a 0xae6012883c856f) (w 0x109215dc02507e5 0x9443942bd804a 0x6460128190857f 0x21aa160c0250aa1))) (q (q (w 0x9447742c3804a 0xb4601285a88593 0x1892173c0250715 0x9466942eb804a) (w 0xbde0128be485e3 0x81a17cc0250dbd 0x9439a4207804a 0x77601281dc85f7)) (q (w 0xb4a0d3c025034d 0x9423342d3804a 0x936012824c8607 0x1ce216ac02505a9) (w 0x943c14307804a 0x1fe012807e8613 0x84a012c02502d5 0x15e20b5c2950516)))) (q (q (q (w 0x1904384816b0f9a 0x84e251818a82d7 0x2c4414ac1ab0405 0x34c093430d804e) (w 0xc6e1098590862f 0xf540d587fd0405 0xcc63fe818a864b 0x1a8c3c789bb1ae1)) (q (w 0xeac19843458de6 0x1bcc374816b0356 0xcc61868325068a 0xd0c2c18d790529) (w 0x1bcc374816b0662 0x5ae1868325068a 0x1f4214ac02708f1 0x35c5eb430d885a))) (q (q (w 0xc961f2872e81af 0x1dd204dc54b0135 0x6ec5d943318a8a 0xd1628889cc8377) (w 0xba104c0270411 0x56c12d402f804e 0x6e62a381b882b7 0x51a11bc50f046d)) (q (w 0x12940164147804e 0x5be2a2816e805b 0xc42127c027049d 0x37bc0c5425b8016) (w 0xd2e1e485b48623 0x62a1b9c1d701e9 0x17040c543818b42 0xe1e6a9818a8707)))))) (q (q (q (q (q (w 0x12021c5c1150315 0x63a1cac47d0b1e 0x1361b6848f009a 0x63e27a84470351) (w 0xe8e37184230321 0x62a1d2c74f0315 0x322c1c943a78956 0xece37a818a8753)) (q (w 0x9ca059c0b30419 0x3ec4f6828908e6 0x176c09e85fa841b 0x155424a872884e7) (w 0x25f40bb829f0f56 0x8a6114801482ef 0x144c0c584ab0bf5 0xed647180310c02))) (q (q (w 0x260c1bd810f0119 0x1b2c0e18a8300e2 0x64425684af0e2e 0x2341fb8062877b) (w 0x70c541806d0e3a 0x365c6d0807106f6 0x12a425780db077a 0x12b409f86a10322)) (q (w 0x64425682730322 0x12b42fd806381b6 0xef664f844280db 0x6442568ded00da) (w 0x1b425085fa80db 0x1b60318191095a 0xefe31984a70b6d 0x201c59880671889)))) (q (q (q (w 0x112c0c884af19d6 0x3182036c06300da 0x176a14bc29b052e 0x6442568619026e) (w 0x2e43a5406d80da 0x5cc6f684a1002a 0x7540c884af0ba6 0xa6e216806d00c6)) (q (w 0x2494250874b0f29 0x37b441043c99042 0xf2405f80b90f2a 0x7540b9829b0282) (w 0xa6e031842d00da 0x1fa20cbcc19032d 0xb5c35c40b38166 0xbe617c87808793))) (q (q (w 0x18e429c851d0425 0xe45ad87808427 0x18cc2db8b1908aa 0x6442758bc908d6) (w 0x84c36084e50d7e 0x1bfc3c287b904ba 0x110c0a482db029a 0x128c0ee42138b1e)) (q (w 0x84e22182130a2a 0x264221851b14bd 0x18ac0a2862b0d5a 0x5242c784a30426) (w 0xdac34b42138886 0x64425681dc84bb 0xf9e221836b8a2a 0xcc42db876304b9))))) (q (q (q (q (w 0x1e4a12ec2d9029a 0x11240d6825d031a 0x147425681830c72 0x215c37f87b902ca) (w 0x52416c82130b3a 0x64422183e7029a 0x26604c862a8307 0x1afa109ca5f0cd5)) (q (w 0x143c3c0825d87aa 0x62a1f3c4430a36 0xf9c0c543eb994e 0x146c28e821287db) (w 0xfc600981828427 0x18221f9c22104f1 0x18c0c543f59a0a 0xfde0138031075e))) (q (q (w 0x1e2429c820d0c29 0x4cc1fb85350492 0x1b84145860a8493 0x7430a83250a82) (w 0x4cc031861f040e 0xfde12480270062 0xcb43ab81bb06b9 0xa7c450802f04fa)) (q (w 0xfdc51c897d0f76 0x1d5a124c24907ca 0x1744be88a10a8a 0x18c0ee824884fb) (w 0x9260138031075e 0x18545e085950c15 0x317c0388a490252 0xc41d7813300c6)))) (q (q (q (w 0x2621aec249004e 0x37b451c8c9d1492 0x54309888287ef 0x28e46f683f707f7) (w 0xc41d7813d00c6 0x926124835d004e 0x13aa1aec2170315 0xfde12981150612)) (q (w 0x317c51c8ded07f5 0x2f043cb860a87f7 0x1c452483f70252 0x18c013803107f6) (w 0xfde1248133027a 0x182c6b780291b11 0x3ec14043fb9b1e 0x28e450d8c411732))) (q (q (w 0x4cc01383fb0f56 0x772099c2491b1e 0x4541ae42818a32 0x9c018825307f7) (w 0x4ce124813300c6 0x10160958b690c25 0x31820ecc02703b1 0x56a204c807136e)) (q (w 0xa5c63082cd079e 0x35a415e415b8f56 0x740ad839102ee 0x1eac20485dd0ba6) (w 0xfdc0ec806303ba 0x4f4124813318be 0x10b42928c5e8267 0x9c1408030827b))))))) (q (q (q (q (q (q (w 0x4cc09e84d700da 0x37b403a822882b7 0x9c46cc82fc82ef 0x216c09382cb021e) (w 0x285c02f82290c26 0x1eac1e78a9d015e 0xd940ad801d0be2 0x28e420281770be6)) (q (w 0x4cc09e84d70b86 0xf943ab88a080bf 0x238c0c540af92fa 0x17c1d780af03b3) (w 0x10140ad8177003a 0x4f451c84d700da 0x17e01380310266 0x1f52057c31d0bf1))) (q (q (w 0x220c31d41339472 0x4f651c8ded01ce 0x39c01f864f04b5 0xa7c4be81270252) (w 0x5de4e0818a82b7 0x3ec4568191095e 0x17c09e86c7004e 0x80401381768453)) (q (w 0x8a40c884af02b6 0x4f602f813d0d8e 0x4f414481f5173d 0x4a40738045007e) (w 0x9c51c8229024e 0x18c431d403f80be 0x292412987cf177a 0x1b944e0818c827b)))) (q (q (q (w 0xcb448b415b8952 0x1be405a80a307ca 0x1a2c456802702b6 0x4bc2ec8a830de6) (w 0x64402f80af0c2e 0x31cc16540a3805e 0x56c37c8d8b059a 0x9c54186f30146)) (q (w 0x124573800b027a 0x17640c8806b0252 0x2bc01f8617025e 0xa6437c400b80be) (w 0x6dc3798c5b02b6 0x12601381c3037a 0x2c02480890625 0x1ac09480410322))) (q (q (w 0x185c09785d91492 0x39402f80af007e 0x185c09785d91492 0x2e02f80af007e) (w 0x62a01fcc2103f5 0x1e240e1804999d6 0xf541d7803f049e 0x1da408280710026)) (q (w 0x12bc103879c8113 0x305c16c87490c66 0x22451c826d144a 0x292400580270062) (w 0x190c04082ce8113 0x7421d83c707aa 0x305c040c30900e2 0x3340178a49029a))))) (q (q (q (q (w 0x3340388633095e 0xc404481270252 0x226524800b004e 0x9c38683d50ae1) (w 0x1f940f540a391fa 0x2464051854b04c2 0x20409387cf004e 0x1e4c3198539095e)) (q (w 0x49c09488fd00e2 0x1f3c0c18639029a 0x14e418440819492 0x14ac16d8a6a8147) (w 0xa14051801d0f0a 0x18cc257854d04de 0x534624879306f2 0x3ec3e781830c72))) (q (q (w 0x27fa051ca490102 0xb3416581bd03e2 0x35bc04080a304be 0x2c01380310112) (w 0x2261bf88e08103 0xfc020836111f6 0x2040078ca90c62 0x4bc305403f8016)) (q (w 0x4bc30c40818b9a 0x3e425680a38bb6 0x62c1ea83ae816b 0x56e1d7818a81cb) (w 0x20405a854106b9 0x9c01880f9016e 0x2d601f805f015e 0x9c0188be701c9)))) (q (q (q (w 0x2bc01f812f0016 0x15040ef40e580be 0x20441d780810c2a 0x10ec4e783cd07aa) (w 0x17c057801d1212 0x4a403980e5001e 0xc4005803f016a 0x30445114081804e)) (q (w 0x14641d940e5879a 0x9c0188081037b 0x2d409480731916 0xf240428c8a8103) (w 0x12b405184af0952 0x157c0df83148147 0x273c1dd83d307aa 0x186a05ac3770966))) (q (q (w 0x176a0f8c5dd025e 0xf540fac5e105ce 0x8a6475824b08da 0x6cc3b4847b0c31) (w 0x2d40f88229025e 0x17c05780270062 0x8a6040803f0016 0x1da403b8845062d)) (q (w 0x206040803f0452 0x8a62e8812f0c1d 0xfc02f80af0102 0x9f415d86c08103) (w 0xdc42ba80a48493 0xf543ce82490c86 0xb7416d82e505c6 0x2c51c802f004e)))))) (q (q (q (q (q (w 0x74414f8024814b 0xf5447083af038e 0xc40518081014a 0x2c02f80af004e) (w 0x4bc3104081807e 0x144c0c640a38bc6 0x2dc25480270062 0xa2414580a303e2)) (q (w 0xfc040852103a2 0x72051c05f015e 0x1f1408189cf084e 0x4a2052c027001e) (w 0x1da05bc31700ee 0x4bc5e041d18cae 0x74409580d3002a 0x12220e8c7cf016e))) (q (q (w 0xd0c05a83770966 0x273c0e8801c8493 0x92405b80fb0452 0x17c05780a3014a) (w 0x28e0058081007e 0xf5430f812f0bc1 0x2c01f805f015e 0x10fc12d405f8146)) (q (w 0x2141658077008a 0x2c7c07d82890a52 0x20401f800b00be 0x64400580a304ba) (w 0xfe00d82d48017 0x2c4a022c01b03bd 0xcc003405f88e2 0xc2019c0c70a12)))) (q (q (q (w 0xbec3794081840e 0x541cf83ca810b 0x30c3bc84a106a6 0x4dc20a85c68147) (w 0xf2c390839f0c76 0x10c25083530146 0xf5c316877b0ef2 0x7400580c30fd2)) (q (w 0x14244be80b08147 0xc943d480050066 0xf941e880a30f4a 0x2c3bd87790086) (w 0x226c51d88408147 0x7ac62484430c56 0x2960c880270306 0x44595824104c9))) (q (q (w 0x12840524095812a 0x3c43bc804300ca 0x25f408440a58ef6 0x29403b8509000e) (w 0x1de402180c3012a 0x37542b740a58ef6 0x20241ee82cd0bbe 0x2960528157053a)) (q (w 0x141c03084151861 0x1dec0138031014a 0x28c0058d5f0186 0x28e44d844280c3) (w 0x210413b82cd035a 0x149c60b815a814b 0x53431581e9014a 0x362c0c88c8b012a))))) (q (q (q (q (w 0x184524807101ba 0x30c01380311abe 0x3c43bc804300ca 0x62a030c00b0ef6) (w 0x5445c6853902fa 0x1dec02180950f26 0x1c464587e91492 0x29606181910ef2)) (q (w 0x2946b781e70049 0x6443bc80711916 0x5340a5852a814b 0x2de42382c8815f) (w 0x31e40384870209 0x6ac0d9817505ed 0x9c063818b1ad2 0x10c052800500ca))) (q (q (w 0x30c4418c8b0ef6 0x1de41ee83af0322 0x2c408582ca818f 0x1406380330a12) (w 0x2182019c3d10ef6 0x62a058c2cb0216 0x44c29c80b117fe 0x54431d8b8d00da)) (q (w 0x1de402180950f26 0x1fa405283d70ef6 0x2c03080330186 0x732052c0270062) (w 0xe7c04e83dd0566 0xc401980a502a6 0x1dec3bc8043004e 0x2c06187e900c2)))) (q (q (q (w 0xf6c1748aee8067 0x23d416581ff01de 0x8f40ac80c30ef2 0xce01980a58016) (w 0x10c03280a30321 0x66404a81ad0ef2 0x1dec06182cb059e 0xd441a68340812b)) (q (w 0x3b426880488147 0x67c051819100ee 0x1de402182c50342 0x904008801b0a32) (w 0xc401980a5012a 0xf4417683cb004e 0x106c061892d0fd2 0x327c3bd809f07ae))) (q (q (w 0x1da058c0610016 0x324c0ce819b0146 0xbb420d80b1059a 0xf441eb892d0796) (w 0x10c64f8011013e 0x254120877b0ef2 0x9c0188061014a 0x4600580c30fd2)) (q (w 0xaec25c8c0100d9 0x18e41eb863b0802 0x9143028793059a 0x18401980a5012a) (w 0x10c00880270062 0x1b6005877b0ef2 0x27e1eb85570c75 0x28e0c884af0c65)))))))) (q (q (q (q (q (q (q (w 0x13cc021809f0c71 0x1e4c302806d04ee 0x10c04a82450022 0x184005877b0ef2) (w 0x29401380310066 0x4432b87788023 0xca2005c00b0066 0x461c7871f024a)) (q (w 0x1bc4258850f0109 0x434008859d0b22 0x3c432b8a7d07ba 0x34c08b8191024e) (w 0x2c03781731376 0x2c0d385a68023 0x2c08b8191075e 0x6ec0d140338062))) (q (q (w 0x3ac00384450736 0x31410f80d70d9e 0x26ec0088033043a 0x1400583d702e6) (w 0xf7403a802300de 0xcfc2b7400781a6 0x29dc07780fd023e 0x44056822d0542)) (q (w 0xf6c39083d702e6 0x24005800702b2 0x1e00c806f01a6 0x1bc2008c7190795) (w 0x6635085db0282 0x1e06980070255 0x273c2e2812303e1 0x2a9400e80fb063a)))) (q (q (q (w 0x2924441812b024e 0x34c00480050016 0x1d401f4023800e 0x2a941ea85c10322) (w 0xce005800700de 0x37c2e7812f0c19 0x34c019812a807f 0x2f9c09d821a8067)) (q (w 0xc7401181df00c3 0x34c32e801d139e 0x2c0038aa50066 0xa9a036ca490012) (w 0xf54539856711da 0x29f40ed8445108a 0x31a4095840b024e 0x28fc03682170062))) (q (q (w 0xe3401183370672 0x197400e830f139e 0x292455280d30012 0x1b6019800b000e) (w 0x2932037c0330b39 0xf54023813b03ea 0x220c095801d139e 0xcc0118789063a)) (q (w 0x34c037806d0496 0x2c0038a49154a 0x4e430f40078012 0x6440d3850d08de) (w 0x5cc03883dd0f16 0x1c40c3800b0fae 0x4143eb80c302e6 0x1f5c061812b0016))))) (q (q (q (q (w 0x143427340238016 0x12bc1ee86f7030e 0x8c3bc80710f16 0x5cc0c880e9020a) (w 0x8e00587d70186 0x1e2c25781e709cd 0xc400587d70322 0x3a40118bfd106e)) (q (w 0x2c3eb80c302e6 0x8c035812a8047 0x2c3eb80c302e6 0x17fa019c1330047) (w 0x1b600580c3061a 0x2c1e8830d0151 0x1b2019c0330046 0x74c0c8406f9952))) (q (q (w 0x110c04ac217010b 0xc40038971155a 0x1be03780711752 0x22c04681790075) (w 0x27e07c811c8077 0x105c48f83350075 0x14c04f801d00ba 0x1c061806d00d6)) (q (w 0x644257835c80a7 0xc40038a390c66 0x14c4b8806f1752 0x4cc011803300de) (w 0x28e40a140338046 0x30c5fb800b000e 0x8c019800b154a 0xf5c09d88a88047)))) (q (q (q (w 0x3c34b85d10fd2 0xce003800b0772 0x1a02029c03f0639 0x39202ec5cd0276) (w 0x15e1eb80f900ae 0xc7402b87bd0f29 0x1c0058a3907ae 0x2c1eb805280af)) (q (w 0x14e005805280db 0xcc036805711c1 0x7421d40578046 0x1a9c5f486a880db) (w 0x187a037c6810c1a 0x53c03781310ece 0x92c21d83fd1822 0x1be1ea800b0026))) (q (q (w 0xaec2e3888f0f25 0x1e5430280a30262 0x2c1ea806d00de 0x1b61eb831d000e) (w 0xf4c47083330075 0x1c43a482d9000e 0x202036c3d700da 0x213400984a71466)) (q (w 0xf34470879d089e 0x1b41c4837f070a 0x222036c0570046 0x8c02b806d001e) (w 0x238402a803a80df 0x3c00383d707a6 0x15c036806f00d6 0x2f40c340238046)))))) (q (q (q (q (q (w 0x19444d819080ab 0x238406a86ac80af 0x1b621d837f058e 0x1034208817f11c1) (w 0x1e2400d806100da 0x8c29a800b063a 0x186011800b09b6 0x1b6038871d010d)) (q (w 0x305c4b888e701d1 0x4e408b806d00aa 0xf443f4821b115a 0x30c01180070016) (w 0xf5c011801b00c2 0x1fe40d4402380c2 0x35409480650322 0x1a8a02ac13b024e))) (q (q (w 0x30c18e80550246 0x18c409481271902 0x33ac3e7800b0206 0x30fa02ac0230322) (w 0x5440a9813b0ef2 0xcc00a807702aa 0x2c01187cf0f2a 0x9b42e24015800e)) (q (w 0x8c3e7879507ae 0x972019c0070016 0x1f3c3d68033040e 0x2dba019c023000e) (w 0xffc11580330a72 0x541eb85c5126a 0x33ac02a87950306 0x6443e780070016)))) (q (q (q (w 0xaec11540338046 0x104400e8605126a 0xf5c12a83d50b8a 0x1e543198015095e) (w 0x6443e780070016 0x238200ac0330046 0x49c0618053038e 0x5400781030c62)) (q (w 0x2c0200ac0230066 0x1e5449a8c9d0f7a 0x8c3e780150f8a 0x1712019c0070016) (w 0x1f143ca803307ae 0x1f3c003800b002a 0x243409340158046 0x1f5c0b980c3027a))) (q (q (w 0x5401180070016 0x4cc09f80a8800f 0x1c4dd81d5154a 0x1e0058023002a) (w 0x62a005c155015d 0x124c26140158436 0xce22985a48047 0x5c2029c18d0df1)) (q (w 0x1a6435486a10a72 0x14c37240558d3a 0x18617a82f280a7 0x4c16c81830905) (w 0x2e342ca8b9880db 0xcb4150820e80df 0x21e14386c48103 0x35a2044c24300f5))))) (q (q (q (q (w 0x11744d6409f89f6 0x9e2051c4f304f6 0xa540c540a5836a 0x2b61a285ee8153) (w 0x2582057c4b102dd 0xe8c2f140b18a8a 0x30e2568190817b 0x31e30c80d90bf5)) (q (w 0x1bc206bc32111a5 0x1d540c540c7818e 0x1dcc18588d481cb 0x299c0fe40e9891a) (w 0x35c1ac40eb8d02 0x62a06bc4b50cba 0x14ec38740ed9116 0x9dc2d140ef8d26))) (q (q (w 0x4160118a9c81fb 0xc12084c115070d 0x22144448b130326 0x22600380888217) (w 0x44e21d89090719 0x1b0a08ecb150315 0xeec21d81ad00ae 0x15e1a182d706ee)) (q (w 0x1b6004800f00d9 0xba08fc26b0e05 0xbe29384e50142 0x1c0c37386410de1) (w 0x85c0c58191095a 0x472050c8db1192 0xdac33b411d9afe 0x49605084eb004e)))) (q (q (q (w 0x4941408c8b0321 0x371c1b18562825f 0xfbc092835d1b8a 0x4ce1ae88ad06ba) (w 0x15546ac86bd0721 0x4ca017c02f08d2 0xeaa099c12f0416 0x4bc1058133024a)) (q (w 0x49424f8386825f 0x4ce013812f0a7e 0x50633f8daf0ce1 0x62c3aa802f0b21) (w 0x16740a080271afe 0x19cc33c849f0266 0x9c09781250cda 0x202402f820a805f))) (q (q (w 0x2c3c01382de80bf 0x9c6a980270cda 0xbc02f867f0416 0xbe013812f024a) (w 0x337a02fc2f50689 0x1fd40de412591fe 0x1a417b412f8a8a 0x37145f381338366)) (q (w 0x5060b2835d0126 0x504380888b040d 0x1ab40fd819107ae 0x9c3168039096a) (w 0x215a0a0c12f0a8a 0x12d416e800f05b2 0x35dc16183ee82af 0x3d41ae816502b3))))))) (q (q (q (q (q (q (w 0x55c3cf819101da 0x5be0a08545042e 0x6420b8c327032d 0x371c6e28be709f6) (w 0x5bc07a827f06ba 0x85c07681798282 0x151409780270d5a 0x17c1f740ed805e)) (q (w 0x3d41ae8dc51aee 0x5f4445824282fb 0x50407a816f01da 0x156a076c717005e) (w 0x77c0a0c54502ae 0xbc0768115042e 0x1e2410b820281db 0xa02076c0ed02af))) (q (q (w 0x12d41cc817f8e2e 0x60e10b811503be 0xcf437581b71165 0x118c1cb841f04d2) (w 0x363c1b0801d075a 0x61e1f4826314d6 0x2a64572837d11a9 0xbc0c9c4b1091a)) (q (w 0x58404c419781da 0x65c004800f0026 0x12c402b4161842e 0x3194055844280af) (w 0x6fc02b841f00ea 0x27ac21d89c50d86 0x2d468588810f6a 0x15e25881f306ee)))) (q (q (q (w 0x252055c4ad06b9 0x11040c540b58f12 0x15c0c88c8b016a 0xba0cbc217016b) (w 0x5840768217016a 0x6660328128816b 0xa940cdc3a70791 0xbc0b080b50d6e)) (q (w 0x2d607684b7042e 0x6441ea84ef05a9 0x1ada0b0c115042e 0x2d408a81610336) (w 0xbc10b80ed096e 0x2400783f0816b 0x1ee003807a81db 0x7e047801f0f65))) (q (q (w 0x1c5c4648089005d 0x1b616e806c8113 0x1ba047c3ab0485 0x1ec28f8d5f165a) (w 0x1be6c583ab005e 0x5660b28159011d 0x37146e384fb17cd 0x1ec0ac806f011e)) (q (w 0xaf4365406f805e 0x1bc37886fd1116 0xbc03d851f0322 0x147c012406f8112) (w 0x147c0378024811f 0x2241d5802f00f6 0xaa2044cbc900df 0x23415681a1021e))))) (q (q (q (q (w 0xdec0e18a8311ea 0x74a046c0711306 0x1e240c8807b0a3e 0x1862087c089005e) (w 0x9cc09b84a1077a 0x23408786f10bb6 0x1bc017800704a2 0xb540c8406f8112)) (q (w 0xbc03d851f011b 0x1be044878900de 0x63a044c3b50be5 0xc4017410f80d2) (w 0x5ba017c02700de 0x15140a0806d0b72 0x147c01284b5005e 0x5f2037c0b500f6))) (q (q (w 0xbc0ad888b02f2 0x1be05a800700de 0x1be037878902b5 0xbc0378193032d) (w 0xbc0b0818280df 0x4bc356406f80de 0x1b02097c0270a8a 0x1a0c35c812f101a)) (q (w 0x23a097c06f075e 0x1ec09784b10662 0x1bc16c82dd016a 0x97412186b0811f) (w 0x1bc0478521022a 0x23e38b806f805e 0x64c0c880571915 0x584047806f005e)))) (q (q (q (w 0x1ada02bc02f011e 0x15e03780570186 0x15c01387550239 0x15c025802e80df) (w 0x12e037820b004e 0xf542e584fb0001 0x50454d81910cda 0x12c33b802f0cd6)) (q (w 0x1be02b80270cf2 0x23e33b81450cc9 0x329c35d40b5962a 0x1bc33f867107aa) (w 0x9c02b8665162a 0x164a017c04b005e 0xe6433f84ad0a2a 0xbc2588c4b0322))) (q (q (w 0x9c02b86770cca 0x11c4328402f8096 0x86c168404b82fe 0x5202bc02f0d42) (w 0x1a1c02b4015805e 0x371a02bc02f0d4e 0x85c00a406f996e 0x2942ec411d8756)) (q (w 0x561d58014814b 0x8946e38a810321 0x64446d811d04b2 0x1364016411d840a) (w 0xb601786a10d46 0xeac10b802f0725 0x222c4788dc6825f 0x474003802d025e)))))) (q (q (q (q (q (w 0x2d6a016c8db0322 0x1bc437986c70e36 0x236c08e807b005a 0xfbc12c402d8322) (w 0xb401786a7040a 0x86c1c9402d8322 0xbc35084ad042e 0x1fc016411d8322)) (q (w 0xfbc0e9407f823a 0x64410b807f0e02 0x1c4074835a80ff 0x62a097c4b106f6) (w 0x4bc00c84ad022e 0x1fc0c88217005e 0x7046224117805a 0x11443c585a70102))) (q (q (w 0x27da01bc07b006e 0xbc44580370066 0x42c21e822505aa 0x6440258117042e) (w 0xce08e807f005a 0x43409784510da1 0x1fc03d80330e02 0xb40c8810b087a)) (q (w 0x63434e402d805e 0xde01681568067 0xb4354853b06b9 0x1a84061802f0d02) (w 0x74c381404b805e 0x74c346407f842e 0x85c0c8807f197a 0xb43c4804b005a)))) (q (q (q (w 0x32ec250815c80ff 0x4441bd807106b2 0x62c14d84ad1916 0x4fc19d84b1042e) (w 0xdc03f804b0322 0xde0168789005e 0xdc37882010109 0x1c0201bc02d042e)) (q (w 0xb401b80ef010a 0x2b341ae402d842e 0x12e26c80ac806f 0x10ec4f58825083d) (w 0x32f4381407f86ee 0x644256868d0d42 0x206017803706ba 0x1bc042c02f0435))) (q (q (w 0xafa037c0810322 0x86c1e184df0b62 0x12c4246806d0036 0xb4102802f00de) (w 0x2043c480810a6a 0x21411283c480df 0xde01b888b1b8e 0x2dcc48585b111a9)) (q (w 0xdc258848d1532 0x55c01bc02d0a8a 0xbc05586a08103 0x4ec2ed40858322) (w 0x19bc0838071018e 0x62c645837700fe 0x85c04280950d6e 0x64401b806f085a))))) (q (q (q (q (w 0x1e2401680810962 0x254380402d806e 0xb601683ef005a 0x74082403787f6) (w 0x2a7c20a802280df 0x21608a82028103 0x1aa204ac217005a 0x2c457240338066)) (q (w 0x12c42a2806d0962 0x2c63568a9c815b 0x1adc19d89c5153d 0x12b4031837b0d42) (w 0xb40c880370536 0x284003802f012a 0xdc0e986f0806f 0xb40c88115042e))) (q (q (w 0xb5c00384ee806f 0x12b415b40638686 0x85c34686810d2a 0x12b409240a1805e) (w 0x1640a780a10316 0x85c0178471015a 0x6441a182d7022a 0xe640168095006e)) (q (w 0x85c04680950962 0x178a016c02d022a 0x185201bc621026a 0x3b41ca4095948a) (w 0x1552050c2dd05b2 0x2b62d182770b0e 0x37c3f184111211 0x4ec30140c3800e)))) (q (q (q (w 0xcdc2b640c78bc6 0x3b6208888f0226 0x3be2fe81310c35 0x12dc52b83e10ffd) (w 0x7c4b141058a9e 0x1c4259892f06f6 0x17602e85ec803f 0x43637882d10ded)) (q (w 0xc1a047c02d011d 0x446464868d0e26 0xb43aa8d7f0725 0x44e0c88717005e) (w 0x1d6c467809d09ed 0x1c5c1c1409d81aa 0x143c10141179192 0x35a08ec6f70de2))) (q (q (w 0x12d42ce806d01aa 0x32c0f288ce81af 0x35c1288125828e 0x44c4648083023a) (w 0x12d408b859d00da 0x3443a683a481af 0x44c464871701ae 0x1d4039812481af)) (q (w 0x45c2ce806d01ae 0x5a2036c113096a 0x32a430b40738f2e 0x39206bcaa50c76) (w 0x6440168677095a 0x3940168d7e81cb 0x64401781c481cb 0x17041cc41139192))))))))) (q (q (q (q (q (q (q (q (w 0x28c38141178966 0x1bc41bb83990b72 0x1a3435b87010192 0x64408b807d095a) (w 0x394464806d0966 0x3443a640a38226 0xddc46c88448227 0x1cca08bc8a50012)) (q (w 0x64403e84ad06be 0x39406887af022e 0x1c0a08ec06d0146 0xd6c07486e711be) (w 0x1f425686f1023a 0x1f4c03a84b30322 0x1ebc08b80050006 0x1b405180e501a2))) (q (q (w 0x28c07281130e9e 0x181455b861e8007 0x162ac80c90272 0x376c31d80cb0e95) (w 0x2adc0ae818a80eb 0xb5c2dc897500fe 0x376c002807506ee 0x6441a1802f04a2)) (q (w 0x1c3a7806d0966 0xb400180311192 0x1605486a28007 0x1c4104887d0fad) (w 0xd5c3eb406d8646 0x42400140a382e6 0xb433c84a90153 0xe2c00140c98322)))) (q (q (q (w 0x53c2d140cb8e2e 0x3a60eb807a81cb 0x512084c11509cd 0x12b436d4113895a) (w 0x1c439582e0822f 0x14542d086f1013a 0x13ac0648ddb0196 0x19dc65381d28193)) (q (w 0x19dc25680a88197 0x2c2054c191005a 0x32c054859d009a 0xb400181150322) (w 0x2ad423b404d8192 0x123c1b68355099e 0x2740388a9d0642 0x376c01783b914be))) (q (q (w 0x27600184b30732 0xdca058c1170e05 0x1342598399013a 0x32e00181150192) (w 0x32c25686410dcd 0xe6446d81910162 0xc06484b3009a 0x1a2c08986f0809b)) (q (w 0x12cc0c88399009a 0x1c5c084404d8192 0x1682058c0030222 0x13400180b107aa) (w 0x27427740b189d6 0xc054834305ae 0x136275804d0162 0x5c30481b103f1))))) (q (q (q (q (w 0xbc33386650cf2 0x2ec4c1409d805a 0x37b40a1807512ca 0x28c0368107156e) (w 0xfa406f406d9bb6 0x1ae202cc05906f2 0x145c002805905f6 0x1b403d84eb11b6)) (q (w 0xb401881150322 0x18c0268003005e 0xc026803100da 0x1bc001c02d005e) (w 0x1b4a002c02f0d2e 0x2d2026c685141a 0xbec0c84059805a 0x18c19583b680c7))) (q (q (w 0x77a031c5c10006 0x214031406d8006 0x145401786a080eb 0x328410c407580ea) (w 0x44118834b03da 0x1182051c0d509f2 0xc01786851066 0x6c40518ab70656)) (q (w 0x2a601780e48147 0x64403180a300e9 0xc022406380b2 0x18c07a8517008b) (w 0x1cfc07881a480c7 0x22e44fd8ba90eb6 0x1d606a81630d46 0x33ac10a8267068d)))) (q (q (q (w 0x1cfc2cd40a38d9a 0xbbc03a80a31752 0x1a8c0c880d50022 0xc0b1868f005e) (w 0x16602c806311ee 0x23dc0018ceb06e5 0x166031819100b2 0x8542ec8069068d)) (q (w 0x185a031c6c719d6 0xbbc031407583f2 0x1d455b8ba90022 0x19cc001868b01aa) (w 0xbc34f81b1005a 0xdcc0c880590de6 0x64467580590c6e 0x2b433f40598006))) (q (q (w 0x6c46bf8259141a 0xbc33386650cda 0x3aa031c003005a 0x1d60018ceb005e) (w 0x2192024c0030091 0x222c1f7836308aa 0x10ca051c0031b8a 0x28c03684e106c6)) (q (w 0xc0c88ceb00ea 0x146d786a880db 0xc01786990d3a 0x1b2002c06d00b2) (w 0xc0264075810a 0x63c08f86e6809b 0x62403a804d00d2 0x1bc0548ba9042a)))))) (q (q (q (q (q (w 0x297c03680050362 0x16401783b900c6 0x16001819119d6 0xc0168b3705c1) (w 0xbc12b869a809b 0x85443240638006 0x13b43658455179a 0x20c031832b0da2)) (q (w 0x13602680030322 0x644675802f03c1 0x45400280f50006 0x146c17d4063809a) (w 0x1b608a80030d96 0x146c6c98bbb0d19 0x6c403680ad0092 0x3d4026811500c6))) (q (q (w 0x160c88059000a 0x64467587fd0445 0x2832024c0050006 0x1a3c01786a31902) (w 0x692026c191000a 0x1345d4861b01e6 0x9ec06a81150dd2 0x19e4024806f0e12)) (q (w 0xc02c86b9005a 0xbc00286a30d1e 0x64467580050622 0x1602481150006) (w 0x1bdc28788ad0405 0x131a024c0050de2 0xc35a868b00de 0x1bcc0c881b100b2)))) (q (q (q (w 0x12401780050d3e 0x1260428048809b 0x12428d804d01e9 0x1732002c0050de2) (w 0x1a4c342868d117e 0x170402240498006 0x64404e8004808b 0x126024868e809b)) (q (w 0xfba00ac0030029 0x21f411180e311ca 0x3794407814700d6 0x13400a80030756) (w 0xac27c40598322 0x35406780110cbe 0xd439340118006 0x15041f7878917ce))) (q (q (w 0xeac0c58dc51116 0x124001802f0396 0xeac00a80590446 0xc1d5838b0006) (w 0x1d3c1f98c68802b 0x6443fe81b1009a 0xae00a802f14ce 0x1a8401ac81b0b45)) (q (w 0x28cc07a8def0a36 0x6440178263101e 0x140158015009a 0x33dc1b3818e8093) (w 0x1a8c34c86a10b9e 0xbc64080030756 0x17341b3810e80b3 0x18e00186850d1a))))) (q (q (q (q (w 0x1b628d83d501e9 0x1c0a008c0110b41 0x168c13b827b01da 0x18c02c80110b3a) (w 0xeac0c8802f1902 0x54015806d0092 0xd40018005009a 0xac036804900b2)) (q (w 0x1bf40c88005002a 0x1400a802b00da 0xf9c60b80e2802b 0x3c00986970d72) (w 0xbc0c880150012 0x22b40864005800a 0x140188de50106 0x5600183ab005a))) (q (q (w 0x6410a8a4b10f9 0xc01785a7154a 0xb4002803100f6 0x16543f94015802a) (w 0x18c4654887d00e6 0xeac407814700d6 0x3794003874f0006 0x15c01680050062)) (q (w 0x31415186ea8057 0x2b0c4fc814b01da 0x30443e817b0816 0x15c00380030186) (w 0x14018880f0b3a 0xeac0228025005a 0x14003874f0006 0x271a00ac0150056)))) (q (q (q (w 0x2ff443e839d0086 0x4fc06b40258476 0x1f5c0838ab70412 0xae6f2802503aa) (w 0x30443e84ff0c45 0x2adc5fe80f90476 0xbc0158173154a 0x3a2015c02d0062)) (q (w 0x5408a80030756 0x3bc3514035800a 0xf7c1cb808a808b 0xea024c5330982) (w 0x117c1fc839706c2 0x1ac31880410092 0x94131839d138e 0x8440e640259bca))) (q (q (w 0x10c40c403b943e 0x14bc01d81270256 0xb40188035004a 0x1400a802b04c6) (w 0x3e46f189c6804b 0xe3458483391446 0x28fc55b83e9061e 0x2934351403b9a12)) (q (w 0x1a6439d86a08083 0x9dc1268003005e 0x3e45b4825b00ca 0x1c2ce86eb02a6) (w 0x8bc11c822100f6 0xd40c88ab70076 0x9401783e90082 0xc400a802b0006))))))) (q (q (q (q (q (q (w 0x172020c02d000a 0x18bc0634049805e 0x344348812b008e 0x16740208c810dd6) (w 0xbc00380350322 0x8e411083e90092 0xac012803b045e 0x1401880150006)) (q (w 0xfc2f74035805a 0x941f4803501be 0x1401780150056 0x3c1df8098802b) (w 0x5400480130006 0x1afc002807b0a22 0x57c0d44025802a 0x21f408c821d00ca))) (q (q (w 0x3c11d80c10322 0x241f6402b8026 0x4fc35a8013001e 0x9408a802b0be2) (w 0x4c001800f077e 0xb401886b90012 0x54002802f0d2e 0x42c29b8392800b)) (q (w 0x17042388005005e 0x560c880031916 0xc33684af011d 0x62a012c191005a) (w 0x6440128c8b0022 0xe00a81150006 0xe001820b0009 0xa002c0bd0e05)))) (q (q (q (w 0xa14001401184a6 0x961468002802b 0xa015c3b10005 0x3ec001402d8206) (w 0xd60808002805f 0xa01dc26f0005 0x78c001403f84ea 0x11e14580028083)) (q (w 0xa024c2930005 0x18a4001404d8fb6 0x16631f800280af 0xa02ec7e70005) (w 0x137400140638922 0x1ce243800280db 0xa028c0510005 0x445de407596a2))) (q (q (w 0x20e5d280028023 0xa042c7cf0005 0x101c001408b8a92 0x2666b78002811f) (w 0xa04ec7a70005 0x209c00140a39936 0x2b64dd80028153 0xa058c20d0005)) (q (w 0xffc00140b58fbe 0x2f63d180028177 0xa061c28f0005 0x1c9400140c58daa) (w 0x32631a8002818f 0xa065c67b0005 0x1074001409b8136 0xa6014800281af))))) (q (q (q (q (w 0xa06fc6ab0005 0x2434001404f809e 0x37606e800281c7 0xa072c7c50005) (w 0x48c00140e9926a 0x16e02d800281d7 0xa076c1b90005 0x4f400140ef82d6)) (q (w 0x12602480ec8007 0x1637c80050da5 0x2cba071c0e30021 0xa0c1484015802a) (w 0x199c00b86090cfe 0x3c60c0846281db 0x19b2025c04b0d4d 0x72403d40f390a2))) (q (q (w 0x2cb404c8b8c81eb 0x3e62fb85d7002a 0x1a7c26c89451329 0x3ac35140fb8772) (w 0x36fc19586f081d7 0x4060ee85150bca 0x3544cc809d107d 0x168403e409d9bb6)) (q (w 0x1f60ca8101013a 0xd402e883f05f1 0x6546ed807d005a 0x1c5c07a87170202) (w 0x327c0a1405d811e 0x840388173154a 0x8607281270252 0xfa03ec01b0119)))) (q (q (q (w 0xf541c0409d8292 0x64402e8c8b0036 0x173c27d86a280bb 0xea207ac6990d42) (w 0x17400d81910b82 0x3fe11080fe80bb 0x1740138d5300f9 0x16ac474405d80ea)) (q (w 0x5c15c860880fb 0x2a0407740178cfe 0x40e44986c68203 0xca083cb0b01dd) (w 0x174350806f0a3a 0x8d2019c191103e 0x1a7c0038a8d1792 0xce3338033069e))) (q (q (w 0xcc00087b701f5 0x320467b889a8067 0x3d454d805481f7 0x64410583d50002) (w 0x4a2019c03300ba 0x292402ac0eb0106 0x1a840b282b1010a 0x12c00040838322)) (q (w 0xcc33386990106 0xce02e859d1346 0x14461b8a190195 0x17402080b501be) (w 0x28cc0af82b08097 0x64406a80cf00da 0x14602e808f0d32 0x26c50c840b0255)))))) (q (q (q (q (q (w 0x17402080b500a2 0x100444a40338066 0x39c31c8b010456 0x2f2028c0cd01a6) (w 0x146003805101fa 0x4b401f80651a25 0x20e02e859d0322 0x62c47188950a05)) (q (w 0x216675802f063e 0x33ac17f84e30105 0x64401980ef0362 0x21444e040cb80ba) (w 0xbc042831f019b 0xcc0c880510196 0x17403780ef000e 0xcc07781b10206))) (q (q (w 0x1062028c05d0322 0x2ee448584c30176 0x16441ba846908ea 0x4fc0ea40858b3a) (w 0x14c019832b0177 0x33ac0f7819119d6 0x2146538a4f0322 0x1460c8805d00a2)) (q (w 0xcc02e80070201 0x14e028834f0322 0x21636b83450e0d 0x64454086790bfa) (w 0xcc0c882d30176 0x14c0008051069e 0x8dc3784051811e 0xc72029c5f90dee)))) (q (q (q (w 0x1441058033020e 0x1f205dc05d0322 0x238a03ec05d07f2 0x1f40c58d331616) (w 0x82c01980bb194e 0x1740c880511916 0x35a413186148177 0x7dc098813b0a72)) (q (w 0x329c03e818b11c6 0x322c01980bb000e 0x3b205dc19100a2 0xc433c81b100fa) (w 0x1740c8820b0176 0x64203ec0510066 0x16744d1805d0202 0x1f41a7803300ba))) (q (q (w 0x64454080848177 0x21454085fc810b 0x33bc6b440858322 0x64427e81ad035e) (w 0x238c18140cb8316 0x21425884390196 0x64464580bb0002 0xebc1a780510066)) (q (w 0x1d74308408580fa 0x2ee03d81310c32 0x38405d83c50bf5 0x644019804f008a) (w 0x1b1402f86ec808b 0x1ec0fb89d70a72 0x322c1d7818b00bf 0xd3c02281d90322))))) (q (q (q (q (w 0x1160c88c8b075e 0xeec05180251421 0x35a429c83890fe6 0x4ec02e859d03ee) (w 0xebc02880330316 0x76402281911916 0x322c02284b10872 0x6441d78085000e)) (q (w 0x29b40c8402580fa 0x11633e85eb0062 0x2bc26f89b3057d 0x19e400b84b1091a) (w 0x94018867d008a 0xcc02e807d069e 0x1594080401780a2 0x9602e80410322))) (q (q (w 0x1b404581670091 0x51c04d80d108ea 0x10405a804b004a 0xcc316805d018e) (w 0x862022c05d002e 0x26c50c80e901fe 0x64402080b5004a 0x5c019804500ba)) (q (w 0x2864064812a804b 0x2d4407809b029a 0x94003805d0082 0x3ba00bc017011e) (w 0x13ac00b402585f6 0x8dc0c2401780ba 0xce00089d711c6 0xc7c022c8510a05)))) (q (q (q (w 0x2c403780ef010e 0x82c2ce8591096a 0x24a024c01700ba 0x35c043831f008a) (w 0x2c425a820b0092 0x5c02e859d0b22 0xe419286e0808b 0xe602e8017008e)) (q (w 0x238c22a82270841 0x24c01c89d7030a 0x15ec00b805d0416 0x35c0194049808a) (w 0x9c0c880490067 0x24a022c045002e 0x61c4eb8087013e 0x82c1ea80d70002))) (q (q (w 0x9c2ce819100ea 0x35a2024c01700ba 0x21c04981fb0266 0x264c1058175003a) (w 0x9c2ce81910072 0xcc01cc01700ba 0x5c01381910092 0x2afa022c0450067)) (q (w 0x3bc18f818b019a 0x114058802700de 0x1644251820b00ea 0x12602e859d002e) (w 0xfaa025cd8f0dd5 0x9c2c884a30092 0x11400b805d0b3a 0x64410580248093)))))))) (q (q (q (q (q (q (w 0x1241d7804500ba 0x43ac8052804b 0x644024802501ae 0x1742ce80b1004e) (w 0xf541f54025802e 0x5c2c884a3004e 0xc6a024c05d0b3a 0x1241d7805d0b3a)) (q (w 0x9602280250093 0x82c33c807501e5 0x2c430486710806 0x94013805d0b3a) (w 0x5c0138673002e 0xe40c54045804a 0x1d540c88677095a 0x9c022802507aa))) (q (q (w 0x35c1b74039802e 0x9433b84ad004e 0x9c01c8ca70322 0x2640254025802e) (w 0x154a014c0290b3a 0x82c275802918be 0x1674058807b000e 0xe602e8017004a)) (q (w 0x147c175805f0111 0x1d418f803100f6 0x35c03d819105a6 0x942ce80b1000e) (w 0xe402e8017004e 0x238c03089d6808b 0x62c28f8503010e 0x6440e1801f1916)))) (q (q (q (w 0x9c018807b0a3e 0x114012800701ae 0x317c029401f802e 0x1ec0c88039003e) (w 0x942ce80b10062 0x7e02e8017004e 0xc400f80330091 0x5e00b8027004a)) (q (w 0x61200fc31901e1 0xfa400b4025996e 0x5c02e80808067 0x11602d80168073) (w 0x2f3405486310b6d 0x1284071404981ee 0xf042a940218042 0x15cc00f809101ea))) (q (q (w 0xff406182470d7a 0x8c19a833d122e 0x1bc54f83e30002 0x64403a803906ea) (w 0x1741fc80170b3a 0x18cc62c8850803f 0x3bc001877900d6 0x5c0268bcd00ba)) (q (w 0x18cc0328a2a8007 0x2f3431881290886 0x8e0008017009a 0xb4015814d0741) (w 0x18ea01cc05d0b3a 0xe4011c6310046 0x13c02680030092 0x1a82001c017179a))))) (q (q (q (q (w 0x292025c66701f6 0xd242f040518f7e 0x19b2029c61f0dda 0x14c05b8cb707ea) (w 0x17405680ef00a2 0x1460c8804b002e 0x144000803d0aa5 0x408d8003003e)) (q (w 0x644001821500a2 0x2cfa001c04f003e 0x181402a804908aa 0x39400884430f72) (w 0x2f3402680710252 0x5b2008c755002e 0x1a7c35185cf06d2 0xfc05c8148807b))) (q (q (w 0xac00b859d0106 0x1d94119405380ba 0x16e2b1861f0bc2 0xda402fc2b51501) (w 0x2014339405b80b6 0x44027803d00b6 0x16e0018191003e 0x19e42ee8b910e0d)) (q (w 0xc008803d00b6 0xe027801f0322 0x5a008c049002d 0x18c4029401f87ba) (w 0x1345e6801f0072 0x3942c5401f802e 0x6c400f403d896a 0x2f3402680550022)))) (q (q (q (w 0x7e0c88717002e 0xc7c21a850302ed 0xc38b8017015a 0x365421586c48093) (w 0x329c002818d0dce 0x64438b80490002 0x13ac001801f042a 0x894178401f80ba)) (q (w 0x9640d8818506de 0x2f34026801100aa 0xc0c88717002e 0xb0436240498eaa) (w 0x142a9811b0a72 0x12c02882590002 0x32043aa8003042a 0x264c0c8801f0092))) (q (q (w 0x8a001c05d0b3a 0x440718017179a 0x1340108007179a 0x662002c0170006) (w 0x169c10a842b005e 0x84002801902e6 0xe00b800300f6 0xa002c02b0139)) (q (w 0x2e440c24003811e 0x41402540199ad2 0x5c3cf827f0322 0xf5c00b401f8006) (w 0x8e02f85dc8043 0x1c0438384fb0da1 0x4a405f80388093 0x12e00b804d0256)))))) (q (q (q (q (w 0x13e0c88b910091 0x8c02780970f8d 0xcc0c8827f0a9e 0x12c0328001003e) (w 0xc00b879f0042 0x3ac3a040219792 0xa011c04d00aa 0x94076404f8066)) (q (w 0x840c880110362 0x4600b80030046 0x44640801901d9 0x64400b802304b2) (w 0x460018021009e 0x6446458c7f0601 0x4604780108033 0xfc01d802f0555))) (q (q (w 0xac0a4815302aa 0xaba010c4a101ca 0x9603b80bd04ee 0x1fe42e9847f0bb5) (w 0x13ec308402f8bba 0x1ec09a861b0c32 0x9fc03d802f805e 0x3840c8801f002e)) (q (w 0x440018033008a 0x7e00b80030bea 0x2f3401c86310009 0x5c026805d0b3a) (w 0xbc0904005800e 0x894024402f80f6 0x3a405f8025056a 0x1c0258033005e)))) (q (q (q (w 0x5c011803100f6 0xc00880051902 0x63404a40238322 0x147c0038019006e) (w 0x7c002803100f6 0x322c00b80d90022 0x160c880030046 0x134002879f0041)) (q (w 0x5c02e859d0006 0x51c064887c8007 0x3143e0802d006a 0x17400180410182) (w 0x1e9402c4003802e 0x5c02e859d0596 0x17400e8003008e 0x1603a800301ae))) (q (q (w 0x140c6b482331a65 0x33ac002831f0316 0xf7400540118322 0x16743bc877b0086) (w 0x5c5e6804d00ba 0xc02e80288033 0x62c1ec8502803b 0x9c00c801d0ea6)) (w 0x1418f819119d6 0xc02e859d0162 0x33 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,14362787926),(1,1589440),(2,2072770),(3,1761313),(5,623997346814016412033836171378),(6,98967590600843),(8,594278926303813293652979925024),(10,12953493657),(11,1589400),(12,8855446074959833735200),(13,1007731),(14,136903560544401),(19,1581239),(21,873796743262683250),(28,963876983288250502),(29,137451571396778),(30,76171551088736215825006726),(38,1253523),(43,819735405523484726),(46,115),(49,124258908299378),(51,132504104542361),(57,16174817453),(61,704545),(63,9298276038363454234780),(67,138552290533454),(70,13825425526),(71,241),(76,12953428113),(80,1933507),(83,136355885326525),(85,67077121957935),(88,16778797213),(89,7932978218497321877542),(107,16980295873),(110,139101174177937),(114,1695883),(124,106108912074768),(164,873792345753075846),(166,124804368777350),(168,873791246241448070),(169,873793445264703622),(170,873797843311214726),(184,619041958329934599545366577290),(197,8188248174),(200,46),(265,13087203431),(266,1080987069696835665),(287,9297713003737905750030),(382,6510313552),(399,138553498763357),(407,1126034062429274226),(479,8855364977177434046575),(545,80273610948710),(592,13892788359),(607,4464621031976145002543),(626,1139547610090717298),(681,8855446074956477890647),(718,2056306),(731,1080944184179867760),(792,10335953035),(802,1135006073687965820),(876,1085491220019953817),(937,136353804632183),(938,16644489335),(962,1126024165750882418),(969,1134987379708313724),(1042,136355616891085),(1154,1013430876330541209),(1225,2048207),(1430,106114214731921),(1478,98967590600794),(1510,10268844167),(1619,14362787959),(1689,138554572234864),(1716,138548129783824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577738 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x5c1ee87550021 0x1742ce80b1004e 0x4200fc0190006 0x9c00c801f194e) (w 0xc02e859d0162 0xe4318800a8023 0x1742ce8bcd003a 0x1e0038017009a)) (q (w 0x6446b48069047d 0x85417e85528017 0x4403d831f000e 0x1742ce80b1000a) (w 0x110a003c08f0006 0x1e4c5c685390156 0x15c0a9815102aa 0xd0c250804d01ca))) (q (q (w 0x5c0c88005000e 0x1912002c003004e 0x2cb404c80f90a72 0x5406d807901ba) (w 0x2a003c0170006 0x35a4013800106ce 0x1c1eb80d71a66 0x60018017000a)) (q (w 0x404384a10079 0xf5c06b804d0b3a 0xc00b805d000a 0x209400681708003) (w 0x19c03984b100fe 0xfa406b80010db2 0x5c002801507ae 0xc02e859d0162)))) (q (q (q (w 0x9c1eb8753011a 0xc00b800507d2 0xec053832e8003 0x3940158149029a) (w 0xfa400089050942 0x167400b8005009a 0xe16e800180ba 0x2002c0090001)) (q (w 0x3c000400785b6 0x2e00980008013 0x1a5a006c2130001 0x1afc25f80b301ae) (w 0x1e142728165039e 0x284360866b090a 0x14d400d853900c6 0x1acc35b800d0b6e))) (q (w 0x2400380030002 0xefc0c580050016 0x1400486b7001a 0x23c0c880010016) (w 0x340c585351326 0x64400086b7095a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h87 h95 h108 h109 h111 h114 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1332 82),Z2332,Z3938⟩,⟨Z389,Z1510,(R u117 Z2751 117),Z4050⟩,⟨(R u79 Z656 79),(R Z1796 u115 115),Z3003,(R Z4156 u115 115)⟩,⟨(R u82 Z1012 82),Z2053,(R u63 Z3240 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1394,(R u63 Z2385 63),Z3960⟩,⟨(R u65 Z452 65),Z1545,(R Z2805 u114 114),(R Z4073 u115 115)⟩,⟨(R u79 Z761 79),(R u117 Z1881 117),Z3071,(R u79 Z761 79)⟩,⟨(R u82 Z1120 82),(R Z2112 u109 109),(R u63 Z3272 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1437,(R (R Z2538 u114 114) u115 115),Z4012⟩,⟨(R u79 Z544 79),(R Z1630 u160 160),(R Z2883 u184 184),Z4102⟩,⟨Z797,Z1955,(R u63 Z3140 63),Z797⟩,⟨Z1227,(R (R Z2195 u44 44) u171 171),Z3866,Z1227⟩⟩,⟨⟨(R Z296 u66 66),Z1480,Z2693,(R Z4032 u87 87)⟩,⟨Z594,(R u98 Z1730 98),Z2957,Z4122⟩,⟨Z922,Z2018,Z3221,Z922⟩,⟨Z1273,(R u108 Z2262 108),Z3916,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1364 u155 155),Z2367,Z3944⟩,⟨(R Z400 u80 80),Z1529,Z2768,(R Z4055 u109 109)⟩,⟨(R Z695 u142 142),(R u108 (R u98 Z1827 98) 108),(R Z3016 u114 114),Z4164⟩,⟨Z1057,Z2057,(R u63 Z3245 63),Z1057⟩⟩,⟨⟨(R u65 Z129 65),Z1413,(R u63 Z2396 63),Z3984⟩,⟨Z486,Z1551,(R u63 Z2815 63),Z4078⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1905,(R (R Z3094 u44 44) u188 188),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1154 u151 151),(R u98 Z2148 98),Z3325,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1442,Z2604,(R Z4018 u87 87)⟩,⟨Z548,(R (R Z1654 u95 95) u128 128),Z2904,Z4106⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u167 167),(R u127 (R u117 Z3161 117) 127),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1231 u87 87),(R u108 Z2205 108),(R Z3900 u87 87),(R Z1231 u87 87)⟩⟩,⟨⟨Z310,Z1492,(R u117 Z2727 117),Z4036⟩,⟨(R u108 Z601 108),(R u98 Z1736 98),(R Z2961 u123 123),(R Z4129 u109 109)⟩,⟨(R (R Z966 u87 87) u115 115),Z2031,(R Z3225 u128 128),(R (R Z966 u87 87) u115 115)⟩,⟨Z1282,(R u108 Z2268 108),(R Z3922 u87 87),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1370,Z2371,Z3949⟩,⟨(R Z405 u80 80),Z1534,(R u117 Z2783 117),Z4062⟩,⟨Z706,(R u98 Z1837 98),(R u63 Z3024 63),Z706⟩,⟨(R u18 Z1089 18),Z2065,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u18 Z1089 18)⟩⟩,⟨⟨Z172,Z1425,(R (R Z2457 u44 44) u176 176),Z3993⟩,⟨(R Z510 u66 66),(R u63 Z1562 63),(R u127 (R u117 Z2834 117) 127),Z4082⟩,⟨Z789,(R u98 Z1937 98),(R u108 Z3117 108),Z789⟩,⟨Z1191,(R u108 (R u98 Z2158 98) 108),Z3632,Z1191⟩⟩,⟨⟨Z261,Z1446,(R Z2620 u179 179),(R Z4022 u87 87)⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1666 1) 34),(R Z2910 u128 128),Z4112⟩,⟨(R u82 Z901 82),Z1997,Z3185,(R u82 Z901 82)⟩,⟨Z1236,(R u108 Z2253 108),Z3905,Z1236⟩⟩,⟨⟨(R u79 Z335 79),(R Z1496 u95 95),(R u117 Z2734 117),(R Z4040 u109 109)⟩,⟨Z618,Z1751,Z2965,(R Z4135 u115 115)⟩,⟨(R u82 Z998 82),Z2042,(R u63 Z3232 63),(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R u108 Z2273 108),Z3927,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1390 u95 95) u123 123),(R Z2377 u109 109),(R Z3955 u115 115)⟩,⟨(R u65 Z446 65),Z1539,Z2793,Z4067⟩,⟨(R Z719 u80 80),(R u98 Z1841 98),(R u63 Z3031 63),(R Z719 u80 80)⟩,⟨(R u82 Z1113 82),Z2083,(R u63 Z3268 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1429,(R u108 Z2472 108),(R Z3998 u109 109)⟩,⟨(R u79 Z539 79),Z1606,Z2862,Z4096⟩,⟨Z793,(R u98 Z1944 98),(R u63 Z3127 63),Z793⟩,⟨Z1223,Z2170,Z3773,Z1223⟩⟩,⟨⟨Z287,(R Z1470 u157 157),Z2665,(R Z4026 u87 87)⟩,⟨Z562,(R u98 (R u65 Z1692 65) 98),(R Z2935 u185 185),Z4116⟩,⟨(R u82 Z907 82),(R Z2008 u111 111),(R Z3201 u190 190),(R u82 Z907 82)⟩,⟨Z1264,(R u108 Z2257 108),Z3909,Z1264⟩⟩,⟨⟨Z353,Z1503,(R u117 Z2747 117),Z4046⟩,⟨(R u79 Z646 79),Z1777,Z2994,Z4140⟩,⟨(R u82 Z1008 82),Z2046,(R u63 Z3236 63),(R u82 Z1008 82)⟩,⟨(R u82 Z1325 82),(R Z2300 u173 173),Z3931,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1334 82),Z2333,Z3939⟩,⟨Z391,Z1516,(R u117 Z2752 117),Z4052⟩,⟨(R u79 Z658 79),Z1799,Z3004,(R Z4157 u115 115)⟩,⟨Z1023,Z2054,(R u63 Z3242 63),Z1023⟩⟩,⟨⟨(R u65 Z126 65),Z1400,(R u63 Z2388 63),(R Z3981 u87 87)⟩,⟨Z455,Z1546,Z2806,Z4075⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1882,Z3075,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1121 82),(R Z2115 u109 109),(R u63 Z3273 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1438,(R u34 (R u18 Z2551 18) 34),Z4014⟩,⟨(R u79 Z545 79),(R Z1631 u160 160),(R Z2884 u184 184),Z4103⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,(R u127 Z3151 127),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1228,(R Z2196 u171 171),Z3895,Z1228⟩⟩,⟨⟨(R Z298 u66 66),Z1481,(R (R Z2696 u114 114) u115 115),(R Z4033 u87 87)⟩,⟨(R u108 Z595 108),(R u98 Z1731 98),Z2958,Z4123⟩,⟨Z934,Z2019,Z3222,Z934⟩,⟨Z1274,(R u108 Z2265 108),Z3917,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1366 u155 155),Z2368,Z3945⟩,⟨(R Z401 u80 80),Z1530,(R Z2778 u53 53),Z4056⟩,⟨Z703,(R u98 Z1828 98),(R Z3017 u114 114),Z4165⟩,⟨(R u117 Z1058 117),Z2058,(R u63 Z3246 63),(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1421,(R u63 Z2399 63),Z3986⟩,⟨Z491,Z1552,(R u63 Z2823 63),Z4079⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1922 34),(R (R Z3096 u44 44) u188 188),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1155 u151 151),(R u98 Z2151 98),Z3328,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1443,(R Z2615 u179 179),(R Z4019 u87 87)⟩,⟨(R u79 Z550 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2906 u128 128),(R Z4108 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1988,(R u127 Z3163 127),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1232 u87 87),(R (R Z2222 u111 111) u123 123),Z3901,(R Z1232 u87 87)⟩⟩,⟨⟨(R u79 Z328 79),Z1493,(R u117 Z2730 117),Z4037⟩,⟨(R u108 Z607 108),(R u98 Z1739 98),(R Z2962 u123 123),(R Z4130 u109 109)⟩,⟨(R (R Z969 u87 87) u115 115),Z2039,(R Z3226 u128 128),(R (R Z969 u87 87) u115 115)⟩,⟨Z1285,(R u108 Z2269 108),Z3923,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1381,Z2374,Z3950⟩,⟨(R u65 Z434 65),Z1535,(R u117 Z2787 117),Z4063⟩,⟨Z707,(R u98 Z1838 98),(R u63 Z3025 63),Z707⟩,⟨(R u82 Z1103 82),Z2070,(R u63 Z3265 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z175,Z1426,(R (R Z2458 u44 44) u176 176),Z3994⟩,⟨Z512,(R u63 Z1566 63),(R u127 Z2840 127),(R Z4084 u109 109)⟩,⟨Z790,(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),Z790⟩,⟨Z1192,(R u98 Z2160 98),Z3635,Z1192⟩⟩,⟨⟨Z275,Z1447,Z2647,(R Z4023 u87 87)⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1668 1) 34),(R Z2911 u128 128),Z4113⟩,⟨(R u82 Z902 82),Z2003,(R Z3198 u190 190),(R u82 Z902 82)⟩,⟨Z1247,(R u108 Z2254 108),Z3906,Z1247⟩⟩,⟨⟨(R u79 Z341 79),(R Z1497 u95 95),(R u117 Z2736 117),Z4041⟩,⟨Z628,Z1752,Z2966,Z4137⟩,⟨(R u82 Z999 82),Z2043,(R u63 Z3233 63),(R u82 Z999 82)⟩,⟨(R u82 Z1319 82),(R u108 Z2275 108),Z3928,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1391 u123 123),(R Z2378 u109 109),Z3957⟩,⟨(R u65 Z447 65),Z1540,Z2794,Z4068⟩,⟨(R Z720 u80 80),Z1852,(R u63 Z3035 63),(R Z720 u80 80)⟩,⟨(R u82 Z1114 82),Z2093,(R u63 Z3269 63),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1430,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4000⟩,⟨Z541,(R Z1627 u160 160),Z2869,Z4098⟩,⟨Z794,(R u98 Z1948 98),(R u63 Z3128 63),Z794⟩,⟨Z1224,Z2183,Z3774,Z1224⟩⟩,⟨⟨Z288,(R Z1471 u157 157),Z2690,(R (R Z4028 u87 87) u115 115)⟩,⟨Z565,(R u98 (R u65 Z1694 65) 98),Z2946,(R Z4118 u115 115)⟩,⟨(R u82 Z910 82),(R Z2009 u111 111),Z3212,(R u82 Z910 82)⟩,⟨Z1265,(R u108 Z2258 108),(R Z3912 u115 115),Z1265⟩⟩,⟨⟨Z382,Z1504,(R u117 Z2748 117),Z4047⟩,⟨(R u79 Z647 79),Z1779,Z2995,Z4149⟩,⟨(R u82 Z1009 82),Z2047,(R u63 Z3237 63),(R u82 Z1009 82)⟩,⟨(R u82 Z1328 82),(R Z2302 u173 173),(R Z3934 u115 115),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,Z2339,Z3942⟩,⟨Z395,Z1527,Z2753,Z4053⟩,⟨(R Z669 u109 109),(R u34 Z1802 34),(R Z3013 u114 114),Z4162⟩,⟨Z1025,Z2055,(R u63 Z3243 63),Z1025⟩⟩,⟨⟨(R u65 Z127 65),Z1401,(R u63 Z2390 63),(R Z3982 u87 87)⟩,⟨Z460,Z1547,(R u63 Z2811 63),Z4076⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u117 Z1894 117),(R (R Z3092 u44 44) u188 188),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R Z1151 u151 151),Z2117,(R u63 Z3274 63),(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1439,(R u34 (R u18 Z2557 18) 34),Z4016⟩,⟨Z546,Z1643,Z2888,(R Z4104 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1959,(R u127 (R u117 Z3152 117) 127),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1229 u87 87),(R u108 Z2198 108),Z3896,(R Z1229 u87 87)⟩⟩,⟨⟨Z300,Z1483,(R (R Z2697 u114 114) u115 115),Z4034⟩,⟨Z599,(R u98 Z1732 98),(R Z2959 u123 123),(R Z4124 u109 109)⟩,⟨Z935,Z2020,Z3223,Z935⟩,⟨Z1277,(R u108 Z2266 108),Z3918,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1367 u155 155),Z2369,Z3946⟩,⟨(R Z403 u80 80),Z1532,(R u117 Z2781 117),(R Z4059 u115 115)⟩,⟨Z704,(R u98 Z1829 98),(R u63 Z3019 63),Z4166⟩,⟨(R u117 Z1069 117),Z2060,(R (R u63 Z3247 63) u191 191),(R u117 Z1069 117)⟩⟩,⟨⟨Z146,Z1423,Z2435,Z3988⟩,⟨Z497,(R u63 Z1557 63),(R u63 Z2824 63),Z4080⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1932 98),(R u108 Z3111 108),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1182,(R u108 (R u98 Z2154 98) 108),Z3488,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1444,(R Z2616 u179 179),(R Z4020 u87 87)⟩,⟨(R u79 Z551 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2907 u128 128),Z4110⟩,⟨(R u82 (R u65 Z866 65) 82),Z1991,(R u127 (R u117 Z3165 117) 127),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1233 u87 87),(R u108 Z2250 108),Z3902,(R Z1233 u87 87)⟩⟩,⟨⟨Z330,(R Z1494 u95 95),(R u117 Z2732 117),Z4038⟩,⟨(R u108 Z611 108),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2963,(R Z4131 u109 109)⟩,⟨Z970,Z2040,(R Z3227 u128 128),Z970⟩,⟨Z1286,(R u108 Z2270 108),Z3924,Z1286⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1388 u95 95),Z2375,(R Z3951 u109 109)⟩,⟨(R u65 Z437 65),Z1536,(R u117 Z2788 117),Z4064⟩,⟨Z717,(R u108 (R u98 Z1839 98) 108),(R u63 Z3029 63),Z717⟩,⟨(R u82 Z1107 82),Z2076,(R u63 Z3266 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z184,Z1427,(R Z2459 u176 176),Z3995⟩,⟨Z516,(R u63 Z1568 63),(R u127 (R u117 Z2846 117) 127),Z4086⟩,⟨Z791,(R u98 Z1942 98),Z3124,Z791⟩,⟨Z1202,(R u98 Z2161 98),Z3641,Z1202⟩⟩,⟨⟨Z277,Z1452,Z2652,(R (R Z4024 u87 87) u109 109)⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1669 1) 34),Z2912,(R Z4114 u109 109)⟩,⟨(R u82 Z903 82),(R Z2005 u111 111),(R Z3199 u190 190),(R u82 Z903 82)⟩,⟨Z1248,(R u108 Z2255 108),Z3907,Z1248⟩⟩,⟨⟨(R u79 Z344 79),(R Z1499 u95 95),(R u117 Z2739 117),Z4042⟩,⟨Z637,Z1763,Z2978,Z4138⟩,⟨(R u82 Z1000 82),Z2044,(R u63 Z3234 63),(R u82 Z1000 82)⟩,⟨(R u82 Z1322 82),(R Z2297 u173 173),Z3929,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1392 u95 95) u123 123),(R Z2379 u109 109),Z3958⟩,⟨(R u65 Z449 65),Z1541,Z2795,(R Z4069 u109 109)⟩,⟨(R Z721 u80 80),Z1854,(R u63 Z3036 63),(R Z721 u80 80)⟩,⟨(R u82 Z1115 82),Z2094,(R u63 Z3270 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z194,Z1432,Z2488,(R Z4006 u115 115)⟩,⟨Z542,(R Z1628 u160 160),(R Z2880 u184 184),Z4099⟩,⟨Z795,(R u98 Z1949 98),(R u63 Z3136 63),Z795⟩,⟨Z1225,(R (R Z2191 u44 44) u171 171),Z3813,Z1225⟩⟩,⟨⟨Z289,Z1478,Z2691,(R Z4030 u87 87)⟩,⟨(R (R Z588 u44 44) u140 140),(R u98 (R u65 Z1695 65) 98),Z2947,Z4120⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2010 u111 111),Z3213,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1267,(R u108 Z2259 108),Z3914,Z1267⟩⟩,⟨⟨Z383,Z1507,(R u117 Z2749 117),Z4048⟩,⟨Z650,Z1790,Z2997,(R Z4154 u115 115)⟩,⟨(R u82 Z1010 82),Z2051,(R u63 Z3238 63),(R u82 Z1010 82)⟩,⟨(R u82 Z1329 82),Z2329,Z3936,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1363 u155 155),Z2345,(R Z3943 u87 87)⟩,⟨Z398,Z1528,Z2767,Z4054⟩,⟨Z671,(R u98 Z1826 98),(R Z3015 u114 114),Z4163⟩,⟨Z1037,Z2056,(R u63 Z3244 63),Z1037⟩⟩,⟨⟨(R u65 Z128 65),Z1404,(R u63 Z2394 63),Z3983⟩,⟨Z472,Z1548,(R u63 Z2814 63),Z4077⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1900 u109 109),(R Z3093 u188 188),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1153 u151 151),(R u108 (R u98 Z2145 98) 108),Z3317,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1440,Z2603,(R Z4017 u87 87)⟩,⟨Z547,(R (R Z1653 u80 80) u95 95),Z2889,Z4105⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1983 u167 167),(R u127 Z3154 127),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1230 u87 87),(R u108 Z2200 108),Z3899,(R Z1230 u87 87)⟩⟩,⟨⟨Z306,Z1490,(R Z2699 u114 114),Z4035⟩,⟨(R u108 Z600 108),(R u98 Z1735 98),(R Z2960 u123 123),(R (R Z4127 u109 109) u115 115)⟩,⟨Z951,Z2021,(R Z3224 u128 128),Z951⟩,⟨Z1280,(R u108 Z2267 108),Z3921,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1369,Z2370,Z3948⟩,⟨(R Z404 u80 80),Z1533,(R u117 Z2782 117),Z4061⟩,⟨Z705,(R u108 (R u98 Z1836 98) 108),(R u63 Z3023 63),Z4167⟩,⟨(R Z1070 u87 87),Z2064,(R u127 Z3254 127),(R Z1070 u87 87)⟩⟩,⟨⟨Z159,Z1424,(R (R Z2456 u44 44) u176 176),Z3992⟩,⟨(R Z509 u66 66),(R u63 Z1560 63),(R u63 Z2826 63),Z4081⟩,⟨Z788,(R u98 Z1936 98),(R u108 Z3113 108),Z788⟩,⟨Z1190,(R u108 (R u98 Z2157 98) 108),Z3496,Z1190⟩⟩,⟨⟨Z249,Z1445,(R Z2619 u179 179),(R Z4021 u87 87)⟩,⟨Z554,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2909 u128 128),Z4111⟩,⟨(R u18 (R Z900 u2 2) 18),Z1994,Z3177,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R u108 Z2252 108),Z3903,Z1235⟩⟩,⟨⟨(R u79 Z331 79),(R Z1495 u95 95),(R u117 Z2733 117),Z4039⟩,⟨(R Z612 u80 80),Z1746,(R Z2964 u123 123),(R Z4132 u109 109)⟩,⟨(R u82 Z997 82),Z2041,(R Z3229 u128 128),(R u82 Z997 82)⟩,⟨Z1288,(R u108 Z2271 108),Z3925,Z1288⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1389 u95 95) u123 123),(R Z2376 u109 109),Z3952⟩,⟨(R u65 Z443 65),Z1538,(R u117 Z2789 117),Z4066⟩,⟨(R Z718 u80 80),(R u108 (R u98 Z1840 98) 108),(R u63 Z3030 63),(R Z718 u80 80)⟩,⟨(R u82 Z1109 82),Z2077,(R u63 Z3267 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z185,Z1428,(R (R Z2460 u44 44) u176 176),Z3996⟩,⟨Z522,(R u63 Z1571 63),Z2859,(R Z4092 u115 115)⟩,⟨Z792,(R u98 Z1943 98),(R u63 Z3125 63),Z792⟩,⟨Z1222,(R u98 Z2163 98),Z3756,Z1222⟩⟩,⟨⟨Z282,(R Z1469 u157 157),Z2664,(R Z4025 u87 87)⟩,⟨Z558,(R u98 (R u65 Z1689 65) 98),(R Z2934 u185 185),Z4115⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),(R Z3200 u190 190),(R u82 Z906 82)⟩,⟨Z1262,(R u108 Z2256 108),(R Z3908 u109 109),Z1262⟩⟩,⟨⟨(R Z349 u87 87),Z1500,(R u117 Z2745 117),(R Z4044 u115 115)⟩,⟨(R u79 Z645 79),Z1764,Z2992,Z4139⟩,⟨(R u82 Z1007 82),Z2045,(R u63 Z3235 63),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),(R Z2299 u173 173),(R Z3930 u109 109),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1393 u95 95) u123 123),(R Z2380 u109 109),Z3959⟩,⟨(R u65 Z450 65),Z1542,Z2799,Z4070⟩,⟨(R Z723 u80 80),Z1867,(R u63 Z3037 63),(R Z723 u80 80)⟩,⟨(R u82 Z1119 82),Z2106,(R u63 Z3271 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1433,(R Z2511 u53 53),Z4010⟩,⟨(R u79 Z543 79),(R Z1629 u160 160),(R Z2881 u184 184),Z4100⟩,⟨Z796,(R u98 Z1950 98),(R u63 Z3137 63),Z796⟩,⟨Z1226,(R (R Z2193 u44 44) u171 171),Z3854,Z1226⟩⟩,⟨⟨Z293,Z1479,Z2692,(R Z4031 u87 87)⟩,⟨(R (R Z590 u44 44) u140 140),(R u34 (R Z1729 u2 2) 34),Z2948,Z4121⟩,⟨Z917,Z2011,Z3220,Z917⟩,⟨Z1268,(R u108 Z2261 108),Z3915,Z1268⟩⟩,⟨⟨Z385,Z1509,(R u117 Z2750 117),Z4049⟩,⟨Z652,(R Z1795 u115 115),Z2998,(R Z4155 u115 115)⟩,⟨(R u82 Z1011 82),Z2052,(R u63 Z3239 63),(R u82 Z1011 82)⟩,⟨(R u82 Z1331 82),Z2330,Z3937,(R u82 Z1331 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
