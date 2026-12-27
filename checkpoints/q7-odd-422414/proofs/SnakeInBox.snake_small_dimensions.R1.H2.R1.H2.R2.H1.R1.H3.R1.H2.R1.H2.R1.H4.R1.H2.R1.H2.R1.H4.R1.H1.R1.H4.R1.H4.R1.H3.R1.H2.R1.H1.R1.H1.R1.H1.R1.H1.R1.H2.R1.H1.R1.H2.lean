import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2370751 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369617486) (lf 155655) (lf 155655)) (lf 279249018239107086) (lf 63227757764691) (lf 8255266907)) (node (lf 43433863536647) (lf 279253416822489110) (lf 14564270233) (lf 3318163)) (node (lf 396334361072549896) (lf 4722659250934311682080) (lf 57731273482311) (lf 10469457948)) (node (lf 1368103) (lf 58829979639883) (lf 62129722695729) (lf 133052584837166))) (node (node (node (lf 13355786375) (lf 1876058) (lf 13355786375) (lf 13355786375)) (lf 62125695672337) (lf 7852466261) (lf 139104060407996)) (node (lf 88520417992845) (lf 16711688373) (lf 14832803997) (lf 3277185)) (node (lf 2213753419977885646860) (lf 1679555) (lf 66528037642313) (lf 475166)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 549502383035138098) (lf 136351656640566))) (node (node (node (lf 756688309946753158) (lf 16912449637) (lf 756688309946753158) (lf 756688309946753158)) (lf 1466419) (lf 423386749323493398) (lf 8657969217)) (node (lf 14161191059) (lf 35738222026805) (lf 14967038159) (lf 15369109520)) (node (lf 35736342749209) (lf 56630687883271) (lf 549497984988561450) (lf 1335354)) (node (lf 32438747504683) (lf 423382350740144142) (lf 136905641320661) (lf 12885450816))) (node (node (node (lf 7453250302387237781643) (lf 138555109113976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1089970077883973778) (lf 48934106603545) (lf 3178821)) (node (lf 17044108140563) (lf 139100905906333) (lf 63229100089443) (lf 13087473688)) (node (lf 417827) (lf 5973352521) (lf 110016824868412175078228012) (lf 16643981347)) (node (lf 7315365933) (lf 1712209) (lf 70376865300584) (lf 1597530)))) (node (node (node (node (lf 1335431) (lf 133054732320846) (lf 1335431) (lf 1335431)) (lf 1071953480082866318) (lf 63228026183699) (lf 70926889361469)) (node (lf 113809185431687) (lf 100617327796375) (lf 4501428942933745877066) (lf 3211625)) (node (lf 10805780617) (lf 12953460897) (lf 57181517430822) (lf 117658213859356)) (node (lf 30239724199943) (lf 99739700883462732043010058) (lf 576522881959002192) (lf 105565330604086))) (node (node (node (lf 11208417415) (lf 16241279066) (lf 11208417415) (lf 11208417415)) (lf 106114751783085) (lf 16443416787) (lf 1056831)) (node (lf 7674566190327676371080) (lf 16711688345) (lf 139103053717661) (lf 9663922192)) (node (lf 121506840682637) (lf 1876169) (lf 136904835915977) (lf 14362001438)) (node (lf 7046766631) (lf 14832738507) (lf 133605898215603) (lf 1597498))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 63225878454323) (lf 119311441748119) (lf 3285391)) (node (lf 12013756563) (lf 68723570860085) (lf 14967054497) (lf 133050571571216)) (node (lf 35736342732817) (lf 118210990497927) (lf 130307900334283) (lf 13825761358)) (node (lf 58827831894059) (lf 131405666967755) (lf 134706483601589) (lf 12885639232))) (node (node (lf 95117487743115) (lf 1482931) (lf 66526426865689) (lf 3293509)) (node (lf 47832447000599) (lf 4362592303) (lf 8634112179769926238370) (lf 10201374744)) (node (lf 1466531) (lf 13490512009) (lf 130307900154029) (lf 11677417518)) (node (lf 15906218155) (lf 62127843418129) (lf 136905641238745) (lf 15704342595)))) (node (node (node (node (lf 1597579) (lf 15369683030) (lf 1597579) (lf 1597579)) (lf 26941189365777) (lf 133604958691475) (lf 4722929499900524331068)) (node (lf 927837190414786698) (lf 16711606453) (lf 1810525) (lf 3309933)) (node (lf 50029859676187) (lf 680003) (lf 1071984270166999206) (lf 128653330300956)) (node (lf 88859811120682653817520134) (lf 129206375243915) (lf 576522881690370096) (lf 117659958689846))) (node (node (node (lf 1122313) (lf 15704342629) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 16443482325) (lf 70376932229182)) (node (lf 7674638256168252833928) (lf 1116992775226982552) (lf 6376087639) (lf 100065222246416)) (node (lf 8117414155484147122316) (lf 1026937276964864194) (lf 1049465172316979368) (lf 15704342558)) (node (lf 11342766217) (lf 14027432077) (lf 133605831098546) (lf 827450))) (node (node (node (lf 10403029131) (lf 133056611369066) (lf 10403029131) (lf 10403029131)) (lf 63225878437907) (lf 118211661586583) (lf 3195173)) (node (lf 29139004497941) (lf 68723570810909) (lf 14832771233) (lf 10200793112)) (node (lf 10805813393) (lf 127007486173319) (lf 1071986469458493610) (lf 1335386)) (node (lf 129204361732267) (lf 113813078204559) (lf 139104664330421) (lf 128655746220096))) (node (node (lf 918828892453707914) (lf 1548469) (lf 136903762043093) (lf 3293515)) (node (lf 118209782161559) (lf 4228341791) (lf 860261) (lf 10201464856)) (node (lf 1482915) (lf 15638143177) (lf 1135037413527748780) (lf 113261375242286)) (node (lf 12684992653) (lf 14027448525) (lf 136905574121688) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 133055269191766) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 1089987672217763986) (lf 139104127525053)) (node (lf 44531361882121) (lf 12282306713) (lf 68725718556701) (lf 3342709)) (node (lf 10470252690) (lf 1728707) (lf 1908841) (lf 138548935098396)) (node (lf 127005875364007) (lf 1053955576127045770) (lf 63228563054643) (lf 126456051843126))) (node (node (node (lf 110511187370119) (lf 16241279077) (lf 110511187370119) (lf 110511187370119)) (lf 797232803100295312) (lf 1761367) (lf 8658067569)) (node (lf 5570453523) (lf 4501284810151336230938) (lf 6376054815) (lf 13087408144)) (node (lf 18144022470681) (lf 56630687899719) (lf 58830516477995) (lf 16912449566)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 68727597867061) (lf 917562))) (node (node (node (lf 11476787339) (lf 16643981424) (lf 11476787339) (lf 11476787339)) (lf 133602810945683) (lf 999917878962077846) (lf 3162407)) (node (lf 117108525703317) (lf 106115557073053) (lf 122060556337312) (lf 100065759117336)) (node (lf 12953329809) (lf 8486466154191170060422) (lf 68727060930667) (lf 917539)) (node (lf 1053937981860438178) (lf 8781587041621250719886) (lf 9298276040562678857908) (lf 138551351017536))) (node (node (lf 43432789811215) (lf 1499191) (lf 136903762043081) (lf 3293521)) (node (lf 963870385950048390) (lf 1581121) (lf 1908965) (lf 10469228572)) (node (lf 1482925) (lf 1663051) (lf 16040911055) (lf 15369355310)) (node (lf 1433647) (lf 14027399313) (lf 8389615675) (lf 16912449603))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126457662455886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510351) (lf 63228026200147) (lf 8255266875)) (node (lf 43433863667727) (lf 12282388647) (lf 16711884953) (lf 3162467)) (node (lf 396334361072533512) (lf 576496490592469024) (lf 57731273252903) (lf 105563585773596)) (node (lf 30239724216359) (lf 50033081278475) (lf 70926084186161) (lf 136351119769646))) (node (node (node (lf 10134610055) (lf 15435874394) (lf 10134610055) (lf 10134610055)) (lf 62126769446953) (lf 7852433429) (lf 1139544861982818492)) (node (lf 88520417992841) (lf 16711590041) (lf 16980353229) (lf 3309953)) (node (lf 3394345040695296950284) (lf 1745091) (lf 66528037642281) (lf 12885426206)) (node (lf 8486322021408760414342) (lf 7315529805) (lf 134706483716307) (lf 138550679928886))) (node (node (node (lf 900812294115631238) (lf 16913309820) (lf 900812294115631238) (lf 900812294115631238)) (lf 32439284441139) (lf 423386199232135190) (lf 14167680481138641338432)) (node (lf 10403111059) (lf 35738222026781) (lf 14967087321) (lf 126453501706256)) (node (lf 35736342749201) (lf 118211393167559) (lf 131407546245347) (lf 12885426211)) (node (lf 58827026571307) (lf 423382350740111374) (lf 136905641320629) (lf 13087801408))) (node (node (lf 1155085) (lf 4094074931) (lf 66526426882121) (lf 3195205)) (node (lf 17044108140551) (lf 864795044384964764) (lf 106994141352965631956762658) (lf 113259898847256)) (node (lf 811043) (lf 14027399367) (lf 110016824881924623227781164) (lf 16644333688)) (node (lf 11879686315) (lf 44535523155985) (lf 70376865300568) (lf 1876163)))) (node (node (node (node (lf 1597575) (lf 136353267253326) (lf 1597575) (lf 1597575)) (lf 1071953480082833550) (lf 102158438002440724053245970) (lf 4722929499901061333084)) (node (lf 113811198697611) (lf 100617260679318) (lf 4501428942933745877018) (lf 3309929)) (node (lf 7969714099905612644488) (lf 106115489988768) (lf 56631426072614) (lf 10469720092)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 576522881959002160) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 16643981402) (lf 13355901063) (lf 13355901063)) (lf 97318524526737) (lf 14295916693) (lf 1007711)) (node (lf 7674638247921714299016) (lf 16711491737) (lf 139103053652125) (lf 9663963152)) (node (lf 121508719763613) (lf 1745101) (lf 136904835915945) (lf 737310)) (node (lf 7046832169) (lf 15906480331) (lf 134156727894226) (lf 13825065018))) (node (node (node (lf 5033385995) (lf 136354877866086) (lf 5033385995) (lf 5033385995)) (lf 32439284424723) (lf 119311441649815) (lf 3293443)) (node (lf 14161240211) (lf 33539064438813) (lf 14966988961) (lf 136349106503696)) (node (lf 88521223381137) (lf 127007083520135) (lf 130307900137643) (lf 14362001443)) (node (lf 58827026554891) (lf 114912858300559) (lf 139104933028053) (lf 12885729344))) (node (node (lf 112710479126669) (lf 12685058227) (lf 66526426767385) (lf 3342661)) (node (lf 47830836371463) (lf 4362592287) (lf 8929260084949279064226) (lf 15369175064)) (node (lf 1859747) (lf 14564335817) (lf 139104127393965) (lf 105564793733166)) (node (lf 12685025453) (lf 62127843385361) (lf 16712114409) (lf 15705071722)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 62125695688749) (lf 133605092909203) (lf 139104664527069)) (node (lf 927837190414786694) (lf 12953510057) (lf 51133398294557) (lf 3342701)) (node (lf 50031738724379) (lf 811075) (lf 1044962122311188646) (lf 10469900316)) (node (lf 127005338443943) (lf 129206509461643) (lf 1990771) (lf 12214550582))) (node (node (node (lf 13745036271623) (lf 15705350250) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766673) (lf 14832803989) (lf 1958111)) (node (lf 3422724115) (lf 1116998272785121432) (lf 6376087631) (lf 9664151568)) (node (lf 8117414157133615890572) (lf 1630279) (lf 1117020815994978472) (lf 917534)) (node (lf 15637749927) (lf 15906611405) (lf 2007157) (lf 1876026))) (node (node (node (lf 11476770955) (lf 136355146301546) (lf 11476770955) (lf 11476770955)) (lf 92487031301390908245950482) (lf 999917878962176198) (lf 3260709)) (node (lf 46731190542357) (lf 68723570745373) (lf 14564335777) (lf 10200834072)) (node (lf 12953329821) (lf 127008023044231) (lf 1062978719843958954) (lf 15435874339)) (node (lf 129204227498123) (lf 131405532684431) (lf 9298276040563618513076) (lf 12885819456))) (node (node (lf 1171471) (lf 1482901) (lf 14564384969) (lf 3178833)) (node (lf 118209782145171) (lf 4228309039) (lf 893029) (lf 133051108442136)) (node (lf 1417385) (lf 14564270217) (lf 16040943847) (lf 117659421818926)) (node (lf 15906349229) (lf 14027448521) (lf 8389615731) (lf 16241942642)))) (node (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 1744981) (lf 139104597410012)) (node (lf 44533509398541) (lf 16711606441) (lf 68725718491165) (lf 3252619)) (node (lf 10470252682) (lf 1859779) (lf 66528037642343) (lf 1335326)) (node (lf 127005338427527) (lf 1679437) (lf 549502933931933778) (lf 128655075131446))) (node (node (node (lf 92919001391241) (lf 16242221170) (lf 92919001391241) (lf 92919001391241)) (lf 864788446912544912) (lf 48934106587207) (lf 8658067521)) (node (lf 3025491222364862709779) (lf 4501284810151336165402) (lf 6375989279) (lf 113259361976336)) (node (lf 18144022470673) (lf 56630687948871) (lf 549498535348551754) (lf 11678277678)) (node (lf 1384585) (lf 1695823) (lf 112434676543674628493180980) (lf 16241279034))) (node (node (node (lf 13624270987) (lf 16912449648) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 999917328870719638) (lf 3211559)) (node (lf 954862087250813074) (lf 139101174472877) (lf 122060287901856) (lf 10201022488)) (node (lf 864779649611399312) (lf 8486466157489704943750) (lf 68726792478765) (lf 1335408)) (node (lf 1053936882281627786) (lf 8781650092566125297806) (lf 2039929) (lf 13826023502))) (node (node (lf 43433863553039) (lf 34088551858214) (lf 16711885013) (lf 3227987)) (node (lf 144128933447761928) (lf 292768064666468384) (lf 1941733) (lf 10940022812)) (node (lf 1876141) (lf 50033081294923) (lf 16040911023) (lf 126455514972206)) (node (lf 279249568330498086) (lf 941365585509941392) (lf 8255332459) (lf 16913031292))))) (node (node (node (node (node (lf 1138823) (lf 128656685744206) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 63228026216531) (lf 8255135803)) (node (lf 96216999387275) (lf 12282388631) (lf 9150562459341049888920) (lf 3309923)) (node (lf 10268893333) (lf 12953559217) (lf 57181517660230) (lf 13087506460)) (node (lf 56628003282983) (lf 58829174300683) (lf 70926084153425) (lf 138550143057966))) (node (node (node (lf 11208351879) (lf 15704342618) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 14564368595) (lf 1056891)) (node (lf 114909770817679) (lf 12953395353) (lf 14832738461) (lf 83572547584016)) (node (lf 3394471143134332141588) (lf 1679561) (lf 108807456308923179341512744) (lf 1597470)) (node (lf 1384489) (lf 7315628109) (lf 134706483716275) (lf 12885426234))) (node (node (node (lf 900812294652502150) (lf 128658296356966) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225610018867) (lf 122610110882003) (lf 3162371)) (node (lf 12013723795) (lf 68723839311931) (lf 14967087313) (lf 128652524994576)) (node (lf 18143888220177) (lf 127007486189767) (lf 131407546245323) (lf 12886237248)) (node (lf 58826892337163) (lf 423381800648753166) (lf 139104664576213) (lf 113262583201856))) (node (node (lf 15944059559947) (lf 7852171315) (lf 48934106505241) (lf 3227973)) (node (lf 30238650343447) (lf 4362592315) (lf 106994141370980030466244642) (lf 117657945423896)) (node (lf 1368227) (lf 14564270279) (lf 139104127639757) (lf 16912769148)) (node (lf 12684992683) (lf 44535523123217) (lf 66528238960728) (lf 15435874371)))) (node (node (node (node (lf 1204363) (lf 138552290541646) (lf 1204363) (lf 1204363)) (lf 1071952929991475342) (lf 133605092925651) (lf 4722929499901061333052)) (node (lf 113811198697607) (lf 12953510069) (lf 4501428942933745811482) (lf 3178861)) (node (lf 17044376608779) (lf 581699) (lf 128108608643271) (lf 15369207836)) (node (lf 56628003266567) (lf 129206509478091) (lf 508966138500743216) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 16912449626) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 14832836821) (lf 1007679)) (node (lf 7674638256168252850316) (lf 864791196094234776) (lf 1135028616360984732) (lf 10939924496)) (node (lf 8117414157133615939732) (lf 1876173) (lf 136904835670185) (lf 1875998)) (node (lf 11879653543) (lf 14832771277) (lf 134156727894194) (lf 14362001466))) (node (node (node (lf 2730307288387953983499) (lf 138553901154406) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 63225878470707) (lf 122609976631495) (lf 3350935)) (node (lf 14161436819) (lf 68723570860061) (lf 14832836817) (lf 138548129792016)) (node (lf 10805813401) (lf 127008023109831) (lf 1071986469458690250) (lf 14362632278)) (node (lf 58827831861259) (lf 131405666967751) (lf 139104933028021) (lf 15369502784))) (node (node (lf 918820095555379338) (lf 12148170901) (lf 12691900403601495457864) (lf 3162443)) (node (lf 47832447049751) (lf 4228341815) (lf 8929278099347788546210) (lf 126454038577176)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 1135037413930598604) (lf 11677491246)) (node (lf 11879686285) (lf 12396716465226540220488) (lf 16712114393) (lf 917571)))) (node (node (node (node (lf 1597587) (lf 128657222615126) (lf 1597587) (lf 1597587)) (lf 26941189333009) (lf 1089988771796639938) (lf 139104664527037)) (node (lf 927837190347636870) (lf 12953510041) (lf 51133398229021) (lf 3285391)) (node (lf 50029859659795) (lf 1630403) (lf 1071984270166769830) (lf 133051376877596)) (node (lf 100616656707719) (lf 927853687049044106) (lf 67627817787443) (lf 12214640694))) (node (node (node (lf 22541666230281) (lf 917605) (lf 22541666230281) (lf 22541666230281)) (lf 106114751733905) (lf 16443416725) (lf 1949918)) (node (lf 5570207763) (lf 67623924949035) (lf 6376087583) (lf 105562780467216)) (node (lf 17044242358287) (lf 47834058006599) (lf 1925227) (lf 16241279006)) (node (lf 1450153) (lf 14832738445) (lf 68727597867123) (lf 15435874362))) (node (node (node (lf 13624254603) (lf 138554169589866) (lf 13624254603) (lf 13624254603)) (lf 92487031319405306755432466) (lf 999917878962176150) (lf 3309861)) (node (lf 86321931657363) (lf 106115557138589) (lf 122060556402896) (lf 10939990040)) (node (lf 10805780625) (lf 7896134315035445444742) (lf 1071985919098699946) (lf 15436374118)) (node (lf 129204361715851) (lf 8781650092566125297862) (lf 9150688575524852891828) (lf 133053792796736))) (node (node (lf 43431850270727) (lf 2007221) (lf 16711885015) (lf 3211601)) (node (lf 118209782145159) (lf 4228309023) (lf 958565) (lf 136349643374616)) (node (lf 1482921) (lf 15638012041) (lf 16040943823) (lf 11677679662)) (node (lf 15906218125) (lf 14027448465) (lf 8389615723) (lf 16643981379)))) (node (node (node (node (lf 2582715319200744800263) (lf 138552827412566) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 62125695688721) (lf 5973385299) (lf 139104597409980)) (node (lf 44533509398537) (lf 16711606425) (lf 12839492372788570325020) (lf 3187075)) (node (lf 10403070090) (lf 696393) (lf 62129454243913) (lf 11677319198)) (node (lf 127005875298439) (lf 5436448843) (lf 549502933931933746) (lf 12214730806))) (node (node (node (lf 110511187435657) (lf 16643981413) (lf 110511187435657) (lf 110511187435657)) (lf 864788446912512144) (lf 423386749323591750) (lf 8658034801)) (node (lf 10403094675) (lf 4501284809600976371738) (lf 1827031) (lf 117657408552976)) (node (lf 35736342749213) (lf 47834057990151) (lf 549498535348551722) (lf 12215148598)) (node (lf 1908905) (lf 44535523139655) (lf 112434676557187076642734132) (lf 16643981370))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 819754100241744018) (lf 1777753) (lf 3162419)) (node (lf 954862087519248530) (lf 139101174472861) (lf 120960776274080) (lf 105563317338136)) (node (lf 319523) (lf 1646665) (lf 68727060930637) (lf 16241279011)) (node (lf 1417261) (lf 8781650092566125265038) (lf 70926621024345) (lf 14362001475))) (node (node (lf 43432789794827) (lf 34088551858198) (lf 14564368537) (lf 3277145)) (node (lf 3246771085906328846344) (lf 576496490592567344) (lf 2007269) (lf 95667980976156)) (node (lf 1876149) (lf 58829979623499) (lf 16040714415) (lf 128654538260526)) (node (lf 279249568330498062) (lf 1728595) (lf 8255332443) (lf 117661569302606))))) (node (node (node (node (node (lf 1204359) (lf 13825343566) (lf 1204359) (lf 1204359)) (lf 1071953480082866342) (lf 50033618214931) (lf 2072701)) (node (lf 113809185431691) (lf 12282290327) (lf 67626072694859) (lf 3342691)) (node (lf 10805780631) (lf 12953559201) (lf 57181517660198) (lf 113260167282716)) (node (lf 56628540153895) (lf 58829979607051) (lf 70926083956785) (lf 12214288438))) (node (node (node (lf 13355835527) (lf 917594) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 14832804051) (lf 1056863)) (node (lf 6493974569610265067656) (lf 16711688361) (lf 16980353181) (lf 85771570872336)) (node (lf 3394471143134332141580) (lf 1745097) (lf 108807751488355205353373736) (lf 13825064990)) (node (lf 3288670247) (lf 14027432139) (lf 134706483585203) (lf 548922))) (node (node (node (lf 1138699) (lf 15435956326) (lf 1138699) (lf 1138699)) (lf 32439150206995) (lf 119311441748167) (lf 3187075)) (node (lf 14161207443) (lf 33539064504349) (lf 14967087265) (lf 9664593936)) (node (lf 35736342732825) (lf 127008023060679) (lf 131407546245291) (lf 1597603)) (node (lf 32438747488267) (lf 114912858300615) (lf 139104664576181) (lf 117660629778496))) (node (node (lf 24740957921293) (lf 7852236853) (lf 66526426882073) (lf 3260741)) (node (lf 47830836387863) (lf 4362592311) (lf 133606435250403) (lf 10201284632)) (node (lf 1400995) (lf 15638012103) (lf 139104127639725) (lf 100067235512366)) (node (lf 11611234445) (lf 62127843434513) (lf 70376865202264) (lf 15436636262)))) (node (node (node (node (lf 1335435) (lf 14362034262) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 118211795902611) (lf 4722929499901061201980)) (node (lf 927820697673220230) (lf 12282405017) (lf 4501428942383386017818) (lf 3244397)) (node (lf 32437673631771) (lf 614467) (lf 1071984270166999238) (lf 126454307012636)) (node (lf 56628540137479) (lf 113813212455051) (lf 576522881958805552) (lf 113261912113206))) (node (node (node (lf 7305658333200028598407) (lf 15436914790) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 16443449557) (lf 778303)) (node (lf 7674638256168252850312) (lf 1116998272919437480) (lf 1826911) (lf 95667175669776)) (node (lf 8117414157133615939724) (lf 1876181) (lf 1117020816129425576) (lf 15435874334)) (node (lf 1384615) (lf 15906513101) (lf 134156727763122) (lf 737338))) (node (node (node (lf 9597722763) (lf 15704391786) (lf 9597722763) (lf 9597722763)) (lf 63225610002451) (lf 122609976631447) (lf 3178789)) (node (lf 15944596496403) (lf 68723839311901) (lf 14832836769) (lf 85772107743256)) (node (lf 106113677893777) (lf 118211393151111) (lf 1071986469458690218) (lf 737315)) (node (lf 96218878664843) (lf 114912858267791) (lf 136905641074869) (lf 126456722931776))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 14564384981) (lf 3244363)) (node (lf 100615582834835) (lf 4228341807) (lf 827491) (lf 128653061865496)) (node (lf 1417379) (lf 14027399305) (lf 1067481769849749676) (lf 13087653934)) (node (lf 15906250925) (lf 12396716465226405969936) (lf 16712016089) (lf 1597552)))) (node (node (node (node (lf 873787397950750854) (lf 14362214486) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695688745) (lf 963886882651390098) (lf 139104664395965)) (node (lf 1187857) (lf 16711688375) (lf 68725718605853) (lf 3277173)) (node (lf 50031738740763) (lf 1663171) (lf 1071983720075411622) (lf 136349911810076)) (node (lf 127005875314855) (lf 1053954476615417994) (lf 64329148424243) (lf 15369420854))) (node (node (node (lf 40133852274697) (lf 1876080) (lf 40133852274697) (lf 40133852274697)) (lf 864788446912544936) (lf 9003002018649834406036) (lf 8658067577)) (node (lf 5570224147) (lf 4501284810151336230954) (lf 6376054863) (lf 9664225296)) (node (lf 1318945) (lf 56630151028807) (lf 67627280850987) (lf 16643981342)) (node (lf 11879653513) (lf 15906480269) (lf 68727597867093) (lf 15704342586))) (node (node (node (lf 10403045515) (lf 16241279088) (lf 10403045515) (lf 10403045515)) (lf 133602945179827) (lf 972895731106496662) (lf 3326245)) (node (lf 99516339658901) (lf 139101174472885) (lf 122060556402848) (lf 95667712540696)) (node (lf 12953329817) (lf 8486430125394151096454) (lf 1941613) (lf 15704809578)) (node (lf 783720904639398026) (lf 8191291231262545068174) (lf 9298262528114529304756) (lf 136352327729216))) (node (node (lf 25840603766799) (lf 16443220149) (lf 14564384921) (lf 3244369)) (node (lf 819738705199775878) (lf 4228243487) (lf 1876195) (lf 138548666662936)) (node (lf 1876137) (lf 8560262142083443769480) (lf 16040943791) (lf 11677769774)) (node (lf 8707709976289488486540) (lf 14027432081) (lf 8389615707) (lf 16644595832)))) (node (node (node (node (lf 9597689991) (lf 827482) (lf 9597689991) (lf 9597689991)) (lf 62126769446957) (lf 6241820755) (lf 139104597278908)) (node (lf 2951695242168969052168) (lf 12953493657) (lf 16980353237) (lf 3219847)) (node (lf 1286173) (lf 11953940565911115726914) (lf 62129454243881) (lf 12214255646)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 549502933931802674) (lf 133053121708086))) (node (node (node (lf 110512261177481) (lf 16644874360) (lf 110512261177481) (lf 110512261177481)) (lf 864788446778294416) (lf 423386749323591702) (lf 8658034753)) (node (lf 12013707411) (lf 1548349) (lf 1827023) (lf 9664413712)) (node (lf 18144022437905) (lf 56630151012359) (lf 549498535348355114) (lf 475171)) (node (lf 1400875) (lf 423382350740144198) (lf 139104933028083) (lf 16912449594))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 1089971177462849698) (lf 66526426882133) (lf 3277107)) (node (lf 1237015) (lf 139100905971869) (lf 1859683) (lf 10201096216)) (node (lf 352291) (lf 5436416071) (lf 68727060930605) (lf 16241680498)) (node (lf 4094042157) (lf 8781650092016033906830) (lf 576527280542384216) (lf 14362894422))) (node (node (lf 43432789794823) (lf 34088551759894) (lf 16711885001) (lf 3244381)) (node (lf 396334361072549908) (lf 576496490592567328) (lf 1892455) (lf 100066027552796)) (node (lf 1026919682631073954) (lf 58829040082955) (lf 1076488969238724782) (lf 11677859886)) (node (lf 279249568330465294) (lf 50033618231379) (lf 8255332411) (lf 13825163342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1daa431c4f30ac1 0x1ad2432c21d044e 0x219643286af0436 0x219e18683130a09) (w 0x21a60ae81630a0d 0xf6a435c36b0661 0x1642436c3df06c6 0x1dc0fe486f90ca)) (q (w 0x21ce0c5850a90e3 0x177a43ac4e70a1d 0x181431848778a36 0x21ee12d801690f3) (w 0x14ca43ec2e704f5 0x8c1ee487f8366 0x220e1d3886a9103 0x1a6c347488587ba))) (q (q (w 0x158618f85610cca 0x1642347c18b03f5 0x86c181488787c2 0x1e2417a87229113) (w 0x180430187ae9117 0xb941738786911b 0x13c11e81f6911f 0x224602c808b010e)) (q (w 0x5fa442c88507bd 0x21ba448c00f1122 0x7240fe486f8a36 0x193c34e865c9127) (w 0x1762129c16d04a6 0xb24306465d84ea 0x179a44ac6370b72 0x226631b88978a36)))) (q (q (q (w 0x226e104805b0aa1 0x187244ec26904b9 0x16ba44fc1e503d2 0xbac18048a18b7e) (w 0x1efc16e87a49147 0xc061728300914b 0x1c82453c4b10e55 0x17dc3df48a985da)) (q (w 0x1d4400b48ab8f5e 0x1fec00b47518fc2 0x1d1400b47fb8eca 0x1d0400b47458f86) (w 0x193433547418f52 0xcc2335c657063e 0x136c251849f07e6 0xd341ea48ad89ae))) (q (q (w 0x128c1f884d8915f 0x22b4240847d0662 0x127c19848b1897e 0x7bc18548b38946) (w 0x203a45ac2db0c42 0x187245bc4b3096e 0x5f427d84fd05c6 0x15f431a48b982f6)) (q (w 0x46c00681189177 0x46e1f883308233 0x1ff245ec7cd0f8a 0x22de45b87270972) (w 0x22fe27d84fd0c35 0xb9617282f10e45 0x1cf63c6873d002d 0xb6c460c2290615))))) (q (q (q (q (w 0x1e14114817e9187 0x183a462c8430eca 0x192432f48c78be6 0x1e1212ac65304aa) (w 0x5fa324c8c5045a 0xc7a329c8110e9a 0x13f430e465f8cc2 0x1d940bf474d89f6)) (q (w 0x193432b47659086 0x12f431a464d82da 0xc5418c845a8caf 0x23262df85ac918b) (w 0x18d2465c4e70a9d 0x18dc3eb48cd897e 0x101424548cf8c76 0x234e2df85f091a3))) (q (q (w 0x1f5e31e86410fad 0x1bc246ac3a909b1 0x1dca46bc6f70c72 0xd6246cc71d0972) (w 0xea419848db862a 0x237626c83d5062e 0x22343db86051049 0x23761f888dc911b)) (q (w 0x237e38e82f10ed1 0x238617b82ef0e41 0x229c39448e391be 0x12e425a880e914f) (w 0x15ec28a48a7914e 0x101441148e58332 0xb0c38c48e79092 0xb0c3dd42c5858a)))) (q (q (q (w 0xba438e48e98e2a 0xbdc3b548eb8e46 0x145a475c8eb05d6 0x20aa476c3150636) (w 0xc0a477c737096a 0xf0c3fe48f185d6 0x1dbc00b48f38882 0x1d2400b48f58e76)) (q (w 0x9b406e47498fb6 0x13dc27e85aa84db 0x23e617b81fe91ef 0x15420d0c1650341) (w 0x15c247dc1e503e6 0xaea47ec4fb075e 0xac247fc2cd0392 0x178a480c17302f2))) (q (q (w 0x93415c490388ce 0x241e28d8588920b 0xabe0b98179055d 0x208a017c34f005d) (w 0x182a484c7930316 0x83c0fe490b8ab2 0xb3415d490d8616 0x24461668610921f)) (q (w 0x193c489c69d0c89 0x72c48ac16d0006 0x39413f41c38386 0x191c3228002922f) (w 0x191e1b188da8c8b 0xf6a46dc5590c21 0x76a323c3df0c8e 0x4dc17f491983c6)))))) (q (q (q (q (q (w 0x24760c0827e9237 0x1e0a48fc20f0605 0x9fa490c7bd0392 0x62c10049238316) (w 0x5ac27b84ea924b 0x16402d855489d7 0x24a62d9859c924f 0x9ea495c2c305fd)) (q (w 0xafc30f427b849a 0x8740fe492d8b66 0x24c621785d4925f 0x9f2499c18b03fd) (w 0x93413e493581ca 0x7940f58208926f 0x24ee0d682089273 0x178a49ec4310c41))) (q (q (w 0x1a74336493f8b66 0x250628c85e68cdb 0x1b1a4a1c3730161 0x179a4a2c77f0432) (w 0x86c4a2494788ce 0x189c44b494583f2 0x252e2d985e09293 0xcc24a6c4af0c69)) (q (w 0x116c22a834308de 0x1c8c25a87c8929f 0x11cc1a1845892a3 0x25562ac858e92a7) (w 0xf7a4abc1af0341 0x22ba4acc579069a 0xfcc45e48af8af2 0x178245ec7c50f86)))) (q (q (q (w 0x10b4198495b8a36 0x9401683d692bb 0x18bc315890e92bf 0x11bc2398330921f) (w 0x258e0f582e292c3 0xcc24b2c34f08b5 0x5cc159496788fe 0x25ae2a887d092d3)) (q (w 0x175a4b6c4270661 0x243a4b7c5f104ea 0x5cc11d490f8392 0xf3431a423b847a) (w 0x25c627087d0847b 0x162a2cfc24d0b3d 0x9a415649738a36 0x17c40de853092eb))) (q (q (w 0x25e626f853a92ef 0x46a4bdc19f0a21 0x255c145411b87e6 0x1b8436a801692fb) (w 0x136c1e684528dab 0x24fe49f85ae92ff 0x8e44c0c2710615 0x19824c1c17502f2)) (q (w 0x198618f80031226 0x34c06780370066 0x244e0a280ff0202 0x26162bd857709d1) (w 0x261e121824b1229 0x262630b82770bb1 0x262e18581b50561 0x26362f884fd12dd))))) (q (q (q (q (w 0x135a4c7c4df0b59 0x12144c8c4db075a 0x23524c9c3250656 0xf262ba83970792) (w 0x7fa46ac51b0b21 0x220c26b4995843a 0x19ac0b6488389b2 0x265e1f388d48cd7)) (q (w 0xdac26b4999843a 0x10bc30d499b89b2 0x1dc425b8772933b 0x26862df861a933f) (w 0x17c24d1c4970c21 0x13dc27449a58a5a 0x5dc01f833089d3 0x269e21885aa807f))) (q (q (w 0x17c24d4c2c30601 0x17c24d5c52d08f2 0x1dc35849ad837a 0x9540b649af8ece) (w 0x232a12ac2650b2a 0x18ac21f45958ae6 0x3cc07a80169197 0x5641fb84d89363)) (q (w 0x26d630288d09367 0x26de1bd83830cc1 0xaea4dcc4e70b55 0x11d422a49bb821e) (w 0x9c40f9817e937b 0x17524dfc9ad0c36 0xbfa4e0c26f0b4e 0x5441fd49c38c7e)))) (q (q (q (w 0xcac19384d509ae 0x271e3208630938b 0x27262fa85590a75 0x8601083690089) (w 0x220a4e5c1170919 0xffc33048838c66 0x11f41984661880e 0x11ec4b349cd8902)) (q (w 0xe04088848c92cf 0xe042a049cf8c02 0x1a9409d86ce93a3 0x2b400f804493a7) (w 0x24ec10649d58162 0x6ec021493b8afa 0x275e137825c8087 0x275a4ecc5670bb1))) (q (q (w 0x14442d585b10506 0xd541938367082e 0x14ca4ebc4e70c66 0xa0c2d649db8b82) (w 0x27760d9833113b6 0x277e3b784bd082d 0x16c413789d902fd 0xc9c29489df0b56)) (q (w 0x145c0d9819f13ba 0x1dbc3bc873b0a1e 0x275a4ecc4e70c66 0xe4c1c889d9097a) (w 0x1dbc39d85550a9e 0xe4600684e70c66 0x1dfa4ebc3e70efd 0x3b422049d98c7a))))))) (q (q (q (q (q (q (w 0x1dfa4efc71d13bb 0x15c24f0c5050a36 0xe442d581d30b8a 0x278e195877909ce) (w 0x27963b488e310f1 0x238c3ba84af10f1 0x146428249e78ed2 0x27ae471863093d3)) (q (w 0x17044f6c96712ed 0x279c4f7c9d90f06 0xcac3b7877913c6 0xafc09886fc93c7) (w 0x27c6305860d092e 0x18c24f9c5f713d5 0x27d630282ed095e 0x1dd24fbc33b0881))) (q (q (w 0x27824fac76913ea 0x75a4fcc7710676 0x27ee319855503d2 0xcac3b7877913dd) (w 0x26c41ab845693df 0x12fc4fc49b18982 0x17043c189b10ee6 0x1d9c12d85af085e)) (q (w 0x139c3bd89ef13ea 0x278c00b89fb09be 0xe524d8c73b0ede 0x1dbc4f189b1097e) (w 0x17e431849b18656 0x27d6016851093c7 0x15c40b989db0a1e 0xcac27385ab0b8a)))) (q (q (q (w 0x27e44f789e693f3 0x26c63bc86331362 0x18d243bc8770efd 0x146c28249e78aea) (w 0x27ee4d889e693df 0x24d24f0c9e10ef5 0x55c458493585ea 0x27fe2fb863093fb)) (q (w 0x28062d585430c69 0x28162298a03885e 0x281e4d885c11401 0x1dc419d84b313bd) (w 0x5a4efc77b0ece 0x4640fa80a500c2 0x27142b883fb04b6 0x151c26b84d50b62))) (q (q (w 0x1714217832b0a86 0x1de439d86350862 0x277c50089b10ede 0x1dbc1ab8a050ee6) (w 0x1864d8877513f6 0x135426b815507f5 0x151e1958431014b 0x117423386d71402)) (q (w 0x1dcc503878300c2 0x27ec3b78357140a 0x340eb40619362 0x137c4f049df84ba) (w 0x281617a863093f7 0x18d243bc8770ef5 0x17dc4f845458a8a 0x15124f8c05500ba))))) (q (q (q (q (w 0xefa030c0611362 0x44c15c45458676 0xf842c44a07859a 0x114c01584549413) (w 0x21da501ca030057 0x21de2e087830b66 0x2784505c33b0ee1 0xf6c01383d4941b)) (q (w 0x26c443b8a00941f 0x1b5c4f3854690ef 0x11742e0878308ce 0x18450187731402) (w 0x1e0a030c8771362 0x7a42b8454793de 0x21dc4f8855490ef 0x1dbc22a80c5002e))) (q (q (w 0x27e44d8832b0aae 0x16cc39d87790ae6 0x16c42188435085e 0x139c2d585c50f0a) (w 0xe4c43d487780c2 0x143c2888355033e 0x5cc0f489db0aaa 0x21dc2b8857309ce)) (q (w 0x27e4195876f0eea 0x16c439d87790ae6 0x18427385ab0b8a 0x1dbc3bc89ec80c3) (w 0x17042d584e710ef 0xcac03089d90f06 0xac1ab845280c3 0x26c62d9860a90f7)))) (q (q (q (w 0xd661ea8a0f06b1 0x276e2fb863913d5 0x25da4f6c05903ad 0x16942a389ef88ea) (w 0x1cec4f6855509be 0x15d43bd877f0ef2 0x27c623a84d493db 0x27b42d884df0a8e)) (q (w 0xf541ed83590666 0x1dec3bf876f0aea 0x12cc4ed87848a8f 0x15a42a387710efe) (w 0xeac2b283b3075e 0x1843bc876f0662 0x27b62fb8a048a8f 0x1dfa4fcc0e70881))) (q (q (w 0x1e142a384af13b6 0x1dbc03083310aca 0x277a2a3c7750ef2 0x17642958511032e) (w 0x16c42aa826f02fe 0x151c27385730b56 0xcc41d585650ad2 0x1dbc3bc873b00c2)) (q (w 0x151e08b848a80c3 0x10f24edc42912ed 0x15d41ac49df8676 0xecc1d784d49403) (w 0x11d4502c3311407 0x117421e4a11881a 0xff41d983af09aa 0x284e2ba899f0ee6)))))) (q (q (q (q (q (w 0x276e198896713b5 0x1dcc2ba8a0b1425 0x1dc44cf89de9417 0x135422e8a0b06b2) (w 0x276c1d583b3075e 0x184508877307fa 0x282e3bd87790ede 0x1e0a508c2f50e39)) (q (w 0x276426a845d112e 0x284e1d783b30f06 0x1dfa50ac3e70b11 0x284e3bd8a0b1426) (w 0x135250bc3790911 0x1dbc1988425084e 0x28240308a130ef2 0x27642ab877f0a36))) (q (q (w 0x282e3bd8a0b0f06 0x12bc2b289f30f09 0x1aba4f9ca0b0eea 0xf844eb84dd02aa) (w 0x1b5c2c484bf0ee2 0x1e0c28d843d08ce 0xcc44ed8425084e 0x155c3b7877913e6)) (q (w 0x1dfc257806107fa 0x1dcc25f87710676 0x275e3bd8a0b097a 0x1e0c3c2856513b5) (w 0x1dfc4eb89d90c72 0x275e030876f0ef2 0x275c4edc5730c69 0x14ac0d7851093e7)))) (q (q (q (w 0xcc42b4817e9417 0x1442509c4290b86 0x16b250cc52b032e 0x187a50dc5c304ae) (w 0xcc42128427137e 0xc7a4dfc5650b7e 0x14ac50946658cca 0x3341aa85ad0a1e)) (q (w 0x284e2b984e7000e 0x15541ca80050721 0x105c195857103d2 0x139c25f84bd1426) (w 0x1844df89d70ae6 0x27cc39d87790ede 0x144401683548723 0x21fc28b49bf8a1e))) (q (q (w 0x111c502487f8a1e 0x1dbc3bc844d081a 0x6f4299406180c2 0x1844f984bf137e) (w 0x15cc1c8887f0ede 0x1863bc89d709ce 0x1e141c8c6390efd 0x27ce50484d493af)) (q (w 0x1dbc23a89e710f5 0x282608b82bc940b 0xa5c4754a138ed2 0x281625e8a04943b) (w 0x18e43c288b31341 0xd6250fc76f0ef2 0xcc42ba811b071a 0x1d9c50889fe9443))))) (q (q (q (q (w 0x1de43b78a21133e 0x1843bf8a1f140a 0x128c4d04a118eea 0xcc45088a238f0a) (w 0x284603087790ede 0x18c2512ca1d0c61 0x17dc030877f143e 0x28844cf8a11143a)) (q (w 0x1dd450287790ede 0x1de43b783311446 0x28943b3499f80c2 0x287c2fb871d13da) (w 0x267c25780610efe 0xcc40308a230eea 0xc7a3b3c7790ede 0x12d431846698cd2))) (q (q (w 0x9bc2ec499f8bee 0x1e0a4f6c5ab0b62 0x238c4cf49e193c2 0x1dfc3c1863d0e3a) (w 0x14124cfc7670eea 0x11742ef4a058676 0x186c2d989e710f6 0x1de43b780611166)) (q (w 0x1d9c3c1851b0c7a 0x267c3c2877b0efe 0x146c31e85de9423 0x21ba511c783143b) (w 0x1b5c1f083f702ae 0x117423384d509ae 0x1dcc3c1863d1446 0x2844459861b0b66)))) (q (q (q (w 0x1dec030899f0f0a 0x1d9c3bc876f0662 0x18f44f2499f8efe 0x267c3c1877f095e) (w 0x149a3b3c7750ece 0x6a6282850b0352 0xf02293c47510f5 0x18ec318499f80f2)) (q (w 0x288e08b87689423 0x21da512c0790785 0x21de3b385c10656 0x15324e5c6051395) (w 0xccc1e3857513f6 0x13543b7845310f6 0x146c23385de93f7 0x15d4052877f0dae))) (q (q (w 0x1844fd87730c6a 0x1dec43b87830656 0x1d9c218842f0b66 0x27ee2378766814b) (w 0x137c3bd85751419 0x27ec3b986350b56 0x27ee05288770f06 0x1dcc513c51b1409)) (q (w 0x15d43b8887b0efe 0x21dc3c1877b0ede 0x27ec05285ab09be 0x17c1ca40a58c6a) (w 0x28a62a7854d13f7 0x1714515c49f0c35 0x28be31b8785145b 0x28a426f8a0d0ef5)))))))) (q (q (q (q (q (q (q (w 0x18cc3c1876f097e 0x28bc052832b0ee6 0x1843b388770f06 0x1e0c51780a5097a) (w 0x296030876710ee 0x136a3b3c20f110d 0x186a43bc4d9085a 0x14cc4bd48879166)) (q (w 0x5c0eb825b02e6 0x170443f89fb06a2 0x17c2d885ab0656 0x27ee0f281d692f7) (w 0x1dbc3bc873b12f5 0x13542f489be92f7 0x238c5094a2f93e2 0x18843c285f70e3a))) (q (q (w 0x25ec19883a90eea 0x9040df876f0ef2 0x15cc2a6805f13f6 0x2942ca84e70b62) (w 0x114a052c73b00c2 0x444245473b869a 0x27ee302876892f7 0x1dc43ba84b313c9)) (q (w 0x18f43c149e58aea 0x1dfc4f28a13943e 0x236431849e580c2 0x221c3c287750bee) (w 0x1de4198842911c6 0x236605280610ede 0x9b2275c31b09d5 0x5ac274426d817e)))) (q (q (q (w 0x9860b4826089d3 0x105a0cfc165033d 0x13f42ea44178632 0x175e27e85d68bab) (w 0xd6a276c16b09d9 0xc541aa435b862a 0x106618c841886ab 0x7620ebc16703ad)) (q (w 0x59c0ed41d982ce 0xe5618b839483b7 0x68a20ac3190829 0xc541ab41a382ca) (w 0x174e27e85d286af 0x97212fc16904bd 0x13f432e425d82d2 0x176627e85d88cbb))) (q (q (w 0x15ba1cbc317072d 0xc5c1cc456f89f6 0x14be27c852e8733 0x14ca298c4f90a61) (w 0x13ec2b8453389f2 0x15b627d856c8ae3 0x22ba44ec1691139 0x13f449848af8982)) (q (w 0x24660b389189263 0x27024c2c16b1309 0x10c44c449c189fa 0x27c625e89f09313) (w 0x16ea292c4f10a49 0x17e444a45bb89ea 0xe2e187838a912b 0x16f21c4c30f0711))))) (q (q (q (q (w 0x13cc2b145bd89ea 0x102e188840a8ac7 0x138a0c8c15d0321 0x58c27244e382c6) (w 0x1396260896482c7 0x22b24a9c4bd12a5 0xc5c44148ad897e 0x94e0b082529107)) (q (w 0xf2247fc5f911fd 0x12844e243c98c66 0x95627a825492cb 0x70a4a7c8c5129d) (w 0xbd413e41c382be 0x26de18789b6938b 0x12224ddc2f11375 0xc443304a1f8bee))) (q (q (w 0x289625d8a248cc3 0x23ca46ec32511b9 0x192c00148f3916e 0x192e327816c8007) (w 0x5b2327c65102d9 0x198c18f416d8caa 0xc7e333831e8ca3 0x190a32ac6a10c85)) (q (w 0x1a7434146438d46 0x196634e86588cc7 0x1942327c69f0c9d 0x1a6c33d46518d3e) (w 0x199634d86648ccf 0x19c218fc695063d 0x1a0433c46718d02 0xe34080028cf3)))) (q (q (q (w 0x5a334c6810cd1 0x5c400b416582ca 0x5ae0b5801682e3 0x5a0b3c167002d) (w 0x5bc00b416982d2 0x19ee38d801682df 0x5a340c755002d 0x1d6c00b46838ebe)) (q (w 0x1a6e37d80168d2b 0x5a34ec763002d 0x1ab400b469f8eae 0x26004817e802f) (w 0x5fa007c00f02fd 0x1d1c0bf40138026 0x138e18984e282ff 0x138a0b1c31302c5))) (q (q (w 0x13bc0b1431389de 0x138e18d84e882c7 0x2612276c4f709d9 0x10a44e046a189ee) (w 0x1ab627e89888d47 0x5fa0b5c31b02d5 0xebc2b7417f8fc6 0x19ee392867a8df7)) (q (w 0x1a0a340c7e70d01 0x1fbc34a46838fe6 0x1a6e382869a8d2b 0x1a7a34ec7f70d39) (w 0x1ae400b469f8fd6 0x1c6e17788fe802f 0x9521e4c3170791 0x12d44e5425582c2)))))) (q (q (q (q (q (w 0x1d5631e886e8e8f 0x27723abc4bd129d 0xcb446e475b8972 0x1d8e25889b48ebf) (w 0x1e14206839111b1 0x2941988429110e 0x1f8e3bc876f00c2 0x117428c85f113c1)) (q (w 0x16b426f843d0a0a 0x10f63bd80a507fa 0x117e231845f0cd1 0xf12437c9e50c69) (w 0x4d62478443026a 0x12f43b984bf1419 0x1a140b148d98ef6 0x1dfc50e845f11b2))) (q (q (w 0x12f43b9876d0eee 0x1e142df87830ef6 0x15341bc81350bee 0x164c21e85b30b46) (w 0xe6c1fe80610a6a 0x1c74257877513ca 0x1f8c1958417019a 0x12fc3b8833b014a)) (q (w 0x1dec43784bd0ee6 0x10f60ce825c826b 0x3340b48353082d 0x18840f2801288bf) (w 0x6cc2f5865d04ea 0x3341aa85ad0a2e 0xcac1d48417000e 0x12f425f89bf072a)))) (q (q (q (w 0x15cc2a6805f10de 0x29409a84e70b2a 0x1863bc876f00c2 0x227209ac3810a89) (w 0x3342d64545850a 0x3c00481688fc7 0x16ac3f1841690df 0x1dd425a871c8fc7)) (q (w 0x1dd4300863111b3 0x18c246ec0610efa 0x238c46e48ff8c02 0x253e1c0848891bb) (w 0x261600380c712f9 0x123a4c4c9d90f05 0x284c3bf49b58702 0x269a4e5c3af1383))) (q (q (w 0x10a42d849a7884e 0x18dc3c149dd8b5a 0x27862e285c10f0a 0x27224f2c0ed1389) (w 0x16c1cb49c98702 0x28c61ee83d5141b 0x15ba519c5790c69 0x28ac51ac61f03e6)) (q (w 0x268e16689a2946f 0x273a51cc2d90615 0x31c20b4a3b892e 0x267e1f3899e947b) (w 0x6f42994a3f8d5e 0x290e26f89c89483 0x12941fb815109b1 0x4c00488f4948b))))) (q (q (q (q (w 0xff42d748f5801e 0x25e62ab8978948f 0x263a524c3350cc1 0xae429d898f8482) (w 0x18c2525c2bf0ed2 0x275a465c0e71196 0x288c5254a4d893e 0x29340308a369447)) (q (w 0xcc41c8878513c2 0x278646e876f0ef2 0x23744f083b31381 0x16fc183861e9383) (w 0x18e432087850ed6 0x270426c89d90f06 0x1dfc46e89e11396 0x27664ec88dc9397))) (q (q (w 0x155c2df8a230c3d 0x189431c8a130f0a 0x1c744e088dd0c52 0x1dd425f87710702) (w 0x1e0c030877d1396 0xc2a030c77f13b2 0xf0a46ec20f057e 0x26da4e0c075067e)) (q (w 0x10144bd49cb8812 0x137c2cd49d98e3a 0x25ee4bd871c9427 0x23d250fc381143d) (w 0x288e3bc82a1054e 0x1622525c1130915 0x39c21f4a4d8aae 0x15c2528c467149f)))) (q (q (q (w 0x29562aa8a5383d2 0x186a527ca4f0e39 0x940b24a4d949a 0x29662fe863094af) (w 0x149252dc5b30b35 0x277a292c64f0d12 0x16d450e49df880a 0x297e2fd863094bb)) (q (w 0x19aa530c381077d 0x279a2afc55f0aba 0x9c447a4a63897e 0x26b430d861f0ace) (w 0x186a532c7790b96 0x299e2e58a35946a 0x29a608884970915 0x17524c2c0cd1309))) (q (q (w 0x17f42444a6b84ee 0x29be4a7877c94db 0x29ae30d8a6b0c41 0x253a47ac77911e9) (w 0x12ac198494f87fa 0xff424444a98952 0x1a4e326869294e3 0x2676535842d1339)) (q (w 0x116422980c70831 0x29d61a3850e94e7 0x21d253bc3251451 0x139c4f648758ae6) (w 0x29ee273854c94f3 0x10342d54a7d8ae6 0x171c2d64a7f8b8a 0x1241c54a8184ae))))))) (q (q (q (q (q (q (w 0x114a024c3c3077e 0x16d44854a83868e 0x2a162d98a1c9217 0x2a1e28b83670a21) (w 0x27ee31889fb0ee9 0x139c53d83a91451 0x2a261a984589453 0x105a1a4c3490661)) (q (w 0x29ca545c395001a 0x29ca546c32706c6 0xbfa547c327068e 0xe041e04a91925a) (w 0x114c1fe897a9527 0x155c4a5861c92f7 0xecc5294a958b12 0x197a529c54d0aaa))) (q (q (w 0x67a024c0490cda 0x2a5e288850f005a 0x986145826904c1 0x11c623c84710661) (w 0x2a2253ac52914e9 0xeb44354a8981ea 0x23ec310486b885a 0x15941984a998ace)) (q (w 0x6bc143819e9537 0x144e22c85130052 0x25ba54ec57309d5 0x188254fc32706da) (w 0x27c2550c56705c2 0x175a551c3a70752 0x18822ebc53102ea 0x12f45394aa58ad6)))) (q (q (q (w 0xccc19d8773154f 0x272e20189ca9553 0x296052836708a5 0x1c72555c1f30c3d) (w 0x15cc53a4a3f947e 0xd342874aad89ce 0x7a40eb4aaf8af2 0xd3c44084589563)) (q (w 0xc9c2e589769103 0x29cc2138a649567 0x16f255ac73b069a 0x9962cd85a104ca) (w 0xcc22dec5670c39 0xdb42f84a6794ce 0xcc42b28a6a956f 0xc9c1a18a7294d7))) (q (q (w 0x155402c83da9573 0x231a55dc5750726 0xb5c47a48c78b6a 0x88c32648f585b6) (w 0x10441984223843e 0xa5c012819e957b 0x2b061d4895c957f 0x1152561c36707a9)) (q (w 0x16aa562c41301e6 0xe345004ac78b82 0x28341ee4a01864a 0x972506c34d115e) (w 0xea44b64ac984d6 0x2b2e29485f092db 0x130422c80c70e75 0xdc443f4acd869a))))) (q (q (q (q (w 0xc4c2a04acf8a1e 0x2b4e260863495a3 0x10fa56ac32b0add 0x104c2294ad7880a) (w 0x39c56b4ad98686 0x29ae4598a6a95b7 0x25ea56ecadb0e39 0x44c3b1497b8686)) (q (w 0x1dac0ac8a3e95bf 0x22ca51fc9fb0c82 0x136c26c8ae188fe 0x2b962b2861a95c7) (w 0x2b9e4b385e9099e 0xcec55480a50ee5 0x122c29483fd0ef6 0x1354248849f1166))) (q (q (w 0x1dc43ba862515ce 0x2963b7877915c6 0x1dea573caa90ef5 0x171c30f4ae993be) (w 0xe461c889fa95d7 0x1dcc36b8add0f01 0x11fc23a848300c2 0x10145364add88ba)) (q (w 0x27ec56e898894db 0x2942f84add8eea 0x1dec5128aa90b7e 0x1c742b983e70222) (w 0xe040ac877d0d5e 0x136c3208a3f0ed6 0x135425386fd093e 0x18d41c8878515ba)))) (q (q (q (w 0x1dfc3ba877113f6 0x2ba2052c9fb1312 0x1df23bdc7810ae6 0x1bf4089877b136a) (w 0x188420282dd0ed2 0x259c23a83af0ee6 0x18f432087830ed6 0x21ac030877f0f02)) (q (w 0x1de43b7845d06d6 0xe443c289fb0c4a 0x1842df8ab68ed3 0x15cc5328ae68ef7) (w 0xe043578a250efa 0x135c51f81590e3a 0x1dfc320876b07c2 0xe443c287690ef6))) (q (q (w 0x18d405287750ee2 0x285c2a946af93f6 0x1014312857309d6 0x78c53787750f02) (w 0x185c51184050616 0x2a342f887730c26 0x124445984d106da 0x1dac3bd87810d5e)) (q (w 0x1de43b7877f0c82 0x1da41c887850c4a 0x1dc44fd8635014a 0x2964fd89890eea) (w 0x1bf44fd862513b1 0x275c4fd439182a6 0x2ae41c887728d5f 0x2b7445687750f02)))))) (q (q (q (q (q (w 0x1abc4598491014a 0x1f8a3b4c76f0ef2 0x17c429484e912f6 0x18943b485bf14c6) (w 0x127c24880a50eea 0x1bf43b787791166 0x27ec56e84d5094e 0x19043bf44e98d5e)) (q (w 0x26244fd84e90ed6 0xa407b44e993f6 0xa5c27684590a2e 0x2acc55a8acd069a) (w 0x145a3b4c7790ede 0x172c55989ad157e 0x1a5c1ef826509be 0x110c18f83790666))) (q (q (w 0x12545278465091e 0x1dcc1c880e7080a 0x18943b687770ed2 0x27843c0841b0c0e) (w 0x18f43c183f307e2 0x4440ab86d70236 0x54c37e87750e3a 0x13a43bf86410ed6)) (q (w 0x1de456e88ad13f6 0x996052876f0d5e 0x1e0c132857514cd 0xfcc268877f0c7a) (w 0x2b7445684e907e2 0x1de43b780a50d5e 0xfc44b340a593f6 0x1df454c8a2284cb)))) (q (q (q (w 0x18cc51f83790702 0x19043b586390f0a 0x27ec3ba84bf0ee2 0x22d45114391814a) (w 0x1dac31c87850722 0x18721c8c9fb0c82 0x17ac51183df83de 0x13a629688f50616)) (q (w 0x17c42df88d10f01 0x129c37e811109d2 0xe4424884c71166 0x12f43b9871d0eea) (w 0x18e432087850ed6 0x27ec31287790ede 0x26243bf8add014a 0x16dc2af40a593f6))) (q (q (w 0x16942a943918b72 0x14b6273887e89d3 0x169601480c702c9 0x155234bc47708b1) (w 0x17d446d46af89ce 0x129425083308dfb 0x158a3b5c4d50ed3 0x3c39e476d8746)) (q (w 0x1cf600487970026 0x10be21784250b55 0x10ba3b7c9db0f31 0x109420b477189ce) (w 0x24ec0d1820c8eef 0x82c48c820c8ef3 0x1df616f861e8ef7 0xe523c1c4251479))))) (q (q (q (q (w 0x1e162aa854f0756 0x136239ec7970e79 0x8cc51c479987ea 0xbbe177863090d7) (w 0x2a405681b70041 0x4bc05e81328043 0x7ac0f78620817b 0x29ec2738a54836f)) (q (w 0x23d60c9820691b7 0x1be248cc3810919 0x72429e497b859a 0x275e0c081fe9313) (w 0x175e4b785d712ed 0x16424b7ca5b0be1 0x15e44a649d9844e 0x114c2d2845893c3))) (q (q (w 0x5a606281688b4b 0x16ac4fdc26f04b9 0x18bc13e4a178b62 0x59c0b2820c9447) (w 0x145c0d9819e9473 0x146c4154a3d8a1e 0x26a60a489a8947f 0xd3c272842508b1)) (q (w 0x2956317827e949f 0x1532532c1b50471 0x145a537c5551562 0x62c52a4aa9869a) (w 0x9864ab826094ab 0x279a0fdc21d03f5 0x61448a4957895e 0x8743594ab1831a)))) (q (q (q (w 0x13e4557882e956b 0x111c4424aaf89ee 0xd9c22c4425884a 0x1ec0ff488586e2) (w 0x9c418382ac956f 0x9c28b4abf935a 0x189c1804add804a 0x2b9e2338a1c8603)) (q (w 0xada574c0d10205 0xb2617682430592 0xbb6328867507d9 0x3a576c26515c5) (w 0x19c48a4aef83ee 0x13842ce4af180ca 0x16ac066889c8b3b 0x2bd62df8af38b5a))) (q (q (w 0x2bde2a783ab0aa9 0x276632083e713b1 0x1aa257cc3e71449 0x1aea57dc07b0106) (w 0x2bf657d872700ee 0x164257fc33b0785 0x3a41404b0187ce 0x1ccc08787129607)) (q (w 0x190442d4b058f72 0x211c19d83c4960f 0x243414b09900e 0x22341c83b001e) (w 0x4a585c22d0452 0x243a04b0d8e5a 0x1d42587c7b3001e 0x1c7a588c00f0012))))))))) (q (q (q (q (q (q (q (q (w 0x18b424648a99152 0x5941034b138c5e 0x5fc007800902ce 0x19ec396800e962b) (w 0x2c5c3968008962f 0x15c52b4b0d961a 0x1e1a52bc209040e 0x2c3a58bc2f505e2)) (q (w 0x2c5c4544b0f8026 0x1f8a58cc295162f 0x13dc58dc4fd065e 0x2c560098b14963b) (w 0x1752445c88f1115 0x223e310861d0862 0x1c8258fc6290df9 0x1d12590cb1905ca))) (q (q (w 0x1f34004800f0026 0x2c9624b860a9647 0x2c9e2d689dd0cb9 0xb9459082eb0f49) (w 0x10143e34b199632 0x2a1c1aa4b218f92 0x2cae27385169653 0x2cb63e7833b0f8d)) (q (w 0x2cbe0da81af040d 0x1752598c3330a2d 0xecc2b7493d927a 0x15ba599c61f0c3a) (w 0x2aac30d4b3583d2 0x8340e8877a9557 0x7442b3854e841b 0x24f42e94b378aee)))) (q (q (q (w 0x24f62b5861c8ba7 0x244a59cc57b0c69 0xec40994b3b8736 0xcc21d8c4a509b2) (w 0x2644256440f881e 0x16fc30e4b3d89ae 0xe0c1bd8660967f 0x291e2d98a469683)) (q (w 0x2d0e19283270959 0x12f420b4b459336 0x115401580f6968f 0xfdc1fc83309693) (w 0x8c014820a9697 0x2d3e2fb872a969b 0x1cb439288b30e72 0x82c02c81da96a3))) (q (q (w 0x6bc0b98b2f16a7 0x86c4b94b2f836a 0x1a5e25e869696ab 0x23ea5abc8b30c41) (w 0x18145254b5986f2 0x2d6e07489369497 0x16825aec4051495 0x12f42934b5f880a)) (q (w 0x29cc00383568a4f 0x11c43bb4b618832 0x6f41b8853288e3 0xd9443a45ef8bde) (w 0x34537437186e2 0x2c340cb819304ba 0x15cc2d585b10b86 0x282c586477789ce))))) (q (q (q (q (w 0x139c2b985c316c7 0x139c19587e296cb 0x95c50c8b0c96cf 0xe4c5b388db15ea) (w 0x2d942d680cd0cf6 0xd441a684e70ae6 0x19ec1c68abc96cb 0x2d940f481d314f6)) (q (w 0xd442b9872d0e4a 0x104433d4a7b868a 0x155457b83930662 0x15cc396872514f6) (w 0x29ee1a2835109ce 0x1ddc586852b0a21 0xcc41c68a7d0ad2 0x29ec2d585c10b86))) (q (q (w 0x139c2b9872d0e4a 0x2c9437c4569868a 0x32c39581310bee 0x1f8c2d985d904ee) (w 0x1ce44f684170182 0x155c1d983b70aca 0xe343998a7d0c7a 0x1cdc273872d0656)) (q (w 0x1dde2b988da8197 0x29ee37c82bf0261 0x2af6399863d0c61 0x75439088e30c0a) (w 0x229c33d83930aaa 0x139c2b984110e56 0x7cc09886f8964b 0x155c2b889a303ea)))) (q (q (q (w 0x2a5a5b2c7390bee 0x5cc0e88b678a66 0x6e41054b698ae6 0x75c0c98b6b8a22) (w 0x2d942ca8b69161a 0x19ec12d80c90e42 0x18dc3bb83d10726 0x10d42e2872b0e72)) (q (w 0x277459285ab0b92 0x1cdc0658331134e 0xd341a883450ad2 0x139c2b9872d0e4a) (w 0xd460de85108197 0x15cc58681d70326 0x27b22b4c05f09ce 0x28a41ca86210656))) (q (q (w 0x33412c856903ca 0x139c2b9872d0e4a 0x15a602f854b0196 0xd4c2e4ca41137d) (w 0x17c2b4867b0696 0x15cc27387250196 0x4c6098897a8ad3 0x25ee1aa8007082d)) (q (w 0x29061a984130cf5 0x27745208a7712f5 0x152c02f85690b62 0x32c27385730e4a) (w 0x2ac57d83c48ad3 0xe541bc892700aa 0x2c340d681930e3a 0x16c44f6826f0ace)))))) (q (q (q (q (q (w 0x2a1c45b8a8b0b56 0xc9c1b1834706d2 0x32c39383330e5a 0x15cc2b48af70a9e) (w 0x125c53d426f89ce 0x18dc2fb860b0c1a 0x16ac39c85b3086a 0x1741aa840d14fe)) (q (w 0x1cac1ca800500aa 0x155c1378331134e 0x1c942b4854f15ee 0x32c27385730e5a) (w 0x29fc3bb426f8e6e 0x2c9a2b4c4e70656 0x5d42998a9704ae 0x9740cb835094ef))) (q (q (w 0x29dc2ec8b0d0b5a 0xd542b483310aca 0x1c94002800d03aa 0x29f40f480cb0e5a) (w 0x139c2b9826f0aaa 0x15a454d89ec86a3 0x139c39687251482 0xd442e4826f14fa)) (q (w 0x32c27385730e4a 0xf0c1f3873286a3 0x15a605586a915f6 0x7a42e381af1619) (w 0x139c2b9855514fa 0xd1c54387e30cba 0x15cc1378351064e 0x7a45b1426f89ce)))) (q (q (q (w 0xc945458a7d0aaa 0x170406584e70ae6 0x29044bd826f0b86 0xd4613785c10196) (w 0x14ac288819303ad 0x9bc2738573161a 0xb412d867a8b93 0x17ac53bc511152e)) (q (w 0x2bdc2e4817303a2 0x15cc39687250662 0x16c413785c30b82 0x124409845c989ce) (w 0x7d40f9860b0c1a 0x1ccc2a786390aae 0x15cc0b98a7703a2 0x1c845b185f909ce))) (q (q (w 0xd2c33d80c9017e 0xd442d885c90a52 0x139c2b985b30b86 0x278a064c73904de) (w 0x16b412b87211152 0x4c6399863909ce 0x29bc4bd832b0729 0x139c2d58573041a)) (q (w 0x26fc2958131161a 0x19ec1a58add005a 0x16b452080cd116e 0x1c9439c80c90b56) (w 0x9bc06584e70ae6 0x159c44f85948193 0x16b412b8a19161a 0x139c2b985bf15ea))))) (q (q (q (q (w 0x113429483548263 0x16ac23889db0be2 0x34002872d0e4a 0x3240e9857315ee) (w 0x32c273826f0262 0xd2e1418a86841b 0x2bdc10685c10662 0x95c50c8b0d03a6)) (q (w 0x4c4064872d0e4a 0x836273857304de 0x32400685c304b9 0x2bcc106826f0262) (w 0x15a2106c4e7041a 0x23f438e81ad0362 0x7a40ea8053161a 0xd1c54540538e4e))) (q (q (w 0x1c942aa8af70662 0x16c406585730e5a 0x6c6273820d13ba 0x14c19284af145d) (w 0x1c9446d8a5311fa 0x29f449380cb0666 0x2c34295851100be 0x4c406481b103a6)) (q (w 0x9bc10685ad0b86 0x236a029c57309ce 0x170c2e38533064a 0x28f458682570b5a) (w 0x1402f81d503a6 0x139c2b985170366 0x75a064c05310ea 0x16b4066867b0336)))) (q (q (q (w 0x145c0bc82750b56 0x15cc064805309ce 0x10a42f585d88197 0x4c602988750196) (w 0x3340cdc43d0cf5 0x6c409885ac8363 0x145c06586070192 0x4c602984e70ae6)) (q (w 0x66c003825b1479 0x238c55e419b8a2e 0x16fc20988a70e6e 0x18142d681310e72) (w 0x7440cd85b10e56 0x32c58687210192 0x139c2b985170366 0x1aa20d8c05310ea))) (q (q (w 0x19ec56e80ab03f6 0x14cc0d8836d06ea 0x4c439c85bf0e66 0x238c0cd85ad0b62) (w 0x78c0f381d10e3a 0x6fc06480cb161a 0x15cc28b81b30302 0x326029887509ce)) (q (w 0x2c342e382690b59 0x21d428b81b30ace 0x139c064854f00a6 0x66412e40cb8ae6) (w 0x2bf44ca413182f2 0x249c1c980ab0d52 0x145c0c0819b11c6 0x139c064855500a6))))))) (q (q (q (q (q (q (w 0x16b4098871d0ae6 0xc9c1b683750bb2 0x21d428b81b30a66 0x7bc0bc873300a6) (w 0x32c57b857103ea 0x15cc27380c90a9e 0x66c02e8b648363 0x4c4215872b0e42)) (q (w 0x17044d389dd0b56 0x5e40d885290662 0x1c9439985710c72 0x14c28b88750e5a) (w 0x3242aa8af70a9e 0x32c39c84e70ae6 0xc9c2e0852c80bb 0x14a419840cb8ae6))) (q (q (w 0x159c06589ed0263 0x33412c85ab161a 0x145c0d9872d0e4a 0x2bdc2a7805310ea) (w 0x17427385730192 0x2c342b385d880bb 0x5e42e385708197 0x277419885290196)) (q (w 0x153c57b805d0b5a 0x21d428b81b30192 0x1c942b984e700a6 0xd433540538e5a) (w 0x18cc1ec4035806e 0x119c36d403787ae 0x119c36c405d8f7a 0xcf41e140c98f42)))) (q (q (q (w 0x73c14382048197 0x66e11480f30cf6 0x66c042808b07f5 0x2c3422a80f302de) (w 0x119c394802b051a 0xcc421382970e6e 0xbc4392872d0da2 0x136c26b8991162e)) (q (w 0xb6c5a1408588ba 0xc2c1468b0d05b2 0x8a41468b0c82df 0x135c042816f0337) (w 0x21658b82f108ba 0x1ca423382970e6d 0xbc404284bd0da2 0xb9458b8293162e))) (q (q (w 0x5be1b68530810b 0x18d20d8c3791625 0xcac1fd41cf8aee 0xe0442a41d3864e) (w 0x114c1b3887a83f7 0x96602c8206841b 0x15dc3988b1f0e65 0x127c2b7862284df)) (q (w 0x265c39343518656 0xb34137863487af 0x54c37c8739092e 0x119c39484bd0e56) (w 0xb9436882970e6e 0x9be1788b17010a 0x1cbc1f3851b1529 0x195c2be857b0e4e))))) (q (q (q (q (w 0x119c394826f0e66 0x1aa414b83070e6e 0x21417286d102b2 0x238c58b82f10c52) (w 0x75444d40859632 0x96612c820a83ab 0x188402883b700dd 0x2c32137c12d0266)) (q (w 0x163a1ecc2a70542 0x64c58a442b844e 0x1c221ec4f709c6 0x258426d444d80aa) (w 0xb3408782b888e3 0x13b618d84ec8ad3 0x1bea2e4c31b0d41 0x11243c1460d83de))) (q (q (w 0x195e26089588893 0x25b2335c3171581 0x130439d46a18632 0x1c7631c89548df7) (w 0xb2239dc01310dd 0x130452742c98bf2 0x21be31b88c68f07 0x2b5a37ec6390df9)) (q (w 0x15ec47a489b8962 0x22a62bc8aa8913f 0x273a463c4c112fd 0xc6422f48db8966) (w 0x4d6259813488bf 0x281a47ac4b514d1 0x12cc51d48fd8bee 0x25561b58a8c924f)))) (q (q (q (w 0x22024acc4b313bd 0x130455c48818982 0x25fe301898892db 0x7524c4c63d16a9) (w 0xcac3af41d58aee 0x26fe47b89ec8ebf 0x242a4d1c5f91345 0xcbc559490b8bf6)) (q (w 0x277e2608a0c939f 0x10923bcc57d0ef1 0x18dc31844258632 0x281e25f8a2093db) (w 0x29424cfc4bb133d 0x13cc2af4a0d8972 0x2866258848e8abf 0xe42510c4b10911))) (q (q (w 0x12d456d439189e6 0x29060ae8ab0945f 0x27da4fcc4b913f1 0xba444449f7896e) (w 0xbbe30282ee9113 0x179a25cc4b91195 0x1404948cb8c7a 0x17c1ca40918122)) (q (w 0x1cea049c54d0a9e 0x17dc47a473b82fe 0x293e2608ad891eb 0x242a3afc4bf0ebd) (w 0x15e44ef490b8c7a 0x1096222842493bf 0x23fa222c5f313d9 0x15cc51448ff8966)))))) (q (q (q (q (q (w 0x14b62b9852c9453 0x2222528c4b114d9 0x1ecc58748898c82 0x27742ec85ac94a7) (w 0x232e28d88ca8bb3 0x1d631780750195 0x21d427389f506a9 0xa4c1468b148197)) (q (w 0xcb427d809293eb 0x2132536c4f714d3 0x18d253bc80d0676 0xa5c1724a7b8992) (w 0x17c3234a7f962e 0x144454385328c8f 0x23944a087368a23 0x13b412d8167004e))) (q (q (w 0x144427b89f503a2 0xbc4314828b0526 0x23b41728a7f010a 0x82c12c8207162e) (w 0x18a449f49418af6 0x29fc1788737010a 0x2c3428881d109da 0x59c0638293051a)) (q (w 0x9644a0802302d2 0x15ec476820b040e 0xb9453f8b1705e2 0x214314889682d3) (w 0x1cbc3998a7f0e6e 0x5a61788169010b 0x2c5c0b481990109 0x146c430408585e2)))) (q (q (q (w 0x269c3f14169909a 0x22ee26088ba84b3 0x153c2a6805f03ad 0x21604288e2927f) (w 0x29f402f81e303ad 0x101450c41d78b2a 0x27d62be88cc9283 0x66a50cc89b0e69)) (q (w 0xbc404288e3045a 0x15c2042c2e5162e 0x21720cdc54f15ee 0x1f22172c8490a36) (w 0x28e2178c49116ba 0x5fc585800f0026 0x1a0251cc229045a 0x8a4585800f0026))) (q (q (w 0x4c34e4a7f845a 0x2a2e41f8009001e 0x6d4114828d052e 0x2a565948516951b) (w 0x25ae1bc838112d5 0x2a5e30783910c21 0x258254dc3b700e1 0xf9c38e4aa9894a)) (q (w 0x2ace22e8a1c9563 0x20fc41d85b51085 0x1fec2da86829573 0x2400780130d3a) (w 0x4c0b5469d9572 0x1fee27b8009001e 0x202255cc01302c9 0x168255ec6c907ce))))) (q (q (q (q (w 0x249c42745a189c2 0x216c41388070e26 0x125c41549278e66 0x10c42eb4ac18e2e) (w 0x14c41b68ac295af 0x33c0688af08a63 0x1bf2092c127024a 0x2a742a942cf859e)) (q (w 0x2c043544a9d8aa2 0x179c28d87329587 0x23141b2895c95b3 0x226a4aec45508b6) (w 0x2b542ea4adb88ce 0x1c8256acb33111e 0x15dc2aa4afb810a 0x146c56187269617))) (q (q (w 0x2c3e10e8b009587 0x223e56a81ef111d 0x2b560cd81ef0a9d 0x27a258fc21d0d51) (w 0x291c30749e98676 0xa4c586460f8916 0x2c9652e8732948f 0x1cc2593c33b0e4d)) (q (w 0x15e44664b2980a6 0x2d7615087fa96ab 0xa6c3fd4b63854e 0x21436d4b658522) (w 0x3c00986d496d3 0x1b5637580090dd6 0x4c00780090d3d 0x240b34b6d9066)))) (q (q (q (w 0x1fec2ec41678026 0x1d225b7c2970526 0x2004009800f0012 0x200604282ba8e93) (w 0x1c2a46fc8df0149 0x2144494b71821e 0x1676126859c9127 0x2dce30181c90a7d)) (q (w 0x241215dc6030575 0x45c5b849058bfe 0x2dd61c0874696e3 0x9ee179818b04f5) (w 0x1b925bbc07b1011 0x1e6a5bcc0ed01ca 0x8225bdc7870392 0x2df6002802503b6))) (q (q (w 0x2dfe08981170df1 0x2e0625984b50e4d 0x1b6c39080e70f59 0x1b6407387909707) (w 0x2140fe4b8596f2 0x2e260078016970f 0x3c00980090d01 0x1a0a5c6c82f1717)) (q (w 0x9ec36146838026 0x9ee5c380770d92 0x9ee13d868f0e5d 0x1c8403b818b11f1) (w 0x2ea347c6b30f6a 0x33c07082510812 0x23e62338a2e8813 0x7245c7c077170d)))))))) (q (q (q (q (q (q (q (w 0x12ec1e24b918e6a 0x4400a811c9727 0x2e5e076827e972b 0x263a15cc0850571) (w 0x178443e85070b66 0x263e0a082fe90fb 0x14151829101ed 0x8644784b99801a)) (q (w 0x167e202859e8433 0x17c2175c2eb15f5 0x2bba5cdc4fd09f2 0x21125cec059009e) (w 0xf0c1e0833b0702 0x251443287d2973f 0x8de0da8236928b 0x2e86320863f10b1))) (q (q (w 0x5645d1c2310615 0x2e9e04287aa974b 0xc6c18c8323137d 0x2eae119830a9753) (w 0x24da4b4c17912d1 0x2eb60428791170a 0x16ec111c2230d31 0x2ebe54383308d33)) (q (w 0x16225d8c51b1025 0x17dc4074bb38722 0xe961d28560976b 0x278a2b0cadd1529) (w 0x21417f4add810a 0x2ee60428630976f 0x2eee25f83f509b5 0x135c5dec4a11695)))) (q (q (q (w 0x2efe52289cd09b6 0x136c35e8bbd0e11 0x50c09e848309ae 0x263c17f86e5026e) (w 0xae25dec7df1022 0x277420b4bc1822e 0xb643294bc38b62 0x2b7431c8816978b)) (q (w 0x227a5e4c8a7178f 0x2f243d64b5396a6 0x2f1616a8bc49793 0x27325e5c2cd0571) (w 0x2142b44bcd87e2 0x181440745698bf2 0x2f464ad8812979f 0x2ee25e9c45d09b9))) (q (q (w 0x229c30287c70c82 0x2f563d68817101e 0x2eda5ebc27105c5 0x190440b4bb78586) (w 0x2f6e042887897b3 0x22c25eec5ff1771 0x1f7c40888b7029a 0x22de04289049163)) (q (w 0x135c26c847d1695 0xb8e0f282e288fb 0x203a482c5bf0c3d 0x18f404288a710f2) (w 0x2f7e3d6881b102e 0x187a5f0cbad1031 0x180c5dc4be384ea 0xb6c153865297cb))))) (q (q (q (q (w 0x20745ef8be785ae 0x2f825f4cbd51792 0x1ca45f489050552 0x2f2440e8bdf0f5a) (w 0xb6c3294be197aa 0x16ac2e4863497d3 0x2eb426388190b7e 0xa8432982290616)) (q (w 0xa9c1548a4b07fa 0x129c384880f17ce 0x20743d68729114e 0x12445ef8bd51792) (w 0xe045b94bad97c2 0x2f7e10d88169793 0x93415bc085056d 0x6240c1898697c3))) (q (q (w 0x2e125f3c1c1038e 0x2f1c40e4beb8552 0x24da5e3c8a70f5a 0x85c1c84beb97d6) (w 0x136c252896697db 0x21417e4bef89b2 0xb5c5f44bdf97be 0x2fc6066825c97d3)) (q (w 0x15cc27385c5175d 0x2fce5c28728975f 0x1e625fac8a71771 0x18f440b479982b2) (w 0x117426a4bf597ea 0x1eb45fa881a97ef 0x2414253870897eb 0x2f645ef82bf0586)))) (q (q (q (w 0x12bc5de4bdf8f8e 0x18c25dec0851772 0x18c2458c0851162 0x1c244588b851446) (w 0x1ca40428bbd0586 0x20645ec8791049a 0x2eb43b987ad17be 0x1dce3e38bf5178e)) (q (w 0x1f8c4b38acb09c5 0x159c2b588b3093e 0x2fa43298b3f120a 0x1f7c40882a1054e) (w 0x1dcc5fa8bc70b7e 0x2145f587289023 0x17b426b47918f22 0x20443c888189163))) (q (q (w 0x1dce3d68bf50ee6 0x1dca3c8c077125d 0x15423b9c7ad179e 0x1872408c1e303de) (w 0x2622511c27504e2 0x15945d74acb8aae 0x1a4e3498562975b 0x2cca21ac4350ba9)) (q (w 0x25945a54baf8b9a 0x2f1e1fc88b2977b 0x11f25c3c083170d 0x2eac329447d82aa) (w 0x2f541468293178a 0x17dc4124bc58ee6 0x17cc41445f58bea 0x183e2fb860e8be7)))))) (q (q (q (q (q (w 0xc4618683110885 0x17ca49dc08b1275 0xcec43945f38bee 0x169c2d48af290e7) (w 0x217c2fe882c8b4f 0x5d40bc82388b53 0x16a62f985a882eb 0x82a295c52b0a29)) (q (w 0x1b422f9c1af036a 0x2f3e21c8b8501d2 0x2f7e36e82e90dad 0x59e0bf800f02cd) (w 0x21425f4c5bf0fc5 0x1a0a5f5c5fd0c02 0x297c39846839076 0x1c4c088882694bf))) (q (q (w 0x95605c825497eb 0x20b25fcc1130571 0x22343184bfb8bf2 0x13d427885de97fb) (w 0x203c076879289eb 0x20942fd882897ff 0xa6c00745fb97d6 0x30062d4863097d7)) (q (w 0x2e2600480131711 0x2a92601c9e30f71 0x4b2255c2e10956 0x2fea552c0d705be) (w 0x18144134bfb8c0a 0x24864908852980b 0x2cfa603c2c30d4d 0x2e4a604c56705c2)))) (q (q (q (w 0xfba186c30d061e 0x60454a430f8cee 0x1586319856087df 0x122a3c2c6330f09) (w 0x2152605c48d1396 0x17d62fa882d0c02 0x10ce21684330215 0x3c00480130d35)) (q (w 0x240098694981b 0x9345af4c0f801e 0x3046302872a96bf 0x2fc62d58bf10b59) (w 0x1804202824d0b41 0x229645287028b43 0x304e3e486050f49 0x2cc260ac3250a59))) (q (q (w 0x7245044b318302 0x305e0f181669413 0x1ac41c0899f0f39 0xe044cf4c198f36) (w 0x1cec0098bc29837 0xb6c16b87fa983b 0x1cc43018720983f 0xb6c16b8a8a9843)) (q (w 0x5e416b8b329847 0x2c7e58f8732984b 0x294a613c73b1785 0x7244274c299772) (w 0x17d43184c2b8f72 0x30be1c2804c985b 0x30c63d580830e41 0x1aea55acab50f71))))) (q (q (q (q (w 0x22aa35dc807043a 0x278c42d48ab97f6 0x3046608872097f7 0x30ce52985f90ec9) (w 0x18cc3c28a6902cd 0x43c3534a698ff6 0x30d6582821d0d66 0x1c8437c8b7f0e35)) (q (w 0x2cca61bc72b0e62 0x1eea61cc1790b8e 0x20a261dc5fd0c0a 0x30ee61d87af0bfe) (w 0x30f637386050db5 0x30fe3c986050f0d 0x309a620c28d1515 0x2c42613c0130ff6))) (q (q (w 0x20dc6074b118026 0x24663008918981f 0x2e22588c8211621 0x7a453e46c18d82) (w 0x23843184b898d5e 0x311639d88c89887 0x27e2623cc3b0c61 0x23846004c498676)) (q (w 0x2f160a78bc49803 0x2dbe146873b16dd 0x312e14384510a2d 0x21520a7c14f10d5) (w 0x21fa435c7bf0392 0xd345578acf151e 0x13e42874aaf89fe 0x1bec2148a7289f3)))) (q (q (q (w 0xd3422c4c4d869a 0x1cec004897c989f 0x5fc0048ab898a3 0xf7c5994ab9801e) (w 0x16f616d85bc87bf 0x314e3d586050ffd 0x16f262ac88d1885 0x315e16d85670ba6)) (q (w 0x187c1d582db0add 0x112c4988037133a 0x316661086308897 0x1eba62dc1ef0471) (w 0xb40d04c5d8222 0x30363868c0c8343 0x29c056836f0089 0x29e1fe8a4a808b))) (q (q (w 0xdbe365807b1015 0x2a6a5bbcb770d91 0x12fc5d34a9b83ea 0x25160fc8944974f) (w 0x2f3a357c5730d5d 0x15cc5c44bcf84f2 0x2f165e28bd49713 0x23f215ec0850579)) (q (w 0x20bc53f48fd810a 0xaee04282ba94ff 0x298225bc4b715fd 0x12fc3cc4a618966) (w 0x2bfe0bc8c568f33 0x32a500c3211401 0xb9c4c740cb8ae6 0x25ce31e897285cf))))))) (q (q (q (q (q (q (w 0x28da488c5f91221 0xca454f498f893e 0x10f62e4843c946f 0xe922e4c5fd0b3d) (w 0x5845f343a589e6 0x2eb627e8bac953f 0x24ca0a5c14b177d 0x50c10c493385e6)) (q (w 0x2d7e2fe8b5e8433 0x2c7a300c6011411 0x13cc3494a09986a 0x2efe2608c4c8d27) (w 0x261a258c4b1173d 0x12ec318498782c2 0x2f9e1798280973f 0x302a178c95105e1))) (q (q (w 0x130455745fd8bfa 0x4960a28124955f 0x2e5a13dc8e104f5 0x21449b4b9785ea) (w 0x246625989189817 0x28da4c7c5c5131d 0x2143004a3786d6 0x30d617b8b9e8c03)) (q (w 0x21e22fec4b30bf9 0x7a40b344b38966 0xc2c0ba888e989b 0x294c5ee868282eb) (w 0x2f761998376911f 0x1cba62bc21d1125 0x2d3c6214b27964e 0xcec3d54b4f8e72)))) (q (q (q (w 0x110453b85f90f6a 0x18d42fa857314c6 0x1bdc2fc8b8294ef 0x119c37b4c5f81ce) (w 0x29dc02e85f910c2 0x55c5a78c4318be 0x20745da8c4294ef 0x8745584a7794ee)) (q (w 0x1cd44708a5e969f 0x2bfc1468a4694bf 0x316252fca7714be 0xf5c3994a7791c2) (w 0x14c531872f163e 0x5643548a5f14ee 0x119c25c43d78e6e 0x1acc30286be94bf))) (q (q (w 0x1eac243899e94ef 0x2c02243c7af0f72 0x208c3ff821d147e 0x29dc2438605104e) (w 0x212c19d880a890f 0x39c2438a5f0886 0xcec57c448791c2 0x1a9437686f10dc6)) (q (w 0x1ff2243cc43090e 0x1af440b88131332 0x276c53184871036 0xf5c0ac815718aa) (w 0x121e03d84b687af 0x315a4ccc3190b55 0x8743624a3f80ee 0x20045dac1c91856))))) (q (q (q (q (w 0xa5c1eb4c43857e 0x25ce2ac897287af 0x12124a3c169128d 0xfec242c4db10ee) (w 0x2ee43dc49939326 0x20744a386f698ab 0x153c2ba8394928f 0x1743d6454f953a)) (q (w 0x317e089871898b3 0x1c02630cbb90f7d 0x5a2631c7af092e 0x1b9a222c5e7088a) (w 0x319639586bf027e 0x1b42633c13f0d4d 0x273426d49d393a6 0x274c09c8c6698d3))) (q (q (w 0x31ae19d882298cf 0x2bfc11981f902e9 0xa34149830b111e 0x223a0bacc0107ae) (w 0xa34149817505b6 0x30a20bac2971802 0x1eaa447c28d1866 0x22643da8a331562)) (q (w 0x1743dc87bd0f6e 0x226604286b30f5a 0x1ed4519c9970f55 0x22644ed89e71563) (w 0x1ef43df87b90d66 0x2ac43594899810a 0x1b8a558c7bd0f72 0x300635286ed132e)))) (q (q (q (w 0x2032614c3e7096d 0x17e436681691602 0x2ac45fd8c338c62 0x226461689db13ce) (w 0xa54107888f0466 0x226614983d70616 0x1bf2558c6fd0f6d 0x1f7237ec7bf18c6)) (q (w 0x124454b43118622 0x22624cdc35d1336 0xafc37e4a97860a 0x294c16c87b70f72) (w 0xf5c54b89810526 0x21461646fd9132 0x225c3da46fd8dfa 0x1eb43de805d80ba))) (q (q (w 0x1d4c1c8890297f7 0x146c29086ed0fca 0xe462c785910a46 0x250e26d894313a9) (w 0xf842c883911761 0x26da1c8c9471286 0x1242af88fd048e 0x157428f851d0102)) (q (w 0x106c2c884b7077e 0xcec1f08b4b0b1e 0x1c5c425880b1286 0x206c3b0883d10c2) (w 0x21461983910fea 0x5ec16c81f117f6 0x2a5c14a8293111e 0x279c29a889907ae)))))) (q (q (q (q (q (w 0x5d437e89db1752 0x1aac4cd89928093 0x225c41740818d6e 0xa4c36a8b6f08ce) (w 0x126c3344391852a 0x1c3c44a891102da 0x14842c087e50ea6 0x157a24dc4f10a36)) (q (w 0x119c2dc86df0da6 0x179c2f0858908c6 0xf845a5841b0936 0x5ec16c81f11286) (w 0xa5414989810722 0xf842358bb28723 0x146c24285e70bc2 0x1d2c3ee88131336))) (q (q (w 0x17e404083910dca 0x251c5d48295057e 0x20c39b4081852a 0xcec4a183e10786) (w 0x212c40586cb03e2 0x2fec040881b1516 0x12410e82170426 0x2a5c14a82931302)) (q (w 0x276c4f3889907ae 0x1ee2024c1750dfa 0x126024885b15ba 0x1b6a040cbe516d9) (w 0x16cc3d687bd1206 0x12414a830b07be 0x2145fe421387ae 0x294a109c213042f)))) (q (q (q (w 0x84c16d80818102 0x84e024828d0526 0x1ffa1c8cc010de1 0x2b9c371441b932e) (w 0x118e403880b1006 0x212c365836f1851 0x240c1c8436f90b2 0x205a1b7c46306de)) (q (w 0x16cc1b7881b17a2 0x83c0fc82390b7a 0x187c24f87e286df 0xe4427e8c1c8723) (w 0xa541b782330ff6 0x279c1eb828d0616 0x1240ba821313b6 0x220c2a9436f8526))) (q (q (w 0x27742d686150d5a 0x307c58d81670e76 0x84c149836f05b6 0x12414681750c6a) (w 0x1114172404987ae 0x16d437b41758bce 0xb96248890a8427 0x1ee21b7c1cf0be9)) (q (w 0x2143de87ad00ba 0x237c1b782950c62 0xfac334405d8092 0x237c59c805c86df) (w 0xb6446040498092 0x211c10e86c280bb 0x2db44b98c0e8723 0x8a4116820f14fe))))) (q (q (q (q (w 0x178428d8b8c87af 0x19221f5cc0f0d3a 0x18421ebc1f907ae 0x118e16c844598c6) (w 0x121648884971045 0xa342fa83d713d5 0x16dc24c860a87af 0x16241f4836e8937)) (q (w 0x1ec42ac82d102da 0x25cc112873f0f4e 0x1acc380849b088a 0x156428d815902a6) (w 0xa4c1468a5303ba 0xc2c15f8462844b 0x15641eb85f5044a 0x2ee4149828d14a6))) (q (q (w 0x2ee43db42258bea 0x17d463085f5044a 0xc2c16c8b8a844b 0x1564242870f02a6) (w 0x213441787b5108a 0xf5c149828d044a 0x2442112c5f518aa 0x15643de87171582)) (q (w 0xb46430885910a6 0x237c44980770e6d 0x54c185820f151a 0x2a2c16c814f0d96) (w 0x214c168828d0526 0x27aa112c2250f7a 0xb462d48225039e 0x5643598ab51601)))) (q (q (q (w 0x56458786cc86df 0x16445f6858887af 0x146c43388690bc2 0x11160e8820887d3) (w 0x1ed43d5851b06dd 0xf841f4436f93c6 0x225c22e846b09b6 0x118e3da86db07d3)) (q (w 0x118a235c40d10f5 0x279c14a836f13c6 0x8940e788df11c6 0x8940e788e31806) (w 0x11742358b3c86df 0x20341eb8b45112e 0xdbc42d884d02d2 0x73c4f388df1752))) (q (q (w 0xb46112804905a2 0x294c02e83e911bd 0xcc21ebc7b50db6 0x5ec4aa8a73062a) (w 0x136c26b83eb0942 0x2140ba845d1322 0x124168815307ae 0x31541498295051a)) (q (w 0x1d9c18540498b52 0x117416c815309b6 0xa3414985e707d6 0xb44024885b02d2) (w 0x1b341078b008093 0x2dbc16c814f0616 0x5a440681530526 0x279c1b7884310b6)))))))))) (q (q (q (q (w 0x12611282d10092 0x279c40584b31055 0x89402487bd010a 0x5a62bc8aae8093) (w 0xc2a0bacb9f0e71 0x83c55a8a091886 0x276c4718c2c844b 0x1260248b390092)) (q (w 0x26fa168ca830661 0x40c8436f934e 0x58432782530cb6 0x13bc279897e8003) (w 0x77c13181a70002 0x224c30082bb0402 0x1352000c1170392 0x10a424f8453079a))) (q (q (w 0x22ca0d3c9310baa 0x127c4b68a73062a 0x15fc0d3861f099e 0x5ec4a988b2879b) (w 0x2ccc30f8319050a 0x2ff21ebc5ab0b5a 0x2b0c39743e991c6 0x1ee21f5c7330e6e)) (q (w 0x209a231c7bd1466 0x118c302882b0836 0x1ed430288228837 0x13ec39d85ac88d7) (w 0x12162de861d0ff6 0x1aca1f5cb1f07d5 0x106a231cab508c6 0x181453b8827043a)))) (q (q (q (w 0x118e231841b8c62 0x1ed44118605173d 0xfae1f584631006 0xfa44f388e302b2) (w 0x21e4588446391be 0x1be40a286a88937 0x294a0a2cc6713a6 0xfac119849b8936)) (q (w 0x279c146830b11be 0x118c14988e307d2 0xfa416d849a87d3 0x124146829311c6) (w 0x1ebc60d87aa87d3 0xfae3db87210d66 0x2dc439544638afa 0x2ee4231449b96fe))) (q (q (w 0x56431a81cf111a 0x44c48c446387d2 0x230c149808089df 0xfa40e78463051a) (w 0x2f943dc40818092 0xfa40e78081109e 0x20c04280008103 0xfae1f587b887d3)) (w 0x118e57e86bb03f9 0x2044ed85fb13d5 0x9e7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915281890429065996001294),(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,62871485144761566481203340),(21,999917878962176135),(23,64987400504012844940984455),(26,16617053857904990317674203731435069449),(27,936862535504150670),(31,7822338328240803946633),(33,109960827576454),(34,435805674616520401644369838214),(36,76171477220687430374391902),(41,133606435250206),(46,869290946961080477),(48,133604085973038),(58,3210093800230588915719),(64,74961887318286147655827550),(66,516155),(72,113261375783055),(73,8781713157805590560972),(82,95663820357678),(83,7784949388054045876253),(94,8117414157133615882380),(100,9150404799260976144438),(101,73450914556265487358607560),(140,1278107),(141,1026937277300465858),(146,136128234229114510654125435729395507666950),(152,75264229494205887253414082),(154,3948067152569081397327),(162,85772108693537),(165,8412715203391997026449),(167,106114483200145),(177,194621209395299),(178,873790146729820294),(179,1026919682631098536),(180,9150675058678522634447),(181,124804368777350),(182,14905419600110310195234),(183,128108541386920),(184,873797843311214726),(186,9297735542079826288702),(191,107214464712872),(200,10847144912192706764806),(205,9298230999068712468650),(207,819750800968704134),(208,1035937327380496551),(209,1035927981128999046),(211,5132063722038993917885088077045940),(212,891353100192596835057327996998),(216,914281307998511130),(219,139102986313901),(225,2170465435547780508135207559380998),(231,15772401839),(233,117112015798416),(234,1062978716488294539),(235,8966180598543021383854),(236,128654538801323),(237,128654404575370),(253,9298212923638247186507),(262,576949579732942313738684973250),(265,9297843626821280489496),(267,128651451154491),(268,576496489585696785),(273,112736502093620529255030818),(274,579414274960015118812420907055),(283,105564995961004),(285,105564995960976),(286,122059818131655),(297,282280554095039643588122443794),(298,37178785865093753489162280),(300,1099011914909589718),(302,100067639189650),(303,133053122248883),(304,73148498413213370851410054),(306,9187505488733436240066),(310,116560246309013),(311,626464157735231702525732356240),(317,599232497561679930074878828586),(343,136352328237229),(347,549472143847866410),(348,549472143847866394),(349,481918149437243418),(350,549471593488007194),(354,1134992872366907451),(356,562982392705753130),(359,4612194984015327404061),(360,4685801186204802951779412981940418),(369,864795044384956572),(370,8154023897061215051883),(371,4722659249834464370713),(373,532543),(374,277328795044833386145847509058),(375,576512435457318959),(376,66800235601394356569202717),(384,3505174140969902538784),(390,43435205845006),(391,14610325754071552163856),(392,117654052954134),(393,194621209362531),(399,14794739153262386675778),(420,68916704772860842610278535),(421,8781690634857973473459),(424,9335151508263267696812),(426,963883583378350214),(427,1035941177416278150),(428,4827783005190447967763901791666370),(429,1035945575865442438),(439,9298276039463033086162),(440,1094503917571219657),(452,12175256455500821782538),(453,12175328519691929477130),(456,1035907085977919535),(458,113263389532298),(459,128656552321162),(460,128656686538890),(466,307042076882487431396084695084),(472,8191277710015483584660),(484,1076474124019433610),(486,23112760262132566803861192430166849785000134820001),(491,5132053817913921518579750960332983),(492,136902151077918),(495,1139544861848338609),(500,2312459644815663563120083932143647),(501,128656686055482),(503,71939609680763667063291943),(516,284753714274889124271362351123),(517,12470512451469814947858),(519,68916704768357243050016915),(522,133055269994707),(523,117661972979858),(524,133055135768722),(525,5030547656527852178344139519647791),(530,71939498959767378251604110),(533,4722875449006535221265),(535,133605831155925),(537,8154420235271450837128),(538,1117027414004105365),(542,70730536080009972552138919),(546,8781708621766947348622),(548,14564352151),(549,23112760262131735752377902036076020475521639047310),(550,918845935957803149),(559,8523350641186648252554),(561,7600707119599791235114),(565,15436046438),(568,68916963040790872784912544),(574,8412715217688131215505),(578,626471413319574983329378107560),(579,3800421136337515962385),(589,10469466139),(596,9335079443521531822237),(597,139101979648157),(600,70730646359605113329934350),(601,576510785384595515),(603,463918595744325646),(604,38688873246483358190657561),(625,15705358563),(626,968389382498336903),(628,74055672631994578025996458),(629,16242229475),(630,16242262243),(631,3948017612972643278877),(633,614091407688858965487150694494),(634,70376865177688),(636,1071983720276967622),(648,9150657044280012767398),(649,574474002033427431583712329902),(658,2271889873848535090615370251567138),(659,75264118741673954950840514),(661,9187550532425552830630),(662,74962366992199753001402566),(663,136355080093864),(664,71939683485758758525157544),(665,136355079848104),(674,12013723794),(675,36875705900513246224801823),(679,73148720008358026915692682),(688,69823805015486530030190735),(689,13429788193594314162220),(692,562982392370028573),(694,138554371817676),(695,130307833036972),(696,138554371571884),(714,1094504467595583658),(718,36876517660844078376902711),(719,36876517660835281210138679),(720,34760565381073157854027831),(722,67103352950434546278785162),(723,133604824236211),(733,13724936101522781667380),(734,1139544861915488429),(740,4280162589091381600311),(745,9150688575525389566132),(746,1117027414004367540),(747,623997044361362754163825082568),(748,9298276039463032750258),(759,1908953),(761,130853629141134),(762,16913350779),(765,16242262139),(766,2332724720236450689190755142156294),(774,130307833077937),(775,4929066279031579845472555744329754),(801,14905550244087023403072),(802,14351864145614343323654),(803,4827783005190447963240506927964294),(805,14315123789751604543522),(806,15089887040847405711394),(808,14499591248083033849922),(809,963869287847886934),(810,14757976291497346990144),(811,1040449725315760270),(812,3186983),(814,138555110105300),(815,14315123807345938333762),(816,2028466291749516060052333485178886),(817,3187043),(818,14647165200672710262850),(819,3252563),(820,14942313105852063088706),(821,1026942225639629000),(822,3187019),(824,3318091),(828,3318097),(829,80273610948638),(832,1035908187906162790),(833,1089970077414260850),(839,8486150824142263681071),(841,307042983687456028022492430370),(842,80273610948720),(843,118210788794518),(844,20605407258874308076646580062158987298),(845,702641815480746012),(847,1053922586415644778),(848,1026942225236975816),(849,136355885244595),(854,136355885326525),(855,1094503917571096746),(861,927820693310414895),(864,810742502202146832),(893,1040450275608510671),(909,4612167936026263920666),(910,563012083009585200),(925,1026919683100868776),(926,819754099772031030),(928,80273610948666),(930,864771402066083904),(931,414381198463688735),(932,927840490828922958),(934,16980418748),(936,80273610948698),(938,58034859457024725688836176),(939,8412683686994054316182),(941,396364600662482975),(943,1071970524526592160),(945,4243165518152532975642),(946,1135006073687965820),(948,1026942224498704541),(949,68916963045294472143847581),(950,13429788193594314203180),(951,1058467970437398582),(952,1094503917571219669),(953,14362787926),(955,9298253517067185127626),(956,69520872399639044158505094),(957,8781704117616959930506),(958,1139544860908757149),(961,968391031765778567),(962,8670987650768647307402),(968,4169243409676597714961),(972,120960172171409),(1003,136352327802993),(1009,1099011914909532372),(1021,124806650757288),(1024,549472143847800858),(1032,1071985917487882413),(1073,13429788191944845393964),(1074,864786795631353905),(1077,1135035757279698987),(1078,8781650092016033931406),(1079,563016481593065532),(1080,2287612463763440263185),(1081,3800470679781707800623),(1082,1094503917638443206),(1083,122060086575264),(1084,576512435457343547),(1085,569519521424225367597751271618),(1086,601677549183502978562734350374),(1087,74962182506742967994745030),(1088,8781623074816718921863),(1090,1049460773398061206),(1091,9335151509363786055874),(1092,62126769430560),(1093,12886392895),(1094,1917051),(1096,4787213229688703915013966830624907),(1097,481917598943272974),(1099,576527280341049432),(1101,517963990832963606),(1102,12215279762),(1103,1040428282691272873),(1104,1139547611231568050),(1105,4722659249833994616863),(1106,7084400972808057208860),(1107,1753183),(1108,1040455773166624934),(1109,2064507),(1110,9335079440773222514848),(1111,1040449725382910154),(1112,1121531012289626272),(1113,1139536064882999490),(1114,1139531664957218976),(1115,517946946456313882),(1116,139103590416540),(1117,14430101679),(1118,954878032853188672),(1119,16980418780),(1121,1139516820342284448),(1122,122060220686486),(1123,8818516562964272242848),(1124,1139547611231699122),(1125,66528037625944),(1126,1949903),(1127,136352327803005),(1128,36876480672772091640733722),(1129,1139547611231748312),(1130,4722911480553876881456),(1131,138548666703896),(1132,11677720622),(1133,3948017612972643049501),(1134,106113609998385),(1135,11677712430),(1136,516143),(1137,1425471),(1138,1044962120432017583),(1139,1089997560506671187),(1140,1089956879381569597),(1141,12886327359),(1142,130857387450534),(1143,16643981407),(1144,576496489652813855),(1145,64685131804301781553561614),(1146,562999986703556637),(1147,16309330130),(1148,4464630029828476887065),(1149,1071985917487980717),(1150,562999985160208413),(1151,576519582283063358),(1152,136351657074840),(1153,576527280542244889),(1154,1139547611231649980),(1155,4722911480554212614224),(1156,1035927975893524519),(1157,4612231017211802509404),(1158,58337607492787600865181710),(1159,37782879894063338901184538),(1161,16617134987543404260205553924482146314),(1162,2028404384168011861222355525255174),(1163,279253416017125401),(1164,481935743771074586),(1165,725149913113411644),(1166,91813382119446),(1167,797207507151339552),(1168,1117021362126258219),(1169,463904850170994710),(1170,3800308532600788828174),(1171,1135035762783518832),(1172,1103448986633388082),(1173,4722659250934244442141),(1174,139102985822269),(1175,4169243409676597600270),(1176,1117027414004408500),(1177,463901001410535438),(1178,30239925461017),(1179,517948045967941654),(1180,1071960626908471438),(1181,932341341543014539),(1182,1139544859902181549),(1183,8781713157805590298796),(1184,4501523517975896342554),(1185,549708248079339409426588246156),(1186,105562780344367),(1188,544997684231790680),(1189,134698765328488),(1190,1949791),(1191,63775338472162517446254671),(1192,12885680192),(1193,118211393167510),(1194,1089993170044461257),(1195,15772278879),(1196,4243215057748501389391),(1197,576527280542457959),(1198,68916963067816319242567830),(1199,8191291231262544814215),(1200,1026940026482163906),(1201,864795044385005724),(1202,999917878827925661),(1203,1121521666105114818),(1204,136352328163480),(1205,589330792407513660247492878400),(1206,1089989871509561545),(1207,75264192533105464797053010),(1208,8633940980853356912704),(1210,864791196027125912),(1211,9187577553475574890696),(1212,1067477914444718154),(1213,7896161342680993431751),(1214,8486326530506415587462),(1215,486447590205251631),(1216,106115020226720),(1217,869294245563072656),(1218,1035943925054292115),(1219,2028404386284037923462673126735878),(1220,4464621031976145002543),(1221,74960522106096258303393944),(1222,9298280542513307254996),(1223,1139544312092729548),(1224,122060287877280),(1226,4169243409676329164814),(1227,38690090848697359345778705),(1228,134156727894211),(1230,9335169527061367455961),(1231,508950193568473105),(1232,1139547611231781084),(1233,4722929492202801815581),(1234,1121530462131003561),(1235,133605831188693),(1236,4722659249284238778385),(1237,1121530462063894697),(1238,136905573990569),(1239,6715398548333900587023),(1240,9039481125597648617564),(1241,999920077314203793),(1242,36876185524866361928048666),(1243,2028466290842674116885172300431366),(1244,1099011915513651410),(1245,4501275802401184669725),(1246,1121518367436062870),(1247,9298276039463033012434),(1248,3800452661534907310087),(1249,544971293200973856),(1250,30239925461014),(1251,549501283254935614),(1252,4612194984015730270287),(1253,2332724719933924086383570313297926),(1254,1026940025743884441),(1255,1139547610359202005),(1256,4501487493027436552234),(1259,752135225852944398),(1260,508963937799643153),(1261,15772475614),(1262,133605831123122),(1263,8634116676221453066444),(1264,15503843423),(1266,47832447205407),(1267,15772401871),(1268,1049395344603537487),(1270,563017031751548990),(1271,9187577553475574882504),(1272,136903963369680),(1273,67103500528852247239295080),(1274,1695919),(1275,463919145969901590),(1276,396364600662286361),(1277,134702389682322),(1278,9335079435824547766425),(1279,576529478089138238),(1280,71032878404550149388493005),(1281,130307027828941),(1282,468430992672743503),(1283,581901340111435754874072531138),(1285,1121527164602957993),(1286,544983389170819097),(1287,8781650092566125297799),(1288,563017029939372094),(1289,1022384193407967314),(1290,4722875449008145948689),(1291,1094498968359321746),(1292,8928634007625864036374),(1293,1121529913046130869),(1294,544999334170386520),(1295,37782879889577884168896591),(1296,4501419935184466886730),(1297,16980476085),(1298,360331405596811281),(1299,4464621029227030569039),(1300,73450951463264434129584322),(1301,139104597410005),(1302,139104530301141),(1303,4243161012903637934105),(1304,71939720343210412343918790),(1306,1139544861848600780),(1307,1135044011537080521),(1308,71939498851661743459262606),(1309,37782879889577333607358493),(1310,71939609680754869359984774),(1311,4169446078257234698257),(1312,2089335797133173826439968242941962),(1313,8375384821547146109007),(1314,122059549286545),(1315,869295345477451806),(1316,16617195862012035674647215093927985158),(1317,3468402267056396263453),(1318,76473561092595559911194704),(1319,8966090515553747280019),(1320,517964540790104138),(1321,98967590600762),(1322,463922992112853014),(1323,71938244396500788295458962),(1324,576523980530999358),(1325,1103448986633388114),(1326,4612231017211802476632),(1327,38690090731592223021064217),(1328,481935193277063238),(1329,1925327),(1330,97318457409680),(1331,626472924144776597936163848386),(1332,71032620078056829302931594),(1333,626472622208501129054197973186),(1334,130857656164558),(1335,8781708649256549990538),(1336,7785075489943191248970),(1337,8929224049554385174726),(1338,9187550532427432255689),(1339,9664684048),(1340,623996742166823858302160109778),(1341,15973687457),(1342,1094504467595583690),(1344,1139544311555612853),(1346,1103448436743397464),(1347,1071983720075436198),(1348,8523395679932774801543),(1349,1116991675178483832),(1351,8929264585249633525961),(1352,76472675234542805599109152),(1353,3948026620171965292558),(1354,71939609680763667063554182),(1356,9335124487215729164461),(1357,130302598029450),(1358,1090000867967975594),(1359,247607957310063223079140941863),(1360,1139539913106366621),(1361,136903627743435),(1362,76472675473257231524511897),(1363,1089989871509602502),(1364,8412710712440646025373),(1365,139104597278893),(1366,9187573052624927908041),(1368,8633639238578072944698),(1369,977347647378432103),(1370,79168729915439),(1371,2914864813214439620625),(1372,1026919682631073959),(1373,8670987650219026014347),(1374,8929151952371149840465),(1375,75264635255000071962632344),(1378,8966117537701804040339),(1379,1121529913046376658),(1380,103916064104594),(1381,8744301688622559010863),(1382,1040450275608486035),(1383,74962182506742967994884294),(1384,106994436554917855330123818),(1385,15973671119),(1386,9298230999068712509610),(1387,5111783788315420777692592915284168),(1388,576527279669837854),(1389,4464630029828476837910),(1391,4243165518152532975645),(1392,9335174022963406774466),(1393,76473745596116777448259744),(1394,1139544861915709645),(1396,3246865665347264126984),(1397,1139544311153000629),(1398,626472923923388645804818841760),(1399,4787213223945863495938016134922379),(1400,16616688715103144019930474951534026758),(1401,134156727894198),(1402,1139547611231699126),(1403,1071985919098724522),(1404,508950193300037649),(1405,516126),(1406,113259361722383),(1407,9335169527061300125869),(1408,4722875446807444717585),(1409,3210012722242284470297),(1410,10469900315),(1411,138547123159105),(1412,69520835190854387031949326),(1413,1058470170803429546),(1414,98967590600734),(1416,98967590600794),(1417,414381198463721498),(1418,71939498793112749145948328),(1419,1491007),(1420,1253439),(1422,16309330134),(1423,79168125919262),(1424,963875881091752000),(1425,864790096045736000),(1426,4612231017211131265054),(1427,1035941169831927838),(1428,133606165790750),(1429,8966189605742276296870),(1430,8486466149785069477952),(1431,130857588613289),(1432,1071983720074371111),(1433,1139544861848338604),(1434,130307833036971),(1435,1139539913509036205),(1436,15503966383),(1437,34063495850846229854962235555256082442),(1438,9298158931028374454428),(1439,1139547611231781052),(1440,2028466291749516073564784185065478),(1441,138553297805468),(1442,1135029165378240668),(1443,122609775304850),(1444,67103352950441142543122578),(1445,1026937277300359313),(1446,1071953480082710663),(1447,4612194984014454841361),(1448,121509457649694),(1449,589330189383476958465745035430),(1450,1892559),(1451,9335115476166841483452),(1452,1071985916615434315),(1453,4243142984209598439449),(1454,1121521114738426024),(1455,4243192539750297198647),(1456,4908912643605128467963932409708744),(1457,136904432951468),(1458,136904432869548),(1459,614090199095229372318837227688),(1460,10201063448),(1461,71939609680742224103784590),(1462,1053941280395296874),(1464,85765866643483),(1465,486447588594638895),(1466,3948017612972643278879),(1467,8929151952371149299727),(1468,963853886832238615),(1469,1053942371987087403),(1470,71939720136026685193904263),(1471,85768014356507),(1472,13825204315),(1473,117657945194519),(1474,963870386016215063),(1475,2914851302415557541919),(1476,1094503917571096749),(1479,2176931999321182953489),(1480,73144218426251469790765073),(1481,355825057190371342),(1482,1597595),(1483,47832447107103),(1484,136901345599627),(1485,16711983320),(1486,584376614251204040031361687691),(1487,576527827814826015),(1488,16644055105),(1489,869298093920878737),(1490,106115489980561),(1491,14965915711),(1493,869298093786661009),(1494,626471715551038917278556504230),(1495,9335174026259726770348),(1498,8633724777281293246507),(1499,576496490391011357),(1500,70376932229179),(1501,118761148645521),(1502,564567761267056822700561637521),(1503,9039994594235594236111),(1504,4501415414540529975327),(1505,1094498968627724434),(1506,117658281451606),(1507,9335079443522135802001),(1508,3984978655114472939567),(1509,4612235490020875804698),(1510,8412692693643553161369),(1511,83568722632727),(1513,120960239009881),(1514,14362869846),(1515,105565801250972),(1516,117656401920065),(1517,70375053156411),(1518,8560262142083443261511),(1519,864786796167815192),(1520,4501523500931586908202),(1521,139102986404021),(1522,70375925596219),(1523,247725470450499606),(1524,9335174031210079502548),(1525,9187505470039792124043),(1527,75264044986221757186965661),(1528,1099011914909270196),(1529,963870386016665623),(1530,85769423413275),(1531,122060556337241),(1532,4501415414540529975325),(1535,963870381855465495),(1538,8255307835),(1539,5756032705081943482384),(1540,9335174031210683146397),(1541,63225878470678),(1542,810742502202245148),(1543,98967590600816),(1544,1007646),(1545,12885909568),(1546,74962366992199753001443526),(1547,1026919682966642856),(1548,70728875710867016419557407),(1549,4169446095851568226321),(1551,1139535513248047272),(1552,15704481822),(1553,9335169500120178032760),(1554,1139544861848379573),(1555,8966144558197707735208),(1556,4169428079254035374094),(1557,128650377027627),(1559,32341680449420455472889867),(1560,113253590360079),(1562,576527827814703135),(1563,1053928083100655646),(1564,1139544312092524725),(1565,1982587),(1566,10201554968),(1567,12214820918),(1568,9150454355904878149752),(1570,626472924476817994559859818664),(1571,133049497665598),(1572,3800425643785433899033),(1573,71939609680764217155051671),(1574,1067478468093370536),(1575,8523395679932774998166),(1576,569521333595312034896233693334),(1577,13825433678),(1579,4169446078257234583566),(1580,1117010365533331514),(1581,1067450430144184464),(1582,31887917817883),(1583,9297861642867312123931),(1585,85770296336442),(1586,83572548124705),(1588,68916963009263475698696345),(1589,1035877398157582407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2370751,get4 s2370751 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2370751 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf428ecb1f03f9 0x24bc35f451f82b2 0x147c23183e9104e 0x56457e85930392) (w 0x64432c868c88c7 0x7fc00d88630a46 0x7041bd8b010b1e 0xf9c5c7899f144a)) (q (w 0x1cc4362821d0037 0x20944278853100a 0x2d5457e83eb08c6 0x56446f88e309e6) (w 0x276c27f860704f2 0x2eaa0c8c0490102 0xa4c529846385b6 0x2d5414689db07d6))) (q (q (w 0x72411281fc87d7 0x6a28fc88d15fa 0x1cc43628825044a 0x147c4278853100a) (w 0x13fc3038279111a 0x237c57e88e307d6 0x2045aa89db0322 0x1834310401b8092)) (q (w 0x129c16e84d90616 0x2c440418000844b 0x118c5b68749161a 0xfac112801b0526) (w 0x13cc2c98b5511c6 0x9e40c8828d11be 0x12404089db09fe 0x1bc2000c0811672)))) (q (q (q (w 0xbac3d2401b81ce 0x21e43ff4081810a 0x18143a841918f56 0x26d43e243eb8e82) (w 0x1ee2279c7d10f92 0x1814415451f980a 0xcec40445218f7a 0x148e44d84411092)) (q (w 0x18c22aecb2d0f89 0xf2c1ca455f8102 0x15fe4558bb88797 0x2e0439584bb0ffd) (w 0x11d422c834f0977 0x160625788a701ea 0x892162c2c50601 0x15644c4422582a6))) (q (q (w 0x16a644487328603 0x42a2dbc62715b1 0xb641d8426d84da 0x54c1468c5101b6) (w 0x283a06dc32b095e 0x2c25785750236 0x116420683488763 0x2c25789610056)) (q (w 0xf5e16d83d68693 0x20b42dccb71121d 0x12d441287af0e16 0x12d439746018b6e) (w 0xf5c30046119046 0x1a8c1498c5101b6 0x138c003828b04ae 0x1394308858111de))))) (q (q (q (q (w 0xd3c22c845d0d2e 0xd241928061095e 0x31421ebc8a701ea 0x1926540862105b6) (w 0x193e41684b50e71 0x20943d785b90e15 0x19243278c37096a 0x257c06d83ab0d42)) (q (w 0x138c00383d7032a 0xd3c34b83f109ca 0xd241928061095e 0x222206dc8a701ea) (w 0x16dc25a882718ca 0xacc0dd802f0112 0x1604477828b04ae 0xd3c22c845d0d2e))) (q (q (w 0xd241928061095e 0xbe4a888a701ea 0x16a425a8889104d 0x257c21283c9026e) (w 0x36c4a8802f004a 0xc94308800500c2 0x11641a483f109ca 0x229c25780f5069e)) (q (w 0x15f40468424805f 0xd3c2728459005e 0x106445380f5095e 0x12ec3c1800709ca) (w 0x2082017c8a701ea 0xbc044c72d096a 0x1e0c20c84e4805f 0xe341d8408d800e)))) (q (q (q (w 0x159444340db8656 0x36c25d4195864a 0xbc45380f50692 0x23425d402f8112) (w 0xbe45380f5005e 0x12ec2bc85ef0a29 0xbc5448353033a 0x1d42017c8a7095e)) (q (w 0x2bba046c67b096a 0x15402f83090526 0x8dc0dd80aa81b7 0x36c0ad89690566) (w 0x2e7206dc05b00aa 0x21c0ad83090526 0x129c30980db006e 0x2a0445684d50d5a))) (q (q (w 0x12ec07884af1192 0x229c079808d0022 0x2faa06dc4fd005e 0x4ac0a8823b03ee) (w 0x17c02a856d095a 0xa6c44840559546 0x56c252812b0ada 0xa5c02a8037010e)) (q (w 0x19744f8829109b6 0x1124228811b01b6 0x16b42d889dd09fa 0x4425d80f1095e) (w 0xbc45380f3011a 0x12d4399405589c6 0x28fc35f40db904e 0x12d441287750f5e)))))) (q (q (q (q (q (w 0x27d414280548257 0x1eba02ac4bb14c6 0x193c61b84b5058a 0x255c25d423b8436) (w 0x30da162c4e30567 0x23640a981590256 0xf2611d89508693 0x23ba1ebc5c113dd)) (q (w 0x117423a85b3143a 0x104c56285af084b 0x224a224c4af04b6 0x4ac3988721163e) (w 0x1802095c8d901b6 0x12bc1a484d9094a 0x139632788d901b6 0x15f403980870255))) (q (q (w 0xe3c22383d5006e 0x12bc462840d0662 0x1124046808912a6 0x229c02a861101b6) (w 0x22cc26a4087805e 0x27d41a4456d895e 0x8ec46c45818c9e 0x16044a886350afa)) (q (w 0xcc44c8876b026e 0x21c2b680db081a 0x15446289530112 0x1152043c8a7095e) (w 0x21c2d584af084a 0x112404684af1576 0x229c02a861101b6 0x10343ab4087805e)))) (q (q (q (w 0x21a11dc3f10236 0x2314044823b058a 0x1564538055095e 0x12ea043cc070d65) (w 0x2c9439a405580aa 0xc044a8423b8e5e 0x9864fa8260858b 0x1d5c2b582930025)) (q (w 0xa340d389850c36 0x154257863513ea 0x12ec07989531166 0x10960448015114e) (w 0x261422a8acb1339 0x184425789f511b2 0x12ec07989531166 0x11264778089002a))) (q (q (w 0x254c00a840f0ead 0x10942248950881f 0x27c445380db00aa 0x254c459840f07e2) (w 0x224046801501e6 0x1096453802f0976 0x297411d84b51051 0x25f211dc0db0c22)) (q (w 0x33422383d50afa 0xd24162444981e6 0x13644fa861111b2 0x3cc20783f1095e) (w 0x8ea162c4bb0112 0xb14327434988ba 0x1cc2162c0db114e 0xf222c0c825096a))))) (q (q (q (q (w 0x236401084e5028a 0x184431a89f507a6 0x11741da84a501b6 0x112422d84cf08ee) (w 0xfc42c082c50752 0xbc25d8089081e 0x51645380f3095e 0x51422a89f51309)) (q (w 0x2340798425095e 0x51645384bb005e 0x51447784750bad 0x3cc4a9840f0656) (w 0x109425d8089011a 0x5164538055005e 0x512162c4b50d7d 0x1041bb41458566))) (q (q (w 0x1cc09542b38a5e 0x1e6414682610896 0x136409b888912a2 0xbc257846f0236) (w 0x514006801100aa 0x27d446c808901b6 0x186a017c8a70976 0xf340d382db0ade)) (q (w 0x154257828d0c6a 0xfd41f8875513ea 0xbc45684d507c2 0x18440a28011095e) (w 0x12ec4fa808901b6 0x25b2017c8ef114e 0x22cc017412b88e6 0x4ac04481450022)))) (q (q (q (w 0xbe02a88a70976 0x193c47780550691 0x12bc4f941a7805e 0x69c2ac851b0c4e) (w 0xbc327861111de 0x1cd20d3c58101b6 0x193a130c829096a 0x23bc01781a705ca)) (q (w 0x160402a826101b6 0x273c08d856c805f 0x8f611e8452834f 0x175c218842913e2) (w 0xbc23a89ef034e 0x2240a28011095e 0x15445384bb0256 0xf52017c4bb14c6))) (q (q (w 0x114a02ac315062e 0x2320a2c319062a 0x2c7a046c011002a 0xb1606d821d058a) (w 0xba043c08705fd 0x13e4567402f93c2 0x16940b588a885cb 0x26720b5c34d159a)) (q (w 0xd2623a8961075e 0xf2637d85791895 0x12ea1e6c3fd1425 0x1384282402f805e) (w 0x103e181895087a7 0x1e4a212c0771619 0x1126017871f096a 0x12bc0b48bf70475))))))) (q (q (q (q (q (q (w 0x13b447784bb114e 0x156448386108477 0xf8406d81690897 0x189c2c084ed0476) (w 0x8ee47784bb114e 0x116e18b838d12c1 0xe4c22d888102d5 0x12bc0b488af0636)) (q (w 0x2acc26a44b58aea 0x12bc06d84b50c22 0x16d404484bb114e 0x193c11d826111de) (w 0x25841d8808c89cb 0x12ec453846f08b6 0x219420743b18112 0x5ac07b808b02ae))) (q (q (w 0xbc31786270046 0xd3422c8145159a 0x4dc45384af0976 0x5a41e686fa881f) (w 0x12ec13088a70c56 0x189c2f043b18762 0xec4308851b079b 0x193c2da823b07e2)) (q (w 0x139406d88ef04c2 0x41c07b423b8976 0x2b3445484590052 0x12ec01784af069a) (w 0x8f21a6c8a708ea 0x13b41a689770852 0x11d40a2811b146e 0x12ec04484af114e)))) (q (q (q (w 0xec64f084ba847b 0x116e3088a550891 0x1de40e885f302cd 0x224017845b11b2) (w 0x37c1e784bb0aea 0x173c3ab84530056 0x8f41d889770852 0x135c1f881450236)) (q (w 0x8ec23a89f1146e 0x22425d88a7095e 0x8f627681688477 0x8f4308894901b5) (w 0x229c25784d508ba 0x23211ec8ef0976 0x27c411e408d8016 0x252c51a423d914e))) (q (q (w 0x146c11d83f10c4e 0x13b445381690c22 0x12ec11e80db11de 0xf3c1a681a6879f) (w 0xfcc1f88961115a 0x12ec45384ed047a 0x8f6046823b0112 0x1354237847314d5)) (q (w 0x195a1a6c4af13e2 0x2efc30d8549081e 0x22b406d83f502d2 0x229c11e834d0692) (w 0x12ec044808d0476 0x146c3138a4c879f 0x36c47783cf0c22 0x224046834d07c2))))) (q (q (q (q (w 0x252c453823b047a 0x23bc1e786110a36 0x69a1e7c0db0c4e 0xfcc1a483cf0762) (w 0x8ec046823d069a 0x69e45384bb0112 0x184211dcbcf17e5 0x117406d83b11292)) (q (w 0x8f645389f111de 0x22bc4ef838f02d5 0x12bc11e84d482d7 0x156448388ee847b) (w 0x1bec327861107ae 0x36c4b0840d131e 0xf841f983f10236 0x12ec3138581047a))) (q (q (w 0x69c453808d0112 0x36a0d3c4bb12ae 0x23bc24885811216 0x4ac459864f04c2) (w 0x22404688a70976 0x16d41e6423d834e 0x22404688b30c9e 0x36c308851b034e)) (q (w 0x8f44778089096a 0x98445384bb0256 0x1bec4ad8610847b 0x8f4266811b084e) (w 0x22cc32785b501b6 0x229c0d386270256 0x23bc04680890976 0xd0c459412b84c2)))) (q (q (q (w 0x564162858a847b 0x146c313830112a2 0x98606d855911de 0x136c162c45d0bcd) (w 0x146c31384af04c2 0x9fa130c8ef01b6 0x193c459895301be 0x184446c818b04c2)) (q (w 0x18bc4a685790afa 0x112404484bb034e 0x9862c088a7011a 0x103432786fb0895) (w 0x133408d88ad01b6 0x160413083e109a2 0x22425d81a70c4e 0x229c09588ef011a))) (q (q (w 0x25da095c4bb12ae 0x15644d8426195ae 0x5ac06dc0db12ee 0x124431586271102) (w 0x229c09584750976 0x234459864f095e 0x5ae2c081a70112 0x16040b5857901b5)) (q (w 0x12ec248862b0c4e 0x193c09588a708ea 0x69c044808d1166 0x36e25784bb13ce) (w 0xdc4408575072d 0x41c07b80050046 0xd0c4b68a4f12a6 0x12bc26d80db064a)))))) (q (q (q (q (q (w 0x4ac23a84bb005e 0x1bec4bb402f914e 0x46c06dc4270862 0x4ac23a802f07e6) (w 0x229c25d8089011a 0x7b4038402f834e 0x40406880348113 0x25d42d6403581fe)) (q (w 0xb3c3df408d935a 0x4ae38087b70f72 0x5ae2df8abf1209 0x36e23a8b9b01b5) (w 0xcc20d3c36308a5 0x285a167c8370fde 0xc0618d8319002a 0xd26085827301b9))) (q (q (w 0xd3636d81470e01 0x216a1c7c02f0c61 0x20b21cbc63d0c6e 0xec642a880d1232) (w 0x1b321e6cc5f1059 0x8c22c43cf9836 0xf341d8440f804e 0x10a648c8710879b)) (q (w 0x1eac3db88db0e01 0x112e39084498f5e 0x116e31b863910b1 0x12be0a1813d0d4d) (w 0x1cca25ac02f0a8d 0x4f438544bb96ea 0x4e439144e58e56 0x1b3a27cc7030dba)))) (q (q (q (w 0x116c5dc45478282 0x12ec413456d805e 0x162e053887a8b03 0x1696017808513fd) (w 0x139c1d989a70959 0xff447a45a99452 0x16de1208bc08b6b 0xdba2dcc02f1771)) (q (w 0xbc2bf436f89be 0xec624883b08b9f 0x287a168c8f705a1 0x22ac2b645d7805e) (w 0x17be1fc84da8adb 0x9722f9c4bd13b5 0x4c42f846018826 0x4c625084a51736))) (q (q (w 0x184642784ef0e25 0x16c42a2c0c50a89 0x25da313c4bd08aa 0x18ec3e9462b9736) (w 0x19262e7862f8c72 0x14a41a385a30a25 0x12943b4813105a2 0x14342d5464f8942)) (q (w 0x24645b646578be2 0x16b415086008cb3 0x2fba300c2970b56 0x2d0c1b6865b82a6) (w 0x12f45cd89ef0be2 0x2ce45cd864e8cbb 0x16a4308464f897a 0x201c2b684910c9e))))) (q (q (q (q (w 0x149a308c5cf0c72 0x12445a18713014e 0x12d439940a7805e 0x136c1b1845307fa) (w 0x184405381530ed2 0x2e6c2e78639097a 0x15b445584910c92 0x10c432b8452814f)) (q (w 0x15fa218c4bd084e 0xbc05388270c72 0x12442d483cc814f 0x12d439c457f814e) (w 0x144c2bd8a748b9f 0x173e1fe85ce8a27 0x15fc25084a505a2 0x29c41688ab0922))) (q (q (w 0x2d0c2c587188aff 0x12ca2c5c82d0922 0x1904416880d010a 0x12ce053885b0fb2) (w 0x21822c5c02f0b15 0x173c2294611872e 0x54c3b484db06c6 0x210c45584910b16)) (q (w 0x15fc25980a7105a 0x4f42a340a7897a 0x29c23a856c8967 0x15b6000825c8a8f) (w 0x213a2bfc07b1265 0x12ec42745818b02 0xe5c44b885a8977 0x21841e685a9109a)))) (q (q (q (w 0x117424884751552 0x29e2a38843014e 0x85a1cbc02f0915 0x55426d4217805e) (w 0x18fc3e443cd87f2 0x2e843e9448b9056 0x3142d845478fae 0x2f6a2c5c455142e)) (q (w 0x19262a385cf805e 0x1c2a327c605072d 0x1f2424584a7176e 0x193a245c0a70c92) (w 0x181425a464996fe 0x1afa32bc3fd0c9f 0x136c3858b4b0292 0x20843e4849f094e))) (q (q (w 0x122c09b85470b9e 0x232245c4bd014e 0x2b8c08385ad050a 0x14a41b6888509c6) (w 0x16fc2f88b9b1166 0x19ee053848b011b 0x209c161864105fd 0x1924346c7c90e16)) (q (w 0x22cc1b68ae3026e 0x17c45cd80850922 0x83425383fd0b7e 0x16fc2f8867b13b6) (w 0x2282245c0a70916 0x201a227c44f0a8a 0xe3a25dc8270976 0x12f424546498c0a)))))))) (q (q (q (q (q (q (q (w 0x19ee5b882bc8917 0x18f42d684130ad9 0x5f427b88f7107e 0x128c24f88b3059e) (w 0x18f4403456d805e 0x18f442745ad9016 0x18f4413469d90a6 0x2dd439b46a19056)) (q (w 0x18f42d6869d1056 0x138a10bc4bb042e 0x124410b44bb85a2 0x12ee25d858a842f) (w 0x1a8e39b863d0e65 0x128c2b684fd0661 0xa451e456d893e 0x139c1a38a8708b2))) (q (q (w 0x21420d40298ae6 0x5642f7441b805e 0x173c20d88228bdf 0x18f4423441b8bde) (w 0x16143ce46ab9096 0xf0c28585050316 0x114c2c5833309be 0x1a8c3558657005e)) (q (w 0x2bf420d85ad0d42 0x12442b680290bde 0x122c10b81cf11be 0x244a20dc02f014e) (w 0xb1c326458b8bba 0x58c09286870596 0x1424282818d030a 0x1c4c37886c70b16)))) (q (q (q (w 0x193642c88350eb2 0x195e31e83e70d95 0xdec1c183c30c9a 0x2dfc57e8747061a) (w 0x37c07883330d46 0x16b42c9845508a6 0x193c35140f1805e 0x15b42f780f107fa)) (q (w 0x276c35086ab094e 0x73c46f841b0002 0x122c24882170a6a 0x3c625e802f014e) (w 0x85e3028b7f0571 0x109c229844f08ad 0xecc294850d0662 0x307c2de8b3f09c6))) (q (q (w 0x26b430082a10ff6 0x3c42df8b9b0be2 0x22ca078c0a70916 0x29c45c841b88e6) (w 0x113e05384a701e2 0x3c425e84730ad9 0x3c423a80a7089e 0x12f414288c4814f)) (q (w 0xc6c18c83010b62 0x18fc3ec40a7814e 0x1c82078c8cf10c2 0x4ac3d2428591b6) (w 0x1b440a386f88257 0x4aa227c4f90966 0x1c82095c0a70922 0xbc2af448b91ea))))) (q (q (q (q (w 0x3c427cc8ab0967 0x2bf44a281fc81e3 0x1c6409e87d88a1b 0x1ebc24882848abf) (w 0x29c38087b70f56 0x15b622d8610850b 0x1244558b170c61 0x3c401784bd0ada)) (q (w 0x1efc24587008093 0x23d439340f18f5e 0x23d4398448b8e0e 0x122424583810e22) (w 0x306c35a4489805e 0x2e6c21883d68917 0x306c359443188ea 0x1eac3db87b90e42))) (q (q (w 0x213c51d87328c03 0x2d3c35f4611805e 0x1ffc4168825104e 0x12f459c80610c02) (w 0x18e4305460182b2 0x216c1e787388c17 0x17d4244880d10aa 0x209c2ac860a879f)) (q (w 0xff41e7882d104a 0x180431585270b66 0x10c459e812b02b2 0x2d0c05384910bea) (w 0x4ae0248475097a 0xf3e361818b0d61 0x16a429383fd01e1 0x29c5a180490256)))) (q (q (q (w 0xff41b789c88093 0x1edc3df87b90bae 0x3c605384910f56 0x1da429483470a25) (w 0x4c41688b9b0b46 0x12f425084a508ea 0x15ec0c9852a8257 0x12409580f08263)) (q (w 0x1efa078c0a70f5e 0x12443d587b70bae 0x269c4df83fd014e 0x29c3d780f109c6) (w 0x11d4538862685a3 0x1edc1c0802f0922 0x1f621b7c4e30f56 0xdba218c62f160e))) (q (q (w 0xb4407885f5014e 0x73a078c0a70f5e 0xdbe07882d1897a 0x1ef447589ed0f7d) (w 0xdbc05388ab005e 0x2ad42bf87b48913 0x17bc2f987870d66 0x12f455487690002)) (q (w 0x1eac3d980f10092 0x29c3df87bd0c6e 0xdbc244802f11be 0x109c216887a81e3) (w 0x1e944458a1086df 0x2ad42bf442d805e 0xa9c529805d11be 0x17bc359865d0b86)))))) (q (q (q (q (q (w 0x1ed43c3842d02a6 0x29c3d587bf1156 0x2e6c3b4812b097a 0x3c4017804908ea) (w 0x20431d838e8093 0x29c45587bf0f4a 0x1260788049052e 0x253a078c51b10f9)) (q (w 0x124425d87b7111a 0x127c25184bd0f5e 0x4ae01787b30836 0x1ed40c580f10f71) (w 0x18fc16888df0052 0x1e9425e87870f7a 0x247c05540f1805e 0x2cfc5cc840f1536))) (q (q (w 0x2afc15680f702b6 0x104c3208137020e 0xdb410687b915c6 0x26ac2f8888506ea) (w 0x222c07885bf155a 0x106c45984bd0f4a 0x1eac09584a70f66 0x265a055c0a70092)) (q (w 0x1ef43dc8ab50c7a 0x237c05387ab0d66 0x2d72078c02f039e 0x16fc57a89ab0b7a) (w 0x17bc01487b501e2 0x106c09580ab039e 0x1ecc02484bd1166 0x1f42014c0a70f56)))) (q (q (q (w 0x1cb2055c70311b6 0x1aa2078c70d027a 0x3de25786f90292 0xa12095c7fb1889) (w 0xc0a0a4c049094e 0x86c3908285827a 0x1ef43d2863f0f72 0x73c46f88eb0e02)) (q (w 0x129c01780a70292 0x1ee2168c4bd0092 0xbc3de80010c7a 0x29c01482d1097a) (w 0x86c478872085a3 0xa741a687b90c82 0x73c46f80a70f4a 0xbc16880290292))) (q (q (w 0x26ac1488a52869b 0x1ecc2df8c090952 0x103c25e834c881f 0xb4401480a70292) (w 0xa416882970092 0x2d82014c0a70f52 0x126014887b06de 0x1102053c02f0919)) (q (w 0xbc2214149805e 0xd36017843e85a3 0xf02207c02f091d 0xbc1e143c1805e) (w 0xefe01783be8787 0x29621e2c02f0789 0xbc4e0442d805e 0x29601780a4887f))))) (q (q (q (q (w 0xbba220c02f1611 0xbc52542ef805e 0x12260178be48887 0x27fa246c02f11bd) (w 0xbc307448f805e 0x12a601789c6894b 0x2a4a257c02f11a1 0xbc62344bb805e)) (q (w 0xc4601783108a27 0x13ca000c02f0001 0xbc29144f3805e 0xbe01781908a47) (w 0x26620c8c379014d 0x8ec38f45278636 0x3a41a6423b970a 0x1a3c3c3452b8f12))) (q (q (w 0xf1619d83c48aff 0xb422d1c1131001 0x7c1bb45a98676 0x940d145d7804e) (w 0x68e5b88800804b 0x17ce15382a11629 0x12c61c084b11029 0x1cba2fac40505a1)) (q (w 0x18a40fe4601924a 0x303c31c87648c17 0x189e15382a10c1f 0x2af4318c079096d) (w 0x206442b88091092 0x209a326c7350d92 0x18e438988070c22 0x1a1e11388a28cbb)))) (q (q (q (w 0x56a347c33314c1 0x36c08d46ad853a 0x20c1e140db87e6 0x13062608c4e8d6f) (w 0xe3a369cbe31315 0x18f41c746d58c72 0x1c3e5a080a68dfb 0x23a0ca9d10a1)) (q (w 0x7c44a1474b852e 0x1d5654f81fe8ea3 0x2a7237ec6fd10b9 0x2a444814757875e) (w 0x14523b2c62d0c4a 0x73c052476793ae 0xba617484a88ed7 0x1372254c0831725))) (q (q (w 0xf2a3bac155139a 0xba43c043cb874e 0x1de6470879085d3 0xf0a3c1c62d1441) (w 0x2cc4168479187ce 0x27923ccc6330502 0x143c59647d7849a 0x1572287c6330666)) (q (w 0x166c16884df1416 0x16cc25f86330c4a 0x12f43e38405135a 0x26b42df87d50f92) (w 0x1c8c25e87c701ce 0x14ec3e847d98862 0x26e45a0855709be 0xcd44d085bf0fc6))))))) (q (q (q (q (q (q (w 0xff43ea855d067a 0x18941a6889b0292 0x12f43e387430f96 0x11ec25f87c50f92) (w 0x10c43ec845d0986 0x12f43e3872301ce 0x1f6415586dc8fb3 0x1f3c2ae83d28fb3)) (q (w 0x45c08888a487a7 0x1f663ec85468fbb 0x1f962e682710c3d 0x299c3ea852907a5) (w 0x159c2b589050fa2 0x12fc3f28b2303e6 0x1f6425e87c30f9a 0xf4e21885470a32))) (q (q (w 0x7d43e880b10915 0xe5a245c1ef0ace 0x8ec13f818f0e1e 0xa8c14887890e1f) (w 0x4443e7848b1646 0x1c0c1ae852906ea 0x129c45984c7098a 0x18a431283d30922)) (q (w 0x1d0c3e587c30f9a 0x1f2425e87c70e46 0x1f4c3ec84bf0f8a 0x2c21e9c4310a8e) (w 0x1412245c1eb03e2 0x1f54275809312e2 0x2be435a848b167e 0x14a41ba87cf0aba)))) (q (q (q (w 0x22cc25184c7098a 0x1c8c3e187cd0c66 0x146425f87c5097a 0xf4c5118b230fa6) (w 0x1fd63ec85470862 0x1f242798b59081d 0x26843ee87d5080a 0x288c59187f50c42)) (q (w 0x151c218862f07a6 0x1c8c25f86330c4a 0x1f643e484bd0f8e 0x18be312896e87a7) (w 0x130c4b385ed15c9 0x1f342c984ed0c5e 0x1f1428784df0f86 0x143e25e84bf07a6))) (q (q (w 0x143c3ea887509e5 0xccc21883d30c4a 0x143e25e84bf0aba 0x9a414184830559) (w 0x1f542df85af0be2 0x145428783fd080a 0x12fc31983330aba 0x1f643e484bd0f8e)) (q (w 0x522141c43107a6 0x143e25e87c708ba 0x17c42df85f50fa9 0x12f43e382830a1e) (w 0xa0e21883d30f92 0x3b436e829d0f11 0x1c8c14183d381ce 0xa0e2a384bd0f8e))))) (q (q (q (q (w 0x1f2414181170f49 0xe044a042838e46 0x241442788570a1f 0x303c2a388071542) (w 0xa0c32084bf0c4a 0x45c25e8bd5094e 0x190439988270f72 0x284c50545f58506)) (q (w 0x211a317c6330c4a 0x1e74076862f0b52 0x215c20285a98536 0x209c4038817120a) (w 0x16cc2fa87330a8e 0x190425f84bd0c3e 0x1e722fac4a70506 0x16fc42b85c90536))) (q (q (w 0x18be41387b90b66 0xcec0528131108d 0x5241c08b730666 0x1bc42b280e7109e) (w 0x117424189670aae 0x1ee431789ad0c36 0x151c41387ef100e 0x12fc3148733181e)) (q (w 0x2f5445f82830c82 0x129c2fa82e1097a 0x17d607382d08263 0xb7c30f85cd10b1) (w 0x190431f84a70262 0x73433041318506 0xe04207462f881e 0x1e723eec6250fb3)))) (q (q (q (w 0x189415182910e1e 0x205c41a87590c52 0x159c48c884e8e1f 0x14a4423870f181e) (w 0x22cc4d685f106ba 0x12f424884c30c26 0x201c3f78837104e 0x26b4607470f897e)) (q (w 0x16ac42b47f58fca 0x14ec44d83fd09be 0x39c4278381081e 0x120c4b386f10aca) (w 0x187c0f987f508ba 0x20dc41387330c4a 0x205c25f88070fde 0x213a3fac557097a))) (q (q (w 0x16a460785670fb2 0x17342df8857080a 0x189438787f50b66 0x12fc40388270e66) (w 0x213a2d4c4bd102e 0xde41c084911532 0x1c3e312840f072e 0xe0426f854d109d)) (q (w 0x1894207859b06f2 0x16cc2df8857080a 0xbec04d8a248b37 0x122c19d86c7024e) (w 0x303c2948375108e 0xafc4d68a230be2 0x130c26384c51166 0x166c30d861d0922)))))) (q (q (q (q (q (w 0x201c40b813d0b52 0x151c41388370fde 0x4c43998bf50e26 0x12fc25e86330c52) (w 0x190442d82830c82 0x27e204dc2830c76 0x15744fc41318666 0xbee1d483948507)) (q (w 0x16c34a86410e89 0x31c44083dd07aa 0x122e04d845308b2 0x122c2ba808d14e5) (w 0x151c5cd811b09aa 0x8f4218809b028a 0x151c5cd811b09aa 0x23604d81450862))) (q (q (w 0xab455f817906a1 0x10344d684ed0792 0x22b42e581070df6 0x1304197809b028a) (w 0x279c2a38431139e 0x151c23a808d0136 0x22f432082ce811b 0x140458646847b)) (q (w 0x1f52045c1d903b6 0x209a0ecc8570c82 0x2c843208817080a 0x303c3208b2283b7) (w 0x129c35684da855b 0x26c2a3843109aa 0x2c8445081d886a3 0x2794120839707fa)))) (q (q (q (w 0xd443c487230222 0x18943e387c90e06 0x129c2488547011a 0xd4604d843109aa) (w 0x7640ed84430f71 0x127c248808d0fc6 0x10c42538713104e 0x14a44f384e30c82)) (q (w 0x190416785470be2 0x135424f84a306a2 0xe5a1e4c4310136 0x76c413873317ea) (w 0x19041e485bf03b2 0x135424884a706a2 0x234218809b0c4a 0x44420743518a8e))) (q (q (w 0x7644dc898e8793 0x122e21883fd080a 0x2a6430f82710559 0x2d544e7463b8862) (w 0xd441f983f1047a 0x8f62a383bb0862 0x151a1a8c23b05a1 0x1ab611e864788fe)) (q (w 0x19043e687c30661 0xa6c29542cf859e 0x15ac2a38271055a 0x10c4251861f0c36) (w 0x10142708a5b080a 0x1f442718be903b2 0x11743128a070f9e 0xb3c1908431065a))))) (q (q (q (q (w 0x2343e386ad08f6 0x120c32086dd0f92 0x14ae5aa8547047a 0x2fa40ec8a2f0e65) (w 0x1bc45aa8a0709c6 0xc842958817104e 0x11ec24182cf065a 0x117404684310a8e)) (q (w 0x29211ec6ad047a 0x19043d2452b96e6 0x1904381456b8f72 0x190441346ad8e26) (w 0x190439147458f92 0x190436e47f58e66 0x2f643e348038de2 0x268451781d89017))) (q (q (w 0xccc1ea83ab0e8a 0x1fd4401880b13f2 0x1174218847512ce 0x8f426c815509aa) (w 0x151c04d857900aa 0x7621d5c431117e 0x10c43a28be9080a 0x39c271834d1016)) (q (w 0x1fd4401880b1402 0x11d423f847b059e 0x11740aa83ab0a8e 0x8f404d84d509b2) (w 0x8f61fa823c82ab 0x14a4298857509c5 0x16fc46985ab135a 0xff40ed837903b2)))) (q (q (q (w 0x2342b584b50e8e 0xb3c3a286470fea 0x124424f84a30a8e 0x10c404d862502aa) (w 0x9345fc408d847a 0x26844bc8be882ab 0x1f3c3208846847b 0x200c07387f48757)) (q (w 0x151c23a880b0906 0x202c22e8405069a 0x762409c54708ea 0x11d43128813047a) (w 0x151c23d82cf0946 0x1d141c084310c8e 0x1f143208806847b 0x276c1d54813811a))) (q (q (w 0x26840ec874512b2 0x26c320884f0aca 0x128c23a880b08ba 0x191c2a3847b059e) (w 0x20fe409823d0862 0x7643e48a2f0fe9 0x20fc3e885651342 0xb3c2518813047a)) (q (w 0x120c23d880b1006 0x11742a3864708ea 0x54426b423d8862 0xa0c40142cf894e) (w 0x151c04683cd0a52 0xa0e04d823d0872 0x18ac50189db1469 0x16fc14188b3110e))))))))) (q (q (q (q (q (q (q (q (w 0x26c44d81d911a6 0x1f342a3823d0862 0x2d041e042838f86 0x289419e8335069a) (w 0x1ad41f3847b80f2 0x1f4c3a187cb0506 0xeaa141c54707a6 0x16144ed84df0a0a)) (q (w 0x76403f83c317d2 0xbc45a0843b0fa2 0x15ac3a384b516ea 0x1244459849f06ba) (w 0x1f0c3e685470c4a 0x10e43e987430f96 0x8f416786ad0506 0x18ea1e9c09b0862))) (q (q (w 0x15ae2b984b5935a 0x12dc3e883790756 0x172c1f084bb0782 0xf4c2a384d51696) (w 0x10c411e87cd0f86 0xde431d45858136 0x15ec4d684f3081e 0x8f404686250916)) (q (w 0x273c2a384310b96 0x2d2c2c28083014a 0x4441e984d507ee 0x26c31482cf0d5a) (w 0x1f342a3823d0862 0xa8c15643d38f86 0xde42b982ab1532 0x56c4cf87d10aba)))) (q (q (q (w 0x10c408f8c1b15f2 0x10e43e98547011a 0x8f426b83d30d6a 0x12741cb455d8136) (w 0x26dc33281150cfe 0x10ec19e83c106f6 0x200c2328461144a 0x135c2ae86ad029a)) (q (w 0x10c4303809b0c4a 0x1f043a187cb047a 0x1e43e983e70506 0xe5a08ac3d30d6a) (w 0x1ab40888af90876 0x1ad408a8491094e 0x10c4312828307a6 0x7f405241158fa6))) (q (q (w 0xf0c0df85770b0e 0xde403f85530126 0x246405385fd0fa2 0xd9c08885f10c26) (w 0x1ab40ec84eb0666 0xa41ae8a8f14e6 0x22cc24f84a3094e 0x26c31486250922)) (q (w 0x1f3411e808d0862 0x1f4c3a187cb0f86 0xa0e2a381151016 0x15aa1e9c5730c75) (w 0xefc2e587d106f2 0x2be435a8b4b14c2 0xac199836306ae 0x1f34046843108a6))))) (q (q (q (q (w 0x45440587d30f86 0xa0c26a83e10a8e 0x12d2015c09b047a 0x56a1abc547047a) (w 0x172c5918b4b0556 0x15cc54c83570b9a 0x1f0c3e685470862 0x26c11e84d709aa)) (q (w 0xccc083869686af 0x2d2c35a815b15f2 0x202c3e987c30f9a 0xa0c26b84d5022a) (w 0xefe08f809b047a 0x13cc207837906ad 0xefc4e7808d0c4a 0x47c088802b07fa))) (q (q (w 0x8f414185470862 0x276c0de816e8057 0xccc3e88a7311a6 0x10c44cf8a250702) (w 0x151c08a880b0fa6 0x2344b284d507c2 0xac35681510d6a 0x26c11e828309ae)) (q (w 0x45603c83c08057 0xae3fa802b0e89 0xab208fc10708b1 0x2d042b982ab0e1e) (w 0xcec19e83350756 0xe04427811f1016 0x1e451283330782 0xa8c3fa86c717ea)))) (q (q (q (w 0x151c218847d029a 0x20dc41a87590fde 0x13541f0802b0c82 0x1d1404d823d09ae) (w 0xe044ed884e823f 0x26c3a2802b0c82 0xa0e04d8b3882df 0xa0c052807b0781)) (q (w 0x13541f0862902de 0x1904363833b0756 0x5be04d823d0056 0xde41c083d3109d) (w 0x172c24589ad081e 0xfdc5a587f517ea 0xcec1d5816f059e 0x1fbc2a384310c4a))) (q (q (w 0x13540158641106e 0x5be3a2809b047a 0x172c4e7848b0be9 0x10c41fb8b4b0fea) (w 0x26c11e84d50a8e 0x213c03d876a8507 0x1b1c167ca610786 0x1fbc314816f0506)) (q (w 0xf840158641106e 0x1d1404d823d09aa 0xb3a0b7c11f1006 0x26c26a83e10c52) (w 0xac3208745047a 0xa0e01586410d8e 0x299c13885670559 0x151c218861f0c36)))))) (q (q (q (q (q (w 0xfdc5a585cb135a 0x1fbc2a3843107f2 0x26c11e84d5106e 0xa6c0f982ac859f) (w 0x2684482816b0522 0x74c141833314e6 0x47c0b78817059e 0x19042a3808d0862)) (q (w 0x8f426b84d50056 0xe04528411f8136 0xeac26f81a882df 0x16fc4dc85ab0d16) (w 0xdec0ec8669067a 0xff40ed83ff1682 0x236c1cb80a7109e 0x189440587f517ea))) (q (q (w 0x1fb43ac85470bb6 0x22cc1ae8491106a 0xac32088370fde 0x47c25386ad0e8a) (w 0xc3c1e141db8862 0x17f41bd807f0cca 0x41c0ad8097014e 0x18941fe840312ba)) (q (w 0x124441a87ed0eb2 0x7643a2835d0946 0x8f424f8a730666 0x234014895515c6) (w 0x26c41b81db1166 0x1fd45fa85470fde 0x47c253802b0c82 0x1fd45fa83970862)))) (q (q (q (w 0x129c3a284910c4a 0x10c408f802b0c82 0x2360a287de8057 0x28aa04bcb610829) (w 0x236c34d409b8b96 0xae0158812820f 0xe9c049411f871e 0x16b4017415b8a9a)) (q (w 0x1eaa017c4bf174e 0x12fc3ff8ba70c92 0x127c30987e283b3 0x139c25e84bf1452) (w 0x14442b08b6a83b7 0x18e4406423d8c66 0xa6e14b811e8507 0x202414d87d70f1d))) (q (q (w 0xbc25e87fd174e 0x12fc39387ab18a6 0xf7c263830a8537 0x16fc16d85bd120a) (w 0xa9c150880d0e92 0x12fc403802b0c72 0xbe14d81d9005e 0x12ca0ecc491072d)) (q (w 0x238408f429b8056 0xb3e0a9830a855b 0xc3e25381531169 0x2c00881070fd5) (w 0xd5e25883c0820f 0x1b6c5c18adb0f79 0xeae0428b19052e 0x9de13b826b0b5d))))) (q (q (q (q (w 0x6c21dfc29314a5 0x23ec3808c630222 0x1eec13b83bf05b2 0x2bec31983fd080a) (w 0x1ebc25e87ad162e 0x1e0a0d8c0850f7e 0xb6447d8c6306f2 0x129213bc0850f5e)) (q (w 0xb543808c630222 0x18cc13b83bf04d6 0x1eb458b8afb0c52 0x2143df87af097a) (w 0x1eea0d8c1b1057e 0x1eb458b81b10756 0x6c604287af097a 0x23d41e180751491))) (q (q (w 0x444589837b0706 0x1ec439f870118c6 0x9de03c80850f5e 0xa4c1d5c28d14a5) (w 0x9da1dfc15300ba 0x6c4558427787ce 0xefc63187b9057e 0x2143df88e3162e)) (q (w 0x2e9413b86b28363 0x2e9c57d87bf0362 0xefc25e87ad0f72 0x6c604288e3162e) (w 0x162424982210749 0x198428c83971602 0xcd41bd838311ca 0x1d41e087b50666)))) (q (q (q (w 0x18a425d8c290786 0x1ec439f87a70c5a 0x1e41f38111010a 0xa4c23183aa80eb) (w 0x181c03a86b302b2 0x1ebc1df87010362 0x238c58b87b90f5a 0x2e9c57d8085097a)) (q (w 0x66c47f869e80eb 0x59c009800f0012 0x303c31c87fb0c0e 0x1d41c7419b9622) (w 0x4e414a86e48363 0x2f1439487090ee6 0xa543b9413997aa 0x1af439481430f8e))) (q (q (w 0x4fc39442218272 0x4e435e82210dca 0x9c1aa41398606 0x163c29b8778804f) (w 0x4e2110c21d071e 0x9410341398056 0xbc26a40258412 0x22cc24083cc84ef)) (q (w 0x5e45d7435588fa 0x6ae0d58524874b 0x1e4c3c7850f0f35 0x143c39a43ab8f3e) (w 0xefe393872b0e62 0xf3601582250ad9 0x7fc1008bb51569 0xe261ce838887a7))))))) (q (q (q (q (q (q (w 0x102c05b80b501fd 0xc2c0da8c16816b 0xfe656d87a0816f 0x134445984cf06ed) (w 0x105617c811e8817 0x209a218c3650cd5 0x1276312848b814e 0x260449c81af02cd)) (q (w 0x8c45d182090416 0x1e404186c70efe 0x1296039802b106e 0xf7426c843109b5) (w 0x1294403802f07b6 0x18d21edc073106e 0x5643638079005e 0xac1f0873307b6))) (q (q (w 0x1dfc2be880687b7 0x1b1c03b80790863 0x82252c1590e66 0xcc42b683b50906) (w 0x20dc3f783651166 0x2a4231844c8043 0x259c1b9856d079a 0x8401b83a90cd6)) (q (w 0x15d43bf80770d8e 0x1cc41b87ef0afa 0x129443b84db09b2 0x303a010c6330056) (w 0x260405681bb03e2 0x1dfc1188ba3015e 0x201c03c80830d8e 0xac25280730042)))) (q (q (q (w 0x861f083db0e66 0x52401bc3bd014d 0x11cc23f88170d42 0x2b622e84910c4a) (w 0x15b201bc625006d 0x20dc3f784a717de 0x6c056437389b2 0x27e4378401b8902)) (q (w 0x6c459856d0906 0x1ccc22e88370fde 0x2fd44138491006e 0x106c2b640378e66) (w 0x2b641b87ef08ea 0xd041ce83870cc1 0x211c42780a7072e 0x201c4fc85790aea))) (q (q (w 0x189441a87590036 0x205c413845d0922 0x1204378835d015a 0x1fbc26c88b30e66) (w 0xf8431984db106e 0x6c08887328037 0x18cc41383730e26 0xd04322401b87c2)) (q (w 0x213c3398387080e 0xfb40538397108e 0x201c1af85790aea 0x1ccc5fa803713f2) (w 0x15b41cd84830de2 0x2b440b801b095a 0x124422e8373104e 0x18cc26c84db10ee))))) (q (q (q (q (w 0x18941f087590fda 0x1bc4098875e8037 0x20dc3f7848312ce 0x6441ea403788ba) (w 0xdc2b688b306ca 0x2b44138bf5102e 0x136426d83730922 0x189441b87ef097e)) (q (w 0x209c5fa80a6806f 0x7143b641318922 0x213c34889d10a76 0xe8427386610cd2) (w 0x2b6c1ff80a710ae 0xb944138bf509be 0xcec1de8847069a 0x27e4199833d06be))) (q (q (w 0x189441a87590fda 0x116c1f08037100e 0x64642c846701ce 0xc2c13a81b5181d) (w 0x129c16e830f0c3e 0xef409842e58056 0x119c0c889f909ba 0x216401b88070c4a)) (q (w 0x6461f0856d05ca 0x58c2ee8505108d 0x215c331814903b6 0xffc202865f01d6) (w 0xef41ce869d1682 0x136c0988919072e 0x209c5fa835d0902 0x1d643f684911166)))) (q (q (q (w 0x189441b87ef106a 0xf842b682e510b2 0x22d41528c0e81d7 0x64437880eb053e) (w 0xdc403802b0ada 0xaa401540eb87c2 0xb6c1538c0e8323 0x16a42cd861d05ae)) (q (w 0x1fbc571882717ea 0xc2a1b9c02b106e 0xa84607881111f6 0x18440538379054e) (w 0x125c5fa802b0c4a 0xdcc42d8713104e 0xf8401b880701d6 0xac0a7862686e7))) (q (q (w 0xb5416c819a876b 0x1ee20cdc02b0c52 0x9fc3bf8871153e 0x189c1078229138a) (w 0x66c14b830b0f3a 0x20d43f680e7054e 0xdc403802b0c52 0x20dc1da86c710b6)) (q (w 0x3ac1b983e105ca 0xdc15486f0806f 0x136a01bc02b01d6 0x2b625e84d9015a) (w 0x2b440b80370e65 0x1e1200dc3e10036 0x7142b1403789ce 0x6fc01b884f0a76)))))) (q (q (q (q (q (w 0xc4c0238065009a 0x211c33186450d22 0x197c334833d077a 0x101c4fc89f710ae) (w 0x28342338adb07fe 0x205c1f283e301ce 0x12f4017882717ea 0x20d43ac87ed097e)) (q (w 0x26dc1f640ad8e26 0x11a43288675104e 0x20d43ac87ed06c2 0xac0ab86f110b2) (w 0x209a075c39d0036 0xe1c413419b8706 0x201c2ba81c5909e 0x434032804d0336))) (q (q (w 0x116c05686350e26 0x1b1c0ab86f110b2 0xac0a9873302b2 0xb9600d86250042) (w 0x8541088ae902d9 0x209a1b9c1fd013a 0x201c42783b58702 0x1dfc2be8577079b)) (q (w 0x1c4c41a875906e6 0x56436381570de2 0x20021b9c13702a6 0xc1b943db8596) (w 0x3fa1b9c7590fda 0x244a1ffc0cf01c2 0x1fb41ff837301c6 0x1bc438988350eb2)))) (q (q (q (w 0xe740ac86c702ae 0xdce399813702a6 0x1dfc4e5818d0a11 0x15cc2bb8857108e) (w 0xeec1de869d0052 0x209c1f683970702 0x205c32884910cea 0xd842ee846909aa)) (q (w 0x2fd41b9845d08ce 0x20d43ac87ed073a 0x116c056863507c2 0x1b1c0ab86f110b2) (w 0xac0a9873302b2 0x6c31286290042 0xcc080418d85ca 0x15d434e410181c6))) (q (q (w 0xf8c29f8373900e 0x10c21d1c6250746 0x5b432f821107ca 0x27408180d101a6) (w 0x27641a87590fda 0x78406980670241 0xf9429f865f0ac6 0x15f42bb8807109e)) (q (w 0x272033c8350fda 0x19c3bf81fd042a 0xc32286910746 0x135422e83ff0202) (w 0xf843ac87ed0262 0x116c05686350e26 0x1b1c0ab86f110b2 0xac0a9873302b2))))) (q (q (q (q (w 0x18943148021026e 0x54c58282e5031a 0x205a033c02b0036 0x15d42b2844112c2) (w 0x27641b87ef0ae6 0x211c5c985010bc9 0x1dfc2be857b100e 0x2744278c2b0a76)) (q (w 0x187c31085b30aae 0x1354183845d10b2 0x1ccc0a983e10262 0x346183802a813b) (w 0x63c075824b0f71 0x39449a827f1226 0x1c4c41a87590fda 0x18d4033809d073a))) (q (q (w 0x1bc442c845b015a 0x1ccc0ac86c702ae 0x8400d856d02a6 0x3ae31286290056) (w 0xd0c2c0802915fd 0x3d433a82b307da 0x205c32884911166 0x119c1b0846909aa)) (q (w 0xa4c4898c0f08ba 0x1d643f6828b051a 0xf8441b87ef106a 0x2b431a809d073a) (w 0x2164312802108b6 0x54c38981570de2 0x6c39981590d8e 0x1ee442380eb0f3a)))) (q (q (q (w 0x406015856d00ce 0x141c1de853906e5 0x162c08081810a12 0x1c4c41a87590fda) (w 0x18d4033809d073a 0x1bc442c845b015a 0x1ccc0ac86c702ae 0x8400d856d02a6)) (q (w 0x40642386250056 0x68431084cf08b1 0x201a081c5770ace 0x1dfc285857d077a) (w 0x40c4278c2b0a72 0xa341498181181e 0x37c073828b102e 0x19c04e80d10202))) (q (q (w 0x8422d80ad0c6a 0x1bc442c856d0c4a 0x564363815302ae 0x1e7400d802b0e66) (w 0x201a068c84701d6 0x1dfa080c57d076a 0x40642781011856 0x2bfc2b384e90b79)) (q (w 0xa341498c0f0202 0x211c075879d01a2 0x19c04e8379037e 0x8422d80ad0c6a) (w 0x1bc442c856d0c4a 0x564363815302ae 0x34600d802b0e66 0x3442b985790799)))))))) (q (q (q (q (q (w 0x116c0568635013a 0x1b1c0ab86f110b2 0x54c2b6862502b2 0xac00d87330042) (w 0x15dc34e409d80ce 0x1ee40e381cd0efe 0x2b431a8067013a 0x84312885908b6)) (q (w 0x564363873302a6 0xac00d81570de2 0x34c20f812280cf 0xe6c1af8669013b) (w 0x259c073834d13f2 0x27c426a881708ba 0x1fb430381310c86 0xf8441b87ef106a))) (q (q (w 0x55c37882f90c4a 0x1b1c03280670bb6 0x54c389810d02b2 0xac00d8733026e) (w 0xb4c0698034815b 0x1d643f681270246 0x125c41340d1906a 0x39c1cd80d101d7)) (q (w 0x135440b845d12ce 0xf8441b87ef13e2 0x196319810d00ca 0x194068c4910915) (w 0x189431980ad10b6 0x4dc03381570de2 0x1c4c08681590d8e 0xac00d873302a6)))) (q (q (q (w 0x434075849c80cb 0xac0a987130e66 0x209c2cd861a81d7 0x27c401785a9102e) (w 0x3ac42d8131015a 0x18941f0810d00ca 0x6c0a987130e66 0x27e2032c0670056)) (q (w 0x9da056c36106be 0x1fbc1cd83e312ce 0x272075c3e1106e 0x118407e834d0132) (w 0x2b4075866901a6 0x4c44f8881701ce 0xf8441a87ed0c86 0x56436382f90c4a))) (q (q (w 0x55c37881530e26 0x1ccc09b80670bb6 0x3f2075c02b0036 0x122a080c0e708c2) (w 0x54c38986250932 0x3444f841038056 0x18941f080d1902e 0x23d4413410d80ce)) (q (w 0x4c607380fd0876 0x26409186090241 0xcf432280cf0262 0x19d41f68b93021a) (w 0x1d643f686510cbe 0x1c4c0ac86c7106a 0x1940ab86f102a6 0xac3998021026e))))) (q (q (q (q (w 0x19600d80eb0206 0x3461f080ad01a1 0x34403283a10915 0x55c37887330c4a) (w 0x196033802b0036 0x199401980d30201 0x34633986770c8a 0x54c3998bf500c9)) (q (w 0x2c12032c02b0036 0x3ae015801b02a6 0x2afc294848509c5 0xff42d58297134a) (w 0x2d0c1cb85bf11a6 0x12440ab8153104e 0xac312847f0542 0x40e23f83e109aa))) (q (q (w 0x181c201831f0ca9 0x215c4138b43072e 0x189441a87ed0206 0xe742ed815305f2) (w 0xac00d80eb00ca 0xf8426a849106ba 0x72081c06708fe 0x211a086c033031e)) (q (w 0x181c0b187770352 0x215c32a86890d0a 0x101418f86510cd2 0x27e4168884f08c2) (w 0x205c1de838101ce 0x40c25e802f104e 0x20d43f6832506ba 0x176c0ab86f105f2)))) (w 0x1941ce837900ce 0x40e015801b0e66 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117014766332076160),(1,14942159955973048975366),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,87969588183121),(16,70926016847887),(18,71939572589096243238879400),(19,963883583378350223),(20,133605495595214),(21,1572993),(23,1826894),(26,1115157053278122909708803838145113534278844433),(27,73450914551757489147560074),(31,7822338328240803946633),(33,109960827576454),(34,435805674616520401644369838214),(36,569519521608697314683253227714),(41,133606435250206),(42,1071978771065200835),(46,869290946961080477),(48,133604085973038),(50,70926016847946),(51,136348099805265),(58,14966857791),(64,1572927),(66,516155),(67,47153420203760256756744208),(68,918831641232777354),(69,589330189346790657344010551467),(70,122060287795286),(72,113261375783055),(73,8781713157805590560972),(75,599232500440079157037668876488),(77,139104932954325),(78,25692735970458238487568396),(82,11677450286),(83,549489738181591066),(85,579413972580698003049355411487),(86,391857702701359129),(90,836881924189790395489180712985),(91,8412584595705812050080),(94,8117414157133615882380),(100,9150404799260976144438),(101,73450914556265487358607560),(104,252182473867042505201792126043778513027019549255540746),(109,75264044981722006857310402),(117,70926016847899),(120,125904550895649),(123,85771571175457),(128,26297272667242947357605896),(129,110509576552529),(131,579414879275305908951675691039),(134,255036806323886042834280759303),(138,360331405865246737),(140,1278107),(141,1026937277300465858),(143,12885901374),(146,136128234229114510654125435729395507666950),(149,76473745663674068514472104),(154,3948067152569081397327),(156,7896071201959505805360),(162,122060287959235),(164,48384350666774),(165,8412715203391997026449),(167,106114483200145),(170,36876480659243698424832029),(173,8781713157805590585550),(177,194621209395299),(178,873790146729820294),(179,1026919682631098536),(180,9150675058678522634447),(181,626472924476781960265416843416),(182,14905419600110310195234),(183,4243233072696968011855),(184,873797843311214726),(186,9297735542079826288702),(191,107214464712872),(200,16711360641),(202,9335151508814030282946),(205,61577953370123),(207,819750800968704134),(209,5755933623141227905055),(211,8191327264458147504329),(212,891353100192596835057327996998),(213,2271889873848535090615370587144226),(216,122608499556474),(219,139102986313901),(225,2170465435547780508135207559380998),(226,128650377256971),(231,15772401839),(233,117112015798416),(234,1062978716488294539),(235,8966180598543021383854),(236,995362593965752346),(237,76473524266718039134412994),(253,9298212923638247186507),(262,576949579732942313738684973250),(265,9297843626821280489496),(267,702611573675876402),(268,576496489585696785),(272,316946806159425017480409767953),(273,112736502093620529255030818),(274,1139539363484934301),(283,105564995961004),(285,117659959230487),(286,614088083290564102879995879590),(297,282280554095039643588122443794),(298,37178785865093753489162280),(300,1099011914909589718),(302,100067639189650),(303,133053122248883),(304,623997044361362754164160659656),(306,9187505488733436240066),(310,534854176644378894203255701640),(311,626464157735231702525732356240),(317,599232497561679930074878828586),(321,1135020364452995150),(322,4722659250933506236445),(333,1572986),(342,12885901359),(343,136352328237229),(347,549472143847866410),(348,549472143847866394),(349,481918149437243418),(350,549471593488007194),(354,119305602539624),(356,562982392705753130),(359,106115489988765),(360,47834259308566),(369,864795044384956572),(371,4722659249834464370713),(372,8929007825088446079041),(373,532543),(374,277328795044833386145847509058),(375,70374851567663),(376,66800235601394356569202717),(381,121509860958346),(384,16309051574),(390,43435205845006),(391,139101174341789),(392,14361845782),(393,194621209362531),(399,14794739153262386675778),(420,534854175943384603354314457224),(421,8781690634857973473459),(422,48384350765078),(424,7896026202248592375878),(426,9335079444070884647057),(427,70730646913550066519760910),(428,4827783005190447967763901791666370),(429,1035945575865442438),(439,569519521608692809984114229442),(440,1094503917571219657),(452,12175256457150223441930),(453,12175328519691929477130),(455,8590934078),(456,1035907085977919535),(458,113263389532298),(459,549489738181656602),(460,128656686538890),(466,1139547610627408053),(469,599233708775449789434461339674),(472,9298212976972279021594),(474,61579832451147),(479,73148646090720160426213402),(480,43985767317518),(481,43985767284750),(482,463918595677175822),(484,4501415426636164358173),(485,114912589373578),(487,8486322008206566809616),(489,8633724778930426396686),(491,75264598424583762018476232),(492,136902151077918),(493,4501271291104975888410),(495,1139544861848338609),(500,2312459644815663563120083932143647),(501,80273610948731),(503,71939609680763667063291943),(508,614073269853502094329082224662),(516,284753714274889124271362351123),(517,626467785988650769584965820552),(519,549489187821797402),(522,8187813950),(523,117661972979858),(524,133055135768722),(530,6641602578033477296143),(532,70727916245988002899394586),(533,4722875449006535221265),(534,70376462442558),(535,133605831155925),(537,8154420235271450837128),(538,1117027414004105365),(542,70730536080009972552138919),(543,463914747386011655),(545,414381199000559645),(546,8781708621766947348622),(548,8634004053787389935647),(549,1053955572972093498),(551,105563586494497),(557,16644055165),(559,8523350641186648252554),(561,1139516820207960209),(565,15436046438),(568,68916963040790872784912544),(573,16617195864489124715944568878035812369),(574,8412715217688131215505),(579,3800421136337515962385),(580,8590811195),(582,1425454),(583,70377133531198),(589,10469466139),(596,355825057190502431),(597,139101979648157),(599,4501523518525920698394),(603,463918595744325646),(604,38688873246483358190657561),(605,481935193277063182),(608,1040450275608486038),(625,15705358563),(626,85767947296801),(629,16242229475),(630,16242262243),(631,3948017612972643278877),(634,70376865177688),(636,16913006720),(646,7600923328665788735530),(647,36876480731318336772235290),(648,9150657044280012767398),(649,16241393726),(654,5312941542246589906958),(655,1007728),(656,16644006008),(657,73148498516750528387145750),(659,16376553667),(661,6419953385239518625851),(662,74962366992199753001402566),(663,136355080093864),(664,71939683485758758525157544),(665,136355079848104),(674,1466519),(679,73148720008358026915692682),(687,9298023790048297885727),(688,69823805015486530030190735),(692,562982392370028573),(694,16913465473),(695,130307833036972),(696,138554371571884),(703,8486322008207305080879),(709,1438562779418960800669590602711336997122875402),(714,1094504467595583658),(718,36876517660844078376902711),(719,36876517660835281210138679),(720,34760565381073157854027831),(721,4501415414540529909789),(722,70377133531195),(723,133604824236211),(726,136353267327054),(730,950328246959071261),(731,6604483867574364758047),(732,8590934075),(733,13724936101522781667380),(734,1139544861915488429),(740,4280162589091381600311),(743,8590680123),(745,9150688575525389566132),(746,1117027414004367540),(747,8560262142083443318919),(748,9298276039463032750258),(759,999917878022512785),(761,75264413948116581597175980),(765,16242262139),(766,2332724720236450689190755142156294),(768,69515522271830138377453582),(773,580990743364321294),(774,130307833077937),(775,1135006073687965825),(776,8633639238028250177565),(787,1135044008248443009),(789,1121530463070650568),(791,11145143210644324641226432585244332928704262127622),(792,3800421136337515831313),(801,14905550244087023403072),(804,70374851592251),(805,14315123789751604543522),(806,8929260077251287974002),(807,414381199000559647),(808,14499591248083033849922),(809,963869287847886934),(810,14757976291497346990144),(811,9150233649832362909775),(812,579410346393877243642778345498),(813,75264044986221757187235997),(814,1053955572972396669),(816,2028466291749516060052333485178886),(817,3187043),(818,14647165200672710262850),(819,3252563),(820,14942313105852063088706),(822,3187019),(824,3318091),(828,3318097),(829,5755933622590868111391),(832,1035908187906162790),(833,1089970077414260850),(835,38689795484595755224915985),(838,7084252335328522100768),(839,896275155826376783),(841,307042983687456028022492430370),(842,80273610948720),(844,20605407258874308076646580062158987298),(846,136355146375274),(848,16644055130),(849,16644055070),(853,136354877939814),(855,1094503917571096746),(859,360331405596942367),(861,927820693310414895),(864,810742502202146832),(873,626472621396655216634381992088),(874,68727664943166),(893,1040450275608510671),(894,9150674998747621892158),(909,4612167936026263920666),(910,563012083009585200),(925,1026919683100868776),(926,819754099772031030),(928,8929287092249566265450),(931,414381198463688735),(932,927840490828922958),(933,122058744193152),(934,16980418748),(936,4503209972195252562230927338700945),(938,16616688739867687978143596720387612686),(939,8929282592500579123370),(941,396364600662482975),(945,4243165518152532975642),(946,626464155336925249224145371161),(947,589329584920666168212230365198),(948,1026942224498704541),(951,1058467970437398582),(952,1094503917571219669),(953,14362787926),(954,68916889222287180860432529),(955,9298253517067185127626),(956,508932599234945041),(957,8781704117616959930506),(958,1139544860908757149),(968,508950193299922958),(972,4685796234742117406129729399308310),(1003,517961789863288863),(1004,4501487489178541875226),(1006,4759741906210475597850),(1009,1099011914909532372),(1010,139104932823221),(1021,124806650757288),(1024,549472143847800858),(1032,1071985917487882413),(1077,1135035757279698987),(1078,8781650092016033931406),(1079,563016481593065532),(1080,2287612463763440263185),(1081,3800470679781707800623),(1082,1094503917638443206),(1085,569519521424225367597751271618),(1087,74962182506742967994745030),(1092,62126769430560),(1094,1917051),(1097,481917598943272974),(1101,517963990832963606),(1102,12215279762),(1103,1040428282691272873),(1109,2064507),(1110,9335079440773222514848),(1111,1040449725382910154),(1112,1121531012289626272),(1113,1139536064882999490),(1114,1139531664957218976),(1115,517946946456313882),(1117,14430101679),(1119,16980418780),(1121,1139516820342284448),(1123,8818516562964272242848),(1124,1139547611231699122),(1125,66528037625944),(1126,1949903),(1129,1139547611231748312),(1130,4722911480553876881456),(1131,138548666703896),(1133,3948017612972643049501),(1134,106113609998385),(1137,1425471),(1139,1089997560506671187),(1140,1089956879381569597),(1142,130857387450534),(1145,64685131804301781553561614),(1146,562999986703556637),(1147,16309330130),(1148,4464630029828476887065),(1149,1071985917487980717),(1150,562999985160208413),(1152,136351657074840),(1153,576527280542244889),(1154,1139547611231649980),(1156,1035927975893524519),(1158,58337607492787600865181710),(1161,16617134987543404260205553924482146314),(1162,2028404384168011861222355525255174),(1163,279253416017125401),(1164,481935743771074586),(1165,725149913113411644),(1166,91813382119446),(1168,1117021362126258219),(1169,463904850170994710),(1171,1135035762783518832),(1172,1103448986633388082),(1173,4722659250934244442141),(1174,139102985822269),(1175,4169243409676597600270),(1176,1117027414004408500),(1177,463901001410535438),(1178,30239925461017),(1179,517948045967941654),(1180,1071960626908471438),(1181,932341341543014539),(1182,1139544859902181549),(1183,8781713157805590298796),(1185,549708248079339409426588246156),(1186,105562780344367),(1194,1089993170044461257),(1197,576527280542457959),(1200,1026940026482163906),(1201,864795044385005724),(1203,1121521666105114818),(1205,589330792407513660247492878400),(1206,1089989871509561545),(1213,7896161342680993431751),(1215,486447590205251631),(1216,106115020226720),(1217,869294245563072656),(1219,2028404386284037923462673126735878),(1220,4464621031976145002543),(1221,74960522106096258303393944),(1222,9298280542513307254996),(1223,1139544312092729548),(1224,122060287877280),(1226,4169243409676329164814),(1231,508950193568473105),(1232,1139547611231781084),(1233,4722929492202801815581),(1235,133605831188693),(1236,4722659249284238778385),(1238,136905573990569),(1239,6715398548333900587023),(1241,999920077314203793),(1243,2028466290842674116885172300431366),(1245,4501275802401184669725),(1246,1121518367436062870),(1249,544971293200973856),(1250,30239925461014),(1253,2332724719933924086383570313297926),(1254,1026940025743884441),(1255,1139547610359202005),(1260,508963937799643153),(1261,15772475614),(1262,133605831123122),(1266,47832447205407),(1267,15772401871),(1268,1049395344603537487),(1272,136903963369680),(1274,1695919),(1275,463919145969901590),(1276,396364600662286361),(1277,134702389682322),(1278,9335079435824547766425),(1282,468430992672743503),(1286,544983389170819097),(1290,4722875449008145948689),(1291,1094498968359321746),(1292,8928634007625864036374),(1293,1121529913046130869),(1294,544999334170386520),(1297,16980476085),(1298,360331405596811281),(1299,4464621029227030569039),(1300,73450951463264434129584322),(1302,139104530301141),(1303,4243161012903637934105),(1304,71939720343210412343918790),(1308,71939498851661743459262606),(1310,71939609680754869359984774),(1311,4169446078257234698257),(1312,2089335797133173826439968242941962),(1313,8375384821547146109007),(1314,122059549286545),(1315,869295345477451806),(1321,98967590600762),(1323,71938244396500788295458962),(1327,38690090731592223021064217),(1329,1925327),(1330,97318457409680),(1332,71032620078056829302931594),(1333,626472622208501129054197973186),(1334,130857656164558),(1335,8781708649256549990538),(1337,8929224049554385174726),(1339,9664684048),(1340,623996742166823858302160109778),(1341,15973687457),(1342,1094504467595583690),(1346,1103448436743397464),(1349,1116991675178483832),(1354,71939609680763667063554182),(1356,9335124487215729164461),(1357,130302598029450),(1358,1090000867967975594),(1359,247607957310063223079140941863),(1360,1139539913106366621),(1361,136903627743435),(1362,76472675473257231524511897),(1363,1089989871509602502),(1365,139104597278893),(1370,79168729915439),(1371,2914864813214439620625),(1372,1026919682631073959),(1374,8929151952371149840465),(1379,1121529913046376658),(1380,103916064104594),(1384,106994436554917855330123818),(1385,15973671119),(1386,9298230999068712509610),(1389,4464630029828476837910),(1391,4243165518152532975645),(1392,9335174022963406774466),(1393,76473745596116777448259744),(1397,1139544311153000629),(1398,626472923923388645804818841760),(1400,16616688715103144019930474951534026758),(1401,134156727894198),(1402,1139547611231699126),(1403,1071985919098724522),(1405,516126),(1406,113259361722383),(1407,9335169527061300125869),(1409,3210012722242284470297),(1410,10469900315),(1413,1058470170803429546),(1414,98967590600734),(1416,98967590600794),(1418,71939498793112749145948328),(1419,1491007),(1422,16309330134),(1423,79168125919262),(1425,864790096045736000),(1427,1035941169831927838),(1428,133606165790750),(1429,8966189605742276296870),(1430,8486466149785069477952),(1431,130857588613289),(1433,1139544861848338604),(1434,130307833036971),(1435,1139539913509036205),(1436,15503966383),(1437,34063495850846229854962235555256082442),(1438,9298158931028374454428),(1439,1139547611231781052),(1440,2028466291749516073564784185065478),(1441,138553297805468),(1442,1135029165378240668),(1443,122609775304850),(1444,67103352950441142543122578),(1445,1026937277300359313),(1446,1071953480082710663),(1447,4612194984014454841361),(1448,121509457649694),(1449,589330189383476958465745035430),(1450,1892559),(1451,9335115476166841483452),(1453,4243142984209598439449),(1455,4243192539750297198647),(1457,136904432951468),(1458,136904432869548),(1459,614090199095229372318837227688),(1460,10201063448),(1462,1053941280395296874),(1464,85765866643483),(1466,3948017612972643278879),(1467,8929151952371149299727),(1468,963853886832238615),(1469,1053942371987087403),(1470,71939720136026685193904263),(1471,85768014356507),(1475,2914851302415557541919),(1476,1094503917571096749),(1480,73144218426251469790765073),(1481,355825057190371342),(1482,1597595),(1483,47832447107103),(1485,16711983320),(1487,576527827814826015),(1494,626471715551038917278556504230),(1498,8633724777281293246507),(1499,576496490391011357),(1501,118761148645521),(1502,564567761267056822700561637521),(1505,1094498968627724434),(1507,9335079443522135802001),(1508,3984978655114472939567),(1509,4612235490020875804698),(1510,8412692693643553161369),(1511,83568722632727),(1513,120960239009881),(1514,14362869846),(1515,105565801250972),(1518,8560262142083443261511),(1519,864786796167815192),(1520,4501523500931586908202),(1523,247725470450499606),(1528,1099011914909270196),(1530,85769423413275),(1535,963870381855465495),(1541,63225878470678),(1542,810742502202245148),(1543,98967590600816),(1544,1007646),(1545,12885909568),(1546,74962366992199753001443526),(1547,1026919682966642856),(1548,70728875710867016419557407),(1549,4169446095851568226321),(1551,1139535513248047272),(1552,15704481822),(1553,9335169500120178032760),(1554,1139544861848379573),(1555,8966144558197707735208),(1556,4169428079254035374094),(1557,128650377027627),(1559,32341680449420455472889867),(1560,113253590360079),(1562,576527827814703135),(1564,1139544312092524725),(1565,1982587),(1566,10201554968),(1567,12214820918),(1568,9150454355904878149752),(1572,3800425643785433899033),(1574,1067478468093370536),(1577,13825433678),(1579,4169446078257234583566),(1580,1117010365533331514),(1581,1067450430144184464),(1582,31887917817883),(1588,68916963009263475698696345),(1589,1035877398157582407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2370751 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a40b185350cb9 0x19a432a86890d0a 0x27e4230831f0ca2 0xac17c88350fda) (w 0x11d402441318e66 0x205c0c6c4bd13e2 0x176c3f785930262 0x13840d44131908e)) (q (w 0x1014328838b0d12 0x39c4fc82d108c2 0x4c442b818d102e 0x1fb41dd83e5077a) (w 0x54c1f087ef106a 0x55c37881590d8e 0x1941ce80670bb6 0x40c015801b0e66))) (q (q (w 0x101c47a4103908e 0xfb433c80d10c86 0x34601582f9015a 0x27420e809901f9) (w 0xd84489409d81a6 0x115406f809d05da 0x11d4248839707fa 0xe24068881713e2)) (q (w 0x1d643f68103005e 0x1b1c31283e1106a 0x1bc40a9871302b2 0xe7403385db02ae) (w 0x1ccc09b80eb00ca 0x205a04ec02b0036 0xf940568807115e 0x34440b40fd87c2)))) (q (q (q (w 0x1fb44038389115e 0x1b1c1f088350eb2 0x1bc40a9871302b2 0xde403385db02ae) (w 0x1ccc09b8065073a 0x34604e802b0036 0x215c2b984e707dd 0x184400c8033003a)) (q (w 0x20d43ac8661080a 0x205c07383bb0e26 0xc7c32a88270e66 0x39c4fc82d108c2) (w 0xbe441a87ed102e 0x244a00cc7330056 0x38c18f867d08da 0xe5c42b85fd0806))) (q (q (w 0x27c424888270052 0xeec1de80190872 0x1fb404e80fd01a2 0x18941f088350eb2) (w 0x54c38981590d8e 0x19c2ed81570de2 0x3ac032839d06f2 0xac00d87330042)) (q (w 0x12f44ed865c8033 0x48c04c8101102e 0xfb406984990776 0x20d43f680fd0cca) (w 0x54c38981590d8e 0xe741bc81570de2 0x1ccc09b80eb00ca 0x19b4339866f0036))))) (q (q (q (q (w 0x19c2ed86710c86 0x63200ec02b05f2 0x40440b89f11686 0x34c24c81230132) (w 0x1fb41dd83e50cca 0x1c4c1f087ef106a 0x2d41cb40218c0e 0x12441308593104e)) (q (w 0x2b440b89f108ea 0xfb41ae831d06c2 0x19cc303801d0042 0x19c433686670c86) (w 0x18941f088370cde 0x54c0ac86c705f2 0x19c2ed81570de2 0x4dc0758065073a))) (q (q (w 0x6e015801b0e66 0x201c01789e70389 0x66c032801b0032 0x6600d801900ca) (w 0x28c00f81090081 0xddc28a83dd035e 0x11fc294834509b6 0x45200dc579097e)) (q (w 0x4f4495401d8702 0x3d434a401f85d6 0x13943e4402181e6 0x1cd43ad879e8067) (w 0x1c2c3a387008083 0xcc34640658df2 0xaba04cc0810f5e 0x276085823701de)))) (q (q (q (w 0x27942f185970699 0xb42051c46701ca 0x18e442b40ad81da 0x34617a8afa816b) (w 0x2bc058804f00e1 0x38e06f845881a7 0xc2a075c1410ec9 0x127c2688b4b14ca)) (q (w 0x3ce02d83ca81df 0x1a1a07ac51b104d 0x143207ec6410286 0x30ec14d41018102) (w 0x1b344cf880c8207 0x2bb4456410990b6 0x46c13289ce822b 0x4c61d387568247))) (q (q (w 0x1f520c6cc3b0559 0x4520cdc85705d2 0x1a40224115897e 0x2b4c0144069800a) (w 0x22341c741a18c66 0x7161498c408353 0xe3a0f0c2931845 0x27d43d5421181a2)) (q (w 0xe3c11bc08511c6 0x9962df83de84c3 0x9de607863d1515 0x564149828d08c6) (w 0x1d2c14b82af8ada 0xa0e14188068567 0xb4e05289210ef1 0x46c228840b09a9)))))) (q (q (q (q (q (w 0x16c440b845d0062 0x283407f80fb13ba 0x2e4059852f09c6 0x164c31a82530af2) (w 0x216441a89e704f2 0x20dc3f789fd0de2 0x1aaa05cc0df0482 0x840b480471482)) (q (w 0x14f2010c7ed106a 0x166401a8541073e 0x205c2338a0d0802 0x215c27682510042) (w 0x60414580df0172 0xaf410082630482 0x2c140fe82151002 0x1a7431281530e26))) (q (q (w 0x1fb441a87b90eb2 0x1dc4f38c2b10b2 0x1fbc4fe86f1027e 0x1dc48688370ada) (w 0x1b1c61581dd05b6 0xa3405289e7181e 0xb4c36540218ada 0x27d44f380210c7a)) (q (w 0x1d2c11b85ad0d46 0x8614b82930566 0x217a01ac5cd1849 0x2e444284047816a) (w 0x860178020816b 0x10aa05cc8f91039 0x13ec62640fb8c4a 0x1e9430187d0827f)))) (q (q (q (w 0x16ec11181aa82d3 0x3fc0ef82670846 0x30e207fc2ff0606 0x4ec35a41ab85ae) (w 0x3de07b87030e46 0x96200dc3f30035 0xabc015413b8342 0x856195898e8343)) (q (w 0x652111c6270055 0x5cc0344195865a 0x8de0a2887a80d3 0x83202ac05506b1) (w 0x1d345ab420d828a 0x7f617b81fc84a7 0x9fa12cc32707ad 0xc9c1b7426385ea))) (q (q (w 0xa2e17b887084cf 0x41a157c4bd08e1 0x43c1ed4107802a 0xb4e31e88d48567) (w 0xeaa024c1450091 0xf9c07d41459876 0xb96278858a81f7 0x15b2174c63f071d)) (q (w 0xc840ca42238446 0x9661978258832b 0x122133c32304cd 0x9542f14049897a) (w 0x2212ac625069a 0x2b2175c2a5053e 0x60413140ad8676 0xbd60a984d685db))))) (q (q (q (q (w 0x1b1a17bc65700cd 0xe3a17cc6cb0c7a 0x291c57d85671842 0xb6c523431d851a) (w 0x131c146831d0c42 0x1ce218ec6a30002 0x1a8c18e8afb091e 0x6c4000431d8e56)) (q (w 0x2e437b431f9156 0x101432740b990c2 0x292191c7bd0643 0xcb60398083088a) (w 0xd6624a84930cd1 0x11ea18fc56d063d 0x20d43ac846701ce 0x39e31e82f90de2))) (q (q (w 0xc740ac81570042 0x56417b802086bf 0x209c1afc35f06c3 0x186a1b7c63d102e) (w 0x13f427d883b0052 0x19c25d884e86e7 0x18f4413802100cf 0x5b40e082b28713)) (q (w 0x2ec2838247030a 0x26dc34280cf02c6 0xff41cb849306b2 0x1894071845305ca) (w 0x26da071c38306f6 0xae409084930166 0x188403182bf024e 0x134c4b085650772)))) (q (q (q (w 0xcdc19f87b901c6 0x289401483790666 0x20d43ac88570782 0x1bc43f787130fda) (w 0x1aac05282f917ea 0x14d41b089db039e 0x12f441383730712 0x4dc01083bb06de)) (q (w 0xc740ac815302ae 0x18f43148625063e 0x2ec12887b880c7 0x124c4db80e1019e) (w 0x10fc19b89cb0bfa 0x205c25e89db0d56 0x1d641af83c1144a 0x2fd43788713106a))) (q (q (w 0x55c01086a105f2 0x18f418e815902a6 0x203a031c36100c6 0x2ce1ab83c318d6) (w 0x18f403180670d41 0x78418f40638042 0x18c440d406780c6 0x2e2431086ab0052)) (q (w 0xa341498a8b0ace 0x267c1bc82f70776 0x8442c8c1b0d3a 0xc740ac86cb1056) (w 0x19e033831f00c6 0x1a740338aff0389 0xc7c01088591836 0x18c41581590d96))))))) (q (q (q (q (q (q (w 0xc1c3104063863a 0x18c000831f098e 0x12f41498c2680cf 0x18c00084c7117e) (w 0x19e18f80670ace 0x40338c3b0361 0x2baa033c28d00c6 0x22340d840bb85ae)) (q (w 0x18c0008067019f 0x19e53b838e80c7 0x18c03c800100ea 0xbe40ac831d0042) (w 0x56418e806300f2 0x230c13b40638042 0x1ec14680a50526 0x18a40d082f90ada))) (q (q (w 0x2c32070c0630042 0xa4c14686c100f2 0x24e418540e38042 0x29407181218452) (w 0x18c01083bb15fa 0x403a863300e6 0x119c46540e381c2 0x194c0cc86eb105e)) (q (w 0x2c5414a81c5181e 0x8c409089810416 0x425e863300e6 0x18c071829301c2) (w 0xeec1778c3081c7 0x38c05280830e56 0x384000802100ea 0x38e107889281c3)))) (q (q (q (w 0x4865348a6d001d 0x181c455845b0361 0x217c14a80b8824f 0x12f4093882d0e72) (w 0x48631981208173 0x1244221413795fe 0x205445a8163880a 0x214441287b70e22)) (q (w 0x2e4146813716da 0x12f401080630776 0x17541ef41858526 0x22d416d849f0616) (w 0x194c5b8850e8333 0x1a0c5868a531622 0x18c01080b90332 0xa3429a84bd1876))) (q (q (w 0x1c4a05cc293030a 0x1a720c2c7170c7a 0xbe435182f7003a 0x7860d081c58d42) (w 0x18c1498463184d 0x33a118c4bd163a 0x1aaa067c02103c2 0x155c2c7858d0a06)) (q (w 0x6fc2a886af03fe 0x267c51281fd06f2 0x31720f0c21d07ce 0xa54073424796e2) (w 0x1ee4302838f05ee 0x78442c8827102e 0x2e403a84bd01c2 0x39e0108633019e))))) (q (q (q (q (w 0x2c7c1f382d30e5d 0x39c39b87331652 0x33c29a80b90042 0x33c17c8066819f) (w 0x6840d840cf80ea 0x22ac146823081cf 0x33e05c80cf01ce 0x39e61d82311155)) (q (w 0x5d62b688ab02e9 0x5d44618b1d184d 0x29414980b9051a 0x12f40318021019e) (w 0x10d205cc12700ea 0x187c13781b5184e 0x129c187830b0e9a 0x840ba84bd05ba))) (q (q (w 0xa34093807500c6 0x39c1c740b98172 0x1d414680b90342 0x1ee431e87bc8173) (w 0x39e25b881a819f 0x49e35584b7102d 0xa4093863d01cd 0x276c57f86ab0c42)) (q (w 0x316c10788930d3a 0xb6c461830b091a 0xa34067829304ee 0x40d0856d05ee) (w 0xeec03180e10172 0x1c4a000c2970042 0x2c5a010c7190c72 0x24a031c0810002)))) (q (q (q (w 0x3943c940b98ae2 0x14409940e18dce 0xee2028c11d0232 0x45c3ec40e78732) (w 0xde0e880368233 0x49e41385cf0f71 0x98a02bc0570239 0x34047411d81ca)) (q (w 0x7ec4164175800e 0x6c62e7882a8343 0x7ee3dc8649104d 0x1bc2118cc13071d) (w 0x18c1c74251926a 0x1eaa149c8ab051b 0x7cc4d042958b9e 0x223414d4297920a))) (q (q (w 0xa5614a87fe8567 0x204169c02b0461 0x1e6c1f4878685cb 0xbbe3c7871f0f26) (w 0x18cc271843d16a5 0x1df218ec22d02e6 0x144096431f8b8e 0x153409f855480a3)) (q (w 0x15341d48092827f 0xcde26d863309ba 0xcfe5ea80010ee5 0xd5e41086050f65) (w 0x22ca1acc2a714a5 0x30ec2df852706ae 0x314c502833e86bf 0x150c2a485310052)))))) (q (q (q (q (q (w 0x14641488af509be 0x22341af852908d6 0x234c4d6812b1876 0xa8c155812a8523) (w 0xca414842ab8652 0x22342b385bf06be 0x27da148cc3b167e 0xf5461f8c5301d2)) (q (w 0x1f8c2a1854916ca 0xdac1b28479067e 0xaac61e829108ba 0x22344ed856708d6) (w 0xc9c61d85bf167e 0x11fc1af429186be 0x304c48d8ae28557 0x26b41b6812b05b6))) (q (q (w 0x189451182ab11a6 0x30ec2df85270c5a 0x186415f835f0652 0x234a148c8ab0522) (w 0x12fc2618c5313d2 0xcfc44684e708d6 0x16fc09d84df097a 0x4ee4558c3b0522)) (q (w 0xa462e18a1b15e5 0x15944b342ab827e 0x26842df8527135a 0x22fc14b87e50256) (w 0x223461d88ab0276 0xd7e138812a8277 0xe3a1b0c13b0a41 0x12fc073436f95f6)))) (q (q (q (w 0x39e1fb8a4500d6 0xabc4b083f51779 0x93447e42af948a 0x18e45a8836e86e7) (w 0x1c9445987390e66 0x2dfc3b1437b8e5a 0xe2e22187208713 0x2921ccc4bb1651)) (q (w 0x1a8c1b7439d93ea 0xa457f8198873f 0x22c4311419982f2 0x1a8c03b82f88743) (w 0xe9e2f5861c8747 0xeae3ef84bd0119 0xe9e0f581ef074d 0x2062156c2330559))) (q (q (w 0x30ec05343bd954e 0xf0e41487150226 0xf2e1bc83810e81 0x2cdc015848910a1) (w 0x2a7405a43cd8452 0xab41e186c906f2 0x78c10783cd0f02 0x6dc2538c3b0922)) (q (w 0x7ac0f78b3f09d6 0x7ac0f78b3f0f76 0x1eec08980a6816b 0x2d400d88090796) (w 0x1fcc41487151166 0x129c24881e302f6 0x7bc59f81b71876 0x2d6c373401b83d6))))) (q (q (q (q (w 0x2d656f80850f26 0x78e38585c90dfd 0x78a156cadf0fc1 0xaa42f885b3016a) (w 0xe9c0db84a70922 0x1f5c39540b58002 0xe261c481e38f26 0xbf205ac0b50035)) (q (w 0xbc41618085041e 0x1bfa042c1b70056 0x129c042870b0b3e 0x18742d981b71876) (w 0x2160f581ef167e 0x1c2c202864f0df1 0xb0e0db84a70922 0x1b9c3e48147176d))) (q (q (w 0x21414e82c302c6 0x6dc00d80b50056 0xe5c0888720810b 0x1c042028c3b0922) (w 0x6dc25381ef167e 0x6c04287af03d6 0x409c87c68037 0x1dcc00080810ee6)) (q (w 0x40a00dc20f0036 0x22cc1b184db0612 0x10e425e83ab14e6 0x7bc0bd8b3f0036) (w 0x6e0db849f03d6 0x2f72042c1571169 0x27c3c885190062 0xc611383e713b2)))) (q (q (q (w 0x42a04fc4a70131 0x30441c740b584e6 0x51e040802b0273 0x29a0b1c01f0891) (w 0x10a20b4c96b02d2 0x58e015816902c6 0x6de0888b7f0e01 0x79c017855102c6)) (q (w 0x13c17d80711536 0x129c24884bf0c66 0x1514136404f8946 0x10142d7871480e3) (w 0x15441cb861307fa 0x1d1c1bc83810e22 0x58e30284910c66 0x1c006822b0129))) (q (q (w 0x79e05a8349181a 0x3034408837900c9 0x1c04101816280cb 0xa3c13480f9013a) (w 0x246438880650546 0x1c1c0f381050046 0x6d424886330e12 0x16bc2894065836e)) (q (w 0x9d401180f9018e 0x12f405a828f04d2 0x20401584c3098e 0x2d602d82fa813b) (w 0x7bc05a881102d1 0x305c14287c51646 0x6d40db8065013a 0x18cc02780b1041e)))))))) (q (q (q (q (q (q (q (w 0x129c24884bd097e 0x130c26384c5093e 0x51c04f80810056 0xa3c07c409d8652) (w 0x14006800f0692 0x2bc0da81ed0112 0x129c25e809d0152 0x131c26284a3093e)) (q (w 0x1f0a04ec3290986 0x12fc4598065050a 0x131c24f84a7097a 0x27c040802b0986) (w 0x196107809d028e 0x19438682850f99 0x20401584a7041e 0x13c0584065828e))) (q (q (w 0x27c26384c500ca 0x10b441d404f828e 0x22400888b3163a 0x27402780a9015e) (w 0x131425184a7097a 0x27c040802b098e 0x5dc0bd823e809f 0x5c4d487a880cb)) (q (w 0x2c00880150f86 0xa1200bc20f0056 0x226040820f0056 0x28943ea81db1659) (w 0x1f4c1f380ab085a 0x12f401780890d6a 0x13c25380170056 0x5e2488081013e)))) (q (q (q (w 0x22cc03c80310e25 0x1c1438387030d4e 0x3dc26184bf002e 0x13140278065094e) (w 0xac4d48720802f 0x5c35487230df2 0x5e02784a7041e 0x1be4391892b0e41)) (q (w 0x3dc032c0810056 0xaca044c4a7009e 0x8240d78ab903a2 0x1d3413986330416) (w 0x6fc2a880aa813b 0xbc4a281010606 0x20401584910c66 0x2ae25f84a701ee))) (q (q (w 0x2ac30985af0319 0x824171809c8157 0x3417d80ab014a 0x18cc13980dd0182) (w 0x20424f84a7097e 0x2edc3c3409d813e 0xa1c5cb86ff0f12 0x21a055c02b0302)) (q (w 0x304c61a40878432 0x82c05280870f8a 0x1c404e810b0156 0x12f425f8633067e) (w 0xac26184c7093e 0x129c02780f70102 0x6a200bc089002e 0xac14782990242))))) (q (q (q (q (w 0xc0c0b440718102 0x2044017844b16fe 0x1c410381ef041e 0x3e40478059050e) (w 0x5d405a83490046 0x13c07b80170122 0x124425e84bf0c66 0x130c263849f094e)) (q (w 0x5e04f80810056 0x1acc03c80310f71 0x1f0c3e688b28047 0x1c3438288b28063) (w 0x4fc083404f894e 0x1c65db804e80b3 0x21e3d987a91165 0x13c043813d00e1))) (q (q (w 0xc6015837b0062 0x204038c02b0c91 0x1eac01187a48113 0xf407b80650112) (w 0x131425384bf0062 0x5e00b809f0986 0x5ec58e842d0d05 0x7ea011c4bd02fa)) (q (w 0x230c03c80a503c2 0x18cc0908137005e 0xa9414f8075097e 0xc600b82a9098e) (w 0x1d4017888d173d 0x3e41a44089802e 0x246000801305d6 0x19a018c0310111)))) (q (q (q (w 0x1b0a044c09108c6 0x67c28a82630316 0x1b0407688c3014a 0xf401c83690d62) (w 0x18cc018808906ea 0x1d4261849f094e 0x12f40008773053e 0x22cc2638017054a)) (q (w 0xe623182f88063 0x4843a486591621 0xde4408869c807b 0x1a8418580a71232) (w 0x64401e82db005e 0x12fc31980310c4a 0x5c152829f0922 0x6dc3d74031898e))) (q (q (w 0x9dc011403d96e2 0xc40bd88211736 0x130c25382a5007a 0x8e00b829f00ea) (w 0x1f843ed82a500b1 0x18cc011831b062e 0xa7c2538491097e 0xe642e94023802e)) (q (w 0x7bc25b861d0e5e 0xaa41858afd07ce 0xb6c05286a90e66 0xa9458688c308c6) (w 0x1dcc011872b0e4e 0x5c0008075053e 0x5e26384bd097e 0xb6c185801b1315)))))) (q (q (q (q (q (w 0xe3a011c00102f2 0x2c341538c110d46 0x16bc1fe838a8063 0x9d439b84671432) (w 0x1b4401882a104d2 0x1dcc248872b0df2 0x2d02018c0010476 0x1d6c19e80a7066a)) (q (w 0x1d743cf86f308ce 0x76420288091072 0xc400087730922 0x130c00b80750046) (w 0x12fc25e84a7098e 0x12bc42e40599876 0x1dcc2488c3b00b2 0xc40db82a10002))) (q (q (w 0x130c00b80750046 0x22625384c7097a 0x181461e8c590971 0x16bc1fe81d90c4a) (w 0xc43b981b70112 0x130c00b80750046 0xa8413a8269094e 0x22600084bd098e)) (q (w 0x1dcc2d783fd1419 0x1a8405140918002 0x20ac37380911052 0x9a413a80890f26) (w 0xc400087730542 0x130c00b80750046 0x22625e84a7098e 0x279441482410121)))) (q (q (q (w 0x20ac30b87af03c6 0x2c4437382a71316 0x27600087730f26 0x90410b89e50f0d) (w 0x24600087730122 0xfe11a803f01a5 0x30f4378863d173d 0xcf43c840918122)) (q (w 0x1bd442c8079024a 0xc443b0883d0e2e 0xbc01f80910d96 0xafc30b8527036e) (w 0x309c0d282a71316 0x8ec3b98491163a 0xc4044809d0002 0x5c03a8023098a))) (q (q (w 0x127c25184c70986 0x217201fc4bd094e 0xa9c0db80590646 0x27400087730922) (w 0x1d401180310112 0x129c26384c3002e 0x294a02cc03f097a 0xfc02c86830642)) (q (w 0x8c0188089013a 0x12f400080750ee6 0x130c26384a70922 0x30ec14d8023802e) (w 0x5c22780648063 0x22ca01fc4a70046 0x8c15940598a52 0x251417e8b2c80eb))))) (q (q (q (q (w 0x1a419680a51726 0xbec02d802f03aa 0xafc47d896306f2 0x8c040802b0c66) (w 0x139c253803f002e 0x2c746138567066e 0x131c26184c5097a 0x1a603a8031097e)) (q (w 0xa6c1b089031879 0x159c034861d0b66 0x5c011802b00ea 0xcfc0188b1d184e) (w 0x16fc4d64069897a 0x11ac2338c488113 0x2461c78361187a 0x65c476409d867e))) (q (q (w 0x1a4018863303b6 0x12f419f809100ea 0x5c01180810056 0x95203ac02f007e) (w 0xc0c4f28467043e 0x30fc1b08c3d0b9e 0x49c1c780991826 0x129c22780810056)) (q (w 0x8ec3b981a5007e 0x12f403a8023002e 0x1d4c07f403f80d2 0x179c19d8b2d066a) (w 0x119c27a89030292 0x30e401f40698056 0x30f203ac03f04e2 0x8ec1c7836100d2)))) (q (q (q (w 0x113c040802b0c0e 0x297c61e4069867e 0xff4032829b06c2 0x20401582570b5e) (w 0x1962e3833f089e 0xac03280690529 0x149c03a81db0b26 0x129c25e84bf0b8e)) (q (w 0xc401f8023002e 0x1c5c00f87bc802f 0x187c48285b31206 0x5c17f82bf11d2) (w 0x113c25e833f0056 0x164c289401f80c6 0x18c015801f0047 0x7e01580630462))) (q (q (w 0x7c018cc3d0535 0xde41e2846a803f 0x7cc1968a990b2a 0xe3c5eb81e503d6) (w 0x12f419f80170c66 0xbc081802b00c6 0x4f43e1403f8566 0x1a65a5877480cb)) (q (w 0x29da032c0650e09 0xb4c1c7851f01f6 0xbc015806300d2 0x5c45f85c50aae) (w 0x1d42b281a880eb 0x1ea203ac02b00c6 0x18c03a87e10c92 0x187c310801f0056))))))) (q (q (q (q (q (q (w 0x51c0818017007e 0x304425f83be803f 0x48201fc4bd067e 0x1d614f8085054a) (w 0x1e62048c017097e 0x403180910476 0x93425e833f080a 0x24426f8b5e8123)) (q (w 0x12f419f872b007e 0x438f87210e6a 0x1cac2028350807f 0x5c03a84bd067e) (w 0xfc59387350002 0x7c395872116fe 0xefc25f84bd067e 0x304425e833f097e))) (q (q (w 0xfe395872116fe 0x22d409082a7073d 0x12fc00b8c110996 0x1cdc542819480eb) (w 0x137422e8483139a 0x1cbc00b88bf02ae 0x246392873300a6 0x22d435182a70241)) (q (w 0x12fc00b84c9071e 0xe7a04cc0631822 0x24404c84dd02d6 0x3044000801700ea) (w 0x2c3418e852a80eb 0x186c5558bf10aae 0x2ec390800100c6 0x30441cf40918e62)))) (q (q (q (w 0x27e3198b2e8133 0x262051c0851201 0x1cc41c080910b7e 0x1c9c01f80bb00ea) (w 0x7c00b84bf0e56 0x5c00080a2807f 0x33c5e4869c80eb 0xe3c05280918d42)) (q (w 0x1ada04cc88d013e 0x82c052809d05ee 0xddc199835b0bae 0x2642b28bad0662) (w 0x6ec0d781bd005e 0xc2c26581590992 0x18c25f8633054a 0x42e28301007e))) (q (q (w 0x1d461386210aae 0x2ec45f84bd0b7e 0x309c0da8017003e 0x5c05d88bf00ea) (w 0x1d600f84bd0b7e 0x12dc28f82f7071d 0xe3a04cc0791852 0x1afa04ec46b0d56)) (q (w 0x26417c86b30b9e 0x8f204cc063013a 0x18cc273893f0326 0x2d2c5e98148813f) (w 0x27404c833b02b2 0x227c052409980c6 0x1a7440081bf0392 0x27c446838f019e))))) (q (q (q (q (w 0xc14152823b0132 0xb6c30a8c27005e 0x16fc2e28075057e 0x12f419f88bf097e) (w 0xc0401f803d00c6 0x5c00f80bb0002 0x8445b1809080eb 0x223418e80a505de)) (q (w 0x18c25f84ff09ce 0x2460008bf10b26 0x5c45f89670111 0x52419d809c8147) (w 0x18c22e89cd0476 0x10dc04c40ab867e 0xff42d7825d017e 0x18c04e833b05a2))) (q (q (w 0x8ea04cc0010602 0x28c0558099054a 0xcfc04884e30aca 0x45f88301007e) (w 0x2aac613861b0aae 0x2ec45f84bd00ea 0x1d60178017003e 0x460583f90f25)) (q (w 0xa3415380ce8123 0x26600f80751876 0x8ec19f82a70121 0x24625e8001054a) (w 0xe3c31e82a710b9 0x1b6204ecc3b10ae 0x26404e80911816 0x403182a50476)))) (q (q (q (w 0x24625e8075003e 0x2db454a85a10d01 0x2439e8a531622 0x1fec090800f0026) (w 0xa7c04286831572 0x5c45f84bf0c66 0x7c00084bd067e 0x302a042c09100ea)) (q (w 0x12f400f80010476 0x4644114099810a 0x198204ecc3b11ce 0x1254232807d00fe) (w 0x2dd40a48b930792 0x20e43ae87150702 0xcec04c86f31052 0xcfc03a8c3b007e))) (q (q (w 0x12f400f80010476 0x20a203ec085005e 0xaf4254824d0702 0xccc3bd80a50392) (w 0x158454a8517000a 0x12fc319807d013a 0xfc01e8063067e 0x13b401784bd1876)) (q (w 0xcec422400580ea 0x934202879905a2 0x18c0028851104a 0x7c000823b067e) (w 0x13b4042802f097a 0xcfc25f814500ea 0xf400f8001097a 0x482002c075007e)))))) (q (q (q (q (q (w 0xde40648a990fca 0x1e4c202840f069a 0x1f661d86330f3e 0x1fe45b892d0b91) (w 0x215c09085cd0df9 0x30ec310861f0ace 0xb5c16d86828133 0x20a203fc07f0132)) (q (w 0x1403e807f1816 0x18c19f8017097e 0x8ec0488075007a 0xfc04284bd0002) (w 0x2a643db4005803e 0x1f941bc838114a6 0x2b6c20287bd0792 0x1b6c3d787bb0e02))) (q (q (w 0xcfc00b8633000a 0x24403a8c3b007e 0x12f400f80010476 0xfa002c085005e) (w 0x7c000823b04c6 0x140c08085097a 0x1403e8144800b 0x1d404880850476)) (q (w 0x7c000803f007a 0x12f419f8017097e 0x7e000811e800b 0x30ec03184bf028a) (w 0x48201ec4bd067e 0x187c18581b504ea 0xe3c01582dd02a6 0x5c25f803d1542)))) (q (q (q (w 0xf661d800500c6 0xf408b801f0f25 0x1c7a01ecc3b00c6 0x30ec01e801f803e) (w 0x304400f403d80c6 0xb744c5401f80c6 0x54c482803f8002 0x1d600b831f05ba)) (q (w 0x304c1b080eb1879 0x7c25e833f002e 0x7e002803d00ea 0x1401e80750535) (w 0x2a840d4401f803e 0x1d40158063002e 0x1594051403d800a 0x1bb203ec0171342))) (q (q (w 0x6c448186f112b6 0x1fe01584bd067e 0x1f3a042c02b0361 0xdba048c7d31196) (w 0xb9c04840999822 0x1bb2048c02b08ce 0x26404886f1144e 0x187c5f882bf09be)) (q (w 0xbc015807f0b66 0xc04159807d010a 0x22fc01e8c2704f2 0x1403a8017063e) (w 0x1fe25e833f003e 0x27c5f882ed1759 0x1f403f805309ce 0xc0401e8c270566))))) (q (q (q (q (w 0x22fc25f831f00ea 0x2f3c13c8005002e 0xf625e833f003e 0x54c36940538206) (w 0x1400b805305ba 0x137200fc01f04f2 0x17b415081210c1a 0xc2c310861f036a)) (q (w 0x12fc18782dd02a6 0x7c08f8053802e 0x14031803d1876 0xac09d838e803f) (w 0x1d94174403d80c6 0x1e940a0803d0f7a 0x1b6c031833f002e 0x7e25e801f0e42))) (q (q (w 0x14c30f8275007d 0x5c00f82dd02a6 0x364028401f800a 0x187c61380130baa) (w 0xb74029829f054a 0x5c45f84bd061e 0xf6002801f029a 0x1bc085803b0025)) (q (w 0x4cc00680c303ea 0xcac06c8051025a 0x1a201fc5d51262 0x22fc099826f00d6) (w 0x1400f814d002e 0xdb43b380b280a3 0xd8c57e894507c2 0xcc403480a509ba)))) (q (q (q (w 0x2f45ca8a57139a 0x7d40f4802f025e 0x18cc2558aa103de 0x18c45f84bd097e) (w 0xf4002801f029a 0x5c30f85c50c42 0x1be01e829a80a7 0x1d62738299142d)) (q (w 0x2d1c03a888d00dd 0x7c0a6826f01aa 0x5c30f85c5000a 0x147c28d8a1480eb) (w 0x314c1b0846b14ee 0xac25f807500de 0x14c6138557007a 0x188430f803f097a))) (q (q (w 0x22fc002801f029a 0xfac2dc4075802e 0x2c00880150f52 0x5c45f856500d2) (w 0x1f601e802b003e 0x2a409780bd00ad 0x1f42b783af076e 0x14c61380750076)) (q (w 0x188430f803f0b8a 0x53425e8017117e 0x145201fc005003e 0x138c0dc81ad004e) (w 0xedc3f180a90162 0x15bc192832b075e 0x12f425f86330c2a 0xec00282e1029a))))))))) (q (q (q (q (q (q (q (q (w 0x16dc2d84027803e 0xc643f087250f52 0x16c1dc40538636 0x2d2c03580e70152) (w 0x9c516805300d2 0x53400b88bf111a 0x7c01d82bf000a 0x11ac4398c3e804f)) (q (w 0x24fc26f8299051a 0x27c058822f014a 0x159403583f7005e 0x12f419f84bf0c66) (w 0xac002814d00c6 0x15e00f803b007a 0xd8423589890a3d 0x28b42ab838f1826))) (q (q (w 0x18c00b88bf00d2 0x16e01e802b003e 0x4400a83eb00a5 0x16c05240538016) (w 0x6f407c8b4d0196 0x10dc0638299036a 0xc9c2e280d90216 0x9c02b8069139a)) (q (w 0x22fc25f86330076 0x7c0a68063002e 0xafc029800505c2 0xac0fd4027897a) (w 0x14e07e87a48077 0x14c03880fd0f91 0x4e4015803b00ce 0x9c01e802b00c6)))) (q (q (q (w 0x12f400b88bf184e 0x1401f82e1057e 0x9c01e8102804f 0x2e542e88050804f) (w 0xb7c55280d70c3e 0x7c0a6801702f2 0x4ec0374005800a 0x4aa002c005004e)) (q (w 0x2e6c1af40178112 0x2caa00fc9050112 0x62c48b40278ae6 0x7e14b801e8077) (w 0xf63b883710661 0x1bda01fc57d1461 0x1f32028c6e70bee 0x141aa405381e2))) (q (q (w 0x13645e684d680af 0x1c5444d870a80b7 0x117457183af1342 0x1bfc24186cf01d2) (w 0x1423a87090002 0x1c340c289670946 0x8da033c02b0e0a 0xb640094069834e)) (q (w 0x544157401385aa 0x1be16e82ce80d7 0x20400080d10f3d 0x144a03ac38f00e3) (w 0x26cc4b3407d80e2 0xa8405b407f89ae 0x217408a885e810b 0x1fcc41d863d0c72))))) (q (q (q (q (w 0x1e7c08e87348113 0x62c15486f30002 0x1e0400289db1092 0x1c52048c0010f3e) (w 0x30ec15f82dd0b46 0x20a404888510392 0x18f442e87810f76 0x1cd204cc04710ae)) (q (w 0x2760ac86c9147e 0xc2c2318b7701c5 0xa84341809d0112 0x2444288099054e) (w 0x11c42b863d10ba 0x1922044c7bb0f02 0x1eec044882900e2 0x2463aa88708113))) (q (q (w 0x22661d80890335 0x17ec03a4099839e 0x27e0238074813b 0x28e25f815700b5) (w 0x181c02385f900e9 0x266002809880eb 0x2a661d802b0b71 0x173442e863d0b71)) (q (w 0x1d442f88570bf6 0x22411682290d06 0x8a43418c250152 0x217c0548089045a) (w 0x1d442f809900ea 0x2a600281ce8133 0x15f4055c0050c69 0x2be03a885f0112)))) (q (q (q (w 0x2c61c28187130d 0x10fc4cf827f10a2 0x1cd416580e5166e 0x1bcc34186c9157a) (w 0xaa415081590e2a 0x1e7c18582a700de 0x20040158001057e 0x1c441c87f1071e)) (q (w 0x4ec40488570112 0x2bc42484eb0132 0x4ec15e807510be 0x14023851280df) (w 0x5cc012407580e2 0x18d204cc56f166a 0x1c420a40af80ea 0x2242bd80ae8167))) (q (q (w 0x217c16b8252815f 0x8a442b86830e3a 0x183405987d5045a 0x17ec04487f3041e) (w 0x20a2059c3e110a2 0x217200ec735003a 0x215c04c863d0136 0x20242be811b07e2)) (q (w 0x1b2404e8047003a 0x2243f9883b02b2 0xf844288279015e 0x232c42b401d8166) (w 0x135c153845d10ba 0x20ec46188b30d06 0x2bc42480750fe6 0x27204cc0891302)))))) (q (q (q (q (q (w 0x2cc00e8099008e 0x762fd8071023e 0x135445986d510bd 0x1d403887f31076) (w 0x26642b801d0bf6 0x1fcc41d88b3013d 0xd04317409b8bf6 0x10403783790672)) (q (w 0x15f4414824700aa 0x2064326839b0f76 0x18f442e847512ce 0x54c39a8715013a) (w 0x20ec41c875d02b2 0x2bc42480890fe6 0x215c42885fb04f2 0x26c26c809908ba))) (q (q (w 0x1c408f8075003a 0x55c634401d8bf6 0x20a409a83bc8083 0x198202ac0af1092) (w 0xd0c0398819021a 0x15f41ea886d0666 0x20241bc838706fa 0x4441cb88db014e)) (q (w 0x56439a86c901ca 0x1d404488390eba 0x1be1ae80af1092 0x2b8c42e863d10ad) (w 0x11c03a87f31076 0x206401f8522808f 0x135422e847306ca 0x2bc044806f0922)))) (q (q (q (w 0x54c38a88510bf6 0x104379873501ca 0x20ec3f98075064a 0xfe01580471052) (w 0xdac1b180551011 0x27401f83e107e6 0x73c428801d064e 0x1f200ec0750112)) (q (w 0x743cf80010056 0x29ac1098a1c803b 0x10653186e2807f 0x1bd4378863d04c1) (w 0x106020888d08ea 0x177c02885b30329 0x1b844b0845d071e 0x1bd428d863d0dd6))) (q (q (w 0x73c5ef404788ea 0x2ada023c4bd008e 0x1a940c582f3043a 0x73c4d986d900c2) (w 0x12f401480470002 0x1bac370896108e6 0x11e37680410776 0x1b84375803f0039)) (q (w 0x11cc22e80470dea 0x1bc423a86ed08de 0x1b6201fc4bd13b6 0x1b5c5ef82f30002) (w 0x1bc2023c4bd1672 0x2ce436b807b18ae 0x1b6c01f86ef0082 0x258425e89b30d4a))))) (q (q (q (q (w 0x11cc37586e11166 0xf9c347887e80a3 0x86c5c386d080ab 0x12f459c86d70392) (w 0xfc37780410db6 0x14637880510dba 0x2942bd8a4300a9 0x1b3c03586a5169e)) (q (w 0x18dc37885591346 0x1b6c37380510dee 0x11cc25e86e10dd6 0xfc37784750dea) (w 0xb1201fc0470082 0x11d437a851b0c7a 0xfe378803f0dda 0x234a020c9330dd9))) (q (q (w 0x2d2200fc01f00b2 0x16d437340478832 0x146c4ed86ec80a3 0x18f438e85910dde) (w 0x62c03c899480ab 0x73c37686e30dae 0x2da425e89db14c6 0x1bc401880010db2)) (q (w 0x18f45b4822080b3 0x18637886ef0dea 0xf9c37185790081 0x1b6403b821d00c2) (w 0x18d402c86f10002 0x1b9a020c031097a 0x2944fa86e31836 0x1bbc5b486f10082)))) (q (q (q (w 0x237402a404180b2 0xa437b801d10de 0x2eec24888b307c2 0x5642f784d709b6) (w 0xfc25e86e10dd6 0x1b4202ac0310de2 0x1bd402a86a50082 0xccc02884528083)) (q (w 0x1bdc35286d1144a 0xbd40b581590d9e 0xfc25e802909ae 0xf8437180310002) (w 0x28941998a7280a3 0x56435281d30da2 0x1b8c01f84bd09ae 0x156018805107c2))) (q (q (w 0xeb425e895507f5 0x1b9c1b986f680b3 0x17bc03588b30d9e 0x14400e805500b2) (w 0xfc25e86e10dd6 0x1b6c01880010db2 0xff432786e680a3 0xf9c512833308a6)) (q (w 0x12440ac86a50da2 0x1b8c02884d509b6 0xc4378803f097a 0x25b445940518db6) (w 0x741268bcb0dee 0x14409d80010db2 0xfc368810f09aa 0x1bac370865b0d9e))))))) (q (q (q (q (q (q (w 0x15636d8031097a 0x5c57985bd09c5 0xa84000801f0b7e 0x7c36a86f6803f) (w 0xfc37086eb00aa 0x4ec0188b690de2 0x741268bca80ab 0x1b6409182590dee)) (q (w 0x43c08d813b0002 0x36c17a86cf0da2 0x1bac370805100aa 0x1b6c01884bd007e) (w 0x1034605801c80b3 0x16426086fb01be 0x1bac02880550236 0x436c803f0dc2))) (q (q (w 0xc602086db0062 0x1bc2013c0270039 0x1afa01fc6f50c7a 0x10639588270ef2) (w 0x14637880e90f39 0x1a7202ac183172d 0x1b141fa815915c6 0x1fac0418077100a)) (q (w 0x24d202cc0051066 0x2ed439880590122 0x55c0ac86ef0d8a 0x20c4000879b0c52) (w 0x18e442a87b70fd2 0x2d2a030c02b109e 0x2a7c00e83d3042a 0x43cd8629049a)))) (q (q (q (w 0xac3db87e91062 0x1a74419806115c6 0x18e442a80050fd6 0x164072827d109e) (w 0x2154000879b0c52 0x1cc4015884f0c72 0xac34e82a90dde 0x1640e480ce80b3)) (q (w 0x740b7877280c3 0xdb41b188d314e6 0x127c45984cd0f5e 0x1ecc3d480050922) (w 0x1ec25d87ae80d7 0xf84035807f0d66 0x18408a8ae30f56 0xac00087a90f66))) (q (q (w 0x18600280590392 0x1ae36686390d8d 0x62412782450385 0x18a413f827d0306) (w 0x1e8c31c879c80df 0x1ee2038c02b0002 0x724030886b0c72 0xa84015406180b2)) (q (w 0x20d431c884080eb 0x1ce431c873280fb 0x1e7431e87a08113 0x259a04cc02b0002) (w 0x7400f845d1676 0x1c8443580e500de 0x18e436d87010d66 0x33c0ab815302b2))))) (q (q (q (q (w 0x1ea43d987a71856 0xac0008b7b0f62 0x1640e581c902be 0x83c305405980c2) (w 0x1be31c86f680c3 0x21c204dc0e50061 0x1ac044809d8c52 0x16410782230466)) (q (w 0xa2c035409f8056 0x994150825e814f 0xbe2057c02b0002 0xac314815910e2) (w 0x9dc43880388167 0x1a8c0598269036a 0x1640158629015e 0x19ea01cc09f041e))) (q (q (w 0x412f409f8c4a 0x7a057c2690056 0x16fc4828527099e 0x27410e82508167) (w 0x1a8c04c82f9016b 0x5640ab80590166 0x180205dc74d0056 0xaf205ec629126a)) (q (w 0x2ec05740bf821e 0xe4120802b0616 0x22405a806a815f 0xac0ab815900e2) (w 0x2ee3148200816b 0x16401580b50615 0xe605780390482 0x87455a856910b5)))) (q (q (q (w 0x84057c06b03fa 0x224015815302b2 0x1a8c0d180ce8183 0x213431c88468187) (w 0x8447b8012818f 0x2b2405780cd054e 0x15b4120802b0002 0x25402240138112)) (q (w 0x4c003800d0552 0x7c456480138182 0xac000822302e6 0x20c2b6824103f2) (w 0x97c5aa82830112 0x116135802b0002 0x26f43b980ed17cd 0x62c56480c5019a))) (q (q (w 0x1c40448045018e 0x16401580010ada 0x33a022c0390482 0x23dc39d82a7056e) (w 0xb6c564825f019a 0xac0008625008a 0x9ac15f824100b2 0xc1401540458072)) (q (w 0x11601c8045012b 0x7c4564801304bd 0x20c04a82a70c1e 0x12fc017856d0112) (w 0xac0008045000a 0x9ac120805903f2 0x2f8400e40138072 0x1163128be08073)))))) (q (q (q (q (q (w 0x18204ac0590175 0x55c158406180b2 0x2be01580010616 0x2ee24884ef1621) (w 0x25fc2a0837f0d25 0x62c0c483130006 0x8043318c0b0496 0x5b432580e5126a)) (q (w 0x1d6441a87ed0de2 0x21c40ef82c7043a 0x61435182f91376 0x1a74067822502b2) (w 0x69415382a50132 0x18cc02c86290c4a 0xe015830b0c0e 0x7f455a824d013d))) (q (q (w 0x160c3ce409f80b2 0x2cc00e809f03fa 0x42ab8a23015e 0x894001874d00b2) (w 0xac18581590c66 0x1ac410e81fc8007 0x16401580010f3a 0x1aec1c08040813f)) (q (w 0x7f41c88b550a7e 0x1b12060c0590c4a 0x302062c84f0ef2 0x27c06282010316) (w 0x56402c86290006 0x56428e802b0616 0xac18580590c52 0x18e4427400380c2)))) (q (q (q (w 0x261c3dc409f90aa 0x1fb400c83c1070a 0x7f45aa821d0506 0x60c0c58189018e) (w 0x2d40ee806b012a 0xc2c11181590112 0x1c403e809f00c2 0xe02c802b0006)) (q (w 0x16431283b50a7d 0x2b4205ac283013e 0x261c12686630096 0xb2440082b70c96) (w 0x216c05a855b0f72 0xafc02c86250fda 0x57404f807d0006 0x31c5aa81890306))) (q (q (w 0x18a449780710316 0x209a025c06b00b2 0xe040d080b58c72 0x250c1f083c1013e) (w 0x184153822303e2 0x2d54141804b02b2 0x18cc015818b018e 0x12e038856d0006)) (q (w 0x402880e900dd 0x802028c0710056 0xaa402c86290096 0xaa025c02b0ada) (w 0x232401c4061854e 0x1845298c1f0e7a 0x4c02c80010c4a 0x12c16b82db057e))))) (q (q (q (q (w 0x1a8201cc02b0006 0x30a037c8010226 0xafc02582dd0072 0x16401586250006) (w 0x189403780ce8007 0x15b4112818500b2 0xe8a01cc6330056 0x5e40b980af0466)) (q (w 0xe415f80030056 0x1be13a82768097 0x2be01582350745 0x2bc18581590745) (w 0xafc0258b3300de 0xc015856d0072 0x22439281148073 0x1ac35c81148097))) (q (q (w 0x12e57e804b00ee 0x1be03580770111 0x1b02030c0610071 0x5640378035084a) (w 0x18401c80030056 0x1d3415f8044815f 0x20c00e8749022a 0x5fc3fd8b0d1192)) (q (w 0x401a8a530e7a 0xc00980590056 0x88c05780610072 0xaa41fa8750808b) (w 0x56411982830616 0xac044806f0106 0x118c025406182e6 0x472057c17b0056)))) (q (q (q (w 0x26bc03b86a5079e 0x3060fc802b0002 0x1c7c58f827b0e41 0xaa402c80010182) (w 0x2bf42bc84e31192 0x4c01580af02b2 0xc01c804500c2 0xab404340038c66)) (q (w 0x11fc03389670ee6 0x124425184a708ea 0x8e41d0817b0036 0x418481b518b6) (w 0x18d2009c0050056 0x2fa001c0050006 0x2b8400f401b8c4a 0xe60008301120a))) (q (q (w 0x1163b984750119 0x5645718bc700fd 0x5ec13b4061800a 0x9da033c17d02ee) (w 0x1fe01582db05ae 0x2d5404e821d124d 0x2240a9806b00b2 0x1bc04a818b018e)) (q (w 0xc038802b02b2 0x2c1438d87b880df 0x26ec3df408790b6 0xb6401080870c72) (w 0xa9c185860f057e 0x16401586251302 0x1bc001809f0ada 0xac119822280df)))))))) (q (q (q (q (q (w 0x83c0018059014e 0xe001808900de 0x5f40bb817b0c1d 0x1ee431c87be80b3) (w 0x1143148b0280df 0x743f3824d0316 0x29bc2d886330ae6 0xc0fc87a9113a)) (q (w 0x5400883190636 0xac000878d062e 0x2d441640118dc2 0x1c43148936802b) (w 0x45c044404580a2 0x12dc1f38018810f 0x1ec0f781d7018e 0x53c16c806b0616))) (q (q (w 0x6600181f90056 0x261c57883830099 0x6241258243153e 0x2794186805502ba) (w 0x1ac03d8089023a 0xa0c00a807d00e2 0x248c063404d8042 0xc2c0f281f30b2a)) (q (w 0x21c00c804d0466 0xac314822303ba 0x298c141805100e2 0xc00a8045003a) (w 0xa41b6898c8033 0x136c53182670092 0x12f423a89db09ae 0x1dcc00c806e808b)))) (q (q (q (w 0xc0158001008a 0x2b8c26680168033 0x13dc2a185bd0c36 0x2bd42df80ab00ea) (w 0x5e002802b0002 0x1044798a2f164d 0x4c40df823b0096 0x117423a89670ee6)) (q (w 0x5c00e89db0002 0x45401580610006 0x640028ae307c2 0x59c2a740418022) (w 0x1041538991001e 0xc4ed801709d6 0x4403080051306 0x10601581f90032))) (q (q (w 0x259c26b861901dd 0x7e401580410aca 0x640028ae30006 0x4c18540418022) (w 0x740fc804105b6 0x440308003002e 0x552009c02b0032 0x20840278a53057e)) (q (w 0x5ec3cb88bf0e9a 0x4c0be832902ee 0x189400c8017003a 0x44001802b0002) (w 0x1a9424386e28027 0x18408a86ed07c2 0x235c00289db15c6 0x4c37580310ee6))))) (q (q (q (w 0xc01580010022 0x1b6c048827c8023 0x1bc411d8077043a 0x1ba401886a50da2) (w 0x431486d90dbe 0x4e008802b02b2 0x31a00bc9db0005 0x6631480890076)) (q (w 0xac0008ab50afd 0x2f40df854e8063 0x17c400684d50c26 0x8345a48069064a) (w 0x15d457e8001046e 0xc412684eb0006 0x56400b80130032 0x11d400e80110056))) (w 0x77 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,15704530991),(2,2072799),(4,1026919682631073927),(7,1026919682631073931),(8,1121484278347079727),(9,1121479878756392984),(10,16912490586),(11,127008492232751),(12,9298194911986100592665),(13,4759525710885688696861),(14,1982578),(15,76473745663674070930571457),(16,138548935139356),(17,8590876734),(18,71939572589096243238879400),(19,1058472919313989746),(20,133605495595214),(21,1572993),(23,1826894),(24,1035907087789932591),(25,105563585986593),(26,1139547610627449013),(27,601709892007997351097147957386),(28,9335174031210213548220),(29,41377130303732032342819764495410716719),(30,73450914551760238665105602),(31,136349643448344),(33,109960827576454),(35,599230082367074495293230874770),(38,343038856641609896646851334756802561785881),(40,1134990677638832151),(41,125906967560225),(43,1139536063070675089),(44,16913309825),(45,68916963063308320494583961),(46,869290946961080477),(48,9335174022961594638481),(49,63),(50,878307490922766367),(51,16644874369),(53,138548129832976),(55,16912490554),(56,16912490550),(62,16912490597),(63,1139547057851531393),(64,1572927),(66,9187505475537887125664),(68,16912490526),(69,589330189346790657344010551467),(70,122060287795286),(73,8781713157805590560972),(75,599232500440079157037668876488),(76,16644055094),(77,968357486459609111),(79,138554169630826),(81,8412706203342051221657),(82,11677450286),(84,16980467887),(85,2072814),(86,3800421137437027655711),(88,1193230081073512208100200076980238649412345862),(89,76473745663674069387018401),(91,8412584595705812050080),(92,76171108344370894825160876),(93,547223905372457364740932853789),(94,569491407958324552175242649614),(99,138553901195366),(101,73450914556265487358607560),(103,16644055098),(104,516151),(112,819738701105192983),(121,14027415695),(122,66527500755034),(123,105563586428961),(132,9298086833846011641887),(141,1026937277300465858),(142,30239120154649),(144,8670974130622171545768),(164,48384350666774),(165,8412715203391997026449),(173,8781713157805590585550),(178,873790146729820294),(179,1026919682631098536),(184,873797843311214726),(191,107214464712872),(194,136349911883804),(202,139104597401805),(204,626472621433647793869946200224),(208,1135035757279961163),(213,1139544312092565685),(226,1117021360113066063),(231,15772401839),(234,1062978716488294539),(273,16912842881),(305,30239120154646),(306,9335174031210616160433),(315,1116991675178483841),(321,138552290582606),(328,136905506963637),(329,2064512),(341,75264598460616408066244776),(348,549472143847866394),(349,481918149437243418),(370,1572928),(390,43435205845006),(415,1753174),(421,8781690634857973473459),(427,1876091),(428,1121502422168338490),(432,1007736),(452,6715317467600239910971),(455,8590934078),(458,113263389532298),(462,13892042798),(466,1139547610627408053),(472,9298212976972279021594),(479,73148646090720160426213402),(492,136902151077918),(495,1139544861848338609),(516,284753714274889124271362351123),(523,117661972979858),(534,70376462442558),(535,133605831155925),(537,8154420235271450837128),(543,463914747386011655),(551,105563586494497),(559,8523350641186648252554),(565,15436046438),(574,8412715217688131215505),(582,1425454),(583,70377133531198),(589,10469466139),(625,15705358563),(636,16913006720),(648,9150657044280012767398),(655,1007728),(662,74962366992199753001402566),(665,136355079848104),(687,9298023790048297885727),(694,16913465473),(696,138554371571884),(714,1094504467595583658),(718,36876517660844078376902711),(722,70377133531195),(723,133604824236211),(726,136353267327054),(748,9298276039463032750258),(761,75264413948116581597175980),(789,1121530463070650568),(844,20605407258874308076646580062158987298),(846,136355146375274),(848,16644055130),(849,16644055070),(853,136354877939814),(855,1094503917571096746),(926,819754099772031030),(932,927840490828922958),(934,16980418748),(948,1026942224498704541),(951,1058467970437398582),(953,14362787926),(955,9298253517067185127626),(1006,4759741906210475597850),(1009,1099011914909532372),(1021,124806650757288),(1024,549472143847800858),(1080,2287612463763440263185),(1082,1094503917638443206),(1092,62126769430560),(1094,1917051),(1109,2064507),(1117,14430101679),(1119,16980418780),(1121,1139516820342284448),(1123,8818516562964272242848),(1126,1949903),(1156,1035927975893524519),(1162,2028404384168011861222355525255174),(1166,91813382119446),(1172,1103448986633388082),(1181,932341341543014539),(1182,1139544859902181549),(1194,1089993170044461257),(1203,1121521666105114818),(1213,7896161342680993431751),(1219,2028404386284037923462673126735878),(1235,133605831188693),(1239,6715398548333900587023),(1249,544971293200973856),(1250,30239925461014),(1255,1139547610359202005),(1261,15772475614),(1262,133605831123122),(1266,47832447205407),(1267,15772401871),(1272,136903963369680),(1274,1695919),(1277,134702389682322),(1278,9335079435824547766425),(1291,1094498968359321746),(1300,73450951463264434129584322),(1308,71939498851661743459262606),(1310,71939609680754869359984774),(1312,2089335797133173826439968242941962),(1321,98967590600762),(1329,1925327),(1334,130857656164558),(1337,8929224049554385174726),(1339,9664684048),(1340,623996742166823858302160109778),(1341,15973687457),(1342,1094504467595583690),(1358,1090000867967975594),(1361,136903627743435),(1372,1026919682631073959),(1379,1121529913046376658),(1385,15973671119),(1386,9298230999068712509610),(1393,76473745596116777448259744),(1400,16616688715103144019930474951534026758),(1401,134156727894198),(1403,1071985919098724522),(1406,113259361722383),(1413,1058470170803429546),(1414,98967590600734),(1416,98967590600794),(1436,15503966383),(1438,9298158931028374454428),(1442,1135029165378240668),(1459,614090199095229372318837227688),(1462,1053941280395296874),(1468,963853886832238615),(1470,71939720136026685193904263),(1501,118761148645521),(1505,1094498968627724434),(1535,963870381855465495),(1541,63225878470678),(1542,810742502202245148),(1544,1007646),(1546,74962366992199753001443526),(1548,70728875710867016419557407),(1549,4169446095851568226321),(1559,32341680449420455472889867),(1565,1982587),(1566,10201554968),(1567,12214820918),(1577,13825433678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2370751 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x184c54e81bf0179 0x3426a85f1072a 0x11c192895506ce 0x2bf4000809714e6) (w 0x15d400e8031049a 0xe401d8475139e 0x5c00c80030e9a 0xac00881590026)) (q (w 0x159c4f283d88077 0x106001802b0c42 0x1dcc02084910711 0xe400e824d0076) (w 0xc40a980010e9a 0x56400b80130032 0xac183802b0022 0x7a00bc6350022))) (q (q (w 0x662df819512ce 0xae200fc10f0811 0x1e4a018c2c70492 0x1e543c58a41003e) (w 0x1e1c43881c70382 0x26bc358821d03fe 0xac000871f03f2 0xc43b7801d0c52)) (q (w 0x1e1c0878019003a 0x1e7403886ff0e3e 0x189400b87970f1a 0x54c0ac80030002) (w 0x5e00980110056 0x88c0ee804d00dd 0x12f43b984bf0026 0x5408881590002)))) (q (q (q (w 0x1404481530042 0x46008802b002e 0x4e00880050ad9 0x1a8c01f811d0131) (w 0x18f43f740158022 0x28a400e40178fee 0x62c4ed86aa8033 0xc00980150132)) (q (w 0xa9401540118022 0x3b43b940138022 0x159c31082630332 0x4351829f04ee) (w 0xac4fe809902ae 0x15b403f801700ce 0x264355818b0026 0x144ed80030022))) (q (q (w 0x276a001c0030ada 0xaa40014013800a 0x16b2001c02b0022 0x2ac2bb857d038a) (w 0xc052830b02b2 0x72008c02b0c52 0x1a740d585b30b3a 0x15ec2bb86ab07be)) (q (w 0x8b413b80990c4a 0x29400880cf0452 0x2ac01586290006 0x5604d8b788023) (w 0xa9c60583a514a5 0x54132801d0452 0xc05280110552 0x1cf200bc02b0c52))))) (q (q (q (q (w 0x8a41538001074a 0x18a400180a50022 0x2ca00bc0170056 0x7e01580110e9a) (w 0xc631480030739 0x1ee43598c1b0f56 0xaa400a8c0b0f6e 0x4400f801d02b2)) (q (w 0xe601580170616 0xe460c89f50f1d 0x400b830b02b2 0xac3148003014a) (w 0x38460587ae802f 0x7401580010f26 0xaa400b88c3003e 0x18a400180a50022))) (q (q (w 0x5c1538b110056 0x5e0158011006a 0x5ec4b385ed1279 0xd9c5398772806b) (w 0x17c4315849b077e 0x7c39081530c4a 0xd44e780310002 0x4400b88c30e4a)) (q (w 0xac00286350af6 0x24a43148003014a 0x18d42bd872f09c2 0x93439880050c4a) (w 0x1c7c00f801d0e42 0x18a400180a51186 0x7e0158001002e 0x5c15383a51619)))) (q (q (q (w 0x5e00f802b0022 0x1458580f315c5 0x5fc51c81670612 0xa9c15085f30ff6) (w 0x2942bb802b0022 0x5c3a686290006 0x2841d4806c8023 0x7542a886210252)) (q (w 0x7442b3820903ee 0x15dc00888c30452 0x18a400180a5002e 0x2a405240118056) (w 0x4200bc6290006 0x303200fc02b060a 0x5c5b682dd0176 0xc052857d0e92))) (q (q (w 0x4416d82d70c52 0x23c10240318056 0x2ae4007800900c2 0x15f401888bf02ce) (w 0x7c3148003014a 0x4416b82db02fe 0xac15380ab0056 0x1a8c05685ac8013)) (q (w 0x1dcc4fa800f8d56 0x2ce400480010826 0xc05283fd000a 0x592018c02b0c52) (w 0x22c103893b16fa 0x18a400180a50afa 0x5c015801105b6 0x40078772806b)))))) (q (q (q (q (q (w 0xac0028b3907fa 0x18a400180a50012 0xc640028b39006a 0x7c3148003014a) (w 0x1f742d6400f8062 0x22ec24d86a10d3a 0x2400882dd001e 0xc05283fd002e)) (q (w 0x42007c02b0c52 0x24007801f80fe 0xae412085b0801f 0x18940c286a3021e) (w 0x138c00882dd057e 0x3c00b80051672 0x18a400180a50012 0x54605400f8056))) (q (q (w 0xa94007801d0d46 0x260158009003e 0xb6c39e82a70131 0x44000800905ae) (w 0xb6c1ac40098056 0xac008800905ae 0x15b4004c009019e 0x462ec801c801f)) (q (w 0x22200bc9dd0039 0xc3448a401f8012 0xa0c0c3818f039a 0x15f403980c7013e) (w 0x90c125857b0aee 0x200415c8207040a 0x43c131818102ba 0x77402e802100de)))) (q (q (q (w 0xaa411182bf002a 0xc05286250616 0x7c007802b0c52 0xc6004807d00e2) (w 0x261c57881cd185d 0x43c121824b061a 0x9fc0c3818f00de 0xa0c03c89c502c2)) (q (w 0x942bb857d013e 0x411182a703ba 0x1f43148003014a 0x1c400f8157002a) (w 0x1ac00781530042 0x31c015803102b2 0x247410340258012 0x55c00a80250af6))) (q (q (w 0x18a400180a50062 0x24038801f0056 0x7c1148222803f 0xac3148003014a) (w 0x794111401f8012 0x2c2012c009003e 0xa0c08480c7087e 0x13541f089f51672)) (q (w 0x7740ac806b00fa 0xb343fc82630036 0x1c415480150576 0x74404f8089021e) (w 0x2140a98021037e 0xac0078059004a 0x29400f822300de 0x6e00486290006))))) (q (q (q (q (w 0x12fc01781a10211 0xec400d402f8012 0x27c15d82cd005e 0x84037810f037e) (w 0x22411181d102a6 0x7c02c808502b2 0x2940078009004a 0x27d401586290006)) (q (w 0x6e3148003014a 0xa840f28a7b016d 0x3c00480590446 0x7e015801b003e) (w 0xcec24180510291 0x15ec2be80c70506 0xac0008773003e 0x243148003014a))) (q (q (w 0x11d400d845d001e 0xe3c001c01b001e 0x2eec014847c8013 0x12f404684bd08ee) (w 0x157c2478032801f 0x10e4007401b80ae 0xcc2d28720801f 0x14c39280570e72)) (q (w 0x7e001844f01ee 0x20400f80650035 0xc22780f700a6 0xc00284f88037) (w 0x864558008803f 0x18cc5368c150171 0x18c004402589ce 0xc00282928057)))) (q (q (q (w 0xc62ca801c805f 0x72019c4e70521 0x139c00e40358b56 0xee00183028073) (w 0x178201fc0030bcd 0x103400e40418006 0x11e208801c808b 0x72024c4130039)) (q (w 0x96c00e404b8b82 0x13e53c801c809b 0x72028c8750039 0xc2164053934e) (w 0x16653e801c80ab 0x7202ec7e30039 0x10bc00e40618a5a 0x19e579801c80cb))) (q (q (w 0x72034c7770039 0x285c00e406b8196 0x1be5e1801c80db 0x72038c6af0039) (w 0x169c00e40298052 0x1d62c98c3a80e7 0x7203bcac70039 0xc0114037806e)) (q (w 0x8e155801c8007 0x7201ec03d0039 0x9400e400f801e 0x76019801c804b) (w 0xa019c1570029 0x10c219407980c6 0x12f44f380288087 0xe068800280f7))))))) (q (q (q (q (q (q (w 0x17203ec0d10f2d 0xcbc27e84f700aa 0x22fa02ac8210102 0x17dc446884300f6) (w 0x154004882100ea 0x1f400440558102 0x15602a83570002 0x46a004c88d0011)) (q (w 0x55c05184db084e 0xcc203dc0550632 0x15408d407d80aa 0x13e02a804e80ff) (w 0x27f2030c05500c1 0x1540a5408180aa 0x21e02a8768810b 0xf202bc05500ad))) (q (q (w 0x15402d403d80aa 0x22602a80a280b7 0x182007c055001d 0x1bc4fd805d064e) (w 0xe42b98635097a 0x1560038027033a 0x1f455189fb00dd 0x19c29480230096)) (q (w 0x6cc01c857300aa 0x674005800700a2 0x2ce451e4007804e 0x2e00385730072) (w 0x1cc0374023897a 0x92025c03900da 0x3401b8121003a 0x2c25f80050096)))) (q (q (q (w 0xe42b98a3d0046 0x1c01380510366 0x14000801e800b 0xd2c03e400593b6) (w 0x1b401c857315ee 0xe54006806f082e 0x1c403e8345068e 0xc5401c857315ee)) (q (w 0x7c31a4007800a 0x15cc03b80730002 0x2e01c8007002e 0xb40b2839300d5) (w 0x15c40b985110a66 0x7618a80390ae6 0x1c40188047008a 0xc9c002857315ee))) (q (q (w 0x7e0058039000e 0x1154288828900d9 0x15c400e8173097a 0x2bdc01e80710062) (w 0xc9c00283150ae6 0x2c01c8007002e 0x5cc5b3401d803e 0xf442b88ad50412)) (q (w 0x74006804d072a 0x15cc57b80710062 0x1c00b8327000a 0x1e009800b0072) (w 0x25ea005c07f02b5 0xe3403e400d888e 0x1aa00bc315068a 0xd402789f10bd2))))) (q (q (q (q (w 0x4c0028039001a 0x1742f5806a801b 0x5c200ec03913e2 0x25ec00883530092) (w 0xc9400e804f08be 0x2c00b80930032 0x1418a80390ae6 0x1c02c805f0026)) (q (w 0x12fc1e384d48017 0xcac03280530126 0xe42b980590016 0xcac034400b800a) (w 0x1c005854b0026 0x25ec25e84d48023 0xebc006801d009e 0x1418a807d0766))) (q (q (w 0x16008800b0026 0x152c009832500d1 0x12003c0070016 0x162b98007119a) (w 0x21a003c0630011 0x18c4e140098902 0x26004805a8017 0x136c26b84a100fd)) (q (w 0x802004c14d0012 0x18c01d400d80c6 0x4e031827e8023 0x8200bc0630501) (w 0x62c009401980c6 0x1ec4638ad28027 0x12f423b84d70052 0x11dc001800e803b)))) (q (q (q (w 0x3e444848c8007 0x1a00fcc110055 0x3a002c079000a 0xbc44687b9039e) (w 0x1a6428f400f8056 0x2c02084210582 0xd8400880f5007e 0x11ac302881f0e9e)) (q (w 0x1e4007802b000a 0x2c30380188017 0x15c3df400b85ca 0x3e3d486b30db6) (w 0x21400786050fc1 0x22ac53b8c3d0c0e 0x50c00d802b005e 0x2e172800b0282))) (q (q (w 0x20c00682b5002d 0x181461f8c531212 0x2d141a78042801b 0x11dc59e807b08ae) (w 0x20400480890006 0x3b400a8033067e 0x43c387a901be 0x1d40144003805e)) (q (w 0xc19f847709ae 0x1e1c07680150066 0x1232001c02f0002 0x43c381cf0026) (w 0x1401580030f6a 0xcc00e4003805e 0x461f8bff01c2 0x73c006848c8013)))))) (q (w 0x17fc00480050002 0xac531802f0c0a 0x600f80070006 0x800b003d) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h59 h79 h92 h93 h95 h109 h112 h120 h123 h125 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2370751 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4107,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1155 u55 55) u151 151),Z2067,(R u63 Z3138 63)⟩,⟨Z319,(R (R Z1367 u59 59) u155 155),(R u112 Z2267 112),Z3756⟩,⟨(R (R Z590 u28 28) u140 140),(R Z1630 u160 160),Z2597,(R Z3945 u93 93)⟩,⟨Z917,Z1866,Z2872,Z4031⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4126 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1198,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z381,(R u92 Z1433 92),(R u112 Z2368 112),Z3890⟩,⟨(R Z692 u142 142),(R u98 Z1731 98),Z2664,(R (R Z3965 u79 79) u93 93)⟩,⟨Z966,(R u34 Z1916 34),(R (R Z2938 u59 59) u185 185),Z4048⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4151,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1235,(R (R Z2195 u59 59) u171 171),(R u63 Z3273 63)⟩,⟨(R u65 Z441 65),Z1501,(R u127 Z2425 127),Z3911⟩,⟨Z783,Z1766,(R (R Z2726 u55 55) u181 181),(R Z3986 u93 93)⟩,⟨Z1025,(R (R Z1982 u55 55) u167 167),Z2994,Z4065⟩⟩,⟨⟨⟨Z244,Z4167,Z244,Z244⟩,(R Z1286 u93 93),Z2227,Z3632⟩,⟨Z513,Z1546,Z2499,Z3927⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z2778,Z4013⟩,⟨(R u18 Z1094 18),Z2011,(R (R (R Z3093 u28 28) u59 59) u188 188),(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4111,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1179 u95 95),Z2083,Z3193⟩,⟨Z333,Z1381,(R Z2297 u173 173),Z3794⟩,⟨(R u92 Z608 92),(R u92 Z1649 92),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3950⟩,⟨Z934,Z1874,(R (R Z2880 u55 55) u184 184),Z4035⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1210,(R u98 Z2151 98),(R u63 Z3236 63)⟩,⟨Z401,(R u92 Z1439 92),Z2374,(R Z3897 u79 79)⟩,⟨Z712,(R u98 Z1737 98),Z2681,(R Z3970 u79 79)⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),Z2958,(R Z4052 u93 93)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1242,Z2200,Z3324⟩,⟨(R u65 Z449 65),Z1507,(R u112 Z2468 112),Z3915⟩,⟨Z791,Z1781,Z2732,Z3994⟩,⟨Z1038,Z1987,Z3001,(R Z4069 u109 109)⟩⟩,⟨⟨Z276,(R u92 (R u82 Z1316 82) 92),Z2239,Z3639⟩,⟨Z522,(R u63 Z1562 63),Z2537,Z3932⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),Z2789,(R Z4018 u93 93)⟩,⟨(R u82 Z1109 82),Z2027,Z3111,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4117,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1185,Z2100,(R Z3201 u190 190)⟩,⟨(R Z350 u79 79),(R u92 Z1424 92),Z2329,Z3816⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),(R Z2642 u123 123),Z3956⟩,⟨Z941,Z1888,(R (R Z2884 u55 55) u184 184),Z4039⟩⟩,⟨⟨⟨Z141,Z4143,Z141,Z141⟩,Z1216,(R u98 Z2160 98),(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u191 191)⟩,⟨Z405,(R u92 Z1444 92),(R u63 Z2394 63),Z3901⟩,⟨Z722,(R u98 (R Z1745 u66 66) 98),(R Z2696 u120 120),(R Z3976 u79 79)⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4159,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1254,Z2211,Z3489⟩,⟨Z471,Z1519,(R u112 Z2476 112),(R Z3919 u79 79)⟩,⟨(R u112 Z818 112),Z1791,(R Z2750 u125 125),(R Z3998 u109 109)⟩,⟨Z1053,Z1997,Z3010,Z4074⟩⟩,⟨⟨(R Z298 u66 66),(R u92 (R u82 Z1325 82) 92),Z2252,Z3668⟩,⟨Z548,(R u63 Z1569 63),(R u34 (R u18 Z2557 18) 34),(R Z3936 u120 120)⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),(R Z2805 u120 120),Z4022⟩,⟨(R u82 Z1119 82),(R u112 Z2039 112),(R (R Z3118 u123 123) u128 128),Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,Z4121,Z88,Z88⟩,Z1190,(R Z2115 u109 109),Z3223⟩,⟨Z366,(R u92 Z1428 92),Z2348,Z3849⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 (R u65 Z1694 65) 98),Z2647,Z3960⟩,⟨Z961,(R Z1904 u109 109),Z2932,Z4044⟩⟩,⟨⟨⟨Z176,Z4147,Z176,Z176⟩,(R Z1231 u120 120),Z2170,(R u63 Z3266 63)⟩,⟨(R u1 Z426 1),(R Z1470 u157 157),(R u63 Z2401 63),Z3905⟩,⟨Z778,Z1754,Z2719,(R Z3980 u79 79)⟩,⟨(R u82 Z1009 82),Z1955,Z2978,(R (R Z4061 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4163 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1271,(R Z2221 u123 123),Z3498⟩,⟨Z498,Z1540,(R (R u112 Z2485 112) u128 128),Z3923⟩,⟨(R u112 Z823 112),Z1796,Z2755,(R Z4009 u120 120)⟩,⟨(R Z1071 u93 93),Z2007,Z3017,Z4078⟩⟩,⟨⟨Z309,Z1341,Z2257,Z3694⟩,⟨(R Z564 u79 79),Z1606,(R u98 (R u82 Z2583 82) 98),(R Z3940 u79 79)⟩,⟨(R u82 Z910 82),Z1852,(R u127 Z2849 127),Z4027⟩,⟨Z1129,(R u112 Z2055 112),(R u63 Z3128 63),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4108,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1158,Z2070,(R u63 Z3139 63)⟩,⟨Z320,(R u92 Z1369 92),(R u112 Z2268 112),Z3765⟩,⟨(R (R Z591 u28 28) u140 140),(R (R Z1631 u28 28) u160 160),Z2604,Z3946⟩,⟨Z922,Z1867,Z2874,Z4032⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4127 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1200,(R u34 Z2137 34),(R Z3229 u128 128)⟩,⟨Z384,(R u92 Z1436 92),(R u112 Z2369 112),Z3891⟩,⟨(R Z693 u142 142),(R u98 Z1732 98),Z2665,(R Z3966 u79 79)⟩,⟨Z967,(R u34 Z1917 34),Z2946,Z4049⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4152,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1236,(R (R Z2196 u59 59) u171 171),(R Z3290 u48 48)⟩,⟨(R u65 Z443 65),Z1503,(R u112 Z2462 112),Z3912⟩,⟨Z785,Z1777,Z2727,Z3987⟩,⟨Z1027,(R (R Z1983 u55 55) u167 167),Z2995,Z4066⟩⟩,⟨⟨Z247,(R u18 Z1293 18),Z2231,Z3633⟩,⟨Z517,(R Z1547 u93 93),Z2512,Z3928⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),Z2779,Z4014⟩,⟨(R u82 Z1103 82),Z2015,(R (R (R Z3094 u28 28) u59 59) u188 188),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1180 u95 95),Z2088,(R Z3198 u190 190)⟩,⟨Z342,(R (R Z1393 u95 95) u123 123),(R Z2299 u173 173),Z3799⟩,⟨Z613,(R (R Z1656 u95 95) u128 128),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3951 u109 109)⟩,⟨Z935,Z1877,(R (R Z2881 u55 55) u184 184),Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4131 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1211,(R u98 Z2152 98),(R u63 Z3239 63)⟩,⟨Z402,(R u92 Z1440 92),Z2375,Z3898⟩,⟨Z713,(R u98 Z1739 98),Z2682,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),(R Z4053 u93 93)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4156,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1247,Z2205,Z3325⟩,⟨(R u65 Z450 65),Z1508,(R u112 Z2470 112),Z3916⟩,⟨Z814,Z1782,Z2736,Z3995⟩,⟨Z1039,Z1988,Z3003,Z4071⟩⟩,⟨⟨Z288,(R u82 Z1319 82),Z2243,Z3641⟩,⟨Z530,(R u63 Z1563 63),Z2538,Z3933⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),Z2799,Z4019⟩,⟨(R u82 Z1113 82),Z2030,(R u92 Z3112 92),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1186,Z2106,Z3220⟩,⟨(R Z351 u79 79),(R u92 Z1425 92),Z2336,Z3817⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R Z2644 u123 123),(R Z3957 u120 120)⟩,⟨Z950,Z1894,Z2912,(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z146,Z4144,Z146,Z146⟩,Z1222,(R u98 Z2161 98),(R u127 Z3260 127)⟩,⟨(R u1 Z414 1),(R u92 Z1446 92),(R u63 Z2396 63),(R Z3902 u93 93)⟩,⟨Z723,Z1746,(R Z2699 u120 120),(R (R Z3977 u79 79) u120 120)⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2965,(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4160,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1259,(R Z2217 u123 123),Z3493⟩,⟨Z472,Z1520,(R u112 Z2479 112),Z3920⟩,⟨(R u112 Z819 112),Z1792,(R Z2751 u125 125),Z4005⟩,⟨Z1059,Z2003,Z3013,(R Z4075 u120 120)⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1328 82) 92),(R u112 Z2254 112),Z3689⟩,⟨Z554,(R u63 Z1571 63),(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R u127 Z2843 127),Z4023⟩,⟨(R u82 Z1120 82),(R u112 Z2042 112),(R u63 Z3125 63),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨Z369,(R u92 Z1429 92),Z2349,Z3854⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 (R u65 Z1695 65) 98),Z2652,(R Z3962 u79 79)⟩,⟨Z962,Z1905,(R (R Z2933 u59 59) u185 185),Z4045⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,(R Z1232 u120 120),Z2172,(R u63 Z3268 63)⟩,⟨(R Z429 u137 137),(R Z1471 u157 157),(R u63 Z2402 63),Z3906⟩,⟨Z779,Z1763,(R (R Z2721 u55 55) u181 181),Z3982⟩,⟨(R u92 (R u82 Z1010 82) 92),Z1958,Z2990,(R Z4062 u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4164 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,(R Z2222 u123 123),Z3500⟩,⟨(R Z509 u66 66),Z1541,(R (R u112 Z2486 112) u128 128),(R Z3924 u93 93)⟩,⟨(R Z824 u79 79),Z1798,Z2762,(R Z4010 u120 120)⟩,⟨(R Z1074 u93 93),Z2008,Z3071,Z4080⟩⟩,⟨⟨Z310,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u112 Z2261 112),Z3701⟩,⟨(R (R Z586 u28 28) u140 140),(R (R Z1627 u28 28) u160 160),(R u98 (R u82 Z2586 82) 98),Z3942⟩,⟨(R u82 Z912 82),Z1854,(R u127 Z2850 127),Z4028⟩,⟨(R (R Z1151 u55 55) u151 151),(R Z2060 u120 120),(R u63 Z3135 63),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4109,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),Z2076,(R u63 Z3140 63)⟩,⟨Z329,(R u92 Z1370 92),Z2273,Z3773⟩,⟨(R u92 Z594 92),(R u92 Z1643 92),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3948⟩,⟨Z924,Z1868,Z2876,Z4033⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4128 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,(R u98 Z2145 98),(R u63 Z3232 63)⟩,⟨Z388,(R u92 Z1437 92),(R u112 Z2370 112),Z3895⟩,⟨(R Z694 u142 142),(R u98 Z1735 98),Z2670,(R Z3968 u79 79)⟩,⟨Z970,(R u34 Z1922 34),Z2947,(R Z4050 u93 93)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4153,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1239,Z2197,Z3317⟩,⟨(R u65 Z446 65),Z1504,(R u112 Z2463 112),Z3913⟩,⟨Z788,Z1778,Z2729,Z3988⟩,⟨Z1033,(R (R Z1984 u55 55) u167 167),Z2997,Z4067⟩⟩,⟨⟨Z249,(R u18 Z1297 18),Z2232,Z3635⟩,⟨Z518,(R u63 Z1557 63),Z2513,Z3929⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),Z2787,Z4016⟩,⟨(R u82 Z1107 82),Z2018,(R (R (R Z3095 u28 28) u59 59) u188 188),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4113,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1181 u95 95),Z2093,(R Z3199 u190 190)⟩,⟨Z345,(R u92 Z1421 92),(R Z2300 u173 173),Z3810⟩,⟨Z620,(R u34 (R u1 Z1663 1) 34),Z2623,Z3954⟩,⟨Z936,Z1881,(R (R Z2882 u55 55) u184 184),Z4037⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4132 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R u98 Z2154 98),(R u63 Z3240 63)⟩,⟨Z403,(R u92 Z1441 92),(R Z2380 u109 109),Z3899⟩,⟨Z720,(R u98 Z1740 98),Z2693,(R Z3974 u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R Z218 u133 133),Z4157,(R Z218 u133 133),(R Z218 u133 133)⟩,Z1248,Z2207,Z3328⟩,⟨(R u65 Z452 65),Z1510,(R u112 Z2472 112),Z3917⟩,⟨(R u112 Z816 112),Z1789,(R Z2747 u125 125),Z3996⟩,⟨Z1043,Z1990,Z3004,Z4072⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1322 82),(R Z2244 u48 48),Z3661⟩,⟨Z531,(R u63 Z1566 63),Z2539,Z3934⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R Z2800 u120 120),Z4020⟩,⟨(R u82 Z1114 82),(R Z2032 u48 48),(R u92 Z3113 92),(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1188,(R Z2111 u109 109),Z3221⟩,⟨(R Z352 u79 79),(R u92 Z1426 92),Z2338,Z3823⟩,⟨Z631,(R u98 (R u65 Z1689 65) 98),(R Z2645 u123 123),Z3958⟩,⟨Z951,(R Z1900 u109 109),Z2919,Z4042⟩⟩,⟨⟨⟨Z158,(R Z4145 u120 120),Z158,Z158⟩,Z1225,(R u98 Z2163 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z415 1),Z1465,(R u63 Z2398 63),Z3903⟩,⟨Z735,Z1751,Z2700,(R Z3978 u79 79)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1949 98),Z2966,(R Z4059 u93 93)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4161,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1260,(R Z2219 u123 123),Z3495⟩,⟨Z486,Z1538,(R (R u112 Z2482 112) u128 128),Z3921⟩,⟨(R u112 Z821 112),Z1794,(R Z2752 u125 125),Z4006⟩,⟨Z1065,Z2005,Z3015,Z4076⟩⟩,⟨⟨Z307,(R u92 (R u82 Z1329 82) 92),(R u112 Z2255 112),Z3690⟩,⟨Z558,(R u63 Z1572 63),(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R u127 Z2846 127),(R Z4024 u109 109)⟩,⟨(R u82 Z1121 82),(R u112 Z2046 112),(R u63 Z3126 63),Z4099⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),Z4123,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1192,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z372,(R u92 Z1430 92),(R Z2355 u48 48),Z3866⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u34 Z1720 34),Z2653,(R Z3963 u79 79)⟩,⟨Z963,(R u34 Z1906 34),(R (R Z2934 u59 59) u185 185),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,(R Z1233 u120 120),(R (R Z2191 u59 59) u171 171),(R u63 Z3269 63)⟩,⟨(R u65 Z437 65),(R Z1473 u157 157),(R u127 (R u112 Z2414 112) 127),Z3907⟩,⟨Z780,Z1764,(R (R Z2722 u55 55) u181 181),Z3984⟩,⟨(R u92 (R u82 Z1011 82) 92),Z1959,Z2991,(R Z4063 u93 93)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1282 u93 93),Z2223,Z3553⟩,⟨(R Z510 u66 66),Z1542,(R (R u112 Z2487 112) u128 128),Z3925⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2767,Z4011⟩,⟨Z1076,Z2009,Z3088,Z4081⟩⟩,⟨⟨Z315,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u112 Z2262 112),Z3729⟩,⟨(R Z587 u140 140),(R (R Z1628 u28 28) u160 160),(R u98 (R u82 Z2587 82) 98),Z3943⟩,⟨(R u82 Z914 82),Z1860,(R u127 Z2852 127),Z4029⟩,⟨(R (R Z1153 u55 55) u151 151),Z2064,(R u63 Z3136 63),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4110 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1177 u95 95),Z2077,Z3177⟩,⟨Z330,(R u92 Z1375 92),Z2293,Z3774⟩,⟨(R u92 Z597 92),(R u92 Z1644 92),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3949⟩,⟨Z926,Z1872,Z2879,(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4129 u109 109) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨Z400,(R u92 Z1438 92),(R u112 Z2371 112),Z3896⟩,⟨(R Z695 u142 142),(R u98 Z1736 98),Z2673,(R Z3969 u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),Z2948,(R Z4051 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4154 u120 120),Z194,Z194⟩,Z1241,Z2198,Z3318⟩,⟨(R u65 Z447 65),Z1506,(R u112 Z2465 112),(R Z3914 u120 120)⟩,⟨Z789,Z1780,Z2730,Z3992⟩,⟨Z1037,Z1985,Z2998,Z4068⟩⟩,⟨⟨Z261,(R u18 Z1306 18),Z2233,Z3637⟩,⟨Z519,(R u63 Z1560 63),Z2525,(R Z3930 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2788,Z4017⟩,⟨(R u82 Z1108 82),Z2021,(R (R (R Z3096 u28 28) u59 59) u188 188),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4114 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,Z2094,(R Z3200 u190 190)⟩,⟨(R Z348 u79 79),(R u92 Z1423 92),(R Z2302 u173 173),Z3813⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),(R Z2641 u123 123),Z3955⟩,⟨Z937,Z1882,(R (R Z2883 u55 55) u184 184),Z4038⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,Z1214,(R u98 Z2157 98),(R u63 Z3246 63)⟩,⟨Z404,(R u92 Z1442 92),Z2382,Z3900⟩,⟨Z721,(R u98 Z1742 98),(R Z2695 u120 120),(R Z3975 u79 79)⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),(R (R Z4055 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4158 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1251,Z2209,Z3488⟩,⟨Z460,Z1516,(R u112 Z2474 112),Z3918⟩,⟨Z817,Z1790,(R Z2748 u125 125),(R Z3997 u109 109)⟩,⟨Z1052,Z1991,Z3007,Z4073⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),(R u112 Z2250 112),Z3665⟩,⟨Z541,(R u63 Z1568 63),(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨(R u82 Z902 82),(R u98 Z1838 98),(R Z2802 u120 120),Z4021⟩,⟨(R u82 Z1115 82),(R Z2037 u48 48),(R u92 Z3117 92),(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4120 u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1189,(R Z2112 u109 109),Z3222⟩,⟨Z353,(R u92 Z1427 92),Z2339,Z3847⟩,⟨Z634,(R u98 (R u65 Z1692 65) 98),(R Z2646 u123 123),Z3959⟩,⟨Z952,(R Z1903 u109 109),Z2922,Z4043⟩⟩,⟨⟨⟨Z159,(R Z4146 u120 120),Z159,Z159⟩,(R Z1230 u120 120),Z2166,(R u63 Z3265 63)⟩,⟨(R u1 Z421 1),(R Z1469 u157 157),(R u63 Z2399 63),Z3904⟩,⟨Z777,Z1752,Z2709,(R Z3979 u79 79)⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z2977,(R Z4060 u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4162 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1265,(R Z2220 u123 123),Z3496⟩,⟨Z497,Z1539,(R (R u112 Z2484 112) u128 128),Z3922⟩,⟨(R u112 Z822 112),Z1795,Z2753,Z4008⟩,⟨(R Z1070 u93 93),Z2006,Z3016,Z4077⟩⟩,⟨⟨Z308,(R u82 Z1332 82),(R u112 Z2256 112),Z3691⟩,⟨(R Z559 u79 79),(R u63 Z1573 63),(R u98 (R u82 Z2577 82) 98),Z3939⟩,⟨(R u82 Z909 82),Z1850,(R u127 Z2847 127),Z4026⟩,⟨Z1126,(R u112 Z2052 112),(R u63 Z3127 63),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4125 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1197,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z378 u136 136),(R u92 Z1432 92),(R u112 Z2367 112),Z3868⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z2654,(R Z3964 u79 79)⟩,⟨Z964,(R u34 Z1911 34),(R (R Z2935 u59 59) u185 185),Z4047⟩⟩,⟨⟨⟨Z186,Z4150,Z186,Z186⟩,(R Z1234 u120 120),(R (R Z2193 u59 59) u171 171),(R u63 Z3271 63)⟩,⟨(R u65 Z440 65),Z1500,(R u127 (R u112 Z2416 112) 127),(R Z3908 u109 109)⟩,⟨Z782,Z1765,(R (R Z2724 u55 55) u181 181),(R Z3985 u93 93)⟩,⟨Z1023,(R (R Z1979 u55 55) u167 167),Z2992,(R Z4064 u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1283 u93 93),Z2226,Z3559⟩,⟨Z512,Z1545,Z2488,Z3926⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2768,Z4012⟩,⟨(R u18 Z1087 18),Z2010,(R (R Z3092 u59 59) u188 188),Z4082⟩⟩,⟨⟨Z318,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u112 Z2266 112),Z3745⟩,⟨(R (R Z588 u28 28) u140 140),(R (R Z1629 u28 28) u160 160),Z2594,Z3944⟩,⟨(R u82 (R Z916 u66 66) 82),Z1862,(R Z2855 u120 120),(R Z4030 u120 120)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2065,(R u63 Z3137 63),(R Z4104 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
