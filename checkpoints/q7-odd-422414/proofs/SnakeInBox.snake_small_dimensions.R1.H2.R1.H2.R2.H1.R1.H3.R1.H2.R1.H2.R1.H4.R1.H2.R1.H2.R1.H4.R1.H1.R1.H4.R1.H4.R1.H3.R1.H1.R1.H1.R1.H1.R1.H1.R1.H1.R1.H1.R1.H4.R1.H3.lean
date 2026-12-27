import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1238581 : Store4 := (node (node (node (node (node (lf 1138823) (lf 53332488618016) (lf 1138823) (lf 1138823)) (node (lf 123708011454609) (lf 134706483601589) (lf 123708011454609) (lf 123708011454609)) (node (lf 133602945179827) (lf 1491030) (lf 133602945179827) (lf 133602945179827)) (lf 129206509478091)) (node (node (lf 13624270987) (lf 1908965) (lf 13624270987) (lf 13624270987)) (node (lf 127005875314855) (lf 68726725247036) (lf 127005875314855) (lf 127005875314855)) (node (lf 12282380438) (lf 1523836) (lf 12282380438) (lf 12282380438)) (lf 999912930287337614)) (node (node (lf 12013723795) (lf 15638012073) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649227) (lf 12483526684) (lf 102816082649227) (lf 102816082649227)) (node (lf 103916399665309) (lf 1015898) (lf 103916399665309) (lf 103916399665309)) (lf 14832804051)) (node (node (lf 102814874558611) (lf 15839592656) (lf 102814874558611) (lf 102814874558611)) (node (lf 96768768688270) (lf 1597614) (lf 96768768688270) (lf 96768768688270)) (lf 1745097) (lf 136903762026649))) (node (node (node (lf 1204363) (lf 123709890896033) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 2039929) (lf 1466531) (lf 1466531)) (node (lf 133602945163411) (lf 15704965226) (lf 133602945163411) (lf 133602945163411)) (lf 1053954476615417994)) (node (node (lf 7453250302387237781643) (lf 56631426072614) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6715398561535624495238) (lf 3318163) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138001394393267) (lf 1572954) (lf 138001394393267) (lf 138001394393267)) (lf 14027448521)) (node (node (lf 14161436819) (lf 130307900334283) (lf 14161436819) (lf 14161436819)) (node (lf 6862972516324592599178) (lf 10469998620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 851282596235411612) (lf 48384350765126)) (node (node (lf 221207) (lf 1990771) (lf 221207) (lf 221207)) (node (lf 97318524526737) (lf 15033811040) (lf 97318524526737) (lf 97318524526737)) (lf 56630687948871) (lf 50583642456090))) (node (node (node (lf 873787397950750854) (lf 1859683) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1482921) (lf 16712007896) (lf 1482921) (lf 1482921)) (node (lf 8929061900174174208146) (lf 1573050) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15906513101)) (node (node (lf 96216999387275) (lf 127558852591782) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879653543) (lf 12214992912) (lf 11879653543) (lf 11879653543)) (node (lf 1126003273486450858) (lf 15705047146) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 14027432081)) (node (node (lf 100615582834823) (lf 1126029664987136170) (lf 100615582834823) (lf 100615582834823)) (node (lf 12684992683) (lf 1523875) (lf 12684992683) (lf 12684992683)) (lf 12953551008) (lf 1777753)) (node (node (lf 2214830097) (lf 1126034063570518194) (lf 2214830097) (lf 2214830097)) (node (lf 12953460911) (lf 15704899690) (lf 12953460911) (lf 12953460911)) (lf 14027399367) (lf 53332555816989))) (node (node (node (lf 13355901063) (lf 8634112179769926238370) (lf 13355901063) (lf 13355901063)) (node (lf 1026919682631073954) (lf 16846250171) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1098981675319574676) (lf 15033909344) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 999913480378728646)) (node (node (lf 927820697673220230) (lf 16712016103) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816082665643) (lf 12483493912) (lf 102816082665643) (lf 102816082665643)) (node (lf 1548349) (lf 13826023502) (lf 1548349) (lf 1548349)) (lf 63228026216531)) (node (node (lf 88520954929301) (lf 15906726093) (lf 88520954929301) (lf 88520954929301)) (node (lf 15906349229) (lf 1491118) (lf 15906349229) (lf 15906349229)) (lf 1728707) (lf 53332287348761)) (node (node (lf 106113677893785) (lf 2007157) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953460881) (lf 1523894) (lf 12953460881) (lf 12953460881)) (lf 15638077641) (lf 15034212558)))) (node (node (node (node (lf 1204359) (lf 53332220182560) (lf 1204359) (lf 1204359)) (node (lf 1008894837687255184) (lf 136905641074869) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 133603213615283) (lf 1491034) (lf 133603213615283) (lf 133603213615283)) (lf 129206375243915)) (node (node (lf 11476885643) (lf 1941733) (lf 11476885643) (lf 11476885643)) (node (lf 127004935774343) (lf 2056415) (lf 127004935774343) (lf 127004935774343)) (node (lf 12282282134) (lf 1597632) (lf 12282282134) (lf 12282282134)) (lf 1712209)) (node (node (lf 14161207443) (lf 9150634525732254580904) (lf 14161207443) (lf 14161207443)) (node (lf 129205167055019) (lf 12886179868) (lf 129205167055019) (lf 129205167055019)) (node (lf 103916399599773) (lf 15033401440) (lf 103916399599773) (lf 103916399599773)) (lf 16443416787)) (node (node (lf 102814874558603) (lf 15839592624) (lf 102814874558603) (lf 102814874558603)) (node (lf 96768768655502) (lf 13825851470) (lf 96768768655502) (lf 96768768655502)) (lf 1745101) (lf 136904298930377))) (node (node (node (lf 1335435) (lf 123709622460577) (lf 1335435) (lf 1335435)) (node (lf 1859747) (lf 136905574121688) (lf 1859747) (lf 1859747)) (node (lf 133603213598867) (lf 16241836146) (lf 133603213598867) (lf 133603213598867)) (lf 1679437)) (node (node (lf 918828892453732493) (lf 128108608413863) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8486285992611741450374) (lf 3309923) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103916399583387) (lf 15033958496) (lf 103916399583387) (lf 103916399583387)) (lf 15101206735)) (node (node (lf 1237015) (lf 130307900334251) (lf 1237015) (lf 1237015)) (node (lf 8633859947400709554314) (lf 1425443) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 864795044384964764) (lf 48384350765078)) (node (node (lf 17593931055118) (lf 63228495937586) (lf 17593931055118) (lf 17593931055118)) (node (lf 11879702701) (lf 1425509) (lf 11879702701) (lf 11879702701)) (lf 127007486173319) (lf 50583642390554))) (node (node (node (lf 10134610055) (lf 63229100089443) (lf 10134610055) (lf 10134610055)) (node (lf 1876137) (lf 136905574121688) (lf 1876137) (lf 1876137)) (node (lf 12685058227) (lf 1597626) (lf 12685058227) (lf 12685058227)) (lf 1695823)) (node (node (lf 113811198713999) (lf 127008761233574) (lf 113811198713999) (lf 113811198713999)) (node (lf 15637749927) (lf 12886081552) (lf 15637749927) (lf 15637749927)) (node (lf 1126003273486450842) (lf 16241918066) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15101206729)) (node (node (lf 819738705199775878) (lf 1126029664986939562) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 15906218155) (lf 1573027) (lf 15906218155) (lf 15906218155)) (lf 12953452704) (lf 53332287348821)) (node (node (lf 2214797329) (lf 1126034063570387122) (lf 2214797329) (lf 2214797329)) (node (lf 11879702673) (lf 16241770610) (lf 11879702673) (lf 11879702673)) (lf 14564270279) (lf 68725718605853))) (node (node (node (lf 13356032135) (lf 8929260084949279064226) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 68727262249052) (lf 100617059377319) (lf 100617059377319)) (node (lf 100617327796375) (lf 1876154) (lf 100617327796375) (lf 100617327796375)) (lf 936862535504150670)) (node (node (lf 114909770817679) (lf 15638257833) (lf 114909770817679) (lf 114909770817679)) (node (lf 129204361732267) (lf 12886147096) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115557187765) (lf 1876163) (lf 106115557187765) (lf 106115557187765)) (lf 133604958691475)) (node (node (lf 119307817394327) (lf 15906726061) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524510375) (lf 1523886) (lf 97318524510375) (lf 97318524510375)) (lf 1859779) (lf 66526426882073)) (node (node (lf 123708011454621) (lf 68727597867123) (lf 123708011454621) (lf 123708011454621)) (node (lf 1466419) (lf 1573046) (lf 1466419) (lf 1466419)) (lf 15638143177) (lf 1843297)))) (node (node (node (node (lf 1335431) (lf 123710025179297) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 1103514964915290292) (lf 1368227) (lf 1368227)) (node (lf 102816619585683) (lf 15033876576) (lf 102816619585683) (lf 102816619585683)) (lf 129206509461643)) (node (node (lf 13624369291) (lf 2007269) (lf 13624369291) (lf 13624369291)) (node (lf 100617059360903) (lf 2048222) (lf 100617059360903) (lf 100617059360903)) (node (lf 100617260679318) (lf 13825998926) (lf 100617260679318) (lf 100617260679318)) (lf 53331750412305)) (node (node (lf 12013756563) (lf 1925227) (lf 12013756563) (lf 12013756563)) (node (lf 129204361715851) (lf 10469720092) (lf 129204361715851) (lf 129204361715851)) (node (lf 106115557138589) (lf 16644874360) (lf 106115557138589) (lf 106115557138589)) (lf 16443449557)) (node (node (lf 85772310036618) (lf 15839396016) (lf 85772310036618) (lf 85772310036618)) (node (lf 96218677297294) (lf 1425494) (lf 96218677297294) (lf 96218677297294)) (lf 1026937276964864194) (lf 136904298930329))) (node (node (node (lf 1335443) (lf 1013431976714764496) (lf 1335443) (lf 1335443)) (node (lf 1417379) (lf 16712106216) (lf 1417379) (lf 1417379)) (node (lf 6863008549520194945170) (lf 16644489336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027432139)) (node (node (lf 1171471) (lf 127558852821190) (lf 1171471) (lf 1171471)) (node (lf 8486322021408760414342) (lf 3309929) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 138001394393259) (lf 1876160) (lf 138001394393259) (lf 138001394393259)) (lf 14027448465)) (node (node (lf 5838675991) (lf 138004616011979) (lf 5838675991) (lf 5838675991)) (node (lf 8633913990596238000266) (lf 1425571) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 106115557105825) (lf 48384350666774)) (node (node (lf 1318945) (lf 138005152948403) (lf 1318945) (lf 1318945)) (node (lf 106114751783081) (lf 1876142) (lf 106114751783081) (lf 106114751783081)) (lf 927851487757353094) (lf 50033282596890))) (node (node (node (lf 11208351879) (lf 106994141370980030466244642) (lf 11208351879) (lf 11208351879)) (node (lf 1482925) (lf 16846315755) (lf 1482925) (lf 1482925)) (node (lf 16443154611) (lf 13825949774) (lf 16443154611) (lf 16443154611)) (lf 43985767284750)) (node (node (lf 113811198697611) (lf 1908841) (lf 113811198697611) (lf 113811198697611)) (node (lf 15637815465) (lf 11678187544) (lf 15637815465) (lf 15637815465)) (node (lf 1126003273486385306) (lf 16644571256) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 15101206673)) (node (node (lf 83573018345606) (lf 1126029114627145898) (lf 83573018345606) (lf 83573018345606)) (node (lf 12685025453) (lf 1597603) (lf 12685025453) (lf 12685025453)) (lf 1630403) (lf 53332287348809)) (node (node (lf 6509830169) (lf 9224471048769685307570) (lf 6509830169) (lf 6509830169)) (node (lf 12953460909) (lf 16644423800) (lf 12953460909) (lf 12953460909)) (lf 15638012103) (lf 68725987057693))) (node (node (node (lf 10403045515) (lf 8929278099347788546210) (lf 10403045515) (lf 10403045515)) (node (lf 96218610196615) (lf 68727262249020) (lf 96218610196615) (lf 96218610196615)) (node (lf 100617260679318) (lf 15436562534) (lf 100617260679318) (lf 100617260679318)) (lf 999913480378728590)) (node (node (lf 10134659219) (lf 136904835915977) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431499) (lf 11678220316) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115557187757) (lf 15369617486) (lf 106115557187757) (lf 106115557187757)) (lf 116562394103954)) (node (node (lf 1269787) (lf 1067481769849749676) (lf 1269787) (lf 1269787)) (node (lf 96218744414351) (lf 1573038) (lf 96218744414351) (lf 96218744414351)) (lf 11953940565911115726914) (lf 66526963769369)) (node (node (lf 106113677861009) (lf 136905641320661) (lf 106113677861009) (lf 106113677861009)) (node (lf 102816619602099) (lf 1597622) (lf 102816619602099) (lf 102816619602099)) (lf 1663051) (lf 53332488683600)))) (node (node (node (node (lf 1597575) (lf 123710025113761) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1117027413064843444) (lf 1400995) (lf 1400995)) (node (lf 133603213631667) (lf 1876150) (lf 133603213631667) (lf 133603213631667)) (lf 927853687049044106)) (node (node (lf 13624500363) (lf 57181517660230) (lf 13624500363) (lf 13624500363)) (node (lf 127005875364007) (lf 3293509) (lf 127005875364007) (lf 127005875364007)) (node (lf 103916399648939) (lf 1572950) (lf 103916399648939) (lf 103916399648939)) (lf 14027448525)) (node (node (lf 14161240211) (lf 58830449360938) (lf 14161240211) (lf 14161240211)) (node (lf 129205167022219) (lf 123155772080156) (lf 129205167022219) (lf 129205167022219)) (lf 106115557073053) (lf 9003002018649834406036)) (node (node (lf 270359) (lf 15570960560) (lf 270359) (lf 270359)) (node (lf 106114751783085) (lf 1425498) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 1008925627771322520))) (node (node (node (lf 1597587) (lf 1013430876934635680) (lf 1597587) (lf 1597587)) (node (lf 1417385) (lf 16712106200) (lf 1417385) (lf 1417385)) (node (lf 8929043885775664726162) (lf 1491068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15906480331)) (node (node (lf 5301739535) (lf 127558852821158) (lf 5301739535) (lf 5301739535)) (node (lf 7046766631) (lf 11678122000) (lf 7046766631) (lf 7046766631)) (node (lf 846779546229620890) (lf 15436611686) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101206733)) (node (node (lf 100615582834835) (lf 1126029664987136202) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686315) (lf 1491107) (lf 11879686315) (lf 11879686315)) (lf 12953551024) (lf 47834259308566)) (node (node (lf 2214830105) (lf 1126034063570518226) (lf 2214830105) (lf 2214830105)) (node (lf 11879702697) (lf 15436464230) (lf 11879702697) (lf 11879702697)) (lf 1035937878814244998) (lf 68725987057755))) (node (node (node (lf 11208417415) (lf 133606435250403) (lf 11208417415) (lf 11208417415)) (node (lf 1876141) (lf 16846315707) (lf 1876141) (lf 1876141)) (node (lf 16443220149) (lf 1523798) (lf 16443220149) (lf 16443220149)) (lf 43435675926542)) (node (node (lf 113811198697607) (lf 13282196222757233557544) (lf 113811198697607) (lf 113811198697607)) (node (lf 1400875) (lf 12215058456) (lf 1400875) (lf 1400875)) (node (lf 1126002723126591642) (lf 1572988) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1728595)) (node (node (lf 1253401) (lf 1941613) (lf 1253401) (lf 1253401)) (node (lf 15906250925) (lf 13825761358) (lf 15906250925) (lf 15906250925)) (lf 1663171) (lf 66526963769431)) (node (node (lf 6509830161) (lf 1126033512673722546) (lf 6509830161) (lf 6509830161)) (node (lf 12953460905) (lf 1425532) (lf 12953460905) (lf 12953460905)) (lf 14564335817) (lf 15101321423))) (node (node (node (lf 11476787339) (lf 1876195) (lf 11476787339) (lf 11476787339)) (node (lf 100616656707719) (lf 68727262117948) (lf 100616656707719) (lf 100616656707719)) (node (lf 12282380454) (lf 16644522104) (lf 12282380454) (lf 12282380454)) (lf 999913480378695822)) (node (node (lf 10403111059) (lf 16712016041) (lf 10403111059) (lf 10403111059)) (node (lf 129204227498123) (lf 12215091228) (lf 129204227498123) (lf 129204227498123)) (node (lf 106115557187741) (lf 15033172058) (lf 106115557187741) (lf 106115557187741)) (lf 14564368595)) (node (node (lf 6107144219) (lf 15906513073) (lf 6107144219) (lf 6107144219)) (node (lf 96768768688294) (lf 1425475) (lf 96768768688294) (lf 96768768688294)) (lf 1679561) (lf 136904298930389)) (node (node (lf 123708011454617) (lf 136905641320629) (lf 123708011454617) (lf 123708011454617)) (node (lf 100617462112403) (lf 13825917006) (lf 100617462112403) (lf 100617462112403)) (lf 58829979639883) (lf 53332488683552)))))
set_option maxRecDepth 65536 in
private def p1238581 : Prog := (q (q (q (q (q (q (q (q (w 0xd1e0d081710339 0x48a1a4c0c301c9 0x421a5c051014a 0x94a1a6c0890216) (w 0x96c1a7c0e10042 0x8ba1a8c0bb01d6 0x3c40a94353814e 0xd140f2829286ab)) (q (w 0x42149c221044a 0x42030c06100c6 0x42169c32305a6 0x37a168c31305a2) (w 0xb3c0084313814e 0x75c18642cf85fa 0x39217ec3050602 0x392180c0c1006a))) (q (q (w 0x30c1294345803a 0x3c40a743578532 0xd6e10b825086b3 0x2621aec1f70549) (w 0xa3c1488117016a 0x22408f435f81aa 0x794149835f010a 0x1fc0a881530512)) (q (w 0xa4e0aa816e83cb 0x8c21afc113023d 0x29c0724231814e 0xd8e0dc833286c3) (w 0x4d21b2c2970652 0xd1615180c1068a 0xd9e16682e10021 0xb5e19c82d70021)))) (q (q (q (w 0xce601a80c101c1 0x99a055c0850155 0x5e412143698166 0x4420bcc26504c6) (w 0x38a136c11504da 0x4c21b5c09b01da 0xa321b6c13b01fa 0x4821b7c221044a)) (q (w 0xdce0278371820a 0x5de0bb817b04cd 0x5ee17281d705e9 0xb1c1a181f3067d) (w 0x34406c8252858f 0x976111825c867f 0x6840ce81710525 0xd0e109824682e3))) (q (q (w 0x86a1bac1a902c9 0x95210dc08b043e 0x3821bbc023004a 0x3821bcc0d101aa) (w 0x6ac10640b18162 0x99405a8242841b 0x78c0b2437b84c2 0xd0e1a1832e83c7)) (q (w 0x6621bec28f0669 0x6cc0b241998356 0xe06083812486ff 0x8621c1c107026d) (w 0x5cc0b64219843e 0xa5c083827682e7 0xe1e07b8262870b 0x78a0ccc1f70331))))) (q (q (q (q (w 0x6bc1bf41e383be 0x5fc02f81ea86ff 0x45408b81308713 0xe3614b82a48717) (w 0x9c2058c0b101c9 0xa44143438f820e 0x6f41378277022a 0x5b40b9816102ea)) (q (w 0x2620b9c217052a 0xe4e140839184b6 0xe4c13881010721 0xe46059829502ca) (w 0xa1a1cac2e10379 0xe541378277022a 0x2a41c88161047a 0xb3411682330166))) (q (q (w 0x85c14a82e105da 0x8f60f7829a82c3 0x6140c1817302c1 0xb84176825504a2) (w 0x5860048217052a 0x7320b9c0f902a5 0x7bc17b41838096 0xe4603a829b83fe)) (q (w 0xe5603b81ad055d 0x1dc157817305b9 0x7ec0fc417380da 0xa54063838283f7) (w 0xe5e11d822e8707 0x2fc14080990142 0xb3410b816104de 0xb6a05fc29505da)))) (q (q (q (w 0xe6616c81618706 0x9f4139810705b5 0x80c174439b852a 0x5ec1ca81a303ee) (w 0x7dc0cd82e90736 0x1fc02a419b803a 0x3dc0a98121072b 0xa0419f814b0132)) (q (w 0x18408382730262 0x7ec17482db052a 0x2417082ed059a 0x5bc1cc819b0046) (w 0x18616c80bf05c2 0x43409a81390539 0xa0417b8161059a 0x924137827704f2))) (q (q (w 0x240308027004a 0x4da030c257052a 0xa541a682770496 0x4360fa81fe817f) (w 0x2fe17080bf05b5 0x2fc0b0c03f0241 0x18400882d90212 0xb9a030c2cd05c2)) (q (w 0x78417482b50722 0x9f414781d103c6 0x2fe0b182e105da 0x42613c823d05ed) (w 0x5ec17381730535 0x2620b7c1f705d2 0x27c0988281067e 0x41c1c0824b04e6)))))) (q (q (q (q (q (w 0x60c0cdc295070a 0x60e16d82ed059a 0xad4028819b05b5 0xbb4166818303b6) (w 0xb8c172816905b2 0x18405f82f502de 0x424174405185de 0xb84173818703ee)) (q (w 0x144124826f02c6 0x1840008257052a 0x264051839680a3 0x28c04783928147) (w 0xa5410b826f0502 0xbb4166806100a2 0x18614a82a480a3 0x31c1a6405180a2))) (q (q (w 0x2fe0d181fc8147 0x42615e81f303d5 0x28e00f80a30191 0x47c09080170155) (w 0xb6c08382d882df 0x66e12c81648307 0x14617682e100a2 0xa3a0fdc1ef017d)) (q (w 0x9640b281c3037e 0x8f602882ed05c2 0x9260bd817303fd 0xbdc17381ef047a) (w 0x83c12f8152847b 0x76c15a82dd00fe 0x5a414782f50392 0x8f417481f705c6)))) (q (q (q (w 0x70c0df8061036e 0x9640b282e50382 0xbbc02882ed05c2 0x32606482548393) (w 0x8b4117801b02d9 0x8b611c828a841f 0x61412a80a30339 0x28e10b82950022)) (q (w 0x5ac1198015033d 0x322051c2170146 0x2a411940c9830e 0x40c064800102da) (w 0x83c11d80990202 0x7ea064c217052a 0x83405182e902f6 0xbdc12d82e1059a))) (q (q (w 0xba40f782488147 0x8b406480a303ee 0x70c0e082e704e2 0xbdc0b281bb037e) (w 0xbb4166825b04b2 0x85c028829505c2 0x1d40ff40518392 0x8a4057823680eb)) (q (w 0x74414740a3844e 0x2640b9827f03fe 0x984132823f019e 0xa540c081a704a6) (w 0xb840b282f703de 0x2be16682ed00a2 0x69415780f905b9 0x7bc05f826503fa))))) (q (q (q (q (w 0x32602882f705d2 0xaac15682150145 0x74c0ae82a70552 0xb940b480c903aa) (w 0xb7c17480af05c6 0x91413482eb0596 0x594144818b05de 0x542051c2ed05c2)) (q (w 0x9cc1478113040a 0xb7407a809904fe 0x6bc1308265047e 0x14414a82cd0146) (w 0x18417682e102ca 0xbdc0f782008147 0x6c417482af00ee 0x28c1bd81a306fe))) (q (q (w 0xbb4170816500a2 0xabc017819480ef 0x1de03b82e68147 0x7440f080750569) (w 0x1dc13e81ef051e 0x8d40b4822680eb 0x78c0fb828b05c6 0xb84176807505d2)) (q (w 0x9f4137821102c6 0xb94030829500ee 0x1d617382f705de 0xb7203bc0bf06f5) (w 0x68c05140af80fe 0x5a41bd80a3836a 0xbbc17681f705c6 0xb9c0f78076817f)))) (q (q (q (w 0xbdc05f82e902f6 0x1d403082ed05ca 0x60c13b407580a2 0x1d614a8075042e) (w 0x47a03bc05f03d1 0xdea05fc121002e 0xb8c0b480a3051e 0x14414a82a503ee)) (q (w 0x5940e181bf05de 0xb9403a82ed05c2 0x3260ad821a8147 0x44207cc08b0431) (w 0x21405441018112 0x40e0ac81bc8153 0x872088c2250509 0x5540b6408b8116))) (q (q (w 0x43e044810e82ab 0x32a066c0870199 0x55c0c340cb810e 0x2b604280ac82bb) (w 0x6220b5c225050d 0x884121415782ae 0x5ce044826c82db 0x420bdc29506b5)) (q (w 0x21c0084085810a 0x2260448010810f 0x262008c08d0021 0x2c04c4005800a) (w 0x3600680988017 0x3e2046c2d50131 0x87c045409982b6 0x23619d808c8117))))))) (q (q (q (q (q (q (w 0x2d4055812505b1 0x1240d7826504c2 0x14408180030086 0x28e051816300ea) (w 0x8cc05981210151 0xc021804902aa 0x83c0ae81630206 0x93c013806103ee)) (q (w 0x1d4051821702f6 0x126170829500a2 0xb6a03ac29705b5 0x1404440a3871a) (w 0x34406540a98016 0x2402381370266 0x3e60bf81ec808f 0x55613881c304ed))) (q (q (w 0xb6c13b80470205 0x7cc1c440478306 0x17409f81088207 0x91c05b81370262) (w 0xb740aa81098422 0xbc40bf82db0306 0xa8c17082ed02ca 0x28c17381f705c6)) (q (w 0xb72051c2f70092 0x60c02382db0212 0xb8c02482f102fe 0x28c0b182a503ee) (w 0x340028366808f 0x6dc13940498016 0x35405a80488147 0x1d402382f68213)))) (q (q (q (w 0x2c1b3404785ce 0x6e403b4075800a 0x1340e5416385ca 0x2bc026c2b503b6) (w 0x3dc03a417b8372 0x4f409d837302a6 0xb6402682ed02a2 0x6e417282dd05b6)) (q (w 0x11c17982f505ca 0xbcc0bd82e4809b 0xb9c17a804d008e 0x1d602f806a809b) (w 0x54c0a882830211 0xbb416e8291051e 0xbb40b2804d03be 0x7cc03b404d85c2))) (q (q (w 0xb7403d82bd00ef 0x6e4172410985ce 0x13402382f30212 0x122023c2f705ce) (w 0x44c087404d85da 0x47a084c137026a 0x7d41004165820e 0x50407e813282f7)) (q (w 0x61608b81108303 0x53a0c3c1070265 0x41c0b74189827a 0x8fc11c80aa82df) (w 0x62e08b81328157 0xdd20cac27b053d 0x3dc02641b1834e 0x6f611d8386836b))))) (q (q (q (q (w 0x9aa085c10b026d 0x6e40e541bf81f6 0x70e0f881ea8383 0xb6a0dac0f50369) (w 0x60c17941c9827e 0x60c08f82d883a7 0x5c02180848307 0x77e060813483ab)) (q (w 0xb3a0eec1dd0619 0x786183800d0016 0x7820f1c1f103d1 0x3cc07041e1800a) (w 0x7ee07580e083db 0x5720c6c18d02ad 0x7f612a8251031e 0x2b20f0c30703c1))) (q (q (w 0x4ec0f040ad8166 0x11409841e1827a 0x3ac0bc4045826a 0x6fc09241ff811e) (w 0x354089814a824b 0x22602080888297 0x4220c6c18d033d 0x29c09141098182)) (q (w 0x3d607a8188833f 0xa4a0cdc1770335 0x79418f417582ea 0xae417c83110632) (w 0x2c00282d0837f 0x5fc0f541e58636 0x21c04280de840b 0x836046800b000a)))) (q (q (q (w 0x43a0f2c00d03c9 0x43e09a812f052e 0xb4a106c00d0419 0x304002820f801a) (w 0x83a108c32d0172 0x83e19680050016 0x65210ac1b9064d 0x64412e421983ea)) (q (w 0x37a10dc26304ce 0x694100421d825a 0x87e0f981948403 0x89e1978169064d) (w 0x7be0f781f10591 0x7f20d2c1a502f5 0x7d41a041f18532 0x32a0f7c1ef058a))) (q (q (w 0x30c0f840cb8532 0x28e13c80a283e3 0xc0a0f7c1ef058d 0x5c07141fd83e6) (w 0x8b604482298026 0x4ca117c123023e 0x45408b838b0046 0x35c06f41158546)) (q (w 0xd6416c423581a6 0x76c15c423781fa 0x7c06f41db863e 0x47c0208100803f) (w 0x3141a741018246 0x7e00f80e2818b 0x86c14681c50335 0x4a408f419b8522)))))) (q (q (q (q (q (w 0x87417c41018202 0x38a094c10105b2 0xd1a10ec0b50166 0x86a0abc15f02ae) (w 0x3040444239847e 0x22a11dc133026a 0x5640ea408b82b6 0x42e14b810a82b3)) (q (w 0x8e2054c00d0151 0x9c0ae415b811e 0x2a2013c24f04a2 0x25c0ff408d811a) (w 0x2a60048108812f 0x80a084c113046d 0x35c0c4415d85fa 0x79618d81e483ab))) (q (q (w 0x5560aa816b04e1 0x6e00d822b0159 0x88406c820d0099 0x332056c26704ca) (w 0x33606f801f01a6 0x34e0a7835f0291 0x4820a4c15f04b9 0x44e106814f0226)) (q (w 0x98a0afc379029d 0x25a0b5c2210446 0x25e06c80d10626 0x972068c0130245) (w 0x1860c8820700c2 0x47a0a4c14902d9 0x3fc08f416d8112 0x2041ae803881ff)))) (q (q (q (w 0xfc03240038006 0x2cc14c821a8323 0x47a0ffc0df026e 0x80e04d80df024e) (w 0x4ec006809b023d 0x3c40b5814f027a 0x47c04d81e48443 0x1041ac8145028e)) (q (w 0xc82111c0410442 0x76411182c1021a 0xae418b806d0632 0x88e02780410442) (w 0x37c06680bb01a5 0x97205dc0f104ca 0xa9412680cd831e 0x5a418a81f70332))) (q (q (w 0x5d41ac81cd01b2 0x99405d80a7063a 0x3c4114804b04ce 0x45c1ac40d3862e) (w 0x71c0af836b03ca 0x824105837f0072 0x204078816b0356 0xa3c08b80ac831f)) (q (w 0x26c0e881db06b2 0x1ec0c780bb01a6 0x13c11083170446 0x2400780f10452) (w 0xf601e80430082 0x7fc10e812d0005 0x3c41ac818903c2 0x3c413380038012))))) (q (q (q (q (w 0x1d4181404385f2 0x6ac17f807b805e 0x12c04082b10086 0xf40368041007e) (w 0x30c0ad815c8087 0xd640c481e103fe 0x10401f80f10346 0x10c18282f900da)) (q (w 0x432020c03d057e 0x784187823f05fa 0x432040c30506b2 0x784187823f03ba) (w 0x20413340bb86b2 0x3c415f80430082 0x10601e82f900da 0x104021c13f06b1))) (q (q (w 0xc6201ec03d05f2 0xe54160806d02f6 0x51c05683210346 0x8a404a808f027a) (w 0xd5401e835901e2 0x3c411483948083 0x152040c355007a 0x432069c0f10452)) (q (w 0xc5c147831f03ae 0x20418c80d300b6 0x45c0a282c10642 0xb4400f809b03ca) (w 0xd64078822900da 0x2060208355007a 0x20409d82030419 0x3c40b583590082)))) (q (q (q (w 0xac403d82be8083 0xce403e807905fe 0x10417c82cf00a6 0x3c40258229007a) (w 0xbfa01ec35500da 0x9d2020c3390402 0x6c418580990376 0x6540618127025a)) (q (w 0x87418680df0072 0x9940de823f0166 0xa8413c825704c6 0xb3c007816b053e) (w 0x1e415f81f50082 0xd6409c81e1061e 0x1f4158807f060a 0x3c41aa806d05f2))) (q (q (w 0xdc0d282fe8083 0xc3c020809d01c6 0xac418282bf03c2 0x1f403f807906b2) (w 0xbe41aa806d01e2 0xc241c483028083 0xc3c15f81fd05fe 0x37c061813f00a7)) (q (w 0xdc1ac80f105f2 0x1ee078809d01c6 0xbe403d81e106b1 0x6b40d5808280f7) (w 0x1fe02182f880fb 0x4ac09380030609 0x1f413383590176 0x1b4078807f057e)))))))) (q (q (q (q (q (q (q (w 0xb3c02082b706aa 0xe03d82f90182 0xbfc18781030605 0xc0294081857e) (w 0x4ba001c2f90086 0x2400e810f0212 0x754066404385f2 0x99c132801b0332)) (q (w 0x3c4019807d0106 0x37c070807f0102 0xd5407883090006 0x782001c04105f2) (w 0xb3c13380450166 0x1ec1aa80310076 0x30c07080df0532 0x6e07882f90006))) (q (q (w 0x784059806104cd 0x10c05480c506a2 0x38406f8299003a 0x1fc00d808301e2) (w 0xd5417c80030186 0xda40f040338082 0xb3c01c804500fa 0x38403f801b0066)) (q (w 0xc14c80c301be 0x3c417c804100f6 0x4ec106400386aa 0x26c1ac801b827a) (w 0x3c40b5803381be 0x26c08e40418006 0x1041ac81270036 0xc01e80f102d6)))) (q (q (q (w 0x3c40b581128037 0x106001809b007a 0xa2402b817b037d 0x240b940438346) (w 0x82c01c82a5051e 0x10c041807d040e 0xc84160803b0242 0x57c04b8147015a)) (q (w 0x3c41ac8041012a 0x6c01e835500da 0x48c00180a50136 0x612001c03d0006) (w 0x53c148828d038a 0x41c04680f7047e 0xb6407a836f0212 0x79a00dc00305b6))) (q (q (w 0x98c133817700c2 0xa340e2805b0222 0x4ec0a980f50522 0x3d40264039829e) (w 0x5c055803901ee 0xb6400d8121023e 0x4ca01cc00305b6 0x2401f812f0196)) (q (w 0x54402d80550013 0x2ac14880390276 0x6c090811f002e 0xc16c82db01ea) (w 0x47c00b80548037 0x4ec16c81210012 0xc16d80950212 0xb9c0b182bc8073))))) (q (q (q (q (w 0xf60f7803b85e6 0x16408c8115071a 0xd9c01c80af00f2 0x48408f8009002e) (w 0x4ec0a88109012a 0x2600182d905b6 0x2400181b5029d 0xe600182db027e)) (q (w 0x106063816100c9 0x99c0fc81a900a1 0x47c0b780b304c6 0x85c0208131029a) (w 0xb64083838d02aa 0xb6c14c80090036 0x6d2020c0390006 0xea021c0090006))) (q (q (w 0xb641b3809f0306 0x86417b403b83de 0x74c17a82bd05d2 0x70a028c2d9023e) (w 0xb9c15e82e900be 0x284064825502fa 0xb6c14c82d900a2 0x144020838280a3)) (q (w 0xe400d82d9018e 0x624024814f0272 0x24021816b05b6 0x92c13140518006) (w 0x1040b2810b0166 0xec082829902aa 0x5ac0c4804900a2 0x6c01c80430012)))) (q (q (q (w 0xf400182db05b2 0x9a01cc0390006 0x6f40d581af0192 0x6cc023402784ca) (w 0xf612080468077 0x96401e803b04cd 0x6240248299004e 0xe4004804302d6)) (q (w 0xda2013c00305b6 0x9c1c68165040e 0xb6c01c81890092 0x5ac004800305b2) (w 0x9e02181530086 0x13201cc2970261 0x2400182db0312 0x2cc094403b8086))) (q (q (w 0xf604782970436 0x5940aa80a10131 0xaf410f82f303a6 0xf417a82e705ee) (w 0xec0a781390392 0xc16c82db004e 0xe02180090036 0x622004c0fd0119)) (q (w 0x36c0a7401b81ce 0xca013c13b06da 0x24c076814f024e 0xee1b080c88067) (w 0x4dc09a81430011 0x50407e812e807b 0xe608380388083 0x41c0b280170241)))))) (q (q (q (q (q (w 0x10e0048120802f 0x342023c105023d 0x741bc4015802a 0x2940724049826e) (w 0x1460318040809b 0x4c200ac0150099 0x35400f40498092 0x15e0b0813680a7)) (q (w 0x1660828161025d 0x47a02dc1490435 0x28c14f4061814e 0x62c1c7406583d2) (w 0x26c091406d852e 0x11605c804480f3 0x34005800505ad 0x9c08f4005867a))) (q (q (w 0x6c07680050012 0x36151833d029e 0x1404d8033023d 0xbfc18a813b027a) (w 0xb8c00682e3064a 0x1618a82ff064a 0x8d2006c10704e5 0x304024401b814e)) (q (w 0x33c06b8252804f 0x47c00f822c8067 0x8ba024c0a7033e 0x84019401f803e) (w 0xce0cd82628043 0x1e00380a5003d 0x7b203dc0350161 0x7b203ec0310182)))) (q (q (q (w 0xdc072407f8062 0x20e08a800a8103 0x23605c80e901c1 0x602047c0bd0269) (w 0x50c04740938546 0x13c042408f8546 0x256090811f017e 0x32002c1f70009)) (q (w 0x18c047400d852e 0x20e1128082811f 0x5e2036c0fd00d9 0x5ac019409782d6) (w 0x16e02d80968067 0x154007803f0475 0x25e0e08332801f 0x21a04ec143025d))) (q (q (w 0x27e09a8133020a 0x2860618105026d 0xcc419480f90649 0xae0d3802a8147) (w 0x2a6077809b01bd 0xc9204fc1df013d 0x740b840ab844e 0x1bc15d40ad804a)) (q (w 0x23c005406f8586 0x61c01180388017 0x1e603c80428047 0x132005c0510015) (w 0x14c1a2404d8026 0x2be0be81ea80a7 0x73c0c980690145 0x28e0b4824500d3))))) (q (q (q (q (w 0x2c60db800d0665 0x36400d80390191 0x30c1ab807904aa 0xcb40be817f0662) (w 0x294040401b8546 0x23c0a180450022 0x4da008c2a30172 0x2e400880270322)) (q (w 0x3404b40118546 0xaec00781d9022e 0xc9c1518159012a 0x44107804b014a) (w 0xcac19481f90236 0xb7404d83230622 0x2c40f1400d85f6 0xdf201cc3110382))) (q (q (w 0x17401c81d103ae 0x20c00581370586 0x46c008800d0182 0xc44191832d0096) (w 0xca40fc83270546 0xbec16e809b0656 0xd40fd8078801b 0xb74188832d0182)) (q (w 0xdc4042401185f6 0xc8c052800d0022 0x7e417d82dd0622 0x6e40ec81ca801b) (w 0x41c1a583330576 0xb7418883230112 0x47c025832705f6 0xc0417d81230652)))) (q (q (q (w 0xb7418881f9001a 0xfc09b400d8656 0x8c41134011820a 0xdcc037403982ce) (w 0xfc02140458126 0x3040438211008a 0xc44191832d0172 0x73a022c2fb05ba)) (q (w 0x1e619980390372 0xc8c00f8165016a 0xca419380050622 0xbec04d8067001a) (w 0x41402b406785ba 0x38401882d300af 0xb741888007008a 0x3cc03382a305f6))) (q (q (w 0x114005400785ba 0xb0c1b9834b05a6 0xacc03980710576 0xc441968067000e) (w 0x65a003c2fb05ba 0x29c08d80ab0036 0xb741888053004e 0x7dc00282a305f6)) (q (w 0x1aa00dc00d0652 0x17c00d80430096 0xb4c060800b0586 0xc4419683730696) (w 0x1c19482fb05ba 0x7cc1028330800f 0xb0c19b80c300be 0x3c02a81410022))))))) (q (q (q (q (q (q (w 0xc4407e8121017e 0x1415182fb05ba 0x15a005c00d0652 0x6c107400f8546) (w 0x6c00a82d28037 0x1c0058211001e 0x1e17d82dd0622 0xc44191807d0109)) (q (w 0xb7417d811f017e 0x28c03683628017 0xfc06183310132 0x484197800b0022) (w 0x234004820f00c2 0x1c016802f0566 0xbec16e8311065a 0xca419380050546))) (q (q (w 0x12c03c4007801a 0x7c0918165016a 0xc9c19480070136 0xc44191800d000a) (w 0x2a2002c2fb05ba 0x65c0bf83310186 0x1e17d82dd0622 0x89c01c80b50091)) (q (w 0xd24034400b8646 0x6e40058007005a 0x26c0b28333064e 0x1e18882fb05ba) (w 0xb4a005c18d0341 0x3040058037008e 0x26c0038325000a 0x3618882fb05ba)))) (q (q (q (w 0x16408e81010021 0x20403d82d3020a 0xb7404d81650122 0x34007c31105f6) (w 0x360b38007064a 0x41408e804b039d 0xccc0dc803705a6 0xb7406082fb02ca)) (q (w 0x84c09240158622 0xd4c149832f0032 0x5410e81570016 0x30c198808b001a) (w 0x1c192800f0182 0x59419980050372 0xc4417d82dd0136 0xb0a003c329064e))) (q (q (w 0x3618880630206 0x4bc08d80eb01bd 0xb0c028820f0286 0xcdc194800d0206) (w 0xc44060800705f6 0x274107400d85ba 0x3e188805100c6 0x2406f802101c9)) (q (w 0x5614c80c10236 0x4dc00e803b06ed 0x341988299002a 0x30400382fb065a) (w 0x9aa006c2dd0622 0x561988213042a 0xcbc012832904aa 0x48407d819f0192))))) (q (q (q (q (w 0xc440608333001a 0xca200dc2fb05ba 0x36406283310206 0x27c19b82c30296) (w 0x4191801b007a 0x30400681210012 0x1c19682fb05ba 0x54194401b8622)) (q (w 0x48407d801b0532 0xccc006819f065e 0x3616e831105f6 0xcdc19481f300c9) (w 0x4e4007805d0586 0xa5c0118107026e 0xb7418880c1001a 0x262006c00705f6))) (q (q (w 0x56401f83850142 0x5c0b282d3014e 0x6e40514015852e 0x7c41938331002f) (w 0xc44053832f0192 0x340c982fb05ba 0x8cc197401b8666 0xd24198808b002e)) (q (w 0xb7418880130032 0x6c193816d0666 0xb741888323002a 0xbea006c00d05f6) (w 0x48a009c00d0242 0x3400981070036 0x3619482fb0622 0x684119817d0685)))) (q (q (q (w 0x20401b8019016e 0x341928005014a 0x5404583310666 0x4e18882dd05f6) (w 0x84417d80db01fd 0x56003831105ba 0x2a00bc28900b5 0xcc08f817501ba)) (q (w 0x1c0028017066a 0xc4405c800d064a 0xc8c17d82dd0092 0xb0a005c2d3002a) (w 0xbec188804100ee 0xb0c0378074802b 0x83c0fd8143005a 0x1641b28329002a))) (q (q (w 0x13c19b800b0022 0x4c1698089007e 0xb7402580070646 0x2e17d83270622) (w 0x30c008804d05a5 0xb74188800b0532 0x4056400b85f6 0x30401a82fb06c2)) (q (w 0xc9400582dd0622 0xa2000c005001a 0x4057819d0056 0x17c0f9807f01d6) (w 0x3c19b82c30652 0xce401a80e50236 0xb74188800b0182 0xc94003800505f6)))))) (q (w 0x7ec0044001801a 0x4003832d0242 0x304192803505f6 0x1600682dd0622) (w 0x48405281050109 0xc8c00080050246 0xc17d82dd0622 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1238581 : (runProg 5 (evenMask 217) (s1238581,get4 s1238581 0) p1238581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  intro h15 h31 h79 h92 h95 h107 h109 h119 h120 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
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
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u143 := (R Z3460 u205 205)
  have good : Claims4 f s1238581 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2459 u47 47) u64 64) u176 176),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z823,Z3001,Z823,Z823⟩,⟨Z1265,(R (R Z4039 u27 27) u107 107),Z1265,Z1265⟩,Z1881⟩,⟨⟨(R u65 Z233 65),(R u98 (R u82 Z2583 82) 98),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z952,(R (R (R Z3201 u61 61) u64 64) u190 190),Z952,Z952⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z4064 u29 29) u126 126),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,(R Z2010 u119 119)⟩,⟨⟨(R u65 Z446 65),(R u120 Z2692 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1063,(R Z3945 u29 29),Z1063,Z1063⟩,⟨Z1532,(R (R Z4132 u109 109) u126 126),Z1532,Z1532⟩,(R u98 Z2148 98)⟩,⟨⟨Z650,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z650,Z650⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z4021 u23 23),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u98 Z1736 98),Z2265⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2476,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z3071,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1277,(R Z4045 u27 27),Z1277,Z1277⟩,(R Z1903 u109 109)⟩,⟨⟨Z244,(R (R (R Z2620 u55 55) u59 59) u179 179),Z244,Z244⟩,⟨Z964,Z3756,Z964,Z964⟩,⟨Z1480,(R (R Z4069 u32 32) u109 109),Z1480,Z1480⟩,(R u120 Z2043 120)⟩,⟨⟨(R u65 Z452 65),Z2732,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1070,(R Z3960 u126 126),Z1070,Z1070⟩,(R Z1551 u126 126),(R (R (R Z2191 u47 47) u59 59) u171 171)⟩,⟨⟨(R u31 (R u15 Z736 15) 31),Z2912,(R u31 (R u15 Z736 15) 31),(R u31 (R u15 Z736 15) 31)⟩,⟨Z1211,(R Z4025 u23 23),Z1211,Z1211⟩,Z1763,(R (R (R Z2299 u47 47) u61 61) u173 173)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2488,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z907 82),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1286,(R (R Z4050 u29 29) u32 32),Z1286,Z1286⟩,(R u98 Z1943 98)⟩,⟨⟨Z329,(R (R Z2645 u119 119) u123 123),Z329,Z329⟩,⟨(R u82 Z997 82),(R Z3901 u27 27),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1495 u95 95),(R Z4074 u32 32),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u120 Z2053 120)⟩,⟨⟨Z546,(R Z2748 u119 119),Z546,Z546⟩,⟨(R u82 Z1107 82),(R Z3986 u29 29),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2223⟩,⟨⟨(R u15 Z779 15),(R Z2960 u123 123),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u120 Z1217 120),(R Z4029 u23 23),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u98 Z1826 98),Z2333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2537,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u127 Z3165 127),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1337 u92 92),(R Z4056 u29 29),(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R Z2005 u119 119)⟩,⟨⟨(R Z348 u79 79),(R u120 Z2678 120),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1051,(R Z3924 u29 29),Z1051,Z1051⟩,⟨Z1500,Z4080,Z1500,Z1500⟩,Z2076⟩,⟨⟨Z592,(R u120 Z2782 120),Z592,Z592⟩,⟨(R u82 Z1120 82),(R (R Z4017 u23 23) u27 27),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u98 (R u65 Z1694 65) 98),Z2230⟩,⟨⟨Z815,Z2965,Z815,Z815⟩,⟨(R u120 Z1228 120),(R (R Z4034 u27 27) u29 29),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u98 Z1837 98),(R (R (R Z2430 u79 79) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2460 u47 47) u64 64) u176 176),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z825 u79 79),Z3007,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1268,(R (R Z4040 u27 27) u109 109),Z1268,Z1268⟩,Z1888⟩,⟨⟨(R u65 Z237 65),(R u98 (R u82 Z2586 82) 98),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z953,(R u127 Z3255 127),Z953,Z953⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z4066 u32 32),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,Z2011⟩,⟨⟨(R u65 Z447 65),Z2697,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1064,(R Z3946 u32 32),Z1064,Z1064⟩,⟨Z1534,(R Z4140 u126 126),Z1534,Z1534⟩,(R u98 Z2151 98)⟩,⟨⟨Z652,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z652,Z652⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z4022 u23 23),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u98 Z1739 98),Z2266⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2479,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z3118 u123 123) u128 128),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1280,(R Z4047 u27 27),Z1280,Z1280⟩,Z1905⟩,⟨⟨(R Z299 u66 66),Z2630,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z966,Z3773,Z966,Z966⟩,⟨Z1481,(R Z4070 u32 32),Z1481,Z1481⟩,(R u120 Z2045 120)⟩,⟨⟨Z512,Z2733,Z512,Z512⟩,⟨Z1072,(R Z3981 u23 23),Z1072,Z1072⟩,(R Z1552 u126 126),(R (R (R Z2193 u47 47) u59 59) u171 171)⟩,⟨⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R (R (R Z2938 u59 59) u61 61) u185 185),(R (R (R u15 Z746 15) u47 47) u143 143),(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨(R u120 Z1212 120),(R Z4026 u23 23),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z1791,(R (R (R Z2300 u47 47) u61 61) u173 173)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2499,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z909 82),(R (R Z3123 u92 92) u128 128),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u82 Z1319 82),(R Z4052 u29 29),(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z1958⟩,⟨⟨Z336,(R (R Z2646 u119 119) u123 123),Z336,Z336⟩,⟨(R u82 Z1000 82),(R Z3903 u32 32),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1496 u95 95),(R Z4076 u32 32),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u120 Z2054 120)⟩,⟨⟨(R Z559 u79 79),(R Z2750 u119 119),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u82 Z1109 82),(R Z3988 u32 32),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2224⟩,⟨⟨(R u15 Z782 15),(R Z2961 u123 123),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u120 Z1218 120),(R Z4031 u23 23),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u98 Z1827 98),Z2339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2538,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z948,(R (R (R Z3198 u61 61) u64 64) u190 190),Z948,Z948⟩,⟨Z1381,(R Z4058 u29 29),Z1381,Z1381⟩,(R Z2007 u119 119)⟩,⟨⟨Z388,(R u120 Z2680 120),Z388,Z388⟩,⟨Z1053,(R Z3925 u32 32),Z1053,Z1053⟩,⟨Z1527,Z4090,Z1527,Z1527⟩,Z2100⟩,⟨⟨Z598,(R u120 Z2783 120),Z598,Z598⟩,⟨Z1156,(R (R Z4018 u23 23) u29 29),Z1156,Z1156⟩,(R u98 (R u65 Z1695 65) 98),Z2233⟩,⟨⟨Z819,Z2966,Z819,Z819⟩,⟨Z1235,(R (R Z4035 u27 27) u32 32),Z1235,Z1235⟩,(R u98 Z1839 98),Z2435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2468,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z3016 u126 126),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1273,(R Z4041 u27 27),Z1273,Z1273⟩,Z1894⟩,⟨⟨(R u65 Z238 65),(R u98 (R u82 Z2587 82) 98),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z960,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z960,Z960⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z4067 u32 32),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2020⟩,⟨⟨(R u65 Z449 65),Z2700,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1065,(R Z3951 u109 109),Z1065,Z1065⟩,⟨Z1538,Z4150,Z1538,Z1538⟩,(R u98 Z2157 98)⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z4023 u23 23) u107 107),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u98 (R Z1745 u66 66) 98),Z2268⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2482 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z902 82),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1282,(R Z4048 u27 27),Z1282,Z1282⟩,(R u98 Z1932 98)⟩,⟨⟨Z300,(R (R Z2641 u119 119) u123 123),Z300,Z300⟩,⟨Z967,Z3799,Z967,Z967⟩,⟨Z1482,(R Z4072 u32 32),Z1482,Z1482⟩,(R u120 Z2047 120)⟩,⟨⟨(R u15 Z519 15),Z2734,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1074,(R Z3982 u23 23),Z1074,Z1074⟩,Z1646,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨Z777,Z2945,Z777,Z777⟩,⟨Z1213,(R Z4027 u23 23),Z1213,Z1213⟩,(R Z1794 u107 107),(R (R (R Z2302 u47 47) u61 61) u173 173)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2513,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z910 82),(R u127 Z3161 127),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),(R Z4053 u29 29),(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨Z342,Z2647,Z342,Z342⟩,⟨(R u82 Z1009 82),(R Z3922 u23 23),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1497 u95 95),(R Z4077 u32 32),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u120 Z2057 120)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z2752 u119 119),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z1113 82),Z3992,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u98 (R u65 Z1689 65) 98),Z2228⟩,⟨⟨(R u15 Z784 15),Z2963,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u120 Z1223 120),(R Z4032 u23 23),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u98 Z1828 98),Z2345⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2539,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z949,(R (R (R Z3199 u61 61) u64 64) u190 190),Z949,Z949⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4059 u29 29),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R Z2008 u119 119)⟩,⟨⟨(R u65 Z434 65),Z2681,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1057,(R Z3943 u23 23),Z1057,Z1057⟩,⟨Z1528,Z4107,Z1528,Z1528⟩,(R (R Z2112 u107 107) u109 109)⟩,⟨⟨Z618,(R Z2804 u126 126),Z618,Z618⟩,⟨Z1167,(R (R Z4019 u23 23) u32 32),Z1167,Z1167⟩,(R u34 (R Z1729 u2 2) 34),Z2242⟩,⟨⟨Z820,Z2994,Z820,Z820⟩,⟨Z1262,(R Z4037 u27 27),Z1262,Z1262⟩,Z1852,(R (R (R Z2456 u47 47) u64 64) u176 176)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z3017 u126 126),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1274,(R Z4043 u27 27),Z1274,Z1274⟩,(R Z1900 u109 109)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z961,Z3639,Z961,Z961⟩,⟨Z1478,(R (R Z4068 u32 32) u107 107),Z1478,Z1478⟩,(R u120 Z2040 120)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1069,Z3952,Z1069,Z1069⟩,Z1540,Z2166⟩,⟨⟨(R u31 (R u15 Z730 15) 31),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u31 (R u15 Z730 15) 31),(R u31 (R u15 Z730 15) 31)⟩,⟨Z1210,(R (R Z4024 u23 23) u109 109),Z1210,Z1210⟩,Z1746,(R Z2271 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2487 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z906 82),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1285,(R (R Z4049 u27 27) u126 126),Z1285,Z1285⟩,(R u98 Z1937 98)⟩,⟨⟨(R u15 Z309 15),(R (R Z2642 u119 119) u123 123),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z974 18),(R Z3900 u23 23),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1494 u95 95),(R Z4073 u32 32),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u120 Z2051 120)⟩,⟨⟨Z541,(R Z2747 u119 119),Z541,Z541⟩,⟨(R u82 Z1103 82),(R Z3984 u27 27),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z2196 u47 47) u59 59) u171 171)⟩,⟨⟨(R u15 Z778 15),(R Z2959 u123 123),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u120 Z1215 120),(R Z4028 u23 23),(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R Z1796 u107 107),Z2332⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2525,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z912 82),(R u127 Z3163 127),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u82 Z1332 82),(R (R Z4054 u29 29) u107 107),(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R (R (R Z1984 u47 47) u55 55) u167 167)⟩,⟨⟨Z345,(R Z2673 u56 56),Z345,Z345⟩,⟨Z1023,(R Z3923 u27 27),Z1023,Z1023⟩,⟨(R Z1499 u95 95),(R (R Z4078 u32 32) u126 126),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2064⟩,⟨⟨Z565,Z2753,Z565,Z565⟩,⟨(R u82 Z1115 82),Z3994,(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u98 (R u65 Z1692 65) 98),Z2229⟩,⟨⟨(R u15 Z786 15),(R Z2964 u123 123),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u120 Z1226 120),(R (R Z4033 u23 23) u126 126),(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R u98 Z1836 98),(R u127 Z2416 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u98 (R u82 Z2577 82) 98),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z951,(R (R (R Z3200 u61 61) u64 64) u190 190),Z951,Z951⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z4063 u29 29),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,(R Z2009 u119 119)⟩,⟨⟨(R u65 Z443 65),(R u120 Z2691 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1059,(R Z3944 u27 27),Z1059,Z1059⟩,⟨Z1529,(R Z4124 u109 109),Z1529,Z1529⟩,(R u98 Z2145 98)⟩,⟨⟨(R u15 Z622 15),(R u120 Z2901 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z4020 u23 23),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u98 Z1735 98),Z2261⟩,⟨⟨Z822,Z2995,Z822,Z822⟩,⟨Z1264,(R Z4038 u27 27),Z1264,Z1264⟩,Z1866,(R (R (R Z2458 u47 47) u64 64) u176 176)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1238581 ok1238581)
