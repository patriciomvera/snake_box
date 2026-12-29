import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2569789 : Store4 := (node (node (node (node (node (lf 90119) (lf 10994736881380184383498) (lf 128656552321162) (lf 1056833)) (node (lf 95667109314694) (lf 63225610018867) (lf 14832803989) (lf 3506497)) (node (lf 119307280507017) (lf 66524279119897) (lf 15705358563) (lf 3383707)) (node (lf 2214830105) (lf 1581121) (lf 1974447) (lf 131957099724906))) (node (node (lf 10134610055) (lf 7315365933) (lf 8707854109071898132620) (lf 3547567)) (node (lf 10134659219) (lf 133602945163411) (lf 1777753) (lf 3277139)) (node (lf 32437539397651) (lf 136901614280857) (lf 1908841) (lf 105563585773596)) (node (lf 30239724216359) (lf 696397) (lf 64329148424243) (lf 30239724216359))) (node (node (lf 5033287691) (lf 1360112928808026126) (lf 50033618231379) (lf 3309861)) (node (lf 1237015) (lf 16443154611) (lf 1794139) (lf 3342691)) (node (lf 981886983818403986) (lf 1414162721943142426) (lf 136905372803241) (lf 105565599039546)) (node (lf 127005875298439) (lf 117661167575174) (lf 8121131123) (lf 127005875298439))) (node (node (lf 11610988683) (lf 11879702701) (lf 133605361344659) (lf 3277107)) (node (lf 100615582834823) (lf 101717107957911) (lf 6241869853) (lf 3457393)) (node (lf 121508719730837) (lf 4094124077) (lf 1062978719843958954) (lf 128657222615126)) (node (lf 11879653513) (lf 14564270217) (lf 13872528070710125068344) (lf 11879653513)))) (node (node (node (lf 1204363) (lf 129205167038635) (lf 6241755211) (lf 3162371)) (node (lf 936836692953890952) (lf 63225610002451) (lf 48934106587159) (lf 3227973)) (node (lf 119309428007061) (lf 94300641436780481642561560) (lf 57731273482279) (lf 3506559)) (node (lf 10805813401) (lf 11806492703664571351088) (lf 131957100691630) (lf 136355683172466))) (node (node (lf 13355901063) (lf 15906250925) (lf 183623811153990) (lf 3359007)) (node (lf 12013723795) (lf 1089973376486105234) (lf 66526426865689) (lf 3490135)) (node (lf 3959644171) (lf 136901614182553) (lf 66527500755017) (lf 131951865233436)) (node (lf 56628540203047) (lf 1745101) (lf 1666395641519685682) (lf 56628540203047))) (node (node (lf 9597722763) (lf 11745452199) (lf 50033618214931) (lf 3326247)) (node (lf 47830433718279) (lf 12685058197) (lf 1558296054712647706) (lf 3178857)) (node (lf 33537319477275) (lf 846779546229620890) (lf 1080992019110232232) (lf 128655343566906)) (node (lf 1384489) (lf 7047028807) (lf 8121131061) (lf 1384489))) (node (node (lf 13758603405) (lf 132504104607919) (lf 1089990970819895442) (lf 3424567)) (node (lf 118209782145159) (lf 101167352037526) (lf 121510733455517) (lf 3309941)) (node (lf 8117414157133615939732) (lf 4362575901) (lf 7315742765) (lf 128657491050586)) (node (lf 15637749897) (lf 6107537483) (lf 136905574121656) (lf 15637749897)))) (node (node (node (lf 4764852231) (lf 1053944579064430763) (lf 14027432139) (lf 3260675)) (node (lf 936845490254872712) (lf 11289920815357093109778) (lf 1540278906820018198) (lf 3342667)) (node (lf 7969822190145161576596) (lf 106115288719529) (lf 1612345298024710182) (lf 117657945423896)) (node (lf 105563922071704) (lf 106115557171377) (lf 13577380161132188991568) (lf 105563922071704))) (node (node (lf 92919001325703) (lf 8707709976289488486540) (lf 1712209) (lf 3490079)) (node (lf 14161436819) (lf 4094074931) (lf 119311441764505) (lf 3473755)) (node (lf 102814874558611) (lf 1531963) (lf 13282160193960348811304) (lf 105565330604086)) (node (lf 10847144912192706764806) (lf 56630687899719) (lf 134706483585203) (lf 10847144912192706764806))) (node (node (lf 10403045515) (lf 62125695688749) (lf 12470512453668838203410) (lf 3408175)) (node (lf 47832446984211) (lf 31339772796967) (lf 120960977617098) (lf 3391851)) (node (lf 121506840682651) (lf 846779546229620890) (lf 59930564976683) (lf 119859653066816)) (node (lf 3825606697) (lf 14027399367) (lf 136355885498580) (lf 3825606697))) (node (node (lf 122891) (lf 16174686381) (lf 6241853525) (lf 3391803)) (node (lf 1253401) (lf 66524279136309) (lf 121510666272924) (lf 3424633)) (node (lf 2214813711) (lf 106115557187741) (lf 132507057873101) (lf 1917034)) (node (lf 58827026571307) (lf 7181262859) (lf 7852630109) (lf 58827026571307)))) (node (node (node (lf 9597689991) (lf 3288703019) (lf 15906513101) (lf 3350935)) (node (lf 5570224147) (lf 102816485367955) (lf 118761685926086) (lf 3490127)) (node (lf 1269787) (lf 136901614297257) (lf 128108608413863) (lf 128653061865496)) (node (lf 1482921) (lf 106115490054304) (lf 132507057856689) (lf 1482921))) (node (node (lf 900812294652502150) (lf 25841409253391) (lf 16174948557) (lf 3178789)) (node (lf 99516339658901) (lf 7852236853) (lf 136903762026649) (lf 3318163)) (node (lf 120409073885339) (lf 11584825526706189451290) (lf 132506789404841) (lf 126456051843126)) (node (lf 127005875314855) (lf 56630687883271) (lf 134156727763122) (lf 127005875314855))) (node (node (lf 13624369291) (lf 62126769446957) (lf 133605361361107) (lf 3522863)) (node (lf 47832446984199) (lf 1396146674501828646) (lf 120410617757850) (lf 3244397)) (node (lf 121508719730843) (lf 35738222026797) (lf 1630362445917274154) (lf 131954281152576)) (node (lf 12416524455) (lf 14564335817) (lf 66528306077753) (lf 12416524455))) (node (node (lf 3154239495) (lf 16174817457) (lf 16443416787) (lf 3375425)) (node (lf 101715094462613) (lf 31339772715033) (lf 194620672491619) (lf 3375485)) (node (lf 157232310468622) (lf 106115557073053) (lf 130307833036972) (lf 128658296356966)) (node (lf 58827026554891) (lf 120410282221707) (lf 1711438234393477180) (lf 58827026554891))))) (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 128657491845258) (lf 8658034801)) (node (lf 11879424137) (lf 63225878454323) (lf 9003002018649834406036) (lf 3522881)) (node (lf 119309428007063) (lf 66524816023593) (lf 16242229475) (lf 3408255)) (node (lf 4362346525) (lf 35738222010417) (lf 1925351) (lf 136355146301546))) (node (node (lf 11208351879) (lf 11879686315) (lf 5436432399) (lf 3383707)) (node (lf 10403094675) (lf 133603213598867) (lf 66526426882133) (lf 3293523)) (node (lf 50031738724379) (lf 106115288604825) (lf 66528037642343) (lf 1277980)) (node (lf 56628003282983) (lf 178126521466952) (lf 63228563054643) (lf 56628003282983))) (node (node (lf 2885902347) (lf 97318524510375) (lf 63227757764691) (lf 3326245)) (node (lf 47830433718291) (lf 12685090997) (lf 51133398278219) (lf 3408231)) (node (lf 981886983818403978) (lf 103916399648939) (lf 132506789159081) (lf 119859250413626)) (node (lf 1035923583082487942) (lf 126457260597382) (lf 7852679253) (lf 1035923583082487942))) (node (node (lf 95118293049483) (lf 106114751783081) (lf 1089990970954121427) (lf 3309875)) (node (lf 118207768879239) (lf 100617327796375) (lf 6241820701) (lf 3482023)) (node (lf 121508719730829) (lf 4094124061) (lf 1941613) (lf 131955757547606)) (node (lf 15637815465) (lf 15638012041) (lf 13872528070709319761976) (lf 15637815465)))) (node (node (node (lf 9799024774) (lf 102816082649227) (lf 6241787981) (lf 3187075)) (node (lf 936845489046913160) (lf 63225878437907) (lf 1540279456911474758) (lf 3293509)) (node (lf 119309428007049) (lf 106115288719541) (lf 1612345848116297798) (lf 3539327)) (node (lf 106113677893785) (lf 11806492703664571351072) (lf 1974385) (lf 106113677893785))) (node (node (lf 13356032135) (lf 12684992653) (lf 183623811153934) (lf 3408159)) (node (lf 14161207443) (lf 1089973376620322962) (lf 66526426767385) (lf 3342681)) (node (lf 6107127819) (lf 7084382990303170461848) (lf 66527500754985) (lf 136349911810076)) (node (lf 56628003266567) (lf 14228750536) (lf 1666395090623021106) (lf 56628003266567))) (node (node (lf 10403029131) (lf 792729753094504590) (lf 63227757748243) (lf 3162411)) (node (lf 47832447000599) (lf 16443220149) (lf 1558296054712582170) (lf 3309929)) (node (lf 51129505521691) (lf 103366643826858) (lf 1117020816129196200) (lf 131953878499386)) (node (lf 3288670247) (lf 5973352521) (lf 13724918087124272185396) (lf 3288670247))) (node (node (lf 918828892453707914) (lf 16174686383) (lf 5973385299) (lf 3522871)) (node (lf 819738705199775878) (lf 100617260679318) (lf 121510733389981) (lf 3342709)) (node (lf 8117414157133615939724) (lf 4094074909) (lf 7584194637) (lf 131956025983066)) (node (lf 8560118009301034123400) (lf 7181279307) (lf 136905573990584) (lf 8560118009301034123400)))) (node (node (node (lf 2617434119) (lf 1053937981860438154) (lf 14832738507) (lf 3285391)) (node (lf 1204243) (lf 102816619602099) (lf 119311441748119) (lf 3359055)) (node (lf 7969822186296669536392) (lf 106115288719513) (lf 15638257891) (lf 119856968712216)) (node (lf 368681) (lf 106115557171361) (lf 13577380161132188991536) (lf 368681))) (node (node (lf 11342651529) (lf 1433647) (lf 7583965261) (lf 3522847)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 136903762043081) (lf 3490139)) (node (lf 120407060603027) (lf 33539064487963) (lf 13282196222757367775272) (lf 117659958689846)) (node (lf 100617059377319) (lf 6912925767) (lf 133605898215603) (lf 100617059377319))) (node (node (lf 11476787339) (lf 35737416622121) (lf 120410953392339) (lf 3440943)) (node (lf 3691175943) (lf 31339772796951) (lf 990912328639266970) (lf 3457387)) (node (lf 103914386186389) (lf 102816283967642) (lf 58830516477995) (lf 1572928)) (node (lf 7046832169) (lf 14564270279) (lf 134706416484532) (lf 7046832169))) (node (node (lf 3154239499) (lf 12953460905) (lf 7852499029) (lf 3473723)) (node (lf 31338296188951) (lf 35737953558569) (lf 121510263619740) (lf 3449251)) (node (lf 2214780943) (lf 103916399665309) (lf 132507057873069) (lf 1966192)) (node (lf 58827831877675) (lf 58829979607051) (lf 1711438234930479196) (lf 58827831877675)))) (node (node (node (lf 10134560903) (lf 4094009387) (lf 14027432077) (lf 3449251)) (node (lf 3422773267) (lf 133603213615283) (lf 118761685926038) (lf 3244369)) (node (lf 1946378251) (lf 136901614297241) (lf 15504007367) (lf 131951596797976)) (node (lf 1482925) (lf 106115489988768) (lf 1085497268139327664) (lf 1482925))) (node (node (lf 1138699) (lf 1360113478899417126) (lf 16174948553) (lf 3195173)) (node (lf 117108525703317) (lf 12416622771) (lf 136903761928345) (lf 3514795)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 136904835915977) (lf 128655075131446)) (node (lf 127004935774343) (lf 127008023060679) (lf 1099011914909499570) (lf 127004935774343))) (node (node (lf 13624500363) (lf 62126769446953) (lf 133605361377491) (lf 3178801)) (node (lf 84023517546404981246148614) (lf 1396146674501828630) (lf 1810525) (lf 3285391)) (node (lf 121506840682645) (lf 35738222026781) (lf 1630361895557480490) (lf 136352327729216)) (node (lf 11342766217) (lf 15638077641) (lf 66528305946681) (lf 11342766217))) (node (node (lf 385039) (lf 8855301943827497320616) (lf 14832836821) (lf 3408193)) (node (lf 119307280507029) (lf 66524279136297) (lf 194621209362531) (lf 3391869)) (node (lf 157232310435854) (lf 864795044787683500) (lf 131957301805228) (lf 131956831289446)) (node (lf 58827831861259) (lf 129206375243915) (lf 3129472) (lf 58827831861259))))) (node (node (node (node (lf 1138823) (lf 96218878664843) (lf 1679437) (lf 8658034753)) (node (lf 14027202697) (lf 32439284424723) (lf 1761367) (lf 3547567)) (node (lf 101715094446217) (lf 66524816023577) (lf 16242262243) (lf 3441023)) (node (lf 4362346521) (lf 35738222010401) (lf 1925295) (lf 133057014022256))) (node (node (lf 13355835527) (lf 12684992683) (lf 5436399631) (lf 3211543)) (node (lf 12013707411) (lf 837769598330101906) (lf 66526426882121) (lf 3342675)) (node (lf 3959644179) (lf 136902151184553) (lf 62129454243913) (lf 126454307012636)) (node (lf 56628540153895) (lf 1679561) (lf 1666395641519816786) (lf 56628540153895))) (node (node (lf 5033385995) (lf 11879702695) (lf 63228026200147) (lf 3162407)) (node (lf 3691192343) (lf 12416622741) (lf 50033349713947) (lf 3424615)) (node (lf 981886983751221386) (lf 103916399648923) (lf 136904835670185) (lf 1523770)) (node (lf 1035927981128999046) (lf 1646665) (lf 7852679221) (lf 1035927981128999046))) (node (node (lf 112710479093899) (lf 11879702697) (lf 981902380739747986) (lf 3326259)) (node (lf 118209782161559) (lf 101167352135846) (lf 6241755165) (lf 3391859)) (node (lf 6936696433977169445004) (lf 4362575925) (lf 7584194667) (lf 1785946)) (node (lf 12416524425) (lf 8560262142083443769480) (lf 136905641107641) (lf 12416524425)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 7315529805) (lf 3195139)) (node (lf 936845490254889100) (lf 11289668611578937106450) (lf 1540279456911474710) (lf 3342661)) (node (lf 6789122479188201341064) (lf 101717107974297) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 12953329821) (lf 11806492703664571285536) (lf 62129722695729) (lf 12953329821))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 183623811121166) (lf 3440927)) (node (lf 12013756563) (lf 1482805) (lf 12691900403601361141784) (lf 3359067)) (node (lf 6107389979) (lf 9150449853405433594024) (lf 66528037642313) (lf 1425454)) (node (lf 56628540137479) (lf 1630279) (lf 134706483716307) (lf 56628540137479))) (node (node (lf 11476770955) (lf 1450033) (lf 12470404365078758055954) (lf 3244331)) (node (lf 3691175955) (lf 9002857885867424759956) (lf 1558295504352788506) (lf 3342697)) (node (lf 51131384569883) (lf 103366643826842) (lf 1117024664621220008) (lf 136351925076026)) (node (lf 3825541159) (lf 7047094345) (lf 136905641320661) (lf 3825541159))) (node (node (lf 1171471) (lf 12953460909) (lf 6241820755) (lf 3211577)) (node (lf 963853893275631750) (lf 1515577) (lf 121510666338508) (lf 3252619)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 7584194605) (lf 136354072559706)) (node (lf 1400875) (lf 7181393995) (lf 1121530463204868280) (lf 1400875)))) (node (node (node (lf 4764917767) (lf 1053944578930204810) (lf 13758980237) (lf 3293443)) (node (lf 1812127763) (lf 100617462112403) (lf 119311441649815) (lf 3440975)) (node (lf 7969822190145161576584) (lf 136902151184567) (lf 15638257863) (lf 1245208)) (node (lf 160532187676712) (lf 869298094524989600) (lf 13577380161132188794928) (lf 160532187676712))) (node (node (lf 13490135177) (lf 26941189349415) (lf 7583965257) (lf 3178785)) (node (lf 86321931657363) (lf 4094107701) (lf 119311441666201) (lf 3244381)) (node (lf 102814874558603) (lf 33539064422427) (lf 13282196226605859799080) (lf 119858981978166)) (node (lf 96218610196615) (lf 5839052807) (lf 134156727894226) (lf 96218610196615))) (node (node (lf 13624270987) (lf 62125695688745) (lf 133605092925651) (lf 3457327)) (node (lf 5838659591) (lf 31339772698647) (lf 120960977617050) (lf 3506539)) (node (lf 121506572230805) (lf 1548349) (lf 1630362445917470794) (lf 126456722931776)) (node (lf 7046897705) (lf 15638012103) (lf 136355885252788) (lf 7046897705))) (node (node (lf 3154239495) (lf 132504104607913) (lf 14564368595) (lf 3522875)) (node (lf 48932092846103) (lf 35737953558553) (lf 1859683) (lf 3187075)) (node (lf 1812127759) (lf 103916399599773) (lf 131957302051020) (lf 1982578)) (node (lf 32438747488267) (lf 12175328519691929477130) (lf 1711438234930479164) (lf 32438747488267)))) (node (node (node (lf 11208302727) (lf 7315234859) (lf 15906611405) (lf 3482023)) (node (lf 5570256915) (lf 102816619585683) (lf 118761685827734) (lf 3342673)) (node (lf 3959660571) (lf 106115288703129) (lf 15504007335) (lf 136349643374616)) (node (lf 12081004712) (lf 106115221553312) (lf 1990771) (lf 12081004712))) (node (node (lf 1812062219) (lf 1360113478899417102) (lf 131955422757064) (lf 3227941)) (node (lf 954862087250813074) (lf 12685058227) (lf 977398781112287384) (lf 3162467)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 136904835915945) (lf 131953610063926)) (node (lf 100617059360903) (lf 118210990497927) (lf 133605831098546) (lf 100617059360903))) (node (node (lf 7453250302387237781643) (lf 11216124835161333661736) (lf 120410953375891) (lf 3244337)) (node (lf 100615582834835) (lf 1396146674501730326) (lf 6241869909) (lf 3375473)) (node (lf 121508719763613) (lf 4362575931) (lf 15772442827) (lf 119861129461846)) (node (lf 15637749927) (lf 14027399305) (lf 13872528070710125199448) (lf 15637749927))) (node (node (lf 11745222795) (lf 1466419) (lf 16443449557) (lf 3440961)) (node (lf 119307817394327) (lf 66524279136281) (lf 194621209395299) (lf 3416479)) (node (lf 157231907782670) (lf 851282596235411612) (lf 1974507) (lf 133056342933606)) (node (lf 10994520702001000833034) (lf 129207314768011) (lf 1056889) (lf 10994520702001000833034))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 5436448843) (lf 8657969217)) (node (lf 792721504878035080) (lf 63225878470707) (lf 48934106587207) (lf 3178821)) (node (lf 119307280490633) (lf 94298575369917379513745432) (lf 1892455) (lf 3473791)) (node (lf 1297071879269613592) (lf 35737953509409) (lf 1892527) (lf 136355548954736))) (node (node (lf 11208417415) (lf 12685025453) (lf 5033746447) (lf 3244315)) (node (lf 10403111059) (lf 1089971177462849682) (lf 66526426882073) (lf 3424599)) (node (lf 6107127827) (lf 136902151184537) (lf 62129454243881) (lf 128653330300956)) (node (lf 30239724199943) (lf 1745097) (lf 1666395641519816754) (lf 30239724199943))) (node (node (lf 5033517067) (lf 96218744414351) (lf 63228026216531) (lf 3211559)) (node (lf 5838675991) (lf 16443187381) (lf 1558296054712647754) (lf 3457383)) (node (lf 1286173) (lf 102816351084699) (lf 1117024664621465800) (lf 126456320278586)) (node (lf 1035927981531652230) (lf 5973286983) (lf 8121131093) (lf 1035927981531652230))) (node (node (lf 11611119757) (lf 12953460911) (lf 1089988771796639890) (lf 3359031)) (node (lf 118209782145171) (lf 101167352135830) (lf 12839352759550854397980) (lf 3424627)) (node (lf 8117288054694580748428) (lf 4362575917) (lf 7315742797) (lf 126458467762266)) (node (lf 15637881001) (lf 1663051) (lf 136905574121688) (lf 15637881001)))) (node (node (node (lf 2617368583) (lf 129205167022219) (lf 7315628109) (lf 3227907)) (node (lf 936845490254889096) (lf 11289920813158069854226) (lf 1540279456911376406) (lf 3244363)) (node (lf 7969714099905612644488) (lf 136901614297269) (lf 1612345848116068390) (lf 105563317338136)) (node (lf 12953329817) (lf 11806492703664302850080) (lf 62129454063665) (lf 12953329817))) (node (node (lf 10268778631) (lf 15906218125) (lf 183623408467982) (lf 3473695)) (node (lf 14161240211) (lf 3825639475) (lf 136903762043093) (lf 3391835)) (node (lf 85232590957988797898440714) (lf 9150418326558640242840) (lf 66528037642281) (lf 102266795671606)) (node (lf 10847144907794660253702) (lf 5839069255) (lf 134706483716275) (lf 10847144907794660253702))) (node (node (lf 13624254603) (lf 35737416622125) (lf 12470512451469814947858) (lf 3309867)) (node (lf 5838659603) (lf 1499191) (lf 120410684874907) (lf 3359083)) (node (lf 103914654638235) (lf 103366643761306) (lf 1925227) (lf 117660629778496)) (node (lf 7046766631) (lf 7047159881) (lf 136905641320629) (lf 7046766631))) (node (node (lf 3154239499) (lf 132504104607917) (lf 7852433491) (lf 3359035)) (node (lf 963870385950048390) (lf 35737953558581) (lf 121510666338460) (lf 3375481)) (node (lf 2214813719) (lf 106115557187757) (lf 13429734148749316948012) (lf 1884262)) (node (lf 32438747504683) (lf 6107521035) (lf 136904768684216) (lf 32438747504683)))) (node (node (node (lf 4765048839) (lf 1417261) (lf 14832771277) (lf 3326211)) (node (lf 3422740499) (lf 133602945179827) (lf 118211661586583) (lf 3457359)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 15638257831) (lf 126454038577176)) (node (lf 1417385) (lf 106115490054320) (lf 13577380161131920359472) (lf 1417385))) (node (node (lf 13490266249) (lf 26941189316623) (lf 1513271052884082760) (lf 3277089)) (node (lf 117108257235091) (lf 7852204085) (lf 136903762043033) (lf 3342685)) (node (lf 120407060603019) (lf 32439015923739) (lf 136905372803303) (lf 1490998)) (node (lf 100616656707719) (lf 6912794631) (lf 134156727894194) (lf 100616656707719))) (node (node (lf 11476885643) (lf 62126769446959) (lf 118211795902611) (lf 3506479)) (node (lf 5838921751) (lf 30239992635415) (lf 120960977551514) (lf 3539307)) (node (lf 103914386186381) (lf 35738222026805) (lf 1630362445917470762) (lf 128655746220096)) (node (lf 11879653543) (lf 13490512009) (lf 2039929) (lf 11879653543))) (node (node (lf 122887) (lf 16174686377) (lf 14832804051) (lf 3350935)) (node (lf 84122774184073) (lf 66524816023607) (lf 63229100089443) (lf 3219847)) (node (lf 157232310468630) (lf 106115557138589) (lf 131957302050988) (lf 2031736)) (node (lf 58827831894059) (lf 129207314784459) (lf 1711438234930348092) (lf 58827831894059)))) (node (node (node (lf 13355786375) (lf 7315267629) (lf 14832738445) (lf 3514795)) (node (lf 5570453523) (lf 133603213631667) (lf 118211594469526) (lf 3162451)) (node (lf 6107144219) (lf 136902151184565) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 1368103) (lf 630857) (lf 64329148555315) (lf 1368103))) (node (node (lf 2885804043) (lf 1360113478899384334) (lf 1728595) (lf 3260709)) (node (lf 954862087519248530) (lf 12148170901) (lf 1117012018828214424) (lf 3309923)) (node (lf 837755303000948874) (lf 1414163272302936090) (lf 136905372803273) (lf 136351656640566)) (node (lf 127005875364007) (lf 127008023044231) (lf 2007157) (lf 127005875364007))) (node (node (lf 10537246859) (lf 106114751783085) (lf 133605092909203) (lf 3162419)) (node (lf 118207768879251) (lf 1396146124410372118) (lf 6241869901) (lf 3441009)) (node (lf 103914386137229) (lf 4094124085) (lf 15772442795) (lf 1753174)) (node (lf 12416589993) (lf 15638143177) (lf 13872528070710125199416) (lf 12416589993))) (node (node (lf 11745222791) (lf 32439284441139) (lf 16443482325) (lf 3473729)) (node (lf 101715094462601) (lf 66524816023605) (lf 133606435250403) (lf 3359103)) (node (lf 1318945) (lf 864795044384964764) (lf 1974503) (lf 136354877866086)) (node (lf 10994736874783114616842) (lf 128657491853515) (lf 1056881) (lf 10994736874783114616842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18a23c5c3d90755 0x194a314c6790e02 0x148c3bb478d8de6 0x1c0433c478f8ede) (w 0x1e4e09681768f23 0x1a02341c6210d05 0x1a06318838f0c3e 0x1bc23cac1190699)) (q (w 0x19f633e87978de6 0x1b7e37886f30dbd 0xeaa378c12d0e89 0x148c2ee4799896a) (w 0x1d9c09687468f37 0x188c37f85fa8f3b 0x1e8638086ee8f3f 0x19ba3d1c7010dfd))) (q (q (w 0x1874363466f8e02 0x1bba3d2c5110d8f 0x1e9e2fd87a38f46 0x199a3d4c6ef0bbd) (w 0x10443c546678f42 0x1eae38086dc8f43 0xb9a3d6c4210755 0x18ca3d7c0dd0542)) (q (w 0x6a411d47b18c42 0x1ed612b838e8f67 0x1c2a3dbc7090bf5 0x18ce31985fb0c42) (w 0x5e23dcc0e30939 0x7dc11e47bb825a 0x1efe151800a8f7b 0x18e432fc6f50cbd)))) (q (q (q (w 0xb623e0c195051e 0xd741c447c385ee 0x1f1e16385d48f8b 0x17f42e4835f0be9) (w 0x95429785928f93 0xf441ec849c8f97 0x178c36f85928f9b 0x1b7e2fe85650a46)) (q (w 0xa923cac3550f29 0x1bb434447cf8576 0x1ad627383a30d6a 0x5ea3e8c4b70bdd) (w 0x672314c38d0c52 0x1b8c34b47d3863a 0x1f5619b82de8d2f 0x1a623ebc2750739))) (q (q (w 0x195e32b86998d76 0x2a30dc61b0cd1 0x19c23ecc133026e 0x1f7631587db8dfa) (w 0x1f7e09881350015 0xe8c3f0c6190d19 0x1c142fd47e38c86 0x1f4e19187d28e0b)) (q (w 0x12623ccc4b10f31 0x187432a47e588b6 0x50c00481408fcf 0x50e37986a68283) (w 0x17ec32a86e30e0d 0x19623f4c23f0d4f 0x97c1cd46598c42 0x1fb60df82ea8fd7))))) (q (q (q (q (w 0x18c23f7c6fd0df5 0x12dc2f5461f8c3e 0x1d4c17b87768fe3 0x1bdc31d47f38e6e) (w 0x6723fac1950cda 0x184c33047f784be 0x190a309c63f0522 0x1fda30cc1950c32)) (q (w 0x82c005464384c6 0x9a41cb47f78e5a 0x1fee37e86ae8ff3 0x1dda3fec6970c5d) (w 0x180c3bb47ff8bfa 0x1d4c30287769003 0x1e363c686689007 0x2fa402c26f0735))) (q (q (w 0xb26164848102c2 0x195430e862f02f5 0x19560a0805c8c5f 0x17ec1c687910dfd) (w 0x143e291850e8dff 0x1dc2340c68102f5 0xafc05f480789ee 0x20262758166857f)) (q (w 0x202e391811f0ec9 0x126a406c62f047d 0x1c22407c4b108ae 0x18c631887098d76) (w 0x1dca408c63302f5 0xa4c1a548019002 0xa74173481386da 0x1874370481581ba)))) (q (q (q (w 0x1c8c27087648c3b 0x1c0638086ce902f 0x20661b181f7067d 0x206e0cb819b065d) (w 0x21a373c6f30dcd 0x1b3a026c04d00a6 0x6a43b346cf8f22 0x1c0437c47918e6a)) (q (w 0x207e0f383e4903b 0x208615d82c30699 0x18e4411c6f50c11 0x7e4412c1950006) (w 0x1bf4372482783e2 0x20ae0fb82409053 0x1b0e37286fd0d85 0x1b963c182f70ead))) (q (q (w 0x182630586090005 0x178a305c5c10b51 0x1942333c2dd0cce 0x19c6338882d8dfa) (w 0x20be17a82f70e39 0x1442310c6210ce9 0x19bc37c46758352 0x1a4e3d586929063)) (q (w 0x1eae09d845d09b1 0x1b4a419c13b09a9 0x19ce33988358dc6 0x156241bc2870679) (w 0x19cc19f483983ee 0x1bf436846738ab2 0x20f6310833a9077 0xb62368c82d0da1)))))) (q (q (q (q (q (w 0x1bd434f482d8352 0x20fe2b285f88d3f 0x1362420c2fd0eb5 0x15942ca484388b6) (w 0x1b1637986c4908b 0x174a423c47b0755 0x21262f385ef058e 0x1d5a425c4a70bc1)) (q (w 0xcaa426c75509ee 0x79c2a4432b8576 0x1562427c5e70bd6 0x1f9c11e4851906a) (w 0xb9c0ec81c290a7 0xe6a42bc2eb10ab 0x17e242cc39d0586 0x1a1a311c6230df2))) (q (q (w 0x1a1e1d180031046 0x1402411c2bd0731 0x209242dc5870b0a 0x69c42ec27f050a) (w 0x218616585d490bf 0x18e031837902c9 0xe6c1cc81df065d 0x219614f82ea90c7)) (q (w 0xd3a433c29f06a5 0x1f8c0ca486986de 0xe7411383988fc7 0xde01b83aa90d7) (w 0x13be27783a909e1 0x1ee2278c45b0935 0x11fc2da47b98f32 0x179c0f385ea90db)))) (q (q (q (w 0x127c1e9849a90df 0x184e309819490e3 0x21ce20b841f0115 0x21d626c841309a9) (w 0x4fe0568345027d 0xb9a43bc29f0b79 0x1bf43154879852a 0x17ec3d185e090f7)) (q (w 0x1c0a43fc5c110fb 0x17ec26388818ff6 0xfa41f786869107 0x134402c8400910b) (w 0xda41c5488789aa 0x188c35648898c02 0x12542414623898e 0x15942aa4483892e))) (q (q (w 0x1ab60c58398892f 0x1a1a357c87b0d5d 0x132a43dc4490882 0x1ac2445c3ed023e) (w 0x156c26386d30dc6 0xb2c1a546d387da 0x4740bb488d8582 0x23400c8038911f)) (q (w 0x18c40bc40198122 0x16da318c07b0bf6 0xb042ea4891853e 0x1c12449c5b50b7a) (w 0x19a616d86690de6 0x172379c63302ed 0x83c433489580be 0x2266139839c912f))))) (q (q (q (q (w 0x17ea44dc1d70385 0x1bec37e889d8e06 0x1aa2450c5f5113f 0x123c384c5fb0e12) (w 0xba2452c3b31147 0x1ab2453c1b7062e 0x1bf438148a986e2 0x227c2f946fb8df6)) (q (w 0x1a3634683a28dfb 0x228a381c02f0219 0x1aec35448a381ae 0x17ec37d85f88d53) (w 0x22ae10787be8df7 0xd04456c6210e15 0xf0c24c48af8bf6 0x22ce0c7839c9163))) (q (q (w 0x126a335c6850cd5 0xb7a014c4990052 0xa445846858cd6 0x1c1e38385fa9163) (w 0x1644370c6e10dc6 0x22d601381c28dc7 0x22d245bc2e505ce 0x22d617282e70332)) (q (w 0x142a45cc0d702ed 0x77c17448bb8a46 0x22fe18882e4917b 0x16da460c0ab05cd) (w 0xe8a461c5cf052e 0x179417346898d12 0x231609683408bcb 0x132a0eec1dd0a91)))) (q (q (q (w 0x1a2c1d148c7825a 0x23261fb84d08d17 0x178e2fd87a30bc5 0x19223d1c4f50b69) (w 0x17aa1d1c3a30fc2 0x1aec35946498972 0x1aee09e84d88d67 0x142a3f0c8ad0bf5)) (q (w 0x35c16d48ad8a42 0x23363f0833c9197 0x22062fd88810991 0xe5a467c3710699) (w 0xecc21441e783ce 0x234e18a85ea91a3 0x1e6a15fc0a5057d 0x37c407479b8c06))) (q (q (w 0x229e07088a6901f 0xa3e5c6030f95 0x185c00146158c2a 0x183630680028c2f) (w 0xa307c60f0005 0x18e40ca40038c22 0x18e631d81948c23 0x65231dc63d0329)) (q (w 0x19040ca463d8c7e 0x17ee38585fa832b 0x191231fc6f50d79 0x1bd432546418dea) (w 0x183637b860c8c8b 0x183a31cc6f70c71 0x1bb431d460f8dda 0x192e37686888c77))))))) (q (q (q (q (q (q (w 0x18f2001c6db0005 0x1ae4351463d8db6 0x185635c86148d13 0x1992345c6b90d15) (w 0x19dc30b46658cee 0x19de30087c48c2f 0x1a8e25284a30d15 0x13342488175085d)) (q (w 0x1c1c3fd81430d2e 0x234235cc89d0e0a 0xb843e746bd87da 0x17d41c185de8db7) (w 0x18743f786ef0b26 0xe0e383889d0f3e 0xe2a376c01d0385 0x14ac3f146f586b6))) (q (q (w 0x15c10946f78a52 0x1c05588568e17 0xd3411282128f8b 0x24057885786a6) (w 0x23563cf867891a3 0x1e562fb87950991 0x198a46bc6e10b29 0x47c45c48d98c2a)) (q (w 0x21b623b886c91b7 0x23762db84790b79 0x1a1a46fc3670c31 0xe6a470c3b5075e) (w 0x1fec44e48e386f2 0x1e8e21f87a291cb 0xe3a473c0ab08c9 0x185c35248d591aa)))) (q (q (q (w 0x23ae21f85b891d3 0x235a476c1f30fc5 0x10fc24648d78aca 0x23c606286f291df) (w 0x188a479c6830715 0x2212311c56507da 0x23de1da88f5875e 0x1f8a47cc5bf0b49)) (q (w 0xe6a47dc56d0ad6 0x132247ec26f06de 0x1f1247fc11f09c2 0x9424f47c58162) (w 0x220e1f688829203 0x11a2481c5650be5 0x241624e84990156 0xe6a2b7c6d90add))) (q (q (w 0x1a2435f46d984f2 0x1272483c4fb089e 0x1024214490981ca 0xb4c146490b8816) (w 0x243e1bb819c921b 0xe72488c0e3093d 0x1054044491384f2 0x103c2048554922b)) (q (w 0x246630c86cc922f 0x210a48dc5c11205 0xff426b491d826e 0xcc0f5491f827a) (w 0x248e2df85b69243 0x22d62ea87c71169 0xa9a492c3bf0939 0xd4c1a78927857a))))) (q (q (q (q (w 0x24ae09a834e9253 0x2212496c35d0dfd 0xecc245492f81aa 0x234605888d09263) (w 0x23ec181825b0711 0x17e42fb85c90b8e 0xdbc104834e9267 0x10cc2b58590926b)) (q (w 0xe9c1dd8904926f 0x24ee21f85a89273 0xb9249ec40109ad 0x13d4491493f853e) (w 0x45c05080be9247 0x13a41d540a1822a 0x19340ff494189d6 0xc541cb41ff8c76))) (q (q (w 0xba415d82a89287 0x33c248494585d6 0x14fc1d549478896 0x12cc25783aa9293) (w 0x12ec25c83aa895f 0x252e193839c8973 0x1e2e23d84170f15 0x14fe1d3853f1091)) (q (w 0xe2a424c3270bdd 0xd741c6494d86ba 0xd3c05682a6929f 0x160c28149518696) (w 0x184432281fc92a7 0x1c1437385a492ab 0x256616585d292af 0x14f44adc3190bdd)))) (q (q (q (w 0x257e019811492bb 0x1c2638484471261 0x5da2f2c5e50b6d 0x105c1d54961818a) (w 0x259614f834c92c7 0x259e2e7829b0b71 0x15824b4c067010d 0xdbc1cb496b89ea)) (q (w 0x25be14f88b692db 0x70a4b8c00501d5 0x135a4b9c5410a6e 0x2dc05949759282) (w 0x25de2e085f6816f 0x25e612c825b0c31 0x25ee29581a50a19 0x1f024bec0d702f5))) (q (q (w 0x9342c9497f855e 0x26062f483970a42 0x172a4c1c3150731 0x23ba374c68b0dd2) (w 0x1acc26548ef8182 0x261e09689858f6e 0x262622f80e70935 0x13624c5c5cd0b69)) (q (w 0xa924c6c4610276 0xa8c1a9498f857a 0x264e330828c9323 0x17ba4cac47508d1) (w 0x12324cbc53d0652 0x117c24c4999888e 0x26763df834c9337 0x1b524cfc27d05c9)))))) (q (q (q (q (q (w 0x188419f46d58d32 0x268e33582dc9343 0x25624d2c3250bdd 0x11f42e949a788fe) (w 0x17a24d5c5e91353 0x9b41cd49ad8596 0x26c627a850c935f 0x26ce1ef81e30a99)) (q (w 0x2a4dac7f30bbd 0x1cfa4dbc0270156 0xd8c2fc49b9860a 0x14b429788fa9377) (w 0x26fe04d87c0937b 0x270609281290c2d 0x270e17f83650715 0xd941c582b70bed))) (q (q (w 0x93c1298610938b 0x49c0958614938f 0x93c12981949393 0xd3c15e83529397) (w 0x11f423a85b4939b 0x239e23a88e6939f 0xe624e8c29b0695 0x9b447149d3863a)) (q (w 0x275e151834c93ab 0x243a4ecc3770731 0x28c0b649db86f2 0xf8c00c40a382d6) (w 0x16da00cc09103d2 0x125a4eec29b0b9e 0xdb40ce47a38f46 0x5e24f0c36f13bf)))) (q (q (q (w 0x12dc38a49e3823e 0xbd617a87f313cb 0xd8c40c8831107d 0x279e0cf823e9063) (w 0x279a361c6c30b49 0x26dc24e49e78cb2 0xaf41bf49b78932 0x27ae4ca849c93d3)) (q (w 0x136426b847712c5 0x27b62b485f492c7 0x127c24d83d30785 0x27c622d85bc93df) (w 0x116c2da82c10b79 0x27d610d882493e7 0x116c4f982a50b79 0x27e6105892893ef))) (q (q (w 0x1dc24fdc1bf05d1 0xbd439b49fd83ee 0x27f64fe874485eb 0xd3c1a9836d054d) (w 0x19c6338833a93ff 0xeaa368c6d10ab1 0xaa41734a018776 0x25140e1819903b2)) (q (w 0x6ac0d188249407 0x281e41485a8940b 0xb62504c6590475 0x9bc4b64a0b850e) (w 0x283e11a833a941b 0xfdc26b841d0ac1 0x19c633882409423 0x1aec233847709ad))))) (q (q (q (q (w 0xcec0cf899e9427 0x267e32c86210476 0x1dba50ac47708cd 0xd7c19d4a178352) (w 0x15942fa4a1984fe 0x287627b85a69437 0x10b2317c62f0481 0x1a9c1204a1f8766)) (q (w 0x288603d88108d4f 0x1c8a50bca170e6d 0x1a40484a2386d2 0x289e416872c944b) (w 0x1ca2514c3250339 0x1a02515c74b023a 0x17fc2c84681818a 0x20f641e85fa8b23))) (q (q (w 0x18543274a2d86ba 0x89410a41fd83fa 0x6f407082ea842b 0x16dc46e87c6945f) (w 0x28ce05884d89463 0x1d3e3aa83b30e9d 0x92a51ac47708c9 0x16da51bc1df03b2)) (q (w 0x1b0427d4a3990b6 0x10a251ec6191477 0x117c4f74a3f87da 0x136443a84009483) (w 0x290e0de82ea8803 0x1402514c31f1451 0x291e2be8a458afe 0x1ce2524c2a706a5)))) (q (q (q (w 0x106c0354a4b89ee 0xe62526c087011e 0xfa443d4a4f86da 0xcc08643e987de) (w 0x23ae2df88ea94a3 0x3aa529c3250739 0x92a52ac49b0052 0x9940da8a5780fe)) (q (w 0x296e1ef81dc94b3 0x17ba52ec5e90bd6 0x174c23e83a703ba 0x4dc26b4a5f94ba) (w 0xd32531c3fd14c3 0x148c2c94a6580ae 0x29a601a810e94cf 0x25c4864a6b831e))) (q (q (w 0x15fc2a5490d855e 0xfb4265454b8b36 0x29be21d83aa94db 0xf0a361c6c30a15) (w 0x29c62348905000e 0x1b8e2ff85650dc5 0x155a539c3df0a99 0x1640a24a7583ee)) (q (w 0x29e618a896c94ef 0x1c1a53dc6010ea5 0x26123d2c4f70f4a 0xc542f749858246) (w 0x29fe253871494fb 0xc441ce4a818eee 0xf6c2c085489507 0x2a1e540875e950b)))))))) (q (q (q (q (q (q (q (w 0x22c2544c2c105c9 0xe5a545c49907aa 0x2a41544a8d84ce 0xe72547c2e905ca) (w 0x38c08a4a9184ce 0x6044b04a938062 0x136c26a881692c3 0x2a5e1b88398952b)) (q (w 0x1e9c3cd4a99864e 0x2a76027806a9537 0x9b454fc2730339 0x2a8e05c81169543) (w 0x2a96346806f0c2d 0x1d7a473c49311cd 0x62c54c4a7f94fe 0x253e300894e9533))) (q (q (w 0x25da422c5ff1089 0x17fc41f49778bfa 0x290e0748a42907f 0xbd24e1c5fd1385) (w 0x17fc41842f58702 0x2a6e3018a9a9063 0x271243fc5fd10fd 0x17f41c149c58c02)) (q (w 0x24de2ff89368707 0x27e248dc6031235 0x180449649f98012 0x28b63008a2c925b) (w 0x2a9e46e85d50b6d 0x2512480c0211201 0x8541254aa9837a 0x2aae27b850c842b)))) (q (q (q (w 0x70a556c6c109f9 0x1272557c2a9000e 0x841744ab18786 0x2ad60df8a5c9567) (w 0xc1e31c866d060d 0xb9a299c9190a65 0x1e2231cc5e90582 0x1e0a336c77d0a46)) (q (w 0x67248cc7790a46 0x26643af4ab78616 0x2aee3ba8ab98eca 0x156a55ec3ed0999) (w 0xf8c01c4abf87da 0x9be1378a7887c7 0x29f42f4847d12b1 0x2b0613a85411286))) (q (q (w 0xd32561c0a70699 0xdb40cd88130e16 0x2b1e13c8396958b 0x28c2564c0e505cd) (w 0x6e42804acb853e 0x291c5654acd954e 0x25bc0eb893e959f 0x2b4e149819c95a3)) (q (w 0x1e1256ac4790ba5 0x13843b64ad78b82 0x90c1cb4ad98e56 0x255256dc36d1026) (w 0x170439f421b8436 0x2b7629185de92ab 0x28ce09d8a330699 0xa22dac45b0b69))))) (q (q (q (q (w 0x4e426b4adf88b6 0x2b8e1fe86ba95c3 0xd4c1a7837515a5 0x254e4a9856095cb) (w 0x2b9e136827315a5 0xd2a574c18d0735 0x9c1734aeb853e 0xb9a576c29f127e)) (q (w 0x2bbe01381b715a6 0x126c24f83d3108d 0x211e0118ab287a7 0x2ace1ed83d90bdd) (w 0x2bc614f82930ba5 0x2b4a579c0e705cd 0x2bd617382e90372 0x227e2fe889f12ed))) (q (q (w 0x23ae26488eb0bed 0x1edc3cf86b30df2 0x26ae4d58a7c95ef 0x17a44d4c9a90bdd) (w 0x2bee192853d15f3 0x23ec4de84a50bb9 0x32c3334afd8bfa 0xb6a333c2fd094e)) (q (w 0x1a642174aff850e 0xc440ce4b018f6e 0x2c1614a82e49607 0x1b460fb86d10f79) (w 0x1d9a339c1f70ce5 0xfb43b24b0789ee 0x35c06287109613 0x1c3406387328e23)))) (q (q (q (w 0x31438b47118e22 0x195c21547338352 0x28242fd4657847a 0x1cfc0d4877e9413) (w 0x21d41e984d49617 0xf643f24b0d88b6 0x17fc3834b0f87a2 0x2c4e03d842e9623)) (q (w 0x35c16e4b158766 0x2c661768394962f 0x5e258dc20915d5 0x95c1c64b1d80f6) (w 0x2c8603d823e963f 0x652591c28505bd 0xb92592c1cd056e 0x38c0054b27862a))) (q (q (w 0x2692595c0df1653 0xc3c07549a58a7a 0x2cb600480050642 0x2032597ca7b0f6d) (w 0x17fc3b9480d80f6 0x174623e85d09663 0x1852599c1850e29 0x1aa455d4b3580de)) (q (w 0x172c33286ea966f 0x1de2332c2b3051e 0x8fc3de873b0352 0x2cee2b28a749673) (w 0x23404481e104f5 0x2cf617b88d483c3 0x2cfe1b7820715d5 0x126a5a0c29f0b71)))))) (q (q (q (q (q (w 0x157c1094b438152 0x8a40464b4590b6 0x136c0b5422f845e 0x1e9e3d385de968f) (w 0x1baa46fc36511bd 0x9940ce4b4992f2 0x2d242e54b4b84c2 0x3841744b49856e)) (q (w 0x16745474b4d8382 0x2d4635f84fa969f 0x8ec11e800f0361 0x2d5614c834c96a7) (w 0x2a5abc013035d 0x17642fa4b598262 0x17c0b245d98b26 0xa8446085bc96b7))) (q (q (w 0x2d7e41a855696bb 0x17a25b0c1290c11 0x18ec2b74b638a6e 0x15945af8b108adf) (w 0x26864d085fa96cb 0x11962de88dd08c9 0x2d9e2fc85510995 0x23ae3f787fb11d5)) (q (w 0x1ab25b4c3790339 0x17aa356c377063a 0x18225b5c5cf063e 0x2d40774b6d81a6) (w 0x1abe357888a96df 0x24ea445c6410c21 0x2a1c43e493b8b7e 0x2b763018adc96e3)))) (q (q (q (w 0x14d25b9c2571259 0x144628685110792 0x2dd617d81a105b1 0xb7a574c24d15d1) (w 0x17d25bbc24102ea 0xe52491ca751246 0x4945b04b79831a 0x6845bdc61116c3)) (q (w 0x28645bb8361034e 0x19ac32c88af0676 0x2db25bec5fb0c42 0x13f42864b6d819a) (w 0x69c0d0885c96ff 0xe625c0c1ef03ea 0x7dc41e4b83863e 0x184431f84f8907b))) (q (q (w 0x2cd603a8b34970b 0x147a5c3c1ef0475 0x231a282c5830a0a 0x10e45374b8987da) (w 0x2e2e0fb833a94df 0x25fa5c6c297116d 0x25fe19f833b0136 0x2e3e52e82c114bd)) (q (w 0x17ba5c8c0dd0015 0x2e4e18d853b0976 0x1864288c6cd0a21 0xaf416182e4972b) (w 0x2e6603d87ba972f 0x2a3a41cc3ed1071 0x9a445b4b9b8366 0x1c7a134c3150a6e))))) (q (q (q (q (w 0x2364148471f85ee 0x23661ba819c8523 0x82c4954b9d86e6 0x183c313812e9257) (w 0xa4604d8290825f 0x1842313c3b30ce9 0x10c1204b9f85de 0x2e8e29e819c9743)) (q (w 0x12f25d2c47f15e1 0x17ac2f4847b07be 0x20bc4dc870c974f 0x20bc420870e8e1b) (w 0x210603d817a905f 0x95c37f49b9818e 0x2eae37085969753 0x1daa3f4c1a90fd1))) (q (q (w 0x278a5d6c729023e 0x279c17446af8d5e 0x279e0608a2093c7 0x278a5d7c12d0de5) (w 0x278e40885fb0182 0x2a3a5d8c27d1199 0xbb41744bb38372 0x2ed611f838f033e)) (q (w 0x1cd25dbc61f165d 0x1a1a3aec75d01ae 0x2b4c45b4bb9824e 0x2ef6096872e9777) (w 0x29da5dfc06902cd 0x59a53bc4210146 0x4325e0c4e90176 0xc5c4af4bc38172)))) (q (q (q (w 0x36e31280da978b 0x2882312c0b90221 0xf343744bc794f6 0x181412b8b3c9793) (w 0x2f3602f80889797 0x10da5d4c6071751 0x8c2325c64b0d36 0x8c603382090ae6)) (q (w 0x5aa2b9caf10bd5 0xa1c466469b94ee 0xc842e785ea94ef 0x22b645685ee95e3) (w 0x268238fc71f0e55 0x76c3764bcf937e 0xdec115816683b7 0xa1c5078a0a8ddb))) (q (q (w 0xc263fa8308941f 0x1a1a3fac5cf0bd1 0x7dc4624bd18886 0x4ac1f984cc918b) (w 0x2f4e111819c87e7 0x20625eac1a91555 0x2f5e3a6872b023a 0x2f663a581f70f01)) (q (w 0x26ba5edc26d0339 0x2f7e0ce8bdd86de 0x19c25f0c18f1225 0x4b43a6467183ee) (w 0x1ec4f14be38eda 0x9cc0c68a5293c7 0x78c49f89aa97cb 0x2f9e188819903ae))))))) (q (q (q (q (q (q (w 0x2a3a5f4c3110fad 0x120405e4beb972e 0xe5205ec16502d6 0x2fb60c6848184da) (w 0x1c9c0ce818d11c5 0x238e0c686d88e4f 0x2b3e2bf8acf12dd 0x219258dc36f1635)) (q (w 0x29c26c4bef8042 0x273e4e7889297e3 0x1f1c1d4847f110d 0x2fd6259854897e7) (w 0x2fb2581c30b1605 0x243c1cc4bed86f2 0x2fe65f6818d17ef 0x22fa4eac18d13a9))) (q (q (w 0x140245fc199159a 0x219418a8acb0a3a 0x1e0a566c29f05ce 0x18e44d54bd797ae) (w 0x21fc3c24639862a 0x2ece0cc8bb297f7 0x2eee18a826f1775 0x2a562c2931589)) (q (w 0xa4c409836d14ca 0x29965fd87869027 0x2de2560c3111581 0x148c2f14b7986e2) (w 0x22dc0eb839697f7 0xb041544bfd85ca 0x2ffe12881948553 0x252a600cac11775)))) (q (q (q (w 0x276c1ca4c03831e 0x20ec13e8922980b 0x1e7c44e883d0df2 0xc1e0ea83069247) (w 0x29f243cc0dd10f1 0x1f845eb4c078a6e 0x2f5e52f8a8e8fc3 0xba401580b11405)) (q (w 0x394564849d0936 0x302e14b819c9813 0x148c5d54c0d916e 0x9cc5c6837c981f) (w 0x2e361cc839d10d6 0x2abe45b8aaf151d 0x1e143c08ad71439 0x286e2e08a1a8f0b))) (q (q (w 0x1df63bd877d0ef2 0x2a9a50ec5650df9 0xa7c49f8ac50a3a 0x63c44c4c118b06) (w 0xdc40c583949133 0x3056107800a9827 0x22a2240c36f0901 0x10641174c178626)) (q (w 0x2a6a117c5770aea 0xf7401c45758b82 0x20121eec087011a 0x7a41f1480586f2) (w 0x2b0e0548ac287c7 0x1ed257dc19915f5 0x150413447b58c0e 0x299e3018a6684d3))))) (q (q (q (q (w 0x26aa118c2710461 0x181c49949ab862a 0x8c61ba82309267 0x2cf256dc30b15b5) (w 0x17fc46b46058c0a 0x25b4111886891af 0x1e1c3c2877a92db 0x11dc1d4893c8f0b)) (q (w 0x27aa49ec40108ce 0x2a0a4f5c901004a 0x15943b84a8384e6 0x17744de85f4967b) (w 0xc043cb87ef09c6 0x21fc382889d113e 0x248a180c5c106c6 0x1c52491c3630aca))) (q (q (w 0x26e62fd87b11372 0x1d1260cc18d0e45 0xb9c0bc829f023a 0x20443db80c10c3e) (w 0x5fc0c789b89837 0x31c4474c1d8ebe 0x15943708a66983f 0x6741858a4e8dc3)) (q (w 0x1eda610cbe911fa 0x2a1c38a80c7166e 0x75c45b4b378ebe 0x305c3914c2385ca) (w 0x111c3db86b311fe 0x23fe3af87750eca 0x1ddc3ba8817113d 0x23fe47f8b36982f)))) (q (q (q (w 0x5f425280111549 0xb9c0608abb0922 0x9f4145840909ba 0x111c2d484cd0992) (w 0x1d943a285c1025a 0x187c3af87770eea 0x1edc0a186e70ff6 0xc4c47f8705113a)) (q (w 0x2a5c391428b966e 0x2dc44dc82ed0302 0x10263af87770e2a 0x16a61b88139069d) (w 0xb9445b81c11025 0x204e1398ae7033a 0x229c3b8891f0015 0x17d40ce84db0aca))) (q (q (w 0xe541aa836d113e 0x205437c84811026 0x1704204879f0626 0x8cc3bb87750ee6) (w 0x243a145c28b183a 0x1dbc4ea83991766 0x21fc54d872305da 0x2a1c38a85c10602)) (q (w 0xa2c3bb87730e8a 0x604447428b983a 0xa2e14587748603 0x26f42ef81cd1641) (w 0xddc39184e315fa 0x17d4541819d055a 0x1d7c3b985c112ee 0x1f9c3cf86f90dde)))))) (q (q (q (q (q (w 0x89c12683550e0e 0xa2c1898399073a 0xa2e3ba8777183a 0xc04113890f0e45) (w 0xbb430f8399073a 0x1d1443f80c70f6e 0x1dd46108a870e2a 0x30745f487770ebe)) (q (w 0xc4c5f040c78516 0x31e14580c70603 0x89c1b68be70339 0xaf42c188b68517) (w 0x2f5a204c37d0332 0x10241bb89ab1746 0x17ec4cf81f70ee2 0xd54119828b0e8a))) (q (q (w 0xc541ce8227049a 0x102660e80c71306 0x12060cc81e31355 0xaf416582690bd1) (w 0x14dc5574269862a 0x120420482691356 0xc544c1839d0516 0x31e60e8233018e)) (q (w 0x307418882730729 0x2d4c20383a284d3 0x15940fb88450ab2 0x148c29685c70747) (w 0x1b742f1887d0a5e 0x1f9c44e883b0f3e 0x1f2451e44098e0e 0x14be2b28b3b0f96)))) (q (q (q (w 0xe6c185826917b5 0x1dba134cc1d0732 0x14bc3b8481394ce 0x16ec47782ea914f) (w 0x23be6088ad08b77 0x23fe3b8883d0e89 0x26e63a5883d0f01 0x1c8a51ecc1d1505)) (q (w 0x1d140ce892306ee 0x23bc51e87730ee2 0x9a411382330722 0x28f46064923818e) (w 0xe4411389230b06 0xe4613480c70466 0x1d14491c36f1605 0x9a460e8391073a))) (q (q (w 0x1dc453f86de947b 0x1dda36fc76f0eee 0x1b7436f8507114e 0x227441d879f0df2) (w 0x2adc10b82ed0b3a 0xc4c0638a3d0622 0x1b7e60e8391073a 0x1b7c5ec8a2b067d)) (q (w 0xc441aa8ab706f2 0x248c51e889d0fb6 0x9a460e8391073a 0xcfc3e489be8dbf) (w 0x1f262b2883d03ee 0x26f434584e51375 0x171c2f181950a5a 0x1c6442584a70b92))))) (q (q (q (q (w 0x1bbc3e487610e4e 0x22743ed879f0df2 0x6741bc87e08e33 0x94438c89230622) (w 0xd542ce82cf04aa 0xc4c18882ed10b2 0x31c1348c1d073a 0x178c0e987c08e33)) (q (w 0x85c25385c90136 0x67438d884b067e 0x1e1c3b18bd91372 0x1bbc3ed86df0e32) (w 0xb3c51e879f113a 0xbb442c83550b3a 0xe7449183130622 0x31c1348c1d0722))) (q (q (w 0x29fc3c785e28dbf 0xc4c17687770e33 0x160c60e8391073a 0xfbc4c247278dbe) (w 0x1a24272860908a2 0x18443f180c30192 0x171c247848b032a 0x50c29585290b92)) (q (w 0x1c1439485e310fa 0x85c1bc84a70766 0x1d2c0ce871b0ef6 0x160c39387870ec6) (w 0xc4418989230dbe 0xe4442c839d05da 0x9a4063859d183a 0x2fa456787448187)))) (q (q (q (w 0x8cc06380c3183a 0x30c60e89128193 0x28240cf85ba8723 0x2dc40fb827d0b7e) (w 0x1d7c3b88a7f11fe 0x122e38281430eee 0x178c0e985c9179d 0x122c5b881f7042e)) (q (w 0x1dc40ce8a7f11fe 0x167416785010eee 0x2fa4567826906aa 0x30c2be8233183a) (w 0xc2c17680c9018e 0x30c2bf83910626 0x31e0c6837c8187 0x1cb2064c29d0015))) (q (q (w 0x1dd2134c0c3151a 0xc4c54382ed10fe 0x1dba134c2690eee 0xe463ba87730aea) (w 0x19b2245c0031325 0x1dd2295c5e310fe 0x2a1c3b98a9b0b82 0x63c3cf86f90efa)) (q (w 0x161c2c2877706aa 0x9a613480c30e5a 0x30c2bac5810e59 0x1dda134c2690b77) (w 0x161c5438a650a56 0x99c1ce82ed0626 0x9a613480c30e5a 0x9a2295c8590339))))))))) (q (q (q (q (q (q (q (q (w 0x24fa134c0c30aea 0x2b2c336caa715b6 0x1b7e14f872d10b6 0x1c52393c2670e59) (w 0x1c8c3db861f183e 0x6340bf87450ebe 0x63c13480c30dbe 0x2a44176871884d3)) (q (w 0x9a4061872d0eee 0x97c48746df8ee6 0x1c661ce839904c6 0x2a423b0c3790fd5) (w 0x9a42c386df0626 0x22da061c0c30e5a 0xa7c5658581117e 0x1c8a134c57d0a02))) (q (q (w 0x16ec06146df9376 0x16ee2c3872c8187 0x1ddc370c6e10ee1 0x1d8e12687730ede) (w 0x1dd43b98a1b0ee1 0x1f263cf86f90efb 0x1f861cb83550eee 0x1fae126817f13c5)) (q (w 0x278c425c1810e45 0x1fac1cc83710e2a 0x3d43d447eb849a 0x1e3c5108a9b0f3e) (w 0x1dbc3bb87150b82 0xe740bf87750ee6 0x1e3c3d347a98fd6 0x1dd43b987770b82)))) (q (q (q (w 0x1ea43f5c2ed0f4f 0x2b1455347a98e5a 0x1d9242cc29f0a02 0x46409e881715ee) (w 0xe5c44b813506aa 0x2bb44778af30016 0xa7c42c8b1b1606 0x1bca3d4c0c30f52)) (q (w 0xd241cc811902fe 0xb94060824306da 0x2166321829305ce 0x21641cb83550ef9) (w 0x135a42cc79f0df2 0x136c56c82e5068a 0xdc44f0883f0366 0xf9c133839706aa))) (q (q (w 0x1dfc3c184f7092e 0x1ea442c87890f0e 0x227441d879f0df2 0xa7c33647898fd6) (w 0x161428087891596 0x1d8c3f0466d8f52 0xc4c564829f0ec7 0x4323c4c0c30cda)) (q (w 0x12c405f89e302fe 0xac00e89b70e5a 0x9340eb81c3000a 0x22cc18980e505d2) (w 0x22a414987890b0a 0x19b41898ac9102a 0x75c557401d8186 0x1fac3b1466d951e))))) (q (q (q (q (w 0x1e2640b883e8ec7 0x16fc2da818d06aa 0xe741cb83550bea 0x30c2b28a67049a) (w 0x1e7c36e86f90ee2 0x1ea63b787630a02 0x267a3f0c5bf0b69 0x1dca42cc72d03ee)) (q (w 0x64c1d147a98f52 0x102429784ab0952 0x1b843a387790e2e 0x196436e86f91076) (w 0x1cb42fd879f113a 0x167400e82cf0c86 0xc4c18582ed0ec6 0x1d120c9c7a9049a))) (q (q (w 0x205c36f43a3803a 0x205a204c565031a 0xe6c1aa883f16d2 0x177c2df85b50812) (w 0xe8c3cf86ef0df2 0xbb43b185010186 0x64c3d483110616 0x64e3b787710a46)) (q (w 0xe8e2da845b17e5 0x13840918b671341 0x1e041b183a30ed6 0x22743fd879f0df2) (w 0xe8c4ea87288747 0xc440c9874b033a 0x140406187a90616 0x2b620c9c763003a)))) (q (q (q (w 0xd8c4dd85f50fc2 0x93442c43a38e56 0xe641ce871906aa 0x10263a685fb031a) (w 0xc44297c9d50339 0x1be41d184090616 0x15943a680c30f3e 0x1d8c0c987870f06)) (q (w 0x22da0c9c01d0a02 0x75c1be82bd04ce 0xe641ce8beb044e 0x1c5407a8a208747) (w 0xe443d384a11812 0x5fc00e80c30e5a 0xe8a07ac1930b0a 0x2e3207ac0f5003a))) (q (q (w 0x1ec60d43918b0a 0x1cb41c8817f0e46 0x64c00e80f50b0a 0x2dfa1c8c7eb01eb) (w 0x1a2c30c86bf0346 0x24dc2ef85c90d1a 0x12a430e86c70dde 0x85c588879f0956)) (q (w 0x67438a878f17f6 0xbb42a781a38ede 0x167418883130616 0xe442c2872d01ea) (w 0x2e6a07ac7730326 0x99c33643918332 0x6341cc839d06ee 0x763f5801d01ea)))))) (q (q (q (q (q (w 0xe741cc8377153d 0x1dca1d1c18d10d6 0xc2c18983110346 0x3d42a783a305da) (w 0x742c2872d0b3a 0x278a00ec7770326 0x1df41aa8397049a 0x160c0bf879f0df2)) (q (w 0x186207ac72d003a 0x1a343e5877d06d6 0x12a427286dd0df2 0x85c50e879f0956) (w 0x6742b285c110fe 0x1dc439187750e2a 0xc44189830b05da 0x742c180f50e5a))) (q (q (w 0x3d600e85870ee6 0x1c8c3a283630f91 0x2cfc00541938b06 0x2b1407480e7033a) (w 0xa7c2c38acd117e 0x116c26841a38b06 0x136c40b83e7042f 0x4742b288310ce6)) (q (w 0x1c8c3a2877106c6 0xd8c08e833c8627 0x68c189872c86d7 0x30c00e80f50b06) (w 0x3d600e85870ee6 0xe74113836d153d 0x2c821d1c0f50732 0x1cb42fd84098cb2)))) (q (q (q (w 0x9341d18beb033e 0xe8e07a8399073a 0xc4418580f517bd 0x3d600e81930746) (w 0x1cb42c183130ee5 0x7406180f50346 0x63400ec01d0b0e 0x64e32c87bc81eb)) (q (w 0x27540d1cab717ed 0x1ddc00e80f51506 0xb9c0608840803b 0x12844f3849a81eb) (w 0x9f407a82ed10fe 0x20a42d285a7087e 0x22742e084f70c3e 0x1dbc3ba87710f6e))) (q (q (w 0x30c2be817f0e5a 0x7461080f5803a 0x4740c08b1c8627 0xc2c4ec43a38e8a) (w 0x68e40281a28617 0x187c38a83a30e46 0x745f487b70602 0x1ddc189872d01ea)) (q (w 0x1d9207ac01d0afe 0x268413e812313e2 0x1dc41b181f7107a 0x1cb428087450e46) (w 0x7413480c30afa 0x3d60c680c381ea 0x3d45f481a30185 0x30e00e857f003a))))) (q (q (q (q (w 0x3d63db86b314d9 0xc441c841a38ee2 0x742c080c284d3 0x30e03d817c803b) (w 0x2232180c07b0481 0x2b2c553893f0492 0xc4614f885b1472 0xc4e14f885510c9)) (q (w 0xe4605a81890219 0x16f21d1c18902c9 0x2ac2230c2a108c2 0x27bc23483a708ea) (w 0x12ae05888c08953 0x13962a1803707c9 0x16f22a1c2190f81 0x22c230cc0ad015e))) (q (q (w 0x112c5e8466d88f6 0x1b860738b0c8dbf 0x27aa015c02b0939 0x82c1a94729800e) (w 0x2409e8a128ec7 0x13461fc84d08efb 0x1e9e1fc813d09ad 0x20ca3d4c3d50785)) (q (w 0x134444347c188ba 0x1f2612b859289a3 0x1f0a361c4f70d85 0x1f0e39e877b0352) (w 0x17ac437832b0b6d 0x1f3c41182a48657 0x1f3e41787308f97 0x1f8601280210939)))) (q (q (q (w 0x1fa23f5c12d0991 0xc840ce482380f6 0x3d609680f4905f 0x2e0a418cb330ea5) (w 0xcd441f485586ee 0x1acc37c855914da 0x2c443db879f106a 0x1daa42cc5650bfe)) (q (w 0x2ec457b488d9712 0xe941d384ec914f 0x9d613a8a529167 0x136c45fc12d114d) (w 0x1a9a460c35d14f6 0x3d43ab46a78352 0x1d94460875281eb 0x136c46080f491df))) (q (q (w 0x10fc47287ea81eb 0xd5436c48c19162 0x229c1aa88e28db3 0x23bc27784db025a) (w 0x23fe0c684ee91cb 0x9d440288550339 0x1ffc27788ff100b 0x6242ac8ef11ca)) (q (w 0x9e40c6859b1296 0x239620f841d082e 0x23fe280886d09da 0x256a42ac8550ec9) (w 0xfb442c49138a82 0xd8c09188a690b3 0x1dc442c888c8247 0x136c400889d0ff6))))))) (q (q (q (q (q (q (w 0x1d4a42cc76510aa 0x69416e488d86ba 0x10fc3f541a585f6 0x1fec45984db1162) (w 0x21642c188a7913a 0x21663b288551002 0x3d6453858301e9 0x1d6236dc0a90db5)) (q (w 0x3d4453c5ff0c02 0x144c2db40f590aa 0x144e46985e70f96 0x179c28985151335) (w 0x144c2e7852e8a27 0xcc427789a5031a 0x230207ac85901ea 0x2cc426d80f51166))) (q (q (w 0x1dca07ac76510aa 0x98c5294513967a 0xfb426d89868a2b 0x23943b9452f8ee2) (w 0x14bc2ff87ff0b6f 0x11ec27684ef0eca 0x173e2b288388a5f 0x14be477852f01e9)) (q (w 0x18dc5b68187175d 0x13d44bd863d0c22 0xd841f7843f1126 0x22fc46387eb06be) (w 0x227438287fb0d8a 0x1d943b787770e6e 0x1ffc00e80f10702 0x23231bc147097e)))) (q (q (q (w 0x5f4036807b0e4e 0x1cdc06287b70c3e 0x67231ec12d031a 0x634185886b17ca) (w 0x107c20b863d062a 0x17fc2db430b8e2a 0x18dc25b87650616 0x22cc276852f0b06)) (q (w 0x136c07a847b09de 0xfb424b40f591de 0x14be5cc87648617 0x1dc22dbc3bd0f71) (w 0x60c39146379106 0x37c087463d8ea6 0x95c1c44727816a 0x152c0f3859a8f73))) (q (q (w 0x1f2e1398a5283cf 0x1fae448829f1169 0x220c41d85bf0f45 0x1e8e1f6889d143a) (w 0xae432802b0625 0x1cac39f811f12c1 0x15045dd411f8e3a 0x1ec353471d94fa)) (q (w 0x1d5435387309073 0x2d0c52a485580f6 0x22d6495899c90b3 0x1d1245fc43f0c6d) (w 0x1efc42b48c181ea 0x17c0338212918f 0x704074886491a7 0x259402b8b5891cb))))) (q (q (q (q (w 0x79404348ef95d6 0x21b445f88929247 0x15fc4018501117f 0x9f4513495b89b6) (w 0x22c42de861b05ea 0x1cdc31b843f0e0a 0x29ec28087530ede 0x1dbc411873692c3)) (q (w 0x22cc26d89609047 0x17924b0c5810afe 0x236447745e591ce 0x1794489802b01d2) (w 0x27744b0829f10ee 0x13bc4ad85811182 0x23663b2857f0a02 0x105c20e827903cd))) (q (q (w 0x140443688b309da 0x236446083710afe 0x15fc47f41e789de 0x79e46c84ef03ce) (w 0x22d64958b591169 0x1dc446cc7a30ee5 0x200e0f3880309b6 0x1dcc185881d107d)) (q (w 0xcc08b481d8ee2 0x207247fc32911cf 0x1b4c3b8481d86aa 0x146c24c46d383da) (w 0xc2c36787b48a37 0x1dc43a9877305ea 0x21ca05ec0bd02fe 0x84c11181970072)))) (q (q (q (w 0x24151808106a2 0x23bc39687df017a 0x107c25b896709ea 0x54404446cf895e) (w 0x6c39680bd10e7 0xefc4728901093e 0x1e2c20f86cf000e 0x259c28d84b7095e)) (q (w 0x161c27a87451166 0x3d40f384ef1006 0x146e3698350817b 0x1dc41f685130aa9) (w 0x46426486b1106a 0x2f421f85b30a36 0x3d40f384f50e8a 0x2442b40bd89b6))) (q (q (w 0x78228dca5510b2 0x207405e41e180a6 0x2f626d81e709ea 0xcaa358c8e511dd) (w 0x1b3e52a832b8b62 0x1efc103819d132e 0x1f7c4eb834d069e 0xd32369c74513ba)) (q (w 0x38c00d88730656 0x1b4c01489250fc2 0x1ac43a2841f082e 0x23fc367401b8e8a) (w 0x6740f0800906a6 0x7861ba89dd118e 0x27740f0895d0339 0x14f428f41e186ea)))))) (q (q (q (q (q (w 0x141df819d136e 0x5841ba815d03c2 0x107c20b801b02b2 0x231a00dc74513ba) (w 0x1ec34041618fbe 0x1dcc17a871504ae 0x1c540c287530e6e 0x29ec39681e18ea6)) (q (w 0x179443b432b896e 0x6c195841f853e 0x2f443684ed0e8a 0x13bc07a88030b0e) (w 0x1d2a00dc76503ce 0x2f640087490f46 0xcae19182731825 0xcac25f451b8a36))) (q (q (w 0xd342d9851b08f6 0x200426d88bf06e2 0x6741b888ef0fbe 0xa6c0b0834f040e) (w 0x2f41b887df069a 0x3d40f388b30b0e 0x586277801b09b6 0x127c23d80e3097d)) (q (w 0x464440432b8052 0xcac21f84db1002 0xcba23dc8b3077e 0x88c1cd896d0316) (w 0xd34109829b032e 0x141b8847b069e 0x136c07a80bd11ca 0x79c00d84ef0b0e)))) (q (q (q (w 0x28a205ec76502c2 0xdc40c6839913aa 0x6c05e874502c3 0x18da00dc4ef01ea) (w 0x224c21f880109b6 0x6c280886d03ce 0x2f61918c128037 0x1e8a00dc01b0ec9)) (q (w 0x1d2c2ff874909b6 0x22c42d8884e865f 0x1dc445388d888f7 0xcbc0b084db03ce) (w 0x6c0f384ef01ea 0x3d62c2801b8eca 0x7b41a981590695 0x6a403d827d0482))) (q (q (w 0x5863bd873d0f86 0x6a0f3c4770cd9 0x1ccc16c432f8afa 0x1cdc382861b0cd2) (w 0x1f3c416451b8e1a 0x186c28d87550e62 0x157c553451b8e0a 0x16c61a6835306e6)) (q (w 0xd2c21f855f1125 0x16c408c81590992 0x2f2c0b045e589b6 0x19a416c8b0b02de) (w 0x1c1c3f387050c36 0x2a4c0ad811282c3 0x2cac018816105da 0x83c10488ab033a))))) (q (q (q (q (w 0x10fc2d984c90ac2 0x22743fd84db1162 0x1dba018c29b04fa 0x186c01882f5144e) (w 0x1cb413e851b0e0a 0x1cdc44e87fb0bca 0x1432018c1e70ffe 0x148c0d481ed12d6)) (q (w 0x1d543ad873110aa 0x1c1436280310eb2 0x1074209872d0ffe 0x230427781e709da) (w 0xcbc00d85831166 0x1254086403181ea 0xcac25f87c7003e 0x132421f88b10b72))) (q (q (w 0x4640a881550fbe 0x79c1b884db069a 0x44e0c68862803f 0x22a41cd832317b5) (w 0x7c14d81130316 0xdc43ff889d0ff6 0xc400d85831166 0x2baa00fc4ef1182)) (q (w 0x1fac2d8855f02b2 0x160c45984ef03ce 0x2d02018c29f0036 0x7a089c47708fe) (w 0x7e46080f50062 0x22743fd87ef0f29 0x213c23d843f0b7e 0x1cf2018ca7b1162)))) (q (q (q (w 0x78207ac77b0352 0x29ec26d8031096e 0x16b442740318e5a 0x15f401841519162) (w 0x160c4608585003e 0x1cf2018c01b1166 0x208a0aac77b1072 0x1cb4598837115d2)) (q (w 0xc42c288c10afa 0xc600d858309de 0x26240748c150ac1 0x219a015c02b02a2) (w 0x107c2af8aeb02b2 0x107445984ef0056 0x13b42be85850826 0x7c2c180310226))) (q (q (w 0x6e3b288c10036 0x1d4439086af0ead 0x259402b8aea803f 0x22c40f38a708057) (w 0x14dc4d440318036 0xfb4368411396c6 0x6741b68ac282a3 0xb9c5938aef01da)) (q (w 0xc541378ac115a6 0x86010872882b7 0x16ea0b0c05f02cd 0x2a242f541e1963e) (w 0x1ec216432b861e 0x126c1608ad4865f 0x136c41f441f85ce 0x11fe09c8ae488f7)))))))) (q (q (q (q (q (q (q (w 0x1256236809d0d0d 0x27d225fc1cd0475 0x2540218013039a 0x5ec0bc823f047a) (w 0x132615a87b10cb2 0x6e429c83171241 0x1c3e289ee862f 0x7560ea853289db)) (q (w 0x1a0c1c784c90719 0x1a0c32c8bb48993 0x107e20f85ec8a37 0x14de0b3878b022d) (w 0x24229cc63302f9 0x254a2afc10f0f16 0x1be449945ad8832 0xd742fd879f0d06))) (q (q (w 0x41c04845b18c02 0x18de03485e582ce 0x139a01cc3e10071 0x7dc45743e18d6e) (w 0xa7405383528cdb 0xa741a3893c814f 0x11ee1aa847a8d03 0x2202349c6930855)) (q (w 0xc3417346af888e 0x89c11580908d63 0x1b4627b87828d9f 0x1df2369c329105d) (w 0x1f3a390c21300b6 0x16c524470d8e1a 0x29c4231405b8012 0x846390821088c7)))) (q (q (q (w 0x45c08a802716dd 0xca401987d103d6 0x1c862a0891304ee 0x2ce43a387e90e5d) (w 0x1cce22384908e53 0x13543cac1190de5 0x48e27081228f47 0x12423e1c4e111d5)) (q (w 0x281c44e47c58d52 0x13341f98bb88f8f 0xebc3fd84df09ba 0x1ae444e8883076a) (w 0x12421d7c44707da 0xfce266817d084e 0x1c1a3e7c8f30bf5 0x10e404847eb90a2))) (q (q (w 0xdc41a7480380d2 0x208e16189ac903b 0x9ee0cc819b04f5 0x1c1a3fac31f0fe9) (w 0x17fc450482d906a 0x8c0e3482f8aca 0x2c605882a69073 0x184a428c25711a9)) (q (w 0x1a643db4857812e 0x21ce17e887c90b3 0xd2a3f5c3ed0fd5 0x2092385c34d0e16) (w 0xcfc01f800d03e6 0x1edc30f86f302f2 0x1af201fc89d0fb6 0x10cc34646bd90b2))))) (q (q (q (q (w 0x77c5e948a1886a 0x1bea453c39b0732 0x170437e46fb86ba 0x1bd60c186f49153) (w 0xd4a455c2270339 0x22ce1058a3700a2 0x229436284a11159 0x22b61d984f70e0a)) (q (w 0x156a45fca7b1139 0xbdc3a0482d905a 0x4b43a548c18e9a 0x103c2b748c78ed6) (w 0x239634285fa91b3 0x8ea457c287115d 0xa2c1ce423b84ae 0xdaa475c3151306))) (q (q (w 0x17fc3db48ef8fba 0x23fe0d989e091e7 0xdac08e87dd02f9 0x244e1ef85488fbb) (w 0x123c248846b08a1 0x17d423985ca9243 0x1e7c37c835d0df6 0xd645bd81788b97)) (q (w 0x1ec406982ef05e6 0x17ec40888d50dfe 0x1842492c38114f6 0x5d45b6833d06ae) (w 0x19a45b08b9e9257 0x188442e892b0de6 0x24ae1c08a7b0bf6 0x24aa46cc21f11b1)))) (q (q (q (w 0xbcc4adc07100ee 0xe341c7892506b2 0xe0453d879f0cf2 0x244024806a924b) (w 0x1a4c2ca4049811e 0x1a4e208891480d7 0x2409d88d10801 0x25760c48a68922b)) (q (w 0x5924b0c0e11721 0xa4c17349678262 0x63c048496b861a 0x2616126809092db) (w 0xf8e1f18a850115 0x15241d383df0ae5 0xf7e149829f15f2 0x1d4a2a4cae70739))) (q (q (w 0x15244184185830a 0x201c3b7454982fe 0x261e5d28ba6900f 0x17aa4c4cb311441) (w 0x119e56a846708ea 0x279a23ac2571089 0x1c540c2884594f6 0x1e8a0c2c0c901c2)) (q (w 0x15244c384671662 0xa7414f818502b6 0x38417080c10526 0x92a233c0c901d2) (w 0xa7c2c286430d02 0x211c171872d0526 0x119c06480e905c2 0x15243ca893c8d03)))))) (q (q (q (q (q (w 0x384060829d053e 0x1cb42c28a7b01d2 0xb8406484670d02 0x1d7c456877088cf) (w 0x16142c3876f0eea 0x30453d81850e5a 0xa7c06480e905c2 0x1d9440586ae830b)) (q (w 0xdc440b87750ebe 0x2b9c14f83971662 0x3a414f815b08ce 0xb84064818501c2) (w 0x6161d9873282b7 0x16b220ac4151539 0x12e407644678822 0x4d457240ed895e))) (q (q (w 0x18f4422872c8b5b 0x67410385ad1802 0xa4c0898af90a82 0x56c1708581053e) (w 0x1dcc28987c88227 0xf7a340ca7b0ea6 0xb8c2c3824b04ca 0x44c0ad820b05c2)) (q (w 0x11a2171c15b00fa 0xb8c396447988f2 0x2ec07d857285c7 0x18f409a805f02ca) (w 0x56c0bf83990a92 0x124c35d454985c2 0xb8c06089888ae7 0x1df22a4c1130a92)))) (q (q (q (w 0x14f42d684ef0ae6 0x104c20e89530b12 0x269c2f585e901da 0x2b542f544ef800a) (w 0x143d384d501da 0x265423c85ea8ae7 0x16b61fd895288f3 0x18a612b807b0c51)) (q (w 0x1dcc314807b003d 0x27a40cb83df0b06 0x2cc41aa80c10c7a 0xd0c2778573102e) (w 0xb8c1198549068a 0xa7c14e815b0226 0x288200fc29305c2 0x2cc400f88eb02fe))) (q (q (w 0x7e08982e30182 0x2442c484670879 0x78c5e3817f00be 0x2be42a2853d03d2) (w 0xa4c00f837115ca 0x15241a183450182 0x56c08982e30466 0x2c4a00fc29f05c2)) (q (w 0x582089c8410ffa 0x56e0bf863d026a 0x1d4a0f4c6dd0d01 0x4d440b42e19446) (w 0x150457c42e3827a 0x2bd45c743438632 0x67418c834305d2 0xa4e00f8293053e))))) (q (q (q (q (w 0x1eea1a1c2970d61 0x2ec417343458c66 0xf340ea443d8182 0x764410819c83ab) (w 0x2a0c455839c89df 0x2fac1138c0a8a7b 0xc545418983073a 0x23bc4474549964e)) (q (w 0x18a608c81668ae7 0x2dac3fa8a5b164d 0x15fc45b4633852e 0x763ff801c8d5f) (w 0xf7a21ec43d0de5 0x250c5fe8ad10902 0x14640ee4481862a 0x7e00f82e883bb))) (q (q (w 0x18e228cc315164e 0x145e18a8b8f0a2e 0x2b0a31cc02317dd 0x13ba358c0a7044a) (w 0x21da277c867044a 0x29c05586b1168a 0x13bc4b240a78012 0x13be14f82e705d6)) (q (w 0x186442d851d0625 0x1c05382eb09de 0x7c17240a7853e 0xbae0db8319003f) (w 0xe5228ec25717b1 0x1ac60c782730646 0x253235dc30d10f1 0x181c58f47338c02)))) (q (q (q (w 0xc5e13b83168f2b 0x15222dbc3a50b6d 0x301c38e454991d6 0x17fe2ff86228e3b) (w 0x16a0f3c3a703cd 0x180c607405b80b2 0x13961d384e48c47 0x782390c1890e41)) (q (w 0x62431b41e18c0e 0xe0453d838c8c0f 0x180e3018bfa8c6f 0x1bea2fec5fd1151) (w 0x10ec27246018c02 0x139607384ec8877 0x2b7a276ca7b10a9 0x4f43b146fb896e))) (q (q (w 0x1ab40c588a68ec7 0x1f261b089ec8f47 0x1ff631d865d04b9 0x13342638119168d) (w 0x7761ea81dc908b 0x250a1eac37d1285 0x215600e8a7913be 0x1d140918bed0e45)) (q (w 0x66c0cb8a5f12de 0x48e00e83151662 0xc5445b8c0b171d 0x29c0634879803a) (w 0x297c4a1839d0016 0x21e40cc81d7036e 0x29e00e83150246 0xb9c280855d17e1))))))) (q (q (q (q (q (q (w 0x2c15084ab08c2 0xc540cc81b714be 0xdac39140c7803a 0x22743ed818d0247) (w 0x9f41ef874510d6 0x1d9406388b710f2 0x2cc400e8315014e 0x28840bf8548814f)) (q (w 0xc5405382e90182 0x29e598872d003a 0x1f74391818d0a91 0x9f43a280c100f6) (w 0xc54593851905d2 0x48a063c72d003a 0x67444e87db13aa 0x9f414e82950e8a))) (q (q (w 0xddc29e41239662 0x5fc0c089830e46 0x1c54510801d062a 0x48c17380c101ba) (w 0x31c0dc81c10016 0x7418a872d014e 0x48e2c280a79662 0xb0419589130bd1)) (q (w 0x161c18a8bd704d2 0x7428c8b27014e 0x190c10a89428303 0x146418a88470246) (w 0x29c2c381810c66 0xba4054800b003a 0x48e00e8315164e 0x2c00e831516b9)))) (q (q (q (w 0x161c2808123037a 0xb2c5464181814e 0xc5452e818114be 0x29c091801d0b0e) (w 0x1d92053c0a70b0a 0x46409e862b0f86 0x162406088971082 0x1c8c52f82930626)) (q (w 0x12040cc819706aa 0x14598872d0386 0x63418a801f014e 0x2152091c01d11d6) (w 0x7c09181b304ce 0x1952091c01d062a 0x1e2c3d084bd042e 0x29f401c808b07b2))) (q (q (w 0x1734124806107c6 0x6cc1658bd7033a 0x1f4091800514ba 0x63c0c68943014e) (w 0x7418a8267073a 0x92c102837c8073 0xe740c68039172e 0xc54133807d1286)) (q (w 0xe609180a7003a 0x3040c685730e45 0x2c9c174854904fa 0x1863a2801d062a) (w 0x6640cb8be507a9 0xe403081c31136 0x29c002801d0246 0x14122889a8073))))) (q (q (q (q (w 0xe40bf839d0a92 0xe6053801d062a 0x14642a4817f00c1 0x161c0634061803a) (w 0x160c01c408b8072 0x138c2cf8664818f 0x2cec41f85f50242 0x20ec3f788191716)) (q (w 0xc02090c3630fb6 0x1dc40fb81210ca2 0x2fe439180c70a26 0xc542eb82cf0e8a) (w 0x1dcc0dc819f003a 0xe404581bf0e5a 0x145c17340c79662 0x67c18a880d0182))) (q (q (w 0x6fc39688eb02fe 0x2154145802b049a 0x7401c808b0372 0x166a01cc0c7014e) (w 0x2acc2bf85791846 0x7401c8315074a 0x256452385bc8117 0x124c406824d1286)) (q (w 0x17a423e808b097a 0x8cc38e897301fa 0x7c0cf857d15de 0xb9c06088eb02fe) (w 0xc5401c826f0526 0x23fc3fc40a7803a 0x7418a801f0072 0x31c053872c818f)))) (q (q (q (w 0x31e2be8038814f 0x140425e84930b79 0x26ac0cb857f0116 0x208c23e80fd0d5e) (w 0x9c4b985e914fa 0xe744a1803905ce 0x19c2013c01d062a 0x9f43b8874500f6)) (q (w 0x250c1aa8233004e 0x31c053819f003a 0x15d4030803904f2 0x10441ff401d8072) (w 0xe636d85b8804f 0x1cd2030c84b0e29 0x19a2045c713018a 0x1c543bb82fd018a))) (q (q (w 0x5b2053c7ff0e6e 0x12e0a281410096 0x2af2063c6ed02d1 0x294c41840fd825a) (w 0xbac0ce412182fe 0x117c15185bc8247 0x6060eb88bc8283 0x5120dbc3e50f59)) (q (w 0x23c438a41bf80a2 0x144c3f541c38e6e 0x75e59887650ee2 0x18f2102c2af0521) (w 0x26d210ac17f02d6 0x20043b987770f1e 0x926460872e848b 0x1cf43ac82f70f0d)))))) (q (q (q (q (q (w 0x9be23e85d484d3 0xa2e3b682f70e65 0xa4e2aa86d50855 0x1c9a14ac0df0721) (w 0x37c05942a18f32 0x12e02581688167 0xa8e26b8a1509b1 0x1842160c3fd1239)) (q (w 0x7442fc89c5043e 0x7fa175c38d0716 0xcec02181ff8432 0x2d44b34313867a) (w 0xcae1f6842a862b 0xe361d984f71175 0xe4608a82c5021d 0xde13980370091))) (q (q (w 0x21ea024c1f71341 0x10821eac07100ee 0x2ef439a43df80aa 0xf9618d8b4c87c7) (w 0x29021ffc8430035 0x167429f447d800e 0x124e18f8a4e8903 0xbcc4e38b870c21)) (q (w 0x34459144bd85de 0x101c206855481a3 0x138e27f8618881b 0x145e22a84b10935) (w 0x14663a484f70e8d 0x1eca29eca4b0e75 0x1b3429a453f83ee 0x152632782008a6b)))) (q (q (q (w 0x2f522aec45b1201 0xdb44e845738a46 0x23345c089a08af3 0x1dc440384968b13) (w 0xda439245e98ee6 0x95c3c78baa8bf3 0x1dca319c77314f6 0x1232321c74516e6)) (q (w 0x1c554448d8d52 0xc361868bc28c9f 0x119405780ab09dd 0x2d92055c29f10ee) (w 0x273c014465589ee 0x21f423885f28ccb 0xe2446f868d0b8e 0x14b43cf86f90cf2))) (q (q (w 0x17ce3cf86dd0b26 0x1ef43d98b3516a1 0x1a9c27d467183ee 0x18440ca863f166a) (w 0x2cec338825104aa 0xe42f6463f83ee 0x170c27c89568073 0xfb430a88850d7e)) (q (w 0x199c3bb45c387de 0x172a333c7370e2a 0x25e42cf85cb8dd6 0x159450c8557145a) (w 0x17ec3108b11106a 0x172a338c35d105e 0x5bc16d45cb92f2 0xbbc13f8733119a))))) (q (q (q (q (w 0xd742fd866b0d06 0xdac09684e68d5f 0x172c35b8287106e 0xd742fd862112f2) (w 0x139e35786010816 0x19c42cf8bc90b25 0x187450c8557145a 0x17ec3108b11106a)) (q (w 0x102c1ae882f08e6 0x23b22cfc5650c02 0xbcc205859f079a 0x187433b88d70b26) (w 0x11cc2fd86831622 0x1594300835d105e 0x1a642a984288b3f 0x10b4006848e8853))) (q (q (w 0x130c04e844d0c2a 0xf3c21485ab092e 0x1aa434c868d0792 0x20a458888350f6e) (w 0x11cc2c58801113a 0x1594300835d105e 0x7ee352874d03f6 0xe7c48b84f70a65)) (q (w 0x2c4441a858f03f6 0x15942e589790c02 0x6543a6858b1002 0x1b8a0fdc25b04b2) (w 0xa1c41b81fb09ce 0x18842cf86710b96 0x11cc2c588010bf6 0x1594300835d105e)))) (q (q (q (w 0x2004357874d0f06 0x220a0fdc74d0b16 0xd221cfc4dd0882 0x238a1a4c3710f46) (w 0x4e4467442986e2 0x8ac00c859a891f 0x2642664019845a 0x1edc35981270de6)) (q (w 0x139e0c485e48457 0xfce22480cf07e5 0x1bcc3e783330cd1 0x24822c7c38114f6) (w 0x743a945e58d4a 0x1abe096817c8ce3 0x7b426b847b069d 0x159424b855707ce))) (q (q (w 0x52c0a4897688f7 0x52e2e0882e8293 0xc2a35bc859147d 0x7dc5be430b89ee) (w 0x9fc142863e8dab 0x1b5432c8835050e 0x1dd231fc5fb0e0e 0x148c33346e393e2)) (q (w 0x1ddc50b876f0ee6 0xa0441346679002 0x124c0ce46eb8512 0x1ffc53d88fd04ea) (w 0xd2a13ac9fd1662 0x15fc3b746ed84fa 0x2b1a389cb310352 0x1c765988a7b06da)))))))))) (q (q (q (q (q (w 0x18ec32e825d1019 0xabc38e819d0392 0x283438982dd05be 0x1dc40f88a7b0702) (w 0x2cc44fe858b02fe 0xb6a0e4c61b04ea 0x72417683930dda 0x7b44fe8a7b0c36)) (q (w 0x18b442041c984ea 0x72613a817f0392 0x29ec13ac01d0e6d 0x277436187748727) (w 0x1dbc0ce843f075a 0x126c24e85bf0a02 0x28342bf85210a82 0xc9c3e884b70fe2))) (q (q (w 0x30453d87ff0e2a 0x72406b875f018a 0x27f43b88b310726 0x5fc40280608393) (w 0x6a453d807b0c5e 0x7243ff857f0ede 0x7261c98715018a 0x1ffc0e4832717c1)) (q (w 0x16f43ba41c994f6 0xe4e21f84f50b46 0x1aba0e4c1c91661 0x15f40e445a380f6) (w 0x160459841c99662 0x255a0e4c1c90e5a 0x20d42aa88830be2 0x16f60e483ed0e0e)))) (q (q (q (w 0x1dd2316c9910ee9 0x52c3ac447d88fa 0xe1c2f1462f8eae 0x1b7429684350b2e) (w 0x17622f1c1c90f3e 0xe2417f830311f6 0x176634689790392 0x182318c1c90c61)) (q (w 0x18ee0bf87530ec2 0x2eaa32ec1c90f71 0x24643c0468d8392 0x4b41ae833c8d5f) (w 0x137c2b586fc8d87 0xfbc26646ed8392 0x49c1f946fd8256 0xfce47b842a824f))) (q (q (w 0x74414382ef0625 0x1c7603e88948e27 0x22bc143823911c9 0x116c3ba42398392) (w 0xa5e14b877488b7 0x1dd214dc29b0ee9 0x13fc3ba45b98b72 0x174e2ce85d289ff)) (q (w 0x1dd23d1c7bf0ee9 0x16cc3ba45af8b5e 0xe3e0e4838e8b67 0xa9a1c4c1c90711) (w 0x167423442a78b3a 0x17860e485e088d3 0x177a2eec1c90bb9 0x11543ba45df8392))))) (q (q (q (q (w 0x116622c877488ab 0x165222fc45f0ee9 0x7242c945958392 0x17d60e485f48b27) (w 0xaaa2fbc1c90bed 0xa7c3ba42ab8b3a 0x17362e68774853f 0x165a1c5c1c90715)) (q (w 0x72440845978392 0x1ee642187748f5b 0x1dd2281c59d0a05 0x224c3ba47bf90ee) (w 0x1fe644b87748fbb 0x1dd2334c1c90cd1 0x72445147ff90ca 0x20162ce89049003))) (q (q (w 0x1e7a35cc1c90d71 0x72443e479f8392 0x17ee0e485fa901b 0x2272382c1c90e09) (w 0x7243db48118392 0x1c1e0e487068f6f 0x1dd240cc1c91105 0x23743ba482390da)) (q (w 0x1bce0e486f2906f 0x1dd2421c59d1271 0x26343ba47e58fca 0x1c260e48708908f) (w 0x280a425c9f70ee9 0x27cc3ba48558b3a 0x21962ce894490b3 0x27fa435c9dd0ee9)))) (q (q (q (w 0x16744fc486d8b3a 0x21e62ce89a690ef 0x255a3d2c1c90f49 0x28c43ba487d8392) (w 0x224e51c87749107 0x1dd244acaa70ee9 0x16d43ba489795be 0x226e2ce8ad68b6b)) (q (w 0x1dd244ecaed0ee9 0x2bac3ba48919122 0x229e49f87749147 0x2332454c59d15f5) (w 0x2bdc3ba48ab8392 0x2c3c3ba48ad8392 0x22f65868774916f 0x254a460c1c91601))) (q (w 0x72441e48cd8b3a 0x1bfe0e486fe907b 0x1dd2461c8c30ee9 0x7245be446588ca) (w 0x119f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(12,72845455328593169156931736),(13,133605495619799),(14,1581239),(15,1121499123901980838),(16,1089990971020664967),(19,128657491894475),(20,118761685926023),(21,1094478076094898315),(24,8486497689285307326664),(27,524949448326762068645235654812),(28,616567893005278442977163165847),(31,2596413366571885129873384928395282),(36,4722848401019082498074),(37,544759510679549847462585991314),(38,792727553399939208),(45,8929138465216331677835),(48,10470228001),(49,58337054090517623562469515),(53,38689795678261537136836622),(69,981884784526180375),(80,534854176828936409132123234440),(81,8117414157133615882380),(83,136351656902706),(85,8966135553199758074039),(88,1089987120515678387),(89,64987511238522682488291475),(91,64383048328715367900954771),(94,7121285482350571135129),(97,157233317101590),(99,544751652587908354480348020884),(100,842273747645841542),(104,11437373171306787553299),(109,118477903405421912725274630),(118,9187455941986816770182),(122,8855473083357954695207),(126,1558304301049856059),(137,333304858486767638),(143,86447346507247450219020379),(144,1121493075581141025),(145,9187320822455069933703),(147,12766687287315840819219),(151,27202970889757340920266758),(159,851278746333962378),(160,1094498968694907027),(161,3449175),(164,14020070494798304485403),(165,544998784414605372),(168,32644945142686766466457614),(170,72544035498877165318299690),(173,8117432186374928293921),(176,8117288054694580748427),(192,100617193595030),(194,12618090917005437362198),(201,15975362285431414972430),(202,222104838832168),(209,1053912687723634714),(210,11437526317883373985814),(219,39216931939441972540383522010923368584),(223,981886983751221391),(225,819738703655338010),(228,129),(234,36271648864106050285371436),(235,131957100593194),(237,126455515504777),(238,131957033328807),(240,11806956600814805155872),(243,126458670014677),(244,15201198109302985654319),(253,74962034730069013874352183),(254,17531121683048928624328710),(255,32038452901873012317683722),(258,34456525938062699905761286),(264,73148646149317538956542123),(266,8117432186925086769185),(267,1094495670428688586),(269,18438258805648117498970122),(277,576510785048805395),(279,1080994218401595534),(280,1085496715363328157),(284,34758794277445106273533967),(285,11142342363015744405542),(290,113648177709826069652488308),(292,9150449853955188408377),(308,9150666030035837517881),(311,136355885293748),(314,1581110),(317,1080969475833340078),(325,792356586586645258786186911776),(328,34456525915544701768908806),(329,3984978658962830868494),(330,7932928700348475007112),(331,100617462112370),(333,102816485367922),(335,102816619585650),(336,64987289796530653948436616),(337,8929210537655118545042),(339,819754100241612915),(340,1103514962096447634),(341,837769598262722675),(351,116560246309013),(352,8966176086146227085451),(356,121508719665298),(368,12886179901),(369,102814740209757),(373,960756330244811201601631387680),(378,977399328853729337),(384,166029410254886),(387,31736664204860319722733592),(388,36270136028414079079350296),(389,13355960685452451438683),(390,55315034689386229911437448),(392,1117026310801514671),(393,6368939076971017257972522568499240),(394,56826413324833400894414988),(395,1085494516071604377),(405,1504261105521393678),(407,183623811121199),(417,1094475326912929942),(418,576510784042172430),(420,7121285483449277431961),(437,172627285393437),(449,4464634545524142047297),(452,1441187618913452080),(453,1441187618913452064),(454,108203325485551235583762519),(455,1441187618644951072),(456,7969808679346279465096),(457,97863179329587),(463,576519582283128917),(465,6936682921528952782988),(471,576523981403414615),(489,995413729243398294),(490,3357699280217553043471),(494,53198934889711962890010758),(495,71334740861516985543000203),(496,15052962048396000591900),(497,981886985562406939),(498,1121523313090437255),(500,3357699280217485934598),(505,826971452515142071625730637838),(511,1094496219915960474),(512,1053962723422060682),(516,238047489024038),(518,1630361895557537869),(522,111611974221965),(527,616567288136468207895427080342),(532,132504104689821),(541,8892303533211192443049),(542,55617339787097661344317466),(554,118211795902578),(556,120410819158130),(557,120410953375858),(559,118211661160562),(560,1094498968963309715),(561,73148498570862451714842824),(562,8338910223695174844530),(563,1090000316467355818),(564,981901281160478835),(570,13577312603837364183087),(572,9187568539678109270162),(573,940943845724080294948726726754),(574,1035946121862733938),(575,8080516178031825715357),(576,1121528812863561843),(577,73752592532275843088703636),(581,17531416866987303042629638),(582,1932092624492707862),(583,986394433817034909),(585,1121502422638174368),(586,28110587807869520008265734),(587,1630365194696540234),(596,73148498570861897797746822),(597,116010826260627),(599,136903762043084),(604,136903761952921),(606,960732746783178471124440047654),(607,11142090152090762821673),(612,130870942632526845019684878),(616,1053963273782313099),(625,1094503917570711699),(626,1035946124077547667),(627,544759209185919669107931947148),(630,8486367065094702358570),(631,1094477526070411414),(632,1094495120471548054),(639,129208120270962),(641,15436898419),(642,1089998668676251814),(647,13208413754460270542886),(648,1010267275345448851108805279782),(649,16108044397),(650,1121502421832769696),(651,1094492921246458006),(652,8634112156672665083962),(653,8782736489774992637541603795533838),(654,72544183090809514660061227),(661,869291496649851040),(663,1288149344155197472),(665,36271648864101102147436584),(666,15053083657681976754216),(667,4239479217460481894408915371786376),(668,70370489188366),(670,8634112154473641828406),(671,91277847448039477437923375),(673,282266651374322594358569009170),(676,14905446625006609326090),(677,74962293209714411527602344),(686,1094495120403849351),(687,547222696003848361992449523848),(695,33853944816841031007174696),(697,886401642377635721902182293551),(698,1974318),(700,1094480824873951402),(708,38687840102699596475850778),(711,2398342472750273396758),(712,1657386792527921232),(713,1657386792527921200),(714,1657386792527724592),(715,1657386792259289136),(719,2596445569032944605642687047434288),(721,1288079525166833686),(724,986394433816969373),(726,8929287110393857392779),(727,134705409581170),(728,4464621023177971605563),(729,124808731189362),(730,1099002568590942322),(731,118210990121095),(732,134154512908402),(733,1892398),(734,517972787597107282),(737,2596433186307415528659340018991110),(741,2596445569335397615133311635980337),(742,136905641074802),(743,13355951674953587712047),(744,136355885498585),(745,134704402956403),(748,517290348698303259407778375541522428297268),(750,1693419988130267224),(751,1693419988130267192),(752,1693419988130136120),(753,4464621020979015458849),(754,1010262439420710375717817466898),(756,13356523701934580719690),(761,2596448044913060119434278767820840),(762,208914994790460),(763,208914994659388),(764,1035913683047817277),(765,432),(766,66528171884636),(767,4169446096402129764412),(768,59379802447931),(769,544997684231733304),(770,544971292731113504),(771,544759209186050283942687490201),(772,213856219643910),(773,1666398390298755122),(774,216055242899462),(775,218254266155014),(776,213308745809960),(777,34456525915544702910005266),(778,222652312666118),(779,224851335921670),(780,133605830647955),(781,3449143),(782,3481969),(783,3514655),(784,3547451),(785,544997684231667760),(786,65288783476248604570755222),(787,13208332681419566800943),(788,8117288054694178029595),(790,842266599142613106),(791,72544183117861903179186236),(792,3154378778),(793,74962256289195862197280815),(795,1441187618913386528),(796,1094477526070321287),(797,788225052746711073),(798,12886179873),(799,4722875448455370039343),(800,3186983),(801,1080966169512763424),(802,3186987),(804,1121530461929537689),(805,504449343190302792),(807,8929061901823173116039),(810,517976086736068650),(811,2951812344557387202574),(812,3547439),(814,11806425149670160793647),(815,3186995),(818,9150679559528632696967),(819,74962256289190369471160367),(820,30790016974870),(821,3547447),(822,4722848400468722704410),(823,3383611),(824,1499200),(825,32644945066126123295170586),(826,13208332681418425950255),(827,1441187618846343216),(830,3088705),(832,13577884630816545112111),(833,3547457),(834,1950088878576943126),(835,3099395317538511470598),(836,3318099),(837,222656742391880),(838,62129386946608),(841,923349534779752584),(843,3481935),(844,3514703),(845,39216688545572550453213186462837874828),(847,3187027),(849,1824024375511933004),(851,4722830383870988599310),(852,3514711),(854,106115020071065),(855,9150666053128802877545),(856,106115489931417),(857,3514715),(858,3431499767861029175324),(859,576519582283071558),(860,409875400350056518),(861,100617461899411),(862,4722848424660730306640),(865,1414180315135959090),(866,3449191),(867,3481959),(871,936852637953032328),(872,9150638968851158327395),(873,136901614207129),(874,4722848400469058273327),(876,132504104468541),(877,102266997989527),(879,34759827421229969580310534),(880,8966104026351018393747),(881,1017933926738837618),(882,9150639008432972570679),(883,3449203),(884,36272091640008665385730100),(885,284758549830683712087677796358),(886,63779258458189),(888,12482994203),(889,2147696662),(890,11806492703664504242205),(891,36573880323514957748928556),(893,9187573043827760636039),(894,190221619183627),(895,35738154827808),(896,3383659),(897,6789122479188201341063),(898,420),(899,424),(900,517970588104065111),(901,8633923006042299809964),(902,1116998272919207993),(904,117659959230487),(905,52174531574125303540517569615538561070),(908,869295894897623197),(910,7453272829182474403979),(911,9150404801458388541468),(912,9187564034976151478425),(915,65289927079803932852248712),(916,6125867125761287662362824324538382),(921,1441187618846343200),(935,1035945574924869696),(942,981902378725490711),(944,869290946961080477),(945,986391134678147211),(958,8929210537655118815371),(962,916150591401302634678472015922),(964,14020507366507517141052),(965,14832836817),(966,2548015),(967,136354877808745),(968,8486484158686758821927),(969,1288079525166710806),(970,11806425149670160719904),(971,3449209),(972,119311441690777),(973,13872496542763753201752),(974,1035947773545725979),(975,413),(976,119311240405195),(977,842271545871089778),(978,517972787932479526),(979,990912328303599755),(980,128108541304966),(981,986406529451647123),(982,2147663886),(983,1094475876802961555),(984,3547423),(985,11142297321521979711530),(986,11806425149669892284448),(987,428),(988,986406529451376754),(989,1288079525166710798),(990,11142315338119512449038),(991,1017928977057505394),(992,990912328974688403),(993,1032515441575166139012942635034),(994,1932092074401251350),(995,576524531696025650),(996,14020102020550418194477),(997,136902151053472),(998,118211527385238),(999,576496490458316832),(1000,1121523864993988761),(1001,106115288629401),(1002,93693927983656080322551830),(1003,1085473625417785504),(1004,120407060603014),(1005,3416379),(1006,1117016966630621298),(1007,102814874558598),(1008,118761685377159),(1009,3099395317540793450536),(1010,986407080079966322),(1011,3481903),(1012,4722830383871055749134),(1013,576520133112717354),(1014,1040432131183337622),(1015,3416445),(1016,1121530462063755417),(1017,136352328237113),(1018,1121529913448865973),(1019,842267148361449518),(1020,8670811988389457387634),(1021,3416411),(1022,4132358931477682290728),(1023,842273746773524594),(1024,48384350666807),(1025,8892253978219376779400),(1026,8043753311868605218931),(1027,128658296430691),(1028,66196252509633430609363084),(1029,14631010331),(1030,66528238829624),(1031,118211795427475),(1032,416),(1033,13577839532692562870320),(1034,842274297670213779),(1035,14631010397),(1036,58830046847058),(1037,1116994424628682904),(1038,869297543829495962),(1039,65289669010057027776749704),(1040,102816753819802),(1041,124259646742642),(1042,1918659564040838266886),(1043,32340684347767820887670790),(1044,3416435),(1045,11142315338119445266446),(1046,576519582752784426),(1047,63779258589244),(1048,12886147105),(1049,990912328639144083),(1050,3481963),(1051,124259109585010),(1052,1035927981531652239),(1053,3416427),(1054,481918149437308975),(1055,1711429987989159996),(1056,157233317150742),(1057,8523377665534265466995),(1058,856711332602670283501880361034),(1059,986399381619105906),(1060,1121523865061171353),(1061,68312389450507019835555954),(1062,8634112159971199967296),(1063,9187577558973267247304),(1064,4722875425365424463904),(1065,1914056233065988110),(1066,569508639874179046496250413171),(1067,34456525915544702910005271),(1068,1017933926738862194),(1069,1859759),(1070,17833685210871661313736710),(1071,146093549247474162482050031626),(1072,136355885252797),(1073,74960522106096258303393944),(1074,6863013045421294633075),(1075,1094477526070542490),(1076,869297544030929050),(1077,1121520564580032626),(1078,58337570698438026057629811),(1079,136905573990569),(1080,118211594494102),(1081,4722911482202137485337),(1082,120410617782426),(1083,6899902034917157068915),(1084,134705007009907),(1085,27506272503542194532073478),(1086,63779392733266),(1087,66528171720760),(1088,576511335945879578),(1089,1117016964818419826),(1090,3357685765020355543046),(1091,1053963273782313164),(1092,1441187618644819997),(1093,162181455118376),(1094,12885401659),(1095,1288061931168702486),(1096,1099002566443196530),(1097,134152365400178),(1098,1117016964482875506),(1099,986407080079450226),(1100,106115221495961),(1101,1080930438875078768),(1102,842274297670066290),(1103,66528171753532),(1104,224307956056145),(1105,846779546565165170),(1106,576517383058546710),(1107,842274297670320242),(1108,1121523313761656947),(1109,32989308665882),(1110,6567554351181762887706),(1111,4722884429266077171738),(1112,1035946675981140168),(1113,6899915547366716153995),(1114,8965964399368870273158),(1115,986406529921523826),(1116,1288077325875019802),(1117,13208413754460270772294),(1118,986406526230118514),(1119,3408064),(1120,4966629390),(1121,1121520564311597170),(1122,11585037213481465954351),(1123,1080983769819512859),(1124,1058466873409683661),(1125,1396163716999209010),(1126,1062978718233084019),(1127,265742617940451370),(1128,1053958323832209555),(1129,1053937981793214605),(1130,576496490189815840),(1131,62129588273200),(1132,33853944816850376856051752),(1133,10551947485560401297437),(1135,224854490456104),(1136,3210111812980367835146),(1139,7969822195093433688212),(1140,186368428949510),(1145,3506289),(1146,27506272508045244336586758),(1148,1666466560019808338),(1150,1085473625619144864),(1152,118211594018951),(1153,14020102020550821240924),(1155,34458149440711615975153682),(1156,972895730301067417),(1157,183624683593798),(1158,1378133375638200343),(1159,869298643475431581),(1160,968389381894381703),(1162,1053962721878720659),(1163,1630361895557636173),(1165,14020070494803673833564),(1167,1058466873409495179),(1168,846853145309220564801958363154),(1169,6826088033726422433932),(1170,292766415063482400),(1171,1089975025887764626),(1172,8929066404872709161106),(1173,1318502717786347765770225310580742),(1174,35738087718944),(1175,27506272508045244403736594),(1176,1540287703315832914),(1177,940931148387079202435282509884),(1178,1058452027854921882),(1179,202317723664461),(1181,1666466566462398514),(1182,73148646149317537614151818),(1184,121510733349021),(1187,1540294300318351379),(1188,1121528814004502732),(1189,1121502421899804825),(1191,1441187618846277664),(1192,8929070911221921120426),(1194,1116992770998689846),(1197,19647221532260593261871119),(1198,7969898749689559433364),(1199,7969822195093433688214),(1200,100615582834826),(1201,986403230916870298),(1204,6494033124652764741768),(1205,842273747780182166),(1206,7674714826158548025480),(1208,819738705199775883),(1210,986399382491603098),(1211,1711434386572542012),(1213,13208413748962376736809),(1214,1288077325875019790),(1215,6368958884011645846577117779017768),(1216,7464543302034975121872213387386988),(1218,936836692819640369),(1221,1121529913046376658),(1223,851282596369686674),(1226,1089990971155439762),(1228,12618090910408166268950),(1232,576493741612023834),(1233,1950089428668301334),(1239,106115489964192),(1240,1612413468148555814),(1241,1117024664621359281),(1248,224854087524358),(1249,1441218405574549536),(1251,1747432393037717551),(1252,222657211752454),(1253,1819489987075645487),(1254,102816485294234),(1257,869298094323531929),(1258,12953428125),(1261,106115557032093),(1266,136903762042904),(1271,1035946125889290374),(1277,1040432681274695830),(1280,1040449725651321031),(1282,31131758528153741401669642),(1284,576487143736950822),(1285,11437499272096421175334),(1287,6369444173129812637842476311650351),(1288,8670987648569556943002),(1291,126456051392551),(1295,1504258906229702670),(1296,70371898556438),(1298,7674768869354546372744),(1302,35738087735338),(1303,824256600088977543),(1305,986399381686542483),(1306,995415378779332754),(1309,224308023312483),(1313,968374537145409671),(1314,16175153379),(1315,1974499),(1318,53199082463666751589662856),(1319,869297544769216672),(1320,6789163015433339715732),(1323,792729753094504583),(1324,96218677321863),(1326,9187577558973266985127),(1328,990912328102027403),(1329,1058466873409249419),(1331,13577348635934797389872),(1333,7969898769480768733332),(1334,1558304301117038618),(1335,16174973137),(1337,1117024664621359272),(1338,13355929156955920621615),(1339,4722884429816101527578),(1344,136349643120727),(1347,136353804386393),(1349,1049465171511795922),(1352,106115221545120),(1354,115459191160925),(1356,1121502422637977753),(1357,544999334170386520),(1360,12953485489),(1361,65288783476248604570755208),(1365,13208386729564038815782),(1366,224308023345251),(1370,75264635363083714307678375),(1372,12618554848791562485782),(1375,1630361895557619754),(1380,968375087236792473),(1385,842273747646120104),(1386,134706416476340),(1390,13872496542763753201720),(1392,990912328102273181),(1393,1058466323049701515),(1399,6899911046515666509959),(1400,1121529912375025817),(1406,7626485627525553365355790273511464),(1407,11437499272096421175318),(1410,828762948898177171),(1411,8486484121854260568154),(1412,14630608971),(1417,183623408468015),(1418,1504258906229653551),(1419,1396163716999208998),(1420,869298093987987513),(1424,166029477404710),(1426,1819518574713471015),(1428,968358042658816138),(1429,118207768879242),(1430,1121498024188764299),(1431,3506368),(1434,222654258888719),(1437,13355951674954057474095),(1444,297140974715081595626671513649),(1445,12081045679),(1447,6863017558368784269427),(1450,846779546430816403),(1451,10847144907794660253719),(1453,6936696433977169445003),(1455,1914089222441812010),(1456,213858971246598),(1461,1121529912375124149),(1462,213858702778378),(1465,508942495980576800),(1466,11437526291494759424041),(1467,767614100285683728870908674075),(1468,869297544769175709),(1469,2176950012070290743302),(1474,3911169165217732329512),(1477,11585037196439035723823),(1481,1121523314298642585),(1482,7261399777570449922909246547361830),(1486,103916399558813),(1488,11142045110595588571147),(1491,9187577548526832779416),(1492,508942496047685664),(1494,1080983767806246939),(1495,576510784042172438),(1499,2351296),(1503,8117490718327281238164),(1504,66196547657538609962229900),(1506,7969817691493806317718),(1507,105556270645270),(1509,4464621008333423632416),(1510,7674566196924746129544),(1513,98967926169768),(1514,108203104088588605979025455),(1518,106115422855328),(1520,132504104665241),(1521,1117012566838542363),(1522,136902151053469),(1525,8929075414271926919334),(1526,106115221528733),(1530,75264487757631218289139880),(1535,14905478146905801613352),(1537,136902151110809),(1538,7121271971551621939357),(1547,1117025763125854268),(1548,12953329692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569789,get4 s2569789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28223d7c7af0ee9 0x7243f448dd8392 0x238e0e48a208fd3 0x29da472c1c91341) (w 0x167460b48eb8392 0x23be2ce8bea91db 0x1dd23c2c59d0f09 0x7245d7446188c2)) (q (w 0x862ce802091e3 0x1dd2254c59d0951 0x16743be46e18dc2 0x186630c87748efb) (w 0x1dd200dc01b0ee9 0x72435348b5916a 0x85e10b87748d4f 0x249a015c02b0ee9))) (q (q (w 0x72444048f78b3a 0x5560e481549103 0x1412264c1c90991 0x219c3ba45058b3a) (w 0x8462ce821090cf 0x107a47dc59d1279 0x16744a8441f8b3a 0x23560e488d491ff)) (q (w 0x1ca228dc1c90a35 0x167423147298392 0x24165b5877488c7 0x2b5202dc59d00b5) (w 0x72437a49138b3a 0x22be0e488ae8deb 0x229201fc1c9007d 0x72403548a58392)))) (q (q (q (w 0xebe0e483ae80d7 0x20b23fac7f50ee9 0x7243f5482d8392 0x24660e489808fd7) (w 0x14e235ec1c90d79 0x16742e845398392 0x11e62ce84788ba3 0x1f0a21ec1c90879)) (q (w 0x1dd23e1c7750392 0x167423344ef89de 0x16b62ce85ac88cf 0x265248ec59d1251) (w 0x1bec3ba49278b3a 0x1f1e0e487c68df7 0x1f2231cc6390ee9 0x262c3ba47c98392))) (q (q (w 0xa8e2ce82a29253 0x1f3a1ffc3ff0ee9 0x72433647cf8392 0x240e0e489028cdb) (w 0xd12439c1c910e5 0xb043ba43458392 0x70e0e481c28583 0xbaa0a0c1410ee9)) (q (w 0x15e43ba42eb8392 0x1260e480488af3 0x1dd22c4c1c90b11 0x7240d144e389c6) (w 0x21460e488508347 0x193a2cfc1c90b3d 0xe43ba464f8b3a 0x13c627887748073))))) (q (q (q (q (w 0x17ca28bc5170ee9 0x7242e145f38392 0xaa62ce82a88b87 0x1dd2058c59d0161) (w 0x7242e5459d8cca 0x2ae05587748b97 0x1dd21cfc1c9073d 0x724115455d8aba)) (q (w 0xc4618887748457 0x1b52332c1c90d6d 0x72431f46b78392 0x18fe57887748393) (w 0x18da1a1c3430ee9 0x18441ac83390432 0x1a0c17982ef05a6 0x190c3a943398c42))) (q (q (w 0x1dd60c488088dab 0x1d443a088c50ead 0x231622d84009013 0x17b249cc5c10bbd) (w 0x13dc5af493d8942 0x2c1c2ab493f8e0e 0x1fae38388350fd6 0x17d24a1c79f0ddd)) (q (w 0x5aa4a2c79f0df2 0x2aaa4a6c0a3028a 0x7542c949518a46 0x2f5439841d58b2a) (w 0x19a24a9c7550eae 0x1dc0be4957850e 0x26640a1870492b3 0x259e290859a92cb)))) (q (q (q (w 0xdea4b7c1070111 0xb0c1964973844e 0x25e63d885fa865b 0x1aa4c0c07b0a71) (w 0x2b82035c56507da 0xd42a5498387ee 0x89c0cb80190d9e 0x152e1298b948033)) (q (w 0xbdc2ef867d0715 0xb6c5ab82d88cfb 0x9c4033809085b7 0x77c162819c84e3) (w 0x14e2162c39b0732 0x4640b242398472 0x68412a823e8d9f 0x261e0b98b6d0c22))) (q (q (w 0x1b8c30c80a91179 0x11cc43e46199096 0xec428544438886 0x30428d43b1879a) (w 0x212e17b838a8a37 0x26262fd86830711 0x2042317c62f0eb5 0x10f24c5c83f0fde)) (q (w 0x19ac2fd443d85da 0x2646471872c931b 0xe6a327c0e90c9d 0x1640b3499386e2) (w 0x1f143db404f809e 0x5860c4816080b3 0x1f160bf804f0c79 0x1ab64ea86ad0339)))))) (q (q (q (q (q (w 0x105c139890f0095 0x1945f68089010e 0x62c09a813700a2 0x9cc4b640518f32) (w 0x14dc1bb8379033a 0x1e64032805102ca 0x3bc07d81030202 0x7400280eb0316)) (q (w 0x1401980ea80a3 0x11a400d4065803a 0x1944ed8b5a8207 0x7400280eb0316) (w 0x45c03187d280cb 0x14075818b00ca 0x672031c051003a 0x2e407c8bed0d62))) (q (q (w 0x7400280eb00c6 0x19444c89da80cb 0x14075806301f2 0x1f4c4734063803a) (w 0x62c1bc89db02a6 0x19435886ac80cb 0x14075805100c6 0x15043e84051803a)) (q (w 0x19619187d680c7 0x40a0c5c0511651 0x1b721bcc3a909d6 0x4740e144178f3e) (w 0x1c8c1b787450a6f 0x97c3b0863b0736 0xc7c1938325033a 0x23aa2a0c01d0702)))) (q (q (q (w 0x1fd431dc745023a 0x164c0ce852106da 0x98c12f83550e46 0xe741cc8719049a) (w 0x1cdc28984170a82 0x1dba131c773003a 0x224c2e08add0b0e 0xb1c15d87050f2e)) (q (w 0xbb413187770ee6 0x9f41b58744858f 0x1d8444a836f0e46 0x188412f885b0736) (w 0x98c163819d0bf6 0x52c1aa839a8733 0xb1c0ce825f0732 0x98c3bb87710ee6))) (q (q (w 0x1eb44c9806084bf 0x1b44c98a4c858f 0xa1c3a288b3058e 0x65c13180a704fa) (w 0x1c5406281e503be 0x7439b825f0646 0x9f442d888283cb 0xc8c131801d014e)) (q (w 0x160454881e504be 0x97e0c7871483cb 0x1d140bf888f1831 0x97a131c7b70c3e) (w 0x7439b8263018a 0x63c29b872284bf 0x98e0bf801d031a 0x79412f880708f5))))) (q (q (q (q (w 0x204441d879f0df2 0x1dc42c087730b0e 0x22f44b888c4858f 0x46440582c70282) (w 0x97c42d817f0386 0x7940c7818d003a 0x236c16384508387 0xc391880b0d42)) (q (w 0x1c403b8119031a 0x1bcc235809d0c3e 0x229402c88f30f5a 0x70c3af80d70766) (w 0x16043b985870ede 0x7439b81e502fe 0x2744748450831b 0xecc452805908d6))) (q (q (w 0x1eb4379803d00ee 0x1bfc2398b488387 0x796417898b0f9e 0x7a12fc3f30859) (w 0xb1e0cd830f15de 0x5a21ccc2d511a9 0x253a1cdc9410266 0xfce1ae87330e26)) (q (w 0x48a20bc6c70e0d 0x13cc4434123858e 0x1c40958178858f 0x13ce1b98b5488a3) (w 0x14de38a80c50de5 0x18e444e81df1245 0xdcc1ba87df033a 0x53e451814f02ae)))) (q (q (q (w 0x2a0abc26114ad 0x115c05b42618f56 0xd5445a82e0816f 0x1e5413487ce88af) (w 0x13222a0c79f0cf2 0x95c350c5fb00f6 0x1e403986088d5b 0x18c40218b6c80e7)) (q (w 0xac44e380730482 0xb7416c8605012e 0x1cf407a878704d2 0x1f9c382861b0d5a) (w 0x1e61c085410e0e 0x14a428583c70bb9 0xf448586868a53 0x221446084c7099a))) (q (q (w 0x150622384a50946 0x2d3a21ec43d0f9d 0x1a645974605960a 0x10742d64687865e) (w 0xfdc130820f123e 0xfde318872c84c3 0x18dc1c581d112fd 0x14c2389c6830c42)) (q (w 0x6b430a46cd8d9a 0x35c46582df164a 0x1d862c2872c8e33 0x26121e9c0df07a5) (w 0x13dc3c047958862 0x1eae1aa833a8f2f 0x17ea3e9c45f0165 0x53c43347d79346))))))) (q (q (q (q (q (q (w 0x1460048050829f 0x21b2081c1031469 0x74431485b803a 0xde0cb803690c7) (w 0xcd631b83350479 0xb7a31bc43f00b1 0x116c26a486d8512 0x5060a0861889ab)) (q (w 0x7f2441c02f0d25 0xfb455f8555043a 0x87620b8aaa83fb 0x1f3a20bc13712e9) (w 0x1684246488585da 0x32c43986690f6e 0xc0c30840cb85fa 0x270c37f88d506ce))) (q (q (w 0xcf2246c79f0cf2 0x1bca19dc33b0086 0x1cda19ec8ab05a6 0x12e408b45a191d6) (w 0xecc46041178652 0x221e135872c90e7 0x223e03b83b7085d 0x1dc06dc60d01b5)) (q (w 0x1e4e22887bb0f26 0x238a3ddc4c90bf5 0xbc1c84893818a 0x227c3bb439181c6) (w 0x22ce5238894913b 0xa1c50580f305bd 0x7d44c340f38cd6 0x23ac457865906be)))) (q (q (q (w 0x7439b82390bf6 0x8e41b088ea8473 0x2fb211cc01d0e6e 0x6321b0c01d1036) (w 0x7d4412481b8b0a 0x138439148af83de 0x275429544e1913e 0x22d650b82dc8a57)) (q (w 0x22d2295c17f0a55 0x22cc3b944ff89fe 0x255c35b81c904fa 0xc9443183710e8a) (w 0x1c54062872d05da 0x2252431c7710332 0x72413e8773148a 0x1dc40cc801d014e))) (q (q (w 0x1d1409080a7050e 0x1cdc0bf886316f2 0x14ac40d872d003a 0x19ac27f889490c7) (w 0x17ec17e827d050e 0x31400e8777014e 0x22d659a819489ff 0x1a1650b86850bf5)) (q (w 0x206c396812109fd 0x66400e87370e2a 0x218c2958b790e8a 0x13fe50b87d68243) (w 0x484176801d0b06 0x7439b80c510c6 0x48640d872d0e2a 0xddc02f82c502c9))))) (q (q (q (q (w 0xb14279800a858b 0x9b4139819d0fbe 0x29cc421854c86ef 0x67c50b83bf0a0a) (w 0x14ae2fd866b05ba 0x14ac247827d014d 0x1ddc17e80c5003a 0x1e3416e448f8e2a)) (q (w 0x160c3b78a170f66 0x123c2bc81ed0426 0x1ddc17e8377000a 0x314126801d0926) (w 0x1c543968279033a 0x13fa109c26d04e6 0x1dc21bbc72d003a 0xddc2c1848f8392))) (q (q (w 0x1dca1bbc7730e8a 0x7bc308448f891e 0xa1c11c88cf16c2 0x2fd211cc01d0e6e) (w 0x13fe48287f50b06 0x8e42fd81a701e5 0xbe43bb848f09fe 0x1c5400e873705fa)) (q (w 0xab440d872d0ee6 0x1ec11e40f38e8a 0x84c07983768473 0x9cc136819d018a) (w 0x1cdc0bf812104f2 0x206c3968715003a 0x1a6419740f380c2 0xeb403e872d0f6e)))) (q (q (q (w 0x249c010849f0016 0x244218841112c6 0x12d43cc8069010e 0x2db429c41218066) (w 0x18d437e812d0427 0x1acc0c387450eca 0x9bc2dc843f0f6e 0x10444b1806d0242)) (q (w 0x12dc25a8799010e 0x454164815f09ce 0xa940c5810d02a6 0xcc19180bd052a) (w 0xe040cc82730d62 0x1cdc079814701e2 0xeaa05ec17f003a 0x21c04780690f9a))) (q (q (w 0x12c05d810501f2 0x4243f040f9872a 0x54e033800b02da 0x57e0b580670339) (w 0x6720c3c0bd13b5 0x61c1ca831d017a 0x54a0ccc0f302fe 0xbc2db89691282)) (q (w 0x1f3404841538016 0x5ac0b28941020a 0x19c0a98051026e 0x61c1ca80f30332) (w 0x12d4535410582fe 0x41406f80b50736 0x4160bf80f3030e 0x157c057810b0935)))))) (q (q (q (q (q (w 0x674033894d0746 0x54e00480df016a 0x12c24d84770205 0x42c3c58a24830f) (w 0x42e02581870f32 0x40c07c81bf02bd 0x42c05d81090936 0x62c1ca831d02a6)) (q (w 0x3cc1ca831d02a6 0x276c08280bd02fe 0x3e60bf8993017a 0xb12082c0e30e05) (w 0x2e4082800b026a 0x9b40bf8aa1063a 0xd22084c0f301f2 0x424098819d0532))) (q (q (w 0x3e413680bd01e6 0xb342e8801a8213 0xe6c0518165015a 0x44401a8083096e) (w 0x20e05c80df052a 0x6c15585d10599 0x5940b684b7026e 0x2c028805f0222)) (q (w 0xc7405c81050106 0x3cc084819d003a 0x3e413680bd02fe 0x2f407c826d121e) (w 0x1ac44d7819c80a3 0x1f1a041c0f302fe 0x117c3ee40a3850e 0x2f644a898f101e)))) (q (q (q (w 0x3e61398c0301e5 0x15ec107805b1199 0x28408a83a91656 0x98405f810480b7) (w 0x227c47684db0f82 0x1dc402d84b10f32 0xdf43bb87730296 0x5fc0198355003a)) (q (w 0x67407c80f30646 0xc8c5f080510106 0x1c8a02dc0f3033a 0x1cdc02d836f0c76) (w 0x20c1aa8051003a 0x1e3c4d8876e80b7 0x1dc43628583017a 0x252c0e485890e0a))) (q (q (w 0xd5400e873704da 0x1cb43918745023a 0x144041805b1036 0x1441be817f01e6) (w 0x1452640a18106 0x151c0f58839038e 0x2860508772817b 0x116c268813f0b71)) (q (w 0x136c40b85bf09aa 0xd542a7898b105e 0x22f409d80be81f3 0x2b8c5958517021a) (w 0xafc45640bf88b6 0x4265958517021a 0xe941d383db006d 0x160c0e380bd03d6))))) (q (q (q (q (w 0x202c08480051036 0x7405f8765102e 0x3cc191803304e6 0x1dc201bc17f0f96) (w 0x1dcc0ce803701f2 0xd5402880a106de 0x67201bc05b0106 0x1960bf88fd00ca)) (q (w 0x29bc28b86db1165 0x5fc5f0894b0032 0xdc032827900b6 0xdf4041822d01e6) (w 0x3cc041803700ca 0x116c3b2401980a2 0x204447587c30b72 0x1cdc3918745023a))) (q (q (w 0xb2c15e8355003a 0xc74028817f072a 0x102201bc0f30032 0x4741b185fb0b12) (w 0x7439b87230e8a 0x99c3968051049a 0x2e142d34037806e 0x293c01b405196ea)) (q (w 0x3cc0bf8019063a 0x18445b082128033 0x7d40f781a1034e 0x17ec32c823d047e) (w 0x16e1fc8974806f 0x1dc43a281930bf5 0x23c20d808680cb 0x23e28087dc8107)))) (q (q (q (w 0x85c41888830f31 0x157444b801902fe 0x250425a88308143 0x6431e88970142) (w 0x18f42db89408143 0x204a05ec0191062 0x141426784210ac6 0x2fe01280231202)) (q (w 0x9dc394830d0339 0x141405f87730afa 0x1b74012802301c6 0x133c21082290f3e) (w 0x1ddc2fd86591202 0x1cb409c80a1096e 0x224036824d00fe 0x1e640348091017a))) (q (q (w 0x20c4017817f0c7a 0x16644d940bf8032 0x24042678421017e 0x22404884b7017a) (w 0x5fc31e879900d2 0x2fe00c8831005e 0x260c3b9814b0ee1 0x25cc1aa80190c7a)) (q (w 0x2e4113819d04ee 0x24405f877502d6 0x12dc3cc877700d2 0x18f405e80a102fe) (w 0x28600c8831005e 0xeac0ce83bd103d 0x22205ec06900ce 0x2ec05e80bf8fc2)))))))) (q (q (q (q (q (q (q (w 0x2841c8810f022a 0x20c431e80e3005e 0x2fa050c01902fe 0x64418817f005e) (w 0x3ce00c8830817f 0x45408780bb0179 0x3cc071802f0722 0x6431e817f017e)) (q (w 0x414196816c817b 0x9dc0ce80b9061a 0x24425b80e304e2 0x1e64034817f005e) (w 0x2fe00c80bd0c7a 0x1431c89731299 0x22403f809104f6 0x3e631e806902fe))) (q (q (w 0x15da082c06d0fd1 0x160c20184210452 0x3e439b81050ede 0x24040108379017e) (w 0x9340508007000a 0x22403f872d0122 0x1e64034817f005e 0x20c405e80190c7a)) (q (w 0xbc41840218032 0xd2c4a6407f8032 0x119c2b088970b66 0x10c400288d70ee2) (w 0x106420d86930052 0x6741138bd3049a 0x20c1c8811503be 0x1dcc3f085b70756)))) (q (q (q (w 0x38c08780bb14de 0x8431e883100fe 0xeac1bc817f0032 0x2ec00385b70052) (w 0x1fc0bf80e3021e 0xa600c863d1062 0x20c3b7824d0c45 0x10c40bf8025077e)) (q (w 0x1e6425b877700fe 0xa42588a6f0ee6 0x9600c80211062 0x28600c89111061) (w 0x1a3405ec3870ea5 0x10c405fc5230c06 0x1dcc25b87770942 0x20c401484b114de))) (q (q (w 0xa4a07cc0190042 0x153428f84f51612 0x20c0cb806d0046 0x2e42b2897306f6) (w 0x5142c181670ee2 0x18f403f843102fe 0x1dcc20d84b707b2 0x1dbc00284b114de)) (q (w 0x1c010878b01f2 0x20c40148799004a 0x160c3b840238032 0x85c041c14b004b) (w 0x1e2c07c876f0046 0x1dcc3d084b70eee 0x20c401484b114de 0x8e1aa80190042))))) (q (q (q (q (w 0x1a6412b832b0ea1 0x1cb403687b711ae 0x6ec2c38771005a 0x2fc3b783bf0b06) (w 0x1ddc250807f0862 0x2b845378773096e 0xa425887a10f16 0x67441880e30042)) (q (w 0x18f4011837306ea 0x1acc42240238032 0x160c3b883ed0f6e 0x1dbc1df849f087e) (w 0x10c45708765017e 0x12dc3bb84a101c6 0x12c453787730f42 0x106c0bf878b0046))) (q (q (w 0xa431e80210f32 0x922016c0191062 0x70421f87370146 0x14841df85050142) (w 0x170405f85dd0ede 0x85c3cf86ef10fe 0x1dcc011802d129a 0x1ddc53787a10836)) (q (w 0x1e2c25b84b10f32 0x20c431e80290942 0x5fc00280210862 0xd540a540218032) (w 0x298c09b877102d6 0x8e31e817f00be 0xa622e813309a5 0x840148a610015)))) (q (q (q (w 0x1cb2014c0190c7a 0x1c7415b8387006e 0x5bc0f685f712ae 0x22ac51686f902e2) (w 0x1d4c1ae82870f3e 0x2c00c87450c7a 0x194396402d8042 0x1b403e824d119a)) (q (w 0x22404882230452 0xc345e287cd033a 0x5fc016873701ca 0x17c275879909b6) (w 0xffc4188941006a 0x8400581370052 0x2572016c0190c7a 0x37c05a89410f32))) (q (q (w 0x20c401484eb005a 0x25ca014c0190c7a 0x17c0b0816b0172 0x1fe46b8772805b) (w 0x21c2188a6f049a 0x1dc41d580350112 0xff402a83f91782 0x18f4418817f00be)) (q (w 0xd415040a18032 0x31a051c4eb1282 0x2cc0518169057a 0x28400580b508ba) (w 0x18f4418802102fe 0x18f401487d90032 0x8fa014c0210032 0x1a6432c842d0f2a)))))) (q (q (q (q (q (w 0x255a050c7b70bf6 0x1992051c8eb070a 0xeb401487650862 0xf4401083c3004a) (w 0x1b7437c85d88167 0x178c2e485c70cf2 0x128417b880d0f3e 0x6441884b70eee)) (q (w 0x19cc2dd40c786ba 0x1dc41f68565025a 0x2fc3b787650b06 0x1ddc250835d0ee6) (w 0x10c400c8831096e 0x6441884b114de 0x126205fc7450052 0x18a405140e388aa))) (q (q (w 0x127424c80c108ee 0x3e605d80e302fe 0x20c4484873714de 0x41600c863d00be) (w 0x934084c24b0e59 0x6fc02b89890cba 0x19e4025816706aa 0xd6442f410b8f3e)) (q (w 0x1a341c4872d039e 0x43601d824d1696 0x1cb43b885830c65 0x21c036807d0656) (w 0x42c05c80f7021a 0x1d14418817f0ee6 0x19e431e805f0eca 0x19a43db86990f3e)))) (q (q (q (w 0x1ddc17b82dd033e 0x17ec33587370182 0x2cb4551410b8862 0x712042cb4b010a) (w 0x133412583ed004a 0x3dc0b3811900ae 0x1f404280870066 0x18f402f883102fe)) (q (w 0x15c2d1872c80af 0x1edc30f86b30216 0x41441889090eca 0x3043a280210016) (w 0x1264081843f093a 0xa40598019017e 0x84005805f01f2 0x242439b87450c7a))) (q (q (w 0x6441880b3017e 0x15c06f849c80af 0x6441880b3017e 0x1fca02bc0190ea6) (w 0x259a042c2ed1592 0x139442a40878ac6 0x1d4c17b873701ca 0x2b7400c80210b0a)) (q (w 0x1dbc3cf86ef01e6 0x17d2059c7770b82 0x1dca05fc5c1111a 0x177a059c0b30afa) (w 0x9f414186f7010a 0x15a42de85a7088a 0x20a43b884f70ace 0x643bb85c1117e))))) (q (q (q (q (w 0x1ddc37c80bf0166 0x1d943b7879f0dde 0x3cc00c87450052 0x2ce06f847c810b) (w 0x1dcc30180bd14cd 0xfec21085630ae2 0x2f63bb879f0dba 0x1e6405e80fd0ee1)) (q (w 0x1dbc3db86b30942 0xb205ec01900be 0x3e60488089037e 0x3f624e83c307ae) (w 0x5fc4f7843f017a 0x1d943a2801b00ae 0x2cc005805f0052 0x21431e802101e6))) (q (q (w 0x1fa439640bd8032 0x2241268b4b00da 0x17c05c80f70122 0x1e3c21185908207) (w 0x14e42b185710ee6 0xfb43b883ab0842 0x1d9421f8455099a 0x1e7c36e87b70d66)) (q (w 0x41408088b0820b 0x4640df8089006a 0x1cdc0818167009e 0x17c05e80c101ca) (w 0x840bf876f0016 0x6c00c863d00ae 0x3cc04280b30052 0xbb44ab8736809f)))) (q (q (q (w 0x12a42f780c101ca 0xd440282a10f52 0x6c01881e7074a 0x20c425b863d0042) (w 0x1f42018c01902fe 0x255c17684791516 0x12a406080e50e6e 0x118a042c4b70042)) (q (w 0x2d440789ef12ba 0x18f4010808501be 0x21600c8831096e 0x126c1d580af177d) (w 0x2f606f80b5101e 0xa402780850e89 0x25cc0df808c810b 0x3ce02f804b02c2))) (q (q (w 0x5fc07281030e6d 0x2c02f80f301fa 0xc4042863f0166 0x1d1431e80290042) (w 0x15c41884b70ede 0xc6027801902fe 0x1dc2027c05f01f1 0x6741128819119a)) (q (w 0x10fc05781650586 0x1c9c24d81110066 0x1d9405a80df02fe 0xbb440640858052) (w 0x1772059c7770942 0x12842cd85211286 0x64063875281f3 0x1dcc13580f8818f))))))) (q (q (q (q (q (q (w 0x17044fd8737018e 0xdc18340c78eee 0xd74377807b0bba 0x1e7c126822106be) (w 0x23443f85fd113e 0x2cc063872d0102 0x128425b87770b82 0x1074209801b010a)) (q (w 0xeac3a2840500d2 0x15c014802102fe 0x203c06f800901e2 0x257201bc4db0062) (w 0x11b44834085896a 0x20ec26584cd0aaa 0x158c3db88bf0d66 0x1dc420183ed0842))) (q (q (w 0x24c004850709c6 0x2fa059c7650232 0x642b188bf0fde 0x31e03d88c0817f) (w 0x31c39687ed0b41 0x2cc05f842107ce 0x1d143bb849f075a 0x46405780ad06aa)) (q (w 0x2f40b3816d096e 0x2141d5803700d2 0xa400c817f090a 0xc440780df00ae) (w 0xde00c863d016a 0xc6c20f81dd10c9 0x23ac39b80e51212 0xdc3a2889d0afe)))) (q (q (q (w 0xc4014801b09b6 0x1d141ae8765025a 0x21600c87530052 0x11a402780f70935) (w 0xb0c07940ad8176 0x11a405d81110096 0xa40bf80e50936 0xdc005863d00ae)) (q (w 0x2be04280190042 0x12c08c835511d5 0xa40bf80ad02ce 0x2c02f874500ae) (w 0x6431e8021006e 0x2b60578737010a 0x38a027c0f7009d 0x19cc44340af8906))) (q (q (w 0x10842b1822f0167 0xb0c08880af0756 0x1dc40ce83ed0596 0x160c0198035044e) (w 0x6fc1aa8089011a 0x59c3e2804b0232 0x1d943a2805702fe 0x2c02f80310052)) (q (w 0x6431e8021006e 0x13a025c0ad010a 0x2c014805702fe 0x12c0428021006e) (w 0x452027c0190c7a 0x2b6019809103be 0x25cc11683df0119 0xeec1d580ad033a))))) (q (q (q (q (w 0x15c0bf804f093a 0xdc005805f0062 0x2ec05c80850042 0x13e00c863d0096) (w 0x6741d582290d35 0x2240468033006a 0x2ec0278215037e 0x17c042804b0172)) (q (w 0x640bf863d0016 0xdc02b80290042 0x5b40df896e8097 0x13e31e817f042a) (w 0x136c00d888d113d 0xa43a28057009e 0x2c02f84b70eee 0x12c31e8021006e))) (q (q (w 0x136c4bb404f8032 0x2140168606810b 0x18f40bf88bf0fde 0x158c1268150805b) (w 0x160c21086070ee2 0x6fc396802d0036 0x15c036805500fa 0xa43b287450062)) (q (w 0x1ddc25884b50756 0xdc005805f096e 0x64025863d0042 0x15da042c04f06aa) (w 0x10841f685630166 0x5843e287710232 0x17c3b2801b0b06 0x1082057c0190c7a)))) (q (q (q (w 0x2ce31e805f0f8a 0x2fc05981590059 0x2340838227015e 0x13c1aa80850112) (w 0x2c1d5877700be 0x12d425b863d0e8a 0x5fc01b804b0962 0x15c01480210032)) (q (w 0xa600c88310062 0xd445b80551799 0x21d41e989410016 0x4e422d84d50f72) (w 0x18f4418802102fe 0x5aa016c0290032 0x4d402f80318036 0x1f4a01bc02902fe))) (q (q (w 0x2c3d18131016a 0x18f441880290042 0x83c1a9404b8032 0xa431e804b026a) (w 0x334307404f8032 0xedc335864d05be 0x2842fd82190402 0x1dbc0d487e90d4e)) (q (w 0x1742c1872d00da 0x17c01d817f0e3a 0x1a1201dc54f0c7a 0x1cb43e680c10b06) (w 0x1541d585850112 0x13c13e803b07f6 0xdd41b9819d0066 0x20c4198817f006e)))))) (q (q (q (q (q (w 0x1cdc107805f005a 0x18f402581350ff2 0x56a01bc0290032 0x20c401b80bb0036) (w 0x18f40258029005a 0xeec3b740378032 0x1e641d587e9036e 0x244210824d03c6)) (q (w 0x1cb40a7873702fe 0x56c05d806d0e3a 0xdd41b9819d0066 0xb402e801b042a) (w 0x18f4025805f026a 0xee00c88310052 0x10c403582570ea5 0x1d943b985770076))) (q (q (w 0x1c7439680370ee2 0x6c10a837500da 0x17c09a802d00ba 0x6431e80290096) (w 0x29bc13b80908077 0x2ec0ce80330076 0x8540ad837506e6 0xb4418817f0036)) (q (w 0x12c02f8029026a 0x59200dc0190c7a 0x195a01dc0b906e6 0x93421883ed00f6) (w 0x674019804d0112 0x81c10580530e5a 0x1dc4016876503da 0x4d402f803b006e)))) (q (q (q (w 0x64418863d0096 0x222027c17f0052 0xc2013c033004e 0x154013819d06ea) (w 0xdc01d804f0036 0xb4025813500be 0x18f4418802902fe 0x81c1a7401b8032)) (q (w 0xdd418a800b026a 0xa4010817f00ce 0x9e00c863d1062 0x482016c34f0051) (w 0x18f40bf80e50302 0xc600d80191062 0x1d4a01bc2771005 0xc4250887f05ea))) (q (q (w 0x2400d84b70eee 0x20c4013819d026a 0xc600c863d0052 0x1dc42d685631289) (w 0x1dda025c5c10296 0x1dcc00d804b10de 0x6744188033006e 0x640bf863d004e)) (q (w 0x12e0728bc4806f 0x6c1d485d3006d 0x174c05d815a806f 0x13e31e883110f2) (w 0x56c08b84db1139 0x156418803302fe 0xeec05681030edd 0x2ec1d5873707a2))))) (q (q (q (q (w 0xc401b804b00aa 0x9c0ce802d06aa 0x18f409a803b0036 0x640bf80291062) (w 0x8c421824480af 0x1dcc00d85d70b82 0x15142f640238032 0x1bbc01187770652)) (q (w 0xeac02b843b0f3e 0x13c02a80bb0592 0xd54018804b006e 0x674004801b005a) (w 0x20c431e81350076 0x9c0bf80290032 0x9dc218807e8013 0x1343b88089049a))) (q (q (w 0xcc004820f00a6 0x5fc09a803b033a 0x6431e88310052 0x77c2af4009804e) (w 0x59c0ce8033052a 0x4c406f80b50076 0x840bf80090016 0x6431e88310052)) (q (w 0xa6405b4009804e 0x257401983ab033a 0xa8409880df016a 0x17c034800b0f32) (w 0x20c431e80270012 0xa4010801902fe 0x6612b87ba8013 0xfd200dc3231131)))) (q (q (q (w 0x2702010c60f0d1e 0x443d2402380ee 0x1144164027801e 0xa1c16f40298086) (w 0xc60e884be805b 0xe4a01bc2030e59 0x189c16f803b84fa 0x2ab41d8404b8352)) (q (w 0x24a2027c3e90c2e 0x22943b7405388b2 0x15e378876480ab 0x183403881290a71) (w 0xb7c17d81af0c8e 0x17ec335828715fe 0x1ae190862480bb 0xb203fc13109e5))) (q (q (w 0x19e41f9402d81ae 0x21640887db0f3e 0x2463b8835d03c9 0x172c2cf40a18ee6) (w 0x2be44582da815b 0x1b02059c98d162d 0x228205ac4fd0c2e 0x147411f40b78c2e)) (q (w 0x2db430840bb8482 0x2fe1ae81e0817b 0x256a063c1b11741 0x24943d6825904b6) (w 0x38e356877281bf 0x1cb403d825700c9 0x160c2bf87730b0e 0x1adc39640f38ea6))))))))) (q (q (q (q (q (q (q (q (w 0xd6c19e86f481ef 0x3e63cf8679023a 0x1d7a07ec0d302f5 0x7dc3894101917a) (w 0x1eb401186f28207 0xcd45b089c68047 0x68c3b2410582f2 0x42e0f6824a820f)) (q (w 0x934085410d8e5a 0x109c39685970ab6 0x1e7c36e86ad084a 0xc0c46c410b80da) (w 0x24b44e185f70bea 0x1ddc2e0835d0e66 0x1e7c33c86f90e8a 0x1d7a087c58b0a9e))) (q (q (w 0x2bf438a827d1592 0xbb417f83050626 0x1bbc310825b08e2 0x24b444f87cf0e6e) (w 0xe0c33e879f0bf6 0x170454d852306ba 0x1ddc3b787730c86 0x3cc2a7810f0e8a)) (q (w 0x7cc2b48556821f 0x245c23687e28223 0x270c29487c903a2 0x1b1441d87cf113e) (w 0x21f433c86ef0df2 0x1c1445f835d125a 0x1ddc3b785c10f3e 0x43c40387710e8a)))) (q (q (q (w 0x87c2ab410f81e6 0xa0c01f412183e6 0xfe37988ab012e 0x163a087c10f0ea5) (w 0x4c63f9873701ae 0x4ce43981750385 0x40606080d70201 0x1c412d82591255)) (q (w 0x22e439b4135924a 0x516474844e827f 0x7fa0a8c4a10c05 0x24b439988e50606) (w 0x18c4038874506ba 0x1e7c33c89c30a9e 0x187c3bb805702f2 0x6b414841538f6e))) (q (q (w 0x22e458b88cb0256 0x1d1c3a1872f0492 0x5120acc10f01e6 0x29b411584cd09ba) (w 0x34359807107da 0x1bcc3db861f02f2 0x54c3a1874900ae 0x10f2006c485021e)) (q (w 0x5163a2835d00ae 0x54e1f1812d0515 0xcf404b87930e69 0x3c40a986f31156) (w 0x341ae87330e1a 0x19e43db861f090a 0x562006c1450f3e 0x4fa0acc74d1386))))) (q (q (q (q (w 0x343af815902a6 0x1c1433c861f0c36 0x360a2879f0f6e 0x4bc26d836905d5) (w 0x25406a84d70c12 0x4cc0e183e7008a 0x1e7c37c86790982 0x272c24641338232)) (q (w 0x270c0378b350c12 0x82037c79f0cf2 0x287c2178407008a 0x13a41fe808e8043) (w 0x1f3a022c72b0016 0x3a40228715060a 0x22f43dc84d501ca 0x11608c845b0dc2))) (q (q (w 0x1dba047c0d50041 0x8640ca40e58386 0x1854330828f145a 0x74407280d50006) (w 0xd743e782ff125a 0x49409484c1059e 0x47402287770ebe 0x3408780f306ba)) (q (w 0x25c2a140038e8a 0x22ac47281d105fe 0x1ddc49687cf0de6 0x1d14001835d059e) (w 0x2cac45e4003821e 0x140438f81190582 0x1cdc30c80f9067a 0x70a022c35d0f9e)))) (q (q (q (w 0x4c43af40e581ae 0xd743e7870d008a 0x43c00680030e8a 0x1502001c75301e6) (w 0xecc093818501aa 0x1aa434c861f0e12 0x1dbc006c7b70d66 0x243af877701e6)) (q (w 0x21ea022c7650006 0x1dc03888a5094a 0x1d7c266887302e6 0x1294497410f8012) (w 0x43c261893100b2 0x1aa409384df09ba 0xecc3db86b30c3e 0x41a098c0090ebe))) (q (q (w 0x41e3b281310afa 0x29b41f6890b021d 0x43e004875f0766 0x24dc49986a30bc5) (w 0x13f435f835d0262 0x1dcc29188bb021e 0x243af83b3020e 0x1be436e86790eca)) (q (w 0x1edc35986990f3e 0x143a083c7050d8a 0x121c0be887b001e 0x299a007c489094a) (w 0x1e6c30185f1070e 0x1dbc0228106827f 0x15c3bb874501e6 0x12942f140458006)))))) (q (q (q (q (q (w 0x287a083c0090ebe 0xfbc0b980d5009e 0x1acc34c810f114a 0x112438286c50f6e) (w 0xfbc00780090ebe 0x1b74004875f126e 0x1b14291861f0f3e 0x1acc26588810e0a)) (q (w 0x11c409f400f8f6e 0x41c49b85b10d6a 0x148c3cf86ef0dba 0x128c203864a809f) (w 0x229450f8873094a 0x1a64004875f009e 0x60c0b781710f6e 0x41e3bb876f0982))) (q (q (w 0x124403884a50dbd 0xecc0be88a512b2 0x15442b08770821f 0x43c0b9887307ce) (w 0x227c2fa840f0ac6 0x243af85030b82 0x1aa430f879f0df2 0x43e0f6876f0f6e)) (q (w 0x1c404f86170bc9 0x187c0be89590922 0x154c1d8413f8d52 0x1a4434e83f5086e) (w 0x21cc20380470c2e 0x5cc06a80cf143e 0xecc027810f027e 0x1a640c180090ebe)))) (q (q (q (w 0x1dbc38286c50f6e 0x41c1ae88e51156 0x11426087450eee 0x2482001c0f30006) (w 0x8435286950286 0x5bc0b881251382 0x116004875f0766 0xe3a001c0030ea5)) (q (w 0x3f2023c2f304b6 0x494502404f80ee 0x39c23e40f38252 0x2db419c873281cf) (w 0x23c41a2867900e2 0x15c39b879f0bf6 0x3f60a287450eca 0x120202dc13700b5))) (q (q (w 0xa0c07941078966 0x221417340f39056 0x10fc2d5827d0666 0x1eb40bc80c113de) (w 0x1c1437387b70c3e 0x44c1d687e4821f 0xf9c06080e901da 0x116c26c88bd10ea)) (q (w 0x15fc05f877281d3 0x2fe3a2879f0cf2 0x1cb403d80f31715 0x201c01f81110b02) (w 0x1ccc0e8857d0ee2 0x1e7c33c835d125a 0x17ec31086590e8a 0x2ad4125403f8ede))))) (q (q (q (q (w 0x93417681ed0b7e 0x24b439986550bea 0x43c036851306ba 0x193c2c28771100e) (w 0xfc3b986ad0e5a 0x1d143cf86f90cf2 0x2fc3b788bf1076 0xa0c5c5403f8006)) (q (w 0x18c406a81050042 0x1604396807b11c6 0x1e7c33c84c106ba 0x196434c861f0e8a) (w 0x1aa44a385fb0c42 0x1dbc3af83b30f6e 0x110c29286b480db 0x17a441f850b07d6))) (q (q (w 0x4742c28771100e 0x1ab4396835d087a 0x1d7c1d9806d0ee6 0x22fc362883b007e) (w 0x1dbc3cf86f90e0a 0x1d1407e84c1017e 0x1ad4159836a807f 0x11cc21a84330dd2)) (q (w 0x161c23a872c80db 0x187441f85f500da 0x19ec33f866f0fde 0x144c1ae81e10cf2) (w 0x160c3b8857f0ee6 0x1b63a284c10bae 0xcfc0fb857d0ee1 0x4640bc862b0fb6)))) (q (q (q (w 0xd7403d80e701d2 0xfc03685810e5a 0x2fe3a2800301fa 0x35412781030041) (w 0x24b43188699019e 0xecc3db85fb0386 0x1ec1ae80bf0ebe 0xb3c26085810e5a)) (q (w 0xfc036876f0e8a 0x242010c00301fa 0x1dcc356872d0b0a 0x175c3a2803f0042) (w 0x7dc51640218006 0x4d44e08178807f 0x1b63db861f009e 0x22c4427843f11f1))) (q (q (w 0x2fe0c6872c8123 0x1edc30f85830a5e 0x3dc3b840cf8e8a 0x25043cc88c9031a) (w 0x10fc391849b10e2 0x1d7c143860b06d6 0x3563a280c101ae 0x1bcc420812500b9)) (q (w 0x1b9c310804f01aa 0x1c142fd80a70c3e 0x1ddc3a282870f6e 0x1760678507003a) (w 0x126c24e84531401 0x160c0c683f6814f 0x17406788bd0232 0x17606080d70ebe))))))) (q (q (q (q (q (q (w 0x17602e85871321 0x12dc3f8893b0935 0x1d1438a8287064e 0x30406b80c50ebe) (w 0x35602e87050dce 0x238c074c81b0e59 0x279427840d581aa 0x30406b80c50ebe)) (q (w 0x17606a805d019e 0x33e3a2851314e9 0x1cb403d805d0f59 0x17600e87370b0e) (w 0x192206ac3c50755 0x1e6405340ed8b9a 0x3ce25b8848814f 0x17ec32c88af0479))) (q (q (w 0x8d43d5839481ef 0xadc2d34103849a 0x40c3de80f709f2 0x69c0d089c10d82) (w 0x196431082ed005a 0x5c4092861b0dce 0x260438285fb0cd2 0x35c0bf8507050e)) (q (w 0x243af801d0e6e 0x3de2dd874500ba 0x270436084fb019d 0x1dc40b8882b034e) (w 0x204441d85fb0cb2 0x243af80d71302 0x1cdc39680f70a0e 0x33e2c1801d00ba)))) (q (q (q (w 0x33e0678585031a 0x1b0412e84fb0241 0x69c5b089c10cb6 0x5c4032882b0396) (w 0x20ec2fd86590ee2 0x1b6402441039022 0x141c1c087710206 0x17400e873702fe)) (q (w 0x1cb4067858b01ee 0x63202ec0cf0afa 0x1d14067805d0afa 0x33e14386b680bb) (w 0x1cb207bc1a90059 0x94442e4103891e 0x40c13a410584aa 0x93458c82dc8207))) (q (q (w 0x40a087c53f0352 0x11bc2264103831a 0x143a089c5ab0b4e 0x34c0d687ad0022) (w 0x40a008c7050d8a 0x9341ce41218b0a 0x22c176818f0fd2 0x1e4416f8a0b02ea)) (q (w 0x1cb400e812d0f3a 0xa1c02e87050c36 0xcdc08287b2824b 0x46408088e2820b) (w 0x2f8c29080f2826b 0x2dec27e82f10a1a 0x7bc12a86c105b2 0x1a9c3f489c1066e))))) (q (q (q (q (w 0x5d4069875d0116 0x1e7438286c50c36 0x4b400e805d0f22 0xb7c03a81048117) (w 0x231c3c8808b0f5a 0x7409681290f3a 0x17ec32c87050c36 0x257c602408b80ba)) (q (w 0x1fa4508824d0f32 0x2ddc0ba872303da 0x40c08c811d024a 0x1dbc13185fb0cb2) (w 0x30450582ed0a06 0xa1c34280c50e2a 0x1cb450b802d0ebe 0x174382861b003a))) (q (q (w 0x3ce090872d0c62 0x18c42a781350115 0x484396810301e6 0x1a9a045c01d0e6e) (w 0x35c0b881a90faa 0x2604079c0090ebe 0x1c1430d85850e5a 0x35c02e81030ede)) (q (w 0x22c39b80090ebe 0x33c396408b803a 0x7439b8771031a 0x2642067c08b0afa) (w 0x33c02b8101031a 0x15f400e87370232 0x160404540cf8116 0x2602067c0cf07ee)))) (q (q (q (w 0x1cdc004875f01ae 0x2392081c01d0203 0x7dc079810f06aa 0x17ec396861b0cb2) (w 0x5fc3b8818d0e0a 0x1cdc004875f01ae 0x3ca082c76f003a 0x22c2c0872d131a)) (q (w 0x33c3b7801d0e6e 0x40c396408b80ba 0x33c082808b0b0a 0x1d4375405d80ba) (w 0x1c1430d87ad05be 0xb7c10282dc8117 0xf601e81a900ea 0x10c10c86150a91))) (q (q (w 0x34c0ba86a70fd2 0x1743a240cf819a 0x5dc01e817a80bb 0x32a01ec7b10cd6) (w 0x6cc39640cb894e 0x416106872c8207 0x1cb2087c1bd0e59 0x82c396411d836a)) (q (w 0x496123872c8243 0x1cb2040c2330101 0x994396407d80fa 0x4d6121872c825b) (w 0x1cb209fc23311a1 0x2964396414590ee 0x566517872c82a7 0x76a0adca430e59)))))) (q (q (q (q (q (w 0x8cc469415f8466 0x596119821082c3 0x1cb20b3c2331229 0xc4439641698ec6) (w 0x5be119870a82db 0x1cb20b8cb4b0e59 0x115c396415782ae 0x5d628a872c82e7)) (q (w 0xa0bbc0090ebd 0x1743a9400380ba 0x1d142a7808502f7 0x5f402e86d482fb) (w 0x1dbc07b874482fb 0x17ec335817d02ee 0xcec30440f78ec2 0x12f416f80d101b2))) (q (q (w 0x8c05a851081a3 0x4a406f877b009e 0x1c1436287b1067a 0xc4c14282d305a2) (w 0x7442fd862105de 0x1e7c33c8733125a 0xc2eb854f06ba 0x1b543a2817b01ee)) (q (w 0x232406a402380ba 0x17dc2b584db0d6a 0x13042df85cd0bea 0xb7c0d68044816b) (w 0x2d42dc827d1156 0x200402c843f08d6 0x1d4c1ae877301ae 0x1e7c37c854f0982)))) (q (q (q (w 0x18f40a385fb0cd6 0x1160bb876f0766 0x142c35585250959 0xec22080710c2e) (w 0x200402c853912b2 0x35c02b86c3024e 0x1143b287530ee6 0x1d1441880f10766)) (q (w 0x3dc2eb805d0ede 0x18843d8802302ee 0x1edc35986a90bf6 0x8e00187050d8a) (w 0x12e407689490bdd 0x8e2be80228077 0xd641ab81cb015d 0x19ac3e788d51416))) (q (q (w 0x19da022c2870bf6 0x1a0c3358621141e 0x7640ce405786ba 0x8e2c1802280e3) (w 0x16ac1f5846d07c1 0x201c2f4860100da 0x20ec07c85130ee6 0x1b9c14384c11022)) (q (w 0x1d143a980230e0a 0x1d143a9808500ba 0x3f40bd406d80ba 0x4a4051406d80da) (w 0x232c0e687190612 0x17ec33580d7005a 0x4442e2828702ee 0x169c408883b0b82))))) (q (q (q (q (w 0x1b9c27b85ab0896 0x3c40bb82870e0a 0x1dc43b787451062 0xb6011805d00da) (w 0x1dea036c3650435 0x163453a40a38f2e 0x1d5c42689530a7e 0x1d0416787550eb2)) (q (w 0x1b142fd865900ba 0x8c408883b0e0a 0x109c05d40af805a 0x1d2c0d48675092e) (w 0x19643a385190e92 0x20ec38286c50bf6 0x2bc01680231022 0x8c5b98780816b))) (q (q (w 0x2ee05a80af005a 0x5da06ac287007d 0x15c1ae81a901a2 0xa1c06a87790176) (w 0x188401680af016a 0x8c2fd86590cd6 0x96419d80bc805b 0x1dcc2cf835d01be)) (q (w 0xbdc14385fb0c42 0x11404282f305de 0xb43a2817b0a0e 0x1dcc0a581fa805b) (w 0x1d141ae80230ee2 0x167c1c388ca808b 0x19ac0bb882f0b8a 0x1dcc143835d0bf6)))) (q (q (q (w 0x1dc40bd80450bae 0xb601687450046 0x1d043ac81c90ead 0x116011802d00ba) (w 0x15e2b2836703a9 0x8c022803f0ee1 0xb63a28287005a 0xbbc1b386dd03a9)) (q (w 0x95c4288ba90f3e 0xb4050403f9796 0xc2eb80230e8a 0x9fc465404582f6) (w 0x1dcc28980ad05de 0x5dc3b885fb0cd6 0xb43a280030bae 0xb6022817b0046))) (q (q (w 0xa1416880731055 0x196437f883d138e 0x1eca022c2ef0bf6 0x152a039c1f1049e) (w 0x19e41c588d506ca 0x21638286c50f3e 0x215a050c2f31729 0xb6416e836504a6)) (q (w 0x1e7c33c838b11aa 0xb2056c5fb0cd6 0x1143b840af8aea 0x19e4399835d015e) (w 0x5ec3a280230f3e 0xd740798048808b 0x2bc2fd866b0ede 0x8c3b8817b0e8a)))))))) (q (q (q (q (q (q (w 0x237c3664023808a 0xb42bf8022808b 0xb615a80568047 0x82024c0230e6d) (w 0x860bd804900ba 0x304154893d1149 0xba417286050a42 0x1e9427b819f0a16)) (q (w 0x20c418d87610ee2 0x1dbc38386c70766 0x1cdc001817700ba 0xba2024c0230042) (w 0x43202bc0e1021e 0x9f414b8a2d02e2 0x16fc52e807d05ca 0x1d14005835d105e))) (q (q (w 0x1dc4418831b00ae 0x8401187370ec2 0x5ec02487af00ba 0x1cdc02e88310636) (w 0x12600180230042 0x46426284d90ec9 0x16421f835d1156 0xba417280c104fa)) (q (w 0x5dc1d988310636 0x95c590407d87ce 0x2bc0cf807c815f 0x1a5c024817b162a) (w 0x1d143b787070fce 0x8439b817700ba 0x16ec024c0030046 0x160c024407d8ee6)))) (q (q (q (w 0x1b3c33640af8ee6 0x2e4005827d00be 0x23bc5a782e50c0a 0x1dc40fb8301033e) (w 0x1240bf83e5015e 0x20c418d87450c7a 0x1f9c03e80230e6e 0x17401087730e0e)) (q (w 0x14ec01c40b58006 0x85440480fb1282 0x4641aa835d0746 0x1b5c31083411716) (w 0x13d42d985af14ea 0x1dc40fb88310c7a 0xe613e805d0e8a 0x1d942e7870103d1))) (q (q (w 0xeac28f805b0a42 0xe45c980ed0782 0xb9406e800b00be 0xc6c3a2800905d2) (w 0x1dc42b283e500fa 0x12431e80b5015e 0x8c39b88310ee6 0xe6010805d0006)) (q (w 0x136c2f685bf1205 0x105c26b853b0976 0xf9c230800b026e 0x173c2ac84f50eca) (w 0x194441d87ef1676 0x159401c819f0602 0xf94057877103ee 0x2d403e831b0e8a))))) (q (q (q (q (w 0x20c43b980490c7a 0x17400180230e6e 0x1262ba80398042 0x29d412680870a15) (w 0xe43b8806509ee 0x15f401c405b8e8a 0xecc50f843100b6 0x20ec59786990ede)) (q (w 0x5dc38386c7117e 0x12402e802100f6 0x202024c0390afe 0x200c0468417005e) (w 0x1941f6824d0eca 0x2c541f3857d0ee2 0x1c1c34b857500f6 0x1a41d281770ede))) (q (q (w 0x20c418d803b0872 0x1cdc02e817f0c7a 0x8401c80490046 0xe01c857f0006) (w 0x1b9449c40218662 0x1bbc39d87830d5e 0x144c49f40238f3e 0x2fc011802f8ede)) (q (w 0x16a4001403983da 0xd3c09c82e08077 0x8c01c814b06aa 0x3a43b987770006) (w 0x2c420040238ec2 0xc4e68353028a 0xbe01787708073 0xa024c29b0005)))) (q (q (q (w 0x824001405b86da 0x17e107800280bb 0xa032c1050005 0x4f400140698f46) (w 0x21e09d800280fb 0xa046c1390005 0xdc400140af868e 0x2e61a78002816b)) (q (w 0xa05dc3510005 0xd4c00140d1869a 0x366010820081ab 0xa06ec0210519) (w 0xdc00140df853e 0x3860908002806f 0xa076c36f0005 0x81c00140f1853a))) (q (q (w 0x3de1ba800281e7 0xa07cc8150005 0x1ffc00140fb8f7e 0x41609f800281fb) (w 0xa086c8470005 0x20cc0014111926a 0x4a631680028243 0xa09bc86b0005)) (q (w 0x21a4001413990b6 0x4f6010890c8277 0xa09fc8210005 0x2244001414595a6) (w 0x5ee54c800282e3 0xa0bec8a30005 0x28cc0014181914e 0x4be010812e8307)))))) (q (q (w 0xa0c3c2310005 0x2f74001418b96f2 0x64e3d38002831b 0xa0cbc77d0005) (w 0x219c001402b8056 0x68e47f80028333 0xa0d6c47f0005 0x207400141af973a)) (q (w 0x59e0b380028367 0xa0b4c1690005 0x13bc001401f803e 0x6de48e8002836b) (w 0xa0ddc0210c25 0x25ac00141bd85c6 0x70631c8002837f 0xe1c4290005))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,186),(4,1761313),(6,544998783743385687),(7,299615948062349125460687069210),(8,4464621029224144437255),(12,508942495175147534),(13,12953395353),(14,1581239),(15,136901547188390),(16,59),(17,74962256289210712449769518),(18,1892458),(19,517972787932028935),(20,58830448975883),(21,103366375071858),(22,7464223873909345674026512506363952),(23,1080992568865349674),(24,1360118426701742121),(27,11611234350),(28,70730240941108692509417518),(29,120409476645021),(30,1072090532207288853196399968278),(31,34156139360236095259664416),(34,33853797224871844670578728),(35,11806425149669825126432),(36,12148170866),(37,886458763679773548573985464342),(38,792727553399939208),(39,157233854021639),(40,4126059831970073725397927969633190445918314540),(41,1121520566727778418),(42,126449743486998),(43,828762947018874926),(44,47834259308566),(45,12953559221),(46,15772000427),(47,15771984011),(48,10470228001),(49,9187564034427402395801),(50,15771983918),(52,98415552807026),(53,75263602079690012673384598),(54,19647295332748786695208970),(55,36572404331758890657112070),(56,101716906573991),(57,91277847448042775972798509),(60,74962256289190363632361504),(62,14698111115),(63,102816485187731),(64,78624343506991),(65,1040398042094510140),(66,19940691821694616254342440043199905824),(67,14698111123),(69,2332742040212813377453618920423446),(70,14698127515),(71,55497419014481076904577284605319725070),(72,7505108120034717828284770050531426),(80,487304290122605574295806784790333489512486),(81,8855491124144945102947),(83,8523382168583398432918),(85,8338910223695779127410),(86,2312355644552888195237923017506848),(87,12013887643),(88,950359589014364275),(89,47832514355238),(90,12953559197),(91,4169342507558486753286),(92,12617859226),(93,103366039781530),(94,2029376059480614297610),(95,15705055278),(97,157233317101590),(99,50184320121860138040179832348880232454),(100,842273747645841542),(101,544998782669348889),(103,32040334510305875408936983),(104,12617924762),(106,11946770586),(108,1342130966025822218),(109,25993897478173524536410118),(110,1378131176279400466),(111,12282388594),(112,11476754478),(113,131945757794336),(114,4206321569051259101216),(115,1035946124077326450),(116,1581102),(118,12953559213),(120,12282388627),(121,11611234443),(122,8855473083357954695207),(123,12684992669),(124,101167351931027),(125,124258908299378),(126,100616455241842),(128,100058712514586),(129,100616656707630),(130,128657021624367),(131,1121528812796452979),(132,792727004046802990),(133,60150933969068440907722437311118704655),(134,120410080436338),(135,100616522227758),(136,129205569691802),(137,916177787546131378791088799762),(139,75263159303789047847223432),(142,92919940833326),(143,86447346507247450219020379),(144,120960977617043),(145,1121499123834781831),(146,94019452526638),(147,12766687287315840819219),(148,93468824330354),(150,11879653422),(151,3320540048901900681222),(152,4464575987732728520730),(153,542252195393276705427064881179),(154,97318256042030),(155,136904365744242),(156,869288196906827891),(157,106114483306650),(158,168229104672791),(159,12416622746),(160,8338914727844826472562),(161,3449175),(162,100617327837352),(164,14020070494798304485403),(165,544998784414605372),(167,842273747042017394),(168,977347647177023544),(169,93469830864942),(170,8855473083357954695210),(171,779216205164634158),(172,824256598612434990),(173,968374537145081902),(175,126455045496879),(176,1053936331586117679),(178,70730241085224981237751855),(179,128657558495279),(180,120408469757998),(182,1116995524206936110),(183,8633923006042299793455),(184,134155586691186),(185,7084391971109716074542),(186,1121502421430042670),(187,704545),(189,136902150955161),(190,103366375325810),(192,101167352037490),(193,120410080772243),(194,12618090917005437362198),(195,132506923147421),(197,106115221553309),(198,12953428128),(201,120960977576075),(202,222104838832168),(203,986405979695439987),(204,100616723710066),(209,846776797584769139),(210,11437526317883373985814),(214,986388935117963421),(215,12684951709),(217,106114281873562),(218,100615649935474),(219,819748601005752435),(221,4206091864026900660242),(222,10403012701),(223,100617461899414),(224,100614911615090),(225,16174817437),(235,131957100593194),(242,36271980955053267146473504),(254,7342497225312351914061631659786246),(270,517972787999858726),(277,50032745381907),(284,166029477404714),(285,11142342363015744405542),(290,113648177709826069652488308),(303,100948663637102303664816142),(308,9150666030035837517881),(337,8080637785666051260531),(339,819754100241612915),(355,8634062631376791371932),(356,121508719665298),(389,13355960685452451438683),(395,1085494516071604377),(417,824258247879999602),(432,1116998822071083160),(454,108203325485551235583762519),(455,1441187618644951072),(460,2398324453952643661847),(463,58829979705429),(471,63229099991127),(490,3357699280217553043471),(494,53198934889711962890010758),(512,1053962723422060682),(518,1630361895557537869),(522,111611974221965),(552,157236269940747),(557,120410953375858),(560,1017933924591100018),(562,8338910223695174844530),(570,13577312603837364183087),(573,940943845724080294948726726754),(581,17531416866987303042629638),(585,1121502422638174368),(586,28110587807869520008265734),(597,116010826260627),(599,136903762043084),(604,136903761952921),(612,15975173128199684227086),(616,1053963273782313099),(618,990912328974418034),(624,702628070041542716),(630,8486367065094702358570),(647,13208413754460270542886),(648,1010267275345448851108805279782),(649,16108044397),(653,1072111384775679615552410804238),(660,113652235457531251960594505),(665,36271648864101102147436584),(666,15053083657681976754216),(667,83566574960666),(670,8634112154473641828406),(695,33853944816841031007174696),(697,886401642377635721902182293551),(698,1974318),(713,1657386792527921200),(714,1657386792527724592),(718,9150602992287317287026),(730,1099002568590942322),(731,118210990121095),(733,1892398),(737,284757040001714394091854381062),(750,1693419988130267224),(751,1693419988130267192),(752,1693419988130136120),(761,299615645646305169030603210792),(762,208914994790460),(764,1035913683047817277),(765,432),(766,66528171884636),(767,4169446096402129764412),(773,1666398390298755122),(778,222652312666118),(779,224851335921670),(781,3449143),(783,3514655),(791,74962256307210263055564860),(792,3154378778),(795,116004315774998),(798,12886179873),(799,1121515066619011186),(800,3186983),(802,3186987),(810,517976086736068650),(812,3547439),(814,11806425149670160793647),(815,3186995),(819,74962256289190369471160367),(820,30790016974870),(821,3547447),(824,1499200),(832,13577884630816545112111),(833,3547457),(834,8486321959278500765718),(835,105558485549103),(836,3318099),(837,222656742391880),(843,3481935),(844,3514703),(847,3187027),(848,35737349513248),(851,463901001343385614),(852,3514711),(854,62126769430560),(857,3514715),(860,409875400350056518),(861,100617461899411),(862,481941791085092944),(866,3449191),(867,3481959),(872,9150638968851158327395),(873,136901614207129),(881,1017933926738837618),(883,3449203),(885,284758549830683712087677796358),(886,63779258458189),(889,2147696662),(893,9187464955233519591538),(894,190221619183627),(898,420),(899,424),(900,517970588104065111),(904,117659959230487),(912,9187564034976151478425),(935,1035945574924869696),(944,1925166),(962,916150591327488634579128811570),(964,14020507366507517141052),(967,136354877808745),(975,413),(978,517972787932479526),(982,2147663886),(984,3547423),(985,11142297321521979711530),(986,11806425149669892284448),(987,428),(995,63779392602162),(997,136902151053472),(999,35738154893344),(1010,986407080079966322),(1011,3481903),(1012,463901001410535438),(1013,8486484121854327742506),(1017,136352328237113),(1019,842267148361449518),(1021,3416411),(1022,4132358931477682290728),(1027,128658296430691),(1029,14631010331),(1035,14631010397),(1041,124259646742642),(1042,1918659564040838266886),(1043,32340684347767820887670790),(1044,3416435),(1046,58830449360938),(1048,12886147105),(1050,3481963),(1051,124259109585010),(1053,3416427),(1055,1711429987989159996),(1056,157233317150742),(1061,11806461178467179749408),(1062,8634112159971199967296),(1064,508942495779250208),(1065,1914056233065988110),(1068,1017933926738862194),(1072,136355885252797),(1078,11437499269896189689875),(1081,56630687907854),(1082,120410617782426),(1084,134705007009907),(1086,63779392733266),(1087,66528171720760),(1092,1441187618644819997),(1095,183625354657799),(1097,30239724142617),(1101,1080930438875078768),(1103,66528171753532),(1106,56630755123222),(1108,1121523313761656947),(1114,1918673077040220094479),(1116,1288077325875019802),(1117,13208413754460270772294),(1118,986406526230118514),(1119,3408064),(1120,4966629390),(1121,1121520564311597170),(1122,8634062633022300176498),(1125,1396163716999209010),(1130,35737886392352),(1134,26391433527334),(1135,224854490456104),(1136,3210111812980367835146),(1137,3154378774),(1146,27506272508045244336586758),(1147,851280397144834163),(1149,70730241085215083955568755),(1153,1711431637659377756),(1161,134704335847539),(1164,911199133549191299056666550380),(1165,14020070494803673833564),(1176,1540287703315832914),(1183,517973337956999210),(1184,121510733349021),(1192,108203325485551235583762470),(1193,7261682063566002567025611843829807),(1194,1116992770998689846),(1200,100615582834826),(1202,517963990832963606),(1210,986399382491603098),(1212,287),(1213,13208413748962376736809),(1214,1288077325875019790),(1216,3154329622),(1220,35738154893360),(1221,62129588371516),(1249,1441218405574549536),(1251,1747432393037717551),(1252,222657211752454),(1253,1819489987075645487),(1254,102816485294234),(1257,869298094323531929),(1271,1035946125889290374),(1282,31131758528153741401669642),(1291,126456051392551),(1309,224308023312483),(1320,6789163015433339715732),(1344,136349643120727),(1347,136353804386393),(1354,115459191160925),(1372,12618554848791562485782),(1406,7626485627525553365355790273511464),(1410,828762948898177171),(1412,14630608971),(1417,183623408468015),(1419,1396163716999208998),(1431,3506368),(1434,222654258888719),(1462,213858702778378),(1491,9187577548526832779416),(1492,508942496047685664),(1494,1080983767806246939),(1499,2351296),(1507,105556270645270),(1522,136902151053469),(1535,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569789 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa0e2c0210915 0x11ec00140ab8156 0x7262498002838f 0xa0e5c9cd0005) (w 0x5bc001416d82da 0x7363fb800282df 0xa064c0c90005 0x1fc00141238246)) (q (w 0x53e0a7800280ff 0x7f2001c1730005 0x8409941738042 0x33e01080ce8267) (w 0x1b201ec0210079 0x84056406d8042 0x7b43b0802e8043 0x26429e85aa805f))) (q (q (w 0x242056c0cd012e 0x22e43af84b70b6e 0x1cdc403800b0a6e 0x1c1437385fb0f62) (w 0xe408c808700fa 0x8e3b08023005e 0x1dbc04684f7038d 0x8c3b987710c7a)) (q (w 0x1c1c37c883501d2 0x2312011c7610f3e 0x22e2017c6e3015e 0x2fc3b787530266) (w 0x1d7c2fd87370f62 0x8c28080e1005e 0x1674005402f8ec2 0x134201cc45b0282)))) (q (q (q (w 0x116c01c85d51046 0x45a01cc8590b6a 0x5743f2819d07ae 0xb1c25783ab01ee) (w 0x21d400280eb0592 0x2e446288bd09aa 0x1bec29b400588b6 0x1408c807d00d2)) (q (w 0x1b8c42c803900a6 0x1d8428087370282 0x1dba002c02f0046 0x1d7c260873701ca) (w 0x18da002c023000a 0x2341d9840101ae 0x384074863d0ede 0x143b0873702ee))) (q (q (w 0x1d4c17b8668805f 0x23406a80d704fa 0xbc05f87770c7a 0x143b0873702ee) (w 0x151408e81ea805f 0xf9c08689750016 0x159438388350ab2 0x234369812d0066)) (q (w 0x5d431e88310ee6 0x7b401b80e1033a 0xe609b877102fe 0x3bc0c984b90229) (w 0xcc0a984db00d2 0x3dc0ce898b0652 0x2e406a812906aa 0x18f44188773011a))))) (q (q (q (q (w 0xbc09b8039017e 0x140bf80090ee2 0x163b085010046 0x36c24e830502a1) (w 0x1eb404a80290182 0x1d7c1d6810b02f2 0xe3445d819f002e 0x1e3c3a9880712a2)) (q (w 0x20d43bb876f0ee2 0x17ec38387b10d8e 0x5e3b9801d059e 0x1d7c49881591501) (w 0x1edc354876f0016 0x3ec0b486e3087e 0x140400b80df08c2 0x7a00bc761000a))) (q (q (w 0xf72011c3190206 0x4d409284d9082a 0x1aec58284ab0322 0x21c0ce830f00fe) (w 0x7401b8123039a 0xbe00280170046 0x48c019c10f02ad 0x1f401980c88073)) (q (w 0x21c01c800a8067 0x71a01cc0d502d2 0x20d401c81450066 0x201c3cf87070df2) (w 0x8c3b087730ee2 0xce0028017005e 0x89c08781c10211 0x230c0b4837f0016)))) (q (q (q (w 0xcc06f846102fa 0x5c011802f035a 0x1400e87610a02 0xd540a5816c802f) (w 0x18f4046877301a2 0x37a017c01d0eee 0x1dcc3bb802f071a 0x5dc38386c70ee2)) (q (w 0x1d8400280170ede 0x3e402b81cc805f 0xbc011831b035a 0x7400b88310c7a) (w 0x1f3c3a94005800a 0x169200bc0bf0fe6 0x1dfa017c53d12aa 0x15d400240338da2))) (q (q (w 0x11c15c8824800b 0x5c00884510456 0x1d4c3b787770e6e 0x17ec3d88683017e) (w 0x7b403281d68023 0xd543b080168073 0x2bf42fa40178172 0x229417885db0946)) (q (w 0x5dc06b88cb034a 0x3541aa827d002e 0x1bbc37c80390172 0x1dbc2fd879f0cd6) (w 0x1439b87730eee 0x91412c8010802f 0x1d4c34186ef071e 0x2c242fd879f0fe6)))))) (q (q (q (q (q (w 0x1d943b98771017e 0x3400740118ec2 0x1d9400881770262 0x4643b987770ede) (w 0x792007c005002e 0x5cc40381d700da 0x2c24228804f0456 0x1a0c3d88835008e)) (q (w 0x2fc2fd87070ea6 0x3c2eb87610ee2 0x143b287730e6e 0xf2c21983d4801f) (w 0x1af445288730d72 0x1d843b88b090766 0x1d94007817701ae 0x1439b87730ede))) (q (q (w 0xedc460400f8aea 0x8ac228817300ee 0x201c584800d02ee 0x1dbc3b287710eee) (w 0x17ec38387b1106a 0xaa008c0050ec2 0x56c073800b10c2 0x37c0558171106e)) (q (w 0x143b085010022 0x223c0b94011801e 0x1ae200bc3ed09ee 0x1d941d9844707da) (w 0xae0bb87710ede 0x1a6441a8451002d 0x1edc11587070c3e 0x1dbc3b287711612)))) (q (q (q (w 0x5e00287610056 0xc0cc81bd0bfd 0x56c21f80370016 0x2ac07d819d01ce) (w 0x1d842808771026e 0x8c00e80050eca 0x5c2ba877301be 0x1da2001c00f0022)) (q (w 0x163b587670caa 0x23dc15382bb072d 0x6141d787788017 0x35c02c4005800a) (w 0x1d7c3b28737088e 0x1d5c1d78750801f 0x5e1d787648023 0xe5a001c5bb0005))) (q (q (w 0x47c3b64023863e 0x1cdc03d86a68057 0xde0f680030ede 0x1c440bf880b0de5) (w 0xe65f2801b0f96 0x11e39b88930e29 0x6c3888a8700a9 0x35405489ef0ebe)) (q (w 0x67405881b7000e 0x13e01b811101aa 0x14e191818f14a1 0x1da202ac7890ee1) (w 0x1e14015814b09c2 0x9f405280a900a6 0x3540ce835502ce 0x6cc09d81a3036e))))) (q (q (q (q (w 0x1c1437387b70c3e 0xae01b8003009e 0xe40908879174d 0x2a44f7832500a6) (w 0x67400380b1014a 0x4440d181b701aa 0x2a5441f87728073 0xd543cf86f90ee2)) (q (w 0x6cc0d181b7020a 0xc01b802b0072 0xde1aa80548057 0x159448185bf1231) (w 0xe61938771102e 0x2c5a027c0790eb1 0x8e2029c0f504d2 0x1f9c0aa805584ae))) (q (q (w 0xac00184ed0e0e 0x33c0bc405783da 0x1ec3aa873100cb 0x187c2a78079178e) (w 0x1eb2034c003165e 0x1b603d806580ca 0x1d6c39885730ead 0x1c1c36380690eaa)) (q (w 0xac00180790006 0x13e001802b009e 0x1d6c0d4874f0a1d 0x14c38386c70eaa) (w 0x1fa2034c7050c36 0x1e612b807780f6 0x19a41aa827d0175 0x1e43bf82f71312)))) (q (q (q (w 0x95c39b817701ae 0x5dc39b805300d2 0x1c1430d804f0012 0x13e015800300ae) (w 0x1d52029c1ed0171 0x2cbc30f854f00da 0x1c1c3f3805480af 0x15c5d4835500a6)) (q (w 0x15e356873080ab 0x1a94089405580aa 0x209c30b830b0502 0x22c05680d301ae) (w 0x6a432a852703f2 0x1d543ab8953109a 0x1de2034c7070d8e 0x14c3d9402d805a))) (q (q (w 0x2ea44288355005a 0x1e7c36e806904ae 0x20ec02b87070fce 0x175c02a88bf1052) (w 0xa0417782d880a7 0x15e2a7806c80ab 0x1e0403980a10109 0x15402b806d8146)) (q (w 0x187c3f386c70c36 0x1d6459787070e0a 0x14c39e877b01ea 0x13c2eb802b0006) (w 0xc459a8bfe809f 0x1c1c3f386a711ba 0x7b406a40318352 0xa24140803100a7))))))) (q (q (q (q (q (q (w 0x6a458b82df04fa 0x35c382861b0eaa 0x15e50b80028063 0xb7c11d827d00a5) (w 0x5dc06b803100ae 0x186c38387e70e6e 0xc63b980030e0a 0x149c16f83b90dd5)) (q (w 0x254c0d486550f4a 0x1dc2029c7550eae 0xbcc1448075104e 0x15411d82df047e) (w 0x14c12b8057162e 0x1cdc0bb800301ae 0x186c38386c70fce 0xc402740538e0a))) (q (q (w 0xca4031402b8056 0xaa027c7170ebe 0x187c03240558afa 0x18e03d80578f6e) (w 0x177c2f083cf0089 0xbdc33c86ef1096 0xa0417882d8808b 0x18544bd819480cb)) (q (w 0x34c0fc81f109ee 0x1eb43538057015a 0x19437387070d8e 0x1e6382861b0352) (w 0x1fe001807d80f6 0x74c0fc86170a21 0x1fa435380ad01a6 0x143438286e70f5a)))) (q (q (q (w 0x21e38386c70352 0x1fc019878300f6 0x113203fc0030b16 0x1b24365869f1392) (w 0x1f1c23583cf0a62 0xb5416b887f0bbe 0x17043cf86ef0342 0x74c2ef408b81a6)) (q (w 0x8fc120882705f6 0x34c032c08b00ca 0x1eb44be8179015a 0x1e7c37787b70c3e) (w 0x1b9c30d87070fce 0x1ec2e087790e0a 0x162c001807f0efe 0x15a4020882480ff))) (q (q (w 0x1a9c49f882d004e 0x17d42078494804f 0x27c0e282b1113e 0x6ac00a87a48083) (w 0x1eb40bc80290082 0x169c37c87b70c3e 0x1b1c29487050dce 0x1063cf86ef0e0e)) (q (w 0x1cfc4aa873b00f6 0x1fc39c802f0a7a 0xc02a87050dce 0x314027408b8056) (w 0x1edc30f87ad12fa 0x15c27b8086809f 0x9e413802680af 0x175c2c5807b00ad))))) (q (q (q (q (w 0x1d9a043c00300af 0x19c4e4816b1282 0xd942fc89cb0312 0x254c3e788d506aa) (w 0x17ac29082ed064e 0x12dc24d89130bce 0x3143af8717020e 0x5e40ce80c101a6)) (q (w 0x187c02787ad12fa 0xc38386c70f6e 0x154001807b010e 0x14d2027c02b0116) (w 0x541e481d30c2e 0x1563d2821d047e 0x1ff2027c04f0e6d 0x1a9c1c381d10432))) (q (q (w 0x19e03d858b0fd2 0x6a416e82df0502 0x186c0bb873701ae 0xac3b780030e0a) (w 0x102c345402b809e 0x17f435f852d08da 0x15b427c85950b26 0x182c02885a704a2)) (q (w 0x186c3cf86dd0b82 0x1dba027c7050dce 0x1cdc2a7800300c6 0x18e32a877080a3) (w 0x18c043c1ed0395 0xa2403a802680c7 0x1e043c2807912f6 0xab403187870146)))) (q (q (q (w 0x1c1437387070d8e 0xf9c26b87ea804f 0x159438388350ab2 0x1dec3bc891b09b6) (w 0x1dfc043879f0df2 0x93403b4027804e 0x9c3b7805b0046 0x20d43568068804f)) (q (w 0x18e38387050dce 0x1a6031807d0f0d 0x175c031806d0eb1 0x1f9c15681a900d2) (w 0xb2031c7070d8e 0x95c5d487b505ee 0x9c031877b0eaa 0x1cdc3cf86dd0cf2))) (q (q (w 0x9e015800300a2 0x1c1a016c1a911b9 0x334436405190a6 0x8e02d802280c7) (w 0x2f2034c57d004d 0x1eb40f881f90342 0x1c1c3f38051047e 0x1b6156800300f6)) (q (w 0x12dc392818900d5 0x2db43af87170236 0x25f40bc80c1018a 0x1ae3db861f0f5a) (w 0x1ac11b80631669 0x8c3aa89cb138e 0xab403f806d049a 0x1c1430d80270056)))))) (q (q (q (q (q (w 0x18e03487790006 0x1a4013805700fd 0x281202bc00300c6 0x1eb40fc81f1015a) (w 0x1c1c3f38051047e 0x2812031c7050dce 0x8c02a8731049e 0x9342c582ad0bae)) (q (w 0xbc4aa804080d7 0x2b4014806b0e7e 0x1ec3d6817900c6 0x1f9c3db861f055a) (w 0x1ce438286e70e0e 0x1a402b873b0a7a 0x9e0158003004e 0x1c1430d8067162d))) (q (q (w 0xab4001876f0352 0xac013873702ee 0x1dfc027877a805f 0xe5413e824d005a) (w 0x16c0e4813f01a2 0x72c0f6854f055a 0x1cdc0bf802b0062 0xb6001802f004e)) (q (w 0x12018c05b0171 0xc40f6816501ae 0x1edc35480530336 0x1cdc015800902ee) (w 0xc017802d004e 0x18c2002c02f0ee6 0x9e00180050232 0x1242015c5c10089)))) (q (q (q (w 0xe6411f402d8096 0xc62c18026805f 0x95c129802b0f0d 0x2222015c79f0d42) (w 0x2db409789c705de 0xeb458983f107da 0x1e0438d84b7093a 0x334060802f04ae)) (q (w 0x342017c0d3018a 0x8c005819d01da 0x4e40f68051049a 0xdc01c400b82ce) (w 0x1be436e871502f6 0x5ec38d40238f3e 0x22a40058023175a 0x1a0c34c802f0ea6))) (q (q (w 0x25f43af81790232 0x1eb406287b70c3e 0x9c01885fb0cb2 0x2e001807b0006) (w 0x6240b581610171 0xd5426d814d0e46 0x1d64387862f1236 0x8e08c875b0eae)) (q (w 0x90416b860b0eed 0x4e443a81ed087e 0x17ec32c8167014e 0x30400187050dce) (w 0x2da017c0c50e2a 0x246c0fc842b09ba 0x1ddc0eb8b090eca 0x1be434c802f0ee2))))) (q (q (q (q (w 0x1eb406980cd0f3e 0x1edc30f81790232 0x226c032402f8006 0x8c01787810f0e) (w 0x1e7c37c86ef0cd6 0x17ec32c85070056 0x1eb406980c5019a 0x187c0bc897d0ebe)) (q (w 0x2c03d80030f6e 0x2e0018031004e 0xb54015c8270481 0x15fc005402f85de) (w 0x1d4a005c737004e 0x74001807b0032 0x7a00cc7730016 0x238a013c3190372))) (q (q (w 0xc603d85fb0a36 0x6201bc04110f9 0xa450240398afe 0x1dc427b8365010a) (w 0x1063e7824f012a 0xa400f819f00a9 0x1dc402084f705da 0x18c447180950bae)) (q (w 0x1ec2fd86590062 0xc62be858b0ede 0x271c32081b10055 0xc4338402b84a6) (w 0x6400580030072 0x185432080c68063 0x10612989cb138e 0x2c4c12085530b4d)))) (q (q (q (w 0x197c00a801301ba 0x90200ac9c70056 0x4009802b81b2 0x2544e380410c8a) (w 0x1a6400a4001849e 0x196438286e70f6e 0x182a009c07b0bf6 0x1d4037809d0136)) (q (w 0x1c1437386f30f5a 0x25c04c87c6802b 0x116338800a8083 0x1dfc26489c30001) (w 0x23a000c6590d06 0x17f2025c0950766 0x11341d0846d0ade 0x1a2432f80dd0c16))) (q (q (w 0x93c12989cb138e 0x13e34189c30992 0x1edc34c82cf0096 0x17ec03d87050dce) (w 0x12e4718631012a 0x271c50286450055 0xae32c84c9049e 0x1ddc4e1804b08a2)) (q (w 0x238c31880950002 0x187c2c582cf00f6 0xc2fd86830f6e 0x14242ee40018a9e) (w 0x37430585a70912 0x10c32f804f0482 0x132401589c70256 0x19643db861f02f2)))))))) (q (q (q (q (q (q (w 0x1c14373879f0dde 0x1042fd86831386 0x4f43e74015802a 0x17141b286630b4e) (w 0x1540d58a050c2a 0xcc2648029049e 0x1c1437387830efe 0x2542fd865900f6)) (q (w 0x1322014c8e30c62 0x17ec03d87790026 0x4e4718631012a 0x170400a84f7006d) (w 0xa42e089c30026 0x42fd868300f6 0xc0188039008a 0x642c5800b059e))) (q (q (w 0x1ddc0a480c28003 0x1bb4470400b8e46 0x2604093812b0946 0x1ddc3b28ab90b82) (w 0x1cdc06b800f0ee6 0x1edc35986a90c3e 0x672007c00902ee 0x22a4009c17f031a)) (q (w 0x40bf87530392 0x30c0658022802b 0x187c39b80d70eb6 0x5dc3cf86f90f6e) (w 0x59200cc0030002 0x23401d88fb01e6 0x5400c800b02ce 0x187c39b80d70012)))) (q (q (q (w 0x160c3cf86f90f6e 0x2e001800102ee 0x4a008c01102ed 0x22a4009c17f0392) (w 0x2c00085830022 0xc000800b001e 0x7b40b381b68017 0x18f403d808d00a2)) (q (w 0x2c1c0877304ae 0x2e00180010b06 0x40bb80170ee1 0x2e2bf85830016) (w 0x23d412f840b098d 0x2007c3b511c2 0x1408c80030202 0x23431e40058016))) (q (q (w 0x4633880048017 0x9c1aa80830eed 0x1440f681ad0172 0x18f43b9807b04ae) (w 0x4008800b003a 0x2e0018005003a 0x92008c31b003d 0x2c0bb8765075e)) (q (w 0x11c4263400b8002 0xf1c1da800f0b86 0x1acc34c896500b2 0x23ea007c4470f6e) (w 0x3c40a2805d01e6 0xc5c0d781ad01a2 0x2431e8831011a 0x6fc0ce4015803a))))) (q (q (q (q (w 0x3c3b880c1030e 0x18f44188317075e 0x49c22386fd0a0e 0x1aa435987650c3e) (w 0x7400a81770f6e 0x4001800b00f6 0x57c08a400b800a 0x304250831b0022)) (q (w 0x340c287090eee 0x5fc3b788310eca 0x5dc3db86a9003a 0x2040b18088801b) (w 0x25d40038183006a 0xf9c26b82a3032e 0x23434388730862 0x240bf863d1062))) (q (q (w 0xc03d81770766 0x74000800b0ede 0x14005800d000a 0x4a000c0010006) (w 0xb2002c17f0f96 0x4640da40078766 0xc42081790182 0x2e001807b0002)) (q (w 0x363a980e30005 0x82007c03d0bf5 0x2a008c8d5049e 0x25e40054013976e) (w 0x5602380028017 0x2e418800b1062 0xa00bc2f3005d 0x7400a4007800e)))) (q (q (q (w 0x3c00140158016 0x160c333400f8002 0x70c00e81770006 0x2c00a8061000a) (w 0x62c17686688033 0x9f4024819d04e6 0x4001801902de 0x7400487110e6e)) (q (w 0x1840028361016a 0x32002c00b002a 0x1b14016400b8afa 0x8fc329861b0286) (w 0xc0bb807b0766 0x1cdc0bb80d704ae 0x160c3b78753142e 0x672006c0030016))) (q (q (w 0x1400087210c7e 0x5425088a4802b 0x18f40068773030e 0x1dbc39b817701ae) (w 0x2ca006c00b0b06 0x160c50b800d0fe6 0x2c0bb87370006 0x564b08004801b)) (q (w 0x3f4173834300e1 0x53c02f805d002a 0x34002800101be 0x1dca005c00b0c7a) (w 0xc3a98513007e 0x362bf85070016 0xbcc17788b5002d 0x1cc00880cd01a6)))))) (q (q (q (q (w 0x1dc43b78a17001e 0x43a987070fce 0x1cdc006800b0006 0x1c3b7400d8026) (w 0xbbc04d8668800f 0x69c0d08533025e 0x14411f81f103f2 0x1f9c06b807b0186)) (q (w 0x5dc597861f0e0e 0x1a0412b8475079a 0x51c283857f0ee6 0x1d4c3cf86dd0bae) (w 0x1cdc00587710c7a 0x1c2608003001a 0x1b140a1861b01ae 0x340bb87370e0a))) (q (q (w 0x2c4c0fc88e0800f 0x75c1cf81270866 0x22fc3fd87711612 0x1c1c34b87050286) (w 0x1d940bb8b2f0c3e 0x15fc3b984750ee6 0x1d4c3b8879f0dba 0x34003800b0006)) (q (w 0x119404981ba801f 0x2c5c13e82af05e6 0x1dbc50b868500e6 0x1f9c003800f0a02) (w 0x1d4c38287070c36 0xc3b8800901ae 0x340bb87370016 0x28ec20640078002)))) (q (q (q (w 0x11d432e85f311be 0x43b9851304ae 0x19e445f883b0ee2 0x2c001879f0dba) (w 0x1cdc003877705ee 0x6840d48a170afe 0x1ddc3a982f7162e 0xc382861b000e)) (q (w 0x1e00681770e6e 0x60407f804d0029 0x1440cf824d01fa 0x1400080030482) (w 0x1ec38387e703da 0x5fc31e8007029e 0x60008003001a 0x6340ce805b13a5))) (w 0x14000818f0036 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h119 h123 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2569789 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1048 u17 17),(R (R Z1901 u97 97) u103 103),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R (R Z352 u79 79) u103 103),Z1239,(R u98 Z2161 98),Z3618⟩,⟨Z600,Z1410,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3881⟩,⟨(R u15 Z778 15),Z1606,(R u127 (R u119 Z2841 119) 127),Z4158⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),Z1955,Z3339⟩,⟨(R u65 Z434 65),Z1277,Z2223,Z3703⟩,⟨Z624,Z1436,Z2647,Z3946⟩,⟨Z922,(R u34 Z1723 34),Z2922,Z922⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1155 u31 31) u55 55),Z2065,Z3495⟩,⟨Z512,(R u82 Z1323 82),Z2276,Z3774⟩,⟨(R Z667 u79 79),(R (R Z1473 u31 31) u61 61),Z2691,Z4050⟩,⟨Z963,(R (R Z1794 u97 97) u103 103),(R u62 Z2966 62),Z963⟩⟩,⟨⟨(R u72 Z276 72),(R u72 Z1211 72),Z2109,Z3559⟩,⟨Z546,Z1370,(R u62 Z2339 62),Z3829⟩,⟨Z716,(R u62 Z1509 62),(R Z2751 u125 125),Z4119⟩,⟨(R u82 Z1008 82),(R u98 Z1840 98),(R Z3094 u59 59),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1058,(R u34 Z1910 34),Z3317⟩,⟨(R u72 Z401 72),Z1251,Z2174,Z3635⟩,⟨Z607,Z1420,Z2598,Z3885⟩,⟨(R u72 Z814 72),(R Z1628 u31 31),(R u119 (R Z2855 u103 103) 119),Z4165⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3460⟩,⟨(R u65 Z446 65),(R Z1286 u81 81),Z2239,Z3722⟩,⟨(R u15 Z632 15),Z1440,Z2655,Z3957⟩,⟨Z935,(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z935⟩⟩,⟨⟨(R u65 Z221 65),(R u119 Z1168 119),Z2077,Z3506⟩,⟨Z521,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3793⟩,⟨Z674,(R Z1494 u95 95),(R Z2696 u114 114),Z4060⟩,⟨Z970,(R u34 Z1802 34),(R u62 Z2978 62),Z970⟩⟩,⟨⟨(R u72 Z288 72),Z1217,(R Z2115 u97 97),Z3575⟩,⟨Z558,(R (R Z1392 u95 95) u123 123),Z2362,Z3848⟩,⟨Z720,(R u62 Z1516 62),(R u62 Z2762 62),Z4128⟩,⟨(R u82 Z1012 82),(R u39 Z1854 39),(R (R Z3119 u123 123) u128 128),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1071 u81 81),(R u98 Z1932 98),Z3323⟩,⟨(R u72 Z405 72),(R Z1260 u17 17),(R (R Z2196 u47 47) u59 59),Z3670⟩,⟨Z614,Z1425,(R (R Z2620 u55 55) u59 59),Z3929⟩,⟨(R (R Z826 u79 79) u112 112),Z1643,(R Z2880 u55 55),(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨Z175,Z1126,Z2011,Z3465⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),Z2253,Z3738⟩,⟨Z650,Z1447,(R Z2670 u50 50),Z4035⟩,⟨(R Z941 u17 17),Z1754,Z2948,(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),Z1186,(R Z2089 u33 33),Z3538⟩,⟨Z528,Z1343,(R (R Z2323 u111 111) u125 125),Z3803⟩,⟨Z701,(R Z1498 u125 125),Z2710,Z4069⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),(R (R Z3012 u114 114) u126 126),(R u18 Z981 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u72 Z1224 72),(R u34 Z2128 34),Z3591⟩,⟨Z565,Z1398,(R (R Z2379 u112 112) u126 126),Z3860⟩,⟨(R u15 Z726 15),Z1529,Z2782,(R (R Z4136 u48 48) u112 112)⟩,⟨Z1027,(R u39 Z1868 39),(R u62 Z3194 62),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1077 18),(R u98 Z1943 98),Z3328⟩,⟨(R u1 Z421 1),Z1267,(R (R Z2217 u111 111) u123 123),Z3686⟩,⟨Z618,Z1429,Z2630,Z3935⟩,⟨(R u82 Z907 82),(R (R Z1655 u95 95) u128 128),Z2898,(R u82 Z907 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1141,(R u72 Z2053 72),Z3488⟩,⟨Z497,(R u18 Z1306 18),Z2265,Z3756⟩,⟨Z654,(R Z1468 u31 31),Z2680,Z4044⟩,⟨Z952,Z1766,(R (R Z2961 u123 123) u125 125),Z952⟩⟩,⟨⟨(R u65 Z238 65),Z1197,Z2096,Z3543⟩,⟨Z532,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3813⟩,⟨Z707,Z1502,(R (R Z2724 u55 55) u61 61),Z4075⟩,⟨(R u82 Z998 82),(R u98 Z1836 98),Z3086,(R u82 Z998 82)⟩⟩,⟨⟨(R u39 Z319 39),(R u72 Z1228 72),(R u98 Z2151 98),Z3614⟩,⟨Z594,Z1402,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3873⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1540,(R (R Z2804 u114 114) u126 126),Z4153⟩,⟨Z1039,Z1887,(R u62 (R Z3201 u61 61) 62),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,(R (R Z1904 u97 97) u103 103),(R u63 Z3269 63)⟩,⟨(R u72 Z391 72),Z1242,Z2166,Z3619⟩,⟨Z601,Z1412,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3882⟩,⟨(R u15 Z780 15),Z1617,(R u127 (R u119 Z2843 119) 127),Z4160⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R u39 Z1962 39),Z3341⟩,⟨(R u65 Z437 65),Z1280,Z2226,Z3704⟩,⟨Z628,Z1437,Z2652,(R (R Z3952 u48 48) u112 112)⟩,⟨Z924,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2932,Z924⟩⟩,⟨⟨(R u1 Z211 1),Z1156,Z2067,Z3496⟩,⟨Z516,(R u82 Z1325 82),Z2281,Z3786⟩,⟨(R Z668 u79 79),Z1478,Z2692,Z4055⟩,⟨(R Z966 u81 81),(R (R Z1795 u97 97) u103 103),(R u62 Z2971 62),(R Z966 u81 81)⟩⟩,⟨⟨Z281,Z1213,(R Z2111 u97 97),Z3560⟩,⟨Z547,Z1381,(R u62 Z2348 62),Z3830⟩,⟨Z717,(R u62 Z1510 62),Z2753,Z4120⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),(R Z3096 u59 59),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1063,(R u34 Z1916 34),Z3318⟩,⟨(R u72 Z402 72),Z1254,(R (R Z2191 u47 47) u59 59),Z3639⟩,⟨Z611,Z1421,(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨Z815,(R Z1629 u31 31),Z2859,Z815⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1119 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3462⟩,⟨(R u65 Z447 65),(R Z1287 u81 81),Z2243,Z3732⟩,⟨(R u15 Z633 15),Z1441,Z2656,Z3959⟩,⟨Z936,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2938 u59 59) u61 61),Z936⟩⟩,⟨⟨(R u65 Z225 65),(R Z1176 u95 95),Z2080,Z3517⟩,⟨Z522,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3799⟩,⟨Z675,(R (R Z1495 u95 95) u125 125),(R Z2697 u114 114),Z4061⟩,⟨(R u18 Z971 18),(R u34 Z1810 34),(R Z2989 u50 50),(R u18 Z971 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u72 Z1218 72),(R u34 Z2119 34),Z3579⟩,⟨(R Z559 u79 79),(R (R Z1393 u95 95) u123 123),Z2364,Z3849⟩,⟨Z721,(R u62 Z1519 62),(R u62 Z2767 62),Z4129⟩,⟨Z1021,(R u39 Z1855 39),(R (R Z3120 u123 123) u128 128),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1072 u81 81),(R u98 Z1936 98),Z3324⟩,⟨Z406,Z1262,Z2200,Z3680⟩,⟨Z615,Z1426,(R u119 Z2621 119),Z3930⟩,⟨(R u18 Z890 18),Z1644,(R Z2881 u55 55),(R u18 Z890 18)⟩⟩,⟨⟨(R u72 Z184 72),Z1129,(R u39 Z2014 39),Z3467⟩,⟨Z455,(R u18 Z1297 18),Z2257,Z3739⟩,⟨Z651,Z1453,(R Z2671 u50 50),Z4039⟩,⟨Z948,(R u39 Z1763 39),Z2958,Z948⟩⟩,⟨⟨(R u65 Z232 65),Z1187,Z2091,Z3539⟩,⟨(R u15 Z529 15),Z1344,(R Z2324 u111 111),Z3806⟩,⟨Z703,(R (R Z1499 u95 95) u125 125),Z2719,(R (R Z4070 u48 48) u112 112)⟩,⟨(R u18 Z983 18),(R u98 Z1827 98),(R (R Z3016 u114 114) u126 126),(R u18 Z983 18)⟩⟩,⟨⟨(R u39 Z316 39),(R u72 Z1225 72),(R u34 Z2134 34),Z3594⟩,⟨Z571,Z1399,(R (R Z2381 u112 112) u126 126),Z3861⟩,⟨(R u15 Z729 15),Z1532,Z2783,(R (R Z4137 u48 48) u112 112)⟩,⟨Z1032,Z1872,(R u62 (R Z3198 u61 61) 62),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1081 18),(R u98 Z1944 98),Z3333⟩,⟨(R u1 Z423 1),Z1268,(R (R Z2219 u111 111) u123 123),Z3691⟩,⟨(R u15 Z620 15),Z1430,(R u119 Z2632 119),Z3936⟩,⟨(R u82 Z910 82),(R (R Z1656 u95 95) u128 128),(R Z2911 u128 128),(R u82 Z910 82)⟩⟩,⟨⟨Z194,(R (R Z1151 u31 31) u55 55),(R u72 Z2056 72),Z3489⟩,⟨Z498,(R u82 Z1316 82),Z2269,Z3763⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),Z2681,Z4045⟩,⟨Z953,Z1780,(R Z2962 u123 123),Z953⟩⟩,⟨⟨(R u65 Z239 65),Z1200,Z2102,Z3545⟩,⟨Z536,(R (R Z1364 u31 31) u59 59),Z2329,Z3823⟩,⟨Z710,Z1503,(R (R Z2726 u55 55) u61 61),Z4077⟩,⟨(R u82 Z999 82),(R u98 Z1837 98),Z3087,(R u82 Z999 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1230,(R u98 Z2154 98),Z3615⟩,⟨Z595,Z1403,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3874⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z1548 u126 126),(R (R Z2805 u114 114) u126 126),Z4154⟩,⟨Z1043,Z1888,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1052,Z1905,(R u63 Z3271 63)⟩,⟨(R u72 Z398 72),Z1247,Z2170,Z3620⟩,⟨Z605,Z1413,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3883⟩,⟨(R u15 Z783 15),Z1618,(R u127 (R u119 Z2847 119) 127),Z4162⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),(R u39 Z1965 39),Z3424⟩,⟨(R u65 Z440 65),(R Z1282 u81 81),Z2231,Z3706⟩,⟨(R u15 Z630 15),Z1438,Z2653,Z3955⟩,⟨Z926,(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z926⟩⟩,⟨⟨(R u1 Z212 1),(R u119 Z1162 119),Z2070,Z3498⟩,⟨(R u15 Z518 15),(R u82 Z1328 82),Z2294,Z3787⟩,⟨(R Z670 u79 79),Z1479,Z2693,(R (R Z4056 u48 48) u112 112)⟩,⟨(R Z967 u81 81),Z1799,(R u62 Z2972 62),(R Z967 u81 81)⟩⟩,⟨⟨Z282,(R u72 Z1214 72),(R Z2112 u97 97),Z3561⟩,⟨Z548,(R (R Z1389 u95 95) u123 123),(R u62 Z2349 62),Z3835⟩,⟨Z718,(R u62 Z1513 62),(R u62 Z2755 62),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z1010 82),Z1850,Z3113,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,(R u34 Z1917 34),Z3319⟩,⟨(R u72 Z403 72),(R Z1256 u17 17),(R (R Z2193 u47 47) u59 59),Z3641⟩,⟨Z612,Z1423,(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨(R u72 Z817 72),(R Z1630 u31 31),Z2872,(R u72 Z817 72)⟩⟩,⟨⟨Z139,(R u82 Z1120 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3463⟩,⟨(R u65 Z449 65),Z1288,(R Z2249 u48 48),Z3733⟩,⟨(R u15 Z634 15),Z1442,Z2664,(R (R Z4025 u48 48) u112 112)⟩,⟨Z937,Z1746,Z2946,Z937⟩⟩,⟨⟨(R u65 Z226 65),Z1182,(R Z2086 u33 33),Z3521⟩,⟨(R u15 Z524 15),Z1337,(R (R Z2302 u47 47) u61 61),Z3800⟩,⟨Z681,(R (R Z1496 u95 95) u125 125),(R Z2699 u114 114),Z4063⟩,⟨(R u18 Z972 18),(R u34 Z1811 34),Z2994,(R u18 Z972 18)⟩⟩,⟨⟨Z300,(R u72 Z1222 72),(R u34 Z2122 34),Z3582⟩,⟨(R Z560 u79 79),Z1394,(R (R Z2376 u112 112) u126 126),Z3854⟩,⟨Z723,Z1527,(R u62 Z2768 62),Z4131⟩,⟨Z1023,(R u39 Z1866 39),(R Z3121 u123 123),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1074 u81 81),(R u98 Z1938 98),Z3325⟩,⟨(R u1 Z417 1),Z1264,Z2205,Z3683⟩,⟨Z616,Z1427,(R u119 Z2626 119),(R (R Z3931 u48 48) u112 112)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1653 u95 95),(R Z2883 u55 55),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u72 Z185 72),Z1130,(R u39 Z2017 39),Z3469⟩,⟨Z486,(R u18 Z1299 18),Z2258,Z3745⟩,⟨Z652,Z1455,(R Z2673 u50 50),Z4040⟩,⟨Z949,(R u39 Z1764 39),(R (R Z2959 u123 123) u125 125),Z949⟩⟩,⟨⟨(R u65 Z233 65),Z1189,Z2093,Z3540⟩,⟨(R u15 Z530 15),Z1349,(R (R Z2325 u111 111) u125 125),Z3808⟩,⟨Z704,Z1500,(R (R Z2721 u55 55) u61 61),Z4073⟩,⟨(R u18 Z985 18),(R u98 Z1828 98),(R (R Z3017 u114 114) u126 126),(R u18 Z985 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1226,(R u98 Z2145 98),Z3596⟩,⟨Z575,Z1400,Z2488,Z3866⟩,⟨(R u15 Z735 15),Z1534,(R (R Z2800 u114 114) u126 126),(R (R Z4138 u48 48) u112 112)⟩,⟨Z1037,(R Z1877 u33 33),(R u62 (R Z3199 u61 61) 62),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1083 18),(R u98 Z1948 98),Z3335⟩,⟨(R u1 Z424 1),Z1273,(R (R Z2221 u111 111) u123 123),Z3696⟩,⟨(R u15 Z621 15),Z1432,(R u119 Z2633 119),Z3938⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1657 u95 95) u128 128),Z2912,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1153 u31 31) u55 55),(R (R Z2058 u103 103) u112 112),Z3491⟩,⟨(R Z509 u66 66),(R u82 Z1319 82),(R Z2271 u112 112),Z3765⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),Z2682,Z4046⟩,⟨Z960,Z1781,(R (R Z2964 u123 123) u125 125),Z960⟩⟩,⟨⟨Z244,(R Z1208 u8 8),Z2103,Z3547⟩,⟨Z541,(R (R Z1366 u31 31) u59 59),(R u62 Z2335 62),Z3826⟩,⟨Z713,(R u62 Z1504 62),(R u119 Z2738 119),Z4114⟩,⟨(R u82 Z1000 82),(R u98 Z1838 98),(R Z3092 u59 59),(R u82 Z1000 82)⟩⟩,⟨⟨(R u72 Z329 72),Z1235,(R u98 Z2157 98),Z3616⟩,⟨Z598,Z1404,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3875⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1551 u126 126),(R u127 (R u119 Z2834 119) 127),Z4155⟩,⟨(R Z1044 u17 17),Z1898,(R u63 (R u62 Z3265 62) 63),(R Z1044 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,(R u34 Z1906 34),(R u63 Z3273 63)⟩,⟨(R u72 Z400 72),Z1248,Z2172,Z3632⟩,⟨Z606,Z1415,Z2594,Z3884⟩,⟨(R (R Z803 u8 8) u48 48),Z1623,(R u127 (R u119 Z2850 119) 127),Z4163⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1113 82),(R u39 Z1971 39),Z3445⟩,⟨(R u65 Z443 65),(R Z1285 u81 81),Z2233,Z3719⟩,⟨(R u15 Z631 15),Z1439,Z2654,Z3956⟩,⟨Z934,(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z934⟩⟩,⟨⟨(R u1 Z213 1),Z1167,Z2076,Z3500⟩,⟨(R u15 Z519 15),(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3789⟩,⟨Z671,Z1490,(R Z2694 u114 114),Z4059⟩,⟨(R Z969 u81 81),(R u34 Z1801 34),(R u62 Z2977 62),(R Z969 u81 81)⟩⟩,⟨⟨(R u72 Z287 72),(R u72 Z1216 72),(R Z2114 u97 97),Z3572⟩,⟨Z554,(R (R Z1390 u95 95) u123 123),(R Z2351 u48 48),Z3837⟩,⟨Z719,(R u62 Z1515 62),(R u62 Z2761 62),Z4127⟩,⟨(R u82 Z1011 82),Z1852,(R (R Z3118 u123 123) u128 128),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1069,(R u34 Z1922 34),Z3321⟩,⟨(R u72 Z404 72),(R Z1259 u17 17),(R (R Z2195 u47 47) u59 59),Z3665⟩,⟨Z613,Z1424,(R (R Z2619 u55 55) u59 59),Z3925⟩,⟨(R u72 Z820 72),(R Z1631 u31 31),Z2878,(R u72 Z820 72)⟩⟩,⟨⟨(R u72 Z172 72),(R u82 Z1121 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3464⟩,⟨(R u65 Z450 65),(R u18 Z1290 18),Z2252,Z3735⟩,⟨Z643,Z1444,Z2665,Z4034⟩,⟨(R Z940 u17 17),(R u39 Z1751 39),Z2947,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),Z1184,(R Z2088 u33 33),Z3524⟩,⟨(R u15 Z525 15),Z1341,Z2320,Z3801⟩,⟨Z700,(R (R Z1497 u95 95) u125 125),Z2700,Z4068⟩,⟨(R u18 Z974 18),(R u34 Z1813 34),Z2995,(R u18 Z974 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1223,(R u34 Z2125 34),Z3589⟩,⟨(R Z564 u79 79),Z1395,(R (R Z2378 u112 112) u126 126),Z3858⟩,⟨(R u15 Z725 15),Z1528,(R Z2776 u50 50),(R (R Z4135 u48 48) u112 112)⟩,⟨Z1025,(R u39 Z1867 39),(R (R Z3122 u123 123) u128 128),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1076,(R u98 Z1942 98),Z3327⟩,⟨(R u1 Z420 1),Z1265,Z2211,Z3684⟩,⟨Z617,Z1428,(R u119 Z2627 119),Z3934⟩,⟨(R u82 Z906 82),(R (R Z1654 u95 95) u128 128),(R Z2884 u55 55),(R u82 Z906 82)⟩⟩,⟨⟨(R u72 Z186 72),Z1135,(R (R Z2037 u8 8) u48 48),Z3472⟩,⟨Z489,(R u18 Z1303 18),Z2259,Z3749⟩,⟨Z653,Z1464,Z2678,(R (R Z4041 u48 48) u112 112)⟩,⟨Z951,(R u39 Z1765 39),(R (R Z2960 u123 123) u125 125),Z951⟩⟩,⟨⟨(R u65 Z237 65),Z1191,Z2094,Z3542⟩,⟨(R u15 Z531 15),Z1355,(R (R Z2326 u111 111) u125 125),Z3809⟩,⟨Z705,Z1501,(R (R Z2722 u55 55) u61 61),Z4074⟩,⟨(R u82 Z997 82),(R u98 Z1829 98),Z3071,(R u82 Z997 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u72 Z1227 72),(R u98 Z2148 98),Z3613⟩,⟨Z593,Z1401,Z2499,Z3868⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1538,(R (R Z2801 u114 114) u126 126),(R (R Z4139 u48 48) u112 112)⟩,⟨Z1038,Z1886,(R u62 (R Z3200 u61 61) 62),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1089 18),(R u98 Z1949 98),Z3337⟩,⟨(R u1 Z426 1),Z1274,(R (R Z2222 u111 111) u123 123),Z3697⟩,⟨(R u15 Z622 15),Z1433,(R Z2644 u123 123),Z3944⟩,⟨Z917,(R u34 Z1719 34),Z2921,Z917⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1154 u31 31) u55 55),Z2064,Z3493⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),(R Z2275 u112 112),Z3773⟩,⟨(R Z665 u79 79),(R (R Z1471 u31 31) u61 61),Z2690,Z4048⟩,⟨Z961,Z1792,Z2965,Z961⟩⟩,⟨⟨(R u72 Z275 72),Z1210,Z2106,Z3553⟩,⟨Z542,(R (R Z1367 u31 31) u59 59),(R u62 Z2337 62),Z3828⟩,⟨Z714,(R u62 Z1507 62),(R u119 Z2739 119),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),(R Z3093 u59 59),(R u82 Z1007 82)⟩⟩,⟨⟨(R u72 Z332 72),Z1236,(R u98 Z2160 98),Z3617⟩,⟨Z599,Z1407,Z2525,Z3880⟩,⟨Z777,(R Z1552 u126 126),(R u127 (R u119 Z2837 119) 127),Z4156⟩,⟨(R Z1046 u17 17),(R (R Z1899 u97 97) u103 103),(R u63 (R u62 Z3266 62) 63),(R Z1046 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
