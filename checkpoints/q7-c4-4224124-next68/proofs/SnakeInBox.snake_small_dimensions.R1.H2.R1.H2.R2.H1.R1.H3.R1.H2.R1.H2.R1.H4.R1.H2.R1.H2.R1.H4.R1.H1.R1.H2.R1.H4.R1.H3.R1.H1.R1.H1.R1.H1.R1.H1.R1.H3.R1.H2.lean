import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1581229) (lf 132506789404841) (lf 3416479)) (node (lf 972865490711134356) (lf 15906611405) (lf 138005152948403) (lf 138549069316126)) (node (lf 1400995) (lf 103367511432038939215151126) (lf 1711438235534524508) (lf 15033983072)) (node (lf 96768768688294) (lf 6376087639) (lf 3162439) (lf 96768768688294))) (node (node (lf 7305658333200028598407) (lf 1646787) (lf 130307900334283) (lf 12886081552)) (node (lf 1269909) (lf 62128917192721) (lf 68727597867061) (lf 16107462768)) (node (lf 11745435815) (lf 136904298930377) (lf 8658067553) (lf 15704342614)) (node (lf 132504104607917) (lf 106390194929471084095471648) (lf 3318163) (lf 132504104607917))) (node (node (lf 9731956871) (lf 127007083520135) (lf 132507057873069) (lf 102264782405656)) (node (lf 999887088878010510) (lf 50033618231379) (lf 8121147479) (lf 131953073193006)) (node (lf 15637749927) (lf 120410684874907) (lf 3326221) (lf 131956428636256)) (node (lf 7852171315) (lf 827491) (lf 3309929) (lf 7852171315))) (node (node (lf 5570453523) (lf 58829979623499) (lf 13577380161132188991536) (lf 10940039198)) (node (lf 123708011454623) (lf 14832836821) (lf 136905574121688) (lf 1572931)) (node (lf 1417261) (lf 123709890977997) (lf 3408175) (lf 131957099724906)) (node (lf 172627285393434) (lf 128108608413863) (lf 3473779) (lf 172627285393434)))) (node (node (node (lf 1105927) (lf 2072749) (lf 136905372803241) (lf 3359103)) (node (lf 32437673615379) (lf 13624729743) (lf 133605898215603) (lf 1572899)) (node (lf 1417379) (lf 53332287348821) (lf 139105067180253) (lf 15704342595)) (node (lf 1450033) (lf 1843423) (lf 3342667) (lf 1450033))) (node (node (lf 1812062219) (lf 1745097) (lf 1126029664987136170) (lf 123154966773776)) (node (lf 18144022454287) (lf 15101206729) (lf 136905641320661) (lf 16912769148)) (node (lf 11745419399) (lf 1117015867454554312) (lf 3162371) (lf 16912449622)) (node (lf 132503030800529) (lf 1013431976714764496) (lf 3490145) (lf 132503030800529))) (node (node (lf 11745353871) (lf 5436416071) (lf 139104396091597) (lf 10201251864)) (node (lf 53328528793625) (lf 63227757748243) (lf 2039929) (lf 12886425658)) (node (lf 1400875) (lf 9224371956933029675162) (lf 3359007) (lf 15436914790)) (node (lf 2007221) (lf 1876195) (lf 3506539) (lf 2007221))) (node (node (lf 47830836387863) (lf 14698520779) (lf 132506789224625) (lf 10603749406)) (node (lf 12953329809) (lf 52232775721043) (lf 16980598971) (lf 15033958496)) (node (lf 15906218155) (lf 139103053766861) (lf 3211577) (lf 133057014022256)) (node (lf 16845856947) (lf 127008761233574) (lf 3309941) (lf 16845856947)))) (node (node (node (lf 2617434119) (lf 614467) (lf 9150666052578913616040) (lf 3473791)) (node (lf 50031738740763) (lf 122059750981774) (lf 1099011914909499570) (lf 14631067738)) (node (lf 1876137) (lf 66526426882121) (lf 1056887) (lf 16241942642)) (node (lf 106114751783085) (lf 1826975) (lf 3408215) (lf 106114751783085))) (node (node (lf 5033517067) (lf 1876181) (lf 1941613) (lf 131951059927056)) (node (lf 10551960966121102950414) (lf 15101206673) (lf 139104933028053) (lf 13087653934)) (node (lf 1384489) (lf 51133398278171) (lf 3293443) (lf 128657491050586)) (node (lf 8855301943827363070096) (lf 1859683) (lf 3195235) (lf 8855301943827363070096))) (node (node (lf 97316511015049) (lf 14027399367) (lf 8855504637150434525356) (lf 15369175064)) (node (lf 10805829777) (lf 119860996235458) (lf 113643749955258445950812216) (lf 12483076154)) (node (lf 58827831861259) (lf 53332555817045) (lf 3490079) (lf 16242221170)) (node (lf 1458326) (lf 1892455) (lf 3441009) (lf 1458326))) (node (node (lf 10671562903) (lf 1679437) (lf 132506722107568) (lf 123155906297886)) (node (lf 123705863905425) (lf 52232775721031) (lf 16846250203) (lf 15705047146)) (node (lf 1433647) (lf 15101305037) (lf 3522875) (lf 138554706460786)) (node (lf 12953542829) (lf 66527500755017) (lf 3424633) (lf 12953542829)))) (node (node (node (lf 13355835527) (lf 1663171) (lf 1630362445917470794) (lf 86871082516496)) (node (lf 12550660251) (lf 62128917192781) (lf 66528306159701) (lf 1876131)) (node (lf 1026919682631073954) (lf 66526963769369) (lf 2056415) (lf 15033172054)) (node (lf 106114751783057) (lf 53332555735073) (lf 3539287) (lf 106114751783057))) (node (node (lf 25840603766799) (lf 56630687883271) (lf 68727060930637) (lf 86871619387416)) (node (lf 87421577519247) (lf 132506252353737) (lf 9298262528114529304756) (lf 11677769774)) (node (lf 7046832169) (lf 12765570287955624935450) (lf 3482023) (lf 138553095848026)) (node (lf 12550840499) (lf 133606435250403) (lf 3408231) (lf 12550840499))) (node (node (lf 114910844690577) (lf 15638077641) (lf 70926084186217) (lf 133051108442136)) (node (lf 106113677910169) (lf 7852499029) (lf 16712106216) (lf 131953878499386)) (node (lf 129205167055019) (lf 68725718605901) (lf 3309861) (lf 131956831289446)) (node (lf 66524279021593) (lf 13208400238713586106406) (lf 3539313) (lf 66524279021593))) (node (node (lf 1253401) (lf 14832738507) (lf 13651122103080490647602) (lf 128653464518686)) (node (lf 352291) (lf 47834326425623) (lf 2072701) (lf 16913006716)) (node (lf 1360113478899384334) (lf 1826911) (lf 3195205) (lf 1360113478899384334)) (node (lf 1532077) (lf 108807751456828358694338600) (lf 3187075) (lf 1532077))))) (node (node (node (node (lf 1335431) (lf 16980123821) (lf 136904835915977) (lf 3441021)) (node (lf 972865490711134344) (lf 14966989003) (lf 134706483716307) (lf 11677319203)) (node (lf 1466531) (lf 103367511432038939215052822) (lf 1711438235534458972) (lf 1876035)) (node (lf 96768768688270) (lf 6376087583) (lf 3211591) (lf 96768768688270))) (node (node (lf 84122371432583) (lf 1679555) (lf 138004616011979) (lf 13087408144)) (node (lf 1810581) (lf 15101206733) (lf 112434676543674628493180980) (lf 16241279011)) (node (lf 11342766215) (lf 123709622395033) (lf 8658034801) (lf 16107044950)) (node (lf 132503030833297) (lf 106390194929471083827036192) (lf 3375457) (lf 132503030833297))) (node (node (lf 10671497359) (lf 15503777927) (lf 139104127639757) (lf 12886147096)) (node (lf 999886538786652302) (lf 63227757764691) (lf 7986896999) (lf 133052584837166)) (node (lf 11879653513) (lf 138003407790235) (lf 3375377) (lf 133055940280416)) (node (lf 7852204085) (lf 860261) (lf 3359083) (lf 7852204085))) (node (node (lf 14295441557) (lf 58829979607051) (lf 13577380161132188794928) (lf 95668115193886)) (node (lf 10805780625) (lf 16443449557) (lf 16980599027) (lf 1597632)) (node (lf 3288703019) (lf 139103322218715) (lf 3457327) (lf 133056611369066)) (node (lf 172627285327898) (lf 127558852821190) (lf 3506547) (lf 172627285327898)))) (node (node (node (lf 2617319431) (lf 12953460897) (lf 136904835670185) (lf 3383707)) (node (lf 50029859659795) (lf 122059750981830) (lf 1126034063570518226) (lf 1573027)) (node (lf 1482915) (lf 53332287348809) (lf 139104664527069) (lf 15705071722)) (node (lf 62125695688749) (lf 15101321375) (lf 3162451) (lf 62125695688749))) (node (node (lf 5033287691) (lf 1876169) (lf 1062978719843958954) (lf 15369109520)) (node (lf 18144022421519) (lf 16174948553) (lf 136905641320629) (lf 102266258800686)) (node (lf 15503581351) (lf 1008925627771322520) (lf 3187075) (lf 123159932829786)) (node (lf 132504104607889) (lf 1013431976714764448) (lf 3514795) (lf 132504104607889))) (node (node (lf 783713206245908614) (lf 7047028807) (lf 139104396091565) (lf 119856968712216)) (node (lf 53328528793617) (lf 102158438002440724053245970) (lf 66528440393817) (lf 13087752250)) (node (lf 58827026571307) (lf 9224371956933029609626) (lf 3408159) (lf 15704342629)) (node (lf 12013854871) (lf 1908965) (lf 3285391) (lf 12013854871))) (node (node (lf 47830836371475) (lf 15772262603) (lf 132506990739664) (lf 13087522846)) (node (lf 15100813457) (lf 48934106587207) (lf 16846315755) (lf 1572965)) (node (lf 1450157) (lf 139103322218709) (lf 3359035) (lf 136355548954736)) (node (lf 102816351084699) (lf 1908841) (lf 3252619) (lf 102816351084699)))) (node (node (node (lf 4764917767) (lf 680003) (lf 1925227) (lf 3506559)) (node (lf 50031738707979) (lf 122059750949006) (lf 1126033512673722546) (lf 15033172003)) (node (lf 1482925) (lf 66526426882073) (lf 1056863) (lf 16644595832)) (node (lf 132503030849709) (lf 1843297) (lf 3424599) (lf 132503030849709))) (node (node (lf 1207006484530044938) (lf 1026937276964864194) (lf 68727060930667) (lf 133050571571216)) (node (lf 10551960965571011592206) (lf 16174948497) (lf 139104933028021) (lf 11677646894)) (node (lf 3825541159) (lf 50033349713947) (lf 3326211) (lf 131956025983066)) (node (lf 1466419) (lf 63229100089443) (lf 3309923) (lf 1466419))) (node (node (lf 97317584773263) (lf 14564270279) (lf 9298226494919463764140) (lf 126454038577176)) (node (lf 12953329823) (lf 133055135768770) (lf 113643749955258445145505848) (lf 15369453626)) (node (lf 90067113590792198824411146) (lf 53332555817037) (lf 3522847) (lf 16644874360)) (node (lf 1360022) (lf 57731273482311) (lf 3457393) (lf 1360022))) (node (node (lf 10268893319) (lf 5436448843) (lf 1990771) (lf 10604027934)) (node (lf 123708011454617) (lf 48934106488855) (lf 16846250171) (lf 16107700336)) (node (lf 26941189349415) (lf 16980386013) (lf 3350935) (lf 138555109113976)) (node (lf 1581243) (lf 66528037642313) (lf 3449251) (lf 1581243)))) (node (node (node (lf 11208417415) (lf 1728707) (lf 1630362445917470762) (lf 10939924496)) (node (lf 14698143899) (lf 62128917192777) (lf 66528306159669) (lf 15436374118)) (node (lf 1368103) (lf 136904298930389) (lf 2048222) (lf 827478)) (node (lf 132504104607919) (lf 70925010280481) (lf 3359067) (lf 132504104607919))) (node (node (lf 25840603750411) (lf 12027736542807803314182) (lf 68727060930605) (lf 10200834072)) (node (lf 122606218043535) (lf 123709085524113) (lf 9298276040562678857908) (lf 15369355310)) (node (lf 7046897705) (lf 12765570287405265141786) (lf 3514795) (lf 15369764960)) (node (lf 16308936883) (lf 8634112179769926238370) (lf 3424615) (lf 16308936883))) (node (node (lf 6493974569610265067656) (lf 15638143177) (lf 62129722695761) (lf 136349643374616)) (node (lf 123705863954585) (lf 14564368595) (lf 16712106200) (lf 133053390143546)) (node (lf 837765199746654370) (lf 68725987057749) (lf 3326245) (lf 133056342933606)) (node (lf 1405154423310975000) (lf 13208400238163494748198) (lf 3359091) (lf 1405154423310975000))) (node (node (lf 119307817394327) (lf 15906480331) (lf 13651122103080490516530) (lf 131951999451166)) (node (lf 417827) (lf 65426781003799) (lf 68727329366109) (lf 1597526)) (node (lf 1360112928808026126) (lf 6510338139) (lf 3260741) (lf 1360112928808026126)) (node (lf 2072763) (lf 108807751488355205353373736) (lf 3219847) (lf 2072763))))) (node (node (node (node (lf 1597575) (lf 2072769) (lf 136904835915945) (lf 3473789)) (node (lf 972865490711117960) (lf 14027415695) (lf 134706483716275) (lf 11678277678)) (node (lf 1859747) (lf 103367511432038389123694614) (lf 139105067245789) (lf 1876163)) (node (lf 96768768655502) (lf 6376054815) (lf 3342663) (lf 96768768655502))) (node (node (lf 900812294115631238) (lf 1745091) (lf 138004481728715) (lf 9664380944)) (node (lf 1302559) (lf 16174948557) (lf 112434676557187076642734132) (lf 16241680498)) (node (lf 15503532199) (lf 136904298930329) (lf 8658034785) (lf 16241279062)) (node (lf 106114751733905) (lf 123709890896033) (lf 3408225) (lf 106114751733905))) (node (node (lf 10671480967) (lf 1035937878814244998) (lf 139104127639725) (lf 10201096216)) (node (lf 1318945) (lf 63228026216531) (lf 7986896983) (lf 136351119769646)) (node (lf 15637815465) (lf 9224371956933029675210) (lf 3244315) (lf 136354475212896)) (node (lf 1482931) (lf 893029) (lf 3391851) (lf 1482931))) (node (node (lf 1237015) (lf 12175256454401242972170) (lf 13577380161131920359472) (lf 102265185058846)) (node (lf 12953329817) (lf 16443482325) (lf 16980599019) (lf 1572950)) (node (lf 11879686315) (lf 15101305051) (lf 3522863) (lf 136355146301546)) (node (lf 1414162721943142426) (lf 127558852821158) (lf 3539315) (lf 1414162721943142426)))) (node (node (node (lf 2617368583) (lf 12953452704) (lf 8855486620552901755048) (lf 3408255)) (node (lf 32437673615371) (lf 999913480043151502) (lf 1126034063570518194) (lf 1597603)) (node (lf 1417385) (lf 66526963769431) (lf 16980549869) (lf 16107724912)) (node (lf 62125695688721) (lf 1827035) (lf 3342675) (lf 62125695688721))) (node (node (lf 2885902347) (lf 1745101) (lf 1126029664986939562) (lf 126453501706256)) (node (lf 10551960966121102983190) (lf 14027399313) (lf 139104664576213) (lf 12886327342)) (node (lf 15503515783) (lf 1117012018828214424) (lf 3227907) (lf 15369715802)) (node (lf 7084346957107568115856) (lf 1013431976714698912) (lf 3539297) (lf 7084346957107568115856))) (node (node (lf 44533509398543) (lf 7047094345) (lf 132507057627309) (lf 123155503644696)) (node (lf 53328528744465) (lf 102158438020455122562727954) (lf 66528306077753) (lf 12482953274)) (node (lf 58827831894059) (lf 9224371956382669815962) (lf 3440927) (lf 15705350250)) (node (lf 11946737814) (lf 1941733) (lf 3375473) (lf 11946737814))) (node (node (lf 47830836371463) (lf 15772377291) (lf 132506990739632) (lf 10603905054)) (node (lf 15101075617) (lf 65426915254355) (lf 16846315739) (lf 1876160)) (node (lf 15906250925) (lf 15101305045) (lf 3391803) (lf 138554572243056)) (node (lf 1126002723126591642) (lf 66528037642343) (lf 3375481) (lf 1126002723126591642)))) (node (node (node (lf 10134610055) (lf 811075) (lf 59930565173323) (lf 3539327)) (node (lf 10404224882845061103626) (lf 122059348295822) (lf 2007157) (lf 15033720928)) (node (lf 1876141) (lf 53332287332377) (lf 974943) (lf 16913031292)) (node (lf 106114751783081) (lf 53332555800657) (lf 3473751) (lf 106114751783081))) (node (node (lf 11611021453) (lf 1630279) (lf 62129722712109) (lf 136349106503696)) (node (lf 88521357582479) (lf 132506252353741) (lf 136905641074869) (lf 119858445107246)) (node (lf 7046766631) (lf 12765570287955625001034) (lf 3350935) (lf 133055537627226)) (node (lf 63225878454323) (lf 106994141352965631956762658) (lf 3342691) (lf 63225878454323))) (node (node (lf 114910844559503) (lf 15638012103) (lf 9298240007367613317292) (lf 128653061865496)) (node (lf 15100813471) (lf 1744981) (lf 136905641238745) (lf 126456320278586)) (node (lf 129204361732267) (lf 68725987057755) (lf 3178789) (lf 16913309820)) (node (lf 11946737814) (lf 13208400238713586335814) (lf 3482023) (lf 11946737814))) (node (node (lf 10671546503) (lf 7315497035) (lf 64329148555315) (lf 15369224222)) (node (lf 123708011454609) (lf 65426915254295) (lf 16846119099) (lf 16241918066)) (node (lf 1360113478899417126) (lf 16980353237) (lf 3547567) (lf 1360113478899417126)) (node (lf 16980123835) (lf 66528037642281) (lf 3473785) (lf 16980123835)))) (node (node (node (lf 13355901063) (lf 1859779) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 14698373275) (lf 53331750363153) (lf 68727329415221) (lf 15704342563)) (node (lf 56628003282983) (lf 123709622493337) (lf 8658067577) (lf 1876054)) (node (lf 132503030849681) (lf 106390194929471084095537232) (lf 3391835) (lf 132503030849681))) (node (node (lf 25840603750407) (lf 15503794375) (lf 139104396091627) (lf 10939990040)) (node (lf 999887088878043286) (lf 8855446076609772716176) (lf 8121147507) (lf 126455514972206)) (node (lf 11879653543) (lf 138003542139083) (lf 3547567) (lf 126458870415456)) (node (lf 16308986035) (lf 8929260084949279064226) (lf 3457383) (lf 16308986035))) (node (node (lf 3422773267) (lf 14564270217) (lf 62129722695729) (lf 138548666662936)) (node (lf 106113677910161) (lf 14832804051) (lf 136905574121688) (lf 136351925076026)) (node (lf 1053937981860438178) (lf 68725987057741) (lf 3309867) (lf 136354877866086)) (node (lf 1531963) (lf 128108608643271) (lf 3391859) (lf 1531963))) (node (node (lf 720660063086346376) (lf 14832771277) (lf 13651122102529593851954) (lf 133051511095326)) (node (lf 811043) (lf 103367511432038939215151174) (lf 14020102025498824900700) (lf 14631329882)) (node (lf 97318524510375) (lf 6510338135) (lf 3293509) (lf 97318524510375)) (node (lf 1581237) (lf 136905372803303) (lf 3375485) (lf 1581237))))) (node (node (node (node (lf 13020446854) (lf 2072757) (lf 136905372803273) (lf 3539325)) (node (lf 1269787) (lf 14966939847) (lf 138005018599603) (lf 12483584058)) (node (lf 10773348927599370633250) (lf 1777753) (lf 16980599029) (lf 15436636262)) (node (lf 96218677297294) (lf 15101321435) (lf 3162443) (lf 96218677297294))) (node (node (lf 900812294652559497) (lf 1679561) (lf 1126029664987136202) (lf 119856431841296)) (node (lf 18144022454295) (lf 14027432081) (lf 139104933028083) (lf 16644333688)) (node (lf 127004935774343) (lf 136903761928345) (lf 8657969249) (lf 16643981398)) (node (lf 132504104607913) (lf 123709622460577) (lf 3473761) (lf 132504104607913))) (node (node (lf 11745222791) (lf 1646665) (lf 130307900154029) (lf 13087473688)) (node (lf 18144022437905) (lf 50033618214931) (lf 7986798679) (lf 138550143057966)) (node (lf 1044931881915957384) (lf 8191345281055680184474) (lf 3326235) (lf 138553498501216)) (node (lf 16443154611) (lf 958565) (lf 3457387) (lf 16443154611))) (node (node (lf 47830433718291) (lf 12175328511995280900106) (lf 132507057856689) (lf 12886196254)) (node (lf 15100813465) (lf 16443416725) (lf 16980599003) (lf 14631305306)) (node (lf 1417387) (lf 139103053766869) (lf 3277107) (lf 138554169589866)) (node (lf 12550824107) (lf 127558852591782) (lf 3277173) (lf 12550824107)))) (node (node (node (lf 4764852231) (lf 581699) (lf 9150634525732254580904) (lf 3441023)) (node (lf 50029859659787) (lf 114362766901390) (lf 1126034063570387122) (lf 1335382)) (node (lf 1482921) (lf 53332287348761) (lf 1139548161054703836) (lf 16241279043)) (node (lf 62125695672337) (lf 14967070879) (lf 3359063) (lf 62125695672337))) (node (node (lf 5033385995) (lf 1876173) (lf 1126029114627145898) (lf 128652524994576)) (node (lf 10551960966121102983182) (lf 16175079633) (lf 134706483601589) (lf 11677491246)) (node (lf 8486285992611741450374) (lf 1794139) (lf 3260675) (lf 126458467762266)) (node (lf 8855234388183685070992) (lf 1013431976446263456) (lf 3162467) (lf 8855234388183685070992))) (node (node (lf 82208726765350394861289480) (lf 7047159881) (lf 9298240007368016167116) (lf 10201374744)) (node (lf 10805829785) (lf 133605361361107) (lf 113643749955258445950943320) (lf 123157785346106)) (node (lf 58827026554891) (lf 1810525) (lf 3473695) (lf 16108003440)) (node (lf 1458342) (lf 2007269) (lf 3408241) (lf 1458342))) (node (node (lf 87421443301511) (lf 1053962173263995074) (lf 132506990543024) (lf 119857371365406)) (node (lf 106113677861009) (lf 48934106587159) (lf 16846315707) (lf 15436611686)) (node (lf 1941677) (lf 139103322218701) (lf 3506491) (lf 136355683172466)) (node (lf 12953542837) (lf 62129454243913) (lf 3408249) (lf 12953542837)))) (node (node (node (lf 11208351879) (lf 1630403) (lf 59930565173291) (lf 83572547584016)) (node (lf 10404369013426299748362) (lf 1712209) (lf 68727597867123) (lf 1876003)) (node (lf 1876149) (lf 53332287234073) (lf 210015311806558) (lf 14630469718)) (node (lf 132503030849705) (lf 53332555800609) (lf 3490135) (lf 132503030849705))) (node (node (lf 1171471) (lf 56630687899719) (lf 68726792478765) (lf 138548129792016)) (node (lf 122606352326807) (lf 123709085556881) (lf 9150688575524852891828) (lf 123156980039726)) (node (lf 3825606697) (lf 12765570287955625000986) (lf 3449251) (lf 136354072559706)) (node (lf 11289668610479358230546) (lf 106994141370980030466244642) (lf 3359079) (lf 11289668610479358230546))) (node (node (lf 114909770817673) (lf 14564335817) (lf 1974385) (lf 131951596797976)) (node (lf 88521357598865) (lf 6241820755) (lf 136905574121688) (lf 128655343566906)) (node (lf 129205167038635) (lf 68725718605909) (lf 3195173) (lf 128658296356966)) (node (lf 66524279119897) (lf 13208400238713586335782) (lf 3506545) (lf 66524279119897))) (node (node (lf 86871620378758) (lf 14027432139) (lf 13651122103080490647634) (lf 126454441230366)) (node (lf 319523) (lf 52232641470535) (lf 9298289549712696230074) (lf 16644571256)) (node (lf 1360113478899417102) (lf 16980353229) (lf 3178821) (lf 1360113478899417102)) (node (lf 1532085) (lf 108807456308923179341512744) (lf 3506553) (lf 1532085)))) (node (node (node (lf 13356032135) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 120409073901723) (lf 62127843385361) (lf 68727597867093) (lf 15704809578)) (node (lf 56628003266567) (lf 136903762026649) (lf 8658067569) (lf 15435874390)) (node (lf 106114751766673) (lf 106390194929471084095537184) (lf 3490139) (lf 106114751766673))) (node (node (lf 87420906365063) (lf 13490512007) (lf 132507057873101) (lf 95667712540696)) (node (lf 999887088878043278) (lf 1728595) (lf 8121147495) (lf 128654538260526)) (node (lf 11342766217) (lf 138003542139035) (lf 3383707) (lf 128657893703776)) (node (lf 1089973376486105250) (lf 8929278099347788546210) (lf 3211625) (lf 1089973376486105250))) (node (node (lf 5570256915) (lf 1663051) (lf 13577380161132188991568) (lf 10603487262)) (node (lf 123705863954577) (lf 16443416787) (lf 16712007896) (lf 138550948364346)) (node (lf 1053944578930204834) (lf 123709890978005) (lf 3359023) (lf 138553901154406)) (node (lf 172627285393450) (lf 128108608643239) (lf 3424627) (lf 172627285393450))) (node (node (lf 7969714099905612644488) (lf 15906513101) (lf 138005152948451) (lf 136350046027806)) (node (lf 1368227) (lf 103366625961301253300994070) (lf 1711438235534524524) (lf 15033172035)) (node (lf 97318524477583) (lf 6510338079) (lf 3342661) (lf 97318524477583)) (node (lf 16980123829) (lf 132506789404873) (lf 3391869) (lf 16980123829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd6314818d0d6d 0x1dde310818d0d59 0x1de6107821507a9 0x1dee07b80fd07ad) (w 0xf523bec2570465 0x1ddc232477f897e 0x16de30585b68f03 0x17c22a4c60b0a91)) (q (w 0x17cc2e847838be6 0xee41f145d18be2 0x157e305855e8f0b 0x1e1e1f684bf099d) (w 0x2c43c4c5490b45 0x14fc30485168f17 0x1e3630586088a7f 0x1e4628b878f8b46))) (q (q (w 0x16dc2f647938746 0x12fc1f6878707aa 0x168c305856a8b6f 0x1d64150862c8ad7) (w 0x16f629c85bc8f2b 0x1e342f6479787b6 0xd123ccc5170f1b 0x504208479b84da)) (q (w 0x1e7e13b877c8f3b 0x182c2e647a18526 0xab411947a38c12 0x14f42a947a5854e) (w 0x5660ac81868f4f 0x74a3d4c1bd03a1 0x17323d5c0730252 0x1eb60ba855f8abe)))) (q (q (q (w 0x1852309c6130a2d 0x1ebe2a985170a7a 0x1ec62b185d50a9d 0x7423d9c2350525) (w 0x87421347b580ca 0x3341d147b78432 0x130438f47b98542 0x131c39347bb897e)) (q (w 0x2ba3ddc7bb0eba 0x130435947bd8122 0x1e8414a47bf8d8a 0x1e061f687808f43) (w 0x1a3e0c14d02ed 0xf8420747c38206 0x128427f47c584aa 0x9fc23647c78a3a))) (q (q (w 0x38406047c988e2 0x39c37447cb8716 0xd8c37c47cd81ca 0x11aa3e7c6e70dd2) (w 0xff423647d1887a 0x1f5609583e48fa7 0x1f5e37c81f30dbd 0x1f5c10281fb0d91)) (q (w 0x17fc30085a483f7 0x1f6615783ae8faf 0x1a3edc40709ad 0x1a3eec6fb0d1e) (w 0x16a23efc6a90e2a 0xc9427047e18b56 0x1f8e1e583cf0ea6 0xe823f2c1a70419))))) (q (q (q (q (w 0xe0433747e78f12 0x166e305859a8fd3 0x18042b647eb8b46 0x1a3f7c54b0fdb) (w 0x1a343c6cb0d0e 0x17f2348c6fd0d22 0x1a2c00347f18b36 0x1c0400347f38dc6)) (q (w 0x14d42bf46958d2a 0x145a3fac55b043e 0xa8c1d647f78c1e 0xdbc1b582328ff3) (w 0xda4134834a8ff7 0x14e42b147fd89ce 0x1ffe15182328ac7 0xe1439448018dda))) (q (q (w 0xe1437248038d02 0x1a6400348058cce 0xd12403c2330d33 0x782404c2190436) (w 0xf3c287480b8366 0x17cc2c9480d879a 0xc0c2a6c54d0b27 0x2046305858e901f)) (q (w 0x159203ec07100f9 0xda411945658a7a 0x204e30085fe86d3 0x1d122a8c53b0aa1) (w 0xe8240ac7190982 0x46229dc53b0b52 0x1aa436388178322 0x65436348198eaa)))) (q (q (q (w 0x1a3c08c48199032 0x15dc10f468f8e3a 0x1d5435481189037 0x1b3426086dc8d53) (w 0x19b4260867e903b 0x41c29a855a903f 0x156e25384da8a6b 0x20861c2837d0ce1)) (q (w 0x30a40bc195102d 0x1bd2411c0490722 0x10a2412c6e5098a 0x139c28d48278772) (w 0x20ae1c4851a9053 0x1644416c6010b39 0x1bda418c337105f 0x148c37b48338a3a))) (q (q (w 0x148428e8744906b 0x19c4292867e906f 0x148c29387449073 0x1ba429286f69077) (w 0x7240a28118907b 0x20fe0b584db09be 0x210607f8103039d 0x132419287e3107e)) (q (w 0x1aca3f1c0f3041a 0xa4a421c663070a 0x85c12248458096 0x19d41c2871c908f) (w 0x86413c82329093 0x73a425c3ad0516 0x203c058484d838a 0x4ac4268816901f)))))) (q (q (q (q (q (w 0x130438e48179082 0x28405e471d8ea6 0x3cc1c5807100fa 0x2863f4866c80fb) (w 0x2841c283830e2d 0x19ac1c286fa8143 0x210633580068fd3 0x213e10b821d07d1)) (q (w 0x214633f83850e4d 0x214e34286b1000d 0x208438c837f0cd9 0xf241e7848a9043) (w 0x5e43d880b090ab 0x1136226846a90af 0x11c2097c0ff025d 0x96420748598282))) (q (q (w 0x6fa42dc46f08da 0x61242ec1c70902 0x1c9242fc121032a 0x2c2430c4c70986) (w 0x14943b548638f5e 0x136241dc83b0e82 0x11c2432c3cb079e 0xaf2433c25704b6)) (q (w 0xa4c14a825704ee 0x14e629c85d2857b 0x174e359830d0d89 0x21a60b3816f0859) (w 0x17b42e1c60b0b85 0x21b6121829290d7 0x177a437c14d03c5 0x182c2ed45df8be6)))) (q (q (q (w 0x21c602287dc8bb7 0x134a439c5db0b99 0x14dc30148758bda 0x114a29bc5f10a02) (w 0x11b41528877879a 0x204c2f7487988e2 0x21ee2fc85288bdf 0x155608380010aaa)) (q (w 0x19fa43ec0450d29 0x18042ee487f892e 0xdf443888209103 0x220c43e88209107) (w 0x177430085b890fb 0x177643f86808b73 0x14a629585290001 0x1a295c251108d))) (q (q (w 0x204c2e7487f80ea 0xa5429582908b9f 0x220e0b2815e8a57 0x15862b686010ac1) (w 0x15b636e814d0d89 0x15c2442c2ab0465 0xf241de453d8a7a 0x11406043bd820a)) (q (w 0x221e21884fe8ae3 0x10a2444c26d0529 0x10f4287488b887a 0xd9e1b38368911b) (w 0x143a1b4c5d50b8d 0x4f40c145c78392 0x171630085c48bab 0x77a447c2ab0525))))) (q (q (q (q (w 0xffc23548918a7a 0x157e2af81769127 0x162e2bb85f90b15 0x15dc2c3c5f90b0d) (w 0xea244ac21f04ca 0x1244294897855e 0x10cc2814899808a 0x227602287f29137)) (q (w 0x227e4028379052a 0x227c450c01f000d 0x146a44fc6e30d16 0x6c06148a386f2) (w 0x228c1a18007008a 0x20141c086e7113e 0x1a2c37183790dca 0x227e21984628687))) (q (q (w 0x2002452c5f30b75 0x8ca400c6e30552 0xb8411948a786c2 0x22ae02482909153) (w 0x11ac2378145081d 0x199c06a83ac915b 0x22c61908232915f 0x1a1a1c34303a5)) (q (w 0x22ce34586e3047e 0x137a45ac35f114d 0x1b8c43f48b7828a 0xd0e40283430d16) (w 0xa52345c2a90ffd 0xde410b834d0172 0x5342af84628173 0xdc44c8433031a)))) (q (q (q (w 0xa5438a870b0d96 0x2e427384f109ea 0xac415786230e1a 0xde410b828b052e) (w 0x10c14640b98a26 0x12414a428d8562 0x2016157828a8fff 0x1bea43fc4f3084d)) (q (w 0x1f7237dc6fd0702 0x1a45cc6910702 0x15da31ec6470c7a 0x21ee10f800110f6) (w 0x41a15cc2b90465 0x5ac10647f58fea 0x22f6171850e9177 0x86410d80b90df5))) (q (q (w 0x1acc1c086b48173 0xeee1e483ba8df7 0xe8a45fc5210df1 0x16ac2eb48c18542) (w 0xd24172848a8baf 0x1e241cf48c3859e 0xe1403480ac918b 0x13bc0de8492918f)) (q (w 0x232e300854a9193 0x125c28b878d09a1 0x1e441cf478d897a 0x233e416860c919b) (w 0x14841aa8517066a 0x1fbc0f148d186f6 0x114e140845291a7 0x106246ac1a708d9))))))) (q (q (q (q (q (q (w 0xe2440248d78866 0x23661fe8470900b 0x167246dc0910159 0xce446d859d9196) (w 0xb0443d48cb8122 0xc7411942c1858e 0xc6c45848dd8646 0xae615a82b89163)) (q (w 0x11c4235816d08a5 0x237e277851a88a7 0xce2470c4e30a1d 0x17540c348e386aa) (w 0xa4c00b88448bab 0xcdc3f5839e908b 0x14cc2b985888fd7 0x1aaa2c4c00104ce))) (q (q (w 0x175c2d448e5837a 0xfbc14d845e8baf 0x464220841087df 0x1152220c4af0952) (w 0x21a40d5811903fe 0x10f436348e7841a 0x148c28e88e98d82 0xc042a680b091d7)) (q (w 0x149c29088e88a9b 0x23b620083e491d3 0x4ba477c1a50419 0x23a435b48f1827a) (w 0x1b1425484db1162 0x1ebc46d48e991d6 0x23d6306851691e7 0x8b435886bb11d1)))) (q (q (q (w 0x13f43f888e291d3 0x198c35b83550122 0xe341c883890d6a 0x23cc35547f186f2) (w 0x3240de88e38cc6 0xe4435a866300d2 0x1af42638379071a 0x22c418f86b70c7e)) (q (w 0x12a424786b309b6 0x8b427586b10d76 0x23e60f986ac91ef 0x13f42ff860111e9) (w 0x12b4363835511f7 0x74a47ec4bf092a 0xd5446648ff8246 0x46422286c71203))) (q (q (w 0x1a14471806511fe 0x23fc47348e38d76 0x18fc30e86ad00e6 0x238c06280c90196) (w 0x23e447e848f0376 0x10c427586bb0d0a 0x1af425f8379045a 0x1adc2e986630d6a)) (q (w 0x1b141c683910712 0x17fc300860c91c7 0x15fe2bf821e8bff 0x180642988f711c5) (w 0x1fc4306c8c90d55 0x12b4363849504be 0x13ac30084210916 0x49c47644218862))))) (q (q (q (q (w 0xf92300c11908aa 0x43422083e3003e 0x122c25784ad0c02 0x110611684eb0772) (w 0x214c22088e90841 0x73a210c6bb0d0a 0xc6c26d4441890a 0x165e2d585968c03)) (q (w 0x17fe28b85ff0a05 0x18523f8c4eb0a35 0x145c0f288e38a7a 0x1e263c480ac91cf) (w 0xfb43c385d108bd 0x117a2e8c6bd0d82 0x10843f848e9852e 0xa4400c828a8843))) (q (q (w 0xf9247bc2af11db 0x23b412248fd824a 0x23b400349038516 0x241e3588685120b) (w 0x17fa122c245051d 0xdec28f86b3098e 0x1af4360843106aa 0x8cc22186c7087e)) (q (w 0x242635d86b10842 0x1ab2485c6b11205 0x1e643c3490d81c2 0x74400d812e8f33) (w 0x9ec485490f839e 0x1ac4210823304fe 0x244473490b8d76 0x1adc1c4890a9223)))) (q (q (q (w 0xe341a249099212 0x9ec27589090d6a 0x1ac421082330502 0x101447e49098d76) (w 0x71c08c84bb11fb 0x24241dc848b0926 0x10841198443088e 0x13ac35886bb0d0a)) (q (w 0x22c416f84da8843 0x1e8c28b49098466 0x16bc2fc85768f47 0x131c3594577843e) (w 0xb42485c6bd0b5f 0x1fc421086b1071a 0x5bc22a4913845a 0x17a248ac6bb09f2))) (q (q (w 0x87c251857d0b42 0x133c26982990386 0x17342f683ef08be 0x1aaa48bc3ed0a4e) (w 0x14fc48b49198f52 0x136c36285d3122a 0x8cc16a82db05be 0x1ae435785271226)) (q (w 0x10c423986b10d76 0x1fc41bc86bd0842 0x1ada489c90b0d82 0x1fc448989158712) (w 0x245e0d5820c9227 0x31406586ad0c3a 0x136a48ec8cd1237 0x8cc16f891f85b6)))))) (q (q (q (q (q (w 0x1aec3588913087e 0x1943d449218842 0x1aac305858f0602 0x1fac1cf80910b46) (w 0x246c1aa89210ba6 0xe441c486630d6e 0x1ad43f88379057e 0x131c21e86c7059e)) (q (w 0x244c21f82330d66 0x1af421086bb0d62 0x23ac26d86c48b1f 0x8cc16d82df0b1e) (w 0x1ac435d8913087e 0x101426f458f8842 0x8cc22381188f53 0x1ea426d82df0956))) (q (q (w 0x1a1419782d105b6 0x163c21086b10d76 0x12ac0dd848c9227 0x111c47e81191243) (w 0x1aec34282cf0466 0xee421084eb0d62 0x247c11944478b1e 0x1ad248fc443094e)) (q (w 0xb42223c4471226 0x244e21086b1065e 0x13f2491c38d0d69 0xf92492c45f0b9e) (w 0x43420883e31142 0x249e0dd81189143 0x1c093824307d1 0x228416f848d124e)))) (q (q (q (w 0xee422384211226 0x1aec35884eb0b1e 0x1e741f441278d0a 0x9fc482444787c6) (w 0xe34167823304f6 0x1ac434281270d6a 0x135a093c6bb0842 0x5c149479d87fa)) (q (w 0xd542e9891c9143 0xe441c486630d6e 0x1bec3ce87bf0fe2 0xb3c16d82df0d6a) (w 0x10f421f86c70466 0x108435886bb024e 0xb7c26b41278b1e 0x10fc1fe88b10466))) (q (q (w 0x147c29086c10d6e 0x23ac362891f0d8e 0x1ac435d858f024e 0x129c47041278842) (w 0x163e04881e48843 0x314356883f0419 0x168c1ce83a1060e 0xd5428b86090c16)) (q (w 0x108241fc6bb0d0a 0x149c36386b70ff6 0x23ae35886bb0a3e 0x1a2c482c26b1205) (w 0x50420649138466 0x12ac0dd848e923b 0x13f424a84d8923f 0x24a61f5845b124f))))) (q (q (q (q (w 0x8d41478041000d 0x17f42dd892907aa 0xa8430585f30c3a 0x20fc304860f052e) (w 0x131c36086850a2e 0x1acc35b83550d7a 0x9ac21383b10d62 0x1ac411984eb0712)) (q (w 0x49c36088eb0d76 0x1fc449187f106f2 0x10b40f3815a907f 0x1084247827910d2) (w 0x1a1441f86c7094e 0x1ac4119812709d6 0x15f410f483f8d76 0x21a61c185168afb))) (q (q (w 0x1dfc24a83b10915 0x17cc2f685bb0f0e 0x148c304860f0c16 0x71c25d45bb87da) (w 0x2382307c48b0926 0xe743c3834f092a 0x24a629185a30bda 0x24ae02087c3091d)) (q (w 0xa9c3c3828f092a 0x182c11a861d0bda 0x233430485bb0196 0x12fc29186b110d2) (w 0x198c275835504d6 0xde436286bd0722 0xa3c495861c854f 0x1e1c14b82a1092a)))) (q (q (q (w 0x182c11a85ed1252 0x148c35886090b76 0x148c135851709d6 0xa9c3638379097e) (w 0x1b1436086bd0ba6 0x8cc41f87f1122a 0x248c09386bb0d62 0x4d41fd428f8fe2)) (q (w 0x22b209ac3d507b6 0x247c08c42a7854a 0x11ac237840902ca 0x13ac13582a5085a) (w 0x49c3588233051e 0x49c15386850d76 0xa3c35d86b10466 0xa9e2c5821e851f))) (q (q (w 0x32c35681ab0c39 0x162e2d5859e87f7 0x1aaa2cfc8e30a2d 0x15d40de855311b6) (w 0x1a4064839f0b5a 0x136c183831f0c7e 0x123c1aa83910cc6 0xde4275828f0952)) (q (w 0x1fc448a86b30fe2 0x108417084da8aa7 0x49c2a985758d8e 0x136a2a9c28f0952) (w 0x1aec29086b71162 0x15d4254822d0d62 0x154c49145758952 0xa3c09387f10aea)))))))) (q (q (q (q (q (q (q (w 0x12fc3cc86c08aa7 0x17343c045758d7a 0x182431f860b01e6 0x12fc2ba85170626) (w 0x3022ddc6c10d7a 0x180c280460980ea 0x167c0f0460386aa 0xdae1b588e08b3f)) (q (w 0x149436386b7095a 0x71408c460b8a3a 0x1874106819f034a 0x240406280cb0d5a) (w 0x1e0625f86bb0d0a 0x1e04363837511c1 0x1adc2e9860b0d7a 0xe441c486b50cc6))) (q (q (w 0xde4275848f071a 0xa3c2a986c50fe2 0x17cc3014781824e 0x1af436087870be2) (w 0x17ce09e81ce8be3 0xfac23681650232 0x12142d585f7099e 0xe7421684270b52)) (q (w 0x17c445682970506 0x174c1c686b506aa 0x12b436383890d6e 0x1a143c08495095e) (w 0x1af425f84eb0d76 0x1b1430587f106f2 0xa3e093828f0aa6 0xd54434878f0741)))) (q (q (q (w 0x145c4678336895f 0xeb417083ae8aa7 0x16ae3fd88e08b53 0x79e0f3816702b5) (w 0x8ca2f8c389112d 0xff4235460384d6 0x1a140f384928c17 0x13ac14783b9104e)) (q (w 0x6c0e741e7824e 0x148c362428f83a2 0x13ac415468591d6 0xef610e83bc8f03) (w 0x6fa1ddc1050775 0x86c16841bf8206 0x12de1e784b685a3 0xefa25cc3cf0971))) (q (q (w 0x4040ad43bf820a 0x57e080815e82b7 0xb4a0aec10102b9 0xf2c3e242d38436) (w 0x12ee1e784ba8f1f 0x1142137c21904dd 0x8643cf4451879a 0x10361e5840c8f33)) (q (w 0x1152208c3cb0821 0xf342274455879a 0x103e1e5840e889f 0x21723cfc38d0ff9) (w 0xe4445541038206 0x1ff608088828f8b 0x1e1a3ffc3910ffd 0xf0c1fb47878a46))))) (q (q (q (q (w 0x128e1e384a287ef 0x992133c21104cd 0xf0c1fc42658422 0x12961e384a487f3) (w 0xb3207dc0fb036d 0x84c16541b78426 0x3e607c81528597 0xed20a9c20f0475)) (q (w 0x3f41db423b81fa 0xb361c188da81fb 0x23da146c3890519 0x1cc47f43b58712) (w 0x1e6e1c6879a876f 0x16da3dcc5270f71 0x149c46045b78a46 0x20fe27688c2904f))) (q (q (w 0x21022c4c2110b11 0xdec48046618cc2 0xb0610982c09083 0x1a3f5c37b0fd5) (w 0xe2442541098212 0x12be1bf84ae9097 0x2298c5310001 0x14b400045338a66)) (q (w 0x629780008a5b 0x41a297c557020d 0x15e410f41078ab2 0x87e2bd821e8aaf) (w 0x145a2acc6150a2d 0x17e42c045178c22 0x15ee2fd85b08af3 0x155a297c5fb0a5d)))) (q (q (q (w 0x17ac29645578bf6 0x62e580008a5b 0x14c210fc5cb043d 0x16842be45318b42) (w 0x15062b985408afb 0x14ca2a3c5730a8d 0x3fc00345338ae6 0x42e085800681ff)) (q (w 0x1a082c105000d 0x1a6c00341018202 0x160635280068ae7 0x1a2d0c6a1000d) (w 0x1a7c00345b18d4e 0x1e30d80068b97 0x462001c0030231 0x85411d41198d1a))) (q (q (w 0x3f610a80fc8477 0x3f210ac3c10475 0x1c1434c40fd8782 0xf0610e83ba8477) (w 0x1e3a1dfc3c9077d 0x87408245eb8282 0x4663828118820b 0x15ca2fcc4f10f35)) (q (w 0x1c442c045738e0e 0x168638685a08b03 0x172a2d8c7130b61 0x188c00345cb8e16) (w 0x17ee1c188ca800f 0x12ba308c5211081 0x8d414544af8a42 0x90c09683e88c2b)))))) (q (q (q (q (q (w 0x10cc2d586c68c37 0x1ac41f6845f0862 0x16ae3c086bf0d76 0x188e36089090d8a) (w 0x782346c9090d89 0x3b435646998fda 0xa5c34fc3ad0d37 0x103c23845ab8b56)) (q (w 0x1a8643b816d021a 0x16ac36082af115a 0x1b141b685170a72 0x1e0435886bb0466) (w 0x1af435984c70df6 0x1ac435d82330c02 0x1ac41dd848b09c6 0x180436245ab8f02))) (q (q (w 0x138c36385ab0a3a 0x1aec11983bb0916 0x16ea2d5c7810d62 0x1acc37d82af0562) (w 0xa5c363851d0756 0x12a417286c50752 0x16ac24a82e3095a 0x16ae35886bb0466)) (q (w 0x145c29c82af0c45 0x8cc35984c705be 0xa5c35e86b10d76 0x1806271851a8b77) (w 0x1a34311c51d0d8e 0xb6c16e83a90b76 0x1aec11985ab0df6 0x13b428d45ab8d62)))) (q (q (q (w 0x7522d5c5ab0b77 0xc3e1468d802e 0x1a9e04888c68d4b 0x39c06a863f0cc6) (w 0x8b416840e7818a 0x1fe2383c5ab0e0b 0x15441b880e781ce 0x1bec3c7c4c70c26)) (q (w 0x122c27786ab0d66 0x16ac35883bb0d7a 0x8b416887810d6a 0x3b41d6479b8b56) (w 0x1ab415a83710ff3 0x2106363851f0d82 0xeec382848b09c6 0x16ac3cd87810d62))) (q (q (w 0xdc415183a88e0b 0x1bec2ba479b8b56 0x1124456485d860e 0x183c151885d10d3) (w 0x8b435883bb0d76 0x1b1424a87810b56 0x1e1a3cdc7050f36 0x72425d45ef8bde)) (q (w 0x16ac116879b09c6 0x1e3c47244bb8e0a 0xeec24986b30df6 0x1ad42d586bd0d62) (w 0xd3c280478f8f02 0x184c2fe855101ce 0x1acc37d84c70a7e 0x1b1c3c784ef0d56))))) (q (q (q (q (w 0x16ac35e84bb094e 0x39e38284950d6a 0x5760f6816702b9 0x1402073c70701cd) (w 0x22b225dc53f0bfa 0x1b1c3608449056a 0x1aec362851d0a46 0x129c42047078b56)) (q (w 0x1c1407385ab0e0e 0x1c16134890281cf 0x16ac07386b10546 0xad434286c081cf) (w 0x1a642a5427f84fe 0x123416f84928b57 0x1b1c28e86c485bf 0x39a246c4ad0952))) (q (q (w 0x9bc14540e78712 0x11c40b68876895b 0xda428b469988d6 0x1c1e35f86c111ae) (w 0xdac228c16f08a1 0x1b4035853286d7 0x1e723cdc0b10f1f 0x6cc2cf48418952)) (q (w 0x220e34d83aa90bb 0x90c429489786da 0x140a460c4471157 0x63c29a857f06b2) (w 0x118c30e83f507e6 0xeb414b82b108be 0x1a6c34186af0d72 0x14fc40985cd0f8e)))) (q (q (q (w 0x1afc360843311ea 0x1ad427186c70f02 0x1a7a0c7c6c509da 0x22c43df818f055e) (w 0x8cc16a889705c2 0x1bec28d86b10d76 0x63e1c4851b09da 0xb5603a812d03a5)) (q (w 0xadc1acc0eb0759 0xb44245453586e2 0x225e00188528f8f 0x17fa247c2bf091d) (w 0x230e35f86c10866 0x114a465c2a3031d 0x2264331445387fa 0x1a6c1b883ac919f))) (q (q (w 0x63c41585191196 0x232e0968852831f 0x7440e7812d00ed 0x238604d866291b7) (w 0xc0404382bf0691 0xdac227868491c7 0x8cc24687810d82 0xdae0c786b10d76)) (q (w 0x1b12227c31b1081 0x8cc1b5844f0c46 0x39c0c786b10d76 0xabc1d6436b8712) (w 0x147422986c4889f 0x1fec34286c70d82 0x1e0435d86b10502 0x63c1b5827f01ce))))))) (q (q (q (q (q (q (w 0x20ac28c869e81cf 0xdac13f80e7091b 0x154405640e7831e 0x167419b418f8c26) (w 0xdae1b6823284ff 0x240a1b6c6b10d76 0x226405f459d84de 0x1a160b484548c47)) (q (w 0x17423c0c427085e 0x1ed22e8c4970866 0x11ec18088418366 0x184c440859711cb) (w 0x23ae24b84bd11ea 0x1b0247bc57d0b81 0xfc06045d18ba2 0x1e1c43588d6807f))) (q (q (w 0x1eca435c4970766 0x241a3d9c303006e 0x31c46343418682 0x2406486884291ff) (w 0x220a484c1450419 0x2456415836d0a32 0x225a48fc5fd09fd 0x6940b5892383fa)) (q (w 0x248a494c6bb041a 0x1aec10681a1034e 0x10ec21c87f49247 0x8340c484648873) (w 0x5ac0d7443b899a 0x10ec26944cd841a 0x17b426785cd0bda 0x8d41df84468877)))) (q (q (q (w 0xfb417e84e50d7a 0x23ac21d85930d8e 0x1aec358853f0fee 0x1b0436186c5097a) (w 0x1b0c16282af0d5a 0x2454359830701ce 0x20ac28c83ad052e 0x23042e847f586da)) (q (w 0x1afc1df86c7055e 0x1ad42e8c4f109ce 0xdb41d682970fea 0x146407386c30d8a) (w 0x1aec48a83071056 0x1bea3fac69b0d62 0xeb418382970ba2 0x1aec07386c30756))) (q (q (w 0x1464362836d0d62 0x1fd448087f51056 0x17463d1845e86db 0x136a37dc43308bd) (w 0x16140a947f58962 0x131435945858a66 0x23ae258850e9183 0x24523c0c26d0f01)) (q (w 0x1ac435d82330636 0x72425b436d86da 0x5ac0a181ae896f 0x198a480c07d041a) (w 0x12dc28749158166 0x24ae10286ac896f 0xb2a44bc6bb112d 0x4ec1fb42a7854e))))) (q (q (q (q (w 0xdd41bb82328277 0x109c12f83348597 0xdd60f383b9057e 0x11aa1bbc2e11179) (w 0x11c21fbc25504a2 0xee421348bd8356 0x134c0e184a2925b 0xb3c0f341c3899e)) (q (w 0x128e35d86b10466 0x16fc267813b09a1 0x1f5c1cf413b8aae 0x89c22a44d18a02) (w 0x24b4217812702d2 0x9041f445bf8772 0x9061dc8853025a 0x24b61f4825507c9))) (q (q (w 0x1f423f3c7e70159 0xeb23e8c25704b6 0x1a4431492f8572 0x24ce24b84ba9263) (w 0x1a62042c0a30109 0x73a051c22707fe 0x9fc05643ff837a 0x10bc140868484ff)) (q (w 0x14ec3094685884e 0xe3e1c7851a8a77 0xd741fcc8f707f1 0xe8c09c824f06b6) (w 0x1f8422f84630742 0x23de28b86130a72 0x136a49ac7d70a05 0x1ac1824937860e)))) (q (q (q (w 0x10fc21349398592 0xc9c18f82329277 0x7440e384b8927b 0x137a49fc06509b2) (w 0x9f43be494187fa 0x101c26f477d85c2 0x251621f846a9287 0xd124a3c40309bd)) (q (w 0x4e41fc494985a6 0x4e622f8463049e 0x11da127c4b309b1 0x12e21fcc7f70bbe) (w 0x102426f494b8392 0x8a4116836c929b 0x13ce279851a929f 0x11ba4a2c2b91289))) (q (q (w 0xe7c1ce83fb052e 0x254e25584da92a3 0x94c12d87851215 0x242e12b80a28f0b) (w 0x17222bbc5770429 0x9f411945c98fc2 0x255646086c284fb 0x234417e825f0c29)) (q (w 0xe7414b86b3058a 0x14fc30985a30b2e 0x1856361830712aa 0x255e02180d1017d) (w 0x256604380910cc6 0x1e04342822d1291 0xa2c1fe83dd0d0b 0xf76278826d1206)))))) (q (q (q (q (q (w 0x1df42fc82db1291 0x1ad413684f107ba 0x1b1c35d86b10c2a 0x2f433143dd84b6) (w 0x19405380870c2b 0x165c2c58301066e 0x18443098781818a 0xc1c35984c5058a)) (q (w 0x1ad436186c712b7 0x1ab4494861c92bb 0x1adc31f80cd1253 0xff4461495f818a) (w 0x257c18f82330e0a 0x233412d86bb0d62 0x14fc2d1839d052e 0x1acc26283070d6e))) (q (q (w 0x1b1c35b83dd12ba 0x10fc11943dd8d86 0x2586278851a92bb 0x10c05f49638d6a) (w 0x334331861d0136 0x13624b2c0c50192 0x259431f831f1296 0x1acc26288cd12cb)) (q (w 0x1b0c363895b0d6a 0xc444a495b860e 0x259e45583e2912b 0xf7635b83dd12b5) (w 0x256e14582531205 0x2332053c0a70c29 0x146a30ac6130f02 0xb1430a478189ca)))) (q (q (q (w 0x1adc35984c50c2b 0x25224b4c3070d86 0x20a435a496b84d2 0x56a1eec3dd12d2) (w 0xecc1ea416982d2 0x206c2c3826692d3 0xc1403280a684cf 0x314043828b046a)) (q (w 0x25b624a84da814f 0x1e04363896f89fa 0x1ae4209826704ea 0x4ba4b8c02f0d5e) (w 0x74c4b9c40907fa 0x187415086c109be 0x1e6c03286630086 0x8d401b83a1060a))) (q (q (w 0xa2c14888ed014e 0x1b02053c6830d5e 0x137c1f583fd0df6 0xfac11c83d4860b) (w 0x125402e84d70a52 0x14a61d9847708fa 0x11dc23e81c10949 0x1bee2588232894b)) (q (w 0x1b04152879d0556 0x1b1c25284150272 0xa5c29486bd060a 0x15fc10f85e7014e) (w 0x25c435f82611036 0x1abc35c86bb0d62 0xc2418584c90d06 0x14fc2fe85cd0b46))))) (q (q (q (q (w 0x177c45285970aa2 0xbc12f86150fee 0x184c2c58335066e 0x1402053c6c3058a) (w 0x29c359413992da 0x29e1ee86b712aa 0x10cc4b7421f92c6 0x17f426f83fd0d82)) (q (w 0x179e35f84a58a7e 0x1b1c35f88c10949 0xf74361821f1052 0x8ca10fc0a70d6a) (w 0x1296273836711d6 0x11e43cec1b3039d 0xf5c08d84db092a 0x177c45283b307d6))) (q (q (w 0x137c36188c10fee 0x1ad435e89610d7e 0x29e1ee80a7043e 0x118a10fc26d0d09) (w 0x174c30a43dd8bae 0x1b1425e86b70d66 0x258435a86c3014e 0x23ae135893a8d0b)) (q (w 0x9b42fc83410695 0x241e13689068bf3 0x24ee25e86150d69 0x125c1f58537099d) (w 0x12f427386c70d32 0xa4c00b88528a6f 0xefc429c8ab07d2 0x125c28049558d62)))) (q (q (q (w 0x146c27386c712c7 0xa5c1ce85a51026 0x1acc2e9893b12aa 0x1a1405386c50d6e) (w 0x58c20d493b8d86 0x4cc083843508c2 0x126c26983d70afa 0xfb414d82990932)) (q (w 0x1abc35c86c10aea 0x17b42e683b30d06 0x17143fb88a50a7e 0x4ce25e86bd11ea) (w 0xa2c13485370a35 0x21ea21ac39d052e 0x106420d82730062 0xfac1f8846b0862))) (q (q (w 0x1dfc16182c90022 0x8d41ed82fd0606 0x1ad414b8133086a 0x1acc2e98615073a) (w 0xecc34186af0d72 0x184c2cb853f0b46 0x23d42e287f7114a 0x1afc36284bd0d7a)) (q (w 0x1adc342893b0d86 0x7fc44b4011814e 0x49c1ba40318406 0xafc12081e6814f) (w 0x97c13686b5066a 0x13ac26386bd0b7e 0x9063f880108267 0x1b1c35f84331269))))))))) (q (q (q (q (q (q (q (q (w 0xdc02189148587 0xce417d825f0522 0x17f43d3859b066e 0x1aac4ac85030c0e) (w 0xdd627686b509de 0x1b0435f84331186 0xa8430e851b0d66 0x904161839d052e)) (q (w 0x1b0400886b70d8e 0x3e00781528483 0x902161c2791151 0x1872120c0110c02) (w 0x249414b82a106ea 0x136c26f849507d6 0x179c27586bf0866 0xc1c36084eb0d66))) (q (q (w 0x4cc44d86be86eb 0x166c36386c10a7e 0xf6e2d288130b46 0xee445588cb07d1) (w 0x1b1c1ba851a886b 0x16bc46143758d8a 0xdd435e86c709d6 0x1adc00882410a36)) (q (w 0x90418380110ab6 0x13242e943758d8a 0x90635b824106ea 0x14021bac27b08d5) (w 0x169440984d9092a 0x12661fe86b7073e 0x11ac47e816d112d 0xa943e484ab08fe)))) (q (q (q (w 0x257c18f823309b2 0x1ac4275890b0932 0x131c35e83fd0d76 0x90400886c70d66) (w 0x248c35645378a36 0x1b1c24c85af818a 0x188c33144998482 0x97c19c80870122)) (q (w 0x31414b858b12b6 0x168c1cf839d0c26 0x13b429f86ab0d6a 0x16fe28d86b109de) (w 0x16fa30ac2a51109 0x4435b85370932 0xaac20386988933 0x250435e45378466))) (q (q (w 0x89c48245bf898e 0x1dfe06286228d0b 0xce44a880870cc6 0x1c1412f827b0d6a) (w 0x21ee35882271206 0x9bc27682cf0915 0x14dc11484a91206 0x168c2c5887b110b)) (q (w 0xeec466853f0c26 0x1fc435d86b11282 0xe7243dc6b30b7e 0x21ec454c2970f22) (w 0x1adc24c86b30b7e 0x13a24cc2410022 0xcc3bf800d0016 0x24c331861d0a66))))) (q (q (q (q (w 0x13bc355809112b2 0x21c2a086830d5e 0xfac0c483d90a36 0x11ac23782c705d6) (w 0x9ec21b83350672 0x15fc28186b504be 0x89c13887051206 0xc2c35786b90d62)) (q (w 0x221435e86b30612 0x150c2fe858b114a 0xeec29f86130fee 0x1ac43f886bf1282) (w 0x1acc2df86c70d76 0x136a005c6c5060e 0xa9415582330952 0x1ac424c83070016))) (q (q (w 0x1b1400886b70d76 0xddc119400b8482 0x2a006c43d0fa2 0xa4a005c0110c02) (w 0x9ec35040339132 0x22b41dc8852809f 0x12a049c1270d76 0xa5424488990d1a)) (q (w 0x8d4032825f084e 0x166c17e8301066a 0x128c2d186b51022 0xa5c15982a5073a) (w 0x79c09382bf0126 0x174c3df86b309d6 0x34c49140938992 0xdc3de86630d5a)))) (q (q (q (w 0x13bc35588ab0526 0x74a093c4ed0d6a 0x1e9c093427180ca 0x174c2d7839f0b5a) (w 0xdd434c41278992 0x49e093851a858f 0x240c027c04f1159 0x132435d86b1024e)) (q (w 0x9bc14a40938126 0x174c4548092824f 0x1a62049c4c90f7e 0x13b427584ad04aa) (w 0x146c1bac2ab044e 0x90400886b70126 0x2e00886010016 0x4619b808f04cd))) (q (q (w 0xc2c184858b0532 0x233430984af11a2 0x1abc35c82c5098a 0x1ad41c886630d6e) (w 0x1acc36186c7071a 0x24e20986c10016 0x1acc26289330d89 0x206c29486bc8483)) (q (w 0xa6413185e7066e 0xc242c58881114a 0x12bc46883070616 0x233430988f50fee) (w 0x1abc35c80930d7e 0x13141c886630d06 0x1b0412086b3058a 0xe3435a86c70d86)))))) (q (q (q (q (q (w 0x24a2049c6b70016 0x24c120c0c50196 0x2c1c886630d6e 0x3ee2b380fa8127) (w 0x4e21bbc4c50c21 0xddc183853f0bfa 0x1b1c36186b3098a 0x2c35b838d0d6a)) (q (w 0x4e42e986108273 0x1b0c26286c70d6e 0x2c359838d0d6a 0x198c35b80931236) (w 0x1842049c00b0722 0xe7c2d1859b0266 0xe3435a86c70d66 0xbac00883348267))) (q (q (w 0x116c2d980fd07aa 0x229414c85030afa 0x1fdc257882d1026 0x10d435e84c711ea) (w 0x104c099830b0612 0x198c35986af0d72 0xe3435a86c70722 0xe7a008c6c108e6)) (q (w 0x1b0407ec433126a 0xa407c41338d8e 0x2c416680ad0836 0x15743d385c3042a) (w 0x58430385fd0b66 0xa6444b84fd0afa 0xe843d48953092a 0xbd435e83db09b6)))) (q (q (q (w 0x11cc35786b9098e 0xc1c36386c10866 0x4cc2ff83090616 0x1acc00886bf0866) (w 0x1ad436383910cc6 0x2332008c6c1071a 0x44014c7bf0ba6 0x1e1405386bc8023)) (q (w 0x249a053c4c70b7e 0xaac203846b0862 0x3e62d2881303ce 0xc0404880651231) (w 0x29c07c82bf0fd6 0xe7c2d188110b36 0x23ac11940a78d8e 0x79c26d84a90906))) (q (q (w 0x29c18384df080e 0x107a053c6bb0d62 0x23240f683b10292 0x1aac0438333037a) (w 0xafc17d82cd015a 0x168c2e185ad0f4e 0x24447c86aa815b 0x23341cf80ad0fd6)) (q (w 0x24c00880a70d7e 0xe44331838d0d6a 0x1adc00585190d66 0x63c048860c815b) (w 0x4d207cc2bf05de 0x10542e085330472 0x22c281857d0afe 0xcd419b826104c6))))) (q (q (q (q (w 0x250435e83bb01f2 0x1fdc2fe858b114a 0xc242df853f0c26 0x1afc05683070616) (w 0x1ae435884c9014e 0x1acc28c86830d5e 0x1ad436383910cc6 0x24c0088457071a)) (q (w 0x782008c6b70016 0x4401440938122 0x198c35b82410d6e 0x136a005c00b0722) (w 0x15f42f440118df6 0x2e495800a8053 0x14e420d83ef1129 0x23d428b87070b8a))) (q (q (w 0x1abc35c84c30766 0x29e35f86c10866 0x164c181800f10c5 0xac057400f8fee) (w 0xae0a8808d083a 0x206c2bc878f001d 0xd6c1ca829b0afe 0xc341d1400f86ba)) (q (w 0x168c015800f11ee 0x156429f85c50f4e 0x29c35984c511ea 0x1abc35c86c10866) (w 0x1aac1ae835b0d06 0x1ad427886bf09ea 0x3e35b800b06aa 0x9a41ea83eb0d31)))) (q (q (q (w 0xe341498291046a 0xac1328418815b 0x4ec21885870766 0x93414b846b1036) (w 0x168c26783a307d6 0x14fc2e287830f4e 0x115c47a87f70ab2 0x8d449f83028057)) (q (w 0xff434c83e3045a 0x1b0c26286b1077e 0x92412683d481f3 0x1ac04685330afe) (w 0xdc43180af00da 0x3e435e83b3015a 0x1e9c2d183a3052e 0x156429f8593114a))) (q (q (w 0x1a0c35786b90fee 0x1b636184c50d7e 0x1b436284970055 0xd741ad86af0d72) (w 0x3c35f84f50d56 0x2c1aa86b509e2 0x1acc26286c70d6e 0x234294402b8d86)) (q (w 0x4d417582f3031e 0x14e418286bd0766 0x1fdc28b8881114a 0x1a0c35786b911ea) (w 0x174c1868307098a 0x206c2be85c10616 0x1acc01583950616 0x1aac35f800f08ae))))))) (q (q (q (q (q (q (w 0x1abc35c84f509e2 0xd5435a835d06b6 0x1b0c35b800b0d8e 0xae1c6851a801f) (w 0xe8c267824d0275 0x1ad2036c5a30bda 0x1adc00583550056 0x3e00780f98d8e)) (q (w 0xa84413830d11ed 0x29c219853f0b46 0x1afc35786b90d82 0xff44b34133898a) (w 0x187409986b1077e 0x1acc1c6809b12ae 0x1ad4278800f0cc6 0xd541ad835d0d86))) (q (q (w 0x4d635b86c70016 0x1941a382890185 0xf8c1818139857e 0x4ec1f5824b11ca) (w 0xe3435786b9099e 0xca0a8c3d1098a 0x4e417e4033871a 0xa5c01982350606)) (q (w 0x5442fb87e10746 0x125c03688110bb6 0x1ae41e881350d8a 0x131435883bf0d5e) (w 0x255c30e813308ae 0x198c359838d0136 0x1ad4278834f001e 0xd541ad835d0d86)))) (q (q (q (w 0xce35b86c70016 0xe8c14b88990159 0x14fc3fb85a3114a 0x1afc01986bd0766) (w 0x255c30e8133098a 0x198c359838d0136 0x1b0c35a84f1001e 0x2c1aa835b06ba)) (q (w 0x188a019c6b70d8e 0xcc187863f019e 0x198c04d838d0d66 0x1b1c1aa86b5001e) (w 0x1ad41c786b70016 0x2c1aa800f0cc6 0xf9a007c6b70d8e 0x3a019c12d0486))) (q (q (w 0xd5435a838d0b76 0x3e00586b70d8e 0x111a036c15b0851 0x178a056c3e304b6) (w 0x24ac00741338b2e 0x4d620284d8801f 0x9a43cf83410689 0x175c2324139871a)) (q (w 0x137a0a8c2a1104e 0x13fa0adc38d12ca 0xfac0ad86c5092e 0x14fc2e685fd08be) (w 0x1b0c00783991182 0x13c435f86c10866 0x1adc00583550d6a 0xff40ad41618d8e))))) (q (q (q (q (w 0xfec470834682b7 0x1a643e482bf04d2 0x133c12583eb05fa 0x1fdc2cb87830276) (w 0xd3c35786b90c26 0xd741ad800f072e 0xd5435a84f1071a 0x115c35b800b0d8e)) (q (w 0x56c36284970d66 0x3c36188c107a2 0x2c36383550d6a 0x188a09dc1610d6e) (w 0x187406586630136 0x3140b0813b0566 0xd5435a838d001e 0x4ee35b800b0d8e))) (q (q (w 0x4ec35e85af014d 0x3c1ae835b09e2 0x1adc00583550d6a 0x3e07c86c70d86) (w 0xd5435a84ed0055 0x1b1c00786b70016 0x3e16283008017 0xbf2005c92b0015)) (q (w 0xfb4232402b858a 0xb1446f86c2814f 0x1aac2a5882d066a 0x2c1c485fb0162) (w 0x3e6359866300d2 0x2b436184970ae9 0x1b1418384eb084a 0x253c34583890516)))) (q (q (q (w 0x146c35886bb0016 0x94c25686ad117a 0xdb4458836504b6 0xe241d78535075a) (w 0x1ac435d894f0d16 0x2b600580eb0d8e 0x131403482c50a99 0x253c345848c81d7)) (q (w 0x4ee35886bb0016 0x1ad41a7889901f1 0xdc1b288dd0c7e 0x94c145825f0526) (w 0x4ec1b8836d075e 0x2c4a7868b0712 0x233a07cc6b10d76 0x18fc14980f9018e))) (q (q (w 0xe241d788dd04a6 0x1ac435d894f0d16 0xdc41b680ad0c3a 0x2c34d800b0276) (w 0x3e6278821e815b 0x2c209dc9070a6d 0x314070866300d2 0x5861c4878082b7)) (q (w 0x1a7a0f0c00b015a 0x253c34583890ff6 0x2c05686b10d76 0x89c12984ac83cf) (w 0x1a2c1c481e103ce 0x1ac435d800b129e 0x51401886ac83c3 0x22c4224846f08d6)))))) (q (q (q (q (q (w 0x1ac435d894f0d16 0x12b20f3c00b015a 0x87e11382530fa2 0x78411cc3730751) (w 0x1ac435d894f0d16 0x786056800b0712 0xd8c4588451096d 0x17e41d4896b09ce)) (q (w 0x2b40f084e706c6 0x1ac435d894f0d16 0x198a120c00b0712 0x1b1425e80c51262) (w 0x18fc35986c303ce 0x94c149803711ba 0x904273813906da 0x7841b183ad0752))) (q (q (w 0x1aec4a7868b015a 0x243400583890d62 0x2b40f08363075a 0x1ac435d894f0d16) (w 0x1ab209cc00b0712 0xeb42ac87a702b6 0x18fc19087bf0d66 0xea409c80e70646)) (q (w 0x253c34581e106c6 0x2b41c486b10d76 0x94c14980370016 0xd8c09c83a901ce) (w 0x253c34580ad03c2 0x2c1c486b10d76 0x2b625984da8017 0xc209cc4090061)))) (q (q (q (w 0xc609c8471034e 0x69c44b84b309c1 0x4e423584710896 0x78628684d882b7) (w 0xebc1d683210ff5 0x90629e81e283cf 0x149436280310d59 0x149c36085210d8e)) (q (w 0x4e425884d88063 0xc415282ab0466 0x1b1435686bb0d62 0x1b0429086c70a4a) (w 0xaac00840318a4e 0xc40054139854a 0xa04305895a8493 0x1a6c1d682790497))) (q (q (w 0x1b1435d86b11162 0x147c36082af0a3a 0x93612486b70016 0xabc12680ed075d) (w 0x1b1c356851f0d82 0x93612486b70016 0x22c43fd82a30d3d 0x1adc35d86b10642)) (q (w 0x1fe2130c24d0492 0x148c3608265855e 0x2c13086c50d5a 0x87c3fd82490d6e) (w 0x1b1429186c1055e 0x2c35d86b104c2 0xbae12682490d6e 0x92435b824d0472))))) (q (q (q (q (w 0x148c3fa86c48473 0x8e415786c10d16 0x93435d82eb0016 0x8e612486b70d62) (w 0x22c2124c3fd07c5 0xd8c132424d8546 0x1adc36386ad0d82 0x1b14292851d0a46)) (q (w 0x98611c800b04c2 0x1b14360815b0d8d 0x149429385210d5a 0x1b0409c86c682b7) (w 0x1ac4293852102b6 0x4ec36041398d76 0xd7c1b086c70a3e 0x1aec35883a906c6))) (q (q (w 0x220a09dc1390d6e 0x1adc09d868b06be 0x4e635d86b10272 0x1b1c36083630be1) (w 0x149428e85230d6e 0x8e413081390d8a 0xc435b41398016 0x2e09c800b0712)) (q (w 0xc626c82e30971 0x4e615083dd104d 0x73a09dc1c909b1 0x6c03b415b837e) (w 0x56a11cc1cf03a2 0xb6c1684261827a 0xbae02180c084cb 0x10ba179c1490835)))) (q (q (q (w 0xfd421c43058772 0x234299433387e6 0x23c29840898112 0xdc41b5408b8116) (w 0x14fa1a2c3a90683 0xb6c24543478986 0xb1441842db85c6 0xb84453436b8056)) (q (w 0x6143fe818686db 0xe3e0af818086ef 0x22c21cac069101d 0xa4a1cbc31b128a) (w 0x9dc13743bb8092 0xcec41782fc87b3 0xa601481c287b7 0x23721eec2b10759))) (q (q (w 0x5ac23743e78a6a 0x3e262800e87df 0x117a1fac11b02f1 0x16e423b43fb90e6) (w 0xfd62b283f4882b 0x11841eb81730835 0x144c29c85bd06d2 0x5342af41738a2a)) (q (w 0x5cc302441d913e 0x109627a851a82e7 0xd341a582dd04f9 0xf661ec829284fb) (w 0x74a21ac12906ed 0x1d43ee44378256 0x40407f8186888f 0x85c10c87fe88a3)))))))) (q (q (q (q (q (q (q (w 0x1a54022860888bf 0x77a241c82106f2 0x5a421344898ac2 0xde40604169885e) (w 0x9f2246c87d1042 0x94614a829104a2 0x120c1be84471041 0x6fc0e8427d891a)) (q (w 0xdf60e9812f021e 0x47608f811d0aa9 0x1d4a08fc3b308ed 0x15940ba444790ca) (w 0x15e02b80268907 0xfa2244c48902f5 0xd0a00cc0170032 0x9f613e882101a6))) (q (q (w 0x20a2246c4a709b1 0x1d43e1449986f2 0x1e72251c1d3039e 0x14f40ba81df0236) (w 0xb7416944af8aca 0xb7611f888e85a7 0xf940c4811b02e9 0x12de022886c82eb)) (q (w 0xd0a270c7cb0685 0x1d445c450d81c2 0x11434845298142 0x2841bc85290182) (w 0x219c4ae45358702 0xeac12683ac8a6f 0x9ba2a0c27d06f2 0x143429a454384f2)))) (q (q (q (w 0x47a29ac0a104fa 0x954423411f8a2a 0x15360e281be8a2b 0x211a172c2e509b5) (w 0x101c235455584a6 0x10a413d842e8abb 0x199c0658620885f 0x22442ac455f8dd2)) (q (w 0x1d4400185808ac3 0x6540c880028acf 0x6040b3815e8aeb 0x1b4c00186868af3) (w 0x40407f81808b0f 0x15c22cdc1190006 0xc33045718722 0xc3f945af8cea))) (q (q (w 0x1cc0ea45b38dda 0x16fe12180208b73 0xfa2e0c3b907d1 0xb7c16840d781ae) (w 0xb7e222842885a3 0x36e1c580db0181 0xeaa1c5c495091d 0x8ca247c34f060e)) (q (w 0x61215bc2b70576 0x14fa15dc0150036 0xaec3e145d3897e 0xef22ebc1d3039e) (w 0x176e216842b09d6 0x136426d825b1239 0x8a448e84de8bcf 0x12e62f384b905c6))))) (q (q (q (q (w 0x28a2fbc3ed08c1 0x8a611482210572 0x93a2fcc1c91119 0x15942cc45ff88ce) (w 0x182609585d68c0b 0x1056261841507a9 0x174628f84330ba1 0x19ba306c14d0835)) (q (w 0x90c330461d86aa 0xfa409686608c47 0x12b2311c6230772 0x14943b9463f84aa) (w 0x1ba2330c8370e8e 0x3fc0e74663917e 0x464346c7c30d07 0xecc3cb85168d37))) (q (q (w 0x1a8603a863c8d3f 0x1aae31e83130b61 0x1abe18683130c99 0x1abc32d830f0e89) (w 0x1c6418c86488d5f 0x832359c6af0e4e 0x11a40c146b5832a 0x11c20c1c259081a)) (q (w 0x71c0e74259855e 0x1ade187866c88d3 0x16ba35cc30f0dc9 0x16ba35dc20103fa) (w 0x14da35ec1a70342 0x137c43c84d905c6 0x56c0f481ce8a6f 0x3c099847c83d3)))) (q (q (q (w 0x60c1494133858a 0x102443c41838a2a 0xc1c26f86b28d7f 0x1b0e22f80fe8d83) (w 0x174e3c385d30bd9 0xefa125c2c30495 0x2e413e43bf843a 0x1b161e5891c8173)) (q (w 0x12da363c0ef11dd 0x86416144b78722 0x1b4e274851a8587 0x2582383c51f113d) (w 0xaac2ae477f871a 0x1e3e28e89628f0b 0x3a3cbc51f1135 0x1bc06b400f8702))) (q (q (w 0x35e27285f880df 0x24e22fcc3830f79 0x1314015479d870a 0x87e12b821e8057) (w 0xdd212bc27d0015 0x215430743758a32 0x84e10982a68c1f 0x99a006c4e50019)) (q (w 0x21942f342118422 0xa9e08686be84cf 0x1e322e9c5230ba5 0xe2448945e78a3a) (w 0x1c1611387048d7f 0xf6a21cc3c50871 0x149c09c43db8702 0xcce1e183328273)))))) (q (q (q (q (q (w 0x942075c38301d5 0x3dc08e4251871a 0x4761c2839481ef 0x10ea1cac3850f35) (w 0x464352443b8a46 0x1e36262879c8d4b 0x1c12015c3810055 0xe041b54705871a)) (q (w 0x3e61c680f886d7 0x10721c0c4c30d3d 0x17540c1441d8a3e 0x1a7e262853e8307) (w 0xe3a128c26d04a1 0x89c43b479b8242 0x1e7e0e281d08f3b 0x1ef61e583cd08d9))) (q (q (w 0x103a3dfc01503a5 0x13b4132440f8f3a 0x4ac133479d8922 0x1f4608c80fe8f93) (w 0x10423fec7c903a5 0x76a208c3e5125a 0x7a20edc52f0ad2 0xff426c452f827a)) (q (w 0xb0611b82c08ad3 0x128c407c12901fd 0x1d4228481b88be 0x10a421784549043) (w 0x1d6c1f6876e885f 0x4642ba8450905f 0x15ca228c191032a 0xc2d845758aea)))) (q (q (q (w 0x10cc09c48318ea6 0x211e00287dc906f 0x214e39284970e51 0x1be206bc0d70df1) (w 0x66c106485586aa 0x11bc142842690e7 0x1364171894a850b 0x10e243bc40909be)) (q (w 0x125c3aa429f853e 0x159a43dc7530ea2 0xc2d887df092e 0xc082487d90f6) (w 0x6e435248838792 0x256c10b828a910b 0x223e1c483a7111b 0x173e3cb85cf0e0d))) (q (q (w 0x7b60f681f91109 0x742448c01d03a5 0x22560de83ff0036 0xecc20d85c3123d) (w 0x226e189800e912f 0x18623dfc0170f7d 0x103c43c489f831a 0x229e28e8932881f)) (q (w 0xe2e19b838b0a01 0x1e3e1cf87d70f1d 0x229a018c03109bd 0x188c33c47d7897a) (w 0xeac0a18084914f 0x133a042c0f3041a 0x147421c83330622 0xfb40b984fe81e7))))) (q (q (q (q (w 0x50e219851f092e 0x5ce32880030c79 0xc463a680030b95 0x222a31ec0030201) (w 0xc341474d89ca 0x111c454c6a51117 0x7fc10181190992 0x69c0f0846c9157)) (q (w 0x1a520f0c8ab0812 0x14943c948ab8006 0x199403486cc9173 0x32431448bd8c82) (w 0x1ec42fc48bf818e 0x1cec45548c182ee 0x1d2400185729157 0x23262a6890e9187))) (q (q (w 0x1562460c0391181 0x120c2ac48cb895e 0x233e28f85168907 0x24da0abc15705bd) (w 0xb7e280839f092a 0x23861e783cb09ad 0x1832472c7770de5 0x89430748f78866)) (q (w 0x2ba307c21d0436 0x230247cc0910072 0xd6c2be4905829a 0xe661cc87968afb) (w 0x241e1ae835b0afd 0x74a2bec35d0af9 0x244e096890d80e6 0x15da41fc83f0465)))) (q (q (q (w 0x4b43ee45778536 0x2466020886c922b 0x136a48dc3690835 0x246c467491d864a) (w 0x9042ac491b8866 0x10fc135842c8483 0xe2415883ae885b 0x124a1f3c3e7087f)) (q (w 0x20b41c542d185a2 0x804347438b9026 0x247e072820c8927 0x1a3a382c2a30e09) (w 0x247c0fe81950322 0x248e0fe8492923f 0xdfc04883550fcd 0x24f426f437f8a42))) (q (q (w 0x249622487e78812 0xeac1d6831d056d 0x142e28584d6924f 0x1a3a494c4050919) (w 0xa04119492b8406 0xc12140c46f10ce 0xd942a0430589d6 0xe243ec492d81da)) (q (w 0x15860a685608fb3 0xeb41d783711161 0x21c643887ca86e3 0x24aa498c4b10c29) (w 0xec298492b83fe 0x10f42374531807a 0xf7607a83dc9267 0x1c82140c2e10501))))))) (q (q (q (q (q (q (w 0x1ec40bb49358ac2 0xd54048838a8f63 0x246a1c5c0911016 0x71c25c480b8766) (w 0xecc23e493784ce 0x24ee25e87249273 0x12cc206825b09b5 0xc9c26f424f849e)) (q (w 0x171420f43278806 0x24fe43083b311ea 0x123e3eb848f0ba5 0x23da4a2c12102b5) (w 0x46c138494b8b86 0x249a138c17b0162 0x231447c40f181e2 0x11b2493c52106aa))) (q (q (w 0x69449145378a6e 0x243a4a7c6e5041a 0x1dba4a8c3fd0336 0x175a4aac4c1098a) (w 0x19ba4abc0050252 0x11c0c349598c22 0x256e1c6872a830f 0x6dc04b85470b19)) (q (w 0x204c16f405f80be 0x25e2a485a30a96 0x6de01c838d0c4d 0x241a16fc40908e1) (w 0xa761cf83a3053a 0x1fac1cf82fb0f11 0xbb417a827e85f7 0xa843b6427f85f6)))) (q (q (q (w 0xedc0fc800285db 0xbee204853685eb 0x151e0b7816b0fa5 0x1bb40dc82f50fe5) (w 0x74403987f28373 0x69c17d41b98372 0xa84186876a85eb 0x22aa17dc3a1073e)) (q (w 0x3940dc43a1880a 0x16361c687368373 0x1cba3c4c51f0e81 0x12ea3e9c7330ad2) (w 0x6a423844bb86aa 0x18f20d4c2b30812 0xbbc19b463d8232 0x86430147eb8b16))) (q (q (w 0x112c237460390fe 0xacc0d488850346 0x184c3f5818e90ff 0xc0213fc27f119a) (w 0x23340c785970662 0xd5439947eb8c26 0xd5431349078eda 0x1874340495d8c6e)) (q (w 0xfd61fa81d28c3b 0x256213fc09104fd 0xe3433f8681061a 0x1941fa495f8722) (w 0x6b21fac8630ab2 0x4940ad4961828a 0xf1c1e184ce92c7 0x1ec4b984de8787))))) (q (q (q (q (w 0xf1e0e881cf051e 0xee4182828707d1 0x20940a4811b0dde 0xfd40bb8179098e) (w 0x158c01c87c10de2 0xe3437388f90a9e 0x25043774287818a 0x156421684c7127a)) (q (w 0x7940a4814d0de2 0xa1c47283c70366 0x23e42a587a70fda 0x1bb406285190c42) (w 0xe3437380910dc6 0x1b24372800b01c6 0x1ebc47c42878372 0x38c0628621060b))) (q (q (w 0x1b24005838d0dce 0x1b9414386f70982 0xe4433342878372 0x23e2143c2870773) (w 0x24406286210b56 0x2c071838d0dce 0xf1c0d981b90d92 0x20f437485270de6)) (q (w 0xb420dcc3b9050e 0x14640de8895020a 0xa1e1398338820b 0x1cc020812d0b7d) (w 0x221448743398046 0xd40b2805a8773 0xedc3df800303da 0xd60fb85190046)))) (q (q (q (w 0x11ba02dc003000d 0x250c11941ed8312 0x11aa1fac93d078f 0x243a216c46f12c2) (w 0x2194193840b0d4a 0x2b426f84db0df6 0x74a193c865127a 0xd5413f413f827e)) (q (w 0x1d922a7c7370ee6 0x1ac0c7456d8ada 0x22e01e85310116 0x2ca199c33308c9) (w 0x184c2a8859f1082 0xe341c8866e8a63 0x14b42a280948b7f 0x255449d8726812b))) (q (q (w 0x136c17380808a5b 0x1d6a173c93d07ea 0x1516430871f098a 0x20618f80630101) (w 0x1cc218fc0030b41 0x1b237dc76706aa 0x1cc628c842902ce 0x20a420c2650915)) (q (w 0x23ac1fa413f827e 0x14640ab43f58a32 0x110e221860282af 0x136c13a849511f5) (w 0xc2c184802f0422 0x3c4688337060e 0x184c2c58597058a 0x5942d9402f86aa)))))) (q (q (q (q (w 0x24f449980ad129a 0x1d3421388eb0506 0x10f437186ed0a32 0xa0e25584d884eb) (w 0x1364487840904cd 0x1ed40074309839e 0x6cc18486f7061a 0xb141fc847d092a)) (q (w 0x1fdc2ef85930766 0x2442185c6ef098e 0x6cc0de86c9029a 0xc2c37a82d1084f) (w 0x1b943738667098e 0x1bc41e0838d0722 0x1ab437786e90a32 0x162411b878c85a3))) (q (q (w 0xcec1a883530422 0x1fca108c2c5066e 0x24436486ed006a 0xf43108211010e) (w 0x1a24375803b0072 0x20b43fb85930826 0x5a201ac4c711ea 0x774048833b04be)) (q (w 0x110a0b4c2c50a32 0x55c1938227045a 0x2041fa893682af 0xbc03281d103a6) (w 0x1b8c37681570df2 0x20b40b486c90826 0x1bd41de84c711ea 0xe3437383910cce)))) (q (q (w 0xbe37586ef0dca 0x58c269813703b5 0x5e40bd83d30936 0x6cc08d847d08f6) (w 0x3c03281d103a6 0xbc37b830d0056 0x158c2c985df006a 0x14fc28b87f70bda)) (q (w 0x1bac03c86f5058a 0xe3437386ad0d12 0x1b9426383910cce 0x2174184402f8dde) (w 0xe2c37c4035894e 0x1fb428c8091006a 0x1b2437784c711ea 0xd637386e5020a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073927),(3,9664774160),(5,11677712430),(6,76473450479740094625972418),(7,12618090910408166268950),(8,76473745596113478644990146),(12,127008760782983),(20,34346715893769085497495991580828807711499473190978),(21,12618090910408166268998),(23,329432381917351002668578175536733088391262),(24,1135044011537268916),(25,15571148935),(26,338961617419133072420107541670274865545247),(31,8191075032088662122631),(39,5111781311226121239412233716981960),(43,7711639835105849180297),(45,8412526040113757683728),(47,34457706651298201522626570),(54,75566571647587284057178284),(55,999886538719502471),(62,1013416029702004872),(66,8302034751046783672473),(68,123615100291544634567647238),(69,4516075146882334416315912302059037273224372239),(73,1414180314733232159),(74,163425615864568328255403278342),(75,710652842905008774613912223776),(80,14631026783),(81,9298244509318174605513),(83,111225898316026437949849648),(86,139104932790453),(92,107213055254623),(107,8892389110399601385596),(109,1013397337601654926),(115,1094498417932353582),(117,284753715345052483775252078606),(120,68917073752787108832157841),(121,34346682438567400797444304795534294061758384767010),(123,2089335797133173826439968242941962),(124,9298249016216605442267),(125,1801471740275482642),(126,2596457948433337603579868051341344),(127,13020487814),(128,13020520582),(129,138005152481459),(130,133605629837499),(131,14905419600110310195234),(132,13020536966),(133,13020602502),(140,107214464712872),(142,292180448849430005111681392654),(143,111829918476951087208980562),(147,8634076145473805664398),(151,1035923583082487942),(153,2393609089062083725809225067544598),(154,136905574113449),(156,279807093454717274161278091281),(157,16712007861),(159,972870438983245974),(161,2535600816706752625042970685202479),(168,2596428235151942711924780267995153),(169,1468229558448218118),(172,1058448728514674830),(173,133053390684326),(174,9224425981983864504474),(175,128655344107691),(176,16980467937),(185,810742502202212376),(186,91282459710610474537443370),(193,70428415494721391773728902),(195,96218677297287),(199,38689980082625488284237846),(212,136905372278929),(219,8227896424701978992655),(220,67708074011062905016098910),(223,133053390684339),(225,62481261175213735669985597362130321492),(240,139104932995265),(243,626472923923402159352547131552),(244,138004951105702),(246,132506990542897),(253,1015866),(265,282280555275775397087943393298),(266,194621209362531),(271,9335137990867651600585),(276,76171219020334487710736585),(284,11946672280),(285,1876102),(288,4722897959306681204762),(290,69520909383212929630978182),(292,1121528813870399686),(293,41377109994087748048263459373711950018),(294,9187505493132019638466),(295,9335174029561080225960),(296,75566534722570091492491406),(299,15033810990),(300,132506722246832),(304,1089973376486088873),(306,14631510227),(307,1121530463741853863),(311,128657491853515),(312,747802225392671710156836560910),(314,626472924403062543465299050649),(318,1835103),(319,2596388618048186549767325564010527),(320,72846193342493847952310448),(321,136905507012789),(322,75566756119536571266760847),(323,104575551798932479941386266),(326,1013420980121624721),(327,1458311),(334,555399311443244053174594868276047936487441),(335,20771479616320842147974504603294384145),(339,9298280541963685331113),(347,8412728724089973784721),(348,8892357587952331268290),(349,96768768532615),(350,72543814318141199938093198),(352,17115838912022541379696567684838801414),(353,1026942225639629000),(355,9298244509318241714379),(357,1139536064882999490),(358,10551947470165694996502),(360,579425459885331563133912744030),(361,16242155731),(362,15503450247),(365,1126033512673779925),(366,1085489569477017735),(367,1121528812326486185),(370,136904030486741),(371,616566985757385296906445594774),(373,999887088878010513),(374,9298239945236414078993),(377,1630397080600928354),(378,623997044324460240123909734569),(381,58491062446367912084334588903823769617),(386,2596440611529799498113543787765777),(388,1121530463070339246),(392,1053941280395296874),(399,8855464075063215849584),(409,4103511361873140064044612982703355929691553826),(412,127003861852295),(416,1026944424931295426),(417,1572959),(418,68917073752784910748811458),(419,1860057022566555742),(428,1013431976714698897),(435,9335079443522806939842),(436,3481963),(437,292188609283274450977964998682),(438,68917073748282960992862402),(440,75264044999740253590274208),(442,1135045111116079305),(443,1053944579131490446),(446,8929260061855977750662),(447,309514329630138465305336471574),(448,38689869460746878073749542),(453,567643165294163993467168971011127163445279),(455,8633913992795529773222),(458,8296213655892576140887563882840074),(459,616566986015765833424005963970),(460,114852565058373787260166177),(464,75264229494203686082412640),(474,132506252296327),(475,11342651527),(476,8486529197437449765032),(477,999913479774527647),(478,16242229475),(479,16242262243),(480,15705358563),(481,13872528070710259392600),(483,75264524628593670654361794),(492,8634076145473738555534),(493,292181355580764792915323568154),(494,1013431976714576017),(499,68917073752772812899295377),(503,132506990543021),(507,132506990485703),(508,38689980181750314315792466),(509,13688060625574446301264),(511,16308986022),(518,1080992019110232232),(519,5111781311226231937892171847663784),(520,9150666051479267508390),(522,35063091988392191936053318),(526,309519165923712734181814820878),(528,1139547611231781084),(530,14899962043),(531,40379195037831944804481882114476072991),(534,72846488431838485972091024),(535,76171551088751611135492266),(538,1053944579131293831),(539,15503581334),(540,2535581007851665260734022372622370),(541,8356830649921149799590268708257872),(543,123709554950289),(544,134706483716262),(547,1876088),(550,1085495067505434797),(551,1085491220154384544),(552,8412584591307564245134),(553,623997044324487282064988283088),(554,1135039063399170220),(559,13087662239),(564,16443154598),(577,38689980082634285451132966),(580,2176941006520437751822),(582,139104933011688),(583,37389040472561365564072881613588717662),(585,106114953052246),(588,16980336735),(593,13020479647),(594,626472924218563573681246240962),(598,8634076145474074149062),(599,1950091077466054698),(603,127007552954503),(604,623997044361407791260415459495),(605,38690238445175095192961115),(614,8855306445777454497936),(616,316950433269001833483577524256),(624,1013397337400262751),(633,15772401851),(645,9335174027911947329752),(646,123705863954527),(650,128108541304966),(651,233105055989854),(660,14630969439),(661,1035949973643051142),(662,16644980855),(663,1130536559458001065),(664,38689980082640331691212814),(665,15089733908562725388294),(666,14630510679),(667,623997044324478273214184030380),(668,3481969),(669,38689980096170376120893472),(670,3547451),(671,227057742037086),(672,9187505490381696663647),(673,128657693294795),(674,16242229367),(675,136905372786861),(676,3383583),(678,16241868979),(679,343045836346057546080616512256338586501151),(680,3514655),(681,38689980082658477660061722),(682,126458401448070),(683,14499591248083033849922),(684,237503102500958),(685,139104933011672),(686,1121528814205796553),(687,1008911880251637793),(688,38689980141206370179760175),(689,3481903),(690,3547439),(691,1089970077414260850),(692,136905574195431),(693,2892091),(694,9150639005139001606187),(696,87971601760391),(697,15436136550),(698,69521647212432485109850214),(699,18943791104790258640237320400450191426),(700,1053944579198673062),(701,3219811),(702,122408351372412926619615298),(703,15052993570294320398402),(704,16241442930),(706,252561531298705554139634548742),(707,837768498281513018),(709,3514715),(710,136354408104026),(711,11584965138294637936671),(713,3449175),(715,3514711),(717,8412526042313250930856),(718,579425459811522077639044563138),(719,4722897959306681270298),(720,16107225200),(724,1013431976244936864),(725,157783878418458),(727,810742502202261534),(728,16644096120),(729,105565197271208),(731,36574286196931022469922886),(732,97867676196999),(733,16309272795),(734,3481959),(735,14966013982),(736,1094503917571063974),(737,3383659),(738,3416427),(739,1139548160517701813),(740,2974049),(741,15704572010),(743,4612194984015327526960),(744,37783285803524145908793424),(745,4464634545523806421080),(746,96218677321870),(747,106664440488102),(749,1062978720112394410),(750,9298275992726473170974),(751,3449203),(755,4612231017210527285304),(757,136355079839911),(759,14056963983500848717912),(760,132506252443864),(761,11946827945),(763,111225898316026438285582384),(764,10551947470165694996494),(765,27808651491856696322809878),(767,9335174030111305801905),(768,16980533470),(770,2810159),(772,127006613569711),(773,1121528814205984976),(774,13355929156955920621615),(775,1135044561695826115),(776,4612217496515839197216),(777,235304079245406),(778,1085492868750647490),(781,15503999111),(782,9298140884736309698590),(785,1094503917570736158),(798,1026919682631098536),(799,70730757630113133375357129),(816,138555109933185),(817,138553499058305),(833,13020577926),(834,8671005664617535480002),(835,12483346490),(837,1026944424327389378),(838,1589382),(839,98967590600790),(840,14630830170),(842,15033483360),(844,9298244509318241714380),(845,98967590600838),(847,1860057022566482007),(848,87421376192536),(850,1026919683100868776),(851,86441553801713006451875865),(852,1135006073687965820),(853,1116976279464910935),(855,1117015863091470423),(857,136354475475033),(858,106114617516192),(859,711622073411420185),(860,105559626555417),(861,106114147663902),(862,8892199937224012447774),(863,71032878431577794735046850),(864,127558382452825),(865,96218475913350),(866,1080992019110232231),(867,106114214731921),(873,16980361403),(893,9298212975316300472413),(898,1035951624051859650),(899,13577366650333239574576),(910,16644874359),(920,8707921672963121168558),(934,1139543212648317098),(954,8264925050529462878257),(955,864786795631353905),(956,1612353544764842051),(957,1612353544764842019),(958,1026942225639678146),(959,1925339),(960,16980467934),(961,3449209),(962,136905372827849),(963,13872496542763753201752),(964,1080987064529297504),(965,13023824671998182866958),(967,2596457950851484390714305753579552),(968,194072393203806),(969,38689980096170375852458016),(970,8855473062466563088465),(971,1711436585461702748),(972,1026940026280878283),(973,8633913992795529773225),(974,9261364536917104468146),(975,1482902),(976,68916963049800270660255886),(977,202868486226014),(978,1026937277300359313),(979,3547423),(980,136904701575337),(981,11745304711),(982,1661854653933240358),(983,157788509487198),(984,1292559484488859662),(985,6937133792694810468780877012975631),(987,137454793089219),(988,106389641527148872540037137),(989,16644882551),(990,16175112368),(991,1171591),(992,11142315338119512449038),(993,13020586118),(994,114362766712991),(995,9224471048769685373140),(996,1121530463741403303),(997,1013416029701980302),(998,10805780576),(999,995401079087431770),(1000,810742502202335366),(1001,9187577546870719561818),(1002,127558852821167),(1003,563016481593081948),(1004,132506252411040),(1005,1121530463808848073),(1006,1097814),(1007,16912531580),(1008,3514721),(1009,136904298733721),(1010,132504104542368),(1011,75264524628587072376348825),(1012,13087522911),(1013,21270041497080665599399441869423501334),(1014,3416379),(1015,2580767),(1016,16309379294),(1017,1572998),(1018,139104932790485),(1019,230906032734302),(1020,1013431976714698945),(1021,9335079445721964413122),(1022,1121530463741403286),(1023,111063963394207),(1024,123709286916288),(1025,138549069316191),(1026,132506252296390),(1027,954875284611940486),(1028,1126021967399051459),(1029,309520677376283802827309695018),(1030,139105000005852),(1031,13020553383),(1032,3383639),(1033,3416445),(1034,136354475204704),(1035,1040456871201611951),(1036,9298028306845622304814),(1037,1433759),(1038,136351925067834),(1039,136350046019614),(1040,873794545648853134),(1041,96217939001494),(1042,16241918071),(1043,106389641527148872540094481),(1044,16980361435),(1045,2048225),(1046,3416411),(1047,9150675058121249792105),(1048,1116991675178483832),(1049,136352327803005),(1050,136352327802993),(1051,2535581007247682065363910395166737),(1052,1117015863494451230),(1053,136355549806721),(1054,136354475802753),(1055,4929190102657770195420293478498458),(1056,9224471048769685373145),(1057,95668115595310),(1058,67103057725954977309114512),(1059,1597526),(1060,15369224287),(1061,68917073707744515891708064),(1062,1482918),(1063,15503745190),(1064,136350046027871),(1065,1135040155125456982),(1066,1135012665723953243),(1067,232747236229651964539936358414),(1068,1085481871218122919),(1069,74962293209726508034556072),(1071,106114617516174),(1073,38689980082625488284205070),(1074,2040037),(1075,132505715417264),(1076,626472622171585122908373622984),(1077,309521584070648513799190675530),(1078,1040453573673074823),(1079,1414189110826229786),(1080,1013416029701980246),(1081,132504104591520),(1082,124524082331790107717861432),(1083,1135044011537342633),(1084,9298244509318241452204),(1085,1135043461781430389),(1086,76171477310752275358351477),(1087,76473745654666869729550481),(1088,3416435),(1089,124806650757288),(1091,1711498159119638644),(1092,1058467972921213070),(1093,8412589094907258699944),(1094,1035949974650224842),(1095,1035951623917617313),(1096,13356023943),(1097,1085497268072218825),(1098,16308985991),(1099,316950433269082905974458343466),(1100,10671480878),(1101,103367622207080622914215958),(1102,12886204559),(1103,5829819707764255350814),(1104,999913479774462087),(1105,2048095),(1106,3449191),(1107,1094501713648107550),(1108,1026927379749372072),(1109,1008905284121591904),(1110,74962293209726508034818248),(1111,8302034753246813749278),(1112,9187505493132019597506),(1113,13490512064),(1114,8412728729038447247554),(1115,136903694622889),(1116,36574359911844774796722208),(1117,12953428128),(1118,837756402310529047),(1119,1008885483583037465),(1120,225322920576877649162462814225),(1121,1035926881885814886),(1122,86745150360733360006561824),(1123,10551929440923711389721),(1124,1089997566144528552),(1125,38689980082640332832235562),(1126,38689980096170376120959008),(1127,1909594969401598046),(1128,4612217496515839148106),(1129,157783878352922),(1130,1085497268139204777),(1131,13356005721448725102666),(1132,1121528813870252208),(1133,127005539680408),(1134,8412728726838417309849),(1135,16309272763),(1136,16711983320),(1137,465547820825951788459923587263630166679574),(1138,1080969475363307569),(1139,38689980082640332966412314),(1140,13577744960948678787176),(1142,122059750981767),(1143,106114214789265),(1144,1035925232752582790),(1145,316948316837133727796056809494),(1146,228707009478750),(1147,109412398870107956040917039),(1148,708130115585571620661728894993),(1149,38690238445175095931158620),(1150,136904701657257),(1151,10551929440373620023313),(1152,594279228055562781601308024976),(1153,8486502187386436911298),(1154,264946673646399610962649014289),(1155,9298239996914467348573),(1156,128106058031264),(1157,9298244509318174679241),(1158,11141324935),(1159,126455783997608),(1161,15503401095),(1162,15503515734),(1163,132504104468625),(1164,1040453573673099399),(1165,37783285803524145506140202),(1166,136905574064281),(1167,106114617385046),(1168,1126036812349587637),(1169,12953387094),(1170,626472924403071551762119073945),(1171,20771155060631098421093527886581981201),(1172,1139547611231740073),(1173,139101174300758),(1174,75264044999738603383300191),(1175,596756016009306079611418329248),(1176,76473745672688417816322242),(1177,1139543212648169648),(1178,579394628365640623829767569455),(1179,623997044361407791260415451303),(1180,111829992263927382047080498),(1183,599201668883584799929249906730),(1184,136905372786904),(1185,136905372664009),(1186,1089973376486072489),(1187,136904701575369),(1188,75566792949966077096001738),(1189,124826203070194478018420783),(1191,10738606166),(1192,75264524651099022125572264),(1193,136905506881717),(1195,11812593799),(1196,539789614310518074224056467486),(1197,123160268374106),(1198,9298140877039728304144),(1199,623996741428427100520632811550),(1201,1089998115900391593),(1204,108203214805083494590242886),(1209,9187564044322335940742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c18082c10605 0x15fc1f881c28103 0x22c29983510bd2 0x2ac0358611119a) (w 0xc3401e803b0102 0x1fdc2c9853f0bda 0x2a41434081898e 0x2041a988cd073a)) (q (w 0x14fc47a85a3105a 0x1b22040c30d098e 0x20437b408b820a 0x1b8434486eb006a) (w 0x1bbc37286e70d5a 0x244298403588e6 0x1b9c04584c70cce 0xbc01a86ef0dca))) (q (q (w 0xb441c683910cce 0x10b2017c1b90dd2 0x4340d489250c2a 0xd6184890f0962) (w 0x1882040c14d0b1d 0x199c376803910fe 0xe6c058408b8722 0x11f42f287a70266)) (q (w 0x5e2054c511058a 0x46c22482a503da 0x2a403281d305ce 0x14f404086c90116) (w 0xb1423e85e50aca 0x144435686ef0766 0xe3437381b90dca 0xd40d983910cce)))) (q (q (q (w 0x20f437485270de6 0x1bb4371802f0cc6 0x156c2538840806b 0x1bc41e080350dea) (w 0x198c41e838d0a32 0xb2c2104035805e 0x9d421e83bd0f0a 0x20f429386f3006a)) (q (w 0x1ba4376802f0cc6 0x244c3f9402f8dc6 0x5bc236402f805e 0x23c131833a806b) (w 0x23e0b2863c8117 0x1db2054c89f0cf5 0x1d82055c5270a42 0x22a2082c6d9029a))) (q (q (w 0x4de38e81338232 0x55e05887ef03bd 0x44e0878113035d 0x74a0b1c0ef122d) (w 0x5342444165827a 0x10bc1e6863c82d3 0x23d429e838a82f3 0x14ea0dcc5190ab2)) (q (w 0xecc30641c3898a 0xc34150839c83b7 0x19ec30e867f0c32 0x19f415081c283bf) (w 0xba0e1c67b0c32 0x207c4af41ed840a 0x12ea108c3910cda 0x21943e3852d10f6))))) (q (q (q (q (w 0x220c1e782310e5a 0x7f410086a90266 0x7b4017838d0a32 0x19dc26384ba846f) (w 0xe442df866d0d02 0x18b426381b884eb 0xe2a143c6370c3e 0x152c36a875f0fda)) (q (w 0xe443180b1098e 0xa1e28c82870196 0x1cbc06584c710c5 0xa1e1438627036e) (w 0x1894160c0cb124d 0xa1c39487170d9a 0x125424288fd04ea 0xe3426f84d9060e))) (q (q (w 0x207c3c881de84eb 0x13040dc41df8cda 0x6e631b861f0c6a 0xbec1aa80930dbd) (w 0x152c2a487ed0b46 0x6e406580390162 0xc3406588b88127 0x1cdc31382a10982)) (q (w 0xdfa049c0930e66 0x1b3431282a10196 0x24c39487170e46 0x1940d9827503be) (w 0x4f40e981cf02b6 0x7cc10681a7028a 0x43c1c8838d01ca 0x7b401782370d8e)))) (q (q (q (w 0x8040d381328127 0x111c0fe80e5041a 0xbc04985250156 0x16ac059409383da) (w 0x73c01c80650366 0x1b1c09e862903a6 0x1b3c10080911156 0x7f407281f3041a)) (q (w 0x24c338838d0e56 0xbe01783910016 0x1faa049c0c90c85 0x16ca0dcc30f00d2) (w 0x10840b781df840e 0x8de13f81fa83db 0xd3c37b892903d9 0x209437782370982))) (q (q (w 0x1b9427c81b9098e 0x1b9c33386430126 0xe341c98171005e 0x1ee401c878a83db) (w 0xc3c26287690c66 0x9d601c8862846f 0xc34842878c4a 0xb463a7831e8597)) (q (w 0xb2a0f6c20503d9 0x33431242cb8e5a 0xe440f642e78c92 0xbee47c862483db) (w 0xd5439443098422 0xc242a485a3073e 0x153c40e43098d9a 0xe430f430b8982)))))) (q (q (q (q (q (w 0xe4c359431f8162 0x23e44638616864f 0xe405843518122 0xd4445e831e86a7) (w 0x84418587af063f 0xe4c0b8802f0612 0x5c401786b3065e 0xbec33643098726)) (q (w 0x209c48342fb8d9a 0xd461cf838d12ba 0xe2e32e830f0e51 0xe6e0cf81ab05a1) (w 0x5c401781c50471 0x80409942398726 0xfc611c886507a7 0x23ca1fac2010595))) (q (q (w 0x5cc2c3830b00d2 0x8441fa82011246 0xbc1c6823907e2 0x8e60f9839302e2) (w 0x1aec10080c902e5 0x5c4017823903fa 0x69c16f42398726 0xfc6074820c85bf)) (q (w 0xa5c16f43f5834a 0xd4216fc3a306a2 0xbd418780690f16 0x6dc37e864b0e2e) (w 0xe4c0b8802f0b7e 0xd461c68111021a 0x25a216c31f05f5 0x168c16f838b06aa)))) (q (q (q (w 0x229c33b40978a92 0x131c15085cf0386 0xbd44ac80a90cf6 0x19ac30c861d061e) (w 0xbec21686810c72 0x5c40178351012e 0xe34088810d0726 0x1a41858862812f)) (q (w 0xbc0db864b0e2e 0x844184839302e2 0x7cc1fa838d012e 0xffc01840978472) (w 0x6de087813d028a 0x7420e1c93703a5 0x6f60de889500ee 0x84606580cd0c71))) (q (q (w 0x84430c80c90c2d 0x8e404b83f505bf 0x25e1c98171005e 0x8e638b84c70e5d) (w 0x56a04bc391012d 0x1e5c36b42fb909a 0xd5446288c68613 0xe3437386e50122)) (q (w 0x24c36486430df2 0xbc0f680970cce 0x190c35c839302e2 0x5c401781ed012e) (w 0x16ca1a8c3910726 0x7b404b81f703f2 0x110409a41f786a2 0x1bdc377812511fa))))) (q (q (q (q (w 0x4d641284c1098e 0x4d41c681b90dcd 0x199c04981f70c86 0x5c401781ed012e) (w 0x7b404b86e50726 0x236c48740978722 0x137c25a832a826b 0x28c2b483fd0062)) (q (w 0x13b4278852d0a8a 0x111c35241ed8a36 0x7e60fe856683ef 0x13142dd83518402) (w 0x63c2c988e28717 0x1eca0c7c0690fee 0x10b63fb88630b26 0x10b2217c0e9122d))) (q (q (w 0x221c235444180d2 0x1aea221c4cf07d6 0xe2e1c582970882 0x7b42dd82b30c65) (w 0x1d2c30686d083db 0x15ec2ab8215078a 0x8cc12381530b06 0x83c0dd81f7022a)) (q (w 0xafc16782ff026a 0xd2c1a4826d04d2 0x13140b884ed1012 0x23da0a9c4c70982) (w 0x1dfc2da8763042a 0x1c3c35187690112 0x7b40a980898db6 0x2c40438039007a)))) (q (q (q (w 0x131403c8069118e 0x16ec33e4153898e 0x184c2628153041f 0x1f843d388110b86) (w 0xe2c1d185ad0b46 0xd741ad834f0726 0x85606486ba82a7 0x3a445d415382a6)) (q (w 0x7b42dd8088848f 0xf446684c5098e 0x1a446380b10072 0x16b43d380790726) (w 0x54c1cf85a30b86 0x2334262820e8113 0x133a044c1530112 0x1fdc3c188fb08b6))) (q (q (w 0x22610a808882a7 0x7b626285bb0ee1 0x83e3c982970859 0x8563c982970881) (w 0x7b410742cf8192 0x22434080c900d2 0x12a419584de8113 0x1cd43e983fd06ea)) (q (w 0xc7a107c4570472 0xe7c21785ad0f4e 0xe4c28d820f06aa 0x83e18584c7098a) (w 0x8e610081fd0595 0x9fc36c42ff86aa 0x9fc11c430b8e66 0x1b6c3f883088717))))))) (q (q (q (q (q (q (w 0x1694409830b0716 0x1e410782ff073e 0xbfe0648089098a 0x152c37d87ed10dd) (w 0x9fc16680910fe2 0xbfc36f87390ee2 0x1a40648089098a 0x16ec153852c85ff)) (q (w 0x20da184c1a70efe 0x16ec11b430b831a 0xc241fa80690192 0xc3c27c82ff09f2) (w 0xc2c3994309812e 0x13e41aa895d0df6 0xc7c01c86268617 0xe7c2d687a70162))) (q (q (w 0x1e411b87f10616 0xfd4034830f0192 0x13e417f8309041e 0xc3c0648079012e) (w 0x25c10282fe841f 0x1fb40404237861e 0x73c3b3854b0366 0x1ce409287f1059a)) (q (w 0x1b7c0f687710ebe 0x131403480c9012e 0x258c2a241ed898e 0x8dc0f68601021e) (w 0x7b60f98097041e 0xff401881c70269 0x7b4167420f8ad2 0x63a0f6c097061e)))) (q (q (q (w 0xc3c06488cd069e 0xa616c8028831f 0x180211bc0970b75 0x63420e42cf812e) (w 0x253a16cc0390542 0x68401a42ff81d2 0xc5418b8212806b 0x20419b839f00c2)) (q (w 0x9cc3f6882d0b46 0x17ec1bf854b0a92 0x2441aa80c9059a 0x7440dd849280c3) (w 0x1fc4390806100ca 0x1c5c394871b0d9a 0xbb2109c473012e 0xe8c1cf895d0616))) (q (q (w 0x187c040862e84e7 0x14f405880390c4e 0x20613985ad0f4e 0x91c139c1fd0fa1) (w 0x1e5425f876a85db 0x84a184c3a3104e 0x1c82109c23703da 0x1ca438d86cd00c2)) (q (w 0x11cc0f680650e2e 0x18604b87f1046e 0x1f7211bc1a7054d 0x7b403081d30246) (w 0x18603c81bd0426 0xe7c36083e10515 0x15242fd85a304be 0xdfc1668355052e))))) (q (q (q (q (w 0xe4c39486cd0e2e 0x1e404b851b09e2 0x243c0e781ed0192 0xbfc31241bd82e2) (w 0x83c39182d90427 0x5c439486cd0e42 0x1e40b8890f037a 0x1534032806103da)) (q (w 0x12fc3ad41bd80c2 0x14b4143430b897a 0x1940f680c9050f 0x7b417f8061037a) (w 0x1e5425f8634837b 0x168c30983a30612 0x1dba184c5490aa2 0x130c40543158986))) (q (q (w 0x744030854c862f 0xb0431a41bd837a 0xc7e36e87730e6e 0xe436c85f90e65) (w 0xe7c1d1895d0542 0x168c185853e866f 0xc2418f833706ff 0x1d9416c876a8613)) (q (w 0xcde36e87730c6a 0xe2e36f814d0ecd 0x1d942b683170ed5 0xc5e3b9876f0eba) (w 0xc7a1e2c10f12c5 0xa5c27883a306fe 0xc428d847110f2 0x32404b815b0282)))) (q (q (q (w 0x1841e2810d021e 0xdfe0de81a707ea 0x18dc30f843303b5 0x76e31786310c66) (w 0xe4413810502f5 0x1f842b285c503b6 0x184c2ac88f50f2a 0x1dfc18b830b1172)) (q (w 0x3241fa84b90612 0x5c41e2837f0222 0x184087815b0236 0x504360417b837a) (w 0x6f40bd810f02b6 0x18603080790726 0x5ee43281f10771 0x6f618583150eb9))) (q (q (w 0x243a030c1f300c1 0x146a0e1c8650386 0x43c09281db83d2 0x1b343dd893483e3) (w 0x46400180fe8613 0xc5629f88748617 0x78403282ff050d 0x24540e94287859e)) (q (w 0x7fc0df4287850e 0x73c0d38858862f 0xa5c18b8171121e 0x78414381bd0f26) (w 0x3240f68061059e 0x784359806103ea 0x6f603080790726 0x24aa0fac2cf00c1)))))) (q (q (q (q (q (w 0x7d403081ed078a 0xb3e0df890e850f 0x136c259815b0282 0xa84109431789be) (w 0x3242a287230f26 0xc1c18b86b28427 0x5c403c83930426 0x1840f681f5050e)) (q (w 0x25c36941bd837a 0x2a2030c061037a 0x19ec383818907e2 0x7b61f58030837b) (w 0x18640fac3f50d75 0x83a143c2110427 0xb8c19581a706ea 0x15a426f80350a6e))) (q (q (w 0x1aea107c51b07fa 0x8de04b87f1046e 0x8dc18bc8771191 0x25c1c98171041e) (w 0x184335867500f2 0x6f41508212846f 0x18741cf85a70a72 0x1a0431184ed0cf2)) (q (w 0x7b40a841bd8cf6 0x19ec054861903fa 0x146c0de81f500c2 0x6f60308237012e) (w 0x19ec05481390c31 0x19ec340843303ea 0x184209cc061046e 0x1dfc33e866f0986)))) (q (q (q (w 0x19dc09c86790fe2 0x1843408097037a 0x18403c82870d6e 0x69c20088788273) (w 0x207c30841bd821a 0xc6434085bb0cde 0x25c03081390cfe 0x1dfc30e84d083db)) (q (w 0x19b20fac3190d02 0x17740fa84f70112 0xc640f6867d03e2 0x146c03081390cfe) (w 0x17742214089812e 0x17b42fe85bb0cfa 0x184429f82970cde 0x22433b84bf1172))) (q (q (w 0x19fc18c8681012e 0x1862044c0610272 0x1e40448211085e 0x15dc48d408980c2) (w 0xd741ad881f1172 0x188c33c814d01fa 0x1a04339866908e6 0x3f61e8867b0cfe)) (q (w 0xd6c2fe843909fd 0x14fc0ec81d70536 0x12f42f388b9119a 0x1a0432f86690bba) (w 0x41a0ebc67f0632 0x7642fb857d0316 0x128427d829b0b9a 0x22e4466853f062a))))) (q (q (q (q (w 0x19dc25f83ed0ba6 0x19a40eb867d01fa 0xc6434086730cbe 0xe7207ec67b0cfe) (w 0x41e30987e102a6 0x4e4044828701f9 0x814030866500f2 0xa6414d802880c3)) (q (w 0x22e446685d30bda 0xa61f684bf0a7e 0x5ca030c1f300c1 0x185c044c24703fa) (w 0x197432a865705b2 0x80416840fd8c82 0x804188413983fa 0x7f41e9415383fa))) (q (q (w 0x146a0ebc8650317 0x73c0f6c4d90902 0x75c0fac125080a 0x15ac0f14211812e) (w 0x78e1aa8091073e 0x78a109c5bb0c95 0x8e42c386a9029a 0x1fc40a981fd0402)) (q (w 0x78e04b85bb012e 0x53430b803902ad 0x1fc4320865507ea 0x73c0d981d300ca) (w 0x16ec0404157824a 0x39410681a7034a 0x73c03281b302ae 0x1840f1812503a6)))) (q (q (q (w 0x16a040c0970fe2 0x16e065862b03fa 0x176430383990e0d 0x161c354814d095e) (w 0x6240fe81530272 0x6ac062820d02d6 0x314106816b00b6 0x1894260856082af)) (q (w 0xcdc317861f0366 0x4940d381a5039e 0x314065820d02ae 0x25c3f882110102) (w 0x15a40e480308103 0x394266415787fa 0xf140eb41e382e2 0x10bc30b42118102))) (q (q (w 0x197432582c1046f 0xd543c742878c82 0x80411c86a90ace 0xf1418f829983fa) (w 0x25c28d84f10422 0x80402d429b8102 0x18414381630536 0x146c2788081078a)) (q (w 0xd540834287812e 0x196432584bd092e 0xa6e32e865b0cae 0xa660fe82991061) (w 0x78c077820d02d6 0x41a0f1c0610536 0x1aa42b38355097a 0x4e411c887d1062)))))))) (q (q (q (q (q (q (q (w 0x314106816b03fa 0x13c4108828703c6 0x2041e280970a36 0xd40ba8878820f) (w 0x17b42b284cf07d6 0x125c25e853f0ab2 0x19540a6820f0cb6 0x1944320865d0cb2)) (q (w 0x5d61df81710c8e 0x46c0a684bd0905 0xc442b388310312 0x804106815b0b0e) (w 0x55c0f1c0e503fa 0x18404b839302ea 0x55e0838081078a 0x55c07e821103c5))) (q (q (w 0x2041e28061020e 0x3f63e8815a8103 0x804441817900d9 0xccc231406d83fa) (w 0x32c46988f8820f 0x248a0abc091029a 0x161c354835504fe 0x7f4100823900b6)) (q (w 0x13b40de832702c6 0x250404b851b0fe2 0x248a0b1c081060e 0x7f41008831061a) (w 0x204183894102eb 0x9c20b1c163078a 0x5e611b80cb0072 0x5d2107c0970fe1)))) (q (q (q (w 0x25c3f883c503ae 0xb6436642118102 0x1ea40eb42378e52 0x1c8a138c081060e) (w 0x8de3908625046e 0xc9a13fc337061a 0x13fa143c08104e2 0x10cc30385590996)) (q (w 0xb44418814d095e 0x69418885870d52 0x3bc0fe820d0312 0x20413f8287048e) (w 0x206138821102c6 0x196432584c30609 0x32c28d87f109e2 0x25c32086170ca6))) (q (q (w 0x1fc418b416380c2 0x39448481d68423 0x56a138c1fd0062 0x136a13fc8650972) (w 0x7240e184cd00f6 0x844107827f021e 0x20404b817102c6 0x2261fa808880f7)) (q (w 0x62a0b1c1c5121d 0x224077820d034a 0x1ee030886500f6 0xfb4150818d08c9) (w 0x1acc1ca829c8317 0x1544057808d0c92 0x12fc29f86130b46 0x185c32980cb0072))))) (q (q (q (q (w 0x1914320865d0cb6 0x1841c9864f0c76 0x16c0ba8298811b 0x3941068201034e) (w 0x25c28d87f109e2 0x16e040807b011a 0x832057c01f025d 0x70e266817584c2)) (q (w 0x234072821183fa 0x5c4040805b00f6 0x184044405b841e 0x23bc167407b80b6) (w 0x1ec10780ef03fa 0x16e02d808102e2 0x25c30b81570425 0x18402d86550c82))) (q (q (w 0x195a03dc0610112 0x246c2a8856502f2 0x130c1d986130ab2 0x194c0a6807b0cb2) (w 0x184320865d0caa 0x158203dc08100b6 0x161c044c749097e 0x54c10088310d4a)) (q (w 0xb64316408d8366 0x1d6436a875f0eae 0x243c0dd808c82a7 0x18ba0abc17103ae) (w 0xd4a0bcc61f0ac2 0x184c2a881790196 0x1940d98237098e 0x4f40a981d3039e)))) (q (q (q (w 0x55c072820d034e 0x75c046890e8197 0x5c40fe820d034a 0x15843ab408d81ca) (w 0x15843b241538daa 0x23406541578dba 0x20603d805b0102 0x78a046c30d05fd)) (q (w 0x43c0ba40cb84e2 0x1ec02d80e50196 0xa84383405b8102 0x12bc33d86190bb2) (w 0x1aec0c486bd034a 0x3940a681fd041a 0x1a04030863900f7 0x16c33286230cf2))) (q (q (w 0xf1402d86ba8103 0x1fc433c40818102 0x18431c809700f6 0x1ee02d86650d02) (w 0x3940fe86bd0419 0x174c04686188197 0x1774065867b0316 0x18431c82710cfe)) (q (w 0x1ec33e83470b9a 0x81402d80810cee 0x5141f2405b83e6 0xb9c1cf4061824a) (w 0x15a441883190982 0x181c2ac8501092a 0xd540a684af0b5a 0x161c0b986a90622)))))) (q (q (q (q (q (w 0x83410082390312 0x13b402d80d303fa 0x25c3f881bd0a36 0x242c254832a80f7) (w 0x2063f889410ad2 0x1d22046c0750d19 0x2240fb40cb897e 0xc4448781b30d4a)) (q (w 0x83410081a70b0e 0x1ec0b880d303fa 0x1ee02d80970fe2 0x2260fe82010d35) (w 0x2220bac2190d19 0x1ec04b82d503e2 0x69c167408980b6 0x5c406981fd041a))) (q (q (w 0x1ee044807b00b6 0x128a044c48700c1 0x8340e780890c1e 0x1ec266812503ea) (w 0x25c02d80d302e2 0xcac11084a2837b 0x78e26c84df0952 0x62c36c8105095d)) (q (w 0x55c29f85590b9a 0x78c3dd815302f2 0x4f40e781b3041e 0x8342668189028a) (w 0x6f402d839301a6 0x842082c17100f6 0x1ec02d817101a6 0x1efc346407b820a)))) (q (q (q (w 0x462046c08d0182 0x23410681fd034a 0x16c03d80dd048e 0x4b4251407b812e) (w 0x1d401f41058d1a 0x75c09e820c807f 0x20c09f80248317 0x940c58328804b)) (q (w 0x1efc3468221044a 0x36403880c103a6 0x1c40608043004b 0x25c1c9807b01b2) (w 0x121c00c404380b6 0x1d42b8407b8a36 0x36607f83e88107 0x2392017c379005d))) (q (q (w 0x1c4350413f82e2 0x6960d2839a8317 0x22220dec22b0451 0x1d242ba41e3871a) (w 0x7d61c883ba83e3 0x22a107c38907b9 0x88c342408b8706 0x886262836a8427)) (q (w 0x17da114c40912a1 0x88c382422b8a46 0x986438827c846f 0x216a138c1e110ed) (w 0x38c1f342878f7a 0x546293815081c7 0x12ea14cc92d04f9 0xecc0a1429b8a42))))) (q (q (q (q (w 0xa7643289368287 0x41a0f0c1e105e9 0x130407941078a3a 0xa063de828081e7) (w 0x78214dc37b0535 0xe0c21341e18222 0x10e0f980428543 0x14ba061c0450185)) (q (w 0xb0610684cd03de 0x10a16ac1190209 0x76414f4043840a 0x118423284a1093e) (w 0x16120ecc4cf09a6 0xc0c01e803b0592 0x1a41f980b10602 0x1abc32685d3099e))) (q (q (w 0x17b434987450dfe 0x164c2ac87a70a7e 0x1f34326403b8fee 0x3a4314403d80d2) (w 0x193403488630072 0x19c440a8719018a 0x10c3e6804301a6 0xf4431429f81da)) (q (w 0x18a401c803d818a 0x34c33880e90086 0x1ec216cc0430e32 0x1a43a080b10eea) (w 0x1cfc0a6864d0102 0x5c446f86cf0fe2 0x3143e686290072 0x1804069867101d2)))) (q (q (q (w 0x131426387430e7a 0xa7c021871905b2 0xa7e0e4827e8103 0x232a040c0ed0101) (w 0x19e433280a9029a 0x86e10d848a8153 0x125c2e980250d65 0x1d043a287430e8e)) (q (w 0x1cf43808104804b 0x1332012c043004a 0xfc34a4105878a 0xb9e0fe88aa85b3) (w 0xbd63f2820d02d6 0x10c16c80250086 0xb0428d40258102 0x842160c08102e2))) (q (q (w 0x8460b882c10102 0x1f406d80510419 0x7f416a405180e2 0x1aac24b85d30ae6) (w 0x1f742d885a10fbe 0xfc106816b0b02 0x94108805111de 0xd3c22740518102)) (q (w 0x1c635488310fae 0x204106816b0fca 0x7e4012805103fa 0x1443f2820d02d6) (w 0xd9422740258102 0xcb4112810a80a3 0x1a444d407d8756 0x41e14b810681b7))))))) (q (q (q (q (q (q (w 0x70e0fe81710385 0x1aec11c80db02e5 0x36e3fb859303fa 0x36e06d819f0419) (w 0x36c0fe82011061 0x84447783511246 0x36e012852d0102 0x22ac0da813101e5)) (q (w 0x7f427f83570b3e 0x1b3c24b87d70122 0x1d1c33887410e56 0x1d1434987190e86) (w 0x14fc2fe85ed0dfe 0x41c1d640f38a5a 0xd5c34b8703036a 0x1f5c071859f069e))) (q (q (w 0x161c35481190122 0x4e40fe86bb0472 0x38a083c53f0b9a 0x23bc08387530e26) (w 0x3cc0c4852d0422 0x36c040820d02d6 0x41e021802503e6 0x214191831d0d7d)) (q (w 0x1c443a88105099a 0x9040a6876301c6 0x19f436d87350122 0x3cc08387510e22) (w 0x10c0b8820d02d6 0x9406d81f30102 0xef407c40db8a5a 0x3ce21280da81c7)))) (q (q (q (w 0x41e1d687991291 0xdb438a87d70e25 0xc8c18e8107069e 0xb9a083c111010a) (w 0x1cf445f8247078a 0x193424b85d30076 0x1d1c33887410d66 0x14b402187450e32)) (q (w 0x20407981c28077 0x1f5c1a7820e8263 0x67c0fe86a8833f 0x3cc01d820d02d6) (w 0x20409888ef004a 0x67e0fe88308077 0x4c4477803b048e 0xf142b3403b8102))) (q (q (w 0x10ec41781fd0402 0xc4c1b283ad052e 0x1964392876f0ed2 0x204021803b0e86) (w 0x3cc296853f01b6 0x5c408280e28077 0x38c47782e681c7 0x125c27f84330e7e)) (q (w 0x17f402187470e82 0x38e106816b0a7e 0x44c09e81e9020d 0x416106816b035e) (w 0x10cc18884f100d9 0x13fc0fe816b034a 0xeba036c5fd092e 0xd7c1b082b711ba))))) (q (q (q (q (w 0x1d5438a80f181e2 0x38c08288ef00da 0x14b429f80db02e2 0x20401d820d01e6) (w 0x1c4c078810480db 0x5c403687450ea6 0xec06d80810086 0x1c44078813080db)) (q (w 0xec03687510e86 0xee06d80810086 0x2043f280250d75 0x226c2b3406d8076) (w 0x5cc03480510472 0x1f94036892303fa 0x1b601d816b0102 0x18d403480c704e9))) (q (q (w 0x1b4393865b0cfe 0x164c02182f50356 0x9401d852d0fee 0x1b6040820d0102) (w 0x1c60f780710acd 0xd3c1d5831d125d 0x19ac340867d0fae 0x10ac18840db8cea)) (q (w 0xcec20b814904be 0x24421883f90482 0x220c16584ff058a 0x159c2c386a910fa) (w 0x36c0fe892300a2 0x23d4416853f0bfa 0x5ac02182f500e2 0xec3f2806d041a)))) (q (q (q (w 0x67c29680250102 0x2043f2820d02d6 0x6dc45540258076 0x9fa01dc16b03de) (w 0xec0fe80310742 0x94106816b0086 0x7dc445403b8102 0x13240f781b70232)) (q (w 0xc2028c16b10ca 0xbb2036c10f028a 0x4d2038c15b0006 0x5d414640db8fc6) (w 0x136409683e101b6 0x7140e4884d121e 0x5c401d84cd00e2 0x1b4028816b10ca))) (q (q (w 0xee0128081041a 0x7140e4822909b1 0xc41fe82ce80e3 0x144036803b00e2) (w 0x2040b88025041a 0x10cc1154025840a 0x1cfc2b086ce8077 0x10cc3d1822a80a3)) (q (w 0x762038c6df0dae 0x19542e685ed0626 0x14fc3b3869d0e12 0x54c1f680710ac2) (w 0x5e40ab81890612 0x73c0d9808111de 0x1c601288df027a 0x1c4044c0890a35)))))) (q (q (q (q (q (w 0x1c6012813d039e 0x36e36c85610ec1 0x1e5c16b833100bd 0x17e36686d70602) (w 0xb402f85610b95 0x15440bb80b30716 0xe42fe85930ac6 0x14fc3fb85170c26)) (q (w 0x24041db83070152 0x14406d8071010a 0x74c0d9806502f2 0x10c477813d039e) (w 0x237c0c484730102 0x161a016c171004a 0x237c028c16b03fa 0x7f4188405f804a))) (q (q (w 0x1c62ac84af029a 0x5ac016818900be 0x4f404481ce805b 0x7f409b405f8f76) (w 0x5ac016805f010b 0x83401287f1004a 0x144106402d8102 0xb404087e511be)) (q (w 0x6240384051804a 0x214040820d02d6 0x1f943f8820d02d6 0x144012802d0102) (w 0x76a012c0250c02 0x9408782570242 0x10cc44b402d81da 0x1c9439187210e3e)))) (q (q (q (w 0x1042028c8530e52 0x407d405f8256 0xee01d81f08003 0x1acc455821502e5) (w 0x248c35d81fd0402 0x34c062852d01ca 0x213c304402d805a 0x3b401640718256)) (q (w 0x2062078286805b 0x65402f83c9102d 0x21f42e981f0810b 0x1acc0fe82d11062) (w 0x2260428191032a 0x21f40f8830d0ba5 0x7f409c88ab1062 0x6440428089123e))) (q (q (w 0x9412b820d032a 0x123c2b34089805a 0x4e440c81f110fa 0x6440ca808903fa) (w 0xb4012800b010a 0x2c0ca8191033e 0x226016820d004a 0x224054c8730015)) (q (w 0x1e52016c025005a 0x18d2044c79301d2 0x175a06dc82701d2 0xa43a340e38242) (w 0x186422086168053 0x1e4c41382970c4a 0x1742078c53f0b46 0x1cfc0ec803d009a))))) (q (q (q (q (w 0x1c64314864d0ce2 0xa407480d301e2 0x3141f687790ef6 0xf0c3fb88a50b9a) (w 0x1acc3dd853f0bda 0x13b40c7867a8053 0x1d04308873301a6 0x3143b687230cae)) (q (w 0x314044873c807b 0xa406d8744809b 0x11cc359803d009a 0x1eec29f85a3018a) (w 0x39401687f101da 0x94005820b00e2 0xf60cc820c8053 0x6440fe803b0621))) (q (q (w 0x2c1068189032a 0x1eec29f85cd004a 0x6540c8819e8077 0x7f440c404d841a) (w 0xb4201dc03b041a 0x6540c8808983fa 0xec02640db841a 0xb400587f10052)) (q (w 0x9400580db004a 0x4ac2bc40298052 0x2c3f88029010a 0xa6016802511be) (w 0x21e40408141071d 0x237c005819b0402 0xb401487f1004a 0xaec03d81d48077)))) (q (q (q (w 0x4040cd812b030a 0x66c0958181109e 0xa4012803b0016 0x8044554025805a) (w 0xb608789448053 0x8ca01dc0e11089 0x13c41af8361037a 0x2062f9890e80f7)) (q (w 0xa12012c2050049 0x3bc03b4085887a 0x24c33340db81ba 0x3c6162893881df) (w 0x22b2079c8690465 0xa2c113822f04f6 0xa9407940fb895a 0x2d441040f3845a))) (q (q (w 0x41630a828a8203 0xdda079c0f304dd 0x13d427881d3002a 0xde421241078a36) (w 0x212414c83428227 0x4a40834131800a 0x1d402284e0820f 0x4c6098813584fa)) (q (w 0x14a402287cb0dc9 0x4de29a80a104fa 0xe1439041318262 0x9a445841398cf2) (w 0xb74414804e82a7 0x9f41bc83b5055e 0x5ce1bc85ba82af 0x4e424c81431005))))))))) (q (q (q (q (q (q (q (q (w 0x19ec33b867d0efe 0x50e09a813110a2 0x1dfc289849900a1 0x50c1c286cd029a) (w 0x4c4428884902ae 0x4d43bf81391086 0x5cc1df861b02e6 0xde408387bf0efe)) (q (w 0xba4178841480a3 0x4dc0898050820f 0x1443f4868c80a3 0x14a413086e48227) (w 0x5cc050c5350142 0x223429c88e88263 0x21ac3c3825f0bea 0x10cc2898379060e))) (q (q (w 0x864145413587da 0xfec08f4137842e 0x4d208fc5130866 0x172c2b98581092e) (w 0x4d63ef85a10b62 0x16dc14b82f7023d 0xfb41d983a9020e 0x15cc2c08135092e)) (q (w 0x16843ee85b10b96 0x14413e83790fbe 0x4c41de849901f2 0xecc08385ee823f) (w 0x125c21984fd07da 0x16c42e585730b02 0x144c3ef85a10fba 0xef424c80f900a2)))) (q (q (q (w 0x3e608f834f0262 0x9f405c850d0a81 0x74a083c0510476 0x13d4083837d0d86) (w 0x44c09880511146 0x252c2fe40f981f2 0x1a1c29585031132 0xecc45184f5067a)) (q (w 0x172c2b985810866 0x144c1bc87df0b42 0x14407c834f0efe 0x28424c81130262) (w 0x13c1e582c681f3 0x13c12d82c6809f 0x17c4458888d04da 0x14541458219067a))) (q (q (w 0x228c27886990796 0x1441bc82370932 0x13e07c827d055e 0x3e61bc850d0759) (w 0x11aa027c04f0141 0x54a083c3cb079a 0x3e413e411f8432 0x8f440340f98226)) (q (w 0x20ac19e828b042e 0xd84027805106f2 0x28407c827d06be 0x4c63d6870681f3) (w 0xc6c03e81bf0d05 0xaa40288807063a 0x3e41d384f50546 0x4c203ec37904fa))))) (q (q (q (q (w 0x1c08d818d029a 0x1684358870b0d96 0x1f4427845f0e2a 0xac4157829700a2) (w 0x44c24c80f904fa 0x13e27884f5009e 0xde4027850d0755 0x9f4415827d0226)) (q (w 0x2f405c8806809f 0xe941af851b067e 0x44c0288379009e 0x9f407c82a30552) (w 0x232027c1730142 0x9f41bc86e501c2 0x44c0278535108e 0x148c28e876c809f))) (q (q (w 0x147428f876a80a3 0x193445f867080fb 0x147c379408d85be 0x2e607683708143) (w 0x1dca05ec8b70419 0x20d4379405180a2 0x32e065875281f3 0x1be2089c5270de5)) (q (w 0x1f402841319066 0x1f605086f880a3 0x28605587890e8d 0x2c2055c04f0aa5) (w 0x13c17e40b1809e 0x4e602783a2826b 0x2ca0a1c04f073d 0x13c19a40b3809e)))) (q (q (q (w 0x55e027839c82a7 0xcea0b9c04f0601 0x13c4314175809e 0x5e6027885682ef) (w 0x14fa0c6c04f1199 0x13c2ac418f809e 0x67e02787f68333 0x184a0d2c04f11e9)) (q (w 0x13c28b41af809e 0x6de02788e6836b 0x1e4a005c04f0015 0x13c1c041bd809e) (w 0x76602783f88387 0x14ea0edc04f0d3d 0x13c0a841ef809e 0x7c602788ce82a3))) (q (q (w 0x24fa0fcc04f0ac1 0x13c2414211809e 0x6e602781b8842b 0x10a04bc04f012d) (w 0x13c02d4043809e 0x2a602780a880b7 0x23ca012c04f0049 0x1c441a0404f809e)) (q (w 0x92c45842258ea2 0x8941c487f88453 0x250a112c6f5055e 0x89611282398642) (w 0x8cc10dc21d0435 0x203421084a70892 0x1afc1e0421d89c6 0x86c2b483c90642)))))) (q (q (q (q (q (w 0x3fe12180fe8477 0x8f61fe83e507c6 0xabc4468107023d 0x1f1c11e811f870e) (w 0x11ba10dc21b0476 0x68410683a702de 0x8f60dd81f68477 0x8f4120c2650921)) (q (w 0x132426c84090476 0x13ac1e0823b89da 0x2242123c5690436 0x95e149824b803e) (w 0xf0412087c30f7e 0x98637686e30572 0x4740d687c50ccd 0xa4411a803700a6))) (q (q (w 0x14e06285110516 0x13ac28c856904c1 0x86e10d824709da 0x1b8c15c82c71119) (w 0x38446085ae848f 0x24bc003814d018a 0xb2c188858701ce 0x69c0cd81190006)) (q (w 0x21e40c482470356 0xae422688b0800f 0x3fa073c0350dc6 0x9241f282af026e) (w 0x13bc23f80e7000e 0x87428c84ed09d6 0x135425583cf0642 0x1e2f8882b0436)))) (q (q (q (w 0x39e25387db0439 0x894003831b0be1 0x114c2a18902800f 0x1c112882b09d6) (w 0x250c1c486ed0dc6 0x3fc190822881ff 0xe2437686e3000e 0x8e445a40ff855e)) (q (w 0x1c37186ed01fe 0x3fe0bd88c8800f 0x93434582e50755 0xdc41c487110ea2) (w 0x4661c487110ea2 0x46608c80ed0de9 0x14b20bdc46909b5 0x205c30441198232))) (q (q (w 0x10c00587110ea2 0x1bd408c87430a22 0x1ec405841198a8a 0x112c1f740b18072) (w 0x182c0b688d88357 0x87626f80248437 0x320dbc14d036d 0x89621e860b054a)) (q (w 0x190a0acc12902b1 0xf6414a4229818e 0xd5406a86e88473 0x86e157821a848f) (w 0x2aa04bc0970dd1 0x64c16740ab858a 0x1df426d42498b66 0x1b8c37685190a1e))))) (q (q (q (q (w 0x44c4988663107a 0x198c37686e30dd2 0x5fc1224261907a 0xb0c426828f121e) (w 0x7240e285c709b6 0x15740d584090b66 0x984237860b08d6 0x1bb437186e90226)) (q (w 0x916331883d0a32 0x1232103c2070cc5 0x112c10385b30812 0x20f408982450cc6) (w 0xb340fd42618dd2 0xe4433380ef00d2 0x1e9c03c866309f2 0x98437a802b0b32))) (q (q (w 0x1752132c6e9061e 0x1654356836905e6 0x3ac00780370072 0x199c077862100d2) (w 0x1bbc1c881a90766 0xefc132823507c6 0xe3437382610dea 0x1bc42188079061e)) (q (w 0x81c2d98409087a 0x44c12286630896 0x190c37486e5107a 0x1b8c10385b30fce) (w 0x1ba4089844b0892 0x20f43318245079a 0x7ee04881fa840f 0xeb2103c389040d)))) (q (q (q (w 0x916103834f048e 0xc841cb83fd0d7d 0x1bb409886e30636 0x6b2123c66300fa) (w 0x86c46c83e5027a 0x97c44787c507fa 0x25cc25140df81be 0x201414982c7008a)) (q (w 0x4d411a82b503ea 0x22c418382070a22 0xb1412386ed0dc6 0x4c403e80070dca) (w 0x114c48140458cc6 0x54c12f80df125e 0x9140228591105a 0xad418d8321040e))) (q (q (w 0x1be437686e31162 0xb142398247077e 0x4c403e80070dca 0x25a437740458cc6) (w 0xb1c11a83eb07fa 0x3ac01b82910526 0x16542de8371018a 0x1143338069001e)) (q (w 0xc1c00382070a22 0xad419286430dca 0x1bb409886e31162 0x91c378866300fa) (w 0xf9409e8052808b 0x47c1fe821b11b2 0x1b9c45a83ad04d2 0xad412383bf008a))))))) (q (q (q (q (q (q (w 0x22c419086e50c86 0x1b8c1038307064a 0x1f400384730dda 0x137c003c6630262) (w 0xabc1a240458262 0x4c40228407040e 0x1f433186ed0dc6 0x24143384007800e)) (q (w 0x1ba2022c6290e7e 0x6ac0d640538226 0x44408a85b280fb 0x58407d40df822e) (w 0x4dc3fd83f71126 0xd8c1578107040e 0x1c41e80f90be2 0x10f445984ac81f7))) (q (q (w 0x1fec1b7836301f6 0x81c09b80070be2 0x3e441e82af020e 0x44e369815e81f7) (w 0x44a08bc80100a5 0x44e003820702ce 0x47e22484070b39 0x14c0898161000d)) (q (w 0x8cc30582128263 0x1b8c26d84b10c2a 0x10f43c282070dda 0x44c09880fb000e) (w 0x4c6103851a8227 0x1c37182a50021 0x4607d80df0556 0x11bc46c811f08e1)))) (q (q (q (w 0x137a08fc1371266 0x6ac2d9413588ce 0x9220a9c0070b8e 0x54c27484db0966) (w 0x10243a6826f04f2 0x182c2358903077a 0x47c2ad81350f0a 0x1c1038011026e)) (q (w 0x137a008c11301f6 0x4dc25687fb04aa 0x81c02983a906de 0x1c07d81150022) (w 0x1fec4a383bc826b 0x139422281370852 0xea40898115026a 0x156c103801100a6))) (q (q (w 0x137a089c00701f6 0x44437187fb0816 0x1c07d81130b66 0x4410380530752) (w 0x2b600380fb015a 0x45c00387f501f5 0x1a008c011015a 0x101c28540ad8fea)) (q (w 0x44e47083670f0a 0x39c4a48269078d 0x139c10386e30226 0x39e05688e1000e) (w 0xd8c1d488090d15 0x238405680e700a6 0x4400384e7040e 0xc84029401181f6))))) (q (q (q (q (w 0x20a400340ad81f2 0x2b410f80e7840e 0x3ee0088007040e 0x44e41e83b50fe5) (w 0x15a208ac1b303c9 0x1124119813585c6 0x44c37189030c16 0x1c00880fb01be)) (q (w 0x4d430a4153840e 0x4d600886e301be 0x77a0b0c209000d 0x58400384d90812) (w 0x54c371861505c6 0x44e089801101be 0x54e37686e30465 0x1bd43e086050055))) (q (q (w 0x1bc427484e30d92 0x2c3bb87811056 0xdc08e86670f8a 0x190c1458291046a) (w 0xc1c28886e50dce 0x79c062832501ce 0x81c0038117045e 0x4418d81530446)) (q (w 0x44c02980fb01f2 0x252089c1130de6 0x53c03480670026 0x3c0158175029a) (w 0xda42cb858b083e 0xecc16285e10bc6 0x241406a8666801f 0x125428784e90d92)))) (q (q (q (w 0xb141d9800f08ee 0x9ec06284210dea 0x93445883ad0c86 0x1444029813f064a) (w 0x97c1838007040e 0x1b9437086890432 0xb0c07386e70c42 0x3ec00881130dda)) (q (w 0x11ac204807c801f 0x81c1528449023e 0x3c13780e7000e 0x5c408986ef01ce) (w 0x3cc07c400f8826 0x1c209800f0027 0x44c10c80e701f6 0xc6c029400f8dda))) (q (q (w 0x9ac006815301f2 0x86407d8011000e 0x21c411400d8226 0x8d42aa83db003a) (w 0xae183851103ea 0x8d41ea84590831 0x165411c85bd06d2 0x1a40758173006e)) (q (w 0xb141d9802b0cce 0x9ec06284210dea 0x93445883ad0c86 0x144402986f3064a) (w 0x97c1838007040e 0x39c37386e50432 0x4408982c30dde 0x1bc4007800b01f6)))))) (q (q (q (q (q (w 0x77a015c6ed001a 0x81c08f8193032e 0x3c00580e7000e 0xac376800d0de2) (w 0x3c152826e801f 0x3408980e70056 0x1bb400680130dda 0x86407380fb000e)) (q (w 0xabc08b400f8226 0x182c224826e8027 0x14c06f8135044a 0x39c0088007107a) (w 0xae00781130432 0x8c4116800d04dd 0x362006c11301ce 0x13941df82890032))) (q (q (w 0x3c089821909c6 0x244457400f800e 0x8d437382c507b6 0x1bd4364800f0f42) (w 0x39c00883070a22 0x34089821904be 0x1c27486e509c6 0x3e06f802b040e)) (q (w 0x4e00680130055 0x66003836f02a5 0x4c00c800f1055 0x3607d802b001a) (w 0x14a007c20706b2 0x4e00682b30562 0xc6c0a9836f001d 0x3e40098007015a)))) (q (q (q (w 0x18fc26b401980a6 0x2384282836f0ff6 0x3e402980190752 0x4dc00384e709ca) (w 0x6610380130262 0x112c2d985ff023d 0x4c427382070026 0x3441e81a9000e)) (q (w 0x58c2d9402b8032 0x11bc30581a3033a 0x3441e81a90056 0x4c00780190026) (w 0x20f41fe8514801b 0x1fec235810511da 0x3428482e10586 0x6406f8011043e))) (q (q (w 0x4c09884e7026e 0x49a003c007040e 0x6f2006c973003e 0x177c0cf400f861e) (w 0x14e40da401188f2 0x6618781388027 0xa4414982530585 0xdcc1b88050803f)) (q (w 0xae1d6874f0e1a 0x76201bc8bb000d 0x24c37440538766 0x43c12d840c80cf) (w 0x248203ec27f09b2 0x247403b40938f3a 0x461d98010812b 0xa52056c02f00ed))))) (q (q (q (q (w 0x19c206cc219042e 0x46206fc0ef00ce 0xe9c15e40e7898a 0x1c0d740eb8526) (w 0xb8c12e832a81df 0x3ce26f84d9028e 0x38a07cc0b700ed 0x1edc0af40e3832a)) (q (w 0x65409081810bae 0x1a9c39b40fb8a32 0x1e9c1c8838d0cfe 0x1c9c35981430b5a) (w 0x13406280e50cb6 0x7cc36e858d06aa 0x13610287730cc2 0xf3c11887c710f5))) (q (q (w 0xcbc28c81330536 0x80446184bf1106 0x1aa406286b503fa 0x804054888300be) (w 0x2c06286b503fa 0x634186868e80bf 0xb430785d6820b 0xb628c81950242)) (q (w 0xf2c3ea80cb0209 0x1aa444183550266 0x13402f81fd005a 0x7cc00582050cc2) (w 0x131c38c404d8402 0x7cc07d82e680bf 0x17c02740cb8402 0x19405b867112b6)))) (q (q (q (w 0xb344ad404f818a 0x4163d5869481f7 0x61c14781490229 0x41407c41138252) (w 0x1fb439580910226 0x19c403280fb0a96 0x7cc36780c5016e 0x14e40f840b7871a)) (q (w 0x1cf43a284bf0456 0x21340e4881704ce 0x8343a387410312 0x1cec0b881ff0152) (w 0x38c45580cb0862 0x1e7a054c2010e02 0x38c45580a9016e 0xb2a054c2010e02))) (q (q (w 0x75c02680b7871a 0x8040fe86b502e2 0xb405b40cb8152 0x5c40f98205009a) (w 0xb60fe80a90402 0x74c05d80e500ed 0x654090885f12ae 0xb6065802d03ae)) (q (w 0x219c22a404d815a 0xc4254832b044e 0x74c0a084df09b2 0x4cc016802f009a) (w 0x5a2026c4c9088e 0x1b3c31486710072 0x284398805b0e7e 0x136446a8031090a)))))))) (q (q (q (q (q (q (w 0x74c0d9811b0282 0x7cc016800b03a2 0x1b3c027873c8153 0x1dc054404f80b6) (w 0x4cc1fa802f009a 0xb406984c9088e 0x284202804e809b 0x48c0f081d301e6)) (q (w 0x2c069804d000a 0x4cc016802f03e6 0x13610584c9088e 0x1cc4027c1f90e7d) (w 0x89c39e8455098e 0xcac367871900c2 0x12a402181b3090a 0x1b405081cf09b2))) (q (q (w 0x8343f2813d028a 0x7cc005804d017a 0x111c099802d005e 0x1c62026c2050992) (w 0x186166805b80d2 0x10a026c2010099 0x1b3a034c6711072 0x232027c043009e)) (q (w 0xe4401480c511de 0x6ba014c02d005e 0x1842a882050cc2 0x1934014838d0e56) (w 0xe4403486cf005e 0x7cc016800b009a 0x1982014c04d102a 0x1340148043040a)))) (q (q (q (w 0x1caa014c02d0016 0x7f4014402f808a 0x11609583fe8053 0x6ec255824112a5) (w 0xf607a803c809b 0xb6415802d0a35 0x7dc101829d0902 0x1ff421b8121038e)) (q (w 0x9426481d303a2 0x1a63cd859a80c3 0x13b41e0804d0402 0x1c401688650fe2) (w 0x141c14f404d804a 0x1c402682fb0f92 0x1e82016c02d004a 0x60c10c821d0aaa))) (q (q (w 0x12d401288650a56 0x1f240be817f04fe 0xbec012801b0256 0x5fc2598450809b) (w 0x219402682fb0f92 0x12ac228404d804a 0x8f40e787c902fe 0xb40ca8191009a)) (q (w 0x9443284c900c2 0x13600d8108805b 0x18614a82770525 0x3aa026c0d90099) (w 0x9426d84d907c2 0x13602687d080db 0x13203bc01b027a 0xba026c01b024a))))) (q (q (q (q (w 0x13b436787410eea 0x3a406980ed09d6 0x99c0a085070062 0x834062804d121e) (w 0x2c021802500ee 0x1332017c51b0396 0xc608781c900da 0xf7c04980e70e31)) (q (w 0x119400984db09b2 0xf841498297049a 0x4ec0c484db07d6 0x94432820d0392) (w 0x4e07480d90086 0xac4107801f087d 0xc4009874101ea 0x2194017810f025e))) (q (q (w 0x6c0058043004a 0x17c10a40138396 0x1d043ba873f029a 0x3b4005873d0d9e) (w 0x141c106827f09d6 0x2c02188f104ce 0x12a017c01b0236 0x6c09284cd016a)) (q (w 0x99c0e4802e8063 0x3d434a402f8062 0x4dc08540318086 0x2c018820d00aa) (w 0x4c28d802f0036 0x5ac3e8404b804a 0xc4026c8ef041a 0x146c009802f0096)))) (q (q (q (w 0x4e00580250036 0x83417d816b0479 0x3a40e784c911de 0x743d0402f804a) (w 0x25418d80050f7e 0x94432810309b6 0x19c2002c0e10a36 0x1cfc0a680b101a6)) (q (w 0x1b3c31487410eea 0x31417d87f1000a 0xbc0e780650086 0x7b2002c00b0026) (w 0x83426682fb028a 0x4c0e7802f000a 0x5ac0fb4005804a 0x3b4106813d0027))) (q (q (w 0x7440e981c50992 0x1332017c005004a 0x212a018c20d027a 0x12e07a82b10b52) (w 0x140e980d30061 0x15406e82ea80ab 0x7140094055800a 0x3a4264820d11de)) (q (w 0x9400281d10027 0x39402d864c80db 0x1dd4062803902f2 0x19c403680310c52) (w 0x46c017874100aa 0x2c021800503a6 0x7fc0264005805a 0x4ec1f0804a805b)))))) (q (q (q (w 0x10fc02680810642 0x219401e80f5041a 0xbe0e781d10036 0xbc05080db0059) (w 0x140e781d10036 0xb442918830805b 0x23bc017c1ff0406 0xc641d805101ea)) (q (w 0x1401880130059 0x1407680a08027 0x1a2c015402d840a 0x1a2c05c402b8e1a) (w 0xc6c015851f0e2a 0x814050802d017a 0x142015c111000a 0xae002802b040a))) (q (q (w 0xb60ff820305a1 0xac002802f00a1 0x2840768036805f 0xac0028089005a) (w 0x4b410187d0805b 0x7fc300815b059e 0x7fc0ad40318056 0x3f201bc6010256)) (w 0x180401b824f0006 0x219401580310406 0x203c2eb4003805e 0xc60b887151032))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616528745694349412614150),(1,1139542662019817658),(2,1080985969313136768),(3,1572993),(5,1425454),(6,41377110008946353102589952448674455694),(7,38689980096166527024496665),(8,38689980181750314919845938),(9,1080985969313136785),(12,106390194929467234999074841),(15,8412715218239430983822),(18,136354341593216),(20,15034212545),(21,1080985969313136809),(22,1080985969313136752),(23,1117024663882965178),(24,1135013221050474620),(25,15571148935),(26,132506721984685),(29,4564091869070516954134489620291728),(31,999887088877969543),(33,106111462809647),(34,133606166454447),(37,68917073752776113984643217),(39,579423645352737340245814951983),(41,38689980181750314919845970),(43,7711639835105849180297),(47,123153289109600),(48,122059549622414),(51,1008911879848075295),(52,70730573000521916825854124),(55,999886538719502471),(56,15503589551),(61,5111788738866246262220593204781250),(62,623997044435203780252201066682),(65,10738720903),(66,76473782548158868056572047),(69,12765628834200420605963),(71,1026919682966642856),(75,1008928924963438639),(80,138554573062273),(81,9298244509318174605513),(83,111225898316026437949849648),(85,38689980177234069834883098),(87,1035937327380496551),(89,1288046537603203086),(97,999886538786652295),(107,8892389110399601385596),(111,1008911880251703329),(119,28724166774),(120,916111296626093113730287722546),(123,2089335797133173826439968242941962),(127,9187568546273970995368),(128,873794545783136407),(129,138005152481459),(131,16175112400),(151,1035923583082487942),(155,14899871939),(156,12987084341976047943712),(159,1080969473349263407),(161,12987084341976316444704),(168,34155991763778151360233489),(171,12987084341976316444752),(172,1058448728514478215),(174,9224425981983864504474),(178,11879653526),(186,1558295504352788506),(187,4722897925219941531662),(189,136903694655654),(195,96218677297287),(197,10671546392),(199,27717009526),(204,28992077942),(207,28186771574),(210,27918336118),(215,28723642486),(218,28455207030),(219,38689980141187128122269722),(220,316948316947814207631476908057),(222,4722897960957895114784),(223,133053390684339),(225,4722884455657577693222),(236,4722897971405067665490),(237,227057742012503),(241,129207314727054),(244,138004951105702),(247,4722897960958163550240),(251,810746350761476216),(253,68175828082715),(264,73144734971140722647449642),(266,4722897934017108459558),(272,34760011924706101771681818),(276,864774693553692689),(283,126458938482893),(285,5091501378409574595391632447316161),(293,1630343),(296,75566534722570091492491406),(299,122059750490247),(300,132506722246832),(307,1121530463741853863),(311,128657491853515),(312,1121529364297031849),(313,869289297358151814),(320,8892326058356624605360),(321,136905507012789),(336,4929100956766594824765854548615199),(339,9298280541963685331113),(349,96768768532615),(359,8929260061856380600488),(361,16242155731),(365,1126033512673779925),(389,1026919682631073959),(412,127003861852295),(436,3481963),(443,1053944579131490446),(475,11342651527),(478,16242229475),(479,16242262243),(480,15705358563),(518,1080992019110232232),(538,1053944579131293831),(594,626472924218563573681246240962),(598,8634076145474074149062),(603,127007552954503),(614,8855306445777454497936),(633,15772401851),(670,3547451),(674,16242229367),(675,136905372786861),(680,3514655),(687,1008911880251637793),(692,136905574195431),(696,87971601760391),(709,3514715),(717,8412526042313250930856),(732,97867676196999),(733,16309272795),(734,3481959),(736,1094503917571063974),(740,2974049),(746,96218677321870),(749,1062978720112394410),(751,3449203),(757,136355079839911),(768,16980533470),(778,1085492868750647490),(781,15503999111),(816,138555109933185),(838,1589382),(852,1135006073687965820),(866,1080992019110232231),(899,13577366650333239574576),(959,1925339),(978,1026937277300359313),(979,3547423),(981,11745304711),(990,16175112368),(991,1171591),(994,114362766712991),(999,995401079087431770),(1000,810742502202335366),(1004,132506252411040),(1010,132504104542368),(1016,16309379294),(1017,1572998),(1023,111063963394207),(1035,1040456871201611951),(1037,1433759),(1041,96217939001494),(1042,16241918071),(1045,2048225),(1048,1116991675178483832),(1055,4929190102657770195420293478498458),(1062,1482918),(1066,1135012665723953243),(1071,106114617516174),(1074,2040037),(1078,1040453573673074823),(1088,3416435),(1098,16308985991),(1102,12886204559),(1104,999913479774462087),(1128,4612217496515839148106),(1131,13356005721448725102666),(1151,10551929440373620023313),(1158,11141324935),(1159,126455783997608),(1161,15503401095),(1164,1040453573673099399),(1193,136905506881717),(1209,9187564044322335940742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xa0c0e7825b0d89 0x99a01bc1bb12a6 0x71c03e403d8392 0xdc01e81cf02f6) (w 0x205c03840318062 0x1332018c8650062 0xc050803101da 0xac017802d0a3e)) (q (w 0x7da001c0050026 0x13240e7884d0402 0x4e0768660800b 0x2134418851d0d51) (w 0x1f641d682810342 0x198415781370026 0x13a002c003000a 0x121c11d873d00be))) (q (q (w 0x6cc02181bf0fe2 0x146c08184db0ad2 0x140e7884d004a 0x15a448740058006) (w 0x1f42009c1c50392 0x744487801b0a8e 0x13b4152800c8057 0x3fc23787bf0fe2)) (q (w 0xd42a3816f12e6 0x132428d802b03ee 0x340d0830a801b 0x9ca006c01310ca) (w 0x1f641d6801f002e 0x3b40d082af020e 0x4e00680250cc2 0x1ec025803b0759)))) (q (q (q (w 0x108c09784ad0146 0xa4c145801704f6 0x4c12c846f0bd6 0x19841578137020e) (w 0x146c002800d004a 0x2282002c0030016 0x92006c12f015e 0x1fc415340138cc2)) (q (w 0x1f94076801304e2 0x8140018005034e 0x7f4100859a800b 0x1982009c19b0f7a) (w 0xef40f48025010a 0x217c03487f104e2 0x4c087810d0242 0x3b40cd80710f7a))) (q (q (w 0xc002819b041a 0xc1c480288007 0x62c2b8400383e6 0x314310855f019a) (w 0x225400187f2800b 0x1bd407886e68027 0x151437886ef0dca 0x7e0cf85df002f)) (q (w 0x1bc437780110de9 0xa40034011800e 0xa603c8066804b 0x30a012c025012d) (w 0x11cc108402b8722 0xbe26280aa805b 0xa82018c0c90371 0x643214035800e))))) (q (q (q (q (w 0xde42a86e68033 0xd3201dc0d1007d 0xdda01ec34b05a6 0x6e00d801d03c6) (w 0x26c37181011045 0x27c00d87f2807f 0xe4401f80bf0182 0x143f9401b8092)) (q (w 0x1eac34640058dd2 0x176c0b681b0807f 0x6c2021c0490baa 0x164021815502ca) (w 0xc02483910182 0x1bbc05386f68087 0x942024c0070de6 0xe24012404b89e2))) (q (q (w 0x12e02586e6809b 0xde27684e3006d 0x12dc48980570041 0xc44e80750106) (w 0x2a027c243025a 0x11c28d882b004a 0xc0ea8021090e 0x146121812d07d2)) (q (w 0xc3c15d818902a1 0xe2401286e90016 0xcc1fe86f307d6 0x130437b89130c86) (w 0x15600184c70dde 0xa5403085bb04dd 0x31c028801500aa 0x17044898643004e)))) (q (q (q (w 0x10142018243025a 0x1bdc26386ef0066 0x5600186210982 0x107c18785c90271) (w 0x97c0a686e901be 0xddc00582970562 0x4c48c82950d92 0x1041f483b1000e)) (q (w 0x170437883390c86 0x9e0018243025a 0x94005804506ed 0x5402080270712) (w 0x100c202804f0cce 0x4b412180330b82 0x209426386f70dde 0xc3f986e50982))) (q (q (w 0xfc0188642802b 0x199c37486e70016 0xe441c4838d004a 0x9600186e3000e) (w 0xc3c09c81db0b45 0x1c039864301be 0xc600186e9014a 0x3e0038029001d)) (q (w 0x10c422e84a50091 0x235c20c83d70df2 0x1bbc01083b30236 0x3c32183390046) (w 0x6d42e685bd06d2 0x1c20981db04de 0x1ba412f86e30dda 0x10400186f30062)))))) (q (q (q (q (q (w 0x162c0fd81748043 0x1b9c16288d1035e 0x1c01086f104da 0xc37a86e904be) (w 0xa5c15982ad0562 0x10403082950526 0x92c00187f3004a 0xc37287f3002a)) (q (w 0x8401d86668043 0x1b943f98015004a 0x8dc41f40218006 0xac33380350dce) (w 0xf0400581b7010e 0x1bb4003841306ee 0xc00986c90dc6 0x1bc2014c1d50366))) (q (q (w 0x7401480318fe2 0xac44368293047e 0x1b9401280410dd2 0x48c00640298006) (w 0xac443680290252 0x1b9401280410dd2 0x243432140298006 0x21c0d981b68067)) (q (w 0xd603a802b03aa 0x20c03780c50031 0x137200cc003000e 0xc1c18686f70952) (w 0xb6c03f403b8006 0x55c062803700c6 0xedc206803b0272 0xf0432180730046)))) (q (q (q (w 0x643338027001e 0x1c209818f0b46 0xab414b8393004a 0xacc37186ed0f4a) (w 0x1fcc01280310006 0xa401282570006 0x1fcc02086e5002a 0x132007c0210006)) (q (w 0x4fc38340198006 0xdc0f740218de6 0x8415786e9000a 0x1734300851b0df2) (w 0x640018007031e 0x12d41674021852e 0x190c37b83b709b6 0x6f4183830f061a))) (q (q (w 0xabc30a86e9000a 0xc37186ed000e 0x11c21a4023852e 0xc0038034804b) (w 0x1cc1148176804f 0x74c001800700ca 0x1b2401386670072 0x8a013c0030de2)) (q (w 0x854006813f0042 0x9c08d812d0246 0x1c0b8814d0032 0xc37886c90c42) (w 0x34012800a801b 0xaa006c0030fe6 0x244333802180ea 0x16e2011c003010e))))) (q (q (q (q (w 0x23fc0f286430366 0x52400187a70a7a 0x206c33380258332 0x1c13686e70046) (w 0x4a40c386c90c42 0x9e00680030fe6 0x15bc2a888ff0065 0x1b2431081b303ca)) (q (w 0x1fcc09481870292 0xd5406b40298006 0x1c012402b869e 0x4a40c386c90c42) (w 0x1bd2012c0030fe6 0x1fc4187802b0442 0x65c32186e9011e 0x90c02180cf01aa))) (q (q (w 0x20c3ff87c5046a 0x61c376839100ea 0x1fcc0238129030a 0x199a015c0030dce) (w 0x34001802b004a 0xa40ea4025804e 0x6c0f18667003a 0x1fcc0238129004a)) (q (w 0x12a00dc00d0006 0x1b8c37680870046 0x1fcc023801b0006 0x6e00680030d92) (w 0xa52012c0190fe1 0xb140ba825f0496 0x6bc2c580250dea 0x1b9c0118019000e)))) (q (q (q (w 0x1efc00580030d92 0x1fcc006801b0efe 0x64279400d8006 0x54007800d0016) (w 0x56200dc0030dca 0x343f9801b008e 0xc3728015001e 0x3dc24e87ce8037)) (q (w 0xbe417781c30286 0x168c37086eb02ee 0xd3c164800703b6 0x8c1b280048047) (w 0xe419780030cce 0x53c1a480210cce 0x4401682bf0296 0xf40d9825f08fa))) (q (q (w 0x188427a809d02ba 0xecc00381a51102 0x1fcc1df861b0dde 0x2c00c80130dea) (w 0x1b9400a800f001a 0x16001801b0de2 0x199c008c0990041 0x2ca00cc0030072)) (q (w 0x22c000805d00d6 0x70400c80110cce 0x5c37382c503b2 0x186c37783b3000a) (w 0x6942a8858b1102 0x4c37a83bf01de 0x1a2437080070016 0x77431087f30012))))))) (q (q (q (w 0x1b9400a800f001a 0x16001801b0de2 0x13ec37c84e90a1d 0x174218802f069e) (w 0x98c1b480010836 0x186c377802d036a 0x1c37a83bf08ea 0x2437286890dc2)) (q (w 0xc37386f103ba 0x52400981c1092a 0x7a000c129030e 0x400983bf0c36) (w 0x1bba000c003000e 0x1bd41df861b00a6 0x400186f1000e 0x1b9c44a86f5058a))) (q (w 0x732000c0030dca 0xf414a81eb003a 0x186c377802d04be 0x13d400986f5077e) (w 0x61c0a48001071a 0x1bc400280470252 0x54007800d0036 0xc00386e50fe6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h55 h61 h69 h73 h78 h91 h92 h94 h95 h103 h107 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u94 (R u78 Z1540 78) 94),Z2680,Z3875⟩,⟨(R Z614 u92 92),(R u98 Z1948 98),Z2945,Z3980⟩,⟨(R u82 (R u65 Z862 65) 82),Z2193,(R (R Z3200 u30 30) u61 61),Z4086⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2394 63),Z3642,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R u98 Z1730 98),Z2732,(R Z3903 u32 32)⟩,⟨(R u94 (R u78 Z703 78) 94),Z2031,Z2978,Z4010⟩,⟨(R u91 Z948 91),Z2266,(R u63 Z3267 63),(R Z4119 u107 107)⟩,⟨Z1223,Z2459,Z3756,Z1223⟩⟩,⟨⟨(R u103 Z333 103),Z1782,Z2783,Z3924⟩,⟨(R Z775 u95 95),Z2065,(R u63 Z3024 63),Z4030⟩,⟨(R u82 Z1000 82),Z2320,Z3380,Z4137⟩,⟨(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3799,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z426 1),Z1860,(R Z2881 u55 55),Z3962⟩,⟨Z813,(R u98 Z2154 98),(R (R Z3123 u92 92) u128 128),(R Z4065 u32 32)⟩,⟨Z1076,Z2357,Z3538,Z4158⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z2630,Z3839,(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z88,(R u94 (R u78 Z1546 78) 94),Z2691,Z3880⟩,⟨Z630,(R u103 Z1997 103),Z2958,(R Z3987 u32 32)⟩,⟨(R u82 Z902 82),Z2224,Z3211,Z4093⟩,⟨Z1182,(R u127 (R u103 Z2416 103) 127),Z3670,Z1182⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1736 98),(R Z2748 u119 119),Z3909⟩,⟨Z726,(R u103 Z2042 103),Z2994,Z4016⟩,⟨(R u91 Z960 91),(R Z2270 u107 107),Z3317,(R Z4123 u107 107)⟩,⟨Z1227,(R Z2482 u128 128),Z3762,Z1227⟩⟩,⟨⟨(R u103 Z346 103),(R u34 Z1800 34),Z2793,(R Z3929 u107 107)⟩,⟨Z784,Z2080,Z3071,(R Z4050 u32 32)⟩,⟨Z1023,Z2325,Z3460,Z4142⟩,⟨(R u94 (R u82 Z1332 82) 94),(R u98 (R u82 Z2577 82) 98),Z3808,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z519,(R u103 Z1880 103),Z2904,Z3967⟩,⟨(R u78 Z817 78),Z2171,(R u127 Z3154 127),(R Z4070 u32 32)⟩,⟨(R u82 Z1109 82),Z2363,Z3582,Z4162⟩,⟨(R u94 Z1480 94),(R (R Z2646 u119 119) u123 123),Z3848,(R u94 Z1480 94)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 (R u1 Z1666 1) 34),Z2699,Z3884⟩,⟨Z634,(R (R u103 Z2008 103) u119 119),(R Z2962 u123 123),Z3998⟩,⟨(R u82 Z909 82),Z2231,(R u63 Z3233 63),Z4098⟩,⟨Z1210,(R u127 (R u103 Z2428 103) 127),Z3718,Z1210⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1742 98),Z2753,Z3914⟩,⟨(R Z749 u31 31),(R u103 Z2046 103),Z3003,Z4021⟩,⟨Z970,Z2283,Z3325,Z4128⟩,⟨Z1234,Z2488,Z3767,Z1234⟩⟩,⟨⟨Z385,(R u98 Z1826 98),Z2802,Z3933⟩,⟨(R u78 Z805 78),(R (R Z2112 u73 73) u107 107),Z3094,Z4057⟩,⟨Z1043,Z2330,Z3465,Z4148⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2594,Z3828,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u91 Z544 91),Z1905,(R (R Z2910 u119 119) u128 128),Z3972⟩,⟨Z821,Z2175,(R u127 Z3164 127),(R Z4074 u32 32)⟩,⟨Z1129,(R u78 Z2370 78),Z3596,Z4166⟩,⟨(R u94 Z1528 94),Z2655,Z3860,(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2721 u55 55) u61 61),Z3897⟩,⟨(R u78 Z647 78),Z2025,Z2968,Z4004⟩,⟨(R u82 (R Z916 u66 66) 82),Z2242,(R u127 Z3255 127),(R Z4115 u107 107)⟩,⟨Z1216,Z2450,Z3724,Z1216⟩⟩,⟨⟨Z308,Z1766,Z2767,Z3919⟩,⟨Z761,Z2054,Z3016,Z4026⟩,⟨(R u18 Z983 18),(R Z2300 u61 61),Z3335,Z4132⟩,⟨(R u91 Z1262 91),Z2525,Z3786,(R u91 Z1262 91)⟩⟩,⟨⟨Z399,(R u98 Z1837 98),Z2870,Z3937⟩,⟨Z809,(R u34 Z2134 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4061⟩,⟨Z1064,Z2337,Z3495,Z4154⟩,⟨Z1414,(R Z2619 u55 55),Z3832,Z1414⟩⟩,⟨⟨Z565,(R u98 Z1936 98),(R Z2934 u61 61),Z3976⟩,⟨(R u18 (R u1 Z836 1) 18),Z2185,Z3177,(R Z4078 u32 32)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2382,Z3633,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u94 (R u78 Z1534 78) 94),Z2671,Z3866,(R u94 (R u78 Z1534 78) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u94 Z1541 94),Z2681,Z3876⟩,⟨(R Z616 u92 92),(R u103 Z1986 103),Z2946,Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),Z2195,(R (R Z3201 u30 30) u61 61),Z4088⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2398 63),Z3644,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z172,(R u98 Z1731 98),Z2734,Z3905⟩,⟨(R u94 (R u78 Z716 78) 94),(R u103 Z2039 103),Z2990,Z4011⟩,⟨(R u91 Z951 91),Z2267,(R u63 Z3269 63),(R Z4120 u107 107)⟩,⟨Z1224,Z2460,Z3758,Z1224⟩⟩,⟨⟨(R u103 Z335 103),(R u103 Z1791 103),Z2787,(R Z3925 u32 32)⟩,⟨(R Z776 u95 95),Z2067,(R u63 Z3029 63),Z4031⟩,⟨(R u82 Z1008 82),Z2322,Z3392,Z4138⟩,⟨(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3801,(R u18 Z1303 18)⟩⟩,⟨⟨(R u78 Z498 78),Z1872,(R Z2883 u55 55),Z3963⟩,⟨(R u78 Z814 78),(R u98 Z2157 98),(R u127 Z3151 127),(R Z4066 u32 32)⟩,⟨(R u18 Z1077 18),Z2358,Z3540,Z4159⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3840,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u94 Z1646 94),Z2693,Z3881⟩,⟨Z631,(R (R u103 Z2005 103) u119 119),(R Z2959 u123 123),(R Z3988 u32 32)⟩,⟨(R u82 Z903 82),Z2228,Z3220,Z4094⟩,⟨Z1186,(R u127 Z2418 127),Z3697,Z1186⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1737 98),(R Z2749 u119 119),Z3911⟩,⟨Z729,(R u103 Z2043 103),Z2995,Z4018⟩,⟨(R u91 Z961 91),(R Z2271 u107 107),Z3318,Z4124⟩,⟨Z1228,(R Z2484 u128 128),Z3763,Z1228⟩⟩,⟨⟨(R Z347 u69 69),(R u34 Z1802 34),Z2794,Z3930⟩,⟨Z786,Z2088,Z3074,Z4052⟩,⟨Z1027,Z2326,Z3462,Z4143⟩,⟨(R u91 Z1381 91),(R u98 (R u82 Z2583 82) 98),Z3823,(R u91 Z1381 91)⟩⟩,⟨⟨Z525,(R u103 Z1881 103),(R (R Z2906 u119 119) u128 128),Z3968⟩,⟨(R u78 Z818 78),Z2172,(R u127 Z3161 127),(R Z4071 u32 32)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2367,Z3589,Z4163⟩,⟨Z1490,Z2647,Z3854,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 (R u1 Z1668 1) 34),Z2700,Z3885⟩,⟨Z638,(R (R u103 Z2009 103) u119 119),(R Z2964 u123 123),Z3999⟩,⟨(R u82 Z910 82),Z2233,(R u63 Z3235 63),Z4100⟩,⟨Z1212,Z2435,Z3719,Z1212⟩⟩,⟨⟨(R (R Z272 u2 2) u14 14),(R u98 (R Z1745 u66 66) 98),Z2755,Z3915⟩,⟨(R Z750 u31 31),(R u103 Z2047 103),Z3004,(R Z4023 u107 107)⟩,⟨(R u18 Z972 18),Z2294,Z3327,Z4129⟩,⟨Z1235,Z2499,Z3773,Z1235⟩⟩,⟨⟨Z387,(R u98 Z1827 98),Z2804,Z3934⟩,⟨(R u78 Z806 78),(R (R Z2114 u73 73) u107 107),Z3096,Z4058⟩,⟨Z1044,Z2331,Z3467,Z4150⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2597,Z3829,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u91 Z546 91),(R u34 Z1906 34),Z2912,Z3973⟩,⟨Z822,Z2179,(R u127 Z3165 127),(R Z4075 u32 32)⟩,⟨Z1130,(R u78 Z2371 78),Z3613,Z4167⟩,⟨(R u94 (R u78 Z1529 78) 94),Z2664,Z3861,(R u94 (R u78 Z1529 78) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2722 u55 55) u61 61),Z3899⟩,⟨(R u78 Z648 78),Z2028,Z2969,Z4006⟩,⟨Z917,Z2261,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R Z4116 u107 107)⟩,⟨Z1217,Z2454,Z3733,Z1217⟩⟩,⟨⟨Z314,(R Z1769 u39 39),Z2768,Z3920⟩,⟨Z768,Z2055,Z3017,Z4027⟩,⟨(R u18 Z985 18),(R Z2302 u61 61),Z3337,Z4134⟩,⟨(R u91 Z1265 91),Z2537,Z3787,(R u91 Z1265 91)⟩⟩,⟨⟨Z400,(R u98 Z1839 98),Z2871,Z3938⟩,⟨Z810,(R u98 Z2145 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4062⟩,⟨(R Z1070 u69 69),Z2341,Z3496,Z4155⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z2620 u55 55),Z3833,(R (R Z1415 u27 27) u32 32)⟩⟩,⟨⟨Z598,(R u98 Z1937 98),(R Z2935 u61 61),Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),Z2186,Z3194,(R Z4082 u107 107)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2385 63),Z3637,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u94 (R u78 Z1536 78) 94),Z2673,Z3868,(R u94 (R u78 Z1536 78) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u94 (R u78 Z1542 78) 94),Z2682,Z3877⟩,⟨(R Z617 u92 92),(R u103 Z1988 103),Z2947,Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),Z2196,Z3209,Z4090⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2401 63),Z3651,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1732 98),Z2743,(R Z3907 u107 107)⟩,⟨Z724,(R u103 Z2040 103),Z2991,Z4012⟩,⟨(R u91 Z952 91),Z2268,(R u63 Z3270 63),(R Z4121 u107 107)⟩,⟨Z1225,Z2476,Z3759,Z1225⟩⟩,⟨⟨(R u103 Z344 103),(R Z1796 u107 107),Z2788,Z3926⟩,⟨Z777,Z2076,(R u63 Z3030 63),Z4032⟩,⟨(R u82 Z1009 82),Z2323,Z3445,Z4139⟩,⟨(R u94 (R u82 Z1319 82) 94),(R u34 (R u18 Z2560 18) 34),Z3803,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z512,(R Z1874 u39 39),(R Z2884 u55 55),Z3965⟩,⟨(R u78 Z815 78),(R u98 Z2160 98),(R u127 Z3152 127),(R (R Z4068 u32 32) u107 107)⟩,⟨(R u82 Z1103 82),(R u78 Z2359 78),Z3543,Z4160⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3841,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2696,Z3882⟩,⟨Z632,(R u103 Z2006 103),(R Z2960 u123 123),Z3992⟩,⟨(R u82 Z906 82),Z2229,(R u94 Z3221 94),Z4096⟩,⟨Z1192,(R u127 (R u103 Z2422 103) 127),Z3706,Z1192⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1739 98),(R Z2750 u119 119),Z3912⟩,⟨(R Z747 u31 31),(R u103 Z2044 103),Z2997,(R Z4019 u32 32)⟩,⟨(R u91 Z963 91),(R Z2273 u107 107),Z3321,Z4126⟩,⟨Z1229,(R Z2485 u128 128),Z3764,Z1229⟩⟩,⟨⟨Z363,(R u34 Z1811 34),Z2795,Z3931⟩,⟨Z795,Z2089,Z3086,(R Z4054 u107 107)⟩,⟨Z1038,Z2328,Z3463,Z4144⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R u98 (R u82 Z2586 82) 98),Z3826,(R (R (R u91 Z1388 91) u92 92) u95 95)⟩⟩,⟨⟨Z530,(R u103 Z1892 103),(R (R Z2907 u119 119) u128 128),(R Z3970 u107 107)⟩,⟨(R u78 Z819 78),Z2173,(R u127 Z3162 127),(R Z4072 u32 32)⟩,⟨(R u82 Z1115 82),(R u78 Z2368 78),Z3591,Z4164⟩,⟨(R Z1499 u95 95),Z2652,Z3858,(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1669 1) 34),Z2706,Z3886⟩,⟨(R Z639 u14 14),(R (R u103 Z2010 103) u119 119),Z2965,Z4000⟩,⟨(R u82 Z912 82),Z2236,(R u63 Z3242 63),Z4102⟩,⟨Z1213,Z2446,Z3721,Z1213⟩⟩,⟨⟨(R u78 Z287 78),Z1746,Z2757,Z3916⟩,⟨Z755,Z2051,Z3007,Z4024⟩,⟨(R u18 Z974 18),(R Z2297 u61 61),Z3328,Z4130⟩,⟨Z1242,Z2512,Z3774,Z1242⟩⟩,⟨⟨Z389,(R u98 Z1828 98),Z2805,Z3935⟩,⟨(R u78 Z807 78),Z2117,Z3111,Z4059⟩,⟨Z1053,Z2332,Z3488,Z4152⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2615 u55 55),Z3830,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u91 Z555 91),(R u34 Z1911 34),Z2921,Z3974⟩,⟨Z823,Z2180,(R u127 Z3166 127),(R Z4076 u32 32)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u78 Z2374 78),Z3620,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u94 Z1530 94),Z2665,Z3862,(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨(R u78 Z654 78),Z2029,Z2972,Z4007⟩,⟨Z924,Z2262,(R u63 Z3265 63),(R Z4117 u107 107)⟩,⟨Z1218,Z2456,Z3735,Z1218⟩⟩,⟨⟨Z317,(R u103 Z1778 103),Z2781,Z3921⟩,⟨(R Z773 u95 95),Z2063,(R u63 Z3019 63),Z4028⟩,⟨(R u82 Z997 82),Z2310,Z3339,Z4135⟩,⟨(R u91 Z1274 91),Z2538,Z3789,(R u91 Z1274 91)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1840 98),Z2872,Z3939⟩,⟨Z811,(R u98 Z2148 98),(R (R Z3121 u92 92) u123 123),Z4063⟩,⟨(R Z1072 u69 69),Z2343,Z3524,Z4156⟩,⟨Z1447,Z2623,Z3835,Z1447⟩⟩,⟨⟨(R Z612 u92 92),(R u98 Z1942 98),(R Z2938 u61 61),Z3978⟩,⟨(R u18 (R u1 Z840 1) 18),Z2191,(R Z3198 u61 61),Z4084⟩,⟨Z1156,(R u63 Z2388 63),Z3639,Z1156⟩,⟨(R u94 (R u78 Z1538 78) 94),Z2678,Z3873,(R u94 (R u78 Z1538 78) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u94 (R u78 Z1545 78) 94),Z2690,Z3879⟩,⟨Z618,(R u103 Z1995 103),Z2956,Z3986⟩,⟨(R u18 (R Z900 u2 2) 18),Z2223,(R u94 Z3210 94),Z4092⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 Z2411 127),Z3661,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z193 u66 66),(R u98 Z1735 98),(R Z2747 u119 119),Z3908⟩,⟨Z725,(R u103 Z2041 103),Z2992,Z4014⟩,⟨Z953,Z2269,(R u63 Z3272 63),(R Z4122 u107 107)⟩,⟨Z1226,Z2479,Z3761,Z1226⟩⟩,⟨⟨(R u103 Z345 103),Z1799,Z2789,Z3927⟩,⟨Z782,Z2077,(R u63 Z3035 63),Z4033⟩,⟨(R Z1021 u92 92),Z2324,Z3449,Z4140⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z3806,(R u82 Z1323 82)⟩⟩,⟨⟨Z516,(R Z1875 u39 39),Z2898,(R Z3966 u32 32)⟩,⟨(R u78 Z816 78),(R u98 Z2163 98),(R u127 Z3153 127),(R Z4069 u32 32)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2361,Z3559,Z4161⟩,⟨(R u94 Z1478 94),(R (R Z2645 u119 119) u123 123),Z3847,(R u94 Z1478 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 (R u1 Z1663 1) 34),Z2697,Z3883⟩,⟨Z633,(R (R u103 Z2007 103) u119 119),(R Z2961 u123 123),(R Z3996 u107 107)⟩,⟨(R u82 Z907 82),Z2230,(R Z3224 u128 128),Z4097⟩,⟨Z1198,(R u127 Z2424 127),Z3716,Z1198⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1740 98),(R Z2752 u119 119),Z3913⟩,⟨(R Z748 u31 31),(R u103 Z2045 103),Z3001,Z4020⟩,⟨Z966,Z2276,Z3323,Z4127⟩,⟨Z1231,(R Z2486 u128 128),Z3765,Z1231⟩⟩,⟨⟨Z374,(R u34 Z1813 34),Z2800,Z3932⟩,⟨(R u78 Z804 78),Z2096,Z3092,Z4056⟩,⟨Z1039,Z2329,Z3464,Z4146⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3827,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z543,(R Z1903 u69 69),(R (R Z2909 u119 119) u128 128),Z3971⟩,⟨Z820,Z2174,(R u127 Z3163 127),(R Z4073 u32 32)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2369,Z3595,Z4165⟩,⟨(R u94 Z1527 94),Z2653,Z3859,(R u94 Z1527 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 (R u65 Z1689 65) 98),Z2707,Z3895⟩,⟨(R Z643 u14 14),Z2011,Z2966,Z4002⟩,⟨(R u82 Z914 82),Z2241,(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63),(R Z4114 u107 107)⟩,⟨Z1215,Z2448,Z3722,Z1215⟩⟩,⟨⟨Z300,Z1754,Z2762,Z3917⟩,⟨Z757,Z2052,Z3015,Z4025⟩,⟨(R u18 Z981 18),(R Z2299 u61 61),Z3333,Z4131⟩,⟨(R Z1256 u27 27),Z2513,Z3784,(R Z1256 u27 27)⟩⟩,⟨⟨Z397,(R u98 Z1836 98),Z2859,Z3936⟩,⟨Z808,(R u34 Z2122 34),(R (R Z3118 u123 123) u128 128),Z4060⟩,⟨Z1058,Z2335,Z3489,Z4153⟩,⟨Z1410,(R Z2616 u55 55),Z3831,Z1410⟩⟩,⟨⟨(R (R Z560 u73 73) u107 107),(R u98 Z1932 98),(R Z2933 u61 61),Z3975⟩,⟨(R u18 (R u1 Z833 1) 18),Z2181,Z3175,(R Z4077 u32 32)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u78 Z2375 78),Z3632,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u94 (R u78 Z1532 78) 94),Z2670,Z3863,(R u94 (R u78 Z1532 78) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z660,Z2030,Z2977,Z4008⟩,⟨Z936,Z2265,(R u63 Z3266 63),(R Z4118 u107 107)⟩,⟨Z1222,Z2458,Z3739,Z1222⟩⟩,⟨⟨Z331,(R u103 Z1779 103),Z2782,Z3922⟩,⟨(R Z774 u95 95),Z2064,(R u63 Z3023 63),Z4029⟩,⟨(R u82 Z999 82),Z2312,Z3341,Z4136⟩,⟨(R Z1286 u73 73),Z2539,Z3794,(R Z1286 u73 73)⟩⟩,⟨⟨(R u1 Z424 1),Z1852,(R Z2880 u55 55),Z3961⟩,⟨Z812,(R u98 Z2151 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4064⟩,⟨(R Z1074 u69 69),Z2356,Z3536,Z4157⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z2624,Z3837,(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z613,(R u98 Z1943 98),Z2943,Z3979⟩,⟨(R u82 (R u65 Z859 65) 82),Z2192,(R (R Z3199 u30 30) u61 61),Z4085⟩,⟨Z1161,(R u63 Z2392 63),Z3641,Z1161⟩,⟨(R u94 Z1539 94),Z2679,Z3874,(R u94 Z1539 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
