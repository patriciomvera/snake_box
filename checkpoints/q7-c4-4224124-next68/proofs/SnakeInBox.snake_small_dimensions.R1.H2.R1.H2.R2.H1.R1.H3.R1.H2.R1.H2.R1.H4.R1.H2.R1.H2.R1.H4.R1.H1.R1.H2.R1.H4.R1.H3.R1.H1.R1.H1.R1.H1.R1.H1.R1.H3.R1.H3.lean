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
private def s1428847 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1135012671294636188) (lf 1126029664987136170) (lf 12886196254)) (node (lf 86871620378758) (lf 15906480269) (lf 136905641320629) (lf 1572931)) (node (lf 88521223381137) (lf 53332287348761) (lf 3506491) (lf 128658296356966)) (node (lf 96768768688294) (lf 1585320401323032608) (lf 3506557) (lf 96768768688294))) (node (node (lf 40133852274697) (lf 1745091) (lf 8855504637150434525356) (lf 12483584058)) (node (lf 50029859659787) (lf 62128917192777) (lf 16712106200) (lf 15033983072)) (node (lf 1400995) (lf 1794139) (lf 3211601) (lf 1400995)) (node (lf 7084346957107568115856) (lf 893029) (lf 9664503824) (lf 7084346957107568115856))) (node (node (lf 9731956871) (lf 7047028807) (lf 132506789224625) (lf 16107462768)) (node (lf 1288047087694594070) (lf 1728595) (lf 208915598835820) (lf 1876054)) (node (lf 11745419399) (lf 53332555817045) (lf 3490145) (lf 11745419399)) (node (lf 2007221) (lf 1908841) (lf 13087473688) (lf 2007221))) (node (node (lf 7674638247921714299016) (lf 15772262603) (lf 1126034063570518226) (lf 131953073193006)) (node (lf 18144022437905) (lf 16443416787) (lf 3383707) (lf 126458870415456)) (node (lf 837765199746654370) (lf 123709890863261) (lf 3277173) (lf 837765199746654370)) (node (lf 1126002723126591642) (lf 7315742819) (lf 12886179868) (lf 1126002723126591642)))) (node (node (node (lf 1543626759) (lf 581699) (lf 1941613) (lf 119857371365406)) (node (lf 119307817394327) (lf 14966988943) (lf 139104933028021) (lf 15033958496)) (node (lf 123705863938193) (lf 53332287234073) (lf 3178821) (lf 138553901154406)) (node (lf 106114751783085) (lf 1013431976714764448) (lf 85771570872336) (lf 106114751783085))) (node (node (lf 1006739467) (lf 1745101) (lf 925799) (lf 1335363)) (node (lf 102265185861787) (lf 15101206733) (lf 16980599019) (lf 15704342595)) (node (lf 1482915) (lf 1558296054712647706) (lf 3408215) (lf 1482915)) (node (lf 11289668610479358230546) (lf 1941733) (lf 131951059927056) (lf 11289668610479358230546))) (node (node (lf 10671480967) (lf 14564270279) (lf 132506722107568) (lf 16912769148)) (node (lf 88521357582479) (lf 50033618214931) (lf 16980599021) (lf 16241279062)) (node (lf 7046897705) (lf 68725718605853) (lf 3228003) (lf 7046897705)) (node (lf 1458326) (lf 132506789404873) (lf 10201374744) (lf 1458326))) (node (node (lf 5570224147) (lf 1679437) (lf 1126033512673722546) (lf 12886425658)) (node (lf 53328528777241) (lf 16443482325) (lf 3391773) (lf 136354475212896)) (node (lf 1417387) (lf 8265136760400524181660) (lf 3375481) (lf 1417387)) (node (lf 16980123835) (lf 59930564976683) (lf 123155772080156) (lf 16980123835)))) (node (node (node (lf 10134610055) (lf 1630403) (lf 139104396091627) (lf 126454441230366)) (node (lf 972865490711134344) (lf 999913480043151502) (lf 9298276040562678857908) (lf 16107700336)) (node (lf 123708011454617) (lf 136903762026649) (lf 3293509) (lf 138554169589866)) (node (lf 106114751783057) (lf 63229100089443) (lf 95667175669776) (lf 106114751783057))) (node (node (lf 112161730035853) (lf 1630279) (lf 843823) (lf 14630469667)) (node (lf 10478164982626875817996) (lf 16175079633) (lf 16846315739) (lf 16241942642)) (node (lf 1482925) (lf 120410684874907) (lf 3359067) (lf 1482925)) (node (lf 16308986035) (lf 6913024071) (lf 85772107743256) (lf 16308986035))) (node (node (lf 1187857) (lf 15638077641) (lf 1666395641519816754) (lf 13087653934)) (node (lf 999887088878043286) (lf 133055135768770) (lf 2056415) (lf 14630559834)) (node (lf 15637815465) (lf 123709890978005) (lf 3211631) (lf 15637815465)) (node (lf 1531963) (lf 136905372803273) (lf 131951596797976) (lf 1531963))) (node (node (lf 116560313417877) (lf 5436448781) (lf 68727329415253) (lf 123157785346106)) (node (lf 88521357631633) (lf 12617969311018801217558) (lf 3408159) (lf 15705350250)) (node (lf 1941677) (lf 1843423) (lf 3506553) (lf 1941677)) (node (lf 12953493661) (lf 130307900334283) (lf 131951865233436) (lf 12953493661)))) (node (node (node (lf 13355901063) (lf 630857) (lf 130307900154029) (lf 136350046027806)) (node (lf 50029859676187) (lf 122059348295822) (lf 1693419987324829752) (lf 704579)) (node (lf 1335331) (lf 136903761928345) (lf 3162443) (lf 136355683172466)) (node (lf 132504104607917) (lf 8929260084949279064226) (lf 13087408144) (lf 132504104607917))) (node (node (lf 25840603766799) (lf 13490512007) (lf 7584194641) (lf 15436374118)) (node (lf 14832345237) (lf 123709085556881) (lf 16846119099) (lf 16913031292)) (node (lf 11745435815) (lf 9224371956933029675162) (lf 3318163) (lf 11745435815)) (node (lf 1482931) (lf 127558852821158) (lf 95667712540696) (lf 1482931))) (node (node (lf 97317584773263) (lf 1663051) (lf 134706483716307) (lf 11677769774)) (node (lf 1318945) (lf 5704933397) (lf 3260675) (lf 131956025983066)) (node (lf 58827831894059) (lf 139103053766861) (lf 3391859) (lf 58827831894059)) (node (lf 1414162721943142426) (lf 8855486620552901755048) (lf 86871887822876) (lf 1414162721943142426))) (node (node (lf 47830836371463) (lf 15906480331) (lf 112434676543674628493180980) (lf 131953878499386)) (node (lf 106113677910169) (lf 1777753) (lf 3277107) (lf 16643981413)) (node (lf 97318524510375) (lf 1826975) (lf 3375485) (lf 97318524510375)) (node (lf 16980123805) (lf 138004481728715) (lf 10603487262) (lf 16980123805))))) (node (node (node (node (lf 1335431) (lf 12953460897) (lf 1062978719843958954) (lf 10603749406)) (node (lf 1253401) (lf 14966989003) (lf 139104664576213) (lf 1597632)) (node (lf 106113677893785) (lf 66526426882073) (lf 3522875) (lf 131956831289446)) (node (lf 96768768688270) (lf 1585320401054597152) (lf 3539325) (lf 96768768688270))) (node (node (lf 900803498022609030) (lf 1679561) (lf 9298226494919463764140) (lf 1572899)) (node (lf 50031738740763) (lf 53331750363153) (lf 16712007896) (lf 1876163)) (node (lf 1466531) (lf 51133398278219) (lf 3244369) (lf 1466531)) (node (lf 8855234388183685070992) (lf 958565) (lf 15369109520) (lf 8855234388183685070992))) (node (node (lf 10671497359) (lf 5973352521) (lf 132506990739664) (lf 16241680498)) (node (lf 1288047087694594062) (lf 50033618231379) (lf 208915598835804) (lf 15435874390)) (node (lf 15503581351) (lf 53332555817037) (lf 3514795) (lf 15503581351)) (node (lf 12013854871) (lf 66528037642343) (lf 10201251864) (lf 12013854871))) (node (node (lf 1543675923) (lf 129207314784459) (lf 1126034063570518194) (lf 133052584837166)) (node (lf 53328528793625) (lf 14832836821) (lf 3244303) (lf 128657893703776)) (node (lf 1053944578930204834) (lf 139103322218653) (lf 3309941) (lf 1053944578930204834)) (node (lf 12953542837) (lf 7315742795) (lf 13087506460) (lf 12953542837)))) (node (node (node (lf 4764917767) (lf 614467) (lf 68727060930667) (lf 123155906297886)) (node (lf 720660063086346376) (lf 13624729743) (lf 136905641074869) (lf 1876160)) (node (lf 123708011454621) (lf 66526963769369) (lf 3195205) (lf 131957099724906)) (node (lf 132503030849709) (lf 1013431976714698912) (lf 86871082516496) (lf 132503030849709))) (node (node (lf 5033287691) (lf 1876173) (lf 925743) (lf 1597603)) (node (lf 119857371906203) (lf 16174948557) (lf 16980599003) (lf 15705071722)) (node (lf 1417385) (lf 1558296054712582170) (lf 3424599) (lf 1417385)) (node (lf 11289920812058490978322) (lf 2007269) (lf 133050571571216) (lf 11289920812058490978322))) (node (node (lf 11745222791) (lf 15638012103) (lf 1990771) (lf 102266258800686)) (node (lf 122606352326807) (lf 102158438002440724053245970) (lf 16980549869) (lf 16643981398)) (node (lf 11879653543) (lf 68725987057749) (lf 3309923) (lf 11879653543)) (node (lf 1360022) (lf 132506789404841) (lf 15369175064) (lf 1360022))) (node (node (lf 5570453523) (lf 5436448843) (lf 2007157) (lf 13087752250)) (node (lf 53328528777233) (lf 14832803989) (lf 3490077) (lf 138553498501216)) (node (lf 15906218155) (lf 9298154428528259072156) (lf 3408249) (lf 15906218155)) (node (lf 12550840477) (lf 7181459531) (lf 15369207836) (lf 12550840477)))) (node (node (node (lf 11208351879) (lf 1663171) (lf 132507057873101) (lf 128653464518686)) (node (lf 972865490711117960) (lf 114362766901390) (lf 2039929) (lf 16241918066)) (node (lf 123708011454609) (lf 136904298930377) (lf 3342661) (lf 133057014022256)) (node (lf 132504104607919) (lf 106993846205060452603936802) (lf 102264245534736) (lf 132504104607919))) (node (node (lf 1171471) (lf 56630687899719) (lf 1648379043383132206) (lf 14631067738)) (node (lf 10805813403) (lf 15101206673) (lf 16846315707) (lf 16643981379)) (node (lf 1876141) (lf 138003407855771) (lf 3391835) (lf 1876141)) (node (lf 1089973376486105250) (lf 128108608643271) (lf 86871619387416) (lf 1089973376486105250))) (node (node (lf 82209907429036952849072136) (lf 15638143177) (lf 1666395641519685682) (lf 11677646894)) (node (lf 999887088878043278) (lf 1744981) (lf 2048222) (lf 15369715802)) (node (lf 15637749897) (lf 123709890977997) (lf 3244399) (lf 15637749897)) (node (lf 172627285393450) (lf 136905372803241) (lf 133051108442136) (lf 172627285393450))) (node (node (lf 1237015) (lf 7315496973) (lf 68727329415221) (lf 15369453626)) (node (lf 106113677910173) (lf 1540279456911474710) (lf 3440927) (lf 16107044965)) (node (lf 1433647) (lf 15101321375) (lf 3539321) (lf 1433647)) (node (lf 16980123829) (lf 130307900334251) (lf 133051376877596) (lf 16980123829)))) (node (node (node (lf 13356032135) (lf 11953940565911115726914) (lf 139104396091597) (lf 138549069316126)) (node (lf 50029725442067) (lf 1712209) (lf 136905641238745) (lf 1597526)) (node (lf 417827) (lf 1117015867454554312) (lf 3195211) (lf 138554706460786)) (node (lf 106114751733905) (lf 8929278099347788546210) (lf 9664380944) (lf 106114751733905))) (node (node (lf 9961448974183116652550) (lf 15503777927) (lf 7584161873) (lf 15704342563)) (node (lf 1302559) (lf 132506252353737) (lf 9298289549712696230074) (lf 14630469718)) (node (lf 11342766215) (lf 9224371956933029609626) (lf 3375457) (lf 11342766215)) (node (lf 12148170901) (lf 1044962122311188646) (lf 102264782405656) (lf 12148170901))) (node (node (lf 114910844559503) (lf 58829979607051) (lf 134706483716275) (lf 15369355310)) (node (lf 18144022470681) (lf 7852433429) (lf 3326211) (lf 136354072559706)) (node (lf 129204361732267) (lf 139103322218709) (lf 3424627) (lf 129204361732267)) (node (lf 12550824107) (lf 9150634525732254580904) (lf 10940022812) (lf 12550824107))) (node (node (lf 10671562903) (lf 14832771277) (lf 112434676557187076642734132) (lf 133053390143546)) (node (lf 123705863954585) (lf 53332287348821) (lf 3326259) (lf 16644874360)) (node (lf 97318524510351) (lf 1843297) (lf 3391869) (lf 97318524510351)) (node (lf 16980025501) (lf 129207851638955) (lf 10940039198) (lf 16980025501))))) (node (node (node (node (lf 1597575) (lf 12953452704) (lf 1126029664986939562) (lf 13087522846)) (node (lf 84628054252200188107210760) (lf 14027415695) (lf 134706483601589) (lf 1572950)) (node (lf 123705863938201) (lf 53332287332377) (lf 3350935) (lf 133056342933606)) (node (lf 96768768655502) (lf 123709622460577) (lf 3383707) (lf 96768768655502))) (node (node (lf 900812294115631238) (lf 1745097) (lf 9298240007367613317292) (lf 1573027)) (node (lf 120407194837147) (lf 62128917192721) (lf 136905574121688) (lf 15435874371)) (node (lf 1859747) (lf 1558296054712647754) (lf 3162451) (lf 1859747)) (node (lf 8855301943827363070096) (lf 1876195) (lf 126453501706256) (lf 8855301943827363070096))) (node (node (lf 11745239183) (lf 7047094345) (lf 132506990739632) (lf 16643981347)) (node (lf 1288047087694561294) (lf 63228026200147) (lf 208915598770268) (lf 15704342614)) (node (lf 15503515783) (lf 68725987057755) (lf 3539297) (lf 15503515783)) (node (lf 11946737814) (lf 108807456308923179341512744) (lf 119856968712216) (lf 11946737814))) (node (node (lf 3422724115) (lf 15772377291) (lf 1126034063570387122) (lf 136351119769646)) (node (lf 53328528793617) (lf 16443449557) (lf 3522833) (lf 131956428636256)) (node (lf 3020251149) (lf 139103053717661) (lf 3342709) (lf 3020251149)) (node (lf 12953542829) (lf 7315742763) (lf 10469687324) (lf 12953542829)))) (node (node (node (lf 9597689991) (lf 680003) (lf 68727060930637) (lf 10604027934)) (node (lf 972865490711134356) (lf 14966939791) (lf 9150688575524852891828) (lf 15436611686)) (node (lf 106113677861009) (lf 136904298930389) (lf 3227973) (lf 133056611369066)) (node (lf 106114751783081) (lf 1013431976446263456) (lf 9663963152) (lf 106114751783081))) (node (node (lf 5033385995) (lf 1876181) (lf 876647) (lf 704547)) (node (lf 119859250954395) (lf 15101206729) (lf 16980598971) (lf 16107044931)) (node (lf 1482921) (lf 1558295504352788506) (lf 3490135) (lf 1482921)) (node (lf 12550840499) (lf 1892455) (lf 136349106503696) (lf 12550840499))) (node (node (lf 11745353871) (lf 13490512009) (lf 64329148424243) (lf 12886327342)) (node (lf 122606352326799) (lf 133605361361107) (lf 16980549853) (lf 16912449622)) (node (lf 11342766217) (lf 68725987057741) (lf 3211625) (lf 11342766217)) (node (lf 11946737814) (lf 136904835915977) (lf 126454038577176) (lf 11946737814))) (node (node (lf 15944596496403) (lf 7315497035) (lf 68727597867123) (lf 12482953274)) (node (lf 53328528744465) (lf 16443416725) (lf 3522845) (lf 15436914790)) (node (lf 1450157) (lf 9298167940976408625308) (lf 3424633) (lf 1450157)) (node (lf 12550774941) (lf 7181262891) (lf 126454307012636) (lf 12550774941)))) (node (node (node (lf 13355835527) (lf 1728707) (lf 132507057873069) (lf 131951999451166)) (node (lf 1269787) (lf 122059750981774) (lf 1693419988130267224) (lf 16644571256)) (node (lf 8264866511433774596240) (lf 123709622395033) (lf 3211591) (lf 136355548954736)) (node (lf 132503030849681) (lf 133606435250403) (lf 12886081552) (lf 132503030849681))) (node (node (lf 17043571204107) (lf 12027736542807803314182) (lf 1974385) (lf 15033720928)) (node (lf 10537361557) (lf 16174948497) (lf 16846250203) (lf 16644595832)) (node (lf 1876149) (lf 9224371956933029675210) (lf 3440987) (lf 1876149)) (node (lf 7852171315) (lf 128108608413863) (lf 10200834072) (lf 7852171315))) (node (node (lf 97316511015049) (lf 14564270217) (lf 1666395090623021106) (lf 119858445107246)) (node (lf 999887088878010510) (lf 6241820755) (lf 3162371) (lf 126458467762266)) (node (lf 1044931881915957384) (lf 139103322218715) (lf 3285391) (lf 1044931881915957384)) (node (lf 172627285393434) (lf 132506789159081) (lf 136349643374616) (lf 172627285393434))) (node (node (lf 47830836387863) (lf 14027432139) (lf 68727597867061) (lf 126456320278586)) (node (lf 123705863954589) (lf 1540279456911376406) (lf 3490079) (lf 16108003440)) (node (lf 3288719403) (lf 1827035) (lf 3187075) (lf 3288719403)) (node (lf 12953428125) (lf 138004616011979) (lf 136349911810076) (lf 12953428125)))) (node (node (node (lf 7305658333200028598407) (lf 1646787) (lf 139104396091565) (lf 11677319203)) (node (lf 50031738724379) (lf 62128917192781) (lf 136905574121688) (lf 14630469699)) (node (lf 811043) (lf 1008925627771322520) (lf 3244363) (lf 138555109113976)) (node (lf 132504104607913) (lf 827491) (lf 119856431841296) (lf 132504104607913))) (node (node (lf 87420906365063) (lf 1035937878814244998) (lf 132507057856721) (lf 15704809578)) (node (lf 18144022454295) (lf 132506252353681) (lf 2072701) (lf 15033172054)) (node (lf 15503532199) (lf 9224371956382669815962) (lf 3408225) (lf 15503532199)) (node (lf 16443154611) (lf 127558852591782) (lf 12886147096) (lf 16443154611))) (node (node (lf 114909770817673) (lf 12175328511995280900106) (lf 138005018599603) (lf 126455514972206)) (node (lf 18144022470673) (lf 14564368595) (lf 3514795) (lf 138553095848026)) (node (lf 129205167038635) (lf 123709890928797) (lf 3506547) (lf 129205167038635)) (node (lf 16845856947) (lf 9150666052578913616040) (lf 95667980976156) (lf 16845856947))) (node (node (lf 10268893319) (lf 15906513101) (lf 139104933028083) (lf 136351925076026)) (node (lf 106113677910161) (lf 53332287348809) (lf 3359035) (lf 16912449637)) (node (lf 97318524477583) (lf 1585320401323098192) (lf 3416479) (lf 97318524477583)) (node (lf 16979959965) (lf 138004481532075) (lf 95668115193886) (lf 16979959965))))) (node (node (node (node (lf 13020446854) (lf 1597507) (lf 1126029114627145898) (lf 10603905054)) (node (lf 88520954929289) (lf 14027382927) (lf 139104933028053) (lf 14631305306)) (node (lf 106113677893777) (lf 66526963769417) (lf 3547567) (lf 136354877866086)) (node (lf 96218677297294) (lf 1013431976714764496) (lf 83572547584016) (lf 96218677297294))) (node (node (lf 900812294652502150) (lf 1876169) (lf 925803) (lf 1597475)) (node (lf 120409073901723) (lf 12396716465226405969936) (lf 16980599027) (lf 15436636262)) (node (lf 1417379) (lf 12765561280206010400794) (lf 3359063) (lf 1417379)) (node (lf 1466419) (lf 1908965) (lf 128652524994576) (lf 1466419))) (node (node (lf 96217938911367) (lf 14027399367) (lf 132506990543024) (lf 16644333688)) (node (lf 1288046537603203086) (lf 63228026216531) (lf 16980599029) (lf 16107044950)) (node (lf 8486285992611741450374) (lf 53332555816989) (lf 3195235) (lf 8486285992611741450374)) (node (lf 1458342) (lf 136905372803303) (lf 123155503644696) (lf 1458342))) (node (node (lf 1812127763) (lf 1053962173263995074) (lf 1099011914909499570) (lf 138550143057966)) (node (lf 18143888220177) (lf 14564368533) (lf 3424537) (lf 133055940280416)) (node (lf 11879686315) (lf 139103053652125) (lf 3252619) (lf 11879686315)) (node (lf 12953542813) (lf 59930565173323) (lf 119857237147676) (lf 12953542813)))) (node (node (node (lf 11208302727) (lf 811075) (lf 110016382146554406048989228) (lf 15369224222)) (node (lf 972861642219094152) (lf 122059750981830) (lf 9298262528114529304756) (lf 15705047146)) (node (lf 123705863905425) (lf 123709622493337) (lf 3260741) (lf 136355146301546)) (node (lf 132503030849705) (lf 1859683) (lf 10939924496) (lf 132503030849705))) (node (node (lf 5033517067) (lf 1026937276964864194) (lf 876591) (lf 1335382)) (node (lf 10478164982626875818004) (lf 16174948553) (lf 16846315755) (lf 16107724912)) (node (lf 1876137) (lf 138003542139083) (lf 3539287) (lf 1876137)) (node (lf 16308936883) (lf 7047274567) (lf 138548129792016) (lf 16308936883))) (node (node (lf 783713206245908614) (lf 14564335817) (lf 1666395641519816786) (lf 11677491246)) (node (lf 122606218043535) (lf 119860996235458) (lf 1139548161054703836) (lf 123159932829786)) (node (lf 15637749927) (lf 68725987057693) (lf 3309933) (lf 15637749927)) (node (lf 66524279021593) (lf 136904835915945) (lf 128653061865496) (lf 66524279021593))) (node (node (lf 99516339658901) (lf 6241787981) (lf 66528306159701) (lf 119859250413626)) (node (lf 88521357631641) (lf 1540279456911474758) (lf 3359007) (lf 15704342629)) (node (lf 15906250925) (lf 15101321435) (lf 3449251) (lf 15906250925)) (node (lf 16980074653) (lf 138004616012003) (lf 128653330300956) (lf 16980074653)))) (node (node (node (lf 11208417415) (lf 1859779) (lf 139104127639757) (lf 133051511095326)) (node (lf 32437673631771) (lf 122059750949006) (lf 1693419988130136120) (lf 16913006716)) (node (lf 8265006124671624773776) (lf 136904298930329) (lf 3342663) (lf 138554572243056)) (node (lf 106114751766673) (lf 8634112179769926238370) (lf 9664225296) (lf 106114751766673))) (node (node (lf 17043571204103) (lf 15503794375) (lf 7584194665) (lf 15435874339)) (node (lf 14832378013) (lf 132506252353741) (lf 16846250171) (lf 16912449603)) (node (lf 1026919682631073954) (lf 8191345281055680184474) (lf 3539291) (lf 1026919682631073954)) (node (lf 7852204085) (lf 127558852821190) (lf 10939990040) (lf 7852204085))) (node (node (lf 114908697059465) (lf 15638012041) (lf 138005152948403) (lf 123156980039726)) (node (lf 999886538786652302) (lf 7852433491) (lf 3227907) (lf 128657491050586)) (node (lf 1400875) (lf 123709890977949) (lf 3359091) (lf 1400875)) (node (lf 172627285327898) (lf 136904835670185) (lf 138548666662936) (lf 172627285327898))) (node (node (lf 47830836371475) (lf 14832738507) (lf 112434528969722038816768052) (lf 128655343566906)) (node (lf 88521357598865) (lf 1540278906820018198) (lf 3522847) (lf 16242221170)) (node (lf 3154468879) (lf 14967070879) (lf 3219847) (lf 3154468879)) (node (lf 16980123821) (lf 130307900137643) (lf 138548935098396) (lf 16980123821)))) (node (node (node (lf 22541666230281) (lf 1679555) (lf 132507057627309) (lf 11678277678)) (node (lf 50029859659795) (lf 53331750395921) (lf 16712106216) (lf 14631329882)) (node (lf 1368227) (lf 1117012018828214424) (lf 3342667) (lf 1368227)) (node (lf 132504104607889) (lf 860261) (lf 123154966773776) (lf 132504104607889))) (node (node (lf 96216999387271) (lf 5436416071) (lf 132507057660081) (lf 16107044899)) (node (lf 10551681742394114621454) (lf 8855446076609772716176) (lf 1711436585663037532) (lf 827478)) (node (lf 127004935774343) (lf 1810525) (lf 3440993) (lf 127004935774343)) (node (lf 1482901) (lf 127008761233574) (lf 10201096216) (lf 1482901))) (node (node (lf 114910844690577) (lf 14698520779) (lf 133605898215603) (lf 128654538260526)) (node (lf 53328528793629) (lf 14832804051) (lf 3547567) (lf 15369764960)) (node (lf 129205167055019) (lf 139103322218701) (lf 3539315) (lf 129205167055019)) (node (lf 16845856923) (lf 1925227) (lf 102265050841116) (lf 16845856923))) (node (node (lf 10671546503) (lf 15906611405) (lf 136905641320661) (lf 138550948364346)) (node (lf 123708011454623) (lf 66526963769431) (lf 3391803) (lf 16913309820)) (node (lf 792729753094504590) (lf 1585320401323098144) (lf 3441021) (lf 792729753094504590)) (node (lf 1135009372759752860) (lf 1126029664987136202) (lf 102265185058846) (lf 1135009372759752860))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197238fc24f045d 0x1982390c7030856 0x1c8639084290862 0x1742391c58509dd) (w 0x1c9638a86e50616 0xeda393c56f0ad9 0x15bc29f4729872a 0xf0e1e184948e57)) (q (w 0x314396c7230a75 0x13f62c284fc8e5f 0x99419a47318a76 0x1cd60a783dc8e67) (w 0x1cde14b82750e3d 0x61a39cc4df09ed 0x6c40e4473b82be 0x1f40a081ca8e7b))) (q (q (w 0x1d0622c83fe8e7f 0xffa3a1c0730391 0x1c0a3a2c213042e 0x30a381c427085a) (w 0x1cdc14c47478146 0x1d2609180068e6f 0x1d2e12583b507b5 0x111223ac4750981)) (q (w 0x3523a6c44904fa 0x1a223a7c37301fe 0x110a082c103020a 0xf1c22247518822) (w 0x1d560a183b88ea7 0x1d5e2bd857d0a79 0x34a3acc2b10719 0x18bc003475b809a)))) (q (q (q (w 0x1ae4003475d8d36 0x13842bc46b98c92 0x1d7e2a1854089c3 0xeac37d83170949) (w 0x67410244a5874e 0x1d8e15d838c8ec3 0xe023b2c4e109dd 0x161429847678e5a)) (q (w 0x13fa3b4c53b0a63 0x1dae27884ff8afa 0x18863358621000d 0x18ce34f8633000d) (w 0x1a3b6c5310af1 0x1a312c6830c4a 0x7fa31ac6350d42 0x1dc6102876f82da))) (q (q (w 0x1dce1a982ad045d 0xd7e1af835b045d 0x12ac1ac825f0675 0x1dd6154822e86b3) (w 0x133a3bbc1a703a9 0x14aa3bcc3a90756 0x1df6279877b8ade 0x1614293477f85ea)) (q (w 0x1e0e03d808a8f03 0x15ea3c2c7810a75 0x137427a47878afa 0x78c0c6813689bb) (w 0x19b4360862f0ca6 0x62409b44f582da 0x1e2e02681828f13 0x18be360862f026d))))) (q (q (q (q (w 0x4da3c6c5090435 0xf12324c6ff0c92 0x12823c7c42b0862 0x6343c4479188fa) (w 0x1e4e0af81808f13 0x1e56026837901ad 0x134a3cbc3950801 0xdc426947998956)) (q (w 0x1e762be85328f37 0x1e86194879f8a52 0x1e8e38483c70e2d 0x1e9636383c70d85) (w 0x4da3d3c3cb0779 0x128425181c102a2 0x48c0e347a982da 0x12943d487ab823e))) (q (q (w 0x4441028493062e 0xbac05c8070894b 0x13c14b40b9837e 0x1ea6108823c85d7) (w 0xa3c1098277045d 0x6e40e347ad8716 0x1dfe3bf80c48f5f 0x1aba3d8c5fd0ca6)) (q (w 0x1eb23d9c6a70852 0x2e41c447b58552 0x1ebc3c440b98126 0x1c23c4c7ab0286) (w 0x34417381bf016a 0xdcc03d87830172 0x109c30940b58222 0x50c1de40b98c2a)))) (q (q (q (w 0x1eae30280068f07 0x1ede1088217077d 0x1ee630f8651000d 0x1b3a038c1bb00e1) (w 0x11823ddc5e90132 0x51a3dec3a50756 0x9441ed4147823e 0x1c2a3dfc447088a)) (q (w 0x6ca3e0c42d0852 0x6123e1c1bd08ae 0x17b23e2c139031a 0x1f1e33a8611012e) (w 0x1f261d383ab093d 0x1f2e12782530891 0xa641278275057d 0x10bc33047cd852e))) (q (q (w 0x109c32f47cf8e16 0x19923e7c7cf0856 0x1b8a3e8c65305fe 0x1f5632b87d3885e) (w 0x17a437583490d9d 0x5a40b884048faf 0x89411482be8fb3 0x1f760ac81d68fb7)) (q (w 0x155a2adc56f0ab5 0x13842ab47df8b0a 0x155e14d829689c3 0xaac3f0c3a90845) (w 0x13523f1c449088a 0x11b430c47e58aea 0x15662be85588fcf 0x186a3f4c2550049)))))) (q (q (q (q (q (w 0x91c3d447e78fce 0x1fb600c82968fd7 0xa523f7c141030d 0x58a3f5c2990fd6) (w 0x4b40ff47f182ce 0xabc11747f38256 0x137e26f85028feb 0xe62281c4090989)) (q (w 0x3521ccc125074a 0xd3c25f47f78092 0x1fee13282988ff3 0x60a3fec411099d) (w 0x60a3ffc16902da 0xf2422148018296 0x201620484429007 0x201e10982150679))) (q (q (w 0x149628485750a49 0x342404c5750a31 0xd443b9480b81fe 0x203615883868ee7) (w 0x203e024804d0f71 0x936126824b02a9 0x722408c01b000d 0xcc406b4813834e)) (q (w 0x205e1a9822e902b 0xa5240cc2e3045d 0x5441ed481b809a 0x8ba40ec443088e) (w 0xb7c11743138626 0x205e1a88816903f 0x128a410c57d0a51 0xab43ba482382a2)))) (q (q (q (w 0xacc0218290855b 0x1dd602682988523 0xffa412c2b1051d 0x16dc0034827896e) (w 0x1f9428445b78b82 0x12423f2c21b0002 0x8ba266c4cd0382 0x9ec1c442bb8576)) (q (w 0x5b41024829871a 0xe2c12783889057 0x20be17284ce905b 0x20c635d809d0bc9) (w 0xe5a126c24d0479 0xa941c14397874a 0x20d6132828e9067 0x30441bc72d06fd))) (q (q (w 0x20ee03a80c09073 0x20f625981b108d1 0x21241fc57d09e1 0x75a00fc01f039e) (w 0x25c41d80858ed6 0x108e13f8422839f 0x2092420c19d0889 0xf1c224482586e2)) (q (w 0xbd43c283829087 0x211e05180c0908b 0x211c299c83f0a65 0xa9a41fc0a30656) (w 0x412e8037084e 0x15dc26a85190a42 0x86c284850b0aea 0x8ba015c26b0056))))) (q (q (q (q (w 0xc4a01bc315061e 0xadc15d4313861a 0x110c0b78422856f 0x1cb41c142bb8892) (w 0x135604b80c08847 0x16c2284c4b309a5 0x133a28cc58701ba 0xd141954521894e)) (q (w 0x200640081868aeb 0x212614b801305d5 0x1da6194876906fd 0x97426d85050a3d) (w 0x6c4325451f8002 0x21360d884629097 0x11fc09b841507b9 0x7cc212484f890a))) (q (q (w 0x8143ec819f026e 0x214e208866690a3 0x14ae295872b06fd 0x1cae179877d0189) (w 0xee2211c4230181 0x215e09e88558796 0x1c8242cc19b0409 0x14ec1bf834510a6)) (q (w 0x13be42384ef0b0a 0x28c25f876d0ae9 0x19542fe8657068a 0x214e1ba837906e2) (w 0x13be2fe84ef0c95 0x13ba42dc1ef0bb9 0x17f403a80e30362 0x16e41ba83790caa)))) (q (q (q (w 0xbe418983110cae 0x11fc23286530942 0x8a425786510cb6 0x2ac0f3864c90bb) (w 0x20f40d883f303c2 0x1cc04643f3895e 0x36407182f50b72 0x14a424a837f075e)) (q (w 0x15ec2be856b0a7a 0xbb43338345097e 0xebe23582e50906 0x1c8242fc13b0395) (w 0x1cc42f8137082a 0x13be32d861f09de 0x193403e885f10a1 0x38c07285b90b22))) (q (q (w 0x11940d784ef01b2 0x196c30f83f3075e 0x19741148409095e 0x195c3e885fd0caa) (w 0xdd41bc83710ca6 0x144c10d43af8cca 0x15ec41082f487e7 0x1ee442e83ae89df)) (q (w 0x214c41e864a875f 0x120c333846b04b2 0x12bc1d783f108c2 0x4fc42a43af8812) (w 0xee21f8c137084a 0x4ac42783b70036 0x1184242848307e2 0xebc11484af072a))))))) (q (q (q (q (q (q (w 0xebe32d861f0f72 0x134a1f8c5430a59 0x8c0aa4513895e 0x14b614d828e8047) (w 0xa3a1d7c3af0a25 0xac42bdc295002a 0x213e09e83b89043 0x8f6147857b0479)) (q (w 0x187c428c57b000d 0x104c39048538ca2 0x196c32883af045e 0x217607f864c90ab) (w 0x71c0e48017028d 0x218e07d85fc90c3 0x1244427c3cf109d 0x118423481bd026e))) (q (q (w 0x105c20c8855072a 0x196c30f83af045e 0x19321d7c4af0ca2 0x218c2dc44178222) (w 0x218e39e864a90ab 0x812432c3710cad 0x19342c88867833e 0x21ae06c80e510d3)) (q (w 0x1282436c77b05e5 0x104c11782e105ba 0xebc32d86510e42 0x1cf6039873c90df) (w 0x192c2c2852705e6 0x1da41bf80a30a76 0x21ac1a2886f0fa2 0xde41b885fd0cae)))) (q (q (q (w 0xb3432a85130582 0x8bc32984110cce 0x196c32887210826 0xf3c251486f875e) (w 0x8bc20c813690e3 0x21c425082e10902 0x187c19082cf05ba 0x21bc1d786510cb6)) (q (w 0x12040d7846290e7 0x8bc20c884f026e 0x194432d861f059a 0x21bc1ca83af095e) (w 0x106443986548833 0x1436286821a8833 0xebc3288321059d 0x21d61ba865490e7))) (q (q (w 0xf741db88110771 0x6bc09b48118256 0x4fc11d83be90ef 0xb842318877000e) (w 0x10641d788731022 0x1944257886f072a 0xefa09fc61f0cb6 0x214220cc3b70e6a)) (q (w 0xb34117827904fa 0x187c09f865506ea 0x4fe32d83af0ca2 0xa5a13ec3c70939) (w 0x2c00047358026 0x149c26b82ef05e6 0x27c2a985850ace 0x1da4219853b0142))))) (q (q (q (q (w 0xd143e8886b06fe 0xde41b885fd0cae 0x1954329827d0a26 0x8bc16682dd05c2) (w 0x10d420884130cce 0x196c30e864f027e 0xebc16083df0ca2 0x148209fc86f075a)) (q (w 0x28c0ec43af88fa 0xcd22a9c64b0a4f 0xf62131c26306a6 0x6bc2324585829e) (w 0x12fa428c4811023 0x11ac24f486f88d6 0x28c1954873897e 0x1446288821a90ef))) (q (q (w 0x118423481bd0921 0x21ee155881c90f3 0xf4c0b38851026d 0xaac2028443088e) (w 0x8bc39084af04c2 0x187c32d813f0ca2 0x26442d864a90a3 0x214443d485b8146)) (q (w 0x196c328822f027e 0x149410d48518e42 0x19340cf85908a4b 0x211c325487b81ca) (w 0x151428381b109ee 0x16e403a80e306fe 0x17f425082f90622 0x11fc232834506f2)))) (q (q (q (w 0x194c28984af10a2 0x128227bc51310ca 0x13dc33383af05c6 0xebe428847f027e) (w 0x21d227bc3130941 0x130a1d7c513075e 0x21d61a288658afe 0x14040d381b10aa5)) (q (w 0x3941c185410a86 0xad4202859102ae 0x1c8440e829b0506 0x19542fe86570fa2) (w 0x11941ba837906e2 0xebc28984af0cb6 0x9641ff4553827e 0x15b42b7887490fb))) (q (q (w 0x197433083c30adb 0x4dc0a581c690eb 0x12541e0844502ce 0x150422d85430ae2) (w 0xa0c1be840507fe 0xd1443a881d0536 0x195c3e883750caa 0x1214241866706e2)) (q (w 0x196c30f855308d6 0xebc3328513095e 0xe321d7c13f10a2 0x582242c38b05c6) (w 0x20322a0c1db02d2 0xf0424a455386e2 0x21461e38442901b 0x1e5c30f854108d1)))))) (q (q (q (q (q (w 0x4fc25783af072a 0x72400b81c6875f 0x187e257879a8a83 0xe5a1ccc2170731) (w 0x48c0d94397824a 0xb3e10a82ce8367 0x123a246c3ab0919 0x4941cd448f8756)) (q (w 0x58609081608737 0xb420b1c12102c5 0xe9c3a542d1842a 0x12461d584908e97) (w 0x1082133c21304cd 0xe9c1ec44218752 0xf761d383dc87b3 0xf6a212c3a90849))) (q (q (w 0xdd41ac43db874e 0x48e09187c286b3 0x1fc23e1c3791035 0xde43ba47f18242) (w 0x1e5e25787968eeb 0xf12266c2e90999 0xe8c23c43c5873e 0x976105825c88f3)) (q (w 0x11da23dc3a308f5 0x46c0d544778746 0x46e08d81a88357 0xb2a0d4c3a1081d) (w 0x82411a42cb841a 0x47608e8392846b 0xa421c9c39f0f1d 0xdc4410429186e2)))) (q (q (q (w 0x103e03e885e8743 0x932399c3750e65 0x82c28f424d8422 0x17ee2fd87aa8a3f) (w 0x1eb2093c127000d 0x88c3da478f86e2 0x136e26d80008f57 0x226bc4d70001)) (q (w 0x142c10d400189b2 0x86e287821a89b3 0x13a2219c5510865 0x15bc27344e98afa) (w 0x13ae2a184ea89cf 0x13b2272c50709c9 0x15dc2a344ed8a0e 0x142e2bb851a8a0f))) (q (q (w 0x152226cc57709b1 0x159c26b450f8ace 0x14362b3850c89af 0x86a000c5550001) (w 0x14e4288421b8aaa 0x13ee28284fa8a23 0x1a26dc50509b5 0x4a4003411f823e)) (q (w 0x49609280068253 0x1a08cc119000d 0x18a400341218242 0x146e31c80068a0b) (w 0x1a29cc643000d 0x176c00345438c82 0x152632380068a8f 0x1a2a8c63d000d))))) (q (q (q (q (w 0xc09b40078b1e 0x4de31581368007 0x4761ce820f0239 0xe6a107c217072d) (w 0x53c3a54397874a 0xe761d584cc8737 0x462092c2170249 0x81c28241198c4e)) (q (w 0x4de3518136840f 0x146a266c4b50e65 0x1ac429c45058d4e 0x14e635785428a37) (w 0x15222a1c5e30a8d 0x1aac2a845478d6a 0x1e2cc80068a93 0x1eaa0e7c0db039d))) (q (q (w 0xb3c1d745518456 0x159e118828e8aab 0x15be11d8145077d 0x11222bbc4ff03a9) (w 0x1f840b7812b07b6 0x163e216865e8afb 0x7522ccc65d0c3e 0x129c26945db813a)) (q (w 0x189e25884d28bc7 0x1d22314c0130399 0x28c41d462b8006 0x18f6085864c8c73) (w 0x1242320c42d0cb9 0x14cc06144918382 0x191e20b831e8c87 0x13c2353c25f0479)))) (q (q (q (w 0xb8423445778aee 0x99c14742e188c6 0x11240b787e088c7 0x5c421047338886) (w 0x1d2e03b84da8843 0x274262876d0655 0x1d441f47ab8692 0x17742fe85b90692)) (q (w 0x36408580ff0222 0x1ed61f184c48f5b 0x69c0ea84fd0af2 0x209439983b308ce) (w 0x197c12c87cf0562 0x199c16f82e9067e 0x206e1ae85dd013a 0xe34410c7ad0c99))) (q (q (w 0x1eac20586610562 0xd742ee86531036 0x131240dc6670cbe 0x27441d87658eca) (w 0x17742fe85b90692 0x36408580ff0222 0x102c326865310bf 0x206c1c485530cc2)) (q (w 0x1ee240dc6670cbe 0x21fe20c88758476 0x217a440c61f0f9d 0xe2c32687ad07c6) (w 0xb8c32988810562 0x166430f865f1036 0x199c328865b045e 0x1954259864b094e)))))))) (q (q (q (q (q (q (q (w 0x1eb61b884d30962 0x206e118838f0831 0x1fc42fc1450395 0xae4084838a9103) (w 0x18f41c542b986c2 0x221600187b89107 0x20ea443c2c108c9 0x42c2dc85dd0132)) (q (w 0x119a444c0d90222 0xe740ff81b9059e 0xaec22383b30332 0x166432d828f0f9e) (w 0x134430f83210452 0xd8413d827704fe 0x1e6c25384b30f5a 0xaa43d6439d8c9a))) (q (q (w 0x1eb411486468553 0x1344154838b070e 0x194a1cec39d0f36 0xfa43b248219042) (w 0xfa606d81cf0186 0x17f23b2c3c70575 0xcc1f4888b901e 0x1eac446c09d052a)) (q (w 0x17743b286610816 0x9dc1b085b90ca6 0x20a41c58317067e 0x1eae333865f0cb6) (w 0x1ce444680c310a9 0x27420584c50b06 0xd843b285dd0cc2 0x364333865b067e)))) (q (q (q (w 0xa5401986530f56 0x13a3b2c2590cbe 0xc8c1f485dd0572 0x30c279877b05e2) (w 0x3642fe80a300ea 0x21742dc80330ca6 0x1d941c382f9062e 0xa54147857b0462)) (q (w 0x1eac333865f04b2 0xe7415487ab1042 0x129c25986670c96 0x166430f879b09a2) (w 0xc0c43642a98f5a 0x5143dc42f189e6 0x71c0a280808647 0x97c14a439d8392))) (q (q (w 0x12c41b784d287d3 0xa52154c2a90caa 0xac41c54599901e 0x113c27084be8c3f) (w 0x1db63b683288ecb 0x1d4194879f05e5 0x194a3cfc2c70606 0x14cc19447ab858e)) (q (w 0x17f42dc80991076 0x1eb606c80ff0222 0x1db604e876d0985 0x208632584b70f9d) (w 0x199423682c70eda 0xcfc32982a90cc6 0xd4432a835d0bba 0x8bc1ad86670f36))))) (q (q (q (q (w 0x12fa414c6510cb6 0x1e1c192844f07ce 0x15ac29887df07cf 0x16e22b5c46d0ad2) (w 0x15ac24a8303082e 0xac41c687330782 0x1db432584b70cbe 0xb8c19f8653058e)) (q (w 0xd4432a835d0bba 0x1994236879b09a2 0xd6c33382a90cc6 0x20a4328865b045e) (w 0xd6e3d6864c86a3 0xb8c17484a106a1 0xba6328865b045e 0x130c2ed844d0651))) (q (q (w 0xd7620a844686a3 0x105e14c823105ed 0x1092226c80f01a5 0xffc203856b82d6) (w 0x222403a82f08f5b 0x16e407f85fd058e 0x4c08f42f18222 0xbcc0d387429053)) (q (w 0xbc4326485588a6 0x2226235844e90db 0x6a60d485110a9d 0x153e17783b1089d) (w 0x214a01ec03d01a9 0x38441d48538662 0x223e0a88204911b 0x13441c4886d0ca5)))) (q (q (q (w 0xba415486630cca 0x154c3e748918f36 0x2244449c655096a 0x1db2448c79b05d2) (w 0x7c4442476d8692 0x8140cd816d112b 0x67444a48978cb6 0x225632d82050332)) (q (w 0x2266102816d0345 0x15e424a84370981 0x206c22744378ad2 0x10dc3c087df05de) (w 0x1c84254866708da 0x198c332865b0f9e 0x198c16382b10cc2 0x224432982f90552))) (q (q (w 0xba43cd84d10716 0xac443f8720886f 0x10dc32a84b5072e 0x134415482e90716) (w 0x10de328865b0f36 0xf9427887870981 0x1d404b81cf0182 0x42c07f85dd0bfa)) (q (w 0x199c236864d01b2 0x12e4255865f0c96 0x10dc4368655096a 0x224418786530b72) (w 0x1994328865b045e 0x73e3cd82a90cc6 0x12821f2c4410409 0x2540604437890e)))))) (q (q (q (q (q (w 0x1eb613287ac9037 0x128423587ab0ed9 0x1eae186810b0bba 0xd461a4809d06a1) (w 0x1eae41087ab0c99 0x154c3d584370ccd 0x13441c482a90cc6 0x8bc18682e90f36)) (q (w 0x224c0e786510cb6 0x73c18682e90f36 0x73e328865b045e 0xba604c83490651) (w 0xe2626781c10919 0x221221bc1f90c99 0x10dc2ee448d8cb6 0x19323d5c347086f))) (q (q (w 0xf2c0b6848d03e6 0x148413d8443088e 0x5b424648218836 0xb2e29282ca90db) (w 0x116440e827b0ff9 0x5241e24525872a 0xd941b3822e8293 0xffc12c832486cb)) (q (w 0xd9e1d783950582 0x20121e2c2e3105d 0x20be24a84bf0782 0x10da43fc1f90bb9) (w 0x37c21b488581d2 0x22460cf8448886f 0x11e2449c39507fd 0x6de24a8499036e)))) (q (q (q (w 0xeba23cc13d0395 0x196c328822f059a 0x12540a484968933 0xdfa0a4c4d90a9a) (w 0x226e26184978eae 0xee244ec1bd0919 0x30244fc3bf0496 0x1ff2450c0730e72)) (q (w 0x3023a0c4110e82 0x94c3a848a38ece 0xb4413148a5849e 0x130a131c36f0452) (w 0x8c41db48a78f0e 0x22ae1db865c9153 0x22b611183c90e65 0x20be3c38727105d))) (q (q (w 0x71a457c11d089d 0x3ac43448b18362 0x9fc2b5486981b2 0x134a2b5c3ff080e) (w 0x1d5c26248b386ee 0x128245ac34f0702 0x104443e48b785f2 0x22e620983fe90fb)) (q (w 0x22ee1a582fb06f9 0x22f618c8311045d 0x127c0e481bd091d 0xf1c25148bf80e6) (w 0xb8c13d871e9183 0x230e1e884a28e3f 0xcd2462c4130885 0x122424f42d185a2))))) (q (q (q (q (w 0x38c03a8844918f 0x232e12884a29193 0x123a131c4b504c5 0x47444448cd8382) (w 0x233e1e984a29113 0x23461128229039d 0x234e1ec812d091d 0x7ee0fd81fd0919)) (q (w 0x231246ac4b709a5 0xa6c22348c5856e 0x235e1bf837d10f6 0x22b246cc4810941) (w 0x9ec11748db849e 0x12fc14d880484f7 0xd1429d857906fa 0x23760d88860900b))) (q (q (w 0x34a2b3c2590acd 0x17f42ee804301e2 0x3c604a80a3013a 0x12fc28a847109b1) (w 0x10a421c829d046a 0x235c33048df847e 0xfd402185fd11be 0x8c4005828f052e)) (q (w 0x15e417782f306fa 0x1e74298877b0a7a 0x196407883290a6a 0x12dc32582c70c9e) (w 0xbbc2b3832481e3 0x19821fac7810a62 0xa9432685dd112a 0xdf4078859101d6)))) (q (q (q (w 0xfd429d837f01b2 0x134c17c8653058e 0x235e13684c48acf 0x2c033802d0a3e) (w 0xbbc17983250652 0x14f43c085310f0e 0x237e14d837d0a76 0x187432982c70ace)) (q (w 0x159e1ef866305f2 0x1eb42b5822905a1 0xa3c1e383b30ad7 0x1eb625a8265047a) (w 0x1c7c26682dd05a1 0x195413284b50f5a 0x199c32d86510ace 0x3442fe456784a6))) (q (q (w 0x1f3c1e3865c8f5b 0x1642470c65f085a 0x225e32685dd112e 0x159e32b856711c1) (w 0x110c471c413045d 0x16e433083190622 0x196c32880ed054a 0x164407884d28633)) (q (w 0x14ec1bf837d0632 0x237c16382f907ea 0xbe430e8653058e 0x134a078c3df0cc6) (w 0x237e32a8319896a 0x21d41db40f181e2 0xe5c216865d11cb 0x19442b380f10cbe))))))) (q (q (q (q (q (q (w 0x8f2078c6670cae 0x1eb22b3c28f0492 0x12a426940bd817a 0x22f2473c8e10f5b) (w 0x221422185b90836 0x14ec1bf87ad0f9e 0xbe432d865107ea 0x1ff4390488591ce)) (q (w 0x8bc11a82e5075a 0x12a428f82690432 0x10b445548e987be 0x145c474865f072e) (w 0x2c016806709b6 0xbcc19283290462 0x14ec3c0853105de 0xa6c127871f06fa))) (q (q (w 0x194c16388e7110a 0x1874327865b0ca2 0x3c417c86630cae 0xb4612f82d0910b) (w 0x3c444287990ca9 0x145c10c823481e3 0x19e03384db0a3e 0xc94194800b005a)) (q (w 0x14c410cc2f305de 0x136e1be853b0f02 0x128228bc16b02c1 0x22160cc848d0916) (w 0x972455c0410f71 0x2f23c6c78d1012 0xa3c11882f700e6 0x128205ec0d9012a)))) (q (q (q (w 0x239e25f880988d6 0xe641ff48e98cce 0xf4c1e3814691d7 0x11540da847a91db) (w 0x121c117447b889e 0x1e3413688e691df 0xbf417d802d11e3 0xfd43c383250652)) (q (w 0x196429d853d0a62 0x113a479c2c70c9e 0x103447348f59012 0x127247bc3c70cc2) (w 0x23dc219840d10de 0x4742a585070a22 0x14c42ad857911ea 0xeb432786590a6a))) (q (q (w 0x10361be82fd1176 0x14a43c388f70945 0x96401680bd0f1a 0xbf420683250652) (w 0x196445d838106fa 0x2f647982c70c9e 0xa8428684710ec9 0x143c219811d0872)) (q (w 0xb412e851d0a16 0x1964192832904d6 0x10e4473425d8c9e 0x9f428388888543) (w 0x9f61d686610866 0x14c42ad85790542 0xb1c05e825d0a6a 0x11ea05ec3ad07be))))) (q (q (q (q (w 0x14442b0854b023a 0x1eb4333421b8436 0x19a05ec0bd04bb 0xb417782f30016) (w 0xbf417d88f080cf 0xc94194802d00ce 0x14f43c085310f0e 0x187432786590a76)) (q (w 0x199c1d682c70cae 0x1cc02b84168873 0x1284176808d0126 0x1f7c13e8435057e) (w 0x8bc47485790f02 0xb43c6826904da 0xc9419485b904b2 0x103406c82fd0602))) (q (q (w 0x10e445d838106fa 0x196c32886671196 0xb1c32b864f0cb2 0x2f43d6829b0cc6) (w 0x195c07886530cc6 0x2024261405787be 0xf4c442864c817b 0x12fc2048443088e)) (q (w 0x8bc29885791012 0x8f412c8261064a 0x196c32886671186 0x194c3908663058e) (w 0x235c3c6426d8f5a 0xf7c32786590466 0xabc155822f05a6 0x8ce01686510cb6)))) (q (q (q (w 0x8cc17782fd11e1 0x1e1c1928329005a 0x14ec29e87810a62 0xf7c163864f0cb2) (w 0xabc155822f05a6 0x128a119c6510cb6 0xafe06c864d07ca 0x199c19284a910f9)) (q (w 0xe0429d82330a62 0x1c84136829b057e 0xb1c02b865d0732 0x195c07886530cc6) (w 0x8ce47084a280af 0x8cc46f80f100ae 0x9942b5405781e2 0x1254236825c81e3))) (q (q (w 0x14ec2b4837d0876 0x194c3e882c707ea 0x198c02b86650cae 0x866163821884bb) (w 0x194c3e882c709b5 0x193c1d6825d0536 0xf7c02b86570c3a 0x1c8433086630caa)) (q (w 0x113c2ad886484bb 0x11b42198507023a 0x4761ef84a90cce 0x14fa136c80d1009) (w 0x9b215fc53d105e 0x1f7c2a7426d8ad2 0xb1c236826d0f02 0x12a408e866705a7)))))) (q (q (q (q (q (w 0x22ba08ec2c7086a 0x9b421987df0a0e 0xb1c21a846d05a6 0x9641d688ea85a7) (w 0x1f4408e84d285db 0x195c32a825d0ca6 0xc6433180570cca 0x97613088b8823b)) (q (w 0x99426688530675 0x192c04e887e84c3 0x113c2368667095a 0x1564192832907d6) (w 0xbbc32685290f3a 0xf96163828f0462 0x99c237826909b1 0x8d41e08515092a))) (q (q (w 0x8c411f800b076e 0x14d43bd82ef05e6 0x15a41d68259064a 0x134a11ac2c707ea) (w 0x14ec1be823507ca 0x197c327865907ea 0x115211ac655058e 0xc9403983eb1026)) (q (w 0x1e0429887df05e6 0x8d414d837d0a76 0x8d632f8655058e 0xa5c134c0130f71) (w 0xe5c1f2c875077e 0x11b4261440d8ca2 0x134c2558667082f 0xa6c1be853d0f0e)))) (q (q (q (w 0x194c3e88235081a 0xe5c02b86650cae 0x15e331811d0ca2 0x47402b86410cbd) (w 0x7dc0f9848c80af 0x8d616383f4823b 0xc92206c25911d5 0xf7c163821905da)) (q (w 0xd9a176c5310f02 0x144c02b4367827e 0x9dc40c44338f9e 0x211c42584648877) (w 0x1ca411b836688df 0x12bc3e743678782 0x21d419183be88e3 0x11c42694323872a))) (q (q (w 0x11ee23584c288e3 0xdfc29e8787093e 0x163a26dc3c70cae 0x22543264507895e) (w 0x36443485dd0a17 0x10cc32b866709b6 0x134c283865c89b7 0x143e15587f48a0f)) (q (w 0x136e02b84db0a0d 0x8bc15783d10e65 0x145646086408a0f 0xbe4289851d8cbe) (w 0x199402b84db0cca 0xf1411744db8866 0x136a2a5c411114a 0xc6a26dc0570bc6))))) (q (q (q (q (w 0xa5a2a7c2230452 0xf8c45a4561901e 0x6aa2b5c32b0bba 0xf8c27c81d908ea) (w 0xd4195800107da 0x11d63a380a300f2 0xf922bec2790af9 0x4fc32d881d072a)) (q (w 0x203c314804e87cb 0x9641ff829908be 0xbcc192823100e6 0x19543c0853105de) (w 0xaac1be84990a76 0xb041f2829b056a 0x194c25783af027e 0x225209fc4930fa2))) (q (q (w 0x2742ee864d01e6 0x9643a3832b0bfa 0x21d414b828f0066 0x12c432a84b30c96) (w 0x151429d87390a62 0x22542ee43e586fe 0x111c0cf859101d6 0x36414782790c9a)) (q (w 0x12662cc85fc88bf 0x1d34221887b04f2 0x8140dc886c8b1f 0xf2c1d984670b33) (w 0x8a406c84910b1e 0x1246249845f0c9a 0x15b6235856d0929 0x15b423385990c99)))) (q (q (q (w 0x118c1e083cb0766 0xf9406c84910e66 0x199c09f84930fa2 0x118a1f2c4b10caa) (w 0x28c24c445f88be 0x1e74192832904b2 0x117c11882ef0a52 0xb041fa853b06fe)) (q (w 0x12c4325865507ca 0x124c3e886530966 0x20721f2c4d3027e 0xf9411e83f58afa) (w 0x4fc249865b0ca2 0x11d40348768847b 0xa62034c0a3108e 0xaac40783e584ce))) (q (q (w 0x12c432a80690bfa 0x14f43c384b30c96 0x1ce426f853b0a62 0x164414d837d0a8a) (w 0x4fc32f823d056a 0x199c32984930fa2 0x117e327861d0896 0x35c07980950ad5)) (q (w 0xa1c17a807301aa 0x17f4326845f0462 0x112c30e864f00d2 0x1ce415a85910ca6) (w 0x14c43c0854509be 0x199c09f865f0a76 0xa6c1be853d0f0e 0x192c24987d1047a))))))))) (q (q (q (q (q (q (q (q (w 0xdf625886550966 0x123422fc3cb1081 0x17740fa81f10fc2 0xaac1be80eb0c9a) (w 0x10b432e82b50b22 0x134c09f865f047a 0x118c1258732827f 0xabc11184b1095e)) (q (w 0xcac29980c6847b 0x8f4269437d8146 0x10cc02b8657027e 0x9a41de413f89b6) (w 0x178c09f42698792 0x14c410c405780ae 0x4fe1bf853b0f02 0x14f42bc82a10701))) (q (q (w 0x866192879d0a62 0xffc0e3816b1139 0x13441d983b5080e 0xe3c20488268543) (w 0x1d1c22784bf0c96 0x14f439c87df0f0e 0xca21d9c5450a76 0xa743c6802d0c86)) (q (w 0xa4c01983b30702 0x1284251846b0542 0xde42fe865910e2 0x86412c82fb05fa) (w 0xeb409f82f90fa2 0xb1c327861d07be 0xb61ba86550ca6 0xe0210cc0a10f19)))) (q (q (q (w 0xa6c17c87d10872 0x1c84214802d027e 0x195432b861d0c9e 0x194c331866706ea) (w 0x1f3c1ef866100ae 0x39406f8896805b 0x195c01682a181b2 0xb602b83790bfa)) (q (w 0x422a84f90235 0x12fc00583b108e6 0x1e1c17782f30812 0x14f43c087df05da) (w 0x27c05080a30a76 0xb1c3b4837f027e 0x15e405e400187be 0xffc20488e68017))) (q (q (w 0x14c43c3832504b2 0x147a08dc53b0a7a 0x1e403b80a104d6 0x14c406280c3064a) (w 0x27c01540778e46 0x14c403b83250652 0xe6408d83810016 0xbf417d86591182)) (q (w 0x1874268800105f2 0x194c16383df0c9e 0xdd432a86670cc6 0x15c32b83790bfa) (w 0x22a41774001805a 0x10b447087810cba 0x197c163837f0a76 0x2c17c85148017))))) (q (q (q (q (w 0x1944000865f072e 0xdd432a86630cae 0x601680570ca6 0x1f7c19283eb089d) (w 0x11b413682d30a62 0x195c00086650fa2 0x195433182c70cce 0xb402b865306ea)) (q (w 0x17f432b802d10d6 0x1c82000c05706f2 0x21ca005c7cf0646 0xf44015c4430812) (w 0x14f43c383af055e 0x28c0398862805b 0xb0403bc76905e6 0xdfc29d8781005a))) (q (q (w 0x9ac10c402d8cce 0x8ba04fc3250652 0x128423f845904ba 0xbe425183d1075e) (w 0xb632d8651005a 0xc7403a847f08dd 0xaa050c6530b72 0x194418885070556)) (q (w 0x282015c6670cb6 0x236c015831d05ba 0x14f43c385450e72 0x10b432e88e106fe) (w 0x4005802d0cbe 0xde42fe83750caa 0x195c02b84d10ca6 0x197c216865d1182)))) (q (q (q (w 0x1954000800b005a 0x194c1bc85fd06ea 0xae32b805709a2 0xb401582f90a39) (w 0xde42fe865309a2 0x400583750caa 0x752015c65700ae 0x6c4325802d8146)) (q (w 0xafc2358465034e 0x137c16083af055e 0x1e0403b837f0a8a 0x212a03bc37f0a76) (w 0x11ec23240a18146 0x46e051864b0362 0xec0d880690c95 0x135c23584e308ca))) (q (q (w 0x96c1f18079097e 0x46c19580c30182 0x187432782c10592 0x151426f87390896) (w 0x14f43c3853b0a62 0x1ed4192403b86fe 0x1e1c03b865f0076 0xdfc29d853d0a62)) (q (w 0x2c01586650fa2 0x17f432984d10cae 0xdd432a866706f2 0x195c150800100ae) (w 0x602b83790bfa 0xca2005c429027d 0x86a015c53110b6 0x27c29a855b0852)))))) (q (q (q (q (q (w 0xac29d8381053a 0xf7c00582fd05f6 0x12f430e864f0cb2 0xae2498661058e) (w 0xf7c01587d10015 0x187432786610f9e 0xbb429d400b8ca6 0x9f4206402b86fe)) (q (w 0x198c29887df064a 0x23bc250403b87be 0xf441cc825d00d3 0xe0414d8751078e) (w 0x196c328803b0a76 0xbe43e88411086a 0x187432784110056 0xae3298663058e))) (q (q (w 0x158a01dc85b0ed1 0x14543e840778a22 0xac32f803b05f2 0x134433182c70016) (w 0x19541bc85fd0ca6 0x19c192400b86ea 0xe5423082c10ed2 0x1e041ef87210852)) (q (w 0xae1bf853b0a62 0x198430e864f08fa 0x11ac1b384948077 0x1874327802b0e42) (w 0x1c9c29d85310cc2 0xec332837f0a7e 0xdd400586550ca6 0x1e443e8402b89a2)))) (q (q (q (w 0x2c015803b85f2 0x1f3c32b80570002 0x22941e285548057 0x19e208847d0942) (w 0x11ac3fe81fb06d1 0x1d441e083d5092a 0x1e61118225055e 0xffc3a08525103d)) (q (w 0x216c160832704b2 0x19c3328079075e 0x14ec29f85310e4e 0x17f432d865106fe) (w 0xac208865506f2 0xdd400086570016 0x2c01d805709a2 0xee32b80570002))) (q (q (w 0x19e03a88471095 0x1d4033888705e5 0x127441088bd0b72 0x238439c87810cba) (w 0xdfc2a2853b085a 0x11f432f865b0ca2 0x192a033c47d116e 0xcac1f681b103b2)) (q (w 0x30203cc1a70142 0x14c403c885b0e86 0x151429d873909be 0x197c03387d106fe) (w 0x195c005802b0076 0xde42fe865309a2 0x402b83750caa 0xde42fe8001086e))))) (q (q (q (q (w 0x1f3a000c65700ae 0x41a28655096a 0xfa4399400b8cae 0x21143d8829b0066) (w 0xc44251402b86ea 0xac03a88bf0b72 0x238432e83b70462 0xe5c32f80bb085a)) (q (w 0x8c42ab403b8ca2 0x31417a83830066 0x15c439c87810ebe 0xaa02bc5730ad2) (w 0x52424a83c10482 0xdd4327865900ae 0x2122015c4350176 0xdd41df82971156))) (q (q (w 0x15c1cd81ca80af 0x15c43af83830536 0xd1432a83c1092a 0x199432b80010cce) (w 0x11441f084c080af 0x1f7c3c381c9034e 0x1cc236853b0a7a 0x23c02a802480cf)) (q (w 0x107c14a848d00de 0x110c224854f04be 0x19c1c1829b0e66 0xee411b823b027a) (w 0x1d42dc8057076e 0x10b432e802b00e6 0xd2c01d866508da 0xdd41a785dd069a)))) (q (q (q (w 0xe5c005865f0176 0x41a28655096a 0x194c33386510cae 0x8cc3e8400b8cc6) (w 0x195425a800b05f2 0x195c0008667068a 0xae1ba84d28017 0xe0c24a82450291)) (q (w 0x195201dc53b0ad2 0x195c00083450056 0x2e00580578cce 0x19441cb83c711c9) (w 0xd1432a84b50f9e 0x19e32b86670002 0x1cc19b828b01ad 0xedc17a806f8582))) (q (q (w 0x5241e0824110aa 0xdd43278659092a 0xdd42b04079875a 0xbd403782ee813f) (w 0xe0c14d809f0462 0x1f7c03c85710ebe 0x1994236803b0f02 0x193c32c83ad00ce)) (q (w 0x1f3c21a8651072e 0x17f43298375014a 0xcfc1a785dd0016 0xd343318655096a) (w 0x199c00083450696 0x12d432f86410cae 0x199c00083450caa 0x3bc226403b8cae))))))) (q (q (q (q (q (q (w 0x194c01d83010b72 0x2c2fe80a506ea 0xd3c2ee83450caa 0x22cc32b80010cce) (w 0xd1400585fd0caa 0x2e32b86670002 0xabc1e487350779 0xb343dc822f0476)) (q (w 0x194419d833904be 0xee25883750cb6 0x19541ba86270015 0x432b8667068a) (w 0x19e0b084008017 0x1be1db82530831 0x114a03cc3f10ab9 0x1eac000409f88d6))) (q (q (w 0x2c32a86570143 0x2860508654814b 0x2941ba87990015 0xd6442983348017) (w 0x1e9a052c37504be 0x1ee4246823b028a 0x214a08dc4650372 0xb34117803b055e)) (q (w 0x148420e841b0236 0x129c1ba865b0ca2 0x8dc13482968077 0x196c32880a5045e) (w 0x46e2418375094e 0x13020a4c239052d 0x36428541fb88da 0xd3c2ee84b50f9e)))) (q (q (q (w 0x41a286550016 0x602b86670cae 0x2005c2c705e5 0xbba02bc6570142) (w 0x12ac01540a1858e 0x198a000c00100ae 0x1e7419282c70a12 0x20fc062864b09e2)) (q (w 0x17f403a800106e2 0x1bc390402b8ca6 0xab41b8828f07f2 0x194432d800111a2) (w 0x118c326889109a6 0xc4c1ab82530492 0xe3415c838b039e 0x196c46882ad06e2))) (q (q (w 0x15e00081090ca2 0x1be03a82c70e55 0xa3c03a82310f61 0x1944189825f0ca6) (w 0x17f417c83710cb6 0xab41b888828213 0x194432d800111a2 0xcfc407802a8433)) (q (w 0xd5c01b85b90caa 0xa3c12c82970066 0xd840e7838d0492 0x234415683710432) (w 0x86e328865b0002 0xa5c10d80e11115 0xe3401b82490b72 0x196c46882ad06e2))))) (q (q (q (q (w 0x73c02b85910ca2 0x15e000821906c2 0x86612c82311049 0x15e000863d00ad) (w 0x14a43ce82e91115 0xa5432982c70142 0xdac2a882770462 0xdc41c6838b05f2)) (q (w 0x196c00088d1055a 0x177433386550ca2 0xb1c1ad421b80ae 0xd24119c0010ca6) (w 0x15c2ee86670caa 0xcbc269421b8436 0x73c1248241851e 0x2344156837106a6))) (q (q (w 0x86c328865b0002 0xcc42e8108848b 0xc5c12f85b9052a 0x234415683710626) (w 0x364328865b0002 0x2344111864684b7 0xe5c1db42698002 0x94c124828f04ca)) (q (w 0x96c3908269039e 0xab41b882450716 0x194432d800111a2 0x1cca122c21b0896) (w 0x73c1298249106a 0x196c46882ad06e2 0x3fc0d0425b8ca2 0x42420f80590296)))) (q (q (q (w 0x16e422184490772 0xe2c06c8317078e 0x97c14a803306a6 0x43c027410986e2) (w 0xe5c084831f01f6 0x98c1c5857b052a 0x88c1a9825f0d4e 0xab41b8824504b6)) (q (w 0x194432d800111a2 0x3c2084c21b0896 0xe643e780f1896a 0x86c00083710896) (w 0x91411b8240848b 0x4241c38353039e 0x194432d88d1055a 0x8de000821b06e2))) (q (q (w 0x112402c885d009d 0x15ec14782950496 0x2344156837104ca 0x1902120c6510cb6) (w 0x8dc120865f115a 0xe341c38353039e 0xab41b8821b0212 0x194432d800111a2)) (q (w 0x96442e802a8213 0x16e414b828f0066 0xe2c18a824901b2 0x19541b58349070e) (w 0x196c46882ad06e2 0x15c2ee86670ca2 0x42433182a90446 0x42433186270002)))))) (q (q (q (q (q (w 0x1eb2015c00106e2 0x4015805786e2 0x47432641098f9e 0x106c223844302a2) (w 0x196c46882ad0626 0x476000802b0ca2 0xbc4087816d0341 0x110c0a88653063e)) (q (w 0xd7c20d838b088e 0x23441568371039e 0x401586510cb6 0x43e331811d0cca) (w 0x88c12488a508c5 0xab41b88109021e 0x194432d800111a2 0x1952084c6550056))) (q (q (w 0x198c19f838d0466 0x4241c383630bba 0x194432d88d1055a 0x426015800106e2) (w 0x42401584a70f35 0x10841c441098002 0xb4425583550626 0x12ac1aa8261070e)) (q (w 0x2344156802b0212 0x41b886510cb6 0x21241dd8640821f 0x94c130865f072e) (w 0x1f2c124829700b2 0x43c25580a5039e 0x4241aa838b070e 0x196c46882ad0056)))) (q (q (q (w 0x217400083710ca2 0xac08483550716 0x194432d88d1055a 0xea02cc00106e2) (w 0x1f3c216865d0236 0x16425582610cbe 0xab4015810906aa 0xdc4328865b11a2)) (q (w 0x122425040018002 0xee265849e8057 0x166267871f0939 0x1a2052c487093d) (w 0xefa034c2ab055e 0xf1c1db41099092 0x46e172848e821f 0x70424f411d893e))) (q (q (w 0x73e0d981c68343 0x86e1a780eb1135 0x71c0e480170101 0x8de0a581ce8467) (w 0xca2120c2dd059d 0x5c08f4245813a 0x9861ca840684b7 0x28605082c70f41)) (q (w 0x98e0c287f1030d 0x1dfa134c1630301 0x2314189426d80ea 0x9d41334277861a) (w 0x1de03b81b684cf 0xf0a0dbc2b30715 0x3f410242758e4e 0xa2e0b6844684fb))))) (q (q (q (q (w 0x176214ec0990185 0x234c25042a181d6 0x62c3df42a98946 0x12e426942b98256) (w 0xcec16f827a857f 0x99c14b427b867a 0xb260a0826284cf 0x1d72168c1430395)) (q (w 0x47c0c342d380fe 0x84c3ba42dd8242 0x145c1ff42df8422 0x91c13d42ed880e) (w 0x1bea123c299052a 0x1564229427b8f92 0x4c00a83be85df 0xbf623e849e85e3))) (q (q (w 0x72c0e3807f0e91 0xc5623286e6861b 0x51a18bc2e50639 0x7240e3807f0fe6) (w 0xc9615787a88647 0x1ea2193c7cb11c5 0x6e40d9432b8496 0xcd612487a8865f)) (q (w 0x1b604d806d015d 0x26e2008279080d 0x1a2430080e50b29 0x185404b85f084f3) (w 0xd3c1bf43398cf2 0xcf620a84008677 0xd2e37b80030a35 0xd360c681890005)))) (q (q (q (w 0xd4e0c681890c55 0xd560c0816902c5 0xd6633980030c41 0xc090811f0301) (w 0x20a40c0435b826e 0xb1c3b4435f8306 0xd8e1bc87f686c3 0xd9e30780030bf5)) (q (w 0xe2634580030c49 0x1db21d7c07d0399 0xefa1d8c2c708da 0xb1c3b643b3872a) (w 0xb3e17082ce876f 0x17da15cc41d0571 0x352170c345068e 0x112207dc37301f6))) (q (q (w 0x5040bf43c5856e 0x179c1a786dc82ff 0x11b42d542e185c2 0x14ac00543c98b5e) (w 0xf8e235888687c3 0xdaa1f4c4650d25 0x1f5a1b5c223044a 0xdac41642e185c2)) (q (w 0x12cc1cb83b887d7 0x5c0c243ed896e 0x71c3a483f18022 0x12bc1cc44078396) (w 0x1612201c4050806 0x103624f84a104a6 0xb9411285850945 0x60220cc40d091e)))))))) (q (q (q (q (q (q (q (w 0x22b220fc16b02de 0x1086112821d056e 0x1802219c1c10ff9 0xadc1c3443783ee) (w 0x233c0158366856f 0xd9c0f98600870f 0x674300443987a6 0x8ba227c449089b)) (q (w 0x1134222841b014a 0x113c127860f0c0a 0x231c21c838706ce 0x50c20340a58872) (w 0x106e1a28608870f 0x17ea21cc23b0bf5 0x10e41ca83bf028a 0x113613282948873))) (q (q (w 0x111a227c4af0171 0x181423f844f0a1e 0x113e0b681710c1e 0x1d2422cc11f038d) (w 0x16ea232c13708c7 0x16da237c67d0606 0x9441ee447380fe 0x4cc0b887be88eb)) (q (w 0x1fc0a0801c88fb 0xc0c2e3401d808e 0xc04374404785fe 0x170a241c0470baa) (w 0x1b2c248c6bd0616 0x63410244998906 0xf642208182893b 0xac4224444184a2)))) (q (q (q (w 0x130627084c0894f 0x47a267c3010c0d 0xc0434244d7843a 0x138e17f869489b7) (w 0x13e60fa81f106cd 0xde11180370ec5 0x1844283c4390c2d 0x127c17283268a17)) (q (w 0x71a193c4a30fc6 0x1152288c1cf03ba 0x1e6163800b00f2 0x11061958441052d) (w 0x126222ac3d30fc5 0xe5a28ac2f90946 0x12bc4494397842e 0x147608688588a2f))) (q (q (w 0x10ea023c0470921 0x12b4269443b8426 0x147e1ba83188923 0x10ca15cc1330571) (w 0x134411e44338952 0x14861148550847b 0xb2a292c7bd10f1 0x12a42a542cb841a)) (q (w 0x14fe18088c88a57 0x1032105c20b0f19 0x4ac22a440d8f92 0x91e1ba824688ab) (w 0x18aa2a5c3751069 0xdc4290454f826e 0x3c61ba80f08a43 0xd82220c8010881))))) (q (q (q (q (w 0x91a2a8c347013a 0x1d7c1bf424784ca 0x4e41344555869e 0x15860f9835a8abb) (w 0xada2b1c7af03fd 0xdae2a582b786d6 0x1dd22b5c2230fc1 0x722192c7c3064a)) (q (w 0xea4222456d8372 0x440e54571874e 0x15ae2b583da8ae7 0x47a2bec1430819) (w 0x15f40e54585826e 0xee444f83dc8b1f 0x16661b9880a8b23 0x86a2dcc3b70c11))) (q (q (w 0x59c0b045c388da 0x52c28841618f2e 0x18761e3849e8bbb 0xb7c1868141023d) (w 0x18a603f82dc85bf 0x1762315c04b0fd9 0x6f40e4463d89f2 0x26c2124641893e)) (q (w 0xd3416e409b8802 0x190e0c4818d026e 0x7121a6c34d0a09 0x151a323c14100fe) (w 0x1af2325c6fb0006 0x193e37386cf0016 0x1956364846d0d99 0x71232cc4330d2d)))) (q (q (q (w 0x64c102465b83b6 0xad415881148cbb 0xa0614080308cbf 0xd6a330c04500c1) (w 0x4e4331c1e503c6 0x64c2b886658302 0x111c14283fe8ccf 0x127c17288cc8ce7)) (q (w 0x202353c3d30946 0xd243cf471f8112 0x1cce00c80808e57 0x1cd646e814b1161) (w 0x1bec37b846d0dfd 0x1ae4236834a8df7 0x1d0637d80030a8e 0x1d361d280030249))) (q (q (w 0x114a3b1c1ad0a9d 0x11b438944e189c2 0x76c33247658e2e 0xa3a332c12f031a) (w 0x72a2b3c5670422 0x5c0e4477f8032 0x7223c6c1b11162 0x1e4600b813b0ec6)) (q (w 0x2a399c733077d 0x4c2b947978606 0x94412784a28027 0x8e611c8292849f) (w 0x9460d881ad091d 0x1f8a2b9c13b0bf5 0x50c0e3456b8ad6 0x78c2b983668f43)))))) (q (q (q (q (q (w 0x1e9e0f287628ae7 0x7240e5813d0ec5 0x15ce0f285728f57 0xf8e19483e30985) (w 0x105a3d8c65f0891 0x71a3abc37f0eae 0x47425145738ae6 0x21c23dec3d30f6b)) (q (w 0x1ec208ec3cf023a 0xf2c1028155010e 0x18440ce87ab027a 0x17f421584310c2a) (w 0x78c1b3860f0cca 0xd9e2b981e703ca 0x11422b9c4290c21 0xc2db44518982))) (q (q (w 0xc2a444c18b96 0xc09045b78de2 0x10c421787008b97 0x1d1c04b85e68bfb) (w 0xc22c47b18186 0x9ec3e8c54f08b3 0x7dc3ebc1370926 0xec22247e183e6)) (q (w 0xee3f083d3033a 0x161a3f0c0030c69 0x1762075c0eb01d2 0x19b23f6c09d0146) (w 0x1fc62dd85ff00ea 0x167a264c4c90889 0x1f823fac0e101c6 0xc28247e18dbe)))) (q (q (q (w 0xcbc43047f78dda 0x20160f987e08ffb 0x12a421781f30b6d 0x64c0008199033a) (w 0x10bc38744c98992 0x202e15a84489013 0x96e0e3825b0391 0x1592406c6a1037a)) (q (w 0x6d40d5847709f6 0xdfc23588b68357 0x88429241b58986 0x52223bc217042a) (w 0x5261b982ad0092 0x107a156c3750899 0xe406143738286 0x72a226c0a3083f))) (q (q (w 0x14960a284fb80fa 0x17922b2c3450701 0xacc1c6480f812e 0xb3c234481386e2) (w 0x1e1c3ce83e2859f 0x20660fa862e87c7 0x210a40ec1c103fd 0x7c440c481f8562)) (q (w 0x75c3b580c69033 0x159615285649043 0x18c00482430fc9 0x130c138802905b6) (w 0x30c060837f0702 0x1d7c2bc80b1015e 0x140427e84eb09ba 0xa604b834f03aa))))) (q (q (q (q (w 0x18e05183451145 0x234045800f0fd1 0x10a43614243837e 0xb6e21686c284e3) (w 0x8ba1e2c3d10789 0x9fe22387cb04fe 0x202a130c4af04c1 0x6641ae44eb833e)) (q (w 0x13f61b8875886bb 0x1b14257837909a5 0x121c2874759885e 0x104442880590fcb) (w 0x1b0421586c70f4a 0x1b1425486c30d36 0x104422347e9885e 0x6de08981b69017))) (q (q (w 0xf8a13fc2e304fd 0x1ddc171c3450146 0x5bc20247778146 0x5640e9440582ce) (w 0x10340de841883a7 0x1fa621887e8904f 0x712414c139039d 0x90e0dc812d0486)) (q (w 0x20b61a288370899 0x2182193c3270889 0x1c02417c3c70326 0x45a380c7030f82) (w 0xb1c229470386f2 0x184c09f850a8f83 0x101a285c42f0862 0x189241ac0050282)))) (q (q (q (w 0x4fc28348438e7e 0x18241a2850a8a0f 0x312285c6030bf2 0x4fc39c86930e7a) (w 0xdfc21784310a8a 0x1a043118687068a 0x1a5c01c83750c02 0x138c42180010c02)) (q (w 0x165406c870301de 0x1f3c28f86d889c7 0x1a0602581868c47 0x13440f081690401) (w 0x111c14080608403 0x206a030c2b50082 0xb041f4428180e6 0x1cc0e082f3082e))) (q (q (w 0x1a5c26881c90402 0x6c420b86928403 0xd3c1bf853d0f0e 0x724140820087d3) (w 0x1e042a2873907d2 0xdfc29e87870a76 0x1a5c2f0834f05fe 0x40406c86010d2a)) (q (w 0x1b3a100c4e301ee 0x138420b428186ea 0x1b9a1f4c46d058e 0x80434444e187c6) (w 0x13c43c381b48403 0xbda0dac7230a76 0x1672104c209041a 0x1122106c03906ea))))))) (q (q (q (q (q (q (w 0x10e42b942f787a6 0xa05cc0b90c2a 0xc9a271c40f03da 0xbe410d457387a6) (w 0x1c0e24f84a308d6 0x1cf60b8816d0ea5 0x27a40dc3750db9 0xbe429a84a10ab6)) (q (w 0x26416387690652 0x6b42718624813f 0x1f431244e38d16 0x138e27185358392) (w 0x45a2adc3750d0d 0x156a08bc37909c6 0x69c0d88693013e 0xd3c07b860101b2))) (q (q (w 0x14d434b81010bc2 0x1b9207bc201022e 0x10ac23586e10c3a 0x1b9c16384530862) (w 0x4062af81a70362 0x15ca07bc0f70d11 0x95c0124117833a 0xb1c1f187188403)) (q (w 0xbfc2fa809905d2 0x1c8c3ce853b06fe 0x1d8a12bc4d109e2 0x114e25181e507a6) (w 0x7943b1840f0c65 0x27c389440f8f92 0x27c2d544e38be2 0x114c27145358b12)))) (q (q (q (w 0x1f241bf856505f2 0x2f2229c1b1034e 0x2f6229853d0f0e 0x72c24f814f0f4d) (w 0x14d405e80890236 0x69c0d881ad081e 0x1f24086810301b2 0x47c0f18136817b)) (q (w 0x1f4251814f081f 0x7240e381e50112 0x17dc04f86dc88a7 0x69c0d880bd0e36) (w 0x40c06c82e108a6 0x1d2a04fc0f706ea 0x30c0608009006a 0xb1c17485370e72))) (q (q (w 0x1c6436d83f30132 0x1acc37c86450bea 0xa7c15182ff05f6 0xd6a004c38106fe) (w 0x40f287c50c86 0x210201ac0330072 0x53c09c87210a06 0x72c0f287630f56)) (q (w 0x1e1c01a80c500e6 0x242a2853d0e72 0xd8205ec1b1035a 0x16ac17f82fb8132) (w 0xd862d685890b3a 0x1bdc29882c705d1 0x2f429d86d30bd6 0x6c417083610012))))) (q (q (q (q (w 0xbec36e400986ea 0xdd438d85f705c2 0x6c4004871d05fe 0x26412b80c08013) (w 0x2f617f85f50db6 0x71c2688477023d 0x1bec01a836084af 0x3140f184c304ae)) (q (w 0x151429e87390f0e 0x72403980bd06fe 0x95e00482e1017b 0xbfc17dc0991071) (w 0x95c2fb871d0dba 0x1cc03e837505c2 0x36404f80090392 0xd9c07b810d0206))) (q (q (w 0x1d8a04fc0f701f2 0x95e0f287c90cca 0xdfc15282ff0e29 0x1ce408043f38702) (w 0x1b7c01a8281053a 0x40612b8657035a 0xa7416382ef09e1 0x404374846d0502)) (q (w 0x6b40d386df006a 0x182c0d886e70dd6 0x72403e8634806b 0x27c2f4859f006a) (w 0x3dc081810d01f2 0xdd436d403581b2 0x3de1bf82ff013f 0x4061e983cf0e41)))) (q (q (q (w 0x188a12bc34507c1 0x57419e42ef8856 0x1a1c12b869282bb 0x114e09b85ca867b) (w 0x1b5a271c77d0015 0x140e21782ef0822 0x10bc34884110d1d 0xd1c09f45358856)) (q (w 0x1c342f786a90c76 0xbee1a382fa8ab7 0x8ac11683690ef1 0xd1436c422d89a2) (w 0xd142ce43698e2e 0x106c30d455f8b5e 0x114c05581e08837 0x40425140ab89a2))) (q (q (w 0x185421b80a48acb 0xbfc28540a58856 0xde41ba86190c36 0x69c3a184d4886f) (w 0xa0c2234573836a 0x586208851702c2 0x172e298878706a1 0x1252311c13d039d)) (q (w 0x75a1cfc3a3073e 0x49416743a382ee 0x18ee26881b10f1a 0x1c2332c76310c1) (w 0x22e048808b05ce 0x1c3c36b82ff0ab5 0x2ae2a780aa85cf 0x22a2adc003000d)))))) (w 0x1f42a081cb001e 0x1f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,1026919682631073927),(3,9664774160),(4,23021416385296395665489051522139692359040524091423),(5,12618090910408166268950),(7,87971400458375),(9,1171591),(14,891808944158212231),(15,693282995252667918627511648273),(17,574464631013412292564383563910),(20,20771215915279992755492794126762762269),(21,139104932790453),(22,1414180314733232159),(26,76170591781472191932211287),(27,596756016009306069164849627289),(29,139104932995265),(30,8191075032088662122631),(35,123155503849561),(43,16980467937),(44,5132068675008150652491811234914498),(48,72844274660400261084807303),(49,309514329630138465305336471574),(51,75566571647587284057178284),(52,76473745654666871675953346),(54,85837127803393394184757267),(55,284753715345052483775252078606),(56,116560246309013),(59,511805285337479959051515661745160391819330),(60,34760233285634986286137366),(66,157783878352922),(77,76171551088751611135492266),(79,136354408104026),(80,34760011924706101771681818),(82,1139547605525979166),(85,4624941576783459198285937898668188),(90,1013416029702004872),(92,133606770196510),(94,12656157501004413437618720545671347076282779255923399123533855),(117,684626314707345437),(120,9298249016216605442267),(123,871584749285408577159705583648),(125,1013397337601654926),(128,136904835449001),(130,88521223381088),(132,571996610649945139864629657744),(135,1121528813870399686),(139,623997044324460240123909734569),(140,1097763),(141,1135041812513890484),(142,9298280542513239851177),(143,13020487814),(144,13020520582),(145,138005152481459),(146,1859718),(147,13020536966),(148,13020602502),(155,107214464712872),(159,156547503123621811077211596800598703620128),(163,1035923583082487942),(164,68917073707740667198038151),(174,9224457533572756496557),(176,626471111014333124270316011694),(177,128655344107691),(191,792729753094307975),(208,16712007861),(212,2271899778577775247328590166507564),(213,4427745561524495081490),(217,133053390684339),(218,10589552563342484930592),(219,1013431976714576017),(231,133053390684326),(233,1414189110826254383),(253,1711436585998639212),(256,1049431081818857606),(259,1097795),(260,188022327369750),(261,32040223946946570214768650),(262,8227896424701978992655),(263,15705358563),(268,132506251255879),(269,4612208489316382646289),(278,9335083948771970334876),(281,11946672280),(282,1022605575507076218189836386391),(283,1089973376486088873),(284,936859786657513607),(286,1135045111116079305),(288,14631510227),(289,815239503753166992),(290,12765561280206010277917),(291,75566534722570091492491406),(294,8486398587000606474374),(295,16711819465),(296,1135041810500378803),(299,309519770017737215563647942678),(301,1589426),(302,1126032413766205645),(304,1094503917571096746),(305,1053944579131490446),(307,8634076145473738555534),(308,8633913992795529773222),(310,26599578080260235488075790),(312,15435964502),(314,15532703509397612847192),(315,616566986015765833424005963970),(316,1008911880251637793),(317,1876088),(318,106114684543121),(319,72846193342493847952310448),(320,123160268374106),(325,132506990543021),(328,1013420980121624721),(334,10551947455322220896270),(336,5829873742162616893457),(340,623997044361407791259610415304),(342,129207314808974),(347,343044673474625521515438851184728997380252),(348,9335169526511208620205),(349,76171219020335037466517712),(351,14899962043),(356,1053944579131293831),(357,282280555275775397087943393298),(359,1126033512673788082),(360,15503581334),(361,10671546454),(365,15435915350),(366,106664373108870),(367,1433759),(368,1135030266030686301),(369,8458383848191200402405702154805279),(371,41210976791878306362849168685798187040),(372,12765709898993713274909),(373,67103057725954976705020038),(374,9224430507025579327662),(375,131953073012783),(376,127008760782983),(379,1121528812326486185),(381,29319808829410534100279318),(382,139104933011688),(390,13020479647),(393,9187505493132019597506),(394,75566866745944070878543968),(395,1103505068572344472),(396,15772401883),(401,76170812975762943304261788),(402,8892366582504718852230),(403,623997044324478273214184030380),(405,128108541304966),(407,16241868979),(410,126458401448070),(412,8855274911783164182555),(413,12987070831177165439005),(414,4908882923973884132813266808471574),(421,1089970077414260850),(422,69521647212432485109850214),(424,940939013525403965817992208413),(425,68915929924028158407221423),(426,1053944579198673062),(428,837768498281513018),(429,8412526042313250930856),(430,1085496716772778157),(431,106664440488106),(432,337600321554395023874052730658103417364496),(433,87971601760391),(434,9335079443521531822237),(435,106115422732318),(436,9298239996914467348573),(437,23021338347661456369450488416168370940874252107932),(441,130307631472813),(446,27808651491856696255627278),(451,127006613569711),(452,105565197271208),(457,1621353595046060072),(459,16242262243),(460,16242229475),(461,136355079839911),(462,127005539680408),(463,206716307021912),(464,132506252296327),(465,1414162721741684751),(471,97867676196999),(472,37783396492986990186684445),(473,1094503917571063974),(475,37783212025546253091168285),(481,13872496542763753201752),(482,616566985757479882396976824496),(484,9298248963432396005392),(492,1080992019110232232),(493,1117020816129196200),(494,1117024664621220008),(496,284755528881373903497283764246),(497,1032517559593652392871454269466),(498,8634076145473805664398),(499,69293514628534381390676508779802746962),(500,37783396492987540211163186),(501,76170628670473784838586524),(502,9261310487122358526118),(504,96768768532615),(505,871584749912597875665628561425),(506,5111781311226121239412233716981960),(513,1062978720112394410),(514,1126029113016328365),(515,106664440488102),(518,1121530463741853863),(519,7121285480151480852614),(523,1711436585998639196),(524,623997044361407791260415459495),(525,9298140884736309698590),(527,10551749296938616569873),(528,76171219020334487710736585),(529,29319698112917294823981078),(530,1135039063399170220),(537,1139543212648267957),(539,623996741428332519428215537694),(540,1094503917570736158),(541,1026942225639629000),(544,70428415494721391773728902),(550,86441553675605619815735313),(551,75869282762882199049191454),(552,4612208499213330038834),(553,1026919682631098536),(554,9298280541963685331113),(556,8412589094907258699944),(559,1085497268072095913),(561,1589382),(562,98967590600838),(567,9150422813659485626426),(568,133606770720942),(569,87421376192536),(570,1117024664621293736),(571,1135044561695826115),(572,15503532182),(573,208923651973212),(574,9150670554525783662760),(577,1117015863091470423),(578,1013431976244936864),(582,810743601982406702),(583,1135041812513849524),(584,16980361403),(587,1715924790516842528),(588,136354475475033),(590,106114617516192),(594,136904298733721),(595,132506722246832),(608,810742502202212376),(612,1139548710609158337),(614,129207382008018),(615,711622073411420185),(618,10551803340134145040406),(619,13490249862),(620,14499591248083033849922),(621,105559626555417),(622,3514655),(623,3547451),(624,69291080437340592203739625550657576986),(625,10588949062300115591190),(626,3547409),(627,3449113),(628,3416349),(629,132506721984657),(630,3547421),(631,1715919842378825750),(634,869292040633401390),(635,9187577552375861838018),(636,869287097663725598),(637,11141324935),(638,132506252411040),(639,3416379),(641,9335119974267165032495),(642,15436136550),(643,175868979195446371386267198659730858113542438531629086),(644,16309272763),(645,4421956520430989260259429384978462),(646,14647165200672710262850),(647,1085492868750647490),(648,138004951105702),(649,16309379294),(650,127558382452825),(651,1094504467595583690),(652,5756068777307792465944),(653,16241442930),(654,106114214731921),(655,1925339),(656,123708817064096),(658,15503401095),(659,11584965138294637936671),(661,76473450479740094625972418),(662,122059348295761),(664,3383643),(665,2842911),(666,139104127287343),(668,16107225200),(671,3579060207452397232153),(672,1458311),(673,10470080540),(675,16644096120),(676,15704572010),(677,129207314809030),(679,1026919683100868776),(680,284755528844466903999347687453),(681,132506252443864),(682,15827869418528436387869),(683,122059079401553),(684,3416435),(685,8412526040113757683728),(686,8633913992795529773225),(687,9298140877039728304144),(688,76472970675214403706912936),(689,1135009372222832796),(690,136903694598313),(691,1035949974650224842),(693,5111781311226231937892171847663784),(694,1482902),(695,15503999111),(696,16175112368),(697,5050629505638932872936328104501277),(698,12765709902292852490266),(699,157783878418458),(701,122059750981767),(702,1121530463741403303),(706,810742502202335366),(711,1121530463741403286),(712,9150666051479267508390),(716,1013416029702013078),(731,1053941280395296874),(732,4421956520431690358131421092233245),(737,37783396492990288788430865),(741,1032566825940000651199203729437),(749,1414180314733232157),(750,1130536559458001065),(753,16980533470),(765,10604298270),(766,15705358383),(782,136905574195431),(783,1085491220154384544),(784,12483346490),(785,1089998115900391593),(786,1572998),(787,16309272795),(788,873794545648853134),(789,999913478230827143),(791,98967590600790),(793,14630830170),(794,15033483360),(796,86441553801713006451875865),(797,133605629837499),(798,869287097662685212),(800,136904768397462),(801,8412584591307564245134),(803,97868280225927),(804,1135006073687965820),(805,1116991675178483832),(807,103372086810108639601950742),(810,1135040155125456982),(812,8892389110399601385596),(813,102815814172822),(814,132504104591520),(815,8892271984371414827160),(816,7674638264414590042248),(817,8412584595155787833512),(818,8486529197437449765032),(819,1085473625619161258),(825,75566756119536571266760847),(832,96218677297287),(851,1135044011537342633),(860,16912531580),(893,1135043461781430389),(896,16108044518),(897,9187523452546893193233),(911,977369640429871238),(912,16108011694),(913,3383583),(914,9150666047626010296409),(915,3449209),(916,1094503917638443206),(917,2535600816705940878192147867844633),(918,2892063),(919,1589788262728384526),(920,2892091),(921,8523413666839668129943),(922,1094501165839032494),(923,68916963049800270660255886),(924,3547423),(925,1058448728514674830),(926,136905372786861),(927,11745304711),(928,76171477310752275358351477),(930,137454793089219),(931,10551947470165694996494),(932,13020586118),(934,124806650757288),(935,1013416029701980302),(936,1139543212648366288),(937,1121528814205984944),(938,127558852821167),(939,37783396492990289057349664),(940,133601333788719),(941,999895335282401434),(942,1097814),(943,3514721),(944,132504104542368),(945,1026923531391565992),(946,9298249016208954138736),(947,1292586425543950368),(948,29319845736440270149648410),(949,2580767),(950,4612208486017445355549),(951,1135009372759793820),(952,9298028310144358809756),(953,8412728729038447321282),(954,111063963394207),(955,8458542306634247192136072540151839),(957,3449175),(959,13356023943),(960,3383639),(961,127558852591791),(962,2892119),(963,3416445),(964,1040456871201611951),(965,96768768688287),(966,16308985991),(967,68917073707744515891708064),(968,1026923530921762951),(969,1058448728581857446),(970,96217939001494),(971,103367622207080622914215958),(972,16980361435),(973,2048225),(974,3416411),(975,299616249518986732073845473305),(976,15503605935),(977,9298280537558256320614),(978,1121524407836917846),(979,1026926830463377576),(980,126457260597382),(981,1040456870798917782),(982,16980467934),(983,1482918),(984,86446239585456102966550542),(985,16108011715),(986,1135044011537268916),(987,15503745190),(988,11678040110),(989,8265123215508995563547),(990,9298280542513910939817),(991,74962293209726508034556072),(992,13651113095329869389874),(993,114362766712991),(994,106114617516174),(995,8486340030308973068315),(996,2040037),(997,132505715417264),(998,72543814318141199938093198),(999,16108044462),(1000,1026927379749372072),(1001,128657893621807),(1002,128657894260832),(1003,136901278662824),(1004,137454725709997),(1005,1080987070167130256),(1006,1414189110826229786),(1007,3383667),(1008,1008905284121591904),(1009,9298244509318241452204),(1010,76473745672688417816322242),(1011,9298275992726473170974),(1012,139104931725359),(1013,1035949973643051142),(1014,711654509138894875),(1015,96218677100679),(1016,837756402310529047),(1017,138550948733084),(1018,1008885483583037465),(1019,1035926881885814886),(1020,14020088509751603503133),(1021,1058467972921213070),(1022,1089997566144528552),(1023,11745468558),(1024,96218677321870),(1025,1085497268072218825),(1026,9335061413727980290144),(1027,1126021967331745946),(1028,136355146301487),(1029,1139543212648169648),(1030,134705208270944),(1031,702608824829468699),(1032,1126034063570387125),(1033,123709554950289),(1034,67103463612887336456732814),(1035,8412728729038447247554),(1036,106114147655766),(1037,138553431392346),(1038,1135041808755425436),(1039,1121528813870391472),(1040,2176904968926251892750),(1041,136903694622889),(1042,132506252296390),(1043,623997044361407791260415451303),(1044,1089973376486072489),(1045,12953428128),(1046,2535541388330389455694742132350993),(1047,75264524651099022125572264),(1048,981870486445580315),(1049,12987016787981636993041),(1050,11812593799),(1051,1292586425544015904),(1053,10551929440923711389721),(1054,133605831098555),(1055,27808651491856696322809878),(1056,1085497268139204777),(1059,10551947470165694996502),(1060,67103057725954977309114512),(1062,1126034063570518203),(1063,136904701657257),(1064,1121528814205984976),(1067,132506655146153),(1068,106114214789265),(1071,15503376519),(1072,126455783997608),(1075,132504104468625),(1080,136904701575337),(1083,12765561280205473407007),(1088,15503450247),(1094,10551929440373620023313),(1095,128106058031264),(1100,8855306445777454497936),(1101,4612208489316651565088),(1104,1950141653927059482),(1105,29319845686869884500394006),(1107,229256563949660),(1112,16308986022),(1115,16712106073),(1118,9187505488733100589209),(1120,136905372786904),(1122,596758131887771846590951170242),(1130,15772401851),(1132,136905506881717),(1133,9298244509318174679241),(1134,1094501165839007912),(1142,9187564044322335940742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a045c14d0395 0x8fc1a1850d0a46 0xbcc17a837f05aa 0x1dec29d839f0412) (w 0x108c27987230e4e 0x53605182ff108e 0x1282104c4d1059d 0xde4304423f84a2)) (q (w 0xc2a142a786ea 0xb562098850859f 0x1b5a1a1c0030a71 0x19a1cfc711068a) (w 0x19e268840102d2 0xbb610b821305d9 0x1d42045c08b0121 0x13441e3841100b2))) (q (q (w 0x1934218868c80b3 0x14360ac85268803 0x148e20085250c49 0xf1c02c87e50ea1) (w 0x22f428782d480b3 0xb561e384a30622 0x114a222c1710889 0xec387416782ce)) (q (w 0xa72229c7110e16 0x1622292c3470ece 0x2012293c0df01ca 0x1936102819d0332) (w 0x5523a1c1370fa1 0x4f423c83cb010e 0x4b409881a2810f 0x1d2e08688668347)))) (q (q (q (w 0xa8629382a10b15 0x1f823a8c14b0395 0x37c26a476783c6 0x1a6e34d81168ef3) (w 0x19b23bec0dd0bd1 0x79405547d1901e 0x5b405547e583c6 0x2ae3e481e3040a)) (q (w 0x1b1c15280390a49 0x166c2f286070d76 0x3640868035100b 0xa9c1a385d8901f) (w 0xd40ff434786f2 0x1d0a41cc2050206 0x1b12421c1f703e6 0x201432942e785ce))) (q (q (w 0x7e411688428ca7 0x1492402c3750a46 0x17b440580390536 0x17f430886d50b4a) (w 0xdd40fc82a10862 0x4102808706f2 0x148c402851d033a 0x1cb639687b09017)) (q (w 0xbe417f85650e29 0x17c423c807305f6 0x10ac39082ef0c2a 0x7e4402851d0542) (w 0x41bc880b0a46 0x1474150880b0ca6 0x7e41bc8375100a 0x10c437045658a46))))) (q (q (q (q (w 0x67432680870ca7 0x193621586e4810f 0x15942918657010e 0x13e41504087900a) (w 0xde421b86068acb 0x195e2188610886f 0x159421b8703078e 0x21c30d874b0b16)) (q (w 0xde429184f90bb2 0x201621586148acb 0x16da2b2c3790aca 0xea4033880b885e) (w 0x79c0fa87430e9a 0xbb416a484583e2 0x13442d285a705db 0x17b417685ee9097))) (q (q (w 0x11ec3d142ed89a2 0xdfc17c84a30942 0x13c439187870a76 0x212c01c82ed053a) (w 0xa8421a8431085e 0xbb63e483790e96 0x1b7410681b50f61 0xa841ba82ed0cde)) (q (w 0x1f243f283790e96 0xbb61ba8379108a 0xa41ca81a70411 0xd842c985a50b4e) (w 0x16bc2cb85a10b1a 0xbfc416447b8b12 0x16362fb85df0bea 0x1c6438e87770cf9)))) (q (q (q (w 0xca41bf82c705fe 0x1c8c27f879d0a76 0x163404c829d09e2 0x10c4268847b0072) (w 0x1954261447b885e 0x13c417187870b1b 0x1b2c014844d034e 0x1a6435f859b0cda)) (q (w 0x11ec2f286cd0c5a 0x1cb407b42e389a2 0xb8c33786bb041a 0x3c05e40f78542) (w 0x1f9401a80090dfe 0x3e3a582a105c2 0x13c43c3863b0b19 0x1b342f280990186))) (q (q (w 0xd635d80390d96 0xbb407b800f0b36 0xb842b2874b0542 0x21c2918379108a) (w 0x10ac2f8400f86ea 0x1594171c0df017b 0xbb6291800f108a 0x19e42b9c5730051)) (q (w 0x18fc37986ad0be2 0x1a742b945978e2e 0x179c36e86d10c62 0x10ac2cb45738cde) (w 0x2114170856505da 0x3c1ba80870a46 0xbb440780aa85db 0xdd40438379108a)))))) (q (q (q (q (q (w 0x15b2055c00f0a46 0x5343a182ed80e6 0x1bd433c8715032e 0x144086842b040a) (w 0x11ee177884508f6 0x11ec2d0c42b0d8d 0x2114170856505c6 0x3c1ba80870a46)) (q (w 0x10ac37a40ab8156 0x22640cb82e38e86 0x2ac407820503c6 0x148c1ba8845001e) (w 0x20b2007c379010e 0x213c39040ab81ca 0x16a223dc49f08b6 0xb433f45658856))) (q (q (w 0x13fc29d83f3068a 0xe406284f10e46 0xb6177856501ca 0x166c15280e500c5) (w 0x1b3435d86c70cda 0x69c23d80b9005a 0x72c0e381cf00e6 0x8140ce81510296)) (q (w 0xde41ba810303ce 0x1c0a016c51d025a 0x10dc2ec883902a2 0x4b4303861b0b16) (w 0xde428e82a10256 0x46c45881fe8173 0x5440a584a3093e 0x203a08dc12b025a)))) (q (q (q (w 0x81441c81ff0d36 0x4bc095812d0236 0x71c00480f68237 0x4ac09688390296) (w 0x2e428e82a105c2 0x261ba83790236 0x242cd803501ed 0xb8415080b90236)) (q (w 0xdd4007851d005a 0x261bc80870a46 0x1cc0d38577018d 0x167c0e581c70072) (w 0x28c3f0851d0296 0x79c102867103ea 0x6aa007c1f10206 0xd44261806505b2))) (q (q (w 0x1e1c05785db05d2 0x13c427484ff0f3a 0xb601c80dd053a 0x176c1a881a709c1) (w 0x134427f879d0f0e 0x167c06e844c806b 0x13c421586e50e96 0x1f943384035806a)) (q (w 0x1eec17086df006a 0x1b3c375800f0bd2 0x4004860b06ea 0x3e2918379010e) (w 0x4ac41c819d0c99 0x2435e800f025a 0x2629180870002 0x173a007c0e30b79))))) (q (q (q (q (w 0xd62e085cd00b2 0x184c30384990a0d 0xd1c05282a70c22 0x10bc21885f90c06) (w 0xd601a85d080b3 0x7bc1c481610c45 0x200a032c1fd0866 0x1a440328365055e)) (q (w 0x10ac29a868d0d1e 0xbec2f08431085e 0x1a0c00780750602 0x18042de86850d16) (w 0xdec0b980090d0e 0xc319406586ea 0xf3c17e81ce810f 0x11e442140a5827a))) (q (q (w 0x38c06f85b0815f 0x16cc07485d88173 0x104422f40b98172 0x3a62f685ef0be2) (w 0xbbc281845f0da9 0x1b0a07bc43102e6 0x1cc05785cd00ea 0x210c07480f705f6)) (q (w 0x10bc21881730012 0x2be1bd822d0856 0x1b1c2f8807505f5 0x5cc00482ef0ba2) (w 0x2ba074c42b06f6 0x2402c83750932 0x3a2057c37b02e6 0xec3f480350602)))) (q (q (q (w 0x5cc0048059015e 0x8b4215842f0862 0x2405c837b06ea 0xd0a01ac37b02e6) (w 0x7e401a40598dea 0x1b4c043403580ca 0x19b441881d480cb 0x16c40768588810f)) (q (w 0xde401a40af81d6 0x9840b58516806b 0x3de226859a81d7 0xd14366411b886e) (w 0x46c391853b06fe 0xd74324411b8cda 0xa6c1a2839f0e2e 0xe0c1bf842f0856))) (q (q (w 0x58619087230a76 0x5ae06280390b25 0x7be2eb830b0e39 0x1aea0fec37b0931) (w 0x1d43bc426186ea 0xdd42e2866f0bce 0x9842a28739054e 0xa961bd81730012)) (q (w 0x28c226883b0b0d 0xb643f8816a85b3 0x7c2a6839282d7 0x1d426c879700ee) (w 0x1adc37e871d0546 0xd041a2855f0bae 0x14ec1c1837f04de 0x1c8c39384e70ef6))))))) (q (q (q (q (q (q (w 0x46c21b816b09e6 0xc841bd81730012 0xdec0b980090932 0x19b407b8606803f) (w 0x3de170857280ef 0x10ac07485970e49 0x46e1bd81730012 0xdd42af883306d1)) (q (w 0xc04366426f86fe 0x67c02c42d98bae 0x107c30342fd832e 0x10bc17343418b36) (w 0xa9c1bd80f685cf 0x6e411940f786ea 0xd0e1bd81730012 0x111c08d84cf0b65))) (q (q (w 0x241bf83810536 0x111a1a3c37b02e6 0xb5c0d5435d8cbe 0xd4412285db00da) (w 0x16cc2ff85d90986 0x1e1c1ae811b0c36 0x14f427684df0a62 0x8141a385450a76)) (q (w 0x5b40b882e101ee 0x124c3e4874303ea 0xdd41bd81730012 0xa941bf406d8686) (w 0xdec03281f505c2 0x1d40b0884681ef 0x7d440c84c106b2 0x3a208dc37b0932)))) (q (q (q (w 0x5b40b8820506ba 0x126407b811b03fe 0xdd41a1806d086e 0x1b61bd81730012) (w 0xd3c18587570ded 0xeac2f5827b109a 0x1d0c32484c10e9a 0x1b40f181e703ca)) (q (w 0xdec0b9800909a2 0x7d407184c080db 0x1b405c81f109f2 0x1b61bd81730012) (w 0x81207bc19d05ed 0x5860cd811b820e 0xe0c137829b01ed 0x1d4397826e81ef))) (q (q (w 0x171435d81170602 0x24153820d0d3e 0x4bc095837b02e6 0x5ac03b41ab86ea) (w 0xb641a281b484df 0x3de391853b01ee 0x186c2d983010a15 0x6ac07b807704de)) (q (w 0xdd41bd81730012 0xf2c39481ce80ef 0xbbc36a86d7027a 0x9b41188431085e) (w 0x4b410685c50d76 0xdec0b980090932 0xdd403b8437003e 0x7e03681e702c2))))) (q (q (q (q (w 0x52c0a888b10f69 0x209c0e54077825a 0x85441e87b481ef 0x4b408b83d3042e) (w 0x14520d5c12f0256 0x6ac074837b0202 0x7fc1b381730012 0x1b4095812d003e)) (q (w 0x184040410186f6 0x13ac0a781530396 0x4ac0ce8205022a 0x1e3404081c880c3) (w 0x18407441538362 0x7fc1b381010932 0xdec0b98009003e 0x7e036812b025a))) (q (q (w 0x18607280ed0b65 0x1842c580e30b0d 0x7c05c816101d3 0xdec0b9800900da) (w 0x1ebc0e7401f86f2 0x1b342c686ca80db 0xd1441b883a8203 0xdd434386850146)) (q (w 0x3c33485bd0d2e 0x2401a801f0c02 0x16f426d837b02e6 0x5cc0048035003e) (w 0x93c40141ab86f6 0xb9425f831d0812 0xf1c30e84a308d6 0x6ae1bc81aa841b)))) (q (q (q (w 0x1d417d81eb0bc1 0xdd434386850602 0x7c300800f0b7a 0xdec0b98009006a) (w 0xbec0f685e083d7 0x1a14343830100ea 0x3c0f5838906ea 0x5cc00485bd0c02)) (q (w 0x6ac01a801f06f6 0xe5442b41ab86f2 0x1a3c346869103d7 0xcf421784310856) (w 0x1a5c180807506ea 0x180400781ab0b7a 0x5cc0048035003e 0xd400f868506f6))) (q (q (w 0xe74430401f86f2 0x6ae13d854e806b 0xe413682310211 0x219a084c1730b4e) (w 0x4242fe41ed820e 0x9be217851f072e 0xc642f742a583da 0x184a152c2a5085e)) (q (w 0xa9431e42d78632 0xa96313834f0536 0x492177c51f0f9d 0x1f3c13280f10af6) (w 0x5cc14d8627054a 0xa9615a85a6824b 0x133414b842f0f9e 0x8c401980390582)))))) (q (q (q (q (q (w 0x1d429f80c505e6 0x1e042a2873902e6 0x184a179c3830a76 0x494179842f0a3e) (w 0x38c27c4125867e 0x20c09282f78172 0xcf6083882a824b 0xa963fd82a5052d)) (q (w 0x8c415287fb0f9d 0x1e040b9842f05ea 0xcc01c837f0a76 0x151439c8075018a) (w 0xb5a092c12506fe 0x20c17b8125085e 0x10bc18c8710824b 0x192092c125054b))) (q (q (w 0xb8416bc1f503e2 0x1f7217bc37b068a 0x49417b431989fe 0xd0e00f879885ef) (w 0x8321a3c1b10069 0x1f3c1cf8711092e 0x8361bd8173085e 0x178c28981250bfa)) (q (w 0xc040718083003e 0x1ed40de803486cb 0x4fa1b3c61d078e 0x1b64356863f05ee) (w 0xd9c1b4c7170e26 0xeb410683df0856 0xd94071808302e6 0x83600f8301024a)))) (q (q (q (w 0x1b5438282f707c1 0x49403a80e30e12 0x834218801f0602 0x12a43e7420d86ca) (w 0xe4e01d836589a6 0x83600f8173041a 0x1c3c33b80ab0299 0x10bc21587110dae)) (q (w 0x7c0928513073b 0x83403a830101c6 0x16721d5c01f0bc6 0x8c414b82b502d6) (w 0x31417a80330072 0x151429d87390f02 0xfce01c806e82d7 0x7b438d86dd0b5e))) (q (q (w 0x5ac1bf82e105ee 0x1d4071808306f6 0x7c18081250756 0xeac071836885ef) (w 0x10c400f8301024a 0xbde17b842b085e 0x5321b4c01f09a5 0x1c3c33b810900a2)) (q (w 0x1eb41cb85fd0dae 0x5ac1c1842f0536 0x38c041801f086a 0x5361a180750602) (w 0x8341d582f706ca 0xd1c0b5c01f02e6 0xafa106c1730106 0x4fa17bc16b003e))))) (q (q (q (q (w 0x18dc3528705068a 0xf821a1c6d50e12 0x235436b870d073e 0x1c4a1a3c01f085e) (w 0x95e38b86d904ae 0x38c10682f7068d 0x12440b580750602 0x72a0b5c01f02d6)) (q (w 0x83609e83950e66 0x1c8217bc01f0c4d 0x20c0b987cf041a 0x11541ce420d82d6) (w 0xbdc106819d0a26 0x1d418080e3003e 0xa6c137420d82d6 0x7fc05b810705e6))) (q (q (w 0x38c00f819d040a 0x834095812d0602 0x188c1cc40b782d6 0x3c43e7426f825a) (w 0x8341378173016e 0x10bc1a140b782d6 0x95a179c8570862 0x2dc17983958856)) (q (w 0xc04071820d04de 0x178a05bc16b00ea 0x83605b816b803e 0x2dc106803b0299) (w 0x7c0b980b706ca 0x2dc0418152816f 0x53415f8346829b 0x1d418080e3003e)))) (q (q (q (w 0x7c05b8491016e 0xa40fa85e4816f 0x18b434c86bf0cda 0x11120a6c62f0d9a) (w 0x46c3f9420d8332 0xc24165411b8336 0xca41bf806b060a 0x13fc3ce853b0a1a)) (q (w 0x18c278872304d6 0xd140718847107e 0x6bc0a6406b8146 0x1ac03981c9034e) (w 0x1afc33685130d8a 0x38c00f86bb0d9a 0x7c42c2414d8896 0x2dc0a6426b867a))) (q (q (w 0x1ac362414d85ee 0x1aec36686bf0cda 0xbdc22580b700e6 0x1152035c01f0a26) (w 0x28c2c9426f833a 0x31406080390b3a 0x72c09d875c8597 0x54c0a680b700d6)) (q (w 0xed4147406b8106 0x14ec12c837f0a2a 0xd1414d8723107e 0x19b435d8063108e) (w 0x134c25a837b0d9a 0x2dc0718083003e 0x18e0b98861038e 0x18c0a6c42f0d89)))))))) (q (q (q (q (q (q (q (w 0x1ac1978073016e 0xbce0b987ce80c7 0xbde0e4856d0365 0xcba182c6410f69) (w 0x18e03181c900d6 0x1be438e80290be9 0xc2633e86b30c8a 0x1c7436d80ab0b59)) (q (w 0x9c4363432f8cfa 0xd1e096862284e3 0x10c438481fb0e09 0xe0c197853d0f0e) (w 0x210414d84b50812 0x1ed426984490fc6 0x38c00f81cf029e 0x1ac1a3812b025a))) (q (q (w 0x1c84031819d0236 0x18c0358173068e 0x73c0a7851481c7 0xdec03180e3025a) (w 0x722031c06b0106 0x23540a6406b83ba 0x18e03180b7003e 0x38e3e481e50cc9)) (q (w 0x21820fdc1e50f55 0x134a07bc7c901ee 0x4b409e839d8a22 0xeae46a82f2873f) (w 0x107e09b8003023d 0x18c00f87ad0299 0x84c39b4063816e 0x5360d98860816f)))) (q (q (q (w 0x128424481cf029e 0x7c24844338946 0x17642aa8500886f 0x21840d384f903a6) (w 0x7c289861302e6 0x162c0b084f883a7 0xd9a0b0c0b900c2 0xb9418e819d047a)) (q (w 0x1874251820d064e 0x74a11ec4d3078e 0x186c00f851304de 0x9be35387fc83a7) (w 0xdec0b9823d03a6 0x18143078083003e 0x18c40280630bfe 0x18c0418161099e))) (q (q (w 0x6741e587e282c3 0x10bc30941d38256 0x7c0318513064f 0x147c20d889a8797) (w 0x181a20dc30b0c36 0x1f9c20d84bb024a 0xc2c1e58617073e 0x134c03181610c32)) (q (w 0x4960318657003e 0x2e403081ed0b15 0x20140318083024a 0x1eb4193406180c6) (w 0x18c00f80610107 0x18446a832680c3 0x38a030c063003e 0x7c426040638d4e))))) (q (q (q (q (w 0x173a092c5b1067a 0x7d402c4161885e 0x7d43a1430b83e2 0x7c405c433d83e2) (w 0x1cc40eb43cb8982 0x161c08d83ca8837 0xf2e06c820502da 0x149c2d181f10ab5)) (q (w 0x1d2c2d3444581ca 0x19dc38886d70156 0x10bc3e786270b9e 0x18400f81730a26) (w 0x1bcc01485f08897 0x1c5c33c86ad0c7e 0x18740e087b488bf 0x22842a24479878e))) (q (q (w 0x28c1e5837f05ee 0x175c2e283450156 0xd0217bc0610b76 0x10ac22f43418fa2) (w 0xb2c03981c9034e 0xb841bf85450e72 0xdec0b988990206 0xcc05b829888bf)) (q (w 0x1cc18883b5018a 0x724250849f0e72 0x6e40e087af0a8a 0x5b417081ff06fe) (w 0x117c0868205067a 0x11e417b87c906f6 0xd1c00f84d3096a 0xcf405e40b78896)))) (q (q (q (w 0x1f2423c80b701be 0x172a05bc44b068e 0x14ec29e85b109be 0x161c1bf81ed0a8a) (w 0x17141a280ab0796 0x7b62dd85d70ba6 0x19241a583450ead 0xb5e0f881f505ae)) (q (w 0x1ec42ef80990cdd 0xd041b080390186 0xb841bf85450e72 0xd1c1bd832f05ae) (w 0x7c26984b5016e 0x7d422242f78896 0x7b43a582f70a4e 0x12d4225834700c2))) (q (q (w 0x17420f6c01f09a6 0xb5c32542f78856 0xe5408042d783e2 0x14f40e4878700e6) (w 0xb840ff837f0372 0x434102816d05ae 0x18417b837b08be 0x2f4215830a865f)) (q (w 0x2dc0f6832f01be 0xd1c00f84d3096a 0x7d440540b78896 0x170c2f740bd83e2) (w 0xa94386870f0b4e 0x11e405e81ed885e 0x134c25d81610e96 0x112c1a38061003e)))))) (q (q (q (q (q (w 0x1f2419e432f816e 0x2dc19787ce86c3 0x21422640b782e6 0x216051815901ca) (w 0x1b142cd86bb0cda 0x56417f880882b3 0x144c25881fd0e96 0xbe4460801f09a6)) (q (w 0x229c2784159816e 0x3961a280e5089a 0x7d432582ff1031 0x25c016432f83e2) (w 0x19f42d685f50db6 0x195407243958e3a 0x166c36686bb0cda 0xb841ca80e585fe))) (q (q (w 0x12d40fe874b065e 0x230400f84d306f6 0x5641a380b705f2 0x7f4030816083fb) (w 0x19b418c84f08897 0xbfc1a086c50fa2 0x1d2c05e82a11012 0x5641a381fd0896)) (q (w 0x56605b82f91182 0xbda0fec01f0a25 0xcba18cc15900c2 0x7c289834706c2) (w 0xed43ed88488897 0x5cc0e081cf091e 0xbe425084a303fa 0x2dc0ac837b003e)))) (q (q (q (w 0x8140b6881c889b 0xbe4250844d021a 0x113605b83190896 0xb841ca82ff0b41) (w 0x134c225837b096a 0x113405b8159003e 0x11ee17f854688bf 0x7fc3d781450b42)) (q (w 0x434225820502da 0x2dc18c844d08be 0x56417940b782b2 0x10c42e640b7816e) (w 0x144c137415980c2 0x40c447836084df 0x73a18cc1f10f6a 0x1282225c7c90832))) (q (q (w 0x70407b88990112 0x9bc0fe844b025a 0x2dc00f817302b2 0x69c014812481ef) (w 0x175c1e5811b10c2 0x17242da85bf0b76 0x6e4430402980a2 0x66c0cb833d03fe)) (q (w 0x3dc014810d040a 0x2dc03081730f92 0x111419782d68053 0x40c10281f5033a) (w 0x169405586d480a3 0x39421886750e12 0x12d402882e1072a 0x7c1bd84d30a26))))) (q (q (q (q (w 0xa605b802902b2 0x2264028c2370409 0xa439040ab83e2 0x562014c0b702e6) (w 0x37c18440e5816e 0x21640a640f78bea 0x53208dc10d03e2 0x1fcc3fe41258372)) (q (w 0x5cc07281fd0236 0x2dc2fe8029016e 0xa421c83268053 0xd1c01484f8816f) (w 0x11e440240e5816e 0x75c017820a8237 0x1db41628307053e 0x86c1c087ed0aea))) (q (q (w 0x147c2c582a10c12 0x1d7c30986150e96 0x10bc21584df0a62 0x105c2c185790b02) (w 0xd3c08d86190fce 0x2dc30b80e50bb2 0x186c30680610b66 0xa432b80290bfe)) (q (w 0xa2017c16b0053 0xe7c2fe40b783f2 0x7cc26085e30f5a 0x184014801f03ee) (w 0x46e00f87ac81cb 0x66c16741598052 0x20ac2f581f302d7 0x36406f8527040a)))) (q (q (q (w 0x2143cc86da832f 0x1eb4229867d0b5a 0x7c21a803b0e96 0x211c2f34085897a) (w 0x5cc1b241fd89aa 0x394042820b803e 0x12ac17340858052 0x21424980b709a6)) (q (w 0x7c01487ad075a 0x5642fe402f805e 0x2dc0148197005e 0x7c0418028805f) (w 0x23540b04029805e 0xbe0308029003e 0x142446a84791011 0x7c01488d50f9e))) (q (q (w 0x128c2a3406182e6 0x7240a782050112 0x22c43c688dd0e6a 0xbc03081730362) (w 0x18c390402f8052 0x1c1a042c02902e6 0x18401780850862 0xda425c82e6805f)) (q (w 0x7c0f388d50a12 0xeb401784930052 0x4f40a883b8805f 0xda425b85fc80c3) (w 0xb3a017c02f0052 0xbfc10d40858bd6 0x17b42d286c308da 0xa8205bc7090e0a))))))) (q (q (q (q (q (q (w 0x396014802f03ce 0x8140f181e502d5 0x39406f81e70bd6 0x10dc014802f01b2) (w 0x12dc193402f8052 0xa6017802906d2 0x187446d847f0639 0x2f2017c5131182)) (q (w 0x39600f851303a6 0x5d401082a300a5 0x59413981a902ee 0x2c426282c303ae) (w 0x14c43c38245013a 0x1b5c27284ed09be 0x1aa437785ef0b4e 0x14f42e786770e22))) (q (q (w 0x10bc3ac85450a76 0x39405782e106fe 0x126426984b1086a 0x7c01780290a26) (w 0x674405402186f6 0x144c01085fc805f 0x7d42324021803e 0xfbc087405383e2)) (q (w 0xc7412782491006 0x276460861d05ca 0x1aea058c21308c5 0x1b242f286cd06a2) (w 0x81c09f40e58cda 0xf7c319851b0232 0x14c43c380e5096a 0x151429d853d09be)))) (q (q (q (w 0x22041d6849906fe 0x134c04e84b505c2 0x2bc1bd8029003e 0x7c440839f00a6) (w 0xc5a029c0290042 0x276460861d11b6 0x12ec05e849903d9 0x134c029809d073e)) (q (w 0x14e1bd8021003e 0x7c4102819d0299 0x1fcc09240bd81e6 0xa40b980bd0646) (w 0x1b1a010c0530042 0x11c2029c5d10602 0x2f60b98021003e 0x43e2dd83010cd9))) (q (q (w 0x4662d883010bc9 0xa40b980f30155 0x1b62055c0bd0042 0x1ab431f8713027e) (w 0x1e1c07281258856 0x14ec29e84df0a62 0xdec170837f0a8a 0x21c18085c481cb)) (q (w 0x3240e481a70bb6 0x137c3af83810aae 0x2bc26185830b02 0x73c1da8119021e) (w 0x1454250846b0382 0x7c07282f905b2 0x22641d680af0052 0x5cc01080bd068e))))) (q (q (q (q (w 0x21e055837b05c2 0x21c24c81250b41 0xeb426984b505c2 0x2f4010801f06f6) (w 0x1c841ef80ab015e 0x84179802102e6 0x118c0a2830c8043 0xf603f803c810f)) (q (w 0x67c055c42b0a71 0x8407e803d040a 0x812010c01f0052 0x9205ec3610296) (w 0x1dba045c0910116 0x22c18d8205017a 0x118c0d7821d0442 0x3540e481cb0026))) (q (q (w 0x232045c0f900f6 0x6ec10e82210636 0x72400984630366 0x3e418c807b01aa) (w 0x814121876e811b 0x1ec07c808b011a 0x3e403d80d50086 0xa400f837b0042)) (q (w 0x134c22e82f08043 0x22e03f83628087 0x17d438c83510db5 0x272046c67d0e3a) (w 0x18ca048c06311aa 0x1cc28d82d307c2 0x3e4048849900fe 0x134c25c80f305c2)))) (q (q (q (w 0x7c010850901b2 0x276014817306f6 0x1b0437d81a70f81 0x1eac0e486f70da6) (w 0x14ec3ef81e5013a 0x3e4048849906fe 0xb8406c81730a12 0x8400f84d30972)) (q (w 0x24601480f306f6 0xbf205ec07b08e5 0x89c21040e58336 0x43e1ba87fa81fb) (w 0x6da08cc6ed0699 0x8ac462412586e2 0xde10e8036827f 0x20ba08ec12d0239))) (q (q (w 0xec353415987a6 0x5962b887be82c3 0x10620b5c2250789 0x8940a441758f92) (w 0x5de3e488268293 0x4fa08bc03b022d 0x89c01b413f843e 0x5ae10e816a806f)) (q (w 0x9fa052c12d0149 0x37c17d41978ae2 0x37e06f85248337 0x18a08bc12f022d) (w 0x1cc1f041a988f2 0xb841a580650c5e 0x79c0f180d1015e 0x67c25c837b03be)))))) (q (q (q (q (q (w 0x134c0d48499040a 0xdec0148509073e 0x2440f2801f02e6 0x77c06841b78042) (w 0x134c04881b700f6 0x24600f80290042 0x1c2a385c30d71 0xda2003c51b0a86)) (q (w 0x1ae010809d00d6 0x67c3258431016d 0x8140f381e3033a 0x14240d4809103ca) (w 0x840358173003e 0x21420587f880d7 0x16dc02c86490e82 0x27603f81208123))) (q (q (w 0x1f3a024c04901ad 0x1772035c17300d6 0x2de102889903c6 0x1aa06bc137010d) (w 0x86010801f11aa 0x4404e874903c1 0x29c40380d301a2 0x10dc010406b8972)) (q (w 0x2142a88358813b 0x346032862f0696 0x17f20d1c1a3046d 0x6a6179839710ae) (w 0x7c0d4879901a1 0x126407980d9013a 0x7cc1bd802901f2 0x82068c02103ee)))) (q (q (q (w 0x82068c0d10236 0x7cc017411b8416 0x46c3d681f7040a 0xbe010801f01a2) (w 0x4ec24384d70639 0xd1c0e7840d0866 0xec07c837b025a 0x5340fb80d681a3)) (q (w 0x8404e802f01a2 0x840f981730052 0x52c06b814c805f 0x8140f981f7039e) (w 0xa40b9809d005e 0x8400f85e30042 0xbc07f8652805f 0x1e742ac83e6813b))) (q (q (w 0x193c03981fa81a3 0xb8416380d10a52 0x235425c86e30d9e 0x1b9c23686bd0dbe) (w 0x1f4a068c4d30dd6 0xedc36740d7805e 0x19c406b84b50237 0x17a404e84d301a2)) (q (w 0x1b9c23686bd01e6 0x1ba401780ff0dd6 0x3fc35e80f90906 0x144c3ea409d805e) (w 0x3fc0b9809d01a3 0x1eb43ea409d805e 0xbc07f809d02e6 0x171c1f9859e813b))))) (q (q (q (q (w 0x1db42f48103020e 0x19c425a86cf058e 0x36406b88d509a6 0x1bac373846d0d7a) (w 0x46c33841a9805e 0x1f5426988d5096a 0x6a424c81050bd2 0x1b9c374846d02e6)) (q (w 0x27435e860b0dd6 0x1bc36c4105805e 0x185438982ef0072 0x5cc21585d10b52) (w 0x10ac38a411b8b42 0x168418182f68353 0x17fa08dc1a90236 0x134c46a84b50b72))) (q (q (w 0x186c2ec87e70c26 0xa9403786dc8353 0xf2423680390bae 0x173c158810880df) (w 0x6de21783970bfa 0x1c242f6872b0b99 0x21220ddc7c70daa 0xf0411883bd0562)) (q (w 0x1c9c3bd849505ea 0x74e0b982cb09e6 0x1714163876d0bad 0x74c03a87f10b62) (w 0x6dc46a84b50376 0x6a4037843109a6 0xefa037c11b085e 0x209442481d387f2)))) (q (q (q (w 0x1c1438682b109a6 0x9b41188431085e 0x185c2d585d30072 0x1be08d817300de) (w 0x12d423783b70b89 0x10bc2e784d311aa 0x16c42e985d708da 0x402037c06f0606)) (q (w 0x1aec27883490f0e 0x134c46a84b50682 0x181c2f2842f0d8a 0x1be03781018d9a) (w 0x1e1c46a84b50119 0x1c3c26984ff0f3a 0x1d4062842f09e2 0x16b42ea86cb0072))) (q (q (w 0x44c088806f0c32 0x27406c81050216 0x3160b980d0811b 0xdf2068c08d005e) (w 0xe41a4826d0432 0x1b5c33b830300ea 0x1c4438586c50c26 0x1c3c2e785ef0b4e)) (q (w 0x10ac28986270a12 0x23404e80d9085e 0x34408881130216 0x20e04e8083011b) (w 0x422068c7ad0dc5 0x173c36282b10606 0x1f3c1cb85fd0e1e 0x4443d6842f02e6))))))))) (q (q (q (q (q (q (q (q (w 0xbc21780d10226 0x20c046809d01b2 0x1d4a041c08d0bc6 0x102437086e502b2) (w 0x1314218842b034e 0x137c2bc849f0bb6 0x1db429b853108d6 0x1b3c17082c7048a)) (q (w 0x3cc2f484d3096a 0x235433886e70dd6 0xb5411e408d805e 0x10c421586e10dca) (w 0x1a843e48173011a 0x1af404180d7005e 0xec326408d805e 0x3140178083011a))) (q (q (w 0x704225408d805e 0xb61a4802c813b 0x12d43e386750daa 0x17b4308870900c6) (w 0x5cc39085fd0b4a 0x2302031c4310926 0x184c36281b705f2 0x10bc25281730f9e)) (q (w 0xf1c13b88c081a3 0x4163e486050c2a 0x19e42f8802d0db1 0xd9c19c87170b52) (w 0x34446a84b5020a 0x10ac2698063023a 0x42c24980d902e6 0x3fc04184a50226)))) (q (q (q (w 0x20c0b98393011a 0x1b5c04b802c80c7 0x184c2f785a70cee 0x10bc28986270e22) (w 0x54c089810b0926 0x23425280ff00c6 0x854230402d8106 0x18c2f1802c8107)) (q (w 0x18e21486e4805b 0x18c37086a1010d 0x7943b34087805e 0xedc2f4408d8ec2) (w 0x12d40f880d18d9e 0x8140b680d70fc2 0x19c43b086eb08da 0x21c269802f011a))) (q (q (w 0xbc37486bd0dce 0x2dc2694087805a 0x416242831e816f 0x5cc05b4109871a) (w 0x68c44c40b7805a 0x5cc05b802d040a 0x46e1a886d8816f 0x2d407d80550409)) (q (w 0xf4055405580f6 0x166201ec02d016e 0x1e5c1948073012a 0x105c2bc87810a62) (w 0x1943178349058e 0xd2c32484c10c96 0x2160f381e3010a 0x3ec00680550049))))) (q (q (q (q (w 0x1d8403d8037016a 0x7940358084801b 0x141202ac00d0ec2 0x94c124811f0776) (w 0xac408482270292 0x1d3409b843109fa 0x8140b6800d0ec2 0x4c3a7406b805a)) (q (w 0xac4084408580fe 0x1ac0f880ab87d6 0x21c016803d001a 0x2d63e5810480d7) (w 0x4a205bc3570c3d 0x7fc1588109043a 0x814042816d016e 0xf402a806b001a))) (q (q (w 0x1622006c02d010e 0x37414e403d81c2 0x16bc36e85f70072 0x7c407240398c36) (w 0x1db444c82050be2 0x1d9433c8347058e 0x1c5c36387130db2 0xeac21587210e2a)) (q (w 0x16ca02ac02d02e6 0x7c4325406b8a32 0x5cc1778054810f 0x1764073806e80ab) (w 0x342d9858b09f2 0x2de02a802d0ec2 0x1bc03580db0079 0x31a01ec0b7001a)))) (q (q (q (w 0x14bc39c84df0746 0x147c367864f0146 0x12642e3867100ea 0x1af430587d5011a) (w 0x13e40d4406b82e6 0xe32037c6070c2e 0x2d615e819f016a 0x89c124800305d5)) (q (w 0x7c427e82b10212 0x2aa05bc0b503ea 0x2dc01e870f0a3e 0xbc0b9806b016a) (w 0x1540168761001a 0x147c068403d885e 0x1f84236867103e2 0x1b9c37587d5011a))) (q (q (w 0x1ae3b086e90d7a 0x1d840f188d50b6d 0x130a046c20502da 0x1e3c19f823109de) (w 0x2ae23682b10716 0x2ac01c84e30db9 0x40406e85e48073 0x2ac15240b58b36)) (q (w 0xbe403981350072 0x1f40128093061e 0x7fc0df80370486 0x8140b6806b011a) (w 0x1bc05a8173005e 0x1d2c0168761085e 0xe60068055007a 0x148409f839b0f5d)))))) (q (q (q (q (q (w 0xe4358870d045e 0x1f40128093061e 0x7fc09a81bf0486 0x23401b874b0ec2) (w 0xbc102816d00d6 0x154217803d02e6 0x8d42bc4025805a 0xcfc1ab84c300ca)) (q (w 0x13f415882f90716 0x20641a586490e82 0xcfc1ca403783e2 0x1c3c158838b0a3e) (w 0x1ac0468037004a 0x1d2c102806f02da 0x1543b0842f007a 0xb40178173001a))) (q (q (w 0x96017864c801b 0x1dc09b81ab08b1 0x5b43e4849303c6 0x4b40a887b4806f) (w 0x73c001826a8073 0x129401a403d83fe 0xd40588290806b 0x218424f8145076a)) (q (w 0xf40dc81c10f5e 0x1f240b980251132 0x81401c803702da 0x127a01ac00d005a) (w 0xf60dc81c102b2 0xf43da83c70299 0x81401b8039006a 0x360168173001a)))) (q (q (q (w 0x340f981e900a1 0x7cc0fb82e3005a 0x1eb44054035801a 0x7cc01a81f70ec2) (w 0x11c2006c02d001a 0x16da01ac00d02e6 0x1e3c0b6839b0f5e 0xe2c24281970576)) (q (w 0x1bc407e84fd0562 0x10bc06285fd0d56 0xbc01a85130ec2 0x342f1800d005a) (w 0x409c839c801b 0x1a016c00d025a 0x18d43ae854705fe 0xf609c8792806b))) (q (q (w 0x1b94028c4290dc1 0x1ae0a1859080ab 0x1c5a037c4290685 0x1e1c0378713082e) (w 0x1de170837f0a7a 0x18542e8807504ad 0x36403b80f300de 0x19c2037c2710932)) (q (w 0x9c2046c66d05fe 0xbfc138407780ee 0xec42f4407780ee 0x1af437386cf0ce2) (w 0x1ba03bc0770dd6 0x1be1cc83df01e2 0x19ba049c0971075 0x15a43c0800b01e2))))) (q (q (q (q (w 0x1fc4181846d0786 0x19fc33d86790cea 0xe6433e85bb0cda 0x1b0c07881ba8157) (w 0xe6421487050c22 0x1e1c078811a8163 0x223427884ff0f3a 0x174419c86150be2)) (q (w 0x1c4c38b86c70b52 0x2ae05583990162 0x2c638a84290e0d 0x12dc0f2815f0135) (w 0x1de0788076816b 0x2de1ef839901b2 0x7c40fa806f0fc1 0x2d405880b70206))) (q (q (w 0x1442037c3990e02 0x2de0a184d30f5e 0xb4006800100de 0x79405a848c80df) (w 0x2ac05840c583c6 0x2ae1cc8701018a 0x3160a187b7070d 0x3fc08980ab0002)) (q (w 0x80c037810b0222 0x1b12016c00d005a 0x32432d406f85b6 0x198c09c87c50302) (w 0x712063c2030ae2 0x60401f81db0102 0x45433181390f8a 0x3400080c70ae2)))) (q (q (q (w 0xfe0f38203005a 0x76c0e283f10069 0x15c433181390302 0x79c101810d0002) (w 0xd6016800d007e 0xc9201fc56b02c9 0x1e2c006800107ee 0x4323800d0002)) (q (w 0x5c42b140c7801a 0x60c1fb87ea81a3 0x3440a08115008a 0x7fc0dc803f018e) (w 0x4101816502e2 0xb401a87f3001a 0x10f41578022818f 0x93433983f7051e))) (q (q (w 0x14440c0801302c6 0x7d41ad81390f8a 0x15c4063810703e2 0x405b83990406) (w 0x8e016800d006a 0x4c003c0070c69 0x50400340c7830a 0x25c4104007818e)) (q (w 0x1cc2fd86210a86 0x7140ab80330026 0x18d2063c181030a 0x31c0a0875d08f6) (w 0x5c40ff81b9000e 0x3e408187f302ca 0x405b8023021a 0xb40068203006a))))))) (q (q (q (q (q (q (w 0x209432f83f4800f 0x76c0e283f1049a 0x4e43f1818107aa 0x79433180b7007a) (w 0x15c407f81110216 0xcac22440238326 0xfdc00988250cbe 0xada01ac181030a)) (q (w 0x152c10e82250f96 0x197c224839b07b6 0x5c401f80350ae2 0x8c05b87f302ca) (w 0x44407f80010326 0x3401680070216 0x15fc17f8274800f 0x24432587410232))) (q (q (w 0x2d427a80590fc2 0x8140f2818d03c6 0x8e0e880010732 0xe5c1f6888f0b21) (w 0x23540a187b709a6 0xb40f38022805b 0x8e0068001000e 0xe6402a80af00ed)) (q (w 0x64438080b107be 0x1ac1d28788806b 0x1df4305403d831a 0x1da048c2a10b3e) (w 0x2c41ef80910732 0x7fc121807b0e02 0x6440c4803d006a 0x10a408c4035840a)))) (q (q (q (w 0x7c4048c05900ef 0x6240c680350163 0x1dc1854035807a 0xd4102407783e2) (w 0x1c00680010046 0xd600680008047 0x5b40f1818d0121 0x8140038035005a)) (q (w 0x13416e402d800e 0x401e80850f66 0x6440558023001a 0x34000803d031a) (w 0xf40c4818d0162 0x14e2011c00d0002 0x90c03e85050852 0x1dc0c4819103fe))) (q (q (w 0xb4000803d031a 0x8140038023001a 0x19740004023800e 0x340038023005b) (w 0x8e2898700800f 0x1b3203bc139080d 0x21a042c6eb05fe 0x21e102818d0312)) (q (w 0x8c01e814306a9 0x3428480010a26 0x11f401f403d800e 0x9a2048c1930fe6) (w 0x2ae3f1803f029e 0x64c05581f50121 0x144c00685090002 0x732048c007007a))))) (q (q (q (q (w 0x50c0c283f10086 0x6043db81210326 0x24400081930286 0x1e003803d001a) (w 0x36236839108a1 0x20a201ec1f50fc1 0x25c0ea4043825a 0x2ae24880068123)) (q (w 0x2c600387ad0e01 0x1fda046c08d0cf9 0x10c1ad40b58852 0xae42b881f30bc6) (w 0x2ac05880350326 0x10c03540ab800e 0xd42f18491072e 0x2c600380ab0f5a))) (q (q (w 0xefc0c28015024d 0x50c0f9835b0f6e 0xe5c1d380350326 0x134c2f184c9073e) (w 0x1c05587ad0162 0x560078600800f 0xd6346842d0d1d 0x2ae282842d0a91)) (q (w 0x602058c2590a59 0x32431440b78272 0x18442168612818f 0x37612f831281a3) (w 0x3861088213051d 0x3961d383a90885 0xca206ec21301b9 0x211c29980e78146)))) (q (q (q (w 0x171c3fa860a81e3 0x208c10240e981d2 0x3ee0ca818481f3 0x20a07ec0110fdd) (w 0x39406e4083842e 0x3761b782b10ace 0x8141c28171088d 0x6bc0d540e58332)) (q (w 0x41612084668203 0x127c1e980e50202 0x1dfa072c4b10926 0x42614b81078036) (w 0x43620a8405088d 0x154a071c0e30ff9 0x207c07080dd102e 0x3760b5836f0562))) (q (q (w 0x7240e387910101 0x7940b087c90ec6 0x25e04b80c28223 0xa4c1df83fb072d) (w 0x46620e828a8187 0x9a08dc4a3000d 0x5e4061402784aa 0x50439d40c382f6)) (q (w 0x48607e8080823f 0x1a2209fc2670531 0xb1c18a4149803e 0xb720a6c4d10582) (w 0x4cc1c441538006 0x1a0c0348135025e 0x4be0d381d880d3 0x46425183d30711)))))) (q (q (q (q (q (w 0xf92015c0690056 0x2042034c8ed0036 0x2a08cc4d10382 0x2e18083830f0a) (w 0xa5414b82490875 0x5660a085388267 0x4429c415f8396 0xd4c348415f82be)) (q (w 0x1bd40c281c7035a 0x5660ac815f0d5e 0x812007c00f0d11 0x1dac0484037806e) (w 0xae295802a8123 0x28c41f80b11145 0x1ae4009817e8163 0x1d220afc16d02d2))) (q (q (w 0xf5c0f482a90442 0x440d8816110e2 0x7942a7416b8946 0x5ae3e481ad02d6) (w 0x4720bdc7c90f4d 0x584390411d83d2 0x4760d8817b023a 0x5ec08e871f0939)) (q (w 0x8fa008c01102d6 0x1ed41ec822504a6 0x153a08ec1ad0362 0x44312416b8316) (w 0x94445b80788023 0x134c15f84ad0c66 0x6c428d8073034e 0x14141c887490442)))) (q (q (q (w 0x146c3a481c30f6e 0x5ee16980cf0362 0x33c0bd88d50a91 0x1cec32840118022) (w 0x2ae28280ab0862 0x2aa0bdc0090101 0x443a481c30f6e 0x84c10882988023)) (q (w 0x440ed80fc8157 0x54007860a81fb 0x9740158708801f 0x1439084310222) (w 0x3f43e484d100fa 0x1fc2fe81b10732 0x57400140158022 0x76c04d400387a6))) (q (q (w 0x1ed4001811d0256 0x6b42fe8015097a 0x441cc87c909a2 0xe07e80010362) (w 0x1b9c35e80790d9d 0x560d881a7003e 0x54326842b00a5 0xdd403e800100e6)) (q (w 0xefc1de838f078e 0x70c07e83710006 0xafc001c0110032 0x7e14d800a802b) (w 0x6400988d5027d 0xe00880150006 0x4614b83850f99 0x55417282550639))))) (q (q (q (q (w 0x5da00ac4a3093e 0x153c3de81cb0f56 0xe00181ad0362 0x1af436782e107d1) (w 0x1af2015c6eb06ee 0x1b3c17087bb0f3e 0x182c1ba86e70dd2 0x1ba437385c70056)) (q (w 0x7a40d881a70042 0x199c004800103ce 0x102c006402b83b6 0x1ac04d86ed0b6e) (w 0x19241a5874d0356 0x360d384d10a9e 0x564006818d016d 0x1932006c1ad0362))) (q (q (w 0xac00680010042 0x360f481e503b6 0x34249827b0005 0x1d0a006c1e503d2) (w 0x202010c1e30272 0xbc3dc402b8196 0x8400685410c6a 0x8600681c703ca)) (q (w 0x3401086a304b5 0x860c98570801b 0x58a029c18d00ed 0x4e40c084070e8a) (w 0x8b203bc4d1031a 0x7cc03b874306ea 0x1e600681f703f2 0x4e40218083080d)))) (q (q (q (w 0x132c0f98743031a 0x20e1d484d103ee 0x1b6a03cc00d00f2 0xde41ba86190c72) (w 0x12641bf85450e72 0x36408185d50d96 0x19f404f8345010e 0x21e03c871d001a)) (q (w 0x1ad407b81a704b5 0x21e0068079010e 0x21e04383790c31 0xa8204dc19104f9) (w 0x6440dc81c900f6 0x27e06c82050ee2 0x27c057809b0171 0x7c40fa80b48137))) (q (q (w 0x16403580d9093a 0x7c40fa802d0e9a 0x406c849d0136 0x10c23b840680b3) (w 0x10e268818d0272 0x8437a87550169 0x10c3a68743074e 0x1ae03d856c8043)) (q (w 0x69c0d785db0be5 0x3041f1861680f7 0x137c03d81c900e6 0x151429e82c70e72) (w 0x1d7417f837f0ed2 0x72203dc7ed09a2 0xb1c039871b035e 0x17dc36687690336)))))))) (q (q (q (q (q (q (w 0x1fb403d80850c36 0x21c0f8873f00d6 0xde430d406b80f2 0x7c42fb407b8126) (w 0xdfc2a2873900f6 0x1ee2eb81ef0d9a 0x151439c82ed108d 0x464364408586fe)) (q (w 0x20c43b482c10eae 0xc8404381f1008e 0x46430b404780d6 0x17643b483510582) (w 0x14c42a284df0fda 0xdfc29e87870a76 0xbfc042837903e2 0x84035807b008e))) (q (q (w 0x403c808700b2 0x7c41704047801a 0x1e40108321008e 0x82023c00d0002) (w 0x34000807903e2 0x19ec163866c80d7 0x177c17482c10232 0x14ec298802100d6)) (q (w 0x11c33f834506fe 0x34000807900b2 0x841bc85fe8043 0x11c046800d008e) (w 0x340464021801a 0x2fc01987fe808f 0x1ae04c80bb0fe2 0x1ac39f874907c5)))) (q (q (q (w 0x26417482c70cf6 0x19ac26881f50bbe 0x19b42a287390a7a 0x11c1bf853b0a62) (w 0x164010867f068a 0x11e006800100f2 0x62410280cd0ffd 0x8402385ff00d7)) (q (w 0x1f62023c00d0002 0x13440a18701051a 0x1ec0b4818080f7 0xdcc068407b8312) (w 0xa241468447021a 0xdcc037408589a2 0xa6c17f810d088e 0x21dc1c0837f04b2))) (q (q (w 0x13c4391879d0a76 0xcc26880850e8e 0xde40c4808700f6 0x7d4170406f8ffe) (w 0x11c190807900de 0x403c80590042 0xdd43374021801a 0x1a7c0c48386808f)) (q (w 0x59421486d880b3 0x10c02c86d502e2 0x7d404d40598312 0x1e41ba805880df) (w 0x5cc02cc021001a 0xb840da815e80f7 0x7dc03781f506ea 0x186a03dc07b001a))))) (q (q (q (q (w 0x21633f85f7012e 0xbe404782010945 0x82444d80710386 0x5d4107846b08fe) (w 0x45422387d90afa 0x114144828d05c2 0xcc0a1808506ea 0x5c43ff806f0302)) (q (w 0x81441a806b02d2 0x3426881f703ea 0x1ec0c4812b0262 0x18a02cc17300b2) (w 0x1ffc3708289088e 0x1a840c4838702e2 0x32c32f405980b2 0xb40c984470112))) (q (q (w 0x18e0b9840d0942 0x18d2035c8470501 0x55c097406f8e7e 0x1c60a086810a82) (w 0x28c038806f0055 0x1ac27884ff0d9e 0x364065860b00e6 0xae1ba800d0ce2)) (q (w 0x814372878900a1 0x14636f8173005a 0x1f84028802b0ad9 0xae02c86a100a6) (w 0x14621483750db1 0x8402883750da9 0x1460c9802b02e6 0x179a029c37503f9)))) (q (q (q (w 0x1c8c29d833b06ea 0x206c17f82a700a6 0x8406c804704c2 0xac0b9800d010e) (w 0x15b403981f303e2 0x18c21e8660808f 0x4541148031081a 0xf440448027063a)) (q (w 0x11c0d0840d0942 0x15b4065812d00b2 0x7043d781f1106a 0x1cfc09440278406) (w 0xc601381430f6e 0x11e1ee84750471 0xf3418e87db0185 0xefc1fd80470942))) (q (q (w 0x4c00c82630f06 0x4b400680810242 0x1e840d781bd0326 0x6442b680cb0062) (w 0x9c0a187b7070e 0x1e242068050804f 0xb410287af0382 0x9e0b98135004e)) (q (w 0xb601380590fad 0x84018c37500c9 0x9c24e8173005a 0xc2023c02b00b2) (w 0x3403c80210086 0x9c015805902e6 0x33c08180808043 0x20c0ff88350396)))))) (q (q (w 0x63409c87c500ee 0x9c0238021005a 0x5ec010c00d00b2 0x88c3e58424804f) (w 0x127c3da847f063a 0x9c0e5814f0946 0x9ec3a180210012 0xa43e940278926)) (q (w 0x127c3da845b00ce 0x40e481cb029e 0x152015c00d0042 0x20401540298052) (w 0x9ec3a18009004e 0x340ff80f30926 0x278042 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,9298280534813705658540),(3,16644817089),(4,123160269013145),(5,284755528844462396549617623062),(6,123160269168827),(7,1008911880251703329),(8,72543740508636459119542414),(9,1171591),(10,75264192569163952254402712),(14,891808944158212231),(15,517493696617681101193253953558),(16,123160269168815),(17,133606770786526),(18,131956429299759),(19,41875732741880701597953321149079494790),(20,8855473106453135605807),(23,12952805423),(26,15705358528),(27,1135044008248565920),(28,1135044011536818345),(29,139104932995265),(30,8265010638717283704928),(31,623996742093032377854448730280),(36,999886538786652295),(43,16980467937),(48,127008761061545),(51,8707921672963121168558),(52,41377110008946353102589952448674455694),(54,16241868966),(69,10738720903),(72,1292565532004048925),(78,76171514217785311083937978),(80,34760011924706101771681818),(82,1139547610426065065),(85,14899765390),(88,4503185185586073581129473714282518),(94,10671546392),(98,15503589551),(99,873794545783136407),(107,128657894416431),(110,9187564041576979849392),(111,3579078221848289452046),(112,14899871939),(113,9187568546273970995368),(114,5091501378409574595391632447316161),(115,12765561280206010277919),(116,1008893188151312417),(117,1094503917571096749),(120,27808651527885493341773846),(124,1121515067424448672),(125,1085463728604979342),(128,1094473127285817464),(130,9003105606939157668018),(131,1630343),(132,122059750490247),(135,129207314727054),(139,9187564022883134308521),(141,127558248759489),(143,1058448728514478215),(145,138005152481459),(146,123709823656081),(147,13020536966),(148,13020602502),(153,8412715218239430983822),(155,107214464712872),(163,1035923583082487942),(164,123160269160495),(166,604182447245213543775353888851),(169,68915929865478614002499726),(176,1121529364297031849),(179,1026919682966642856),(181,72846193157825370428661928),(187,76171514204273412018692263),(208,16712007861),(213,810746350761476216),(217,133053390684339),(233,9261323997921844707494),(245,1094507216374653097),(262,132506721984685),(263,15705358563),(281,11946672280),(291,75566534722570091492491406),(305,1053944579131490446),(316,1008911880251637793),(317,1876088),(342,129207314808974),(356,1053944579131293831),(360,15503581334),(367,1433759),(368,1135030266030686301),(373,67103057725954976705020038),(386,1135044011537268886),(410,126458401448070),(419,133056410632361),(429,8412526042313250930856),(430,72846488287706254392131736),(431,106664440488106),(433,87971601760391),(437,23021338347661456369450488416168370940874252107932),(459,16242262243),(460,16242229475),(464,132506252296327),(471,97867676196999),(473,1094503917571063974),(475,37783212025546253091168285),(493,1117020816129196200),(512,15436611758),(513,1062978720112394410),(518,1121530463741853863),(519,7121285480151480852614),(525,194067762069530),(527,1026919682631073959),(529,29319698112917294823981078),(530,1135039063399170220),(544,70428415494721391773728902),(549,76171514204273412018749620),(551,75869282762882199049191454),(554,9298280541963685331113),(561,1589382),(568,133606770720942),(578,1013431976244936864),(583,1135041812513849524),(584,16980361403),(588,136354475475033),(594,136904298733721),(595,132506722246832),(614,129207382008018),(618,10551803340134145040406),(622,3514655),(623,3547451),(635,9187577552375861838018),(637,11141324935),(647,1085492868750647490),(649,16309379294),(673,10470080540),(686,8633913992795529773225),(688,76472970675214403706912936),(695,15503999111),(696,16175112368),(702,1121530463741403303),(706,810742502202335366),(711,1121530463741403286),(782,136905574195431),(786,1572998),(789,999913478230827143),(793,14630830170),(794,15033483360),(801,8412584591307564245134),(806,131956428505135),(807,103372086810108639601950742),(809,126458870366255),(812,8892389110399601385596),(815,8892271984371414827160),(832,96218677297287),(912,16108011694),(923,68916963049800270660255886),(924,3547423),(926,136905372786861),(927,11745304711),(929,125356406571176),(936,11879653526),(941,999895335282401434),(944,132504104542368),(953,8412728729038447321282),(954,111063963394207),(957,3449175),(965,96768768688287),(966,16308985991),(967,68917073707744515891708064),(970,96217939001494),(973,2048225),(976,15503605935),(978,1121524407836917846),(980,126457260597382),(983,1482918),(986,1135044011537268916),(993,114362766712991),(996,2040037),(997,132505715417264),(999,16108044462),(1001,128657893621807),(1002,128657894260832),(1008,1008905284121591904),(1013,1035949973643051142),(1017,138550948733084),(1023,11745468558),(1024,96218677321870),(1030,134705208270944),(1033,123709554950289),(1034,67103463612887336456732814),(1059,10551947470165694996502),(1068,106114214789265),(1071,15503376519),(1072,126455783997608),(1094,10551929440373620023313),(1100,8855306445777454497936),(1118,9187505488733100589209),(1130,15772401851),(1132,136905506881717),(1142,9187564044322335940742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x45c00a83cf0051 0x3cc01380050276 0x24006800103fe 0x124c13d87430042) (w 0x19c3e940058406 0x116c18e8223084a 0x71c24f847f005e 0x1d840a581510072)) (q (w 0x400280f9040a 0x1d0c0108009001a 0x1c82002c49304f6 0x34052803b0042) (w 0x124c13d8743000a 0x211c03a86bc800b 0x9e2158000802b 0xd72014c0210dca))) (q (q (w 0x8140fa817106f2 0x8400480290332 0x84000802f000a 0xa6017860a800b) (w 0xae06c885901d1 0x9601080250001 0x17a2016c1eb068d 0xa406d802b007a)) (q (w 0x242e3800106f2 0xb4329402b8042 0x943f0842f0dc6 0xb600680210002) (w 0xa0c03a80eb0c9d 0x105422384990d7a 0x66421887d50dc2 0x54279877b005a)))) (q (q (q (w 0xde401483750d9e 0x19c40128001000a 0x8400485c7001a 0x84000802f0056) (w 0x5624d8104800b 0x134a012c1e9006d 0x115c014c79b0042 0x6f40d581f702ee)) (q (w 0x7242c782d10272 0xae00384930396 0x8a016c55d06b5 0x131c04e4023818a) (w 0x314011806d0afa 0x1cda011c029000e 0x1104109811b066a 0x122c00387c90fd6))) (q (q (w 0x15f40bc817d0896 0x1b400380170286 0x5f424486428053 0x1f24014806d0afa) (w 0x12043214029800e 0x4040e3857d02fa 0x8c0c681890052 0x1c3e484930056)) (q (w 0x2ac00b81268047 0x127c1da80108053 0x1612008c0070942 0x5c0a580298052) (w 0x12d41db86d88057 0x1c4c33c87170f4a 0xc621587cf0be2 0xa600b813d0051))))) (q (q (q (q (w 0x1ed408584af0fa5 0x4ac0a784c703fe 0x8140148861081a 0x401780070056) (w 0x2262014c4d30386 0x4609681c10022 0xacc09281331025 0x4421586e50226)) (q (w 0x1f24014812d028e 0x5c000802f000e 0x2264064804e8023 0xa63908017027a) (w 0xae01781130c69 0x81402d80e10251 0xa400b80010056 0x5b42c240378022))) (q (q (w 0xdc0158859040a 0x400b80110052 0xa604884d48023 0x46008847100d9) (w 0xae102814b1131 0xe14250846b0061 0x401582eb0216 0xed40a283ad0f36)) (q (w 0x7242898177060a 0x440e587cf00ae 0x12143c74031800e 0xc201bc1130566) (w 0xed401b802b01fe 0x144c0bb8305079a 0x72c3e487cf00ae 0x193400380110392)))) (q (q (q (w 0x460118001005e 0x144c22e80e501ad 0x134c09184a10366 0x440e387af000e) (w 0x70430e88608047 0x1cf42c2402b8372 0xc60e48861002e 0x144c25882ab00d1)) (q (w 0x23b407184470026 0x6ac106873d02e2 0xc624984d30062 0x1f240188199083d) (w 0x401180070056 0x144c22a40238022 0x8c0ce800702c2 0xec00340238022))) (q (q (w 0x1582011c0110046 0x11414b402b83ee 0x2243d4865f022a 0x7241e882df0942) (w 0x6840e081f10282 0x31410287af0372 0x150a018c0070326 0x181419b863301be)) (q (w 0xdb410a86a10152 0x2c201bc311117a 0x19ac350869f00e6 0x11fc22b850f0392) (w 0xe625d82e1089e 0x12c4247822106bd 0x100c01b84a10072 0xa6c1558285050e)))))) (q (q (q (q (q (w 0xcc025844706ba 0x5a43ff81710f16 0x134c018835b03ea 0x3142b8802b000e) (w 0xc60c9820501b2 0xb42898161000d 0x15c4018812d0256 0x104401640318326)) (q (w 0x64c2b8812d0fe6 0x1f2c125836a805b 0x104c27b83db044a 0xac422384a70ae2) (w 0x134c00a84ba8067 0x83c01f80dd0942 0xd6c0dc81c10066 0x111c0b8802d0056))) (q (q (w 0xac4253810b01c2 0x15c410280c50062 0x4600880230326 0xa407881a70299) (w 0x1b3c2f482e101b6 0x1af40f881f300ea 0x20341bc83750c16 0x2401786710b8e)) (q (w 0xdc401080050002 0x3424840058022 0x342694009800a 0x71c0a787b48023) (w 0x7940ee81e30fc2 0x44259800d000e 0x140048001005e 0x4e40a0840e8023)))) (q (q (q (w 0x440f28003038e 0x3400480070f92 0xdc40034003800a 0x77411940078006) (w 0x134c01280ff094a 0xc1b88005000e 0x3b405e83628007 0x1606c859504f2)) (q (w 0x1e3c680030c49 0x1d6a004c2ff06fd 0xde4024400d86f2 0x5609b81528023) (w 0x2052010c18f02d5 0x1341bc82950c56 0x1e54063800c8047 0x134164400d8d06))) (q (q (w 0xe02012c00d014e 0x61c34481570836 0xa6c00d833f0ee6 0x94156810f099a) (w 0x134345868301b2 0x340538669012a 0x640878262804b 0x941b18017802e)) (q (w 0x1894026800d014e 0x1a0c0638794801b 0x1a342148690804b 0xffc16683988053) (w 0x98c014843f0a1e 0xa6411d801b030a 0x3419883330046 0x1a2c34180a70c4a))))) (q (q (q (q (w 0x36012804d06f2 0x35405380170c49 0x1341bc800d01a6 0x1a240028624801b) (w 0x5e39f8462800b 0x2004201816f0349 0x1d440d24023809a 0x35402f802302b6)) (q (w 0x8e001804d06f2 0x522012c4b5048d 0x94343402b86e2 0x1a4c00f8292805b) (w 0x8ec1df83b307f6 0x1d421380290d1e 0x1a4400b85bd001e 0x5043408185032a))) (q (q (w 0x180434486870002 0xde41b883750292 0x5e02080030d06 0x25401284270d1d) (w 0xc0400584230d0e 0x1cc03e85bd001e 0x1a2405d86830d16 0x217c014400b8006)) (q (w 0xad415986910016 0x5c02082970536 0x2e00186930c4a 0xa421880fb0001) (w 0x41c005400f8d1a 0x2e00186850c4a 0x10411d801b001d 0x1a4400e8026801f)))) (q (q (q (w 0x3c14b82b500ba 0x10400586010116 0xc3428625002e 0x3e289868e8017) (w 0x1a4200dc4fb0b79 0x3c00182b5084e 0x4240018625002e 0x18940208685002e)) (q (w 0xaa005c00b0006 0x12c164400f8006 0xc217868e802f 0x7400b8000803b) (w 0x4200bc0030c4a 0x254051860100fe 0x2cc05640118006 0x99403f808b0f2a))) (q (q (w 0xeba00ec0030c4a 0x22340ec85bd034e 0x55c001873909be 0x840308028803f) (w 0x1a4c23481af002a 0x14dc19682c1058e 0x4400e8601003e 0x9941fd83fd0d0e)) (q (w 0x19a42ca868b04b2 0x1a040ad804b030a 0x5c00186250282 0x1374446801a802b) (w 0x16540d381d90a02 0x50434081570cd2 0x196200dc0030c4a 0x1a4a00ec33f068a))))))) (q (q (q (q (w 0xb1c34a82f911b2 0x74073800906fe 0x6941d08689000a 0x16001868b02ce) (w 0x140c787a10051 0x165400f85450036 0x56c02581850cd2 0xc31281410d02)) (q (w 0x1a4a002c015002e 0x144c180801d0142 0x63c2de868902ce 0x2b401180ef01ea) (w 0x1f0c3ca82310476 0xde403f808b0eea 0x5040c286810d16 0xc34386250096))) (q (q (w 0x7c29b80048013 0x165434380090c02 0x18940a086810cd2 0x1600a80170006) (w 0x180400c801b0399 0x504002800d021e 0x5c00186250096 0x254008802c800b)) (q (w 0x1400186830d16 0xc33486250096 0xc2004005802e 0x134c0e982988013) (w 0x3c00481450476 0x5c00280130002 0x2352002c0030c4a 0x2c0028001001e)))) (q (q (w 0x47a000c0030d0a 0x1431280010096 0x600186850016 0xc1cb856f0069) (w 0x2c0028001000e 0x186850c4a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  intro h31 h32 h55 h61 h69 h73 h91 h92 h94 h95 h103 h107 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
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
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u94 Z1552 94),(R Z2748 u119 119),(R Z3966 u32 32)⟩,⟨(R (R Z560 u73 73) u107 107),(R u98 Z1950 98),Z2995,(R Z4065 u32 32)⟩,⟨Z814,Z2230,Z3595,Z4153⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2459 u47 47) u64 64),Z3878,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z159,(R u98 Z1732 98),Z2802,Z3986⟩,⟨Z633,Z2028,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4086⟩,⟨(R u82 (R u65 Z862 65) 82),Z2276,Z3690,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1229,(R u34 (R u18 Z2560 18) 34),Z3910,Z1229⟩⟩,⟨⟨(R u103 Z333 103),(R u34 Z1802 34),Z2904,Z4010⟩,⟨(R (R Z747 u31 31) u47 47),Z2064,(R (R (R Z3199 u30 30) u61 61) u64 64),(R Z4117 u107 107)⟩,⟨(R u91 Z960 91),Z2330,Z3762,(R u91 Z960 91)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2647,Z3927,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z402,(R u103 Z1881 103),(R Z2959 u123 123),Z4030⟩,⟨Z782,(R u98 Z2151 98),Z3341,Z4135⟩,⟨(R Z1070 u69 69),Z2370,Z3847,(R Z1070 u69 69)⟩,⟨(R Z1499 u95 95),(R u55 Z2701 55),(R Z3946 u32 32),(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 (R u1 Z1663 1) 34),Z2753,Z3971⟩,⟨Z598,(R u103 Z1993 103),Z3004,(R Z4070 u32 32)⟩,⟨Z818,Z2241,Z3632,Z4157⟩,⟨Z1210,(R Z2484 u128 128),Z3896,Z1210⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1739 98),(R u63 (R u55 Z2811 55) 63),Z3991⟩,⟨(R (R Z665 u69 69) u73 73),(R u103 Z2039 103),(R u127 Z3152 127),Z4093⟩,⟨(R u82 Z903 82),(R (R Z2299 u47 47) u61 61),Z3718,(R u82 Z903 82)⟩,⟨(R Z1256 u27 27),(R u98 (R u82 Z2586 82) 98),Z3914,(R Z1256 u27 27)⟩⟩,⟨⟨(R u103 Z344 103),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4016⟩,⟨Z755,Z2077,(R u94 Z3212 94),(R Z4121 u107 107)⟩,⟨(R u18 Z985 18),Z2339,Z3769,(R u18 Z985 18)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2679,Z3932,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),Z1905,(R Z2964 u123 123),(R Z4050 u32 32)⟩,⟨Z790,(R u98 Z2160 98),Z3452,Z4139⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2377,Z3858,(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u94 Z1530 94),Z2710,Z3952,(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 (R u65 Z1689 65) 98),Z2781,Z3975⟩,⟨(R Z616 u92 92),(R u103 Z2006 103),Z3017,(R Z4075 u32 32)⟩,⟨Z822,Z2265,Z3639,Z4161⟩,⟨Z1216,Z2499,Z3900,Z1216⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1746,(R u63 (R u55 Z2824 55) 63),Z3997⟩,⟨(R Z695 u30 30),(R u103 Z2045 103),(R u127 Z3162 127),Z4098⟩,⟨(R u82 Z910 82),Z2320,Z3733,(R u82 Z910 82)⟩,⟨(R u91 Z1274 91),(R u55 Z2606 55),Z3918,(R u91 Z1274 91)⟩⟩,⟨⟨Z353,(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),Z4021⟩,⟨(R Z773 u95 95),(R (R Z2114 u73 73) u107 107),(R u127 Z3255 127),Z4125⟩,⟨(R u82 Z1009 82),Z2356,Z3820,(R u82 Z1009 82)⟩,⟨Z1447,Z2690,Z3936,Z1447⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u34 Z1918 34),Z2971,Z4056⟩,⟨Z805,(R Z2192 u47 47),Z3462,Z4144⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u127 (R u103 Z2416 103) 127),Z3863,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 Z1538 94),Z2732,Z3957,(R u94 Z1538 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z1719 34),Z2789,Z3979⟩,⟨Z622,(R (R u103 Z2010 103) u119 119),(R (R Z3096 u59 59) u64 64),(R Z4081 u107 107)⟩,⟨Z830,Z2269,Z3661,Z4165⟩,⟨Z1223,Z2538,Z3905,Z1223⟩⟩,⟨⟨Z308,(R u103 Z1779 103),(R u55 Z2862 55),Z4006⟩,⟨(R u94 Z716 94),Z2052,(R u127 Z3166 127),Z4102⟩,⟨(R u91 Z948 91),Z2325,Z3756,(R u91 Z948 91)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R Z2642 u119 119) u123 123),Z3922,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z387,Z1852,Z2946,Z4026⟩,⟨Z777,(R u34 Z2126 34),Z3323,Z4129⟩,⟨Z1038,Z2363,Z3835,Z1038⟩,⟨(R (R Z1473 u31 31) u61 61),Z2696,Z3940,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z530,(R u98 Z1937 98),Z2990,Z4061⟩,⟨Z809,Z2223,Z3559,Z4149⟩,⟨Z1156,(R u127 (R u103 Z2428 103) 127),Z3873,Z1156⟩,⟨(R u94 Z1542 94),Z2743,Z3961,(R u94 Z1542 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u94 Z1646 94),(R Z2749 u119 119),Z3967⟩,⟨Z565,(R u103 Z1986 103),Z2997,(R Z4066 u32 32)⟩,⟨Z815,Z2233,Z3596,Z4154⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2460 u47 47) u64 64),Z3879,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z189 u66 66),(R u98 Z1735 98),Z2804,(R Z3987 u32 32)⟩,⟨Z634,Z2029,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4090⟩,⟨(R u82 (R u65 Z864 65) 82),Z2281,Z3691,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1231,(R u34 (R u18 Z2561 18) 34),Z3911,Z1231⟩⟩,⟨⟨(R u103 Z335 103),(R u34 Z1810 34),(R (R Z2906 u119 119) u128 128),Z4012⟩,⟨(R (R Z748 u31 31) u47 47),Z2065,(R (R (R Z3200 u30 30) u61 61) u64 64),(R Z4118 u107 107)⟩,⟨(R u91 Z961 91),Z2331,Z3763,(R u91 Z961 91)⟩,⟨(R u91 Z1381 91),Z2652,(R Z3929 u107 107),(R u91 Z1381 91)⟩⟩,⟨⟨(R u1 Z408 1),Z1886,(R Z2960 u123 123),Z4031⟩,⟨Z784,(R u98 Z2154 98),Z3385,Z4136⟩,⟨(R Z1074 u69 69),Z2371,Z3848,(R Z1074 u69 69)⟩,⟨(R u94 Z1527 94),(R u55 Z2703 55),Z3948,(R u94 Z1527 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 (R u1 Z1666 1) 34),Z2755,Z3972⟩,⟨(R Z612 u92 92),(R u103 Z1997 103),Z3007,(R Z4072 u32 32)⟩,⟨Z819,Z2242,Z3633,Z4158⟩,⟨Z1212,(R Z2485 u128 128),Z3897,Z1212⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1740 98),(R u63 (R u55 Z2815 55) 63),Z3992⟩,⟨(R (R Z666 u69 69) u73 73),(R u103 Z2040 103),(R u127 Z3153 127),Z4094⟩,⟨(R u82 Z906 82),(R (R Z2300 u47 47) u61 61),Z3719,(R u82 Z906 82)⟩,⟨(R Z1259 u27 27),(R u98 (R u82 Z2587 82) 98),Z3915,(R Z1259 u27 27)⟩⟩,⟨⟨(R u103 Z345 103),(R u98 Z1828 98),Z2912,Z4018⟩,⟨Z757,Z2088,(R u94 Z3221 94),(R Z4122 u107 107)⟩,⟨(R u82 Z997 82),Z2341,Z3773,(R u82 Z997 82)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2680,Z3933,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1906 34),Z2965,Z4052⟩,⟨Z792,(R u98 Z2161 98),Z3456,Z4140⟩,⟨(R u82 Z1109 82),Z2380,Z3859,(R u82 Z1109 82)⟩,⟨(R u94 Z1532 94),(R u55 Z2712 55),Z3954,(R u94 Z1532 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 (R u65 Z1692 65) 98),Z2782,Z3976⟩,⟨(R Z617 u92 92),(R (R u103 Z2007 103) u119 119),Z3071,(R Z4076 u32 32)⟩,⟨Z823,Z2266,Z3641,Z4162⟩,⟨Z1217,Z2511,Z3902,Z1217⟩⟩,⟨⟨Z300,Z1754,(R u55 (R Z2829 u39 39) 55),Z3998⟩,⟨(R u94 Z700 94),(R u103 Z2046 103),(R u127 Z3163 127),Z4099⟩,⟨(R u82 Z912 82),Z2321,Z3735,(R u82 Z912 82)⟩,⟨(R Z1286 u73 73),Z2623,Z3919,(R Z1286 u73 73)⟩⟩,⟨⟨Z378,(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),(R Z4023 u107 107)⟩,⟨(R Z774 u95 95),Z2117,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4126⟩,⟨(R u82 Z1012 82),Z2357,Z3821,(R u82 Z1012 82)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z2691,Z3937,(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z512,(R u34 Z1924 34),Z2972,Z4058⟩,⟨Z806,(R (R Z2193 u47 47) u59 59),Z3463,Z4145⟩,⟨Z1129,(R u127 Z2418 127),Z3864,Z1129⟩,⟨(R u94 Z1539 94),Z2733,Z3958,(R u94 Z1539 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 (R Z1729 u2 2) 34),Z2793,Z3980⟩,⟨Z625,Z2011,Z3111,(R Z4082 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2270 u107 107),Z3663,Z4166⟩,⟨Z1225,Z2539,(R Z3907 u107 107),Z1225⟩⟩,⟨⟨(R Z323 u39 39),(R u103 Z1791 103),(R u55 Z2865 55),Z4007⟩,⟨Z724,Z2054,Z3175,(R Z4114 u107 107)⟩,⟨(R u91 Z951 91),Z2326,Z3758,(R u91 Z951 91)⟩,⟨(R u82 Z1322 82),(R Z2643 u119 119),Z3924,(R u82 Z1322 82)⟩⟩,⟨⟨Z389,Z1872,Z2947,Z4027⟩,⟨Z778,(R u34 Z2137 34),Z3327,Z4131⟩,⟨Z1053,Z2367,Z3837,Z1053⟩,⟨(R u94 Z1478 94),Z2697,Z3942,(R u94 Z1478 94)⟩⟩,⟨⟨(R u91 Z544 91),(R u98 Z1942 98),Z2991,Z4062⟩,⟨Z810,Z2224,Z3561,Z4150⟩,⟨Z1158,Z2435,Z3874,Z1158⟩,⟨(R u94 Z1545 94),Z2745,Z3962,(R u94 Z1545 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2750 u119 119),Z3968⟩,⟨Z590,(R u103 Z1988 103),Z3001,(R (R Z4068 u32 32) u107 107)⟩,⟨Z816,Z2236,Z3613,Z4155⟩,⟨(R (R Z1180 u95 95) u119 119),Z2479,Z3881,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1736 98),Z2805,(R Z3988 u32 32)⟩,⟨Z648,Z2031,(R (R Z3123 u92 92) u128 128),Z4091⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2297 u47 47) u61 61),Z3697,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1234,(R u98 (R u82 Z2577 82) 98),Z3912,Z1234⟩⟩,⟨⟨(R u103 Z336 103),(R u34 Z1811 34),(R (R Z2907 u119 119) u128 128),Z4013⟩,⟨(R (R Z749 u31 31) u47 47),Z2070,(R (R (R Z3201 u30 30) u61 61) u64 64),(R Z4119 u107 107)⟩,⟨(R u91 Z963 91),Z2332,Z3764,(R u91 Z963 91)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),Z2670,Z3930,(R (R (R u91 Z1388 91) u92 92) u95 95)⟩⟩,⟨⟨(R u1 Z414 1),(R u103 Z1892 103),(R Z2961 u123 123),Z4032⟩,⟨Z786,(R u98 Z2157 98),Z3399,Z4137⟩,⟨(R u18 Z1082 18),Z2374,Z3849,(R u18 Z1082 18)⟩,⟨(R u94 Z1528 94),(R u55 Z2704 55),(R Z3950 u107 107),(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 (R u1 Z1668 1) 34),Z2767,Z3973⟩,⟨(R Z614 u92 92),(R u103 Z1999 103),Z3015,(R Z4073 u32 32)⟩,⟨Z820,Z2261,Z3635,Z4159⟩,⟨Z1213,(R Z2486 u128 128),Z3898,Z1213⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1742 98),(R u63 (R u55 Z2817 55) 63),(R Z3995 u107 107)⟩,⟨(R (R Z669 u69 69) u73 73),(R u103 Z2042 103),(R u127 Z3154 127),Z4095⟩,⟨(R u82 Z907 82),(R (R Z2302 u47 47) u61 61),Z3722,(R u82 Z907 82)⟩,⟨(R u91 Z1262 91),Z2594,Z3916,(R u91 Z1262 91)⟩⟩,⟨⟨(R u103 Z346 103),(R u98 Z1829 98),Z2922,(R Z4019 u32 32)⟩,⟨Z759,Z2096,(R u94 Z3222 94),(R Z4123 u107 107)⟩,⟨(R u82 Z999 82),Z2343,Z3794,(R u82 Z999 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2681,Z3934,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨Z460,(R u34 Z1911 34),Z2966,(R Z4054 u107 107)⟩,⟨Z795,(R u98 Z2163 98),Z3458,Z4142⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2381,Z3860,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u94 Z1534 94),(R u55 Z2716 55),Z3955,(R u94 Z1534 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 (R u65 Z1694 65) 98),Z2783,Z3977⟩,⟨Z618,(R (R u103 Z2008 103) u119 119),(R (R Z3092 u59 59) u64 64),(R Z4077 u32 32)⟩,⟨Z825,Z2267,Z3644,Z4163⟩,⟨Z1218,Z2525,(R Z3903 u32 32),Z1218⟩⟩,⟨⟨Z302,(R Z1769 u39 39),Z2859,Z4000⟩,⟨(R u94 Z703 94),(R u103 Z2047 103),(R u127 Z3164 127),Z4100⟩,⟨(R u82 Z914 82),Z2323,Z3737,(R u82 Z914 82)⟩,⟨(R u18 Z1297 18),Z2630,Z3920,(R u18 Z1297 18)⟩⟩,⟨⟨Z385,(R u98 Z1840 98),(R (R Z2938 u59 59) u61 61),Z4024⟩,⟨(R Z775 u95 95),(R u34 Z2122 34),Z3317,Z4127⟩,⟨(R Z1021 u92 92),Z2358,Z3823,(R Z1021 u92 92)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z2692,Z3938,(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z519,(R u98 Z1932 98),Z2978,Z4059⟩,⟨Z807,(R (R Z2195 u47 47) u59 59),Z3465,Z4146⟩,⟨(R u55 Z1133 55),(R u127 (R u103 Z2422 103) 127),Z3866,(R u55 Z1133 55)⟩,⟨(R u94 Z1540 94),Z2734,Z3959,(R u94 Z1540 94)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1730 98),Z2794,Z3981⟩,⟨Z628,Z2025,(R (R Z3118 u123 123) u128 128),Z4083⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2271 u107 107),Z3665,Z4167⟩,⟨Z1226,(R u34 (R u18 Z2551 18) 34),Z3908,Z1226⟩⟩,⟨⟨Z331,(R Z1796 u107 107),Z2897,Z4008⟩,⟨Z725,Z2057,Z3177,(R Z4115 u107 107)⟩,⟨(R u91 Z952 91),Z2328,Z3759,(R u91 Z952 91)⟩,⟨(R u82 Z1323 82),(R (R Z2645 u119 119) u123 123),(R Z3925 u32 32),(R u82 Z1323 82)⟩⟩,⟨⟨Z397,(R Z1875 u39 39),Z2956,Z4028⟩,⟨Z779,(R u98 Z2145 98),Z3337,Z4132⟩,⟨Z1058,Z2368,Z3840,Z1058⟩,⟨(R u94 Z1480 94),Z2699,Z3943,(R u94 Z1480 94)⟩⟩,⟨⟨(R u91 Z546 91),(R u98 Z1943 98),Z2992,Z4063⟩,⟨Z811,Z2228,Z3589,Z4151⟩,⟨Z1161,(R (R Z2456 u47 47) u64 64),Z3875,Z1161⟩,⟨(R u94 Z1546 94),Z2746,Z3963,(R u94 Z1546 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1659,(R Z2752 u119 119),(R Z3970 u107 107)⟩,⟨Z596,(R u103 Z1991 103),Z3003,(R Z4069 u32 32)⟩,⟨Z817,Z2240,Z3620,Z4156⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2482 u128 128),Z3895,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1737 98),(R u63 (R u55 Z2808 55) 63),Z3990⟩,⟨Z660,(R Z2034 u39 39),(R u127 Z3151 127),Z4092⟩,⟨(R u82 Z902 82),(R Z2298 u47 47),Z3716,(R u82 Z902 82)⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),Z3913,Z1235⟩⟩,⟨⟨Z343,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4014⟩,⟨(R (R Z750 u31 31) u47 47),Z2076,(R u94 Z3210 94),(R Z4120 u107 107)⟩,⟨Z966,Z2333,Z3767,Z966⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2678,Z3931,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1903 u69 69),(R Z2962 u123 123),Z4033⟩,⟨Z788,(R u98 Z2158 98),Z3434,Z4138⟩,⟨(R u82 Z1103 82),Z2375,Z3854,(R u82 Z1103 82)⟩,⟨(R u94 Z1529 94),Z2706,Z3951,(R u94 Z1529 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 (R u1 Z1669 1) 34),Z2776,Z3974⟩,⟨(R Z615 u92 92),(R (R u103 Z2005 103) u119 119),Z3016,(R Z4074 u32 32)⟩,⟨Z821,Z2262,Z3637,Z4160⟩,⟨Z1215,Z2488,Z3899,Z1215⟩⟩,⟨⟨(R u1 Z213 1),(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2821 55) 63),(R Z3996 u107 107)⟩,⟨(R Z694 u30 30),(R u103 Z2043 103),(R u127 Z3161 127),Z4096⟩,⟨(R u82 Z909 82),Z2310,Z3724,(R u82 Z909 82)⟩,⟨(R u91 Z1265 91),(R u55 Z2600 55),Z3917,(R u91 Z1265 91)⟩⟩,⟨⟨(R Z347 u69 69),(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),Z4020⟩,⟨Z768,(R (R Z2112 u73 73) u107 107),(R Z3224 u128 128),Z4124⟩,⟨(R u82 Z1000 82),Z2345,Z3816,(R u82 Z1000 82)⟩,⟨Z1414,Z2682,Z3935,Z1414⟩⟩,⟨⟨Z497,(R u34 Z1916 34),Z2968,Z4055⟩,⟨Z804,(R (R Z2191 u47 47) u59 59),Z3460,Z4143⟩,⟨(R u82 Z1115 82),(R u127 Z2411 127),Z3861,(R u82 Z1115 82)⟩,⟨(R u94 Z1536 94),Z2731,Z3956,(R u94 Z1536 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R u65 Z1695 65) 98),Z2787,Z3978⟩,⟨Z621,(R (R u103 Z2009 103) u119 119),(R (R Z3094 u59 59) u64 64),(R Z4078 u32 32)⟩,⟨Z827,Z2268,Z3651,Z4164⟩,⟨Z1222,Z2537,Z3904,Z1222⟩⟩,⟨⟨Z305,(R u103 Z1778 103),(R u55 Z2860 55),Z4005⟩,⟨(R u94 Z713 94),Z2051,(R u127 Z3165 127),Z4101⟩,⟨(R u82 (R Z916 u66 66) 82),Z2324,Z3741,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1303 18),(R (R Z2641 u119 119) u123 123),Z3921,(R u18 Z1303 18)⟩⟩,⟨⟨Z386,(R u98 Z1841 98),Z2945,Z4025⟩,⟨(R Z776 u95 95),(R u34 Z2125 34),Z3321,Z4128⟩,⟨Z1023,Z2359,Z3833,Z1023⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z2693,Z3939,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z525,(R u98 Z1936 98),Z2989,Z4060⟩,⟨Z808,(R (R Z2196 u47 47) u59 59),Z3467,Z4148⟩,⟨(R u55 Z1145 55),(R u127 Z2424 127),Z3868,(R u55 Z1145 55)⟩,⟨(R u94 Z1541 94),Z2736,Z3960,(R u94 Z1541 94)⟩⟩⟩,⟨⟨⟨Z158,(R u98 Z1731 98),Z2795,Z3982⟩,⟨Z631,Z2026,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4084⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2273 u107 107),Z3670,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1228,(R u34 (R u18 Z2557 18) 34),Z3909,Z1228⟩⟩,⟨⟨Z332,(R u34 Z1800 34),Z2901,Z4009⟩,⟨(R Z746 u47 47),Z2063,(R (R Z3198 u61 61) u64 64),(R Z4116 u107 107)⟩,⟨Z953,Z2329,Z3760,Z953⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R Z2646 u119 119) u123 123),Z3926,(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z399,(R u103 Z1880 103),Z2958,Z4029⟩,⟨Z781,(R u98 Z2148 98),Z3339,Z4134⟩,⟨Z1064,Z2369,Z3841,Z1064⟩,⟨(R u94 Z1483 94),Z2700,Z3945,(R u94 Z1483 94)⟩⟩,⟨⟨(R u91 Z555 91),(R u98 Z1948 98),Z2994,Z4064⟩,⟨Z813,Z2229,Z3591,Z4152⟩,⟨(R Z1176 u95 95),(R (R Z2458 u47 47) u64 64),Z3876,(R Z1176 u95 95)⟩,⟨(R u94 Z1551 94),(R Z2747 u119 119),Z3965,(R u94 Z1551 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
