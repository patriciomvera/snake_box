import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2526287 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136349643374616) (lf 141838208024582) (lf 141838208024582)) (lf 4362477585) (lf 5436465225) (lf 138005018599635)) (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (lf 101717107859607) (lf 12617996333166656897046) (lf 139105067245789)) (node (lf 14563877015) (lf 35738221977629) (lf 6241820701) (lf 3506479)) (node (lf 127005875314855) (lf 1646665) (lf 13282160193960348811304) (lf 3424615))) (node (node (node (lf 11208417415) (lf 113261912113206) (lf 11208417415) (lf 11208417415)) (lf 1080961228892078224) (lf 132505178546321) (lf 13724936103172250435636)) (node (lf 12013707411) (lf 35737953542169) (lf 66526426882133) (lf 1720445433782452286)) (node (lf 120409073885339) (lf 139101174472885) (lf 1135028616360984732) (lf 3277117)) (node (lf 12416589993) (lf 1663051) (lf 68727060930605) (lf 3506547))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 133602945163411) (lf 133605361361107) (lf 66528306077753)) (node (lf 30238247673875) (lf 136901614297241) (lf 136903762043033) (lf 3285391)) (node (lf 14832345243) (lf 96718788228421268288241712) (lf 1585318752055656528) (lf 3342663)) (node (lf 4094009387) (lf 7315628109) (lf 909391) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 133054732320846) (lf 112711552966797) (lf 112711552966797)) (lf 16443154611) (lf 5973385237) (lf 1121530463204868280)) (node (lf 12282159251) (lf 103916399648923) (lf 138003407855819) (lf 3490077)) (node (lf 10537345169) (lf 56630687899719) (lf 13208364209916567142438) (lf 3539287)) (node (lf 3288686631) (lf 100949364644900102929465414) (lf 132506722107568) (lf 1179664)))) (node (node (node (node (lf 9799024774) (lf 105563585773596) (lf 9799024774) (lf 9799024774)) (lf 35737416572945) (lf 7583965261) (lf 1126034063570518226)) (node (node (lf 11879456911) (lf 138553901154406) (lf 11879456911) (lf 11879456911)) (lf 101167352135830) (lf 119311441748167) (lf 139104664395965)) (node (lf 7969822186296669536392) (lf 68723570810909) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 126456052375686) (lf 7047094345) (lf 132506789404841) (lf 3309929))) (node (node (node (lf 22541666230281) (lf 1490998) (lf 22541666230281) (lf 22541666230281)) (lf 63225610018867) (lf 50033618231379) (lf 139104664576213)) (node (lf 12013756563) (lf 66524816023593) (lf 66526426882121) (lf 8658067569)) (node (lf 14698111115) (lf 9298023808194401697948) (lf 778319) (lf 3440961)) (node (lf 15637749897) (lf 120410416455883) (lf 139104396091565) (lf 3375481))) (node (node (node (lf 13624254603) (lf 119859653066816) (lf 13624254603) (lf 13624254603)) (lf 1089973376620322962) (lf 120410953375891) (lf 13872528070710125199416)) (node (lf 47832447000599) (lf 136902151184537) (lf 977398781112287384) (lf 3449251)) (node (lf 1269903) (lf 12953559225) (lf 1585337443753328720) (lf 3440975)) (node (lf 3288702989) (lf 15906480331) (lf 62129856716849) (lf 3473791))) (node (node (node (lf 1140973575) (lf 126458199326806) (lf 1140973575) (lf 1140973575)) (lf 16443220149) (lf 16443416787) (lf 16846315739)) (node (lf 14429642887) (lf 846779546229620890) (lf 9224371956933029675210) (lf 3227941)) (node (lf 434221) (lf 118211393167559) (lf 127558852821190) (lf 3490139)) (node (lf 7449436199) (lf 114912858300615) (lf 64329148555315) (lf 138548129792016)))) (node (node (node (node (lf 1543626759) (lf 126454307012636) (lf 1543626759) (lf 1543626759)) (lf 132504104607917) (lf 7583965201) (lf 1126033512673722546)) (node (node (lf 7674638247921714299016) (lf 2064508) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953558581) (lf 999917878962176198) (lf 1139548160517701820)) (node (lf 50029725442059) (lf 106115557187757) (lf 121510733389981) (lf 3522871)) (node (lf 7046766631) (lf 14564270279) (lf 136905372803241) (lf 3342701))) (node (node (node (lf 92918464454791) (lf 105565599039546) (lf 92918464454791) (lf 92918464454791)) (lf 11289920813158069854226) (lf 63228026216531) (lf 136905641074869)) (node (lf 10182981059645284720658) (lf 106115288719541) (lf 8120901705) (lf 1056889)) (node (lf 8043618171440365453450) (lf 4362592315) (lf 14967070935) (lf 3547567)) (node (lf 3959775243) (lf 113263389532298) (lf 138554573168812) (lf 3506553))) (node (node (node (lf 11476885643) (lf 133053792796736) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 981902380739747986) (lf 136905641238713)) (node (lf 10268893331) (lf 9150418326558640242840) (lf 1794139) (lf 3383707)) (node (lf 10403111055) (lf 630857) (lf 1982691) (lf 3244369)) (node (lf 12684992683) (lf 15906611405) (lf 111225898279995991998988336) (lf 85771570872336))) (node (node (node (lf 9731956875) (lf 136353804124246) (lf 9731956875) (lf 9731956875)) (lf 31339772796951) (lf 14564368533) (lf 2072701)) (node (lf 1253401) (lf 9224218816401005428890) (lf 9224362949183415074970) (lf 3162407)) (node (lf 1482925) (lf 118210990497927) (lf 127008761233574) (lf 3408225)) (node (lf 11142328850567661961230) (lf 999913480378728646) (lf 1666395641519685682) (lf 105563317338136)))) (node (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 132503030800529) (lf 132505178595529) (lf 66528306159669)) (node (node (lf 3422740499) (lf 136355683172466) (lf 3422740499) (lf 3422740499)) (lf 66524816023607) (lf 999917878962077846) (lf 1056831)) (node (lf 12550643867) (lf 139100906021045) (lf 1135028616763703500) (lf 3391803)) (node (lf 11879653543) (lf 15638077641) (lf 1117020816129196200) (lf 3506545))) (node (node (node (lf 1138699) (lf 126456320278586) (lf 1138699) (lf 1138699)) (lf 102816485367955) (lf 12470512453668838203410) (lf 1135041812513849524)) (node (lf 954862087250813074) (lf 106115288719513) (lf 136903762043093) (lf 1056833)) (node (lf 33537050976269) (lf 516155) (lf 1827031) (lf 3293509)) (node (lf 11544125578) (lf 6241755211) (lf 7584211023) (lf 3375485))) (node (node (node (lf 95117487743115) (lf 119860592590926) (lf 95117487743115) (lf 95117487743115)) (lf 7852236853) (lf 6241820755) (lf 136905574121656)) (node (lf 12282175639) (lf 11584834534455804051498) (lf 12765570287405265141786) (lf 3277077)) (node (lf 1581213) (lf 1745101) (lf 57731273252903) (lf 3408215)) (node (lf 15906250925) (lf 61028331806795) (lf 132506789224625) (lf 113259361976336))) (node (node (node (lf 13892722831) (lf 131956025983066) (lf 13892722831) (lf 13892722831)) (lf 11437260579666835849238) (lf 1761367) (lf 14020102025498824900700)) (node (lf 10330573011789929414664) (lf 35738222026797) (lf 6241869901) (lf 3359023)) (node (lf 3691307015) (lf 127008023044231) (lf 66527500755017) (lf 3514795)) (node (lf 4362477613) (lf 999913480378695822) (lf 138005152948403) (lf 126454038577176))))) (node (node (node (node (node (lf 1138823) (lf 138548666662936) (lf 1138823) (lf 1138823)) (lf 7583834161) (lf 7583965263) (lf 138005018599603)) (node (node (lf 10035389090457605750796) (lf 131956831289446) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 100617327796375) (lf 12617996333166656798742) (lf 139105067245757)) (node (lf 119307280507017) (lf 68723839311925) (lf 8389369933) (lf 3522863)) (node (lf 127005875298439) (lf 5436416071) (lf 13282196222757367775272) (lf 3457383))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 1080969475564863632) (lf 941365585509941392) (lf 139104933028083)) (node (lf 10403111059) (lf 66524816023605) (lf 5973401673) (lf 2056415)) (node (lf 12550627475) (lf 139101174472877) (lf 1826911) (lf 3350935)) (node (lf 15637815465) (lf 50033081294923) (lf 1639371844329504812) (lf 3309941))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (lf 837769598330101906) (lf 120410819158163) (lf 66528305946681)) (node (lf 47830433718291) (lf 136902151184565) (lf 136903762026649) (lf 3293443)) (node (lf 14832607389) (lf 11806492703664705601592) (lf 1585337443887579224) (lf 3162443)) (node (lf 3020251149) (lf 7315496973) (lf 1974385) (lf 3383707))) (node (node (node (lf 918820095555379338) (lf 136353267253326) (lf 918820095555379338) (lf 918820095555379338)) (lf 12685090997) (lf 7852499029) (lf 16980599027)) (node (lf 14429642899) (lf 138001394393267) (lf 120410684874907) (lf 3522845)) (node (lf 12953297049) (lf 56630687948871) (lf 128108608643239) (lf 3211609)) (node (lf 3288686607) (lf 100949364644900102929465358) (lf 1085497268139327664) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 62126769446953) (lf 5436448785) (lf 1126034063570518194)) (node (node (lf 14026940559) (lf 1966192) (lf 14026940559) (lf 14026940559)) (lf 101167352037526) (lf 119311441748119) (lf 1139548161054703836)) (node (lf 1269787) (lf 68723570745373) (lf 139103053766869) (lf 3424567)) (node (lf 1384489) (lf 7047159881) (lf 136904835915977) (lf 3342697))) (node (node (node (lf 40133852274697) (lf 131953610063926) (lf 40133852274697) (lf 40133852274697)) (lf 32439284424723) (lf 63227757764691) (lf 139104664576181)) (node (lf 14161240211) (lf 66524816023577) (lf 66526426882073) (lf 1056893)) (node (lf 14698373275) (lf 9298023808194401632412) (lf 6376087639) (lf 3473729)) (node (lf 8560118009301034123400) (lf 113813212455051) (lf 132507057627309) (lf 3408249))) (node (node (node (lf 10403045515) (lf 126456722931776) (lf 10403045515) (lf 10403045515)) (lf 1482805) (lf 133605092909203) (lf 13872528070710125068344)) (node (lf 47832446984211) (lf 136901614182553) (lf 1117012018962530456) (lf 3482023)) (node (lf 1826971) (lf 12953559217) (lf 1859683) (lf 3457359)) (node (lf 7315267629) (lf 13758980237) (lf 62129454063665) (lf 3506559))) (node (node (node (lf 5301739535) (lf 1753174) (lf 5301739535) (lf 5301739535)) (lf 9002857885867424759956) (lf 14295916693) (lf 16846315707)) (node (lf 14429905047) (lf 1126003273486450858) (lf 8191345281055680184474) (lf 3260709)) (node (lf 160532187676712) (lf 127007486189767) (lf 127558852821158) (lf 3244381)) (node (lf 7449436175) (lf 122609573945543) (lf 64329148424243) (lf 85772107743256)))) (node (node (node (node (lf 2617368583) (lf 1277980) (lf 2617368583) (lf 2617368583)) (lf 132503030833297) (lf 101553901283135817486237712) (lf 2007157)) (node (node (lf 1204243) (lf 133057014022256) (lf 1204243) (lf 1204243)) (lf 31339772813337) (lf 8191327264458147414166) (lf 1139544861982818492)) (node (lf 50031738724379) (lf 106115557187741) (lf 139103053766813) (lf 3211577)) (node (lf 3825606697) (lf 15638012103) (lf 136904835670185) (lf 3375473))) (node (node (node (lf 900803498022609030) (lf 113262180548666) (lf 900803498022609030) (lf 900803498022609030)) (lf 102816619602099) (lf 63227757748243) (lf 139104664330421)) (node (lf 99516339626131) (lf 101717107974297) (lf 5973286937) (lf 8658034753)) (node (lf 1286173) (lf 4362592311) (lf 14967070927) (lf 3178821)) (node (lf 1342104577746755594) (lf 119860459298954) (lf 131957301805228) (lf 3539321))) (node (node (node (lf 13624369291) (lf 136352327729216) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 1089988771796639890) (lf 136905641107641)) (node (lf 100615582834835) (lf 9150449853405299277976) (lf 12765570287955625001034) (lf 3293449)) (node (lf 122056126677134) (lf 178126521466952) (lf 1892455) (lf 3162451)) (node (lf 15906218155) (lf 15906480269) (lf 111225898279995991730552880) (lf 100065222246416))) (node (node (node (lf 113809185431691) (lf 138552827412566) (lf 113809185431691) (lf 113809185431691)) (lf 31339772698647) (lf 16443482325) (lf 68727329366077)) (node (lf 48932092846103) (lf 1126002723126591642) (lf 9224371956382669815962) (lf 3162411)) (node (lf 12081004712) (lf 127008023109831) (lf 1908841) (lf 3440993)) (node (lf 11142328850567661928462) (lf 8191291231262545068174) (lf 1666395090623021106) (lf 113259898847256)))) (node (node (node (node (lf 10134610055) (lf 138548935098396) (lf 10134610055) (lf 10134610055)) (lf 132504104607889) (lf 114912858284177) (lf 68727329415221)) (node (node (lf 5570224147) (lf 138554706460786) (lf 5570224147) (lf 5570224147)) (lf 31339772715033) (lf 999917328870719638) (lf 909407)) (node (lf 14698127515) (lf 103916399599773) (lf 995415378645057692) (lf 3440955)) (node (lf 12416524455) (lf 15638143177) (lf 1117024664621220008) (lf 3359091))) (node (node (node (lf 2885787659) (lf 1523770) (lf 2885787659) (lf 2885787659)) (lf 133603213615283) (lf 120410953392339) (lf 1135043461982617780)) (node (lf 954862087519248530) (lf 136902151184567) (lf 119311441764505) (lf 3162371)) (node (lf 51131384569877) (lf 516151) (lf 1827023) (lf 3342661)) (node (lf 102266125508746) (lf 6241787981) (lf 925807) (lf 3391869))) (node (node (node (lf 112709673787531) (lf 126457662455886) (lf 112709673787531) (lf 112709673787531)) (lf 12416622771) (lf 7852433491) (lf 136905573990584)) (node (lf 14429659287) (lf 11584834534455804051482) (lf 122610379350227) (lf 3162391)) (node (lf 1253521) (lf 14228750536) (lf 61029808365639) (lf 3424599)) (node (lf 15906349229) (lf 61028331806791) (lf 132506990739664) (lf 117657408552976))) (node (node (node (lf 13892706443) (lf 133055537627226) (lf 13892706443) (lf 13892706443)) (lf 11437260579116744491030) (lf 48934106587207) (lf 14020102025498824769596)) (node (lf 10330573028832560988180) (lf 35738222026781) (lf 8389369947) (lf 3408175)) (node (lf 6912663591) (lf 963883583378350214) (lf 66527500754985) (lf 3539297)) (node (lf 7583703085) (lf 999912930287337614) (lf 134706483716307) (lf 1245208))))) (node (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 7583703057) (lf 5436465169) (lf 138005018468531)) (node (node (lf 10035389090457605750792) (lf 133056342933606) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 828762948696850582) (lf 12617996332616565440534) (lf 139105067180253)) (node (lf 14563877013) (lf 68723839311917) (lf 6241755165) (lf 3162419)) (node (lf 100066833784966) (lf 7047028807) (lf 136905372803303) (lf 3178857))) (node (node (node (lf 13356032135) (lf 119858981978166) (lf 13356032135) (lf 13356032135)) (lf 1080969475564830864) (lf 1080978823225868432) (lf 136905641320661)) (node (lf 12013723795) (lf 66524279119897) (lf 8120901719) (lf 2048222)) (node (lf 14698111123) (lf 139100905971869) (lf 778331) (lf 3375425)) (node (lf 12416524425) (lf 50033081278475) (lf 1639378441399271468) (lf 3342709))) (node (node (node (lf 10403029131) (lf 113262583201856) (lf 10403029131) (lf 10403029131)) (lf 1089971177462849682) (lf 133604958691475) (lf 66527500640313)) (node (lf 30238247673863) (lf 136901614280857) (lf 136903761928345) (lf 3326211)) (node (lf 8117414155484147122316) (lf 11806492703664705601584) (lf 1585337443887579216) (lf 3342667)) (node (lf 7315234859) (lf 14027432139) (lf 62129856913489) (lf 3408255))) (node (node (node (lf 918828892453707914) (lf 138552290541646) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416622741) (lf 14564368595) (lf 16980599003)) (node (lf 118209782145171) (lf 102816351084699) (lf 138003407855771) (lf 3178789)) (node (lf 105563586494608) (lf 47834057990151) (lf 128108608413863) (lf 3359067)) (node (lf 7449485355) (lf 100949364644900102929432590) (lf 1990771) (lf 133050571571216)))) (node (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 62126769446929) (lf 7583965257) (lf 1126034063570387122)) (node (node (lf 9731940489) (lf 1982578) (lf 9731940489) (lf 9731940489)) (lf 100617260679318) (lf 119311441649815) (lf 1139548161054703804)) (node (lf 50029725442067) (lf 95509714816837451367415836) (lf 121510733455517) (lf 3473719)) (node (lf 3288670247) (lf 5973286921) (lf 136904835915945) (lf 3244397))) (node (node (node (lf 9740205152083657170950) (lf 136351656640566) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 63225878470707) (lf 63228026200147) (lf 139104933028053)) (node (lf 14161436819) (lf 66524279021593) (lf 8120901717) (lf 8658067521)) (node (lf 120409073868947) (lf 9298010295745849426076) (lf 6376087631) (lf 3506497)) (node (lf 1400875) (lf 120410416439435) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 11476787339) (lf 1572928) (lf 11476787339) (lf 11476787339)) (lf 3825639475) (lf 133605361344659) (lf 13872528070709319761976)) (node (lf 47832446984199) (lf 7084382990303170461848) (lf 1117012018962432152) (lf 3514795)) (node (lf 1237135) (lf 12953526449) (lf 23757373539) (lf 3490127)) (node (lf 7315365933) (lf 14832771277) (lf 111225898279995991999184976) (lf 3539327))) (node (node (node (lf 5301723147) (lf 131955757547606) (lf 5301723147) (lf 5301723147)) (lf 1499191) (lf 14832836821) (lf 16846119099)) (node (lf 118209782145159) (lf 1126003273486450842) (lf 9224371956933029675162) (lf 3309861)) (node (lf 1417385) (lf 113812943986823) (lf 1044962122311188646) (lf 3318163)) (node (lf 11142328850567661961254) (lf 114912858267791) (lf 1666395641519816786) (lf 100065759117336)))) (node (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 106114751733905) (lf 132505178595533) (lf 68727597867123)) (node (node (lf 5570207763) (lf 136355548954736) (lf 5570207763) (lf 5570207763)) (lf 35737953558569) (lf 999917878962176150) (lf 1056879)) (node (lf 10537361555) (lf 139101174472891) (lf 139103053717661) (lf 3326265)) (node (lf 7046832169) (lf 13490512009) (lf 1117024664621465800) (lf 3457393))) (node (node (node (lf 900812294115631238) (lf 117660227125306) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617462112403) (lf 63228026183699) (lf 1135043461982863540)) (node (lf 810733705035423890) (lf 136901614297269) (lf 8120901657) (lf 1056881)) (node (lf 33537051025429) (lf 532543) (lf 1827035) (lf 3195205)) (node (lf 102815948431499) (lf 1679437) (lf 138554371571884) (lf 3187075))) (node (node (node (lf 13624500363) (lf 138551351017536) (lf 13624500363) (lf 13624500363)) (lf 3825639445) (lf 1089990970819895442) (lf 136904835801273)) (node (lf 118207768879251) (lf 1531963) (lf 12765570287955625000986) (lf 3490065)) (node (lf 1286297) (lf 1679561) (lf 57731273482279) (lf 3293523)) (node (lf 12685025453) (lf 8707854109071898132620) (lf 132507057856721) (lf 102264245534736))) (node (node (node (lf 9731956871) (lf 126458467762266) (lf 9731956871) (lf 9731956871)) (lf 11437260579666835947558) (lf 16443416725) (lf 68727329235005)) (node (lf 48932092846101) (lf 1548349) (lf 1810525) (lf 3309867)) (node (lf 1368103) (lf 118211393151111) (lf 66528037642343) (lf 3473761)) (node (lf 11142328850567259275278) (lf 936862535504150670) (lf 138005152948451) (lf 117657945423896)))) (node (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 864788446778294416) (lf 132505178595473) (lf 13724918087124272185396)) (node (node (lf 3422773267) (lf 138555109113976) (lf 3422773267) (lf 3422773267)) (lf 66524279136297) (lf 1777753) (lf 909375)) (node (lf 120407060603027) (lf 139100906021037) (lf 1135028616763703452) (lf 3506491)) (node (lf 11342766217) (lf 14564270217) (lf 1941613) (lf 3391859))) (node (node (node (lf 2885804043) (lf 131953878499386) (lf 2885804043) (lf 2885804043)) (lf 102816619585683) (lf 133605092925651) (lf 2039929)) (node (lf 954862087519273109) (lf 101717107875993) (lf 136903762043081) (lf 3187075)) (node (lf 10478164998020038606868) (lf 1581121) (lf 6241853521) (lf 3162439)) (node (lf 12483649674) (lf 7315529805) (lf 7449927759) (lf 3416479))) (node (node (node (lf 95118293049483) (lf 1687630) (lf 95118293049483) (lf 95118293049483)) (lf 12685058227) (lf 6241853525) (lf 1121530463204868280)) (node (lf 100615582834823) (lf 11584834534455803985946) (lf 121510733439131) (lf 3490073)) (node (lf 1581209) (lf 1630279) (lf 13208364209916567371846) (lf 3473751)) (node (lf 15906218125) (lf 44535523106831) (lf 132506990739632) (lf 119856431841296))) (node (node (node (lf 13892706439) (lf 136354072559706) (lf 13892706439) (lf 13892706439)) (lf 101717107957927) (lf 12617996333166656897094) (lf 14020102025498287898684)) (node (lf 10330573028832560988168) (lf 68723839311931) (lf 6241869853) (lf 3440943)) (node (lf 10847144912192706764806) (lf 1035941177416278150) (lf 66528037642313) (lf 3162467)) (node (lf 4362477609) (lf 1712209) (lf 134706483716275) (lf 131951596797976))))) (node (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 62126769446957) (lf 62127843434513) (lf 133605898215603)) (node (node (lf 10035389090457605734408) (lf 136354877866086) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 101167352135846) (lf 122610110882003) (lf 139104664527037)) (node (lf 14564139161) (lf 68723839311901) (lf 8389369885) (lf 3359031)) (node (lf 126455112851590) (lf 5973352521) (lf 132506789404873) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 126456051843126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 1728595) (lf 136905641320629)) (node (lf 14161207443) (lf 35737953443865) (lf 5973401625) (lf 8658067577)) (node (lf 12550627467) (lf 139100905906333) (lf 778327) (lf 3408193)) (node (lf 15637881001) (lf 1486230763086635018) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 11476770955) (lf 117660629778496) (lf 11476770955) (lf 11476770955)) (lf 1089973376486105234) (lf 133605361377491) (lf 13872528070710125199448)) (node (lf 47830433718279) (lf 136902151184553) (lf 1117012018962530504) (lf 3350935)) (node (lf 1269911) (lf 11806492703664705568816) (lf 1585337443887546448) (lf 3359055)) (node (lf 4094042157) (lf 14832738507) (lf 62129856913457) (lf 3441023))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 16443187381) (lf 14832804051) (lf 16980598971)) (node (lf 12282159239) (lf 138001260109979) (lf 138003407790235) (lf 3195173)) (node (lf 368681) (lf 12027736546106405347334) (lf 127008828350631) (lf 3391835)) (node (lf 7449485351) (lf 100949364644899552838074382) (lf 64329148555347) (lf 136349106503696)))) (node (node (node (node (lf 4764803079) (lf 119857237147676) (lf 4764803079) (lf 4764803079)) (lf 106114751766673) (lf 5436416017) (lf 1099011914909499570)) (node (node (lf 11879456905) (lf 2031736) (lf 11879456905) (lf 11879456905)) (lf 1515577) (lf 118211661586583) (lf 1139548161054572732)) (node (lf 32437539397643) (lf 106115557187765) (lf 139103053766861) (lf 3506487)) (node (lf 3825541159) (lf 14027399367) (lf 136905372803273) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 11289668611578937106450) (lf 63227623530515) (lf 139104933028021)) (node (lf 7748434236364146507923) (lf 94300641405253634983526424) (lf 5973385241) (lf 8658034801)) (node (lf 120409073868939) (lf 9298023808193998979228) (lf 6376054863) (lf 3522881)) (node (lf 3959791659) (lf 119860593524939) (lf 138554573168844) (lf 3449251))) (node (node (node (lf 13624270987) (lf 131954281152576) (lf 13624270987) (lf 13624270987)) (lf 4094074931) (lf 1089990970954121427) (lf 136905641238745)) (node (lf 10256632912558071889926) (lf 9150449853405433594024) (lf 1117012018828214424) (lf 3547567)) (node (lf 1826967) (lf 106115490054320) (lf 1884387) (lf 3539279)) (node (lf 11879686315) (lf 15906513101) (lf 111225898279995991999184944) (lf 83572547584016))) (node (node (node (lf 5301723143) (lf 133055269191766) (lf 5301723143) (lf 5301723143)) (lf 34638441930803) (lf 16443449557) (lf 1135045111048782010)) (node (lf 7896026202252887867526) (lf 1126003273486385306) (lf 9224371956933029609626) (lf 3326245)) (node (lf 1482921) (lf 127008023060679) (lf 127558852591782) (lf 3375457)) (node (lf 11142328842870677880846) (lf 113813078204559) (lf 1666395641519816754) (lf 102264782405656)))) (node (node (node (node (lf 11208302727) (lf 133051376877596) (lf 11208302727) (lf 11208302727)) (lf 132504104607913) (lf 114912858316945) (lf 66528306159701)) (node (node (lf 1812127763) (lf 138554572243056) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 972895731106496662) (lf 1056863)) (node (lf 10537361547) (lf 103916399665309) (lf 139103053652125) (lf 3359035)) (node (lf 7046897705) (lf 14564335817) (lf 1080992019110232232) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 119859250413626) (lf 900812294652502150) (lf 900812294652502150)) (lf 133602945179827) (lf 12470404365078758055954) (lf 1117027414004367540)) (node (lf 954848893111279762) (lf 106115288719529) (lf 103972048106303450790821912) (lf 8657969217)) (node (lf 51129237069845) (lf 4228341815) (lf 14967038159) (lf 3227973)) (node (lf 12483657899) (lf 5436448843) (lf 7584211047) (lf 3219847))) (node (node (node (lf 7453250302387237781643) (lf 117661569302606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852204085) (lf 1089990970954113170) (lf 136905574121688)) (node (lf 10268893319) (lf 33539064487979) (lf 12765570287955624935450) (lf 3522833)) (node (lf 1286289) (lf 1745097) (lf 61029942616103) (lf 3359063)) (node (lf 11879686285) (lf 1695823) (lf 132507057856689) (lf 105562780467216))) (node (node (node (lf 113809185431687) (lf 1785946) (lf 113809185431687) (lf 113809185431687)) (lf 11437260579666835947542) (lf 9003002018649834406036) (lf 68726792364093)) (node (lf 48932092846089) (lf 35738222026805) (lf 6241869909) (lf 3326251)) (node (lf 3691323431) (lf 127007486173319) (lf 62129454243881) (lf 3490145)) (node (lf 1450033) (lf 999913480378728590) (lf 138005152948435) (lf 119856968712216)))) (node (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 1080969475564863656) (lf 132505178579089) (lf 13724936101522781667380)) (node (lf 5570453523) (lf 66524279136281) (lf 5973401685) (lf 778303)) (node (lf 120407060603019) (lf 139100906021021) (lf 1135028616763637916) (lf 3522875)) (node (lf 15637749927) (lf 15638012041) (lf 68727060930637) (lf 3424627))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 133603213631667) (lf 118211795902611) (lf 66528306077785)) (node (lf 1237015) (lf 136901614297257) (lf 119311441666201) (lf 3219847)) (node (lf 10478164998020038606860) (lf 35738222010417) (lf 12987084340327049003088) (lf 3211591)) (node (lf 1417261) (lf 5436448781) (lf 909415) (lf 3506557))) (node (node (node (lf 112711552868493) (lf 131955220676686) (lf 112711552868493) (lf 112711552868493)) (lf 12148170901) (lf 7852466261) (lf 136904768684216)) (node (lf 118209782161559) (lf 11584834533905444192282) (lf 121510733373595) (lf 3522841)) (node (lf 1581201) (lf 47834058006599) (lf 13208364209916567371814) (lf 3490135)) (node (lf 8707709976289488486540) (lf 61028197556295) (lf 132506990543024) (lf 126453501706256))) (node (node (node (lf 927820697673220230) (lf 138553095848026) (lf 927820697673220230) (lf 927820697673220230)) (lf 101717107957911) (lf 103366625961301253300994070) (lf 139105067245805)) (node (lf 12416393367) (lf 68723570860061) (lf 8389369941) (lf 3457327)) (node (lf 100616656707719) (lf 1035945575462789254) (lf 66528037642281) (lf 3342691)) (node (lf 3288670225) (lf 5436465229) (lf 134706483585203) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x227e10282030fad 0x22862db85b910b5 0xfda451c39706b5 0xe3c1fb48a587fa) (w 0x16ec44148a787f6 0x12d43fc48a98b7e 0x1c92456c5751157 0x12d43fe48af8f86)) (q (w 0x1b3c39748b1912a 0x22ae45588868e5f 0x1ca4459c7af0f59 0x22de1a38649116b) (w 0xd6a45cc397099d 0x1f0c37c44bf897e 0x22ee3d787728df3 0x22f62a387ad8f5a))) (q (q (w 0x15d432348bf8c96 0x1b443e086a09183 0x230e3e187a88da3 0x1dbc462c7c30f81) (w 0x23262a388c78d42 0x1f7a38bc7c30e2d 0x1e0a465c8830822 0x23143d448cd8d96)) (q (w 0x1c1a467c6a1118b 0xa3c14448c39186 0x234e1cc859a91a3 0xfe246ac19f0b35) (w 0x13c00448d78036 0x236e1e288a291b3 0x1f0c3c948dd87f2 0x106c1ad48df8f82)))) (q (q (q (w 0xeac1ad4417882e 0x238602980088837 0x169437487a70f19 0x1b563bc86d48dd3) (w 0x5ec0f6478d8f32 0x2396101834691c7 0x239e43c84fd1029 0x2052474c7cb0d41)) (q (w 0x10442a348eb85f6 0xcc4199881c91db 0x1494293886691df 0x237646e83fa91e3) (w 0x1fd427e81551019 0x151425284b510ce 0x19142e948f38a8e 0x1e4c1a385470c8b))) (q (q (w 0x1f7a47ac7250ede 0x1c1247bc7db06e6 0x8c437287058f6a 0x3ac0a9423182d6) (w 0x23ee14c827491f3 0x23f61c985650b31 0x1a8c20a83ab07e1 0x240617e834091ff)) (q (w 0x1772481c2670c75 0x1262482c5e1079e 0xd6a483c38f072e 0x24261c7837d082a) (w 0x1a32485c25b0485 0x1c92486c1d103a6 0x1bac0b5490f8e2e 0x1b6636c86c18d82))))) (q (q (q (q (w 0x1cda375c46511b5 0x130432f48db8f4e 0x244e311860c9223 0x24563dd87bd0ee1) (w 0x1dda48bc3310689 0x246e39689198ef2 0x1e5c3a5491d8a8a 0x1d363bc874c8e97)) (q (w 0x1c2a48fc32102e5 0x1ef439346c98d92 0x1f0c3b2470b8f76 0x1c72490c76f0ecb) (w 0x1ef438c471d8d9a 0x1c7638e87688e33 0xd12491c6b91091 0x45c0044925923a))) (q (q (w 0x2c636c80b0924f 0x1bbc1a986c70e75 0x24a61b983f08db3 0x21123e3c7c70d41) (w 0xea4277492b875a 0x12fa496c6650a1e 0x1d0c1d344bf8976 0x24be1a987330d7a)) (q (w 0x219a498c4470921 0x1bfa499c52d0a5e 0x1ec00449358d96 0x24e60948008926f) (w 0x1f0c383493b824a 0x24f645a864a8e0f 0x24fe13c87070e49 0x1d6a4a0c22705b5)))) (q (q (q (w 0x1f0c3ab49438f5e 0x1f224a3c7a9128b 0x1bfe35086ff0f2e 0x1b3c381479783e6) (w 0x1d264a187488e07 0x20b24a4c50f06b5 0x1dba4a5c823094a 0x1ef43dd494d928a)) (q (w 0x2546260865a929f 0x1b9a3abc8af0ead 0x1c4e0b587130f6e 0x15124a9c2c10511) (w 0xd4a366c6cd0eee 0x16fc2c049558e66 0x16e442249578b76 0x1b1c3774959909e))) (q (q (w 0x95439d86c782d6 0x48c00446ef86a6 0x13ba4aec12712b7 0x188c32d495f875a) (w 0x258e2e9884e92c3 0x5aa4b2c30f02e5 0xbb235fc6bf0dce 0x123c1fd46e7862a)) (q (w 0xba4335824492cf 0x1be43b7496985de 0xd124b6c1f312d7 0x112424a496f9236) (w 0x25ce1e383b092e3 0xaba4bac9371089 0x199435247138e26 0x1ba6374816a92ef)))))) (q (q (q (q (q (w 0x224bcc3ad0011 0x8f4004497b8472 0x25fe053897892fb 0x1d1a4c0c5270a89) (w 0x260e3b787478f86 0x1ef43b3498587ca 0x261e26a87590ecf 0x214a4c4c6230cad)) (q (w 0x23f24c5c6b90d62 0x10c443a48fd833e 0xbec40d498d910a 0x22bc3e0498f85fa) (w 0xc1c3e0c6a1068a 0x20e417d8810915f 0x212421888509323 0x22424c9c66d0cd6))) (q (q (w 0x21124cac813060e 0x15d42b049978b82 0x215c2de88689333 0x267612f80ba9337) (w 0x17824cfc6b1110d 0xc9c0a249a19212 0x10fc24a49a38a2e 0x166225dc4bb134b)) (q (w 0x269e2ef85dd0732 0x22523e5c7790f95 0xbaa4d4c6b50d62 0xa224d5c30f0466) (w 0x17824d6c0d3047a 0x10924d7c3970736 0xfe41fd8397078a 0x26ce36587949363)))) (q (q (q (w 0x10924dac5bb1115 0x192a4dbc35706b2 0xddc1fc49b98c2a 0x5b40b882d09377) (w 0x26fe1008346937b 0x270617780a90489 0x1ebc3cf49c385d6 0xeca4e2c71b0f3f)) (q (w 0x1f0c3cd49c7878a 0x1f0e1e785b48f37 0x17824e4c5e10bba 0x25cc27949cb8b32) (w 0x68410e497389da 0x273e03e8008939b 0x21d24e8c70b0685 0x24da4e9c82502f6))) (q (q (w 0x1ea432649d580fa 0x2766294885c93af 0x276e07480e30011 0xbb24eec5df1115) (w 0x6e24efc25b04c6 0x278617682f303a2 0x1b944f1c7b50d75 0x192a4f2c16b0002)) (q (w 0x1e43ea49e78c2e 0x1ef43ce49e99066 0x223c14c884c8f3b 0x27b6113828493d7) (w 0x1aee35e86bb0001 0x2235ec38f06fd 0x27c607389ef81c2 0xfe24f9c4b50a91))))) (q (q (q (q (w 0x18542f849f58046 0xfec35e83f693ef 0x27e623385208d7b 0x27ee14b82991001) (w 0xd3a487c90f05b9 0x27fe10b89fd865a 0x13b2500c16d02de 0x149443b4a038256)) (q (w 0x281e20c835a940b 0x19ea367c6cf0e3d 0x1c7e34b850705fe 0xd1a504c6cb0e19) (w 0x1eb43264a0b8532 0x1e54365872a941b 0x184c17a868e8d97 0x1e5628589488e57))) (q (q (w 0x18da4a4c0230011 0x184c3474a0f88de 0x4b42764a1189ea 0x28561ba80089427) (w 0x18da3c1ca090f05 0x2826348868b04d2 0x114a50bc22d05b5 0xadc1a74a1988d2)) (q (w 0x287620c83f89437 0x176a50fc2610489 0x11cc3484a218b0e 0x1ccc3da87529447) (w 0x1d0e3da87428ea7 0x1a3a512c61510c9 0x8043f14a27862a 0xa7c4294a298406)))) (q (q (q (w 0x28b601081529457 0x11c405e4a2f80fa 0xdf205ec0af04ca 0x126c24a8a318722) (w 0x1e063d787809467 0xfea3d7c2470511 0x9424d4a3586e6 0x11b41ad4a378042)) (q (w 0x7401283f29473 0x28f61b483f09477 0x25d6422807d12e9 0x1662375c6eb0931) (w 0x28fe2ed85df0346 0x2906237839d06b5 0xb4a521c3750935 0x13940a94a4582da))) (q (q (w 0x2926233835a948f 0x195c32f82670c71 0x2936255864a9497 0x1a2c34781db0b65) (w 0x8940b68222949f 0x8964b384ea8447 0x1e0e2b0878304f1 0x259e14785730cbd)) (q (w 0x195c32d81a70b2d 0x294e0cd818694a3 0x295e1468a558512 0xd4c00089e30e65) (w 0x1a24134863a8e67 0x296611f828c93c7 0x24cc42c852b10ad 0xa3c2b986589267))))))) (q (q (q (q (q (q (w 0x297611f82f294b7 0x5aa52fc31105dd 0x11bc34546d98db2 0x1a24134832e94c3) (w 0x1aac35c885494c7 0x299e1c8837a94cb 0x147a4b7c96f0a85 0x1e6228ec51d06b2)) (q (w 0x111c24a451f8ef2 0x29ae239860894d3 0x29b632b81a70cb5 0x29be24d83910929) (w 0x29c627983c709d9 0x192a539c2350511 0x1854462c6a1118a 0x29de463854294eb))) (q (q (w 0x134c53cc7670f89 0x149435584fb0d42 0xa415680fc94f7 0xe8c1d287328053) (w 0xe641c7856e81fb 0x13a402983b08747 0xc1c1a143a589da 0x17fc31b4a7d8d5a)) (q (w 0x24f41a14a7f84c2 0xf442da493d8d66 0x2a0e09582ec9503 0x2a16247848d08ed) (w 0x14e441284311045 0x85c2ee48238a6a 0x641ca8036950f 0x1782545c1a51513)))) (q (q (q (w 0x25342a34a8d8b0a 0x236c3a84a8f8906 0x15cc2f0475186a6 0xd1c32688db83ee) (w 0x7645404a918556 0x1932540c5e10bb6 0x22f62ba84b5117a 0x1a2a549c66b0d49)) (q (w 0xdcc24d4a958cc6 0x12c1fb4a978a6e 0x24842a14a9980a6 0x1c8c3a24a9b89aa) (w 0x1d1600083a70d8a 0x182a28fc51f0eed 0x22ec2a14777847e 0x100c2e6475b8eb6))) (q (q (w 0x6042c4856a9177 0x2a7e2008546953b 0x61a550c4b50a85 0x1f2c3af4aa38332) (w 0x1f1435047cb8d42 0x2a9e2838a76954b 0x1f12554c4fb14ed 0x1eee35087bb0f7a)) (q (w 0x1cec1a947bd8cf2 0x1c2e385867c8e77 0x1d7a2eac5d50cad 0x1b3c3e6475f8ef2) (w 0x1c4639887108f8b 0x2aae35082770f9a 0x1252556c0c9053e 0xfc2557c4910046))))) (q (q (q (q (w 0xb6a558c3f7003e 0xdf42484ab385fe 0x2ac41bf4ab5955e 0x100c2e84ab787e2) (w 0x14dc1bf83f49573 0xa2401081869577 0x237c3504abd850e 0x2afe0d0828a91bf)) (q (w 0x2b063b989430901 0x197a561c0a70511 0x2b162c6856b0336 0x1634563c1810ad5) (w 0x189c11b860a9593 0x1cde39b83529597 0x15a42b5802506f5 0x2b3e1bb8570959b))) (q (q (w 0x23562b488d50ae1 0xfe2568c5850cad 0x188c54a4ad3803a 0x2b5e0cf859695ab) (w 0x183256cc6130cf5 0xd4a56dc627046e 0x1eb432347398e72 0x2b7e03a800895bb)) (q (w 0x151a3a9c75306a5 0x1de43b44985930a 0x2b8609784f28ed3 0x1f1616d87c50d41) (w 0x29e63508a7909a9 0x1242571c5730bb9 0x16142ed4ae586e6 0x2ba61ae83e495cf)))) (q (q (q (w 0xa1a575c297068d 0x196a576c2890042 0x2844ce4aef8576 0x24b6299892c933b) (w 0x278a494c5371251 0x1abc46049e388e6 0x12ee06a84ba9183 0x290a030c0611345)) (q (w 0x14ec51749a38a6e 0x23b635a88ec945f 0x23ea480c3311201 0x23c447948fb8666) (w 0x23ce2938a8e91e3 0x2aa24b7c6b912dd 0x149454d4a438a4a 0x22be35688ae951f))) (q (q (w 0x23d245ec6b11179 0x10442a448f58d66 0x1b0e36180009537 0x5aa000c6c50001) (w 0x1bb40b546c58dca 0xd4e39a835282d7 0x1a82372c7cd0d41 0x1de436e46a18f92)) (q (w 0x1b863bc86e08dbb 0x1b7a36bc7310dad 0x1cc437146df8e62 0x1bb63da877c8dc7) (w 0x1b6a398c7b50e79 0x1ed437846db8f6a 0x1bce3da86f28de3 0x1cda1a9c7b706a5)))))) (q (q (q (q (q (w 0x1db436947358f4e 0x1cde3b687548da7 0x1ce2361c76d0d85 0x1c8c37b47398eda) (w 0x1c5639187148def 0x29fa000c7230001 0x1ab4480472388d2 0x1d5635888f08e7b)) (q (w 0x1ce23b6c6ab1485 0x272a250c4a90942 0x12a62da81d902da 0x44c5594779947e) (w 0x1e9e17d83428efb 0x1b623dac3d10bbd 0x6e22bdc5790af6 0x29c52b47b780a2))) (q (q (w 0x2ac4f047c9800a 0x1b4439247cd800e 0x192c4a3848091e3 0x251e1d48ab69203) (w 0x29aa4e5c5a7147d 0x11a43084a4388ce 0x13c1d94a6b8c16 0x2aa61fc83f114ff)) (q (w 0x176c2f081d90b69 0x2bc608c82ec9567 0x2b42579c3050d8d 0x1c2c1a24af58c4a) (w 0x2bde05384508e17 0x6e257cc0ad08a1 0x23c41a34afb809a 0xd1c45a864c95fb)))) (q (q (q (w 0x176c0fb857315ff 0x8440b94b018bbe 0x2c16213860c9607 0x140984b07844e) (w 0x90407082889613 0x19642b182869617 0x2c3e2c28a80961b 0x1c2a588c22711a1)) (q (w 0x176c2f0859d03ee 0xc54348470b8b0a 0x2c561bc80089627 0x126a58bc199050d) (w 0x10d407e4b1986f2 0x2c6e397834281fb 0x240258ec7b90cf5 0xb1c0b949018192))) (q (q (w 0xdfc1fc4b1f8586 0xecc590c04f0006 0x11a43474b23956e 0x2c9e0648480964b) (w 0x5ca480c29f1201 0xadc0b94b29842e 0x168c39c878e9657 0x1afc3c385808b47)) (q (w 0x156e2ad85ec8d7f 0x16862d0859f0db1 0x2b323c3c62d149d 0x109c24a4b2d8b0a) (w 0xd1c36585d2965f 0x1f2605687c89663 0x2cce085822705d9 0x125259ac1970b01))))) (q (q (q (q (w 0xd6a59bc53901b6 0x298228bc5150a2e 0x84c0b94a6188da 0x29845044b398432) (w 0x1244053845494c3 0x161c2b44b3b8932 0x17ba59fc36f167b 0xe3c2ed4b418a96)) (q (w 0xe642ee4b438726 0x86c2f04b458bbe 0x120c00883e6968f 0x95c30f436586ca) (w 0x10f430442578c9a 0x191a5a4c6630c52 0x37c24c425784ae 0xeec1dc83e09697))) (q (q (w 0xd542c38ab287c3 0x120c04d8438969b 0x8dc0b9409b88fa 0x1a2c2348a088873) (w 0x191c59a864a969f 0x2d460538008966b 0x142210ac21502e5 0x10da284c7350ed6)) (q (w 0x27e2f785ed013e 0x1e2a21bc0ed1631 0x24542a147358d8e 0x246c2a1476b8cf6) (w 0x26740844b198686 0x15c41c9856a933b 0xbcc18e81b896a7 0x2d5e18a82ee96ab)))) (q (q (q (w 0x25ba560cac10a85 0xff42ed4b5985f6 0x2d761bc849896b7 0xbcc177825d0489) (w 0x1c44113827696bf 0x2d8e0cd817296c3 0x114a5b2c725068d 0xa225b3c4ef0156)) (q (w 0xd742b44b698152 0x1834085894096d7 0x245a4a0c66909da 0x178a5b6c2fd11e2) (w 0xd8c23e4b6f8b3a 0x1f3605687cc96e3 0x2cea2e6c59f0b99 0x2cba5b9c357071e))) (q (q (w 0xec42774b75817e 0x2d8e1318b6296ef 0xd0a5bcc23f050d 0xd6a395c8c50e56) (w 0x1962286c5110a1a 0x19ec14785118c26 0x1dc4397894f0686 0x1c2c1fe85450ef6)) (q (w 0x2dee0748b5c8e17 0x23a2385c5850e15 0xaec1a746cd8d9a 0x151448a867c96fb) (w 0x6125bfc50705fe 0x169c3454b81804a 0x15ac5c085689707 0xa2c12d82469703)))))))) (q (q (q (q (q (q (q (w 0x39c0c18b85851a 0xdbc25e8498970f 0xa3c24e865a86df 0xd1a5c4c34314ee) (w 0x19c5744b8b851e 0xd6a574c1530932 0x12e41ad4b8d8b1e 0x162c2b44b8f897a)) (q (w 0x2d760768b5c9723 0x2e4e2b483911599 0x2e5626284c306b5 0x161456884731495) (w 0x11b41e688a2972f 0xd5c2c78a4a9147 0x2e6e31c865a9733 0xd0a5b3cb6709d1))) (q (q (w 0xbf448b4b9d85fa 0x18bc15a8658973f 0x2e8e18c868e9743 0x15825d2c23d0519) (w 0xad432d4ba78ae6 0x2eae19386909753 0x197a5d6c2bf02e5 0x18bc0b94baf857e)) (q (w 0x3f621680fc9763 0x135a5d9c2fd12dd 0x17825dac5431242 0x10c45b84bb787fa) (w 0x1f2e2de87cb16e3 0x2ea25dcc3fd0bbd 0x274433d4ba98c4e 0x2eee245828893a3)))) (q (q (q (w 0x2ef62d582130bc5 0x2d325dfc2fd0e15 0x246c2a34b4d872e 0x2f0e0ed868e9783) (w 0x2f161e883c909d1 0x2e3a5e3c50f15a9 0x19a42238531178a 0x2f261e6835a978b)) (q (w 0x2f1a5e5c23f05d9 0x1a325e2cb8f178a 0x2be43054bc78b52 0xc441a74af98c12) (w 0x2f3e1b98568979b 0x2f461f88391156d 0x1d143a0835106cd 0x5402080970002))) (q (q (w 0x120423e84d309aa 0xd462a88570812f 0x196a3a0c18d0db1 0x235c24c47458c62) (w 0x18b452848d786ea 0x11a41ad4bd386ae 0x16442c2818697ab 0x2f66316835a97af)) (q (w 0xd6a593c4a7164d 0x10442a247878f0e 0x236646c83f897b7 0xbb25eec0a505d9) (w 0x184c3304bdf84d2 0x11f400a83668cc3 0x10c404b4be18902 0xd5c1b48b3a812f))))) (q (q (q (q (w 0x2f9602683f697c7 0x171e32685c7068d 0x150a5f3c6150cf5 0xd4c39f47ad8f5a) (w 0x247e191891e8e7f 0x1b1a5f4c3570a35 0x9da5f5c2070416 0x9341184bed8bd6)) (q (w 0x1ce43d1861c8463 0x18761e38a38849b 0x112c5f7c0e50929 0x2fce312860897e3) (w 0x24a45fac3c90bb5 0x281a5fbc4150b0a 0x163c5594a07882a 0x28f25fcc35b0832))) (q (q (w 0x6842f04a3d8832 0x24a453f83f897f7 0xda45544a7f86e6 0x12a61e484a897fb) (w 0x28fa5ffcbf51565 0xe4c55944a98952 0x10641aa86691552 0x300e1e38a489803)) (q (w 0x1dbc4a28765012d 0x1ce43d140978a86 0x301e28f8546980b 0x13aa604c4a50a8d) (w 0x302e299849b07de 0x15ba606c183159d 0x1152607c18306ee 0x29c5724c1188ca)))) (q (q (q (w 0x304e1b985370932 0x30562b4839b11a9 0x282256ecadd0a8d 0x5ca504c3590b4e) (w 0xb2c32f4c178b52 0xdac5c84c198b1a 0x306e1ac85b29723 0x151c32685cb068d)) (q (w 0x1b4448c88b30e4a 0x174a60ec8e90f8e 0x10444768c1f8a3e 0x308e21884809843) (w 0x2aa2612c43108f9 0x24f2613c3550722 0x199c3524c298c2a 0x30b6317865a9857))) (q (q (w 0x2ca2617c62f0d1d 0xf442ed4b298422 0x16a458f4c3186b6 0x30d62c285689867) (w 0x176a61bc2c70cbd 0x11bc31c4c398c9e 0x1daa61ec6591877 0x9bc1174c3f8a0e)) (q (w 0x15342f685ef085e 0x1b1c362877f0e0a 0xbfc2bf857d0b42 0x191c460830b0612) (w 0x185433d86790c96 0x253c3b7879b0d32 0x8be3b988b30ee2 0x1352137c1cf0371)))))) (q (q (q (q (q (w 0x845a8442f8226 0x15fe1ba84988afb 0x17b636286f30365 0x2c2379c4fb1765) (w 0x3d42308255012a 0x4f426a81930392 0x1d941a18917027e 0x1dec3b7872f0dc6)) (q (w 0x1184377409585f6 0x4f40c981c9077e 0x141c4b740b1827e 0xfbc27940f5860e) (w 0x20b209ec4490936 0x36c3f641c98556 0x13ec48e8b9e84ab 0x252c25a8254877f))) (q (q (w 0xbfc33e4255905a 0xdd427183fa88c3 0x119446e46ef9346 0x1c164d183750932) (w 0x247625a82ab1631 0x2c6618d831702e5 0x2ece15183030685 0x31060fc81fd0d89)) (q (w 0xd0a5acc4fd16b1 0x5aa621c2f70542 0x197a622c1f903fa 0x2a265448a8b0352) (w 0x1822545c4fd151d 0x1142623c46f08ca 0x9743474c4988ca 0x309421889869897)))) (q (q (q (w 0x284e3368a12930f 0x19e42a4859d1771 0x1eac3d8894f1232 0x1eae2328af68a93) (w 0x1ec62a1892109a5 0x132e26583570999 0x2bfa12bcc0504ad 0x2592266c2030aea)) (q (w 0x2a41754af78622 0x7542ef4bb985de 0xdd403b83f2980b 0x19943ca84ec87e7) (w 0x313e0ba81f2989b 0xfec451804b09d5 0x17ba025c3ad07e2 0x10641f84c51845a))) (q (q (w 0x12442be849898a7 0x2b863368ae08afb 0x54a62ac70303e1 0x245a62bc0e3024a) (w 0x24fc1a3490f921e 0x316e608849898b3 0x2f2262ec0a50011 0x2f2627984ef08ce)) (q (w 0x184430482610485 0x271e4e383f898bf 0xfe2630c1d302e5 0x24fc1a146eb8dd6) (w 0x1a7c34b82fb052e 0x318e2238610927f 0x111c30482610c21 0x27960e089e498cb))))) (q (q (q (q (w 0x111c63282430c21 0x319628681648487 0x61262cc29718b1 0x319e2b48571033e) (w 0x1262634c2fb122d 0x31ae1ba89a308ca 0x15ba636c9d513b1 0xdcc2b84c6f8736)) (q (w 0x31ce2cb865898e3 0xfec1fb838f1791 0x31d61b98c669793 0x1eba121c6690485) (w 0x2e140c3816f0336 0x31de49d8a048f5f 0x1a9263ccc5b0935 0xf4428d4c7b8cc6))) (q (q (w 0x17c263ec68f0d1a 0x1bbc5024c7f845a 0x1bbe291814718ee 0x316263bc15f0fc1) (w 0xf342124c598406 0xfec1fb83691903 0x57c4bc82251907 0x54c07480e30b86)) (q (w 0x321650286ef0a46 0x1a5c0bd8c590ff5 0x36c642884d0d3e 0x1bbc2918153017e) (w 0x148c37788f91052 0x32163ce85f098b3 0x9d2643c70303d9 0x25e451a4c89845a)))) (q (q (q (w 0x315c07488811917 0x316429186ef02a6 0x2bae1018aea98b3 0x2a5a62ccc591409) (w 0x1bae1b98a350dd6 0x3236232848911b9 0x15ba647c2111799 0x148c3524c9186e6)) (q (w 0x205449f884c9927 0x20f4641850d02be 0x36c05f8c590ffa 0x1bbc50282250cda) (w 0x324c29183fb06d2 0x1c3c48c89f2927f 0x1a7c34b829f04f2 0x158444049f389ea))) (q (q (w 0x15cc13c870d119a 0x223c32d8657051e 0x11cc34d869f13e6 0x1fec1fe835d1212) (w 0x322c06d80bf127e 0xfdc24680e301d2 0x1bbc502822507f6 0x1bbc47c88290a46)) (q (w 0x5ec44042258a46 0x322c112870d9052 0x281447c80e301d2 0x3a44bc85230dde) (w 0x1bbc0a98a0501c6 0xe4c24c42258a46 0x8944ec46ef8736 0x98c1a482cc844b))))))) (q (q (q (q (q (q (w 0x15a484c65b14da 0x28c20eec1d303ba 0x24fe24d8495003e 0x27ce3d7801d1709) (w 0x28c600e801f0ae1 0x89262cc66d05dd 0x4f40044c6d98da 0x5340a48523140a)) (q (w 0x8944ec807d00f6 0x184c52d888e9907 0x1c7c5f382750ac2 0x1bf44a786c90f02) (w 0x1a6c34f86970df6 0x277237ec2ff045a 0x1bf40f981f7040a 0xd6c28683d11026))) (q (q (w 0x1a7c44687e11122 0x276403c80670d36 0x13d43328669044a 0x2204336883b02f6) (w 0xd740a48c0b08da 0x276424d83ed06d2 0x148c6368449092a 0x1bf64148225029a)) (q (w 0x41c26782bb18c9 0x11b41b486fd0516 0x1124605849b092a 0x1e4291814d0292) (w 0x320c636822513b2 0x1c7e26784948dfb 0x277621f846d0929 0x241e1aa890717f9)))) (q (q (q (w 0xd1237ec6fd1409 0x154252dc20105fa 0xdcc54b85710c02 0x27640a68c830dfa) (w 0x241c26746fd844a 0x263c54d89e897fb 0x1be448c8725068a 0xf5c34f86970e02)) (q (w 0x28a424a849d09ea 0xcb41a7884d1116 0x8d40b683690a1a 0x26840cd818914ae) (w 0x126c0cc8c0b13ba 0x112454b8187033e 0x281409e866d0cca 0x1f403d86fd0012))) (q (q (w 0x1e4291814d0292 0x28a40f9822513b2 0x1434196834f109a 0x66c0cf81991342) (w 0xda452b823502da 0x126c0c4818713ba 0x19b43328a971816 0x24502813d0892)) (q (w 0x1e403e86fd02ea 0x5240a689d900f6 0x1a7c291822500ce 0x896293886b0d36) (w 0x199408d851309dd 0x1a5e5aa82ec8a27 0x2b84229846709dd 0xc00380ee8d37))))) (q (q (q (q (w 0x26864f881528dfb 0xa2c14380e718b9 0x2776233845293b3 0xfe24f4c36d1439) (w 0x281620c8ab30726 0xd5c2858b251899 0x28762c2856a8a17 0x27f60b6819913f9)) (q (w 0xa1c073818702de 0x1f44dd4a9b8512 0x2d561d983fa964b 0x1542605c3c70765) (w 0xe4c1bf4c4d8bca 0x31b60ef817298cb 0x176a641c39106fd 0x101c2e94c8b8b1e))) (q (q (w 0xcd419d881e9927 0x1ad42018546992b 0x32662838542992f 0x1962639c16f18e5) (w 0x1ad445d4c9b8342 0xe5c1cc865c9177 0x1bd636186f48cbb 0xbca589c6671625)) (q (w 0x1e8264ec12b0cda 0xc440b94c9f9232 0x328e19d88289943 0x329626e846708a9) (w 0x240a653c15d1099 0x54a654c60b14d6 0x2cda655c0d10246 0x1eb43254cad820e)))) (q (q (q (w 0x32c600e8186995f 0x9a659c3391061 0x2d4c1bd4cb586ee 0x212c1b1884686f7) (w 0x32e613182ea996f 0x114265dc31d1385 0x288c31b4cbd88ce 0x32fe2a8856c9447)) (q (w 0x13d4660c66d09dd 0x331616581729987 0x18d265cc25b1971 0x104442f46359446) (w 0x13f440d4a23880a 0x49c41d4cc789f6 0x24091883a9993 0xcd46534cc99992))) (q (q (w 0x332e34c8a8a994f 0x1faa666c465099d 0x1fda667c819096a 0x32ca668c87d096a) (w 0x1bbc2cc4cb3866a 0x1a64202898499a7 0x19ba4c2c69f0d3a 0x261266ac3b109d6)) (q (w 0x104445e4cd7896a 0x336619c883a917b 0x336e24a86530c11 0x23bc4188337103d) (w 0x20ec19b882891df 0x337627e8806866f 0x126c24e835d1309 0x112c5194cdf892a)))))) (q (q (q (q (q (w 0x28dc0128c5a99c3 0x338e199884c98b7 0x1a9205ec0bd0929 0x337c42e4ce58a72) (w 0x304c32a8bce99bf 0x2b7e0388ade99cf 0x213264fcc9f0be1 0x5140b24ce9866a)) (q (w 0x31660958c5899d7 0x33b667482bb1945 0xbb2677c01f02a5 0x1fc0a94cf1848a) (w 0x33ba67acc5d19e7 0x38c05e4cef81d2 0x14e467740bd8a72 0xd6422a871e99df))) (q (q (w 0x18542a4471f86aa 0x1f943f384fb0c9a 0x1a6466f87e90fba 0x15cc24a849d051e) (w 0x1544033893f0ad6 0x1fec66b888e8a93 0xd74653885d0fc2 0x152422a84650932)) (q (w 0x199c0ef871f0b5e 0x19c021807b04fa 0x2a4c17482ef18b2 0x2409381b511f2) (w 0x14e465389bd01d6 0x57c1a68ced19b2 0x33c22a4cce90692 0xcec41249df93be)))) (q (q (q (w 0xadc158817299af 0x33a42a48ca319bf 0x304c21f8bfc8a93 0xbb452b80bd0cda) (w 0x38c0918539047a 0x38c0a9807f1946 0x329c2a480070246 0x5646768cd90a72)) (q (w 0x2f6674834902be 0x296465481830a9d 0x21fa2a4c66b047e 0x2ff6663880f0a0e) (w 0x2232512ca2510c1 0x33de4488cf18c2a 0x33e63f486150fc9 0x33ee34f8699195d))) (q (q (w 0x33ec67ec4b50ff5 0x329c147888f19ee 0x1524352866d17fa 0x2f407481591946) (w 0x14e466c8ced19d2 0x1526236851a817b 0x336429c8c2b0179 0x31e63358c78817b)) (q (w 0x5ca676c33b1055 0x188c3464cf7839e 0x1d6e3ad8c2299ff 0x2b02680c1b91971) (w 0x16ca560c69f0d32 0x340e347868d07a2 0x2612682c31905d5 0x184c582498586c6))))) (q (q (q (q (w 0x341e3338d02960b 0x145c1e687950a35 0xe6c56b4d0988e6 0x197a685c6590cb6) (w 0x18e4237835715ae 0x16ec2e94ad79a16 0xe34006802c9a1b 0x343c369816a9a1f)) (q (w 0x343e04180850386 0x1512688c3590845 0x15d42e74d138806 0x345e2df82031a2b) (w 0xb268cc315069d 0x151c1f2838d001e 0x146a007c405010a 0x3424348402d879a))) (q (q (w 0x16142ee4d098d1a 0x18bc18c868c9a37 0xff43664d1d8cce 0x3486210835a9a3f) (w 0x115459d800506f9 0x1bce11286f29a47 0x3122692c3250d1d 0xe6c2cd4d27971e)) (q (w 0x2402694c655034e 0x2aec1fb49018956 0xca40b8832a9577 0xcae15d8bcc8653) (w 0x2adc1bf83c71551 0x1ac444e4d2b8d46 0xc9c3494d2d8d56 0xa5c57e4d2f8a2e)))) (q (q (q (w 0x942be4d318d72 0xaec32f4d338006 0x129425388009a6b 0x34e625a87f49a6f) (w 0x9842ff80ad048d 0x34dc69c88708bff 0x1fcc25388569a73 0x12441c98ab49a77)) (q (w 0x34f625387fa8727 0xc8c0b94d3f90d6 0xa1c05282469a83 0xb8c1434d438516) (w 0x257447c4d459a86 0x28161aa8a049a8f 0x35261aa83b3114d 0x33fa6a5c5911391))) (q (q (w 0xd8c4794cff8cc6 0x127432f8d3891e7 0x23042db88ce9a9b 0x20ac2018820919f) (w 0x3546318835a9a9f 0xd6a10ac20f0429 0xbec49246338c66 0x354e1ac84c8924b)) (q (w 0x122c3d54d5586aa 0x32960558ca48f57 0x23e2498c5311261 0x14dc51a48f98a72) (w 0x144e29a8512946b 0x318a592c53b1649 0x14dc5724c638cd2 0x2e7e3568b9e95cb))))))))) (q (q (q (q (q (q (q (q (w 0x28f25dec41f1779 0x14e462b4a3d8a6e 0x22ee2dc88ba98af 0x322a1f9c53707e5) (w 0x14dc6354d578832 0x2f9e3538be698d7 0x2dca611c52b1845 0x14b45b84b73872e)) (q (w 0x235e29b88d696e3 0x309a5f1c53717c5 0x1a9c5d94c27872e 0x310e1988c429767) (w 0x31e2600c6a31801 0x1ad46894c798d46 0x324e2dc8c929a27 0xd0a68bc6af1a2d))) (q (q (w 0x14dc53f4d598d72 0x2e1e0028b8694ff 0x2d623e5c52d0f95 0xcd452d4b598662) (w 0x241e29b890694b7 0x2baa375c5370dd5 0x5b46a54aeb8666 0x233e35788ce9ab7)) (q (w 0xd9253ac6a714e9 0xd544a343658a5e 0x274635689d0928f 0x24721dfc525077d) (w 0x1aac61f491d8d62 0x4f6299813c9abb 0x2f226afc33116d9 0x1ac456e4bc98a66)))) (q (q (q (w 0x34c61998d3095bb 0x29da266c3350999 0x1acc5804d618d72 0x2ba629c8ae89603) (w 0x2a4264bc529192d 0xcc45df4a918d66 0x25619c80948663 0x3a04bc525012d)) (q (w 0x199c5ab400f8a52 0x2c9e2938b2696af 0x2f8a5dfc52b1849 0x19b463c4be3897a) (w 0x31e62948d12984b 0x296a5acc52516b1 0x1adc5754a5b8d5a 0x121e2438c8c95d7))) (q (q (w 0x351a285c6650a15 0x14cc4a34c8d8a72 0x2dfe3558b7e928f 0x261a1dfc6b9077d) (w 0x1ab46af452b8a56 0x12e299804a930f 0x1332382c5370e09 0x1ae419844cd8d6e)) (q (w 0x1c2e35c870a8663 0x1f0204ac1130129 0x74c2d94d1385f6 0x101403583e49a8f) (w 0xeca6afc52706c6 0x182a26fc05309be 0x332a31dca6b0c76 0x13d42764ccb8862))))) (q (q (q (q (w 0x35961e784229ac7 0x2c226b3c1cd0db1 0x26f41a74b098006 0x219420287e8937b) (w 0x1f44202880a9ad3 0x35b6158834e9ad7 0x29ca6b7c3630ac1 0x354c2114a7381c2)) (q (w 0x35c612e82889aa7 0x61a6b9c0a9048d 0x22226bac247000a 0x12626bbc86506c6) (w 0x6c1454d7986fa 0x1a7c34c8c3e9af7 0x2eb615a8bac987f 0x54c14482611ae5))) (q (q (w 0x35f602a86bc9ae7 0x166e2b58b530b35 0x23ce201869911e5 0x22725a9ca7302e5) (w 0x1f726bfc8890aea 0x18546ae4d8189fa 0xd8c42e4d8385fe 0x361e33486a49b0b)) (q (w 0x24ec47c4d898a6a 0x1cd639a85829b17 0x19625dac4fd1769 0x9841444d8d84d2) (w 0x15d444c4d8f8cb2 0xdec2b84d91910a 0x2da60708b6886f7 0x5ca6c9c0e102a5)))) (q (q (q (w 0x15d44404d9584c2 0x18544394d978ba6 0x1a645da4d9990de 0x2f41444bb58d3e) (w 0x367627d88549b37 0x19326cfc4b519f5 0x11a424a47ad8f5a 0xde1cf80369b43)) (q (w 0xbb2195c2110655 0xc3c0b889ab0f6e 0x286e10b8a1a9357 0xb26d1c0df0511) (w 0xbaa016c5df0c52 0x8fc6544da58cd6 0x36a62d486909b4f 0x2de431d81810a9d))) (q (q (w 0x18d45e34dab847e 0x141c67d4dad8b52 0x18c0ef4daf896a 0x223a6d8c5af00c7) (w 0x2126d9c88d0c2a 0x8cc0b9478d8f1a 0x36de23486389b6b 0x36e644b86151125)) (q (w 0x20b2360c6c10e41 0x15d432447218c2a 0x36f601283f89b77 0x2aba6dfc4470c11) (w 0x1a645ed4dc1888e 0x5fc1424bdb8d3e 0x371656c865a9b87 0xc5e18b823305d1)))))) (q (q (q (q (q (w 0x36926e3c22f0a85 0x8c1454da5847e 0x2de401082889b93 0x36d41444dcb847e) (w 0x1cea6e6c02102fe 0x199c3464dcf97d6 0x2a8231ac6351ba3 0x1a3a34fc69f0d32)) (q (w 0x28e2391c723194a 0x28e624a849b0722 0x18da022c04503bd 0x341c33386351836) (w 0x18b4236865a9543 0x329600e8d7a9837 0x35ee1cc83970cbd 0x18e26e9c36d07e9))) (q (q (w 0x5ca6eac23f0466 0x6040b94dd78b1a 0xba405182889bb3 0x1c0dc4ddb847a) (w 0x377e07282889bbb 0x36d26b1c4271ac5 0x3786144828b0302 0x2f9e35387bb17cd)) (q (w 0x2c1626a8b050cf5 0x164461ecc3d1a69 0x379629886a49bc7 0x1a9258ec6d11639) (w 0x30ec32f4de78a6e 0xb1c2c68de98cb2 0x37b611682769bd7 0x37be333831905d9)))) (q (q (q (w 0x2f7e3358bdf0eed 0x1a3a6f8cc130011 0x127c36c4df38cca 0x17842d384229beb) (w 0x5ec4104df78bba 0x85c1a74df990b6 0x37f611a82869bf7 0x10b4202840f125d)) (q (w 0x10bc26b85410362 0x1c643b3891905be 0xce408986fb0e02 0x1ac1fb885c85bf) (w 0x5ec16f81f300ce 0x223443b8339045a 0x1f84440883b1052 0x220216fc2251026))) (q (q (w 0xb7e16f842d8b7e 0x2de1358105016d 0x37f2082c49d05bd 0x9ae002817317ae) (w 0x246528a2d13b1 0x7dc082826b0262 0x13d433286a319fe 0x145c30e85850bb2)) (q (w 0x19642c7835b076a 0x37ec10d82111836 0xd3c349868d0cb6 0x3ac26441059ba2) (w 0x2da10dc7af0202 0x1c0b9821b0492 0x161428b81050006 0x306c32c865b0b1e))))) (q (q (q (q (w 0x8446e88cff0d26 0x196205bcdfb069e 0x2de1a780b70bae 0x2da082c5851701) (w 0xd3c1088dfb1762 0x86e2b98510816f 0x2a1a124c91f016d 0x2dc2c886590d0e)) (q (w 0x188c32c40b78492 0x9ae61980b68493 0x150216fcb1f016d 0x3242538c23129a) (w 0x187632885dc8a23 0xc8c10880b71ba2 0x18a48fc26b05be 0x8b441d4063837a))) (q (q (w 0x2c7e0358860945b 0x1a3432882110bb9 0x9ac16f8323016e 0x20a40bd87829837) (w 0x54a3c1c42d066e 0xfec24884df01de 0x1e0c05f84949867 0x1ec619835d06fe)) (q (w 0x108c0318003000e 0x57c1e6851b08ce 0x161432a8d2f1102 0x17745a285df0ae6) (w 0x306c35186650d02 0xb2415d828f123e 0xb7c1918211016e 0x1874349406384d6)))) (q (q (q (w 0xb7c108832300c6 0x1b32031c0b704d6 0x13f4409426b8d62 0x1ac446442df90ee) (w 0x1fec25a888e8c3b 0x1e0e19c8c888cab 0x1b9248fc6a31a65 0x5ec4434c1b990e)) (q (w 0x2f3c42e4c33905a 0x10c42e0842d10d6 0x1fec25a8a8f14ee 0x1ac427e811302ba) (w 0xce4446888f1026 0x894331855100c6 0x21dc333883b02b2 0x28e42764c898cca))) (q (q (w 0x34ce298844714e2 0x37ee19c86a90d41 0x7cc0f6803d13c9 0x1f1619c87c493cb) (w 0xd126fec46f1205 0x37341454dff8406 0x8ae115827a9c03 0x30da701c2bb050d)) (q (w 0x10c463f4c378b1a 0x1340218c6c98ff 0xf941b1888098db 0x28a444f884e9c0b) (w 0x1c3638681f29c0f 0x87a704c5c110b9 0xa6457e4e0b8342 0xc440da8da495fb))))))) (q (q (q (q (q (q (w 0x33161628cc49c1b 0xf92707c23f0c19 0x2912708c3630b7a 0x13fc39c4a4582e2) (w 0x38561558d589c27 0x1732579c30315e5 0x13fc39d45cd8812 0x12c454f4e178a06)) (q (w 0x384e2818e12953f 0x1cd270cc5e51a85 0x4c0be4735832e 0x1b1437881ed03e2) (w 0x5f627d85448027 0xfda378c5071019 0x38760398e1b875a 0x1a9270fc5850cb1))) (q (q (w 0x941fd4e218a66 0x324e1068c929c47 0x29ae3088a6b08a1 0x203428384050d99) (w 0x389e20287da9c4b 0x2c164a787671609 0x5f6354841102f9 0x1b426e7c4091b9d)) (q (w 0x16342a74e298672 0x38b627e842e9c57 0x177222dc45b0c41 0x2e5432f46218b22) (w 0x38be16585a70b22 0x285a492c4fd1249 0x188c3474a178672 0x266c3684e318cc6)))) (q (q (q (w 0x1c5c50b49339266 0x32041fb499b8e4a 0x1b3c50b4c81914e 0x13f43664e338ef6) (w 0x38de29d88569c6b 0x2e26372872f1711 0x177c4d783d106b5 0xa740bb82749c73)) (q (w 0x38ee258853e853b 0x153271ec2ff1ab9 0x281a71fc6c50dda 0x116c2f94e418c5a) (w 0x1bb43d2854d0bde 0x5dc22dc6c50d8e 0x1bb60fb81f282ef 0x1a3a3d2c1af03d9))) (q (q (w 0xe242c14e438c52 0x71c0e685d10b9e 0x38e62368e389c8b 0x3112723c06b10ad) (w 0x1d8c25b4e499c26 0x16ac5c6435386a6 0x348225bc5df0bc2 0x2e3625b8763883e)) (q (w 0x168a627cc4f0515 0xef422f824d02d2 0xe1c4a7867d0cf6 0x245c1df86f30e4e) (w 0x13ec17e86b90672 0xb6404e823082d3 0x2b5a04ec33905ba 0x3422118cd0b04c2))))) (q (q (q (q (w 0x34862ef824d968a 0x145a725c4f514ed 0x25841248e310736 0x165c1cd865a9c9b) (w 0x2b1a727cba10c5e 0x170442b4ac7834e 0x161c21085e09ca3 0x97413182868843)) (q (w 0x16ec10189869ca7 0xaec2c28abc9cab 0x202c07a88649caf 0x39664cb85c10402) (w 0x2194100806b03e1 0x80407a4e5b90aa 0x396c3b68849101e 0xbbc0d68c951cb2))) (q (q (w 0x1c0c29a853b0d46 0x25ba07ac5430ef6 0x1db44244e5b8402 0x396472d8e5d90aa) (w 0x14ec07a82f5192a 0xa6440240f58a6a 0x3986252888e9cbf 0x14d45fe8a6501ea)) (q (w 0x398e72c8a7681eb 0x2144732c43113ed 0x1e6c73183351092 0x23a2733c5430ede) (w 0x215443283350b82 0x399e2a189191cce 0x399c42983351cc5 0x399e2e087c09cc7)))) (q (q (q (w 0x218c19a8201060e 0x1294429889d1032 0x8fc5fe8a651cc6 0x53c07a8289044e) (w 0x3d629d85350296 0x398e44e84fb10f9 0x1ea41a186750c95 0x39ae1008a0a9cd3)) (q (w 0x24ba736c4310be1 0xd742b7492f8082 0x1f840aa80f49cdf 0x1294202886281eb) (w 0x1db2738c5430a8a 0x212442984a51cb2 0x1dec39789bf10aa 0x55429a8bfd1ce2))) (q (q (w 0x329c1478a650a76 0x1f0207ac7e101ea 0x7441974e5985ea 0x2232197c2ed05e6) (w 0x74c1774e73847e 0x3d273bc1db1ceb 0x164445440f582b6 0x37d260cc65f1832)) (q (w 0x8241a34df58946 0xc3273cc2950413 0x104444b430d8d82 0x39ee183880a8d83) (w 0x16ec42d870b10bd 0x1ee456c4e7d8b7e 0x39f256cc6d11712 0x14d44074b898b82)))))) (q (q (q (q (q (w 0x2b665c48ad89cfb 0x2e2666385071cf9 0x39fe0ed81d51a35 0x29946b58b890a89) (w 0x1704368876f02b6 0x3a0653283071016 0x3a045328b8915b1 0x2e3256cc3350a76)) (q (w 0x2b644484b898426 0x3d642680f502aa 0x2b3a56cc2011ccd 0x12943f34acf8aa2) (w 0x30225c6ce710a86 0x3022733c8191ad6 0x399c283889d1ad2 0x288c3f04c09971a))) (q (q (w 0x352e10b8d4a9447 0x5ca738c39f0069 0x73c52f4e818b22 0x216a741c6a3179a) (w 0x5ca742c5c10b7e 0x1b326d5c6a31b56 0x2252743c4110b76 0x15142a18411094a)) (q (w 0x141c1178bda9d13 0x3d60ae80f4845f 0x3752745c299111d 0x101442c4e8d88e6) (w 0x150c2a384fb1d1f 0x29dc2028d3a9d23 0xe6c2644e938d9a 0x3a5632d865908da)))) (q (q (q (w 0x178274bc4fb0eb5 0x107474cc5910432 0x27ec0e487ec9d37 0x27ec51587f08393) (w 0x28ae06487fa93f7 0x25a74ec2970ff5 0x218427d876d0b7e 0xcd43f84e9f90b2)) (q (w 0x170474f88649d43 0x80c3e04e9f94ee 0x3a96311888c9d47 0xb1631782c50cb5) (w 0x912753c62315f1 0x38ac57c4ddd9bba 0x188c53681729d53 0x2ee05d81089d57))) (q (q (w 0x1a4246fc8df1a19 0x3ab628b835b0b4e 0x3abe2df817b0f2d 0x26fa758c1991701) (w 0x13f404b4eb3851e 0x3ad6252888d1026 0x270275bc19f050d 0x2706351817103a6)) (q (w 0x91400381b91771 0x1a8c4e08d030c5e 0x3ae6201885c9383 0x39d6351831d1ce9) (w 0x29b412484c31d51 0x188c11d81730596 0xb141224ea98d46 0x6e42d38007172a))))) (q (q (q (q (w 0x39d435182ef1382 0x3aee51188c89383 0x5cc5368e2f093a 0x270470483190d0e) (w 0x101471a4ebd9cea 0x211442487d71012 0x39d47548ebc9d7f 0x288c3664ebd88f2)) (q (w 0x73c28d83cd0bbe 0xbbc70484f508e6 0x1a8c18e86911ba2 0x396c24e8a6c9d83) (w 0x13d442687e102e6 0x188c67f8ad505ea 0x127404b4e5b9a3a 0x18840b94ec389fa))) (q (q (w 0xbd43e081f71452 0x1c35181b91772 0x321c3bd4621848a 0x396c7048620990f) (w 0x3afc75e8d1d1d82 0x174442746219c12 0x1dd439789b3068a 0x288c70385470ef6)) (q (w 0xb2c24e86590b22 0x3824343817314da 0x258a72dc2f50b3a 0x26cc5118e07068a) (w 0x1dd42b985910e5e 0x41c2a186590ef6 0x38240b984f5093a 0x258e3118ad51d56)))) (q (q (q (w 0x33144308ec31831 0x16fc0b988591016 0x8043e04c198b82 0x2b643f04ebd8fb2) (w 0x3afc75ecebd15b3 0xc7472d89631832 0x18841768def05ea 0x55407a853b0d46)) (q (w 0x18860ad814b0a6a 0x73c316824d096d 0xc7473a82ef178e 0xc644e0424d8d46) (w 0x9347548e2f02e6 0x10c464f8540896f 0x197c4288613093a 0xb2c2c882490cb2))) (q (q (w 0x89c25b8d1d02e6 0x150225bc24d08f2 0x7dc24e81f112d6 0x38bc2c885dd0cbe) (w 0xbcc0b981ad0596 0x13f412684b71bde 0x2024427840500d6 0x1ae435a88450fae)) (q (w 0x52c0ad86950d46 0x3d429d892302aa 0xc746d444b78c42 0x12de29a84b68c43) (w 0x248e5c684fd1ccd 0x12942028bc11cd5 0x258e43e88250fba 0x223c3f08e6b1051)))))))) (q (q (q (q (q (q (q (w 0x258c491877b0e5e 0x16ec42f496390ba 0xa643e9496b8b82 0xd0c10089c18fce) (w 0x262c4b14b8d868a 0x14ec0aa815b109a 0x15cc5db44b7896e 0x12de29a84b692c7)) (q (w 0x380255cc2031571 0x151a5e0c2c101ba 0x37dc5118e07190e 0x67c32f849d098a) (w 0x30660ba82c10332 0x288c7038c870a89 0x39d434884f5049a 0x6b47048c191b6a))) (q (q (w 0x30660ba86a305de 0x321e422806b0fad 0x1cbc381834503e6 0x288c70385470ef6) (w 0x197c24e84c51bee 0x5cc7048199033e 0xb0460c82f5063a 0x1772262c1750466)) (q (w 0x5cc5eb81991c5e 0x1ad4427824d1782 0xa2c26282330d72 0x52c0a7815b0512) (w 0x12dc07a853b0582 0xd5c4d780ba849b 0x6640cf8aa11bee 0x18d473a8173033a)))) (q (q (q (w 0x8cc11f89ad0d46 0x216a05dc28b0512 0x3af42e085bf1bc2 0x262c05d82f5063a) (w 0x8fc73a86348177 0x131635182ed02e6 0x265c5e0c8c71245 0x2ee4c580bb1092)) (q (w 0x5cc4c5c31d0989 0x1e5a159c2bd0566 0xacc05d42bd80d6 0x5540a5814f02b6) (w 0x93425b80f50a76 0x5b44c540bb8a6a 0x2ee67480ba81eb 0x93655c851f18f1))) (q (q (w 0xace2018c1f18f1 0x12de3f484fb0fb9 0x108a28fc6a31ced 0xc1c44b4797879a) (w 0xdf424b498b902a 0x14e405d886a892f 0x1414280873a8177 0x141618086c68a03)) (q (w 0x2bca60cc4f50a89 0xbec4094c1f8552 0x201c71a88369a3b 0x170420281550a6a) (w 0x3a6d4c8330faa 0x202c0b5806b0da6 0xbec17b82f91cf2 0x1b543a689190e5e))))) (q (q (q (q (w 0x80447486e50f82 0x1f6417d8ad8801f 0x2492007c00f0fa2 0x1f4c40284050402) (w 0x5540078821104a 0x36a4704853501e2 0x1ae405d8cb30a76 0x20ea007c84d02b6)) (q (w 0x25b44c046d38176 0x20dc14584fd02ea 0x55429a814f100e 0x2606726888c92db) (w 0x202a56cc2010fc1 0xaf617d87d1057a 0x36a642c81131015 0x1ac3e881130fb9))) (q (q (w 0x1c5c0f982db1b52 0xaf448b87250df2 0xbec08987c4857b 0xaf410087d10fba) (w 0xa2c1448175044e 0x38240aa8535029e 0x3c36982c10a76 0xaf60ad80bb1966)) (q (w 0x350a369c4f70db1 0x12945ac46f98302 0x36a61c1809a922f 0x21643ec820116b1) (w 0x55429a815b1016 0x2d664318833094a 0x1dec4b6872f1d65 0x248c100840500d6)))) (q (q (q (w 0x14d40ad88370faa 0x248e5ac85c102aa 0x1f9c3e889170fb9 0x21f44928818922f) (w 0x249425288c8924b 0x55429a8917080a 0x14ec4918b590b82 0x32cc435800f057a)) (q (w 0x1f72007c15b0176 0x56c0aa85351782 0x2d642e0800f0402 0x2ec4358cb30a76) (w 0x3e42686b9057a 0x38b41f2847b0a81 0x1c043b3874d1232 0xa2a05dc4fd0df6))) (q (q (w 0x7cc1a38175051e 0x3e29c800e857b 0x5ca23dc5850cbd 0x60c00446fb9bde) (w 0x1bee6da86fa8e03 0x37403b81831969 0x36d455e4917805e 0xd0c472898a9247)) (q (w 0x223c75a8876924b 0x2d660da817292db 0x104a5e0caf31c2d 0xbd40ef44138ea2) (w 0x32d66a8865a8ea3 0x25846a8c19f1a85 0xedc4974def8cbe 0x24be2c88910876f)))))) (q (q (q (q (q (w 0x15cc5ad42cb8596 0x16ec1018afc96b7 0x1adc7514df78d66 0x38be6ea865a9c03) (w 0x38d60d3819b0ad5 0x2162726c22d0f89 0x204a72dc53b0a6a 0x14d44124e678232)) (q (w 0x39d635189c29cd7 0x1c0273bcd5f110d 0x100471d4ea38246 0x135c07e84d49c77) (w 0x135e101888a81fb 0x19326b7c17b1add 0x3aa635c8299094a 0x2062759c4031115))) (q (q (w 0xa644314e5f9cbe 0x1ae46894eb59042 0x3af627d88769a27 0x2b44854ebf9122) (w 0x387a305c6090c16 0x189c32c490b8c4e 0x3b0e27e88089d83 0x22762c1db0bb9)) (q (w 0x14e44354ec78482 0x3e0ae800e9d93 0xbb2765c3231b59 0x21ca650c6a31942) (w 0x223a712c7db1c4a 0x3b36448888b00c6 0x2312767c6b10d56 0x357c3f04ed1894a)))) (q (q (q (w 0x357c3ea4ed39102 0x36ec4474ed59072 0x1f8a6ddc8811116 0x1aac44b4ed79a1a) (w 0x26746d14ed98d6a 0x5c4110499d81be 0x30643484edb82de 0x3b760cc828a9833)) (q (w 0x267276fc50718f1 0x10542ef499d86ae 0x3b8e35a888a9dc3 0x21aa772c4111191) (w 0x16ec3b64ee792da 0x3bae108834e9dd3 0x218a776ce950d1d 0x2102777c7f3096a))) (q (q (w 0x288c60c4ef1896a 0x12d43e74c1983b2 0x151477784050fce 0xad46164ef38a86) (w 0x13160a584c4985b 0x8446d6802d0d21 0xc8c35185a9178e 0x53c0fb8c4e805b)) (q (w 0x288c2a34c4f869e 0x2df2016cd39005a 0xb415d80b71832 0x1a8c191815f02b2) (w 0x5cc29d85390a6a 0x392a016c00f118e 0x984031868f1a72 0x53c0af82891db6))))) (q (q (q (q (w 0xb415883211ada 0xb629c800f0d46 0xc8c15d84c519b1 0x52c741883a898b) (w 0x13160b98339098a 0x53c14482331075 0x131619c84c50562 0xadc1a7814f1db9)) (q (w 0x14ec70488c69833 0x1f6427e8e92918f 0x14ec29c8e5b1016 0x10146c08d6a9c97) (w 0x392c4638ef30a8e 0x38240af81590a6a 0x3aea463c00f0a76 0xadc0af88c7016e))) (q (q (w 0x2de29d8e09005a 0x2dc24e8def1a71 0x5bc15b8c19062a 0x14e429d8e09005a) (w 0xc5441d402d801e 0xb419c84c51832 0x12d444e402d909a 0x3bc43f740b79006)) (q (w 0x14c43788872898b 0x141c40c46f197fa 0x150c27d8d68918f 0x365472b4def8a8e) (w 0x392e5778d350422 0x395e44b85071029 0x2da6e9c3b31ba5 0x21ca749cef309f6)))) (q (q (q (w 0x227275dc803094e 0x3a4c6f748c7918e 0x1fac76f87fc9d27 0x21b43788c789dbb) (w 0x1bc675d8edd094e 0x6640d18b791879 0x352a76ec2b702de 0x25ac53b4edf82da)) (q (w 0x3bbc20188b09de3 0x24ca77ac5430a8a 0x98411b8e1f1d3e 0x53c108828902e6) (w 0x14ec29c853516fa 0x24ce2a1876f0576 0x7542ef815f0845 0x132412e8359065a))) (q (q (w 0x196470f839b1536 0x19f4309859d15de 0x3bde17a82bb0cf6 0x1dc44a789331122) (w 0x14ec29c800f0a86 0x24ce29a815917fa 0x17045be87bb1ded 0x127469d8ebb1c96)) (q (w 0x14ec29c800f1266 0x1eee29a815917fa 0x36d4499c14f0511 0x1eee15d87bb0656) (w 0x392e53b8e9f1ca1 0x29da21cc4390511 0x2ff40078d391c12 0x14d429c853b02b2))))))) (q (q (q (q (q (q (w 0x1ac3ee47bb8f76 0x2ff453b4e5190b2 0x14ec3dd896b02b2 0x288c76b4e9f8a6a) (w 0x313c0af81f700d6 0x253c33d82f516fa 0x1dd43b887031366 0x15cc37886130ef6)) (q (w 0x353469d8ebb15de 0x14e40078e9f093a 0x25ac29a815917fa 0x1bc615d853b0f76) (w 0x53c0a58e831bc1 0x14e469c8ef0989f 0x14d40ac8bfd0de2 0x1bc600787bb0a76))) (q (q (w 0xa2c144823f15ad 0x5bc76f814f189e 0x36ac72547bb856e 0x306419687bb1a72) (w 0x1bc40b7816d056e 0x14d4007815917fa 0xbba378c53b0a72 0x33643784dab8232)) (q (w 0x3a0c6e681869c97 0x53c0a58c4f0516 0x3b5e72582bb1d3f 0x21f44388bbf1131) (w 0x15c42b9835d0c9a 0x8fc2ee89a70aa2 0x52c176851f04fa 0x14e429a86a30422)))) (q (q (q (w 0x332c430451f851e 0x3b7e42b880b10b2 0x216a778ced310d5 0x218c3ec885f117a) (w 0x39dc4384ef78fe6 0x1ac7024e778fce 0x39dc67d8cf91b32 0x8fc2a8859b1dee)) (q (w 0x288c0a582ed04fa 0x1d1c4a288b30a3e 0x2ff42a1876f0ee6 0xac40b9815f02b2) (w 0x1a743518e9f051e 0x3b5c69c853b0a6a 0x392c3788539001e 0xcb228fce4b15ee))) (q (q (w 0x5b40b7832d82b2 0x313c778885c95ef 0x150c3b787470d3a 0x1eec69c853517fa) (w 0x14e429d8af70626 0x147c15b815f1832 0x19ea189c00f0de2 0x147e43988711b32)) (q (w 0xb601683131099 0x83e10782111445 0x1322189c6310991 0x9244b08c470b26) (w 0x22cc23182568b27 0x15d4467840d0776 0x95e30e8a770f8e 0x224a378c1711d95))))) (q (q (q (q (w 0x2bde44b88791d2e 0x28ca2c9c6630b25 0x313e145849b004a 0x240c1ac84730749) (w 0x240e20188c8874b 0x12dc43f8cd11d21 0x2bba702cef31d26 0x17de2fb86051776)) (q (w 0x2eee32c85630c1d 0x392e248864f0ad1 0x392c24685651a69 0xa247018bbb0bea) (w 0x12342b84bbb8bee 0x159424d4e038506 0x1964701828b1d27 0x2eec30185f915de))) (q (q (w 0x3b141a745f78bee 0x159448246038422 0x844267835b0932 0x11bc3074bbb967e) (w 0x12dc75e86c09c07 0x1262360c5470a86 0xf3428c4e97982a 0x241c30088d49d3f)) (q (w 0x23563528a9706e6 0x133a75ec0590121 0x47c2754ec586b2 0xaec6c78c3c823f) (w 0x24a42ec8bce9d97 0x3b5e0c18009075a 0x3b5c0c389f30e09 0x97411a8d6d10d6)))) (q (q (q (w 0x31c466a4ed78aa2 0x13aa66ac5510d4a 0x1a942f0866f07d2 0x84466a8a3319a6) (w 0x133c236835902e6 0x2b424d84950722 0xa3400280070152 0x3ba44334cd5970a)) (q (w 0x3ba64398d3910da 0x3bc644b8a751125 0x1eba74bc3731d2d 0x36f65c289f31b7a) (w 0x1f245c280250f5d 0x3be624a84991def 0x222a37cc16f0df1 0x23a448c87e111da))) (q (q (w 0xaec19589229df7 0x26ae11989aa9247 0x2252376c6ed069d 0x3a5c7744ef19de2) (w 0x3ba635285510cda 0x165c1ab839b1735 0xaec55e8233187a 0x1f8c67c88c09737)) (q (w 0x1a92460c7e71196 0xd3c0b781811a8a 0x378a67cc2b7042e 0x1a926f1c2b702de) (w 0x15446384efd85c6 0x3c0610b8db49dff 0xdcc57284691675 0x3c161b984989e07)))))) (q (q (q (q (q (w 0x275a775c3231dd5 0x175c64449d78da2 0x35b4130868f0d26 0x1eac3044f078642) (w 0x3c26331862312c2 0x125424d8391099d 0x3c362ba89d69e17 0x20e441e88bd0fa9)) (q (w 0xdcc46e48bd9082 0x337666e883691bb 0x36865078da10c6d 0xa2414581991b69) (w 0x17dc3524f0f9a32 0x16244e44f118576 0x3c560b682171e27 0x369a78bcde31245))) (q (q (w 0x12345334da78a9e 0x7641104a678046 0x3c6e3af8c229e33 0x161469a81011d95) (w 0x223c6c188128203 0x360e448883b111a 0x2df269ac5851a69 0x1f9a78ecedb04d2)) (q (w 0x3a1e44a88c71d0e 0x343278fcad71a85 0x3c862ba8411040a 0x237a791c025030d) (w 0x35d46a148df8aea 0x8146104d75957a 0x6040d1856a9e4b 0xdf64ce837c9e4f)))) (q (q (q (w 0x1dbc6048e2510ad 0x104472b499d8da2 0x1ea453b88c91182 0x18942644e258da2) (w 0x34d470f8f11169a 0x10e607584389caf 0x3c465fe8d3914ed 0xa2c30186051d25)) (q (w 0x1a9407584390512 0xac20780849d27 0xf0c2d181eb03ca 0x19f421482dd0386) (w 0xbfc2178113027e 0x1b8c3678765129e 0x204c3f088770dae 0x1dc43fd883b1122))) (q (q (w 0x150c435877b0ede 0x170c0ac8bfd1e22 0x3a4c69c86a50cd2 0xcf40168e571e2a) (w 0xb4352413f99b2 0x2ff468f41c3867a 0x76c0e186690bbe 0x10b40b9821116fa)) (q (w 0x4fc0ac8a9b046e 0x329409889a083d7 0xa2c22381870006 0x267458580eb189e) (w 0x3c4430184388787 0x1a946008d870b32 0x56421681eb0786 0x7ae19e802d027e))))) (q (q (q (q (w 0x7aa1e1c16d13fd 0x2a6c11b83c319b2 0xfea09fc13f02b2 0x7ae241835d126e) (w 0x3b2c237848d0991 0x161470f8c35169a 0xfda1e1c5511a6a 0x360a214c979126e)) (q (w 0xf0c21cc1591a72 0x97437645a3827e 0x1dec12386038e06 0x19c03f8ef3000e) (w 0x3b5c22482468dc7 0x1bb623c8cf9152e 0x1c12386030dc9 0x19c3768e0900fe))) (q (q (w 0xa2c0ba893b02a6 0x2e1c2d180eb0512 0xcf401686a50cde 0x2fc07c45a3827e) (w 0x21c033813902a6 0xac207893b010a 0xd3c3c581f7166a 0x1b5c36f88b30d8e)) (q (w 0xab415282f50616 0x36bc61f877b0ee6 0x131428386150d3e 0x1f54403883f1082) (w 0x168c19c87ef1086 0x1a9433781590786 0xcf40168553170e 0x35aa015c13f0b86)))) (q (q (q (w 0x10a2043cd690a0e 0x232207ccdbd01ce 0x291a09cca77010e 0xa960758c4f13e6) (w 0x20d4419806b1309 0x4e419c87d51072 0x1a9433780f9054a 0x2bbc32c849d0bb2)) (q (w 0x29cc216833d005a 0x35d412e834f04c2 0xa960ac8a9b1402 0xab605b8507199d) (w 0x1b443b781391de6 0x1b3415688c88853 0x1a9433780f907fa 0x29cc1528cd90852))) (q (q (w 0xb40ac8a011aea 0xac216813f067a 0x174c10d8d5c8057 0x1f8440982ff040a) (w 0x26d441d88911116 0x151c3ba89b301f3 0x129c436413f9446 0x104407c421b8ffa)) (q (w 0x205207cc88b0fc2 0x3e2152c7d10822 0x1b0407cc7751366 0x70c33485f71a7e) (w 0x564015833d005a 0x4e64da8138855b 0x19a478880eb11a9 0xcf401689b50d4a)))))))))) (q (q (q (q (q (q (w 0x17de30286a48b47 0x34e40758289092a 0xab42d18139093a 0x56419e802d0056) (w 0x3b54419413999b2 0x129c41a42ad906a 0x17e432d46038fde 0xb409f86a5093a)) (q (w 0xa9209fca9b067a 0x225a2fcc8c9154e 0x1a7e2fc87e91dca 0xbfc58e46c19152) (w 0x1b5e454853d054a 0x1bb63f584a71019 0x184c36b86cd0a0e 0x127475d86030cb6))) (q (q (w 0x61a36bc8a90d82 0x342c2ff89a313fa 0x4fc36b80eb0516 0x56454d82370056) (w 0x34e4360413f8272 0x1e2e45485f88daf 0x3344716871d0ef9 0x333c24a8427088e)) (q (w 0x224441d878b093a 0xb409f86d701d6 0x2a6c113802b067a 0x4e666c813902b2) (w 0x2a6c76d825d069d 0x3c843e7413f9e3e 0x22ac45889b3096a 0x1df63508e870e3b)))) (q (q (q (w 0x1e2e61e8f1d0cb1 0xce442084c5045d 0x26cc68685730f16 0x10441028bdb0eea) (w 0x201c41f883d0a0e 0x235619c88430faa 0x26163e88f251029 0x3e628380f90a85)) (q (w 0x26863f48f25112d 0x3e64da898501f2 0x10443e784a70fb5 0x19ec3df89190a8a) (w 0x86c376850705fe 0x11a472586031d76 0x3c746a186390aca 0x3e424e865b0c26))) (q (q (w 0xcf4016878b0ae6 0x4e401581590aa2 0x17e64da85f881f3 0x18723dfcdb30cf5) (w 0x1fa444e88970822 0x362a2fcc9b50bf2 0x1a941b9866f0dc6 0xa24145849902ea)) (q (w 0x333c69c850701d6 0x3e42fc849d016e 0x26d419e802d170e 0xac09c815911aa) (w 0x223c38e86a081f3 0x26d407c813f1c4a 0xac09c815911aa 0x225c6bf89a08057))))) (q (q (q (q (w 0x36e471e40f99152 0x16ec44b883d102a 0xaa09cce870d3e 0x60c4ec402b82be) (w 0x1854467413f8012 0xae0ae802a8bf3 0xd6a371c8bd0fdd 0x178430083a308ee)) (q (w 0x15cc309856b120a 0x22cc447864d0c96 0x2ff428e85430ee6 0x56414786a50cd2) (w 0xaec2658d39069a 0xcf4016802b0572 0x19f409a8bb48e3b 0x20dc36f894f01f6))) (q (q (w 0x1dc43f78843100e 0x150c19c83a10ef6 0x3c440b9859d03ba 0x32a433489a717fa) (w 0xa3c38e842d0a9e 0xd340ac82b70562 0xac15d82b91a72 0x20ec19c869e826b)) (q (w 0xae469c8159136a 0x4d40eec02b0576 0x5340a380b513de 0x3ac070827f0502) (w 0xae40ac82b1017e 0x2dfc40941358056 0xff42ce883b1122 0x15cc2f085dd117b)))) (q (q (q (w 0x1dcc459888f0c9a 0x2ff469c88d58a86 0x3c2c2b38e02920b 0x2fc414685678936) (w 0x241400482410896 0xae414786a50cd2 0xac1a681590576 0x241619e802d026a)) (q (w 0x24140c38ec70519 0x241609a802b056e 0x2fc4146856714ad 0x77400482410896) (w 0xae419e802d120a 0x159e09a802b0576 0x1a943348bfd11a9 0xb40ac834d051e))) (q (q (w 0xae415d8d39067a 0x118444848d58056 0x11863b8894f1026 0x108c2b183591775) (w 0x16742ef8b450bba 0x1baa2b1cbfd08c2 0xd64785490580f6 0x177c5a286050846)) (q (w 0x11842b1859d051a 0x2ff41a682bb0572 0x20ec2b1c6a50cd2 0x1a943348bfd0a86) (w 0x5cc0ac833d005a 0xac48282b1056e 0x261609a856711aa 0x261470285630989)))))) (q (q (q (q (w 0x1a943348173120a 0x56415b82bb0562 0x159c09a802b0572 0x158e46a833d005a) (w 0xd342f088bd134d 0x158c09a82b719a6 0xb401582bb11aa 0x34ca2b1c159067a)) (q (w 0x11245ec6690252 0x5cc63688f900a2 0x2ff470284610b3a 0x20ec05e85a3117a) (w 0xadc15d82b103ba 0xd341a482b902b2 0x158c2b381350056 0x168e2fb8a32808b))) (q (q (w 0x1f12360c3390d81 0x1b0405b8ccf05fe 0x168c03d88f90216 0x89c37183390dae) (w 0x1140c388a9051a 0xb409a85670ac6 0xadc15d828f067a 0x11601582b902b2)) (q (w 0x1a9438e8605086d 0x1405a833d005a 0xac15882b902b2 0x1140738183051a) (w 0x34a4303856c816b 0x7745ae8379086e 0xb40c1828d016a 0x114073802b067a)))) (w 0x54c3348130816b 0x14001807d0d4a 0x26b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(7,14966530142),(9,50180588158495484242769527087340797992),(20,84629271881429188815798289),(21,76169447916704787936051294),(22,1004403330808266816),(27,1049431082355728518),(34,5111768917316847451087491570860126),(37,8080651300866537078923),(48,9334975834338937225364),(49,139104932995265),(67,9298086840444423741521),(74,7160007531152248088733600763568157),(75,316947410437921443199100575822),(77,6937420966373282454330931436748870),(78,6368958884011645846577117779017768),(79,916177787583101432530488442964),(88,47189460052425859839010432891090083866),(90,5111768928801901005375740694233182),(91,1135043455740772441),(93,50346741638170324028119851330840010766),(94,14429921343),(122,626472621507308656729961898138),(124,5111781310923741823191437573603416),(126,7017998477485664975873325538689030),(128,623997044361412295407449858201),(130,9187564043226314096808),(143,67103500542408132071235723),(154,73450434828304837321605255),(156,343045836833112695086509492257252837097534),(158,619036216264346319887313035407),(159,1040432681274458250),(180,309521281802295609596207128624),(181,222104838832168),(187,61479310120983581738122350168600051751),(190,12987070839973661597713),(225,1126006021996675166),(228,1116992773347090489),(245,56829000027305396642562644254539833366),(260,96718788228421268019683345),(263,927847637990088785),(266,106114953126033),(269,1080981568514555993),(273,131954281685136),(274,95),(277,93694038682141518159069203),(279,309521584070648503351145373713),(280,623997044361407791257462661287),(289,73450582456316567458594962),(292,1139547611231748280),(294,38689795687284130762580033),(298,1116992773280178230),(299,21270163250965454835974139129239371838),(309,4464607513479943422014),(311,11879669898),(334,11437526295343385690153),(338,1080949682140225564),(342,827013467373396172145332961338),(345,38689795687281931739324464),(350,53175245572228331540166958255178121230),(354,1139547609419391129),(357,1121528812796190873),(367,14631010397),(390,37478951172067865624117276),(393,75264672153005564112576664),(395,6899906541816393212058),(404,1135012671898730652),(405,9187564022332975931565),(406,9298028311794029068460),(407,623997344747949569275357003930),(408,616566985867709921997995122747),(411,12483739711),(424,133056410730662),(425,36271058496239748084465688),(434,846851936235817990384456908807),(439,9187519002281500024982),(445,8523413693231168536710),(446,313095671084377735347016511341202330681478),(457,70428415494743934782554318),(465,127007620407462),(466,5111786265102304357594811292303545),(475,3099417838839008919579),(479,4612095889978306289712),(481,5111783787408689523977829305737368),(496,100949364644907249755070534),(505,7933036814230610911367),(521,33853022367048455967801360),(523,116562259992721),(525,954876934080757899),(528,1085494517279621265),(532,41875712414885005511735492243574472766),(534,1884271),(535,104575551798932480008347677),(539,8523395679382683443335),(540,623996742129835773669026234462),(557,7504798598752878630140239046606888),(560,106697001442636092144320571),(573,1121528813870317752),(579,977399330801049742),(587,569517707998579937309006938246),(592,1824024375511933004),(596,76171477306276165937881288),(603,1135026962529230864),(605,999917329071677587),(607,119311441690777),(610,1116994972370542650),(613,136354006220952),(614,4464621029226359300152),(619,16106659889),(623,121509726740635),(640,224306613780509),(642,15089729419808250069021),(644,37480131907821365445066780),(645,9335052420825128337562),(646,121510733349021),(648,284754622187009191975177347097),(649,139102919409821),(651,139103053611165),(654,138553297944732),(655,7707939646129764596837884078243900),(661,34760011924706101771681818),(676,995415378980602012),(685,111829918476953286232129607),(701,36573880323514957748928556),(702,8191327264457341853834),(703,8191327264457945694343),(713,626472924476808980763803721880),(717,9150666051479267508390),(720,37783101318056363772248104),(739,62480206489913438793579396460169379896),(742,111225898334040836929290317),(746,9187577559523492823249),(758,2140056523923073073162),(763,133605562671283),(764,309521584070648511599563440190),(767,134704335896755),(769,963872585039945786),(773,75566866831521260429058230),(782,4464607513479674986558),(784,9335178533709792370861),(793,1139545409590984885),(794,626473226892803394847127330996),(797,76171551124784806201032882),(802,7464243683368047276311046189948976),(810,16644243545),(814,1121530461661241528),(816,1121523865061097589),(843,9335178504020159578250),(845,41543283761114278759935602358188392587),(847,5111761478492498133151656820015166),(848,1909596618132013118),(861,213856219643910),(862,69521425946094037854437510),(863,33853797224871843798024232),(865,222652312666118),(866,213308745809960),(867,224853617901608),(868,3449143),(869,3023169),(870,4722861930511877144638),(871,3547451),(872,1860057022230937662),(873,28110882955774701039091752),(874,3514641),(875,343045836792523125540901217143859968720958),(876,3099395317540793450536),(877,3186967),(878,3514649),(879,3547417),(880,3514653),(881,5030631862444568748933781903589432),(882,1945625415150977086),(883,9335178507319298637978),(884,4575283464424284061736),(885,1040449725315334286),(886,963856092365529116),(887,1049460773398061206),(888,76473782579687914745634989),(889,37782289566731082345701424),(890,164378196393990),(891,3350827),(892,8929264565456276480169),(893,9334894775044209442970),(894,963870386017198219),(895,1364661063220183102),(896,1040432130444902538),(897,3547439),(898,968387729405624455),(899,3383607),(901,5050916748228279681007576045568060),(902,91282385702894018566160398),(904,3547447),(905,36269877760486248263516184),(906,3350841),(907,3383611),(908,3416379),(911,5030636811788055126606656084033682),(912,9150404784419448447030),(913,626473226892803381103231918235),(917,3568463639063061007711388376271473690089603128),(919,3547457),(920,3187015),(921,3099395317538511470598),(922,36271648864101102483046444),(923,3318099),(924,222656742391880),(925,224306009833544),(926,11806479192865622130736),(927,179775788908616),(928,25390246441294180282368039),(929,3187019),(930,1121515068766748853),(931,3383631),(932,2810191),(933,3481935),(934,3514703),(936,8707655931444491026493),(937,186372858675272),(938,1585386929964130384),(939,2810177),(941,316947410142773538019747749910),(943,3514711),(945,132505379938449),(946,3383643),(947,3416411),(948,3514715),(949,38690238436155800974721084),(950,563010432668467262),(955,9224471048769685119159),(956,76171477306276165937889480),(958,2810231495004349300828808992698801677293789246),(960,3449191),(961,11437499272096421175334),(963,76473782584190413452181704),(965,5111783787408652634993281514004624),(966,13614057440757258764296),(970,139103053766856),(971,995410430440046736),(973,3383667),(974,3416435),(975,3449203),(978,91277957943856334503256102),(979,96718788228421268221132829),(981,119861331779735),(982,38690090808160015769862200),(983,73148498426729117535846534),(984,38689094629935190389702730),(986,1085489020191482032),(987,11544125595),(989,76171514118679177689751721),(990,316950433269060387975448985662),(991,114857103538391818491887676),(992,38689684934738452953923632),(993,138554371612844),(994,38689684934735703973445658),(995,1891582219622531134),(996,126457998663827),(997,316947410474810426097557692478),(998,137453114974355),(1041,1004402780179947574),(1103,105562780868657),(1104,126457662546031),(1105,14832836817),(1106,999912930286878801),(1107,999912930287362190),(1108,16108011631),(1109,1117019161626460249),(1110,8486186887577791701081),(1111,37782990570027481072795677),(1112,1117024659184681049),(1113,3449209),(1114,3088705),(1115,316949224343213728106862280752),(1116,1117012018828288152),(1117,1657386792527921231),(1118,1094495120403906699),(1119,38690090862203211029807160),(1120,62478827583202574600534130421159043088),(1121,3088695),(1122,316949224343240765649289986104),(1123,1135043456009175133),(1124,4722861930511608709182),(1125,1080990364070625361),(1126,3481959),(1127,36574286196931022201487422),(1128,100617260548153),(1129,1117024664621293736),(1131,972895730972352647),(1132,67103057766503318954328198),(1133,132505110650929),(1134,69823657414512892748357774),(1135,2596448044913134028023708074360880),(1136,111610833289350),(1137,91277958128505568962674730),(1138,11806492730053186011192),(1139,1080983767806247005),(1140,1927611016641495102),(1141,8855139778499468304443),(1142,1585329197550338065),(1143,105565600006207),(1144,1445725856512852030),(1145,34155954829757059619610646),(1146,8356652372350208387884633205227568),(1147,7637848342013284106256),(1148,118209782169742),(1149,11437526296992653131814),(1150,136355079839911),(1151,9261351006325603614859),(1152,316949224343168704206558650393),(1153,38689795687276433912750142),(1154,1040449725315334283),(1155,981902930159935638),(1156,9187577545776375971992),(1157,9187573055923462537397),(1158,1139548161054187691),(1159,316932297389292601654705995802),(1160,1121523864993988761),(1161,9335178538109382574258),(1162,3121505),(1163,8523328107792261324935),(1164,3514721),(1165,2892097),(1166,36573474445595293937795097),(1167,1130522268155568263),(1168,2892123),(1169,75264524637588223847489704),(1170,792357796324418884869007327288),(1171,86322065850502),(1172,1040449725382910154),(1173,8080588240571584856128),(1174,1139531116141191322),(1175,9187564034427402395801),(1176,1094495120471548102),(1177,122607896027314),(1178,3481903),(1179,113809252540550),(1180,120406926311558),(1181,14698111110),(1182,36574286084320138648584248),(1183,69521425950599287017750671),(1184,52177148344207201612295091968966885435),(1185,3449175),(1186,3383639),(1187,8486488679886492393677),(1188,109411541598346),(1189,1117010367546597430),(1190,2892119),(1191,3416445),(1192,1121530462063755417),(1193,1121496924475826326),(1194,213310893555784),(1195,1621356895795740712),(1196,1080977173152391232),(1197,102814740201606),(1198,12550627462),(1199,75566055071195378897600651),(1200,1139547611231617208),(1201,132502963167313),(1202,869298644482097320),(1203,136903694032953),(1204,56826413423925238221193362),(1205,16107815023),(1206,614091407541118349469859635278),(1207,28413151358205853660839984),(1208,8191340775807120490643),(1209,75566055066686831400796298),(1210,864771402401169472),(1211,16980361435),(1212,986402131471908998),(1213,842272648134213766),(1214,842273747645841542),(1215,8080624277619236593798),(1216,9335174000970690699378),(1217,2892111),(1219,4612181466067807723568),(1220,1139547611231748312),(1221,9298239962829606625341),(1222,8929260079443331440723),(1223,1134992872366907451),(1224,8486340029205837258813),(1225,9261130318940826394688),(1226,138548934615101),(1227,113262583472192),(1228,108203325476542386792874022),(1229,11843327642267988451354),(1230,41875712434707157860620712096320700478),(1231,136354877939814),(1233,968389382498336903),(1234,8191327264458348347539),(1235,9150670557827942449320),(1236,16644964481),(1237,1126006022265561269),(1238,842274297670213779),(1239,132505715417264),(1240,72543740508641409404895374),(1241,3481969),(1242,1966191),(1243,131955691233424),(1244,113643749973274493660627000),(1245,8523395675534191083655),(1246,74960522106096258035064984),(1247,11806492703664705568785),(1248,9150404794861318774800),(1249,75566792796825545340256426),(1250,3039547),(1251,67103426701384793145327754),(1252,1135039612819210412),(1253,76473708761179823231574216),(1254,864792845160382608),(1255,113809252540554),(1256,37783211921949166332772408),(1257,1035947773277192231),(1258,13892731023),(1259,316949224121852815167011143736),(1260,101167352037514),(1261,14429642890),(1262,1089992620221554834),(1263,619043166591594869076782170258),(1264,1126002723126460554),(1265,136355885326525),(1266,50180588059459978794679206346320134150),(1267,113643749955256794804297784),(1268,8892330556458223648903),(1269,136352327213111),(1270,828762947891413043),(1271,100615448510598),(1272,12282159242),(1273,73148498426729117535846543),(1274,8191291231259122057351),(1275,13651153631026661179442),(1276,1135028616293875868),(1277,1116998270905163831),(1281,9224371956933029675195),(1282,9298244502719494168718),(1283,132505379938511),(1284,76473782579687914745856205),(1285,96718788480624496822640688),(1286,13023977843318680387640),(1287,1117027414004408500),(1288,1139548157295632477),(1289,8191345281055680061587),(1290,968387732693991562),(1291,11585073225236054728730),(1292,1103514963975757970),(1293,1085473625686335657),(1294,1121528813870399654),(1295,1103514961828012178),(1296,1085497268072218825),(1297,131955220938833),(1298,9298248997517256466510),(1299,9335178535359059861691),(1300,131951059542065),(1301,83568722632727),(1302,102262299353139),(1303,113810661916807),(1304,127008760782983),(1305,69521425950599287017750662),(1306,1040449725315760270),(1307,999917328870465671),(1308,8191349782456284315798),(1309,8191291231262544814215),(1310,1085485721589465289),(1311,9150670557827942711496),(1312,134704738697353),(1313,1126033512673812693),(1314,1116998273120706712),(1316,121510196510920),(1317,9298280542513307254996),(1318,113643749955257344492765209),(1319,9335178535360402260172),(1320,9187577558973267247304),(1321,126456253702278),(1322,8486326530505945825414),(1323,1035928531555762310),(1324,1094477526070509718),(1325,1441220604597854225),(1326,9224466514380846350490),(1327,9224241334398806737050),(1328,76473782579687914410311897),(1329,9039899997201130422428),(1330,16913006721),(1331,119310837670039),(1332,8966117539351138853014),(1333,75566829861467523177136274),(1334,136905573990569),(1335,999917328870744214),(1336,9224371956382669840538),(1338,309521584070634995852476137528),(1339,4722861930511877210174),(1340,316945898985499019732876509210),(1341,4612181464419681255486),(1342,11806479192865823457309),(1343,8523377664984039940300),(1344,1135039612819579088),(1345,1126020315983863986),(1346,73752592532275843088703636),(1347,1085497268139204777),(1348,1121515067826962569),(1349,4722776358819750715418),(1350,1121528813870252208),(1351,4722780864069048614938),(1352,7626978365443625745080110658600985),(1353,16309272763),(1354,1139544862452711644),(1355,1040449725517127830),(1356,999913480378343563),(1358,1085494518957400233),(1359,12987084355170590122057),(1360,626472622208523625060424384684),(1361,126455716831366),(1362,1873567821113049150),(1363,38690238409134202941849629),(1364,8191336267808910180550),(1365,316945898985363892500789870614),(1366,2596448044005849295427189585887257),(1367,999917878962176135),(1368,999913480378728583),(1369,1135039612819472588),(1370,69521425955105635693084872),(1371,69521425946094587946287304),(1372,111225898279995991998980161),(1373,69520909405732027682111622),(1374,1035929081647349928),(1375,824256049930616982),(1376,3394597274164025352214),(1377,950360688727310483),(1378,1121523315976634537),(1379,1040455771153162409),(1380,1121523315976364201),(1381,9224493566767821938869),(1382,8560329705974331457736),(1383,1089998117309563015),(1384,1121530463808970968),(1385,8191291231262276378759),(1386,1139547611231781084),(1387,623997044361407791257462669479),(1388,9664208945),(1389,9224493566766748197045),(1390,4464634540575400067152),(1391,9799082127),(1392,8191340772507713495179),(1393,132506990280809),(1394,1040450275608510671),(1395,1121528814205984976),(1396,6774859662702074282938582587539535),(1397,1441214007528054809),(1398,101167352135815),(1399,1121530462130938039),(1400,1126003273486450845),(1401,1842040971433844776),(1402,9187573055923462799573),(1403,41875590804626043737734984586106691606),(1404,75566866831521262576779476),(1405,11544125583),(1406,316949224121807763226073948208),(1407,316949223900419812743795114032),(1408,596758433233301074223645048888),(1409,1085473625149415592),(1410,567632531328059914709516934639378881806362),(1411,1126034063569346611),(1412,981886983818403975),(1413,133603012305043),(1414,75264635322574957228515506),(1415,9298280541963484373200),(1416,100615380738099),(1417,1139540462862344379),(1418,1040449724778430602),(1419,828762948696940713),(1420,103916399558813),(1421,15975456864323064266808),(1423,1089984367171870735),(1424,569519521350406864456052703371),(1425,569519521498007839193517621448),(1426,127007553347719),(1427,1540278906819895321),(1428,132504104632497),(1429,869296445190471852),(1430,75264524642109967228846280),(1431,999917878961684563),(1432,2596428236965589632700717736591408),(1433,1126003273485410331),(1434,7627077366491404415415201427030088),(1435,118761685926041),(1436,132503232192657),(1437,73148203422957272563351750),(1438,1085494518957547718),(1439,1085494518957662409),(1440,1666456664482406450),(1441,132506990485703),(1442,132506990485680),(1443,1085495067505336465),(1444,1139544311555875029),(1445,8191327264457341984921),(1446,1135039612752437449),(1447,76473782579687914410311891),(1448,116008611299462),(1449,828762948294213779),(1450,67103426701385342901141642),(1451,1139516821147566234),(1452,842272097841774731),(1453,132506989699153),(1455,75566792792319196128297106),(1456,15975686546254390026262),(1457,103916265373863),(1458,15200693613227263066160),(1459,619043167846122103570580537546),(1460,101167351947411),(1461,127558852821063),(1462,316950433047627377855248687152),(1463,1085495067505197165),(1464,103367400792108542938767439),(1465,8929224050653896777929),(1466,999917878961135639),(1467,619037123143232543382744285322),(1468,1094477526137757862),(1469,1040453574210543751),(1470,1121502422705299632),(1471,4612172458869559615517),(1472,1044962122311057576),(1473,9335178535360469369037),(1474,8929061901822569136274),(1475,1089998115900416135),(1476,1121528812594897041),(1477,11806749443478283337776),(1478,792356585258722914493996187708),(1479,136903762043084),(1480,1121523315976560841),(1481,8560329705974532849870),(1482,136903761952921),(1483,76171514204273961841959128),(1484,9298280542513911234761),(1485,5111783787408652625986082460590248),(1486,96718788498638895332155448),(1487,1441220604597854256),(1488,1139547610493149365),(1489,9335178535359059812533),(1490,842273746773524627),(1491,13208918155969268596774),(1492,1121529912375042229),(1493,9335178530961013186717),(1494,136901614297260),(1495,1121523865061089449),(1496,1139547611365474472),(1497,11806479223652350410805),(1499,132506721845329),(1500,1126003273486385299),(1501,2765620475205551806799443894345107468931235990),(1502,1085495067303846033),(1503,12618090910408166268998),(1504,4612104892779514535976),(1505,9335178535360200933549),(1506,9335174031209609765079),(1507,9335178535360469106861),(1508,9224358438986180673678),(1509,9224466514930870706330),(1510,869297544769175725),(1511,1044962122311327951),(1512,69521425959608685430431946),(1513,9335174029561080512725),(1514,134704336044232),(1515,1121528814004134022),(1516,1139547611365736648),(1518,9224218816399394660499),(1519,73450582312183786861117594),(1520,6937391252185562137352696987500616),(1521,9187568539678377894089),(1522,8191291231262544846987),(1523,309521584070634995852744572988),(1524,995415378108162204),(1525,1842034374364004401),(1526,767558189680284468151704805398),(1527,8191327264458147291283),(1528,8966117537701804040339),(1529,9224493566767822184658),(1530,1085495067505434827),(1531,9187564043225576104141),(1532,9298280541962209190092),(1533,1085495067505270953),(1534,138553096110173),(1535,1135039612819472587),(1536,9298289550262921715913),(1537,121510196502728),(1538,1085497266528559277),(1539,1661898637552844880),(1540,7140032177226189398194074076037207),(1541,121510666264714),(1542,1040455772629557383),(1543,1044962121035997319),(1544,1089990971155439762),(1545,1040450275608486035),(1546,9150666051479267909830),(1547,1139543212782157992),(1548,1004408832393666729),(1549,38689684934736802746810406),(1550,2596448044913133987488011886510136),(1551,15089999668772650590265),(1552,316946806270213585908661616657),(1553,12618090910408166268950),(1554,9261233907786281304210),(1555,999918978607997129),(1556,309521584070535900716010537016),(1557,16980361403),(1558,1139547609419407541),(1559,9335178538107838890165),(1560,8892375600151817486536),(1561,1117019163639873575),(1562,1121528813870399686),(1563,1121523315305357481),(1564,9187582063123053093072),(1565,1135041812513890484),(1566,623997044361371742119478616244),(1567,4612208484366902853661),(1568,213309618290737),(1569,11806492703664504217625),(1570,222105711312945),(1571,1126033512673779925),(1572,981904030141407378),(1573,9335178535359059763379),(1574,1859699),(1575,569519521387309359251695526038),(1576,13651113095330338922551),(1577,8892330556458291241158),(1578,15975375797879564484622),(1579,120410952851598),(1580,120409141239978),(1581,599230082440861446846909923463),(1582,98416425255046),(1583,75566829861463123251609746),(1584,130304208887976),(1585,1094498968963571890),(1586,1049465171377447046),(1587,1040455772025569414),(1588,11806492703664504176669),(1589,968391031765778567),(1590,71333560143779537324466315),(1591,1040450824424702118),(1592,1040455773166624934),(1593,75264635363109004216041653),(1594,8523413693780991590534),(1595,1581072),(1596,193521630543951),(1597,16980533470),(1598,76473782561660320150421660),(1599,111829918476942290041921591),(1600,72543740526655808182812814),(1601,1035947225669755014),(1602,1878064824006098994),(1603,927847086018789391),(1604,1139548710609158337),(1605,1121528814205796553),(1606,968376736503939206),(1607,1085473625619234989),(1608,1044962121573064870),(1609,111225898279992691517825041),(1610,12886392895),(1611,193521630511183),(1612,12987084357369613451293),(1613,1121530463204548777),(1614,120409074057386),(1615,1589834447854387250),(1616,67404735729000126688329882),(1617,1491007),(1618,101167351849095),(1619,1253439),(1621,999901931882307726),(1622,118211594363033),(1623,38690090862203211298308152),(1624,126455112851599),(1625,12886425663),(1626,9187451438390478045365),(1627,8486466149785069477952),(1628,1126002723596443818),(1629,626473226671194738295756398762),(1630,995415378779332754),(1631,1089998668676251814),(1632,8191345281055143190682),(1633,8191340768108660080733),(1634,136901614207129),(1635,138548934844507),(1636,10402971706),(1637,34759975017706604103704602),(1638,1117012018761105560),(1639,1116978479696125980),(1640,1117012564556595289),(1641,74961998034795331998515350),(1642,188591443229079285227899652773170956136639904391299222),(1643,119858981978175),(1644,1523775),(1645,5071218968503064195191080536711318),(1646,981886983817895994),(1647,106115288719532),(1648,601708380518645410685210747014),(1649,12885418039),(1650,2048215),(1651,75264155684704447117074579),(1652,1572927),(1653,544751652661578232786224021644),(1654,131953610063935),(1655,118210855911559),(1656,133049296560245),(1657,67102983740807103183405190),(1658,67102983853399292890923142),(1659,98967926169768),(1660,73148904457782165740380329),(1661,4464634533977927442488),(1662,10201538649),(1663,1139547611231781052),(1664,9224214311702067773578),(1665,9335178535360401997996),(1666,9335178504020361101482),(1667,9335151511560124850348),(1668,9335178530960275210428),(1669,9187577558973266985127),(1670,13577380161131920359472),(1671,370242004494155684002153376734995344924686),(1672,959381633421082768),(1673,33248928320056224299483165),(1674,911162559004888583535338512432),(1675,13577348635934797389889),(1676,1139516821147680944),(1677,1121528814205984944),(1678,85766269542459),(1680,9335178533710866120880),(1681,40213812376413816909377341111314006216),(1682,9335178535359059763357),(1683,9187460452737296728210),(1685,5091454329735835829346296296702086),(1686,16913465473),(1687,9335151509361906786461),(1688,4058707070318893465625),(1689,9224466531975179747478),(1691,136349643120727),(1692,136353804386393),(1693,963883580156223566),(1694,10201276503),(1695,14362542169),(1696,1139516821281865896),(1697,8929061902373466046630),(1698,75869024256231153060970662),(1699,131957301805227),(1700,8191336267258751205514),(1701,9298280541960933834921),(1702,1044952773643403353),(1703,1080977172481056822),(1704,73148609107194111763841193),(1705,65592121861922765657014416),(1706,119311374590104),(1707,1121528814205788361),(1708,1441187619047702584),(1709,1135044011469701289),(1711,12322920493827679182865),(1712,4058707085164515172414),(1713,9224371956378910826579),(1714,1067468024477974672),(1715,32946327979816186408239144),(1716,1135020365459718225),(1717,927827294809628700),(1718,869298094457921712),(1719,108202919607636519172038711),(1720,851281496925184150),(1721,606663767453115159190724329614),(1722,73148498426729669506531496),(1723,9298194954321929101383),(1724,569519521424225365398324953222),(1725,136903225057464),(1726,569519521350402341061121892486),(1727,9298276032309361516649),(1728,981863889845329936),(1730,113256610586695),(1731,16309272795),(1732,1990875),(1734,1121523863249158325),(1735,9187523484988258820246),(1736,9150675058121249792105),(1737,999899732926161038),(1738,134702188298408),(1739,911193386871579204057647677488),(1740,9298249001915302977622),(1741,968374537145204799),(1742,1135012665455501376),(1743,4464634533976249663513),(1744,74962440810696296556298390),(1745,968375087236792473),(1746,1094478076094898346),(1747,623997346814237134598354444471),(1748,56831352556529929865878990329846833225),(1749,1126003273486385309),(1750,626473226892803397595906343085),(1751,37783396497475194570645529),(1752,41875550150666088433361839619449159818),(1754,842273747646120104),(1755,1135041812513841332),(1756,9298249016208954138736),(1757,113648177709826065356980280),(1759,9224471048769685381335),(1760,8966117539351138852999),(1761,6789226075724801294471),(1762,940909693458982192140555878460),(1763,21270183533375360719027403092029595677),(1764,896317493198766215),(1765,1094477526137757831),(1766,6899911046515666509959),(1767,34155253821948813988233265),(1768,1139544861982556347),(1769,539804728908916651923290013831),(1770,9298262511619103187123),(1771,1121524415823511724),(1772,1040432131317530791),(1773,6936818046012461760659),(1774,8929043885775664808107),(1775,968375087236792467),(1776,8523238036351483216022),(1777,76171514204273959291510953),(1778,16779010263),(1779,16778977487),(1780,9298280542513306992820),(1781,76171514204268461733347497),(1782,93695994050526330485137430),(1783,871585957584250582256719716440),(1784,8523368657784717525126),(1785,1139544860909068476),(1786,3283912300072813297704),(1787,4464621024277013446711),(1788,1035941176207327271),(1789,15643401986588910796859),(1790,1135043461982658745),(1791,11806492730053186011196),(1792,4169459608298778509372),(1794,7140032177226632345236223594332254),(1795,131954281414705),(1796,1687663),(1797,1080969476101775532),(1798,8965986917367544127627),(1799,9224471048768611377335),(1800,100949106390486919353589774),(1801,222659493994568),(1802,11806461178467314008089),(1803,224308761436232),(1804,6863017558368784269427),(1805,8191340771408537043083),(1806,8191340771408537067659),(1807,1121530463808970936),(1808,16779010255),(1809,8191286724911789359239),(1811,963849490866511951),(1812,1860057022230937659),(1813,136904835883177),(1814,12765570287405265018909),(1815,623997043402050974995499638963),(1816,1139547611231649980),(1817,13023919262985399754778),(1818,127008761127081),(1819,122609908498510),(1820,1085489020795486384),(1821,106390195037557475152355401),(1823,459421591307386920),(1824,9335174032310597722319),(1825,9335178534809304211644),(1826,61151789790512366756033147729332248616),(1827,963883575726448655),(1828,4612104892779514462257),(1830,316947410733078338533331492890),(1831,626472924366146514227314466984),(1832,981897978128842767),(1833,103916131229862),(1834,563012082137047099),(1836,57126467838721738569924656),(1837,14966014030),(1838,76170370280889382871760958),(1839,9150404801458388541468),(1840,16643727447),(1841,1135043460169924701),(1842,111830250545370408986271794),(1843,12550627356),(1844,68461732470946769442532983246665793592),(1845,122607761047606),(1846,13651113095329869389874),(1847,127558852329543),(1848,1049431081818857606),(1849,102816619585650),(1850,73148240181321486027882666),(1851,827018908129916254040988958799),(1852,96718788228421267952574481),(1853,7600761188634916823101),(1854,122606016217116),(1855,1121528813870096557),(1856,1121528814004240556),(1857,8228117154419229171866),(1858,15436726383),(1860,871584749912737488353924669457),(1861,136343804387383),(1862,9298262516566905512115),(1863,981897974504890385),(1864,871575681714711798665429319697),(1866,9187577548526832779416),(1867,614090803558139191730267349142),(1868,1121528812326428817),(1869,1121528812259319953),(1870,83567246254135),(1871,1135028616763703505),(1872,105563317329944),(1873,8523238035800653521034),(1874,139104933027954),(1875,626473226929701381098629152980),(1876,13872496536164938293303),(1877,9335174031209408135340),(1878,76473782548146221928120477),(1879,38689426680319771282898958),(1880,8560329705972183736487),(1881,16106790991),(1882,9150512902143969075257),(1883,1049439880529461417),(1884,13825351761),(1885,1135024764043100249),(1886,62870636653077122505597064),(1887,16913219677),(1888,1121529913448792245),(1889,864776896603971648),(1890,1117012018358452376),(1892,1826902),(1894,106111194562672),(1895,12953067632),(1896,316949224343240765649222877240),(1897,12323460948324495581263),(1900,16913399937),(1901,131953543487632),(1902,76171513983567890065268905),(1903,4908882930625964778946045627850778),(1904,1085497266461581488),(1905,1966209),(1907,614091407541379573643154866254),(1908,2810231495336859309583238896834778919223345214),(1909,1139543209829400749),(1910,626473226929705878099173245080),(1911,1117005967486820430),(1912,41875712504042074306602112271711191096),(1913,871584748658467005222938722396),(1914,871584749913088801013112750172),(1915,73148498539327906729353366),(1916,599232500440079158685258408086),(1917,72540862415692210585141310),(1918,122058475790515),(1919,1089998117846769830),(1920,72844901917267607309131948),(1921,606663767785318700797994393807),(1922,8523395679932774998166),(1923,76473450412166856480039091),(1924,76473745663672971553079447),(1925,74961592138866218084008086),(1926,2596448044913134028023708611231800),(1927,76471679376112044857458838),(1929,9298244507665215881385),(1930,1135039612752240809),(1931,623997044361412294857694077111),(1932,1080994214576455824),(1933,15827824379233628250134),(1936,13577380165530571038737),(1937,126457193234599),(1938,38689795687281931873615889),(1939,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d415689831811 0x11820eec99d0672 0x10f441d88b916de 0x381467784990936) (w 0x361c6698bfd0262 0xc216813503ba 0x268c1d24135800a 0x77633484471b7e)) (q (w 0x126c00e85f70519 0x7740988cef02a6 0x1b8c19c86d70a9e 0x1407380b5026a) (w 0xb41a680450006 0xaec15c828f067a 0x57c0ac802b056e 0x201c30a8dae808b))) (q (q (w 0x1fbc421883f1082 0x11421c40b58672 0x4d601582b90576 0x2a5c275804f00fd) (w 0x7761ac843b1472 0x54c0ee8bbb02e5 0x2e1c2a88cd51276 0x1a9409a866f01d6)) (q (w 0xae4158833d005a 0x11401582b70576 0xab669c813883bb 0x15444da8e970851) (w 0xab4075833d005a 0x56414780b503ba 0xac15c82bb008a 0xab6704842883bb)))) (q (q (q (w 0x28dc6588487123d 0x10b466a842914a6 0x1a9407582b70562 0xa3c05a81dd026a) (w 0xae415d804502b2 0x4d6015833d005a 0x4d4454877d0271 0xa3c0ac80b503ba)) (q (w 0x11401582bb0572 0xf0c78b402b82be 0x1ac43140458576 0x2dac24140b58fce) (w 0x33ec3268d990ae6 0x1dcc459876f128a 0x1d6c43e41358a86 0x4d609a889910e2))) (q (q (w 0x1f9209cc5c11dcd 0x391c3ed41dd963e 0x77672881dd0eb6 0x1b0c21a810d151d) (w 0xa4034830b02d6 0x21cc43888670a3e 0x1fd43ed886f101a 0x1540f781dd03d6)) (q (w 0xba40ba81f7035a 0x8cc1878287069e 0x1dec36f87030496 0x1dc44a7876f128a) (w 0x2fc2a981390a86 0x27bc01c814701c2 0x5740228d3901ce 0x1a94336815917fa))))) (q (q (q (q (w 0xcf4016802b1526 0xb45498cf902e6 0x37840158c8f067a 0x1fa034c02b191e) (w 0x9f40a982e916b2 0x43616a837b1992 0x5ac30d8309187d 0x31c66581110d86)) (q (w 0x206444c887d03fe 0x193444e87e71002 0x19c2ee81ef0ae6 0x54c0ba81ad03a6) (w 0x8f40918ba505d2 0x31e0df80bf0126 0x49c088c07b02a5 0x4362a8810d0012))) (q (q (w 0x28c414682e702a5 0x36646cf41dd8306 0x43406387f510e2 0x4d405f817303ba) (w 0xa3c1588349069a 0x22cc09c86d100d2 0x1dec3b787730e06 0x5740228d390a86)) (q (w 0x2a4c2a88cf90aa6 0xb4352866d17fa 0x1a60ac802b067a 0x2242063cc8f1bc1) (w 0x22cc447888d1372 0xab2086c5430ee6 0x43424e849906e6 0x3ac063828f017a)))) (q (q (q (w 0x1a943368bfd00d2 0x2a4c0ae804502b2 0x1a619e802d0056 0x2632063c66d0d49) (w 0x21ac56084831b0a 0x4362a1876f128a 0xda09ac3c709bd 0x148c00740378352)) (q (w 0x7ae3318c00801f 0x366a0f7c5311b81 0x19ac70741ff81d6 0xae619c82da855b) (w 0xb6216dc33905b9 0x19ac3bb42d98672 0xc263348de485bb 0x324a185c52f1c21))) (q (q (w 0x149471643a58d6e 0x10a603186f08787 0x357a21ac2b51b1d 0x5bc6f544398b82) (w 0x121e1198bde88c3 0x173226fc6b711c9 0x14a454f451f8d52 0x158e3578d148a47)) (q (w 0x3d20bec52502f9 0xcd44df40f582e2 0x15b61998e788acf 0x378a2d1c6b11c75) (w 0x14dc46e45cd80c6 0x18163578f208bef 0x1bca303c6670d2d 0x98c6b8461b8672)))))) (q (q (q (q (q (w 0x1aa60b88dac8d2f 0xaca31ac6670c69 0x170455c42b38b72 0x1b0e19d8eae8d83) (w 0x37da36bc5bd1add 0x14dc78146e38676 0x1bce35888be8de3 0x3082386c3390e19)) (q (w 0x149c288471d8d6a 0xcce1998afc8a23 0x9320b3c1671c89 0x149c744424d8b72) (w 0x1496292875a8eef 0x30f23adc5c11ced 0x14dc74b477d8576 0x22e60318d4a901b))) (q (q (w 0x2502293c5271811 0x14bc05d48bf8672 0x14be19c8dec8177 0x34ca26fc33509bd) (w 0x1ac429148d58cd2 0xa7619d829c8a47 0x168a2b1c5b70ac5 0x1ad415945298a52)) (q (w 0x168e35b86c08567 0xcca360c42d0e19 0x1adc12643338d66 0x77635181dc849b) (w 0x3c5a07ec52d01f9 0x1a2022c0450202 0x3c04174406982be 0x269a080cc8f069e)))) (q (q (q (w 0xd2c17189c91d6e 0x1541d585b50202 0x27bc53b810d0d7a 0x70c336842d17fa) (w 0x34e40ac8069191e 0xb40158a93008a 0x53405f815d067a 0x269a080c0e7028e)) (q (w 0xd2413f82e918c2 0x40415b82b1069a 0x2a4c0228069028e 0x40619e802d0056) (w 0xc2a086c75b10c5 0x13c34d452d880a 0x1d6e1ab8d108e1b 0x43467d8ed31b31))) (q (q (w 0x23762168bfd1dbe 0xd3c6528217030d 0xa2417382e302a6 0x3b4c51248e58516) (w 0x10b40868cfb1b32 0x54c174823d13aa 0x388c146410d9a72 0xb9c46e80090766)) (q (w 0x42c0a481270246 0x5cc2d581d3021a 0xac41a68349134e 0x1d1c472828f056e) (w 0x2ff453b85430ede 0x4040e1866d085a 0x2a4c02280691a72 0x56419e802d0056))))) (q (q (q (q (w 0x1b32080c15d02be 0xd3405e8cd3176e 0x19b44728bfd056e 0x404075842d0386) (w 0x2a4c022806902b2 0x11619e802d0056 0x21b2034cf250fc1 0x2302034c06915ee)) (q (w 0x223c6cb81018822 0xbd41a781f71116 0x26cc4a788b30f7e 0x4363ba87710ee6) (w 0x114c233835916ed 0x43407c47bf92e6 0x2ff44da8d390a86 0x67c6a28b7c81f3))) (q (q (w 0x1e2c5cd816f1dba 0x5740af815901f2 0xcf401680451526 0x3e601581c30cda) (w 0xc441878dd91a89 0xd741f2885c821b 0xc3e2e985730ad2 0x230649b8a231116)) (q (w 0xba4141815300ce 0x166c0e781831bb6 0xd3c0fb8f270442 0x1dd43a389b3021a) (w 0x57c69c85430ede 0x26d4549855102ba 0x4360ac866d17fa 0x1f82034c9b500d1)))) (q (q (q (w 0x166e2e982218822 0x1e6448c82210a89 0x57c034821b0b36 0xcf40168a9302ba) (w 0x19b45fe8045136a 0x2df2034c1590056 0x1a40fb8bcd12ca 0x15cc2a88ac9017e)) (q (w 0x2a4c07c810d0f16 0x11419e802d0056 0x2302034c15f0386 0x1dbc3ba87471366) (w 0x166e03389b50a86 0xd643ccc9b71551 0x2bbc15986391a76 0x7dc2cd849d0436))) (q (q (w 0x8cc11e8565179a 0xa2414581dd1bc2 0x1e2c2b9806902a6 0x15440ae815f021a) (w 0xcf401680451526 0xac0e1866d17fa 0xa22034c0f902b2 0x70c034814705ce)) (q (w 0x8bc44640698056 0x222c44788131122 0x34e44da869f0fc2 0x2a4c0ae815f02b2) (w 0xcf4016802b008a 0x217a034c0690576 0x6641f28187061e 0x30941a7835d03ee))))))) (q (q (q (q (q (q (w 0x1d1c4d986a505c6 0x26d42a8876f0eea 0x2403d8a2300ce 0xa2c144823d194a) (w 0x3e60af88f901d6 0x3e477a8cc31c09 0x3294004807b009e 0x8f40ae815f11f2)) (q (w 0x323207cc0eb0512 0x3ac0a4812b18b6 0xa2411e80f9021b 0x309207cc0eb0516) (w 0x1e2c56b86a50aca 0xa2c119823d01f2 0x3e60af80eb0512 0x16bc6778c6d0011))) (q (q (w 0x23e4075871f184a 0x1fc7748a5683bb 0x11e40028007047a 0x8bc33681dc845f) (w 0xadc07588f90d4a 0x77615d80bd0562 0xa341728db102e5 0x49c091810d0e3e)) (q (w 0x56407581dd0256 0xac415b815d02be 0x3e41a482bb069a 0x114015833d005a) (w 0x3a8c176404580d2 0xaec1888e0d1b4e 0x8fc52c828919be 0x1a407580450cd6)))) (q (q (q (w 0x13f43e8402b8056 0x199c0e140458fba 0x10446c040698056 0x29dc46488e7054a) (w 0x7760898a8a81f3 0xb7c117ccd914ed 0xace4da822e854b 0x2324435840312d9)) (q (w 0xacc4738cdd0672 0x350c0cc8d750aa6 0x4e2159cedb136a 0x191c05a41398b7e) (w 0x1c0c45983f903e6 0x1f1c2b2814d02ea 0xa2414386130dca 0x3c1c3498339157a))) (q (q (w 0x4e411784f519ba 0x5cc2b985d70bb2 0xacc77582171912 0xcf401681c30cca) (w 0x34e40af815900d2 0xac1a781f702ba 0x13d431b868e8387 0xb962ba871c8567)) (q (w 0x20e442087d5040a 0xce437c8205907a 0x1f52187c0f902e6 0x20f441c88410c0a) (w 0x29dc3ba83391366 0x16cc5a743118a86 0xce44648a23125a 0xc4427a84ed040a))))) (q (q (q (q (w 0x5ca188c665136a 0x26d418783110df2 0x10b469c82a4861f 0x21aa188c551153a) (w 0x5fc3d780bf0902 0x154454e8d430f92 0x250c33284ed084e 0xce453b87c709ea)) (q (w 0x2a7421683111076 0xc84191830f0aa2 0x57c0ae8d390386 0xb4015806902b2) (w 0xc8c1908173067a 0xaca0e1c02b0386 0x3e453b850b0cca 0x1eb2159c9b519b2))) (q (q (w 0x19946448cdd0ae6 0xc3e42081730d52 0x5cc285c5a90bbd 0x4e22cdc8c907fa) (w 0xce42cd85b392ee 0xd341a482b3061e 0x70c14782b70562 0x1a4015833d005a)) (q (w 0x57469c815f02b2 0x91c6e180088387 0x20da159c129024a 0x8146658b871276) (w 0xce441a883f100e 0x25dc07c469f8216 0xb44da869f01f3 0x564034802b067a)))) (q (q (q (w 0x70c0ae8d3902be 0x1c7666c80f88d3f 0x5640b782b30621 0x1a7c0e1814702ba) (w 0x13d411742b380d2 0x34e40b982891e0e 0x1a40e1814702ba 0xacc015869f1dd6)) (q (w 0xc3c19c859a828f 0xadc158834d0692 0x1a7c2d98147051e 0xb40ac815d1a72) (w 0x51e034802b067a 0x1a920e1c1750509 0x8be0cc8b7d0d06 0x26d40af81590e39))) (q (q (w 0xcf4016806900c6 0x57469f802b028e 0xc8476d8d6c80d3 0xace2ba8f24828f) (w 0x81610283391df5 0xc3e441843910bd 0xb40158c7b00d1 0x26d41024069867a)) (q (w 0xb40158c2b02be 0x2a5c67a4205867a 0x91c00380a9015a 0xc440ff80f88623) (w 0x5640758205170e 0x30ac4da815f028e 0xcf4016802b00d2 0xf0c4908ef481f3)))))) (q (q (q (q (q (w 0x1a943328cd109fa 0x12542138ef706e6 0x127466784c50932 0x5740ac80eb01f2) (w 0xb401580691856 0xf0c40940f9867a 0xb463d80f8840b 0x3c3a07cc02b067a)) (q (w 0x31ec354434d9656 0xc5433389ab069a 0x5bc15b8d50869b 0x3224352459b99a6) (w 0x204a2cdc34d0b36 0x31ec2cd45b38226 0xac03480eb01f2 0x12622cdc33d005a))) (q (q (w 0x3c1c47e871f0a92 0x3bac1458b5302e6 0x5740ac80eb0512 0x322463d8cf912ee) (w 0x333424d45498d4a 0xc4414688fd0932 0x2e1c37785490562 0x166c3528c7b1912)) (q (w 0xcf401680f9069a 0x57c03480eb0056 0x8bc6ba40f982ba 0x91c00283111a16) (w 0xaec14582891856 0x57c031814701d6 0xcf401680f918f6 0x1c32034c0690056)))) (q (q (q (w 0x3c6c47440f9800e 0x8be23284ea828f 0xc464eb8a751afd 0x68e0b781a30ef9) (w 0x120c611836310e9 0x101e203830a869b 0x1526408811310e9 0x20f441c82e50fa9)) (q (w 0x20d2172c3390d3a 0x16f442f459b894a 0x364234ec8a11106 0xc4677889d70622) (w 0x21ca34fc5b71e19 0x95c444470d894a 0x1c7e3d688408e3b 0x12da3a3c0eb0511))) (q (q (w 0x2c1c21747758822 0x10be38b87650572 0x15d425a841115b9 0x20e43f787d50c2a) (w 0x1274597477d907e 0x1eb658b8abc8f17 0x21f241ac59b1081 0x18642bd48a189fa)) (q (w 0x237611e8dde9183 0x2322472c5071b8d 0x4063e388b30202 0x20f441c85f9107d) (w 0x9046ef48fd9086 0x22ac2db88b0923f 0x248607289708b6f 0x1f5a496c2ab0999))))) (q (q (q (q (w 0xcd4425884f0566 0x239440442b39152 0xcd4427885510a2 0x61a4a0c2b302ae) (w 0x17e44284965833a 0x25b6425884f10aa 0x200c3fc85f90ffd 0xc444b682ab0ffa)) (q (w 0x25c615587fa8bf3 0x23964728157100d 0x19ac2a784870c75 0x295452c4487847e) (w 0x361c41b463b847e 0x15d438f84fb130b 0x20f441c87ef0556 0x1a419c88311086))) (q (q (w 0x1ff417e8e148e3f 0x26764278897107a 0x1a475084b51281 0x8f40728a569283) (w 0x22a467e85f89343 0x2a4c03489410bf3 0x1314472877c9283 0xce4421883d107e)) (q (w 0x1c7a2fcc0690bf2 0x13a238fc339098a 0x1a7a3bec4ed11c2 0x21d442487f70556) (w 0x238427d871c91c3 0x29dc392899d1b0e 0x1a445485e50da2 0x23864a085f90e3e)))) (q (q (q (w 0x1cec4c38bb317d5 0x1b444d987250a3e 0x16dc45687f11bf6 0x12c426280b71162) (w 0x1c7c47084b5095a 0x16de03489410bf2 0x16da2fcc335109d 0x56c080471f994e)) (q (w 0x294c5d241019152 0x4042db48ad935a 0x34c45641018e3e 0x1db4063887881a7) (w 0x1c7c08088971152 0x2bcc62287c08203 0x22b653b8e171c26 0x89c6d1828f1b75))) (q (q (w 0x1254213888d0be2 0x1274678886b01be 0x1e7436887a9094a 0x4044548891154a) (w 0x29aa080c5b70e3e 0x2a4c080471f8a9e 0x233c30b87388203 0x102420682f902d6)) (q (w 0x187470088891136 0x15e445648e19caa 0x220c6dc86470af3 0xaa415188e1112e) (w 0x1ea447e896d0622 0x1a465988a90da2 0x37c77c43118202 0xc4424e84a510d6)))))))) (q (q (q (q (q (q (q (w 0x21aa188c1010b6e 0x83417248e18906 0x20c441e815b0faa 0x1db44c242e58672) (w 0x81c5d986d891cb 0x140c27f840d0416 0x29dc30e89870e4a 0x213438e88e50da2)) (q (w 0xc4417285e51152 0x222c03485b70202 0xa2c5f58b8a840f 0x266428f81750e76) (w 0x1e044408bb30aea 0x1b443e387250f26 0x12641ae84b1095a 0x129443580df093a))) (q (q (w 0x3364454884d1122 0x1a42db8101040e 0x55c76141019116 0x2fc07588470a4a) (w 0x8f452a8ba4840f 0x54c038800905cb 0x23cc495869a8623 0x81c42380091092)) (q (w 0xc4405f80eb01c2 0x212c08086670566 0x81e034895d10a2 0x55403d896506f9) (w 0x126405e80090516 0x1fc406980df191a 0x127425284b5108e 0x2f619a8069040e)))) (q (q (q (w 0xb74535868909dd 0xbb4179854f00aa 0x384004812701a7 0x2f411f863b03fe) (w 0x1bea05ec1010cce 0x7fe33382ef063a 0x1492103c0691099 0x2f465942b389fa)) (q (w 0x2f603485f900d2 0x1bea069c23f01a5 0x34a0ffc1ff036a 0x1332069c0070cce) (w 0x33f4103888112e2 0x1f6c0a387dc85bb 0x8cc55041478fca 0x199c17782ed036a))) (q (q (w 0xdf608080d30623 0xdf4266c2f51c01 0x22a410382dd01be 0x133418842dd817a) (w 0x81c16e863b1152 0xbb216ec101017a 0x3964176431192fa 0x80c3338009047a)) (q (w 0x81c08088a905ba 0xb76445895d017a 0x1eba1bec6d111e9 0x301c68644cd8cc6) (w 0xaa41518d668a3f 0x137c68b84090b6f 0x3804392879311ea 0x233a2fcc2030da2))))) (q (q (q (q (w 0x17e425682570c2e 0x95e10188df081a 0x12944358bf10011 0x19c412b45f9893a) (w 0x55c465837c84af 0x2644700437d8406 0x22a4080825706fa 0x2f605e820705ba)) (q (w 0x1274252849510d5 0x2f605e888a8203 0x1dcc39788b30b8d 0x171457f42078ef6) (w 0x81e10385470b92 0x307212bcec31091 0xbe42bd4207840e 0xaac70a8c4313ae))) (q (q (w 0x223a16ec6d10e4a 0x19ac52e40bd817a 0x29dc3c584d486fb 0x121a2e2c8e90ed2) (w 0x198c6fe40d381a6 0x23822e3c6110c1e 0x1dbc1fc894506ba 0x34e40b28543083a)) (q (w 0x1ec0a980bf01b2 0x56c71345c980d2 0x29dc2528d3910ae 0x172419a813904d6) (w 0x172606c81648273 0x4e606982df0271 0xd743ff8bbf0fe9 0xff42b383f90556)))) (q (q (q (w 0x18740a3872f1286 0xcd421686e50f8e 0x54c0aa80bf1a72 0x5120a3c15700f6) (w 0x18dc02382df88ea 0x1a3c17782ed04c2 0x37bc27a8667063e 0x1a26368876f14ee)) (q (w 0x34c42681470271 0x1a220a3c0bd00d2 0x55c0a38335085a 0x213409c81551a72) (w 0x34e05e806901a6 0x159a0a3c36310c1 0x16fc344c33511e2 0x1fdc43a87dd0556))) (q (q (w 0x4e40ab815501a6 0x34e05e8069109a 0x11541ab84651af1 0x1ec31d893f0273) (w 0x34c00388f901d6 0x18ee02a8be481a7 0xb9600480e105c9 0xb9237dcebf14ed)) (q (w 0xaa42bc40d381a6 0x185453a8bb30c8e 0x1b4439287c71166 0x51c44242e58b7e) (w 0x1fca0a3cc230906 0x15e65b8880b02aa 0x15e440881550ff1 0xd742668a091552)))))) (q (q (q (q (q (w 0x1c6118bbf017e 0x15e60aa87fe899b 0x1c9454884cd102e 0x13f427a875f0da2) (w 0x23a4426861d07fa 0x29dc3e388b31d7e 0x1a443584a5085a 0x133605e80d319b2)) (q (w 0x1eba37dc42d0df5 0x1334003871d81d6 0x4e451944cd81a6 0x1e2e0aa87fa8273) (w 0x200a104c2a90411 0x210c5fe82dd02aa 0x13e427b84a510aa 0x10b453b876d18f6))) (q (q (w 0x220443584a51966 0x31ec42147e580d2 0x21860348cb30eda 0x213440982dd0f15) (w 0x13dc27e84f910c2 0x34c659842d14ee 0x1e2c40942dd80d2 0x23a43b483c310c3)) (q (w 0x3ac08084271076 0x10b426687e5096a 0x1f9603480d31966 0x1f9416ec2dd1101) (w 0x272c1ad44cd899a 0x232e548884c8fcb 0xe0c4aa86db019e 0xff46118bbf002a)))) (q (q (q (w 0x205c5488578802b 0x1ebc049801510a2 0x1ea4392826d13de 0x13f427b88e90ebe) (w 0x151c1fe854309f2 0x10b465986d10ede 0x34c05e84cd10d6 0x12ec3f2401580d2)) (q (w 0x28cc61388cb0ff6 0x2407287c9092a 0x13343d48725002a 0x151c1fe80bd0df6) (w 0x1a465986d10ede 0x40200ac0d3085a 0x21ac07584991dee 0x34c00a849d094a))) (q (q (w 0x9043e48610802b 0x1f242e38bf0819f 0x34e004891f0482 0x13342fc82dd0029) (w 0xf2451f4015802a 0xb7655483f106aa 0x1f9225dcbf50765 0x2932266c359082a)) (q (w 0x5443b45798556 0x2f9c2588e48802b 0xbf417289871766 0xce42df86d10e4a) (w 0x22b439b8da88bf3 0x13fc5d981fd188a 0x12944648a77130e 0x23a43af86d10e4a))))) (q (q (q (q (w 0x1c9439546db8672 0x1c34d46fb8da2 0x19b462c831100aa 0x21bc17288728623) (w 0x1daa172c48110d2 0x13447c472b8c2a 0x523b5c66d05de 0x17e43ff4851818e)) (q (w 0x2e7c5d98e488bf3 0xb92434c8391112 0x1f243d780bf01d6 0x23a43af84eb084e) (w 0x22b2172ca7709ea 0x275c25482a90702 0x22445d98bff0ae6 0x213446483fd05ca))) (q (q (w 0x10b43688725017a 0x1a44288cb3002a 0x22ac2fc80b685cb 0x24843d780df098a) (w 0x127425284b510d6 0x54034884d05ca 0x2b456142e590a2 0x12a63e487ae8703)) (q (w 0x4222fcc2611895 0xb921cac391072a 0x32da172c01512ee 0x2146435836310d2) (w 0x35dc42286db1065 0x11f41c1885112f2 0x29dc46487250ebe 0x129426886d111d2)))) (q (q (q (w 0x1b6e2168cb310d6 0x1b6a428ccb71089 0x109c2268447090e 0x179403484ed09de) (w 0x1b6e00a82e50cd2 0x111c434c0eb0929 0x29dc24e84a510d6 0x1b6c27a801505ca)) (q (w 0x121c0348cb3085a 0x5600a897705ca 0x52172ca0707e1 0x121e00a812712b6) (w 0x202236dc0eb10d5 0xa92437c8550a0e 0x54493842d090e 0x129438e886a854b))) (q (q (w 0x1f72152c487054a 0x2a452b471d9d1e 0xa9600a82a50146 0xa94456c9390029) (w 0xa961528015024a 0x24465c1171025 0x10b443b8a7709fa 0x233e43584a51966)) (q (w 0x183c30988d11da1 0x233c05480a30156 0x21ac2a78cb3085a 0x121c152801500d2) (w 0x153c46580d2919f 0x42c07585c509fa 0x1a465988cf002a 0x121c21682a510ee))))))) (q (q (q (q (q (q (w 0x121e2e38dde81a7 0x18422e2c8ad01a5 0x17142e3c0a90156 0xa942a780d30cd2) (w 0x34e4478015802a 0xc420e1c28f0385 0x107470e42a58ed6 0x17163328a088623)) (q (w 0x1dae5228d0105a5 0x1463584551345 0x232e0948110915b 0x512467c04f07f1) (w 0x4bc34d40b98172 0x4a44af469b800e 0x23861098ebc91a3 0x23961e886851565))) (q (q (w 0x2b92478c4491425 0x1ac42e48f3887a 0x23f656386f891eb 0x1a6a490c9c5142d) (w 0xf1c53f4927875a 0x139c352492b9252 0x24e600183b289cf 0x2506183861513a1)) (q (w 0x195c147861313a1 0x28ac414495b8cbe 0x1f4c1d2882a92bf 0x16145c949659042) (w 0x15ac0cc8d5a92db 0x1a4a4b8c1050b0a 0x27ec40f49858baa 0x26662dc888a9323)))) (q (q (q (w 0x12622d9c5b310ed 0x21324cec01f0036 0x7dc0b449ab973e 0x14641e683d10bbe) (w 0x256c198839308ce 0x1fcc17e891d10c6 0x179427a8859108a 0x170c19c86630d46)) (q (w 0xbf448e4169844a 0xce4426888f0ff6 0x10141df4393844a 0x21224adc84d0fc2) (w 0x177c0fb895b16da 0x2ad4233851907a2 0xe4c587858f1d0a 0xce435184f51502))) (q (q (w 0x5540b48a6502ae 0x894331851d02b2 0x5a43ad8e9e82d3 0x2244331851d02ae) (w 0x8344ad41698cc6 0x21dc426888b0fc2 0x5a428e885d02ae 0xce45ce41698cc6)) (q (w 0x198c0b488908727 0x198c0ac851c82d3 0x19ac41d816907a3 0x1dec39789aa82d3) (w 0x299424e84f50a86 0x38e40fb8891044a 0x5a42368519079a 0x55c3f045198cc6))))) (q (q (q (q (w 0x222c30d820d12b7 0x224424e8877109a 0x198c0b4851d0a32 0x5a6335883b07a2) (w 0x33921e8c225130d 0x1b3c04e416982d2 0x5ec37f81f48a33 0xa3c6e246ff844a)) (q (w 0x1ed61e687b4930f 0x125e00280a5092d 0x368a4d5c591175d 0x14e45bd49ad8582) (w 0x26fe1128e289373 0x271642c840310f1 0x27261128cd114ed 0xf0e42c83c31015))) (q (q (w 0x125462f80a50c21 0x27461aa8be89397 0x218a1a0c2030681 0x89453b49ef8d62) (w 0x23ae475884e93fb 0x10ba4ffc1c9068d 0x8942a1442f8226 0x10be112842e8a87)) (q (w 0x21923e0c2250f81 0xcd46ff4a019cf6 0x1f7c0bd87d29427 0x294e0b68f12948f) (w 0x29561128eb307c9 0x2ad20b1c16305a1 0x20aa52ec46708da 0x29e2532c88302f6)))) (q (q (q (w 0x1446d24a6b844a 0x1eac14440519796 0x2896512886294e7 0x11f253bc225195d) (w 0x8942a3447d844a 0x23b611288ec8a8f 0x134a26ac22509a9 0x8942a244d3844a)) (q (w 0x150611285408a8b 0x120a29fc2250a7d 0x8942424483844a 0x12061128480890b) (w 0x11fa26cc22509b1 0x8941f1447f844a 0xf9611283e487c7 0x22ba1f3c22507cd))) (q (q (w 0x8944b748af844a 0x29d61128a7492df 0x2ab253cc2251555 0x8943684a7f844a) (w 0x231611288c48da3 0x1f1a372c2250dc9 0x89455247c7844a 0x23a611288e89503)) (q (w 0x2402350c2250d41 0x89404d4901844a 0xf8611283e08137 0x2ba2198c2250661) (w 0x8945bf4a8b844a 0x1c2e112870a951f 0x247204ac2250129 0x8945f0491d844a)))))) (q (q (q (q (q (w 0x232611288c89537 0x1bca54fc22515b9 0x8946b046f3844a 0x2aae1128d30954b) (w 0x1ef2366c2250d99 0x8945f347bd844a 0x1f1611287c4955b 0x1872199c2250665)) (q (w 0x894135461d844a 0x2ae61128e5484d7 0x306a560c2251609 0x8943614ac3844a) (w 0x2b1e1128e908d87 0x344a56ec2251de5 0x8943714ae9844a 0xb6112802c8dc7))) (q (q (w 0x3932577c2251c01 0x8940344af3844a 0xae112802a80d3 0xd3234fc2250d3d) (w 0x89464c434d844a 0x2bf61128e0495ef 0x2a9a4ebc22513ad 0x89428f4aa7844a)) (q (w 0x1cae112872a8a3f 0x1a2200ac2250029 0x8940a34689844a 0x2f611280bc828f) (w 0x81a481c2251205 0x89446f4207844a 0x1bee11286fa91bf 0x34a3d8c2250f61)))) (q (q (q (w 0x18c44d40d3844a 0x89635a86ab1126 0x120a3a2c2c30e89 0x29cc307489b8ebe) (w 0x2bfe0128dc894e7 0x302a582c2631d55 0x2c1e6958ab70006 0x21d443386d71049)) (q (w 0x2c5e3338cba961f 0x2b4423d82671b6d 0x12bc259873a963b 0x2cae2a88ac4963f) (w 0x151a5a7c2670599 0x60c5674b539236 0x2d665c78cb4959f 0x26925aec2351bbd))) (q (q (w 0xf042e849a581ca 0x10243b787930a8a 0x14dc076857e8813 0x196c2c78bd48aff) (w 0x13e42a24b6b8cbe 0x14dc24a4b6d87fe 0x123432f4497892e 0x1bbe377859696df)) (q (w 0x30125bbc18f03d9 0x18b45684b7b8b52 0x2b9c0ec8a8c96ff 0x143e48a3283b3) (w 0x2b9e5a985669467 0x3c125a9cb9f0b49 0x2ddc0094b8b8a6e 0x1cbc38182bc96ef))))) (q (q (q (q (w 0x2e761ae8482857b 0x2bba5d7c1ad05d1 0xc1c5094aef866a 0x2ede2dd8aee976b) (w 0x89635882251131 0x2eee0b98db51a09 0x12025e6c12b1981 0x308c4244bd5928a)) (q (w 0x1d643b384d297b7 0x1a6e336869a97bf 0x2dc25f0c2bf0511 0x2d8a185c30b0e92) (w 0xdf45e5828903a2 0x746335823f14b2 0xfd21bec6151499 0x4341454749826a))) (q (q (w 0x3a409185391b96 0x3c245e28960821b 0x29662188a6a949b 0x13225b1c6b91099) (w 0x684007865f1af6 0x17825b8c5910bba 0x13625e2c5911936 0x248463f44d98862)) (q (w 0x2bec0018d7c9243 0x32e44e14afb8372 0x2f9e2c88bfa97cb 0x17842d3858f1645) (w 0x1a4a591c5df151a 0x175c328868d160e 0x2c1e591858f0b0a 0x18225f4cbe70cbd)))) (q (q (q (w 0x24e45e84beb8cc6 0x24e65548b8f1906 0x1a6e0dc80550d35 0x2f463f880c9103d) (w 0x3a9a4c8c1c91321 0x19446a14bf58cc6 0x113e691844e97f7 0x2eaa34dc69b036d)) (q (w 0x26245954bab8b52 0x7640b94b2b8b22 0x2cac317885d140e 0x2d92600cad116fe) (w 0x2f9c5d84b658da2 0x176c32f86570b52 0x2ec42c88c169763 0x30167408bb097cf))) (q (q (w 0x2cda0ffc12703fd 0x196c34982cd08ce 0xeac47c835b0c5a 0x1ec54c83f71642) (w 0x30145bd80090a76 0x2ec42c7859117ce 0x2ee63338bb8980f 0x2fee67f8bfb0d19)) (q (w 0x350c3e48bef160d 0x2ee45fd86a30cca 0x1f262ef8aa319fe 0x19c3608b651061) (w 0x35424a8c0307ee 0x19441668b070d26 0x7dc2c8858f051e 0x2d8c35089350bbe))))))))) (q (q (q (q (q (q (q (q (w 0x35633286a3085a 0x12541f780ab02a5 0x1b0c40e43ef9676 0xfba360c6c11072) (w 0xf541fc8c6501c6 0x196c316868106b6 0x75c351866501aa 0x24d436080670b1e)) (q (w 0x1f2464a842d0d42 0x2dec67f8bb1180e 0x177c0fb8c05039e 0x2aea06acb6317ce) (w 0x1a44316835b078e 0x1b0403380d50d1a 0x163c5b186a1126a 0x1f2464a842d03ee))) (q (q (w 0x73c5bd8bb1180e 0x2c5c5f385df180a 0x73c5d88c070f92 0x30145bd8cff0bbe) (w 0x4d455840d597ce 0x199c73a82f10d22 0x2ac21eac005048a 0x18b41ad83c70a76)) (q (w 0x1fe21e3c68d0d22 0xfbe42588271556 0x1a062b0817b1051 0x54c098815507de) (w 0x19941fc835d0046 0x1b0403383c70d46 0x1f1c3508781126a 0x2d8c64a842d07aa)))) (q (q (q (w 0x7dc5d8858f0ae6 0x1400185df039e 0x30145bd8cff01aa 0x2c1c3d6413197ce) (w 0xf1e46b8b7b12ee 0x1a8c57686510d19 0xf1e2ef8b7b078e 0x199c1eac53b0d49)) (q (w 0x4c41e382470d83 0x2dec67f80d5000a 0x3565d88be7180a 0x1352098c53b1645) (w 0x2a6408843c78862 0x2a1421f80090f5b 0x1a145918aa908ee 0x175c13286a50cca))) (q (q (w 0x196c2c785a706b6 0x14ec5d880d50c5e 0x1e563ca8df28d0b 0xfbc1ae87810d01) (w 0x1e421683f90f8e 0x1a142ef81f7043a 0x15cc5b18b0711ae 0x23bc16281710b22)) (q (w 0x196c1318795056a 0x2ec42c780d50c5e 0x121206ac53b0d82 0x1ec70d43ef8862) (w 0x35660080d48d03 0x95a342cb630d99 0xc9c3428b630686 0x23bc368872502e6))))) (q (q (q (q (w 0xff413182f516c6 0xa3c21686670cca 0x261427a86cc8d0b 0x390432d8a6d0d0a) (w 0x23bc1fe8b63085a 0x592342c3d50cce 0x2d523cac1731a5e 0x1f265eb80250006)) (q (w 0x23be00280e71709 0xb0415a89ab0f29 0x175420c841d0cb6 0x300406a8e410d0a) (w 0xaac3f940d590ba 0x2b341c785688833 0x1a164d986a08bab 0x19123caceb51089))) (q (q (w 0x19163508b651366 0x2a024c2c75f0909 0x9743064a85990a 0x177a134c6a304d2) (w 0x19ac5e54abb883a 0x2c6e58d86e4960f 0x1a42591c4fb0a85 0x16242f04b558cce)) (q (w 0x2ee61318d8c9763 0x197a5e5c2c31d81 0x258232bc657169e 0x10442a24b4f972a) (w 0x5c43178d0297cf 0x1afe0ca86be97df 0x176c0fb8573116d 0x30ec23d48b78bbe)))) (q (q (q (w 0x8043e04bfb9c3e 0x301629d83f89803 0x1edc1754c0780f2 0x2ac22847b785da) (w 0x238a055c46709ba 0x259440f48e38b7e 0x127c251873a92cb 0x1c943d48a909813)) (q (w 0x151c4a68c229523 0x26dc63e4c0b894e 0x1aac28386cc982f 0x307644d88e89837) (w 0x240a610c5bd06c6 0x16f446449038b72 0x18543de4c3b8672 0x102c2078954987b))) (q (q (w 0x2cbe59784d4987f 0x2f7e5df843117bd 0x312e42082991061 0x269e0b685a9134d) (w 0x1f9a0f6c20303d9 0x302a62dc7cf053e 0x20dc3f7883f0192 0x10961cb84248fdf)) (q (w 0x168a41fc39b0b2d 0x1f344b945a38d96 0x2f72096c007025a 0x168c50940a38146) (w 0xc7e18f8daa8b47 0x9e2365c945164d 0x3c24c4973852e 0x13bc4fc84f297bb)))))) (q (q (q (q (q (w 0x317e4518e3893f3 0x165c1ab839b1c5d 0x3196119823f1bd2 0x3a522e6c5cd1245) (w 0x119432d49239d1a 0x1f3a636cdb708a6 0x358c2404c85894e 0x32263e3894313fa)) (q (w 0x21da4e3c9c707f5 0xd8c1f74c8f8862 0x2f6e5ed884687df 0x176a649c0e712f9) (w 0x107c2f14c999c82 0x40c52080330b4e 0x3752019c1ab073a 0x512081ce8d05be))) (q (q (w 0x174264892308e2 0x49c06c80eb0636 0x16440b9858f1926 0x8cc13f823f1bd2) (w 0x24420e83ae8357 0x5340b280571672 0x3641198c5905bf 0x13b416f439d824e)) (q (w 0x11b41ce82e3029e 0x8f4636812706b2 0xc2e680d9006e 0x5cc64981b501d6) (w 0x8cc5fd8de90b22 0xb7e0d5823f04fe 0xe763ef8c210fb5 0x21ac610898d0901)))) (q (q (q (w 0x33a43e3894310ba 0xb7c02c8164883f 0x163c06c81ab0992 0x5cc64980eb0b9a) (w 0x8cc5fd8de90b22 0x17220d5c23f04fe 0x8fc1198bfb0b9a 0x17408142df84fe)) (q (w 0x53c063405d8636 0x24402b841d075e 0x49c59c807100b2 0x6d400180d9006e) (w 0x17416f823302e6 0x6ac32d8dd506b2 0x8fc6f4859102e6 0x324c093827f0466))) (q (q (w 0x3a145b1841e80b3 0x17429a8a0280bb 0x1a1c64c8a67197e 0x2fc177831f14c6) (w 0x1274031866701d6 0x40e035839c80bb 0x40c42e853b15f5 0x33a4372870303e2)) (q (w 0x6b42a88a9d085a 0x28640fb821900ba 0x2d8c32c849d0066 0x18c0b685911356) (w 0x3ac093805903fe 0x9fc05f823d047e 0xce64980030506 0x1a202ccee300d1))))) (q (q (q (q (w 0x40e615805d9db2 0x6ae1ae848310d5 0xfe416fc3fd1191 0x33a43e389430356) (w 0x1ec29d810316c6 0x324c07580331152 0x2d5c02e4103817e 0x2d8c67488e880bb)) (q (w 0x3ac06c8d3e8357 0x226c0d541038206 0x1744da8d3f10d6 0xd740b981b5024e) (w 0x8cc08185711592 0x3ac0198283017e 0x8fc2a88c9301b2 0x7fc1bd8c6480bb))) (q (q (w 0xcc001828304fe 0xd3a081cc9301d6 0x40c13f81a31dfa 0x68e615823f0aa2) (w 0x68c3dd83151831 0x40e11f85510206 0x34fc5b1896b083d 0xc05f855106f6)) (q (w 0x17408180d901d6 0x8fc1418c930066 0x17664785f08067 0x31a081c34d10b1) (w 0x1b32019c0330a6a 0x11a422a41a389fa 0xc7e35a806883ff 0xebe427898b0689)))) (q (q (q (w 0x7fe60881ff0cb5 0x107e1458bfb030d 0x115615f85911bd1 0x222a2e4cde10461) (w 0x1c941a1828f083e 0x33a45b186d115de 0xb417a816d1c12 0xcc11981b505de)) (q (w 0x14ec09380030d46 0xa2a20fcb63047e 0x5cc15f84550b92 0x11560198233047e) (w 0x11540da8a5f083d 0x3a0a20fc6a3024e 0x1c0414545c98296 0xcc1958b9b083e))) (q (q (w 0x5b411e823f0576 0xae696802a8657 0x52c07a432b8656 0x3d415d85c881eb) (w 0xcc55040f58656 0x5cc15b8a1b1e1e 0x3d4119823f062a 0x107e60c81728657)) (q (w 0xcac22a832b0055 0xcae49980f581ea 0x3d4158814b1941 0x5a207ac32b056e) (w 0xac635183091bce 0x2be215bc6b114ed 0x1a8c521860909b6 0xcae29288788613))))))) (q (q (q (q (q (q (w 0xd3a22ac5391c6d 0x136e15d80f5065a 0x5cc26d834b1831 0xd2c03180588697) (w 0x5d405d81f28697 0x217c14581f700d6 0x20544368879041e 0x14ec0a78b7d0fc6)) (q (w 0x57c0ac85390a6a 0xc7c76c883d0646 0x3d403486990d2a 0x260c21c40bb8576) (w 0x35a43f488890a82 0x3aec4398bfd10ca 0x14ec0af81591cfe 0x3bac1a785390a6a))) (q (q (w 0x1a435580bb0422 0x2ee00782bb0696 0x177c34887b50845 0x57c01585a9168a) (w 0x83e10886a30a76 0xae10783230055 0x21c443e80b50615 0x267c4f7861d044a)) (q (w 0x1d6c57c80690d32 0x3a142a7868707fa 0x67c0c08a870bc2 0x85c0af814f0516) (w 0x3d4351832d02e6 0x14e469c853b0a6a 0x2ec0158cdf001e 0xae05d802b083e)))) (q (q (q (w 0x2ec01589a900d1 0x170c76780688057 0x3b641908bee8177 0x2ec01586a31352) (w 0x387c26182cc8057 0x5c45c4862515ea 0xe2439a40f582da 0x89615a890a841f)) (q (w 0x8dc3138a731751 0x26bc26442bb856a 0xc2e70f847b08de 0x129c18fc0c90905) (w 0x33a434c80688647 0x123464140699946 0xfec1e283f8865b 0xf163428d0c8697))) (q (q (w 0x107e0c38f2315a5 0xa2a02cc0bb00b1 0x39424d40bb8066 0x222a211c3730896) (w 0x135c5b2446f89be 0x136e0b88b16891b 0xfd22e4c8b31d51 0x12942a145cd8752)) (q (w 0x2ee05d82868c13 0x2ea143c07d02a5 0x54a342c17f057e 0x14d427746958146) (w 0xae0158b628e03 0x142188c5330621 0x199c51340518cd6 0x1eee3118bea8f6b))))) (q (q (q (q (w 0x2f3244dc06301a9 0x14c4478490b8a6a 0xac6158830891e3 0x2bda184c66d1505) (w 0x144d049238d56 0x171628785c49267 0x2342465c5331195 0x1ab41c948d18a66)) (q (w 0x1ab635b8a128727 0x1a02088c53b0221 0xcec47146818a66 0x260e35a8be691c7) (w 0xb24c5c6ab1645 0x14ec143402b8056 0x563588014805b 0x2ed2143c533124d))) (q (q (w 0x1a9c1be49278d6e 0x102635a840886fb 0x7b23d3c3390f4d 0x1acc10441ed866a) (w 0x26865908ab68413 0x2ba24d4c6ab158d 0x1ad428f43398672 0x1bfe2df86fe8a3f)) (q (w 0x2952501c35714b9 0x2b424b49999332 0x168e35c85a2892f 0x2a9a096c66d0259) (w 0x1a9c3954a138d56 0x1ade35b8b308e57 0xa9246fc6af11bd 0xcd45c642a5824e)))) (q (q (q (w 0xebe5b183ae9433 0x81a492c3351249 0x7145a942078d72 0xaf619a82bc8d73) (w 0x1bea19ac6b3116d 0x2d8c1a246b38d66 0x8c1964345867a 0x5631e8014865b)) (q (w 0x7b2143c66d050d 0x5b445c41ed8b76 0x1a7e357869e8df7 0x125a19dc33b0dfd) (w 0x1a9c61e4497814a 0x1abe15a8e4e8d4f 0x240a07cc12f01f1 0x16ec46f412f8d6a))) (q (q (w 0xa9629a82a48dff 0x1f0a072c0e51465 0x3d668d8a8d01ea 0x18323e1c11b1025) (w 0xc5417687b50156 0x22de25282b68157 0x7e435f48b9911e 0xd9e2ac836691bf)) (q (w 0x235424d81251629 0x15662238531117a 0x15f245ec6130f69 0x28c41b980030bee) (w 0x12422becc7518e2 0x1ac3f149038bf6 0x20fe41f86588fc7 0x1bb250dc5ff1a15)))))) (q (q (q (q (q (w 0x1bb64648ebb1836 0x21e464808713f9 0x1fda513c79d00b9 0x15142538ebb09f6) (w 0x262a519c4790a8e 0x109c26a4a0d941a 0x6140cc8a529483 0x294e14f88c49487)) (q (w 0x1f5c3f483bf0fb9 0x2f0c3454a558faa 0x20ec4c7884c94bb 0x298e0cc8abe931f) (w 0x2252539cc4b1039 0x29de415884f0532 0x2b52541c12f1129 0xe4a543ce3103b6))) (q (q (w 0x288c52a4aa78532 0x2194777876c94ab 0x3bbc4964abf90b2 0x216c42f87f310c6) (w 0x2b4e27d8864958f 0x1fc2520c10b1481 0x18ac6924ae9896a 0x200c548889695df)) (q (w 0x2b4e569885895ef 0x11f257cccc50cb5 0x3ae42e94afb86c6 0x13bc4ee84f2962b) (w 0x1e16398878493bb 0xfe41d0835d17bd 0x34e42404b1787ee 0x228c6184b218ebe)))) (q (q (q (w 0x100c4224b2388da 0x100c41e4b31909e 0xe7e1cf8108968b 0x385a5a9ca290f81) (w 0x2df62a185470802 0x2c23a3c28f0e8d 0x233c51e40b1870e 0x176a467c369140e)) (q (w 0x194c30748e591ca 0x1a8c5f88241123e 0x108c2a78611090e 0x14e45f882410896) (w 0x16145918b968847 0x18462188900890f 0x21344148a0b111d 0x247e67f888c9203))) (q (q (w 0x29b2505c2990669 0xbec4224a3d8c46 0x12ac5484b8d9016 0x1fdc14b8848972f) (w 0x21f42bc87f69737 0x15e65b188671092 0x6045bc81a70add 0x2ed610185d096f3)) (q (w 0x10c452c8b331509 0xfe40278df09667 0x202246bc8d71252 0xa7c155880500b2) (w 0x2a0e54188629787 0x2f36002853919c1 0x23246b584fd0e39 0x57c6b5471d93fa))))) (q (q (q (q (w 0x2f0c3f54bdf82b2 0x2e662f28b989787 0xa5462087a50d89 0x1b419d46c58522) (w 0x32c115433b8362 0x1c1c5f684808197 0xf3c546422b928a 0x1e342e947a59a36)) (q (w 0x25821c6c38b071a 0x390a3c6ce31160a 0x2c0a28ac6630a2a 0x182c32d49619e2a) (w 0x1ef635587bc8c17 0xf9a581c4a51191 0x2a1c3c643e78e9a 0x346c0cc81048f1b))) (q (q (w 0x6a47384b05943a 0x2fae20288c897cf 0xa2a5f6c0591099 0xb25f8c0dd0582) (w 0x16ec1e24bfb81ce 0x30c60958bfa9833 0xbc0d2823305a5 0x164013828d0516)) (q (w 0x69651d828a805f 0x28ee44483071021 0x30f61fa80230349 0x2aa2567ca93159d) (w 0x165c1aa836d0732 0xdb41d98c529897 0x2d921b6c00306aa 0xeca629c1f7085a)))) (q (q (q (w 0xc55885df0b56 0x246451987da8b57 0x1a421688e90d12 0x314c2d58c6587fa) (w 0x166416082b502e6 0x1645b1806906da 0x69c1478c3117da 0x69c6188c4b159e)) (q (w 0x374a1b6cc2b159e 0xe6600183550732 0xe642ca86850b2d 0xd2c3e44399994a) (w 0x165605d8ca5004a 0x1574442898d0be5 0x223c252847c8abb 0x182202ec05d0bce))) (q (q (w 0x21ec44c881709fa 0x89c435855d00ba 0x9c142811906ba 0x23343ce80e717f6) (w 0x1a84540875f1232 0x67c0d4842d11d2 0x2d8c0348d490b32 0x16542b98a9300b2)) (q (w 0xdb40018acf0732 0x1fa2013c07d1862 0x1763ee87e71cca 0x136443f88af101d) (w 0x6a64548b64833f 0x1645b180691c0e 0xa161478acf17da 0x30f21b6ca271501)))))))) (q (q (q (q (q (q (q (w 0xbd43478135182e 0x1f45fd8119176e 0x6c0d241358cce 0x196444e41a5987a) (w 0xff42e886ff0ce6 0x67c51d83a1034a 0x2fec08c810b176e 0x21ac1b68613026a)) (q (w 0x2fb45148285004e 0x1b443c988e90ed2 0x2d8c03488a91116 0x22346188acf00b2) (w 0x89c57641359526 0x271a09ac285026a 0x30c4001801b0046 0x2b3c21682de833f))) (q (q (w 0x69602c8b6300d2 0x13f440c811917f5 0x69436684a510fa 0x1a4567842d07fa) (w 0x696618805916c6 0x24640d2875510e1 0x2d8c034842d11d2 0xff45678c3100b2)) (q (w 0xa3c1608c64834b 0x1a9421a86671bd2 0x2fb402c8b63034a 0x9c5678c311526) (w 0x12ec558419f833e 0x9c6188003033e 0x2de43b54027826a 0xddc60685511b96)))) (q (q (q (w 0x3c351800300b2 0x9e29d8026826b 0x1c7a0cfca290351 0x30c4002823f0cd6) (w 0x22a469c88c8834b 0x1645b183fd083a 0x23020d4c069004e 0x192c44981c708c6)) (q (w 0x19344968e1516ca 0x1ea4372872f0556 0x23244fe83bb0da2 0x13f40ab8818850b) (w 0x2fb4142887d05bf 0x1645b189fd004e 0x16da142c0691862 0x2edc68b8207081a))) (q (q (w 0x1fdc40087fd09ee 0x23244fe83bb050a 0x1a4368879317da 0x34e4618805916c6) (w 0x1fe41558206850b 0x34e414288871106 0x6944548bed00d2 0xeec27b8412850b)) (q (w 0x2efc46489fd06c2 0x16fc0d5875f1a72 0x1fdc3fa87f90ffe 0x1645b183d700d2) (w 0x170c61880270102 0x2efc1ae8c0686c3 0xe644a28a908733 0x9642bd439980d2))))) (q (q (q (q (w 0x275c27c84f7038e 0x27f458d8b65118a 0x1a41cc88850b7e 0x186436c43998556) (w 0xe241dd81c703fa 0x2d9446289d708c6 0x16fc4fe861d1636 0x21aa209c87b10ea)) (q (w 0x1a469c84130732 0x30c4013805916c6 0xd865f683610556 0x21f42df82df13f9) (w 0xa1469c8361110e 0x9c02c8b630352 0x56c0d28c3100d2 0x302c43c41a5804e))) (q (q (w 0x16ec44987fd10da 0x234c69c8b791192 0x1645b183fd083a 0x245c60780691862) (w 0x1dc0c1802f017e 0xbe01381a506ee 0x69401781351375 0x301a017c02700ee)) (q (w 0x18b46854135882e 0x14ec2d541a58462 0x6940d4c41d1672 0x2bfc6e68233026a) (w 0x30c46e580bb157a 0x4d60178685004e 0x1645b180690919 0x30c45f681a91152)))) (q (q (q (w 0xad40b9828f004e 0x9e0178685026a 0x1542017c0e70519 0x60c606802f047e) (w 0xf444484027804e 0x196c23a835a805f 0xd2c5ca81091af6 0x3c16080dd083e)) (q (w 0x940bf8183003a 0x23aa00bcbf1002e 0x2d94101883d02ae 0x1645b1819f1636) (w 0x34fc46440dd851e 0x1f457f83f907fa 0x1a402c8b63002e 0x1a45f680dd0a76))) (q (q (w 0x161460740dd804e 0x15420bfc88b026b 0xc09f41839b12 0xa3c35b41a5800a) (w 0x26d46078573034a 0x1a409a8bed0406 0x4d41fe8b24826b 0x6c4fa413582fe)) (q (w 0x2ac42738bfa82ff 0x314c2d541a58a66 0xa3c15a82bf02e6 0x14ec03e83f915fe) (w 0x2fb409a805916c6 0x15fa0d2c1a500d2 0x6a60d28415171e 0x1f3c17e85bf1801)))))) (q (q (q (q (q (w 0x180c2538ebb0ff2 0x127406a823f90d6 0x1645b183d700d2 0x4d42164285883a) (w 0x2fb400b82851192 0x6941fe81a9004e 0x4d402c8b6300d2 0x5c03e89b0802f)) (q (w 0x3742bf83750a6e 0x69609a80171152 0x22b45c784170b99 0x15fc076837518d6) (w 0x22a406e81a500ee 0x37203bc135002e 0x6a609a80171152 0xd1c1a181f70ea1))) (q (q (w 0x246475f8542850b 0xf2454382850e5a 0x105c02f83f31806 0x111c0de8173171e) (w 0x31ac549849d097a 0x14dc2bf80ed1346 0xad415f80770352 0x2d8c0018069051e)) (q (w 0xa2202fc1a500b2 0x3b44d1828b1436 0x1c1203bc017026a 0x143c34841a581da) (w 0x30945c785ad063a 0x3b44568dcd0462 0x2ec55e8aff0afe 0x1401386851b96)))) (q (q (q (w 0x3720d4c017026a 0x22a402f81a900ee 0x5e5f68017026a 0x213a02fca0705b9) (w 0x147a03bc7d711da 0x3b3c5b140dd8406 0x11a41d582e4826b 0x6a629b849116d6)) (q (w 0x15a118cf2317b9 0x2a641d5805b0c76 0x16ec5b2405780e6 0x191430e405b8406) (w 0xb7e101833d19d2 0x1d844a2872f1cd1 0x137c48d8c9686c3 0xfce29c8c7a8733))) (q (q (w 0x31d2209c91b0725 0x240c59f441f81d2 0x14e4559835b071e 0x2e3c57a8ad11312) (w 0xd6a1c7c5850f4a 0x24ac0b444758696 0x281c45188f2891b 0x2fa2246c169091a)) (q (w 0x38c54b44bb8b22 0x137e547881289b3 0x1ec004844b09b1 0x11d2225c5f700fa) (w 0x14e4572843d06e6 0x136625387b088eb 0x31c2273c4b51419 0x183c446450f82ea))))) (q (q (q (q (w 0x1aac27d86cc8a3f 0x15ee33386e68abb 0x1eda2bfc4a51245 0x1e142c045958852) (w 0x139c0bc838506ce 0xa7c014832304f2 0x1c4436f84a50192 0x18243b789450ef6)) (q (w 0x100439d402989f6 0x2c7c4fe88c909ee 0x5e6474891916da 0xa9e0fe82a716c9) (w 0xd9e15584b515cd 0x23a407b86d50109 0x17041008beb0d12 0x2c207bc06b080a))) (q (q (w 0x284c60d8b1b0dc2 0x1ba21c2c50711d2 0x100c60d44e7877a 0x12ac18f45978b72) (w 0x11de3188476863f 0x17522ccc6a3185d 0x1b622d5c1d90b0a 0x71c1c384ad04b2)) (q (w 0x22cc1a189d70c92 0xd0e36887250f8e 0x15a225fc3c9097d 0x16b6546858507da) (w 0x1aca2dbc3fd1519 0x2022255c2ab0956 0x129c64b45cd8226 0x223422388be8bcf)))) (q (q (q (w 0x17de17f8aac8be7 0x235a307c357119d 0x304c499463186e6 0x19164ce800900fe) (w 0x19ce17e89870725 0x1ade24e86571a6d 0x1b7e27b84f912a9 0x14fe27c83ff0a7d)) (q (w 0x105c1ad8369180d 0x1e0c0f082d88dcf 0x318c44641e1845a 0x200403187fc8dd3) (w 0x200c37fc6b10d6a 0xf1c3fb46ab8d56 0x260c3b7812b0eca 0xf1e08587cf111a))) (q (q (w 0x20aa382c74f07c9 0x129c2a0471f8d6a 0x9dc38789190dfe 0x1aaa2a0c0590e3e) (w 0x1a6438f85410192 0x10c464f454180b2 0x15041b68cd70a8a 0xf545118cf50a6a)) (q (w 0x277c113800502be 0x6d4435888d0af6 0x13d43098429136a 0xa3c0b886350592) (w 0x2c4c18a81cf069e 0x16426d890d03a6 0x14441e345418cce 0x22343668ced19ae))))))) (q (q (q (q (q (w 0x288c4da886b1052 0x1ad42888878878f 0x288c1e3871f0dfe 0x2234435815f0256) (w 0xb2427a86670852 0x15040e7834f0c6a 0x74c5898171062a 0x21e21e3c05909b6)) (q (w 0x1bfc35a84a70a56 0x20943af83228a57 0x14ac59988e90fee 0x146c1e6874906ba) (w 0xf1c03481490256 0x22342a0810b0282 0x184c21489b510d6 0x2434589847309ea))) (q (q (w 0x74c31a82c90cce 0x136c0e7834f02e2 0x26f20a0c31500b2 0x16448681cf0c46) (w 0x20a20a4c3150cce 0x52c35241cf853e 0x5040ae814914be 0x188c68141418cce)) (q (w 0x18c0a083150cce 0x270c6ee87b68293 0xc5433380590c5e 0x50468181490282) (w 0x5263338063062a 0x199c315823b0155 0x1ff4064882a8157 0xb2602c88288477)))) (q (q (q (w 0xf1e02c895f10d5 0x1d2c13c843918b5 0x120c3b0875d0e22 0x218a214c17b06c6) (w 0x10e6333829f07aa 0x192c26dc4f51179 0x1b044f788630a86 0x1c3c38389190f52)) (q (w 0x5ec214843904f2 0x21ac0a48d3900d2 0x1dea21cc15f078e 0x10142a387b716c2) (w 0x1f7c14f86c110b6 0x57c21c8887133e 0x1a40a083150cce 0x10e61e381491a72))) (q (q (w 0x57c21486c10fe5 0x1a421c87f9078e 0x20a443581491a72 0x98468343c780b2) (w 0xc5433387b71542 0x10e635885468853 0x1c3c3af8e6f0905 0x199c3db822704ee)) (q (w 0x184426d85248a57 0x136e40c880f0d62 0x25ea292c2b310ed 0x42c58b857b00f6) (w 0x27bc26a853b164a 0x1d641fe84050ece 0x13f42188c230a22 0x136c35887e710fa))))) (q (q (q (w 0x56426d852502b2 0x1fac15987f689b7 0x21ac0ac84db0dfe 0x34e40af82c9078e) (w 0xace055888d0292 0xacc62c85350d35 0xace0a083150156 0xa3c0cd80690a55)) (q (w 0x5cc10b8589069e 0x50418a886b0566 0x52469c83c70592 0x85e164886b1456) (w 0x11647680450a85 0xace48c854311ce 0x8ee11d88e70655 0x85c0a481410851))) (q (w 0x664001837a8293 0x38d45ab8d190372 0x1a940a0814b0a76 0x5cc3db8d070bfa) (w 0xc5433381490156 0x57410b83c70282 0x157 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(7,1826969),(9,50180588158495484242769527087340797992),(10,1035949972367917177),(11,136903090692231),(19,963884132261617799),(20,1427417853996265668979753508209367477467160593),(21,14966775872),(22,113809789468807),(23,1134967583599452208),(25,1121499123834839191),(27,128103306305670),(34,106393515609144220036505688),(37,8080651300866537078923),(40,1094478076094898315),(43,8191291231262745960587),(44,1581239),(45,576522879072976952),(46,7505115550092362133623752429551632),(47,614091105752682590642407858374),(48,9334975834338937225364),(49,139104932995265),(52,63),(59,12987588797364873920576),(67,623984045235574551671504306238),(74,874024356756316928273650507805),(75,316947410437921443199100575822),(77,846853145309220565352855535686),(78,6368958884011645846577117779017768),(79,916177787583101432530488442964),(81,1126003273486229651),(85,139102583791803),(88,5760432135305891039584357900853274),(90,1117005966950203407),(91,1135043455740772441),(92,4462655056206179551408873255616652),(93,1121499123901980838),(94,74962256289212361784475776),(99,14899962043),(101,93694961032858202682998803),(103,9224466538023232135315),(105,9150621010532305518720),(106,9335174030109896605774),(110,508963938403745857),(114,8486502191234995904659),(122,5111783787710920978880936709324945),(123,4722722302978496339985),(124,619043167846117597220361592971),(126,856689267197407851383156326406),(128,999914576064487513),(129,6937153602761000305435512970862614),(130,9187564043226314096808),(134,7932942225992777425031),(136,113809789468811),(143,67103500542408132071235723),(150,999919527625449619),(151,62128313196606),(152,626472924402985975673557475504),(154,1056880),(156,4908912643605202254936924618899590),(158,619036216264346319887313035407),(159,1040432681274458250),(163,846824135369716858559388114966),(177,74960522092585459421347997),(179,7464818089662154145023577603678253),(180,1094496220117393614),(181,222104838832168),(187,61479310120983581738122350168600051751),(188,123315156462621037557170201),(190,1585335795895197713),(191,999913480378310791),(193,1859803),(207,72544035327740376324227128),(209,4722861928861804249117),(210,968387731620216967),(212,5050926654774266365506549070626955),(213,28724166766),(225,824256598410469415),(228,1116992773347090489),(231,100063678767129),(232,1094477526070411414),(236,1121528813870252205),(238,4722776358819750961181),(240,777520040665260331767880409137),(245,1130537113307701449),(246,1360149214235279398),(247,1094495120471548039),(255,9187568539678109270162),(258,1558331239084736571),(259,4464621020978478563384),(260,11806461178467313852433),(263,36271648864106050285371436),(266,106114953126033),(269,1080981568514555993),(272,9664602193),(273,131954281685136),(274,9187573055923462529205),(277,8376924879037196996799359030321174),(279,67103500542411981100499098),(280,69521204589647310141726870),(285,39881261889498400266496745299728072791),(287,41875347351328247353881055308838084670),(289,73450582456316567458594962),(292,1139547611231748280),(294,508966137695428673),(298,1116992773280178230),(299,981890282352779328),(308,1094497319091937461),(309,544996034226028606),(311,11879669898),(322,6490955433159391457044966790381624),(323,8929210537655454359691),(334,1396182408629731369),(338,73148092607368896418242694),(339,4722861914566944956441),(342,1099011913835569335),(344,1099011914909606109),(345,129666149572694849910472792),(347,544999332760977464),(348,1414163272303001626),(349,9187573047676252905653),(350,1072111387911986430690055290894),(354,1139547609419391129),(357,1121528812796190873),(364,1414163272303001642),(365,1414163272302936090),(366,614091105752682590642139422918),(367,4722911480554346643521),(370,8892330559207405863110),(388,120409141239986),(389,75264524642103368145567896),(390,37478951172067865624117276),(391,100954161410918088182521873),(392,1085487920612253835),(393,75264672153005564112576664),(395,6899906541816393212058),(399,12618117929805699014681),(401,1540278906014588953),(404,1135012671898730652),(406,126458401448087),(407,623997344747949569275357003930),(408,75264524642054433703206971),(409,544996032413884464),(410,596758433233301089616807837752),(411,12483739711),(412,495431697098473501),(413,4722830397065933545483),(416,96718788444595699803717688),(417,174244678668279312559232619881737761464360),(418,1441187619047702576),(421,999912930488664206),(422,846820508149126327687409426454),(424,133056410730662),(425,36271058496239748084465688),(432,6957183444485976406670429007626296),(434,846851936235817990384456908807),(435,4722911462409384435729),(438,539780547034816067526350848050),(439,9187519002281500024982),(445,8523413693231168536710),(446,113643639274792352479641625),(448,116010826260627),(450,2596457947525093554722023026171930),(454,2596428236965036230382903556710414),(455,9187573055923462791344),(457,1441220604597854264),(458,7416487435122425118868),(460,508955141706620984),(462,4665484090702750609235246634418192),(463,70427898891316682393043092),(465,127007620407462),(466,13577312602188029632529),(471,792357796324581029851909570608),(475,3099417838839008919579),(479,4612095889978306289712),(481,104580127104908851625443387),(482,38689795687281930933878832),(488,563010430923399216),(490,2048207),(496,12322920488329584156742),(497,12322920481182758551566),(498,12322920481182758518798),(499,15827801854637481967630),(503,103367400792108542871592982),(505,16980533463),(515,100949475365900790123339790),(516,1855545176266219568),(521,1589839392301080632),(523,116562259992721),(524,7600743172037384085561),(525,954876934080757899),(527,8523413693780991590551),(528,1085494517279621265),(529,1094492920844050579),(530,1080983221607956624),(534,1884271),(535,8377254210081223103721064366563357),(538,1121523862846480534),(539,8523395679382683443335),(540,193522167382096),(549,8966158070648206426319),(551,4908912643605202259443826875285704),(554,14965981262),(557,7504798598752878630140239046606888),(560,9298280542513239957673),(567,175937967104056),(570,73450766910246507081433230),(571,75263749811297729922900116),(573,1121528813870317752),(574,1540279456911474758),(575,12617969311018801217558),(576,1540279456911474710),(577,1540279456911376406),(578,1540278906820018198),(579,76171514204273961841959112),(582,8966203114341464228055),(587,8486475169636828995731),(592,1824024375511933004),(596,73148498539320759702175878),(597,5132068666238899993710338586951705),(603,1135026962529230864),(605,1121528812863619241),(607,1067472423128490137),(610,1116994972370542650),(613,136354006220952),(614,76473708761179823164465352),(617,1558296054712647754),(618,1558296054712647706),(619,16106659889),(620,38689020838453096498151449),(623,702630268594946107),(627,4575283467173063131176),(640,224306613780509),(642,15089729419808250069021),(644,37480131907821365445066780),(645,1139543210835968173),(646,121510733349021),(647,1040455773166624807),(649,139102919409821),(650,1139544310683238557),(651,139103053611165),(652,8782565626846194627026840682053672),(654,138553297944732),(655,1099002567986659442),(657,193522167308361),(659,871585959134056323021737558103),(660,1585333595462557769),(662,12322888959833657188366),(663,11437499272096421175318),(671,12987084338677513052237),(673,193522637176920),(674,193522637176912),(675,193522637144144),(676,8486484144393913065499),(684,1094501717742641302),(685,111829918476953286232129607),(686,563010432668401726),(689,13577348635934797389872),(691,1441222253865271313),(694,11806492703664235683857),(700,931005870987166365753912754266),(702,69823805010983480561623222),(703,1585335796432035869),(713,626472924476808980763803721880),(714,626473226671437938723485343922),(715,563012081130389533),(716,9335174020214560358581),(717,963872582959571002),(720,37783101318056363772248104),(721,508966136822898748),(725,75264524642109967228846253),(726,75264524642109966758838415),(729,119857236893723),(731,1121528813869989969),(738,9335169527061702992077),(739,1126033512673271955),(740,15532703502798797938743),(742,7084252335878412132379),(746,8560329705974331482318),(755,1585329197080502297),(758,2140056523923073073162),(761,6369280797389296321104462620360763),(763,309521584070634994751219654685),(764,1139548159443640499),(767,134704335896755),(769,963872585039945786),(770,1657391190909968401),(771,1139513522008572042),(772,1585337445699518551),(773,619045284278066755054710767798),(775,8892330560856673296523),(776,316949224343263281998092230681),(781,4612095894376352800816),(782,544996033957593150),(784,9335178533709792370861),(792,8523395679932775006415),(793,1139545409590984885),(794,76473708765686720051503284),(797,999913480378474635),(802,549710667369910257471049556106),(810,16644243545),(811,75264192533143952200892568),(814,1121530461661241528),(816,1121523865061097589),(825,7708108006276379245455877534654523),(832,120410483581067),(834,1121499123834757255),(836,576521229805486097),(842,75566054927062595078873230),(843,103916131229846),(846,131956832059503),(847,4464621029226359275576),(848,233105055924286),(851,37783396492997436956704830),(852,76473782579687914745594029),(854,175929444278332),(855,76473745650164369345388712),(857,5132068666238899993710888342765624),(859,70124781907120297960218711),(860,901317066687058527838989058091),(861,213856219643910),(862,69521425946094037854437510),(863,33853797224871843798065196),(865,576517380843634702),(866,7870322675248434889565073431781414),(867,224853617901608),(868,3449143),(869,1860034480363200537),(870,576521231617622078),(871,3547451),(872,227057741971518),(873,28110882955774701039091752),(874,3514641),(875,13208337187767973437495),(876,3099395317540793450536),(877,12282159190),(878,3514649),(879,213311497658440),(880,3514653),(881,66528037314615),(882,237503102435390),(883,968390482010407057),(884,1017933926738837618),(885,1040449725315334286),(886,623986463087249809726872617022),(887,72544146395566073649102998),(888,74055635715979087561023695),(889,544999332492476472),(890,164378196393990),(891,3350827),(892,8929264565456276480169),(893,136905372475561),(894,963870386017198219),(896,1126020867820175514),(897,3547439),(898,15938482319629830635534),(899,3383607),(901,616566985867709920896671531068),(902,1135024762164027481),(904,3547447),(905,36269877760486248263516184),(906,3350841),(907,3383611),(908,3416379),(910,539804122564168692978363859006),(912,9150404784419448447030),(913,626473226892803381103231918235),(917,4612231017210393067580),(919,3547457),(920,3187015),(921,3099395317538511470598),(922,36271648864101102483046444),(923,3318099),(924,222656742391880),(925,224306009833544),(926,11806479192865622130736),(927,179775788908616),(928,25390246441294180282368039),(929,3187019),(930,1121515068766822581),(931,118209782366265),(933,3481935),(934,3514703),(937,186372858675272),(939,2810177),(941,117112015798416),(943,3514711),(945,132505379938449),(946,3383643),(948,3514715),(950,563010432668467262),(954,9298140877040802046033),(955,106394622792082212799569937),(956,76171477306276165937889480),(958,75566055071195379098861702),(960,3449191),(961,11437499272096421175334),(963,76473782584190413452181704),(965,1286168),(966,1139547611231650008),(970,9150512907648506642489),(971,995410430440046736),(972,594278322283710940541915545744),(973,3383667),(974,3416435),(975,3449203),(978,1121528813870227632),(979,11806492703664504242205),(981,119861331779735),(982,999913480378302603),(983,73148498426729117535846534),(984,4722780864069048614986),(986,1139544860908855483),(987,1126003273486450860),(989,1139547611231699154),(990,4612208496464550920254),(991,5071201630995395356439648268337290),(992,4722861914566945112112),(993,14698111004),(994,4722861911817964634138),(995,230906032668734),(997,316947410474810426097557692478),(998,137453114974355),(1009,1080943082922958863),(1010,76473708761179823500034248),(1015,4908882922161491667182341585322039),(1030,74962256293718162583183510),(1041,1004402780179947574),(1050,1117010367815032890),(1055,75264635363109005356892328),(1064,8486466157489234174016),(1072,229400),(1076,999917878962176183),(1079,1135012669683376192),(1101,1139547611097399374),(1103,105562780868657),(1104,1117012562409136157),(1105,14832836817),(1106,999912930286878801),(1107,999912930287362190),(1108,16108011631),(1109,1117019161626460249),(1110,8929206034605582499975),(1111,4612181450124687704093),(1112,1117024659184681049),(1113,3449209),(1114,3088705),(1115,544999332760969272),(1116,1116956485437022264),(1117,1657386792527921231),(1119,6369280803736230665563365718851643),(1121,3088695),(1122,38690090862212007122681912),(1123,1135043456009175133),(1124,576521231349186622),(1125,120410416005259),(1128,1126020867820216459),(1129,1117024664621293736),(1130,1094495120403939478),(1132,67103057766503318954328198),(1133,132505110650929),(1134,968376736571383955),(1135,33853797224871844670505009),(1136,72845455256518530608226440),(1137,1360143716006101034),(1138,1130536013192208592),(1139,1080983767806247005),(1140,235304079179838),(1142,193521630511121),(1143,1089973376687325319),(1144,990912328974688403),(1146,13824565263),(1147,7637848342013284106256),(1148,118209782169742),(1149,11437526296992653131814),(1150,8929264587446643253417),(1151,9261351006325603614859),(1152,96723216019022086517801008),(1154,1040449725315334283),(1155,981902930159935638),(1156,9187577545776375971992),(1157,120960977551547),(1159,316932297389292601654705995802),(1160,1121523864993988761),(1161,9335178538109382574258),(1162,3121505),(1164,3514721),(1165,2892097),(1166,4464526432741718720537),(1167,1139547610761625714),(1168,287236849089221411937397956634),(1170,96723363809133164656861240),(1171,1441220607819128861),(1172,1040449725382910154),(1175,9187564034427402395801),(1176,1094495120471548102),(1177,1035946124346056851),(1178,3481903),(1179,113809252540550),(1180,616563660990083490834089107660),(1181,14698111110),(1182,36574286084320138648584248),(1183,69521425950599287017750671),(1184,309521584070553915114519986205),(1185,3449175),(1186,3383639),(1187,8486488679886492393677),(1188,109411541598346),(1189,1117010367546597430),(1190,2892119),(1191,3416445),(1192,1121530462063755417),(1193,1121496924475826326),(1194,213310893555784),(1195,1621356895795740712),(1196,1080977173152391232),(1197,1286160),(1198,12550627462),(1200,9298244507666356797617),(1201,132502963167313),(1202,911196412064140109638250856502),(1203,136903694032953),(1204,56826413423925238221193362),(1205,16107815023),(1206,75264524642109967430238414),(1207,3394597262068055244848),(1208,9298280541963484414134),(1209,93694149376116759298514966),(1210,864771402401169472),(1211,16980361435),(1212,986402131471908998),(1214,842273747645841542),(1215,8080624277619236593798),(1216,9335174000970690699378),(1217,193521630543889),(1218,1932092074401251350),(1220,1139547611231748312),(1221,193522435842136),(1223,1135012671697158205),(1224,1116998272919207993),(1225,9261130318940826394688),(1226,138548934615101),(1227,113262583472192),(1228,1504334222239252494),(1229,11843327642267988451354),(1232,69521425946094587946270859),(1234,8191327264458348617875),(1235,9335169526511208628397),(1236,12987489725868378095633),(1237,1121528812863414441),(1238,1121514516997619865),(1239,132505715417264),(1241,3481969),(1242,1966191),(1243,131955691233424),(1244,127008090284167),(1245,8523395675534191083655),(1247,227057741971515),(1248,9150404794861318774800),(1249,75566792796825545340256426),(1250,1080983771161509969),(1252,614084151551104333279308496958),(1253,5071204108084510436291420314091702),(1254,864792845160382608),(1255,113809252540554),(1256,121510666248348),(1257,1035947773277192231),(1258,13892731023),(1259,38690090835187110823575608),(1260,101167352037514),(1261,14429642890),(1262,619043167846117597221368316050),(1264,1126002723126460554),(1265,136355885326525),(1266,50180588059459978794679206346320134150),(1267,113643749955256794804297784),(1268,8892330556458223648903),(1269,136352327213111),(1270,828762947891413043),(1272,12282159242),(1273,73148498426729117535846543),(1275,13651153631026661179442),(1276,623997345854898342081756102810),(1277,1116998270905163831),(1278,576521231617687614),(1279,792356585258758943291015151664),(1280,9298086840439994327101),(1281,8486502194534135013582),(1282,9298244502719494168718),(1283,132505379938511),(1284,76473782579687914745856205),(1285,596758433233301089616807837751),(1287,1117027414004408500),(1288,1139548157295632477),(1289,563010432466927645),(1290,968387732693991562),(1291,11585073225236054728730),(1292,96723215973965199523192892),(1294,1121528813870399654),(1295,1103514961828012178),(1296,1085497268072218825),(1297,131955220938833),(1298,9298276038911934242894),(1301,83568722632727),(1302,102262299353139),(1303,113810661916807),(1304,127008760782983),(1305,106394770266968807229284432),(1306,1040449725315760270),(1307,999917328870465671),(1308,8191349782456284315798),(1310,1139547611231617193),(1311,9150670557827942711496),(1312,1558361479949549659),(1313,9298244507665618493574),(1314,1116998273120706712),(1315,1035927979517337616),(1316,121510196510920),(1317,9298280542513307254996),(1318,76473745663672971351752855),(1319,9335178535360402260172),(1320,9187577558973267247304),(1321,316949224343240762349010214937),(1322,5111761497233136021715709961043984),(1323,1035928531555762310),(1324,316947410733069348378386087962),(1325,1441220604597854225),(1326,1139548161054572717),(1328,76473782579687914410311897),(1329,100617193595030),(1330,1080990366620844071),(1331,119310837670039),(1332,8966117539351138853014),(1333,38689684925745548692537370),(1334,136905573990569),(1335,999917328870744214),(1336,9224371956382669840538),(1337,9150449853955188408377),(1338,37783396492997435614281784),(1339,9150666030035837517881),(1340,38689684790618316605898774),(1341,4612181464419681255486),(1342,11806479192865823457309),(1343,316949224121776236378945110041),(1344,228707009413182),(1345,9150666037728257966142),(1346,38689906390267669997142066),(1347,1139547611231649965),(1348,1121515067826962569),(1349,827009236169686802116526080079),(1350,1121528813870252208),(1352,1020135437826175646525613916185),(1353,16309272763),(1354,1139544862452711644),(1355,1040449725517127830),(1356,999913480378343563),(1357,846849518089030855946956030024),(1358,1085494518957400233),(1359,544999333566283856),(1361,126455716831366),(1362,495446542451744830),(1363,11806479223652350386231),(1364,8191336267808910180550),(1365,495431696830038041),(1366,37783396492997435882717244),(1367,999917878962176135),(1368,999913480378728583),(1370,69521425955105635693084872),(1371,69521425946094587946287304),(1372,68727060570171),(1373,1085497266461343889),(1374,1035929081647349928),(1375,623996741244356006788859543614),(1376,69291080484382313807314077835892064282),(1377,4722861912916737998886),(1378,1121523315976634537),(1379,74962256289203563610619969),(1380,1121523315976364201),(1381,9224493566767821938869),(1382,8560329705974331457736),(1384,1121530463808970968),(1385,1135026966689980494),(1386,1139547611231781084),(1387,623997044361407791257462669479),(1388,9664208945),(1389,9224493566766748197045),(1390,106394622638973023098503260),(1391,9799082127),(1392,8191340772507713495179),(1393,132506990280809),(1394,1040450275608510671),(1396,864774699459747904),(1397,1441214007528054809),(1399,9335178534809303949469),(1400,1126003273486450845),(1401,38689869474234035106930714),(1402,9187573055923462799573),(1403,68460353465172287774693975991874232382),(1404,1121530462130765977),(1405,12618036865563303231567),(1406,871585959134110393705593700480),(1407,109413756493959),(1408,596758433233301074223645048888),(1409,4722911478903535697982),(1410,9187564045975429071030),(1411,1094478076094898330),(1412,981886983818403975),(1413,133603012305043),(1414,75264635322574957228515506),(1415,886434589406704404525478527055),(1416,100615380738099),(1418,111228776039627134501453872),(1420,103916399558813),(1421,4722861914566945112120),(1422,76171514204273961841918163),(1424,129666444702583427904978966),(1425,1085495068377948360),(1426,127007553347719),(1427,1540278906819895321),(1428,132504104632497),(1429,9335174030110903435433),(1430,75264524642109967228846280),(1431,856721610538433558381347954714),(1432,1080977173152145472),(1434,7627077366491404415415201427030088),(1435,118761685926041),(1436,132503232192657),(1437,73148203422957272563351750),(1438,1085494518957547718),(1439,1085494518957662409),(1440,1666456664482406450),(1441,132506990485703),(1442,1080966170586767418),(1443,1085495067505336465),(1444,1139544311555875029),(1445,8191327264457341984921),(1446,1135039612752437449),(1447,9335174031208602861721),(1448,116008611299462),(1449,72540862415692208638771260),(1450,1139540462862303419),(1452,9187446934790850674869),(1453,132506989699153),(1454,968375087236817043),(1455,75566792792319196128297106),(1458,4722861914566945079344),(1459,619043167846122103570580537546),(1460,101167351947411),(1461,9187564034978970435768),(1463,9187523502031762817175),(1464,616566986052618781477324857513),(1465,8929224050653896777929),(1466,999917878961135639),(1467,50180588158495484353459000928144556074),(1469,1139543210836074669),(1470,15054128501592962039887),(1471,9335174030110903435477),(1472,1044962122311057576),(1473,9335178535360469369037),(1474,8929061901822569136274),(1475,1089998115900416135),(1476,1121528812594897041),(1477,1040450275608486038),(1478,7600923335263932358715),(1479,136903762043084),(1480,1121523315976560841),(1481,8560329705974532849870),(1482,136903761952921),(1483,1020135437826175645975858102297),(1484,9298280541962477576307),(1485,8043645190834743615543),(1486,1540340479873966102),(1487,1441220604597854256),(1488,1139547610493149365),(1489,9335178535359059812533),(1490,842273746773524627),(1491,13208918155969268596774),(1492,1121529912375042229),(1493,9335178533709792256157),(1494,136901614297260),(1495,846779546229489707),(1496,1085494517749383337),(1497,11806479223652350410805),(1498,111225898279995991998988353),(1499,7583834172),(1500,136904768463029),(1501,76473782304935897252315304),(1502,1085495067303846033),(1503,12618090910408166268998),(1504,4612104892779514535976),(1505,702645112874147868),(1506,1121530463808782505),(1507,9335178535360469106861),(1508,9224358438986180673678),(1509,1121529913448865973),(1510,8966153565948462940307),(1511,1044962122311327951),(1512,7084369463005371957271),(1513,9335174029561080512725),(1514,1860035030454779926),(1515,1121528814004134022),(1516,1139547611365736648),(1517,846816881224440323224990384150),(1519,113262650335260),(1520,1121496924475957398),(1521,9187568539678377894089),(1522,75566792796825545541599402),(1523,128102769434758),(1525,4722861927212469698577),(1526,1499200),(1527,9335178538109181067445),(1529,9224493566767822184658),(1530,76473745663672971553325268),(1531,9187564043225576104141),(1532,9298280541962209190092),(1533,113811735658631),(1534,138553096110173),(1535,1135039612819472587),(1538,114363102445710),(1539,114363102445713),(1540,224306345467980),(1544,1089990971155439762),(1546,9150666051479267909830),(1548,4722875446807511941168),(1550,38689684907728950354493462),(1551,15089999668772650590265),(1552,38689426653311919024750614),(1553,12618090910408166268950),(1554,9261233907786281304210),(1555,999918978607997129),(1556,309521584070535900716010537016),(1557,16980361403),(1558,1139547609419407541),(1561,1117019163639873575),(1562,1121528813870399686),(1563,1121523315305357481),(1564,9187582063123053093072),(1565,4722830402015145353275),(1567,213310893596689),(1568,213309618290737),(1569,11806492703664504217625),(1570,222105711312945),(1571,1126033512673779925),(1572,981904030141407378),(1574,1859699),(1575,569519521387309359251695526038),(1576,13651113095330338922551),(1577,8486299481413545082936),(1578,15975375797879564484622),(1579,120410952851598),(1580,120409141239978),(1582,98416425255046),(1583,132505983983792),(1584,130304208887976),(1587,1040455772025569414),(1588,11806492703664504176669),(1591,1040450824424702118),(1592,1040455773166624934),(1593,75264635363109004216041653),(1594,8523413693780991590534),(1595,1581072),(1596,193521630543951),(1597,16980533470),(1598,76473782561660320150421660),(1599,111829918476942290041921591),(1600,72543740526655808182812814),(1601,1035947225669755014),(1602,684626314170916880),(1603,927847086018789391),(1604,41542878105474917272991737765595430934),(1605,1121528814205796553),(1606,968376736503939206),(1608,1044962121573064870),(1610,12886392895),(1611,193521630511183),(1614,120409074057386),(1621,999901931882307726),(1622,118211594363033),(1630,995415378779332754),(1635,138548934844507),(1638,1117012018761105560),(1639,1116978479696125980),(1640,1117012564556595289),(1645,5071218968503064195191080536711318),(1646,981886983817895994),(1649,12885418039),(1651,75264155684704447117074579),(1652,1572927),(1653,544751652661578232786224021644),(1655,118210855911559),(1657,67102983740807103183405190),(1659,98967926169768),(1668,9335178530960275210428),(1669,9187577558973266985127),(1670,13577380161131920359472),(1671,370242004494155684002153376734995344924686),(1677,1121528814205984944),(1678,85766269542459),(1680,9335178533710866120880),(1683,9187460452737296728210),(1685,5091454329735835829346296296702086),(1687,9335151509361906786461),(1691,136349643120727),(1692,136353804386393),(1693,963883580156223566),(1694,10201276503),(1695,14362542169),(1696,1139516821281865896),(1699,131957301805227),(1702,1044952773643403353),(1703,1080977172481056822),(1705,65592121861922765657014416),(1706,119311374590104),(1707,1121528814205788361),(1708,1441187619047702584),(1714,1067468024477974672),(1716,1135020365459718225),(1717,927827294809628700),(1721,606663767453115159190724329614),(1722,73148498426729669506531496),(1725,136903225057464),(1732,1990875),(1737,999899732926161038),(1738,134702188298408),(1742,1135012665455501376),(1744,74962440810696296556298390),(1746,1094478076094898346),(1754,842273747646120104),(1755,1135041812513841332),(1766,6899911046515666509959),(1767,34155253821948813988233265),(1768,1139544861982556347),(1771,1121524415823511724),(1778,16779010263),(1780,9298280542513306992820),(1786,3283912300072813297704),(1788,1035941176207327271),(1795,131954281414705),(1796,1687663),(1797,1080969476101775532),(1801,222659493994568),(1803,224308761436232),(1804,6863017558368784269427),(1807,1121530463808970936),(1808,16779010255),(1813,136904835883177),(1816,1139547611231649980),(1817,13023919262985399754778),(1823,459421591307386920),(1824,9335174032310597722319),(1828,4612104892779514462257),(1833,103916131229862),(1837,14966014030),(1838,76170370280889382871760958),(1839,9150404801458388541468),(1840,16643727447),(1841,1135043460169924701),(1843,12550627356),(1845,122607761047606),(1846,13651113095329869389874),(1849,102816619585650),(1854,122606016217116),(1855,1121528813870096557),(1858,15436726383),(1861,136343804387383),(1866,9187577548526832779416),(1868,1121528812326428817),(1869,1121528812259319953),(1870,83567246254135),(1874,139104933027954),(1876,13872496536164938293303),(1878,76473782548146221928120477),(1880,8560329705972183736487),(1885,1135024764043100249),(1887,16913219677),(1890,1117012018358452376),(1892,1826902),(1894,106111194562672),(1904,1085497266461581488),(1909,1139543209829400749),(1910,626473226929705878099173245080),(1919,1089998117846769830),(1925,74961592138866218084008086),(1932,1080994214576455824),(1937,126457193234599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223209ac6b50269 0x2a4c44641418cd6 0xe5400c80348293 0x54a00cc4930212) (w 0x5a20a5c539127e 0x125210bc93105ba 0x2f2c2a842c98bfe 0xb7602c858512e2)) (q (w 0x5c40b681631dd5 0x16520b1c06300b2 0x31ec446432b8cce 0xf1e758856a872b) (w 0x2232214c9131119 0x3c3fd4493979a 0x14462a88b2c89b7 0x23a21a0c1350681))) (q (q (w 0x16e41e24525826a 0x143408f43c5826a 0x37e208fc3ad0a66 0x217a295ca4700d6) (w 0x3243f945418fc6 0x197a22ac00f08aa 0x28444fe4551974e 0x15ee09a84b514a6)) (q (w 0x91a223c4471119 0x19a444642478bca 0x8de11b888c8b2b 0x22322fec6271119) (w 0x179431b45ff8c1a 0x188e2f286388c1b 0x2232300c6011119 0x17ec44645f58bea)))) (q (q (q (w 0xd1e09a83468bf7 0x151a122c5e50489 0x4d42a14547826a 0x189e331888c8a87) (w 0x192a314c6291119 0x4d4326462b826a 0x18e609a86468c6f 0x2232323c1350c91)) (q (w 0x1104446443d887a 0x1116222888c8883 0x115a229c5e508a5 0x113444644578bca) (w 0x174609a85d0889b 0x19f2324c1350cf1 0x4d42e7464b826a 0x151609a85448b9f))) (q (q (w 0x19ba326c1350cf5 0x189444646638bca 0x906120888c8c4b 0x283a2e9c1350ba5) (w 0x4d44f346698bca 0x19be2f28a4a8cd7 0x29e233cc13513f9 0x2b54446467b826a)) (q (w 0x1a6654a888c8cfb 0x223234dc13514fd 0x179459d46ab95b6 0x1ad657a888c8d63) (w 0x1b42360cb491119 0x4d446246d1826a 0x1c7e09a8b348dff 0x1f1a372c1350dc9))))) (q (q (q (q (w 0x4d45404749826a 0x1a8609a86a08e9f 0x2e1a3a8cb0b1119 0x22fc44647558bca) (w 0x1d9e2f28b668ebb 0x22323b5c5e516e5 0x4d43e547859752 0x1f262f28a608f8f)) (q (w 0x26fa04ac1350129 0x179450447cb826a 0x1fd6623888c8fc7 0x310a3ffc5e517c5) (w 0x7ac4464817826a 0x25e09a809683d7 0x1eba121c2431119 0x17945c247af8bca))) (q (q (w 0x221609a88c890f7 0x27ca449c13518d1 0x336c44648998bca 0x22fe09a8d0c917b) (w 0x2232460c5e515ad 0x7bc44648c59b12 0x1b3609a86cc83df 0x2232354c5e50d51)) (q (w 0x17946b948c99b4a 0x18d62f28634919b 0x1182391c5e50e45 0xab444644618bca) (w 0x926124888c855b 0x22323e2c1350f89 0x4d43e048cf91aa 0x2356718888c8f83)))) (q (q (q (w 0x223246bcacb1119 0x59a474c1351582 0x4d45614167826a 0x159e09a856691d7) (w 0x15b2361c1350d85 0x4d43bb456d826a 0x149e09a85268eef 0x2bca479c13515b9)) (q (w 0x17946ba4903826a 0x244e2f28da0921b 0x772378c5e50de1 0x4d457e41dd826a) (w 0x164e2c9888c922f 0x1be2491c13513ad 0x179407c46f98bca 0x1a2609a868881f3))) (q (q (w 0x22320a3c5e5028d 0x4d405e40cf819e 0x12a62f284a8817b 0x22b22e2c5e50b89) (w 0x179409c48ad8bca 0x1ec609a87b08273 0xa92069c13501a5 0x179447e42a58bca)) (q (w 0xa1e2f2828691fb 0x22322e3c5c71119 0x4d44e4416982d2 0x24b609a89fe9257) (w 0x2232498c9cb1119 0x10bc446405180a2 0x24fe09a8a6a885f 0x2c724afc5e51449)))))) (q (q (q (q (q (w 0x1794477497b8bca 0x261e09a8a5891df 0x2f923dfc5e50f7d 0x17944e1498d8bca) (w 0x267e09a8b64933b 0x113a15ec1350579 0x2fd4446444f8bca 0x1eee3dd888c9347)) (q (w 0x22324c4c9891119 0x179450f49b1949a 0x26fe2f28db6937b 0x1fba4e1cb4f1119) (w 0x1e9a3f7c1350bca 0x4d450c47a7826a 0x272609a8c20938f 0x22324e5cb071119))) (q (q (w 0x4d461d426984d2 0x182609a860893af 0x30724efc1351911 0x4d41ce49e7826a) (w 0x27be09a8a32873b 0x2232112c2251119 0xac444640f581ea 0x27ce2f28de88563)) (q (w 0x1bb20ffc5e503fd 0x74444646ed826a 0x27d62f28b5e83a3 0x22324fec5e51821) (w 0x4d404345598ab2 0x27fe09a8a84810f 0x2492504c5e51dfd 0xaec4464925826a)))) (q (q (q (w 0x28365f9888c8577 0x22324eec5e513b9 0x4d438e4a0f950e 0x2846577888c8e3b) (w 0x2c6a50cc13516a5 0x4d45294a1b826a 0x289651e888c943f 0x1842513c13516f9)) (q (w 0x108c4464611826a 0x28a609a8b148847 0x24021c6c1350719 0x4d419d4901826a) (w 0xfce1f9888c8677 0x314a246c48d1119 0x14544464a33826a 0xa9e09a82a68a2b))) (q (q (w 0x121a11fc135047d 0x112c44644878bca 0xd9e09a83668897 0x67a02dc13500b5) (w 0x4d407b419f826a 0xb7e09a82de81ef 0xdb2014c1350051 0x4d40bc436d826a)) (q (w 0x28ee09a8c1882f3 0x223223ac4751119 0x29a4446478d8f1a 0x292e09a8bb4947b) (w 0x1362142c1350509 0xe3c44644d9826a 0x182e305888c871f 0xe12526c13517d5))))) (q (q (q (q (w 0x4d41b04385826a 0x243e09a890e86c3 0xd0a0d1c1350345 0x4d45814343826a) (w 0x19ce09a867294a7 0xd4229fc1350a7d 0x4d402243518bca 0xace09a82b2808b)) (q (w 0x223209ac1350475 0x17941954217842e 0xcae2f285108477 0x1f5a288c89f03e5) (w 0x71447145e59382 0x1ce43c4816b0b06 0x292c45f83c10716 0xf0610189b3126a))) (q (q (w 0x16ba194c6830651 0x77c33f862306b2 0x196c35281730652 0x8f411a805908f6) (w 0x24340de827d0482 0x584047808d001e 0x14084819d006a 0x90405280a1000e)) (q (w 0xd611e827d046a 0x26b406f84c10591 0x23635182c112a2 0x91c01a80a1073d) (w 0xd61608c2d0cbe 0x2132047c5390931 0x1c944804161925a 0xa644a0419d8da2)))) (q (q (q (w 0x25ac2c28e84837b 0x8d614b8a1a83bf 0x267a164c7831075 0x169c31943298392) (w 0x21f21cfc6910d1e 0x113c55a4583894a 0x1a8c3b6849d089f 0x1a9a2d7c8771d0a)) (q (w 0x16bc448462389f6 0x1a431145af80d2 0x19b443b86671122 0x113e351844e8c47) (w 0xd641aa866d0b5d 0x16be0e986670b6a 0x1ef4447861315f1 0x127469f8ebf094a))) (q (q (w 0x21dc2d7886b0f8e 0x199c33680691122 0x167442e8e8503a6 0x16be0e981b71102) (w 0x74c319c667036d 0x25c4311888e8cff 0x32341bd4623989a 0x128431c4683989a)) (q (w 0x23ac30a88b3188a 0x2b3444785730e92 0x5d4646886b165a 0x2134630824b0d06) (w 0x38243118059153a 0x1a44488355076a 0x19fc33185b50b62 0x6b42ce8003009a))))))) (q (q (q (q (q (q (w 0x92e2d78c4d03a6 0x6e2059c0b30289 0x6da125c1d30496 0x92e0e9824b0cda) (w 0x92c0a081d3036d 0x8942a782ba836f 0x105431d81b8844b 0x6dc0e986a30b6a)) (q (w 0xaee47d887c8497 0x13f40ee80950a89 0x25642088531032 0x1294304894d177d) (w 0x18cc12544a189fa 0x18ec0dd424b83a6 0x351c2d883cf0cce 0x1a8c0e981b70496))) (q (q (w 0x6ee15e884c836f 0x173a0e9c66510ed 0x1aba107c5d1041e 0x55c408424b82de) (w 0x10362068dce879f 0x2aac442881709ee 0x16be372872f154a 0x19e22d8c4f50cf1)) (q (w 0x16bc402462399ba 0x16be27e88e70fd6 0x3f2319c1591025 0x14943b489190a52) (w 0x14a616e8b2881fb 0x17da33fc3551d89 0x11943b346838a0e 0x250c3a444e989d2)))) (q (q (q (w 0x30e434946a79846 0x20ac49388048d5f 0x1ef63b785468ecf 0x22362b9858512c9) (w 0x141245fc2f50689 0x1f9c60483450ada 0x1c94252881910a6 0x223a282c6d10cf2)) (q (w 0x281c108884d1416 0x18a430986271a42 0x18a60348ea513c6 0x2a7c3ca84050bc9) (w 0x176c2b984a5116e 0x1f5c1478284925b 0x84c67b81d70cbe 0x1b341fe84050bc6))) (q (q (w 0x1cbc2c7816d02e2 0x1ac36141d78dca 0xa3c2b3428583ee 0x199429a86a49283) (w 0x1886333862092a3 0xe5c35488e50d25 0x16a469783270736 0x18d21cdc1710cd2)) (q (w 0x221231ac171063a 0xff450388e59c12 0x18c671849d0d5e 0x1abe2d486930c5a) (w 0x1dae351876b089d 0x1dac4358a2d06d9 0x4123b5c3d71d0a 0x31fc41d496582da))))) (q (q (q (q (w 0x113c2b9886b161e 0x322c2ed87810f3e 0x2594742876b0e92 0x3134357889b07ae) (w 0x1a4c5d586130c5a 0x18c671826d0c42 0x254419385a9123e 0x18c2d481d68d5f)) (q (w 0x76474285171136 0x1abc27a806319c6 0x1b320ebc89b07ae 0x226c1eb84f51d0a) (w 0x26b662689648ed7 0x9b40eb83fd0ed6 0x338c19385a9123e 0x19e20ebc6af00c6))) (q (q (w 0x76428b8d571d0a 0x13d40eb849d1146 0x16a40318ce30d5e 0x2cf21cdc39b03af) (w 0x16a462685171686 0x19ec59b89fa8a2f 0x2b941168e0919c6 0x1abe24a883b017e)) (q (w 0xcd41fe88350de5 0x18e219ac83114e6 0x2464252843916b6 0x31fc3cd87a90f42) (w 0x338c31a826d066a 0x1a4c0eb861302c6 0x11e42d483270a2e 0x21aa19ac95110ee)))) (q (q (q (w 0x1a8c31a83350d5e 0x11a41cd86a902c6 0x1a4c0eb81710c1a 0x223c2d483270a2e) (w 0x10b40ce433583ae 0x338c19a89a703ee 0x6760eb826d02c6 0x3c0b48369042d)) (q (w 0xff424e87f110d6 0x1b3433c857b0c12 0x1b443b785151d5a 0x674313869109ea) (w 0x338c4a883270b52 0x151210bc1d7085a 0x15cc2f1833587fa 0x85c14c86471466))) (q (q (w 0x1d2436888b30ede 0x1a34309869109ea 0x16a4193819d0c4e 0x75c447842d19c6) (w 0x281c70486cc83af 0x3ab46718a2107fa 0x1a4427a851503ae 0x16a4193819d0c4e)) (q (w 0x574168416382c6 0x5c413680631dd6 0x1c943d3416d82da 0x1ecc31b888e833b) (w 0x85e671850483af 0x1b3452988a11031 0x20cc17d8a1a85a3 0x266a193c8451016)))))) (q (q (q (q (q (w 0x20ec08987a705f6 0x27ac43b8813109a 0x199c0b6816312a2 0x10b4481439b8c4e) (w 0x213441d811305f6 0x58c4a888771026 0xe6c4b2866702da 0xe6e1368627189a)) (q (w 0x21743278d571645 0x1f82282c5a91136 0x16a46908b89050a 0x374431685050736) (w 0x16a441d831d16aa 0xbd450d8830850b 0x16a4354863514e6 0x141414288808a0b))) (q (q (w 0xe6c0b68ce304da 0xa6422d4285885a 0x1c943d38291052a 0x285c38d87170f3e) (w 0x1524408884b05f6 0x58c0df86710b7e 0xa14116895102da 0x285c08988768a0b)) (q (w 0x338c37286cf05f6 0x25440b682850a0a 0x58c409816d109a 0x184c5a08964850b) (w 0x14162d4868d0d52 0x145667184f50d99 0xa6428bc5cd1091 0x145452e86130c8e)))) (q (q (q (w 0x17741fe8573111e 0x39fc0ea8b7b142e 0x9b4116850505ea 0xa141cd81630b52) (w 0x1e7c45986e50d9e 0x5b467189510e92 0x1a2c27a85448a0b 0x22cc48c86470c26)) (q (w 0x20c46ac87290e5a 0x17742b9884114e6 0x1cb448c85448a2b 0x15140898e328a93) (w 0x338c6ac88491012 0x44c43e45cd8a92 0x285c28b8e5f0532 0x17342a2877b0d9e))) (q (q (w 0xff428a84f504da 0x1aa417a81d516f6 0x25440b189ad0c6a 0x5b4671839b050a) (w 0x35622e6c26d0b52 0x21142f1c647116a 0x1412306c79510c6 0x2dec1fe85150b82)) (q (w 0x18d435482f503aa 0x26b42d4816d19c6 0x18b61cd826d050a 0x1c6c43e85c91091) (w 0xaea2e4ca171242 0x1e6c16c8e6d03d2 0x271c39287070e2e 0x2aec43585c90a2e))))) (q (q (q (q (w 0x184c316860d0de2 0x14142e687c914ba 0xff42b98515045a 0xbd40ea8b7b0bba) (w 0xa144d686a90c6a 0x58c4a885a904da 0x7a61cd816d19c6 0x1b32142c2990bc5)) (q (w 0x317c1fe889b0b7a 0x16a450784f50bbe 0x223c142884c8577 0x17742b9816d19c6) (w 0x2dec48f45058b52 0x153c30545158b52 0x283c75285151146 0x16a413685051a36))) (q (q (w 0x141616a81e90736 0x84c314892d111d 0x123443584f502da 0x274448f83cd147e) (w 0x1a34239851b03d2 0x14140ea869112a2 0x9b40b1839b0b52 0x75457182848a0b)) (q (w 0x16a431086911082 0x14561cd816d19c6 0x176c2b98285111d 0x3744239851b079a) (w 0x25442d4883b063a 0x14540b68ce302c6 0xa160b6884d0a0a 0xc740ea82bb1071)))) (q (q (q (w 0xa1448f85159cfe 0x5b467185a90a0a 0xff42a4428583d2 0x145453985df1ab2) (w 0x75418e85a91062 0xae47548516863b 0x1dcc44786cf1166 0x13d418e85450ef6)) (q (w 0x89c1fe816d19c6 0x17742b984670bfe 0x146c4d3848d10d6 0x7540b185df079a) (w 0x25442d48699178e 0xe6c0f482850c26 0x1dbc2a2450584da 0x21d45bd842f07fa))) (q (q (w 0x141473f82bb1022 0x2f1c27a81d5063a 0x9b414286130d32 0x338c0b189510b52) (w 0xa160f4839b02da 0xbd448f816d13d5 0xaee0f485a9050a 0x13d424688b910d5)) (q (w 0x5a410b886a863b 0xaec18e842d099a 0xf342ef81f70426 0x11cc4e8851b076a) (w 0x1a3448f84f50c26 0x7a414282f50d22 0x25440b1816d0736 0x3b820b1c1bf0b52)))))))) (q (q (q (q (q (q (q (w 0xe4463741698b4e 0x171c05288ce82db 0x6fe2ca82430dd2 0x14220f4c7890e3d) (w 0x10c454d42178856 0x384c39081e88487 0x1cc412141e9905a 0x194c33442858dbe)) (q (w 0x16e404b88588577 0x16e469d4135826a 0x21ac36681350436 0x14e402c8553026b) (w 0x14d40ac8bfd02ba 0x1a429d815f1446 0xc84776431d85ba 0x1a8c161831d0c5e))) (q (q (w 0x375a161c15d0a72 0xc7674a865914ba 0xc8627a83370269 0x154c18e83490d1e) (w 0xd2603180ab00b2 0x19441638c4d1701 0xd3a1c8c34900b2 0x1a421a7c6871e32)) (q (w 0xd3e351834f1a82 0x1fbc2a587a118a1 0x12744148b930566 0x1644358c370b1a) (w 0xc841a742b39446 0xd2430983910566 0x154c16180631446 0x57c02c853b0d46)))) (q (q (q (w 0x2ac0ac853502ba 0x382438e42b38a72 0x14ec0558059066e 0x34e40ac853502be) (w 0xace0ae85390566 0x21c26c83df0941 0x20b440280690fda 0x14ec73588231042)) (q (w 0x14d45fe853910d6 0x2ff451181348643 0xcde5cc832a826b 0x14d429c80590269) (w 0xe5c6b241358a76 0x76419b82110bba 0x118409a81730b0a 0x14ec29c85530586))) (q (q (w 0x1a40ae815f02b2 0xa443141358566 0x21643f988650fb2 0xc8438e85c10b76) (w 0xacc03481351a72 0x154c0ac815f02ba 0x164435853b0a6a 0xa7c53a40298a72)) (q (w 0x324353887f10fa 0x29d413889fe826b 0x170421886a70c2a 0x1fb43fb88031002) (w 0x257c30842118fe6 0x4d42e0885910c6 0x175209ac2111052 0x8462c28a8d189a))))) (q (q (q (q (w 0x2052138c2f908b5 0x10e20eec83d03ba 0x1e941ad42b3929a 0x2cac33742c3898e) (w 0x161454686b70eb6 0x592190c86b1a72 0x353219bc00f0052 0xe944cf8573051e)) (q (w 0x16e43688793041a 0x34ec6428ce90693 0x2fb469c82110436 0xe461008338869f) (w 0x5ca1cbc2ab0d11 0x13d448b8bb11756 0x19e43b783fd1446 0x1a8c70486d1110a))) (q (q (w 0x1ac15e439b99d2 0x288c4b58884874b 0xc942c3839e87bf 0xff427a89170bc2) (w 0x1b4444286790ede 0xf7c108839b1c12 0x3b241a786a319d2 0x3c29a853b0a72)) (q (w 0x1fc2108c3370052 0x3214253821b0692 0xc8643583211a76 0x1f3c3f384ab0fad) (w 0x101427a84b7151a 0x221433c83fd1446 0x1d5c2b343258b82 0x1f6422a82971846)))) (q (q (q (w 0x216442287f31042 0x21ac64a8321064a 0x14ec29c86a30422 0x846014800f0a6a) (w 0x26bc546875b0585 0xb0c67483de8587 0x844265849d0052 0x84629d800f0a72)) (q (w 0x102c27b873f0485 0x19e43af8405081e 0xaf2121c1ab110a 0x2fc3ec8bbf07ba) (w 0x221435382430ebe 0x154c70481ab0dca 0x3dc3ee42c397da 0x2fb41618e5b0fee))) (q (q (w 0x1fdc2e08aaa81ef 0xb0e4128e5b1092 0x1d7c3e78b270fa5 0x10c470481ab0486) (w 0x3de2a980f70586 0x684344802b0cad 0x11ec2c285c1051e 0x127469c8d3b190a)) (q (w 0x14e41118ec901ee 0xa400785350a76 0xa4674821103ee 0x3de515867a8057) (w 0x2e6c0d0c431164d 0x6860d088488423 0x1cbc3538aeb0435 0x20a44b580c90dca)))))) (q (q (q (q (q (w 0x179c43c422390d6 0x1fec0d082231cb6 0x6ac3af89191052 0x3c29a853b12d6) (w 0xa464a853910d6 0x7dc2db88848343 0x396c16185c1094e 0x129c353422390d6)) (q (w 0x3241118e0910d6 0x14ec26d8c9510d6 0xa429c800f0a6a 0x12aa0d0c8290342) (w 0x17ac59342238b62 0x19ec3af88b30af2 0x34e40d587490d4e 0x21ac4148e090192))) (q (q (w 0x68426d8991192a 0xa429a853b0a72 0x88c43141a1801e 0x313454e81728447) (w 0x7dc3548421073e 0x16c450d899f05ea 0x16c42558a828487 0xaf2121ce090486)) (q (w 0xd7c1ee8739188a 0x221429f84f7017e 0x21f43538bbf154a 0x88c12182ab0542) (w 0x6ac372875f1232 0x2212121cd391c12 0x1b4402d8af707fa 0x1d2445982ab06fa)))) (q (q (q (w 0xa847318aa48543 0x2b4c15588b68543 0xa842e0886312be 0x90e4358d390486) (w 0x4bc309831d112d 0x1cc41138a9b13fe 0xe0c05f89550512 0x2efc61184f909ee)) (q (w 0x129c33c88850eda 0x2712150c4310aa6 0x129c44283fd03b2 0xc2a161ce5b0b82) (w 0x1d7c15043218426 0x5c4190896b0356 0x3c01582430586 0x6845f686a30a72))) (q (q (w 0x3b2429a853b0052 0x19e40ab88e68543 0xb0e02d84a712d6 0x3b2416184210655) (w 0x14e4007802b0486 0xa40d08bed0d46 0xa8414785350a76 0xc9410982c2864b)) (q (w 0x6845f682a1051e 0x3b2429a853b0056 0x66405d86f88543 0x10d20ccc21f1c16) (w 0x161410c8173029e 0x6845f682430332 0x14ec014800f0056 0xa8435185350a72))))) (q (q (q (q (w 0x6665d6830a829f 0xb0e44286a71389 0x3bb40ab8bfd0cf1 0x2fc14486971b2a) (w 0x2b240b984a70586 0x3b240a7819912d6 0x2fb412182a1175a 0x14d4014800f0056)) (q (w 0x14e429d81a10d46 0x33a400787fb189a 0xa646ac40298052 0x53e3368e208057) (w 0x66630a85730c8d 0x6864128b9b04f1 0x90e41789731005 0xa86596896d1731))) (q (q (w 0xb0e015891b0c11 0x1b320e2c1c50365 0x13d463c4325881a 0x3b607688ac8657) (w 0x174219bc2c11221 0x115a106c411041a 0xb921a4c149050e 0xb9629b860f0836)) (q (w 0xd3e039841707e9 0xdf650483a308e9 0x31341d1844106b5 0x15c4299817f0696) (w 0x2614292439b8036 0x6e40b882448747 0xfd64fa89e107bf 0x1202205c70d1139)))) (q (q (q (w 0xace44784a50566 0x1ec2206cbb71099 0x12dc2a2441b894a 0x10ae503817e8843) (w 0x114c1d685951791 0x24644f7442f88a2 0x77443c44558e5a 0x115442686ad0436)) (q (w 0x21f20eec98f07fa 0x7743c68a53012a 0xff403486db084e 0x119405380eb0692) (w 0x16429d815708ce 0x105c22089b501b2 0x23440e986ec812b 0x26d404a845709a2))) (q (q (w 0x29c07583fd00d2 0x3640ab841708ce 0x7764a287bc812b 0x26dc2288129085d) (w 0x1ec07580a7012a 0x253423f409593e2 0x22fc03b44178a8e 0x2ff40ab81451c0e)) (q (w 0x2514397876f0a86 0x1a469f847f0ec2 0x32f4024846b072a 0xfdc1ae845708a2) (w 0x2fc1fc86811532 0x1b6c06c8059084e 0x29c075853b00f6 0x8fa03bc9f1012a))))))) (q (q (q (q (q (q (w 0x11a469c80d515a2 0xff4503854708ca 0x20402c83d700d2 0x180c29e8330812b) (w 0x27bc75d89a11a72 0xd741ca835708fe 0x1a041fc845708a2 0x1cb44a28919012a)) (q (w 0xd2403d84270e4a 0x11ac67540d58a76 0xfdc2288cbd0092 0x1ec29d86811532) (w 0x251469f8480885f 0xbd421780950ede 0x20410080d5068a 0xd2402c842700d2))) (q (q (w 0x2f543b740818a76 0xff420e8c850a8e 0x55c25b4095884e 0x1dbc2a180d597fa) (w 0x2b4469b847f128a 0xe541ab84691342 0x1eac22b845106ba 0x2fc04a868107f2)) (q (w 0x36429d80a7084e 0x1ec03b86db01d6 0x2fc040409593e2 0x27c403b86db01b2) (w 0x1de04a80a701d6 0x21241ca8d9d09b1 0x109c1d083ad08ae 0xd7420b408180b2)))) (q (q (q (w 0x2041fb83fb07fa 0x1ec03b87f1094e 0x29c21380bf13e2 0x3ac06c80590a76) (w 0x119444d40778db6 0x20629d83d70856 0x77204ac077083d 0x34e40bf848107fa)) (q (w 0x109c05f886b01de 0xd2603b853b014e 0x334427e8145199d 0x35642a3854505ea) (w 0x1b4220bc7250ede 0x14c0248417085a 0x11ac233843b0766 0x1a41fe8a07082a))) (q (q (w 0x29c626809511b2 0xd2424780e90a76 0x10f41728008882f 0xd24074848f082e) (w 0x14ec46c4417814e 0x2ff421686cc885f 0x14c0248263028a 0x2b4453683b3059a)) (q (w 0x11a4233843b16d6 0xff4503841508d6 0x122c247889b085e 0x29c1eb806901d2) (w 0x1a92024c41700ee 0x8c1a583b309c2 0x12407786fd00fa 0x12603b853b014e))))) (q (q (q (q (w 0xfd4216823f13bd 0x11ec27084e30882 0xd2c232841d0766 0x8c215817f0102) (w 0x21ac07786fd00fa 0x14ec05380bf00d2 0x6a4004408180ee 0x3a4245848f0cb6)) (q (w 0x12414789910102 0x1264268077014e 0x26c2040c0e916a1 0x21520bfc0a703fe) (w 0x264453d817f0486 0x2fc13c81a1051e 0x2bac42541a1884e 0x6840bd8a650ff2))) (q (q (w 0x26440bf882e8343 0x20ac02d8a7b051e 0x109c0d0881f104a 0x1b4439287490d92) (w 0x1dc034854f1152 0x1c9432e816082ff 0x61470386d10336 0x10f423a86e7136a)) (q (w 0xdf463a8c4d0bf6 0x14ec034817f0c62 0x1ec24580e900ee 0x2041d683ab0102) (w 0xeca040c0490742 0x8429d834b0736 0x3bc37e802300fa 0x58604080a700ee)))) (q (q (q (w 0x22a44358d3d13bd 0x58429d80bf00d2 0xecc27184e10092 0x12603b80810dfa) (w 0x5861ac83a908a1 0x12605380810092 0x226c568842d0dd9 0x1a41fc83fd0692)) (q (w 0x3bc03e802307ae 0x20629d80a700ee 0x26d42928a511641 0x11a404089b7164a) (w 0x2fc034835708ca 0x1dc077886b084e 0x7745934081814e 0x20a43fd8221094e))) (q (q (w 0x204215886b1116 0x109c077815902be 0x12403b853b014e 0x5fe074897e8103) (w 0x209440284fd1305 0x1b320d0c82b0fa6 0xff45038c751152 0x14ec034814d07f2)) (q (w 0x2ff424780e900ee 0xf54313860102b2 0x14ec245848f0d62 0x536024808102fe) (w 0x2424331824505d1 0x24aa0d4c0630e8a 0x13f466741dd89a6 0x6a40ee888519a2)))))) (q (q (q (q (q (w 0x1da435283f907fa 0x10b43cc80690a4a 0x1540af8159012a 0xecc626807b00a6) (w 0x5341ac8469087a 0x14ec053842702fe 0x122c02483a100ee 0xb42024c081091e)) (q (w 0x14e5fe853d1386 0x14c269865b10f9 0x1d7c3b48481094a 0xe8421680690356) (w 0xff4366408190d6 0xd742408aa900a6 0x1a429283a30ebe 0x106a029c53b084e))) (q (q (w 0x21dc409888f09fa 0x20402989b50d6a 0x2fc0ae815501fe 0x1eac43583a1084e) (w 0x584228846908ae 0x25e4053804901b6 0x126053804901ae 0x14e05389d51792)) (q (w 0x14ec1fd801b18cd 0x8b44fb408180ee 0x20a4447883b1122 0x1d644da879d12f6) (w 0x2041ae84850746 0x313421380bf00d2 0x114c232807710d6 0x16543328049014e)))) (q (q (q (w 0x1dc20f80530cda 0x14e0298595189a 0xd74247848510d5 0x24da03bc427017e) (w 0x1dc00dc3fb0036 0x14c21685250ebe 0x12429d80a700d2 0x1de29d83fa80a7)) (q (w 0x252402981510092 0x14e05380530252 0x24159807b1149 0xe8c29d89b50d6a) (w 0x12421380bf00d2 0x115c435835d0f56 0x14c228835706fe 0x14e011848f014e))) (q (q (w 0x14c29d80a70035 0x153c28f401b8092 0x1b942958c548093 0x4d2029ce8511d6) (w 0x109c214408180d2 0x19ec3af82270902 0x25631380c90a4a 0x29e24e84f50f19)) (q (w 0x5c415a8dcd0175 0xeb41d58d26826b 0x5462448c82829b 0x346a0b0c273133d) (w 0x12fc2ef417f8a52 0x2e2a0d4c6311252 0x2e3c0eecae50036 0x17b211fcbf70443))))) (q (q (q (q (w 0x127433942438382 0xace06c895284e7 0x4d609a868502e5 0x1afa0a0cc4d0281) (w 0xd2631b862b0c32 0x54a1abc3ff0a89 0x17e4122437d80ea 0xeae074802c8737)) (q (w 0xfd627a8d390cf1 0x3c2a1fcc4b50cf1 0xd6a20bc49508da 0x196c2c78c49088a) (w 0x17f41318bb904d2 0x9a631284c884c7 0x1db433c8775112d 0x106e368876f0a8e))) (q (q (w 0x2ff429d8a230d99 0x1a437d89b502be 0x1044642441f82b2 0x1dbc20d89ef0436) (w 0x3a54527441b8da2 0x107c5128ea51aaa 0x14e435182c70df6 0x38ac12442c7801e)) (q (w 0x3254472441f8b26 0x1e1c5e283fd07d6 0x15bc0b684c908da 0x28946aa849d058e) (w 0x69c15f86a31d4a 0x14e4007841f0336 0x1a8c3fa89a282db 0x5b42a741a78a72)))) (q (q (q (w 0x20aa0b6ca25034e 0x3de674805b01ee 0x1b440d3c53b1c11 0x3afc2a142c780d2) (w 0x5b424e82c70ede 0xfae034876c858f 0x224220fc9150c91 0x26d433c442b82da)) (q (w 0x13ec29c886b094e 0x167420f442f8ff6 0x12ec1fe8b7113de 0x189430984fb085e) (w 0x1a429c886b14da 0x10ac007816d058e 0x55c679416d90ee 0x38408a8007000a))) (q (q (w 0x7e412786c6858f 0x5e433d8a1b054e 0x27120bcc2971556 0x107e33c888509fa) (w 0x1c943568a771435 0x16a215cce90da2 0xf02217c85f0f2a 0x2a0c2018c7908ba)) (q (w 0x94c41486e3052a 0x149448c86a100b6 0xcf421788a90856 0x1bc03686ba8783) (w 0x199c08c899480df 0x20f417a82eb05d2 0x1bc0fa81ad05ae 0x89c04c824f1882))))))))) (q (q (q (q (q (q (q (q (w 0x29dc13c82750666 0xf044158a65112a 0x24d43a486c9085e 0x22a419e842b0d42) (w 0x93e226800880df 0x3a94507854f0561 0xcf60aa85268563 0x14e443584a709b5)) (q (w 0x23a41838e668783 0x1dc427d86a30216 0x272c52082ac88a3 0xbd417e86131076) (w 0x1dbc3b2864b0c92 0x382222ac771129e 0x193430982ad0036 0x11444e581d105ea))) (q (q (w 0x2fb43b8894f1ce6 0x79404e41d189f6 0xe4c5cf81930396 0x11540e8883b05fa) (w 0x1cbc5f684fb04da 0x1dbc368877b0d9e 0x34fc2a1409d80d2 0x27627d8539013a)) (q (w 0x275a0c9c4a50871 0x294c43141cb894a 0x1a429241d180d2 0x114603486e4855b) (w 0x101422ac4a70a8d 0x141c17f872a88af 0x1244039842485ff 0x3052039c3fb07e2)))) (q (q (q (w 0xf74442442586e6 0x8d21eec06913ce 0x239c2a1423580d2 0x13ec2a4839288c3) (w 0x86e10d846088cf 0x1c0c17a8baf03e9 0x7d603486e51436 0x7ca214c6270851)) (q (w 0x1a40f841f380d2 0xd1e034834683e3 0x9da1a2c0690689 0x1a413c427780d2) (w 0x11860348d5884f3 0x9ea13ac06904e9 0x1a4457427b80d2 0x11ae034867888d3))) (q (q (w 0x24f2236c06912dd 0x1a453d447380d2 0x11fe0348a7c88eb 0x1a6a244c06914e9) (w 0x1a4368448d80d2 0x12ee03486fe8943 0x1d3a25fc0690e91 0x1a435044c780d2)) (q (w 0x13660348b008997 0x1f1a26dc0690e15 0x1a448e44e180d2 0x14160348bb289c7) (w 0x221228ac0691851 0x1a4366451b80d2 0x149603489e48a3f 0x1872294c0691559))))) (q (q (q (q (w 0x1a4135452b80d2 0x14fe03487c084d7 0x1a7a2a4c06911d5 0x1a4009454b80d2) (w 0x163e03489228027 0x4ba2c9c0691425 0x1a4103412f80d2 0x16c603486b2840f)) (q (w 0x24fa2dbc0691cb9 0x1a44c345c780d2 0x17360348b768b93 0x2a422edc069133d) (w 0x1a410445dd80d2 0x178e03489c88413 0xe722f3c06913bd 0x1a4043439d80d2))) (q (q (w 0x17b603489fe810f 0x1c721d7c069075d 0x1a454145fb80d2 0x182e0348a188c03) (w 0x8aa306c0691435 0x1a450f422b80d2 0x32e03480ca8c1f 0x2402308c069157d)) (q (w 0x1a4362461d80d2 0xa9e03482a68c53 0x67a02dc06900b5 0x1a41b6419f80d2) (w 0x18b60348a3a86db 0xe12317c0691499 0x1a41b0438580d2 0x165e034859686c3)))) (q (q (q (w 0x68a255c0690955 0x1a41a141a380d2 0x18c6034890e8687 0x14421e2c0690789) (w 0x1a4529451180d2 0xd0603483408c6b 0x2e5a2bdc0690af5 0x1a4168464d80d2)) (q (w 0xca6034832885a3 0xc9a029c06900a5 0x1a4161432780d2 0x193e03486828587) (w 0x6f2015c0690055 0x1a42fb41bd80d2 0xe8e03483a28bef 0x188a328c0690d4d))) (q (q (w 0x1a42ae462380d2 0x3f603480fc8abb 0x88a2d7c0690b5d 0x1a404a422380d2) (w 0x5860348160812b 0xfe21fac06907e9 0x1a420d43f980d2 0xc9603483248837)) (q (w 0x107a0bcc06902f1 0x1a4217441f80d2 0x1a6034806e885f 0x2994228871104f1) (w 0x9da037c82b1152 0x99c15d4653844e 0x19762988a3c8577 0x3e2334c6271421)))))) (q (q (q (q (q (w 0x14ec3d640f98cda 0x19e64b0854e8ce7 0x14216ec06305b9 0x199c5dd4051854a) (w 0x19ee29c88bc854b 0x2cba340c5391261 0x290c0c446838d46 0x8ee18a823a8313)) (q (w 0x2a5a29bc5370af9 0x13ca2bec1dd13fa 0x14cc09488cb0036 0x263c5db4685875a) (w 0x1f1441d4687909a 0x1a362ca86848d17 0x1a4644782c108f5 0x151c24e84a51a7e))) (q (q (w 0x21ac52d872d1232 0x21341fb8a3507fa 0xeb4448807b00b2 0xc443f0883b0a66) (w 0xb94232804a8d33 0x1a62025c37303ba 0x12e346804b050e 0x14cc23c807b0d79)) (q (w 0x151a143c3ad0006 0xab448c8869093a 0xff4503842d0876 0xa1c435853307ee) (w 0x12e03d83ad0096 0x2dba143c0590d0d 0x222a172c435056a 0x1af2143c04b050e)))) (q (q (q (w 0x1a1e1d680030a66 0x47c34cc01b1195 0xd541b480728d37 0x1ce1d68533023e) (w 0xc039801b0951 0x1ec34340738d1a 0x234c2b4407380e6 0x1a6c1b58b9107e2)) (q (w 0xeb42998c4d11fa 0x12c14380730d1a 0x12c33686848097 0x12c33286848097) (w 0x1ce2a781be8097 0x13aa08fc8a3045d 0x3204275422f8d32 0xeb429988cb0036))) (q (q (w 0x223c0de8812850f 0x11ec4488829109a 0x59406d80ff0d0e 0x47c2ca804b1196) (w 0x143427a83f7140e 0x2f243328533114e 0x223a07fc3ad050e 0x20a4426883b154e)) (q (w 0x3fc117411f9122 0x147a07fc3ad0a66 0x13ac51a84f5085a 0x232c0ae801b01de) (w 0x14cc07f83f707fa 0x12c1d680070006 0x3fe1fe851e8097 0x6c27584f507ee))))) (q (q (q (q (w 0x26d41d685331196 0x4a403d804b0622 0x165422384ec8097 0x80403581f0837b) (w 0xad41c08c48845f 0x9da143c7850d56 0xc4614c862b0bd6 0x21921b5c53b1b25)) (q (w 0xeb629d83c1025e 0xf0607084230925 0x27b21f8c1f703e5 0x124e23082b9051e) (w 0xfe16c803f0571 0xae64c48a250ddd 0xb6618383850a7d 0x16f41b183e70559))) (q (q (w 0x94c1c58734870b 0x1dbc1a28347192e 0x2e3c568438b8e4a 0xe1c1a943e78f4a) (w 0xe1e27a85b086a7 0xffc1f183b90a3d 0x2ec21dcc2ad0e9a 0x7341c543e38432)) (q (w 0x9e2276c5d30ba2 0x96c2ff450d82f6 0x1304162425b84ce 0xa7471f85ee84cf) (w 0x23c4fe849a853b 0x47427542c58a72 0x77208ec5390892 0x29bc1ad4533893a)))) (q (q (q (w 0x177c70345698a72 0x265c2fb45b183ee 0x20c4404885310aa 0x174629c8b4a8b7b) (w 0x12621e86250091 0x23a2f5c29704f1 0x4bc1f2849d06ba 0xab43a688451662)) (q (w 0x13ae29a84ea87cb 0x1dba2fbc1a310ed 0xe0c2a346858942 0x140c70b8c090906) (w 0x112407184948907 0x146c4b1858e8d0f 0x1c4432985fe8d1b 0x150c45b877b0c26))) (q (q (w 0x137e0ac84de8ca7 0x12e429b8c4d0895 0x112225c05903ba 0x9ec0ac80f302be) (w 0x20ec1f98783045a 0x1fec3388c2b1d9a 0x5ec29c863d02ba 0x12843b788291102)) (q (w 0x112c21684510e22 0xd742a8415f80b2 0x6c13c8491051e 0x11d21f9c539017e) (w 0x125421385c7076e 0x127425784b307e6 0x224475f83eb0aba 0x12fc388878102be))))))) (q (q (q (q (q (q (w 0x5743fd887708a2 0x5ec216853907ae 0x164414844b1102 0x12642248a1482bf) (w 0xede0258539092a 0x12fc388878107e5 0x221dbc3b708a2 0x204c27a8ab1023a)) (q (w 0x146c2c9846b07fa 0xedc24e8b8f0752 0x22040bd842d0a72 0x12c02c88290896) (w 0x25dc448411d82be 0x47629c815f023a 0x104476685930c65 0xc8c1ae8c070fc2))) (q (q (w 0xab428d875f07fa 0x21ac31e87fb1052 0x57408e8d3f00b2 0x20ec1fe84de823b) (w 0x19e42ce8149151a 0xb740bf8ecd189a 0x10b42dd806312e2 0x16431e811d136a)) (q (w 0x854546411d8a76 0x1f8444583fd05ba 0x18bc097851b1102 0x21ac69f80c90bc6) (w 0x5743fd80591052 0x57e08e8e0910ba 0x31a0bfc40518ed 0x3b32063c15f0a72)))) (q (q (q (w 0x3cc000812f144e 0x1e0c13d80c50182 0x6fc0bd833b045a 0x164414854f1102) (w 0x217431e815d0ff6 0x1dbc063883b02be 0x382422887110942 0x60c4b840f3823a)) (q (w 0x116a031c05900c6 0x22ec1e285a103f6 0xa6c149865f0ae6 0x2fc116852f051e) (w 0x240948a8b037a 0x12cc27a86871372 0x100c63c849d095e 0x154c031888b192e))) (q (q (w 0x1d343ce871101e6 0x131c228876f0f26 0x16441484a1055a 0x217431e815d0ff6) (w 0x57c29c811d1c12 0x17da031c0c71076 0x18c0ac881302fe 0x18e08e885d1c12)) (q (w 0x2e2c54b89071999 0x13f4235842d1c12 0x18c44784b510ee 0x32443580bf0c66) (w 0x164414815d0ff6 0x11945a684ce818f 0x38245c58a9712ee 0x3ce29c89b5085a))))) (q (q (q (q (w 0xbd408781b105b5 0x19943da857b1076 0x140444887190002 0x131c1c4861309ea) (w 0x183c2c7846b0b26 0xa7c06380f30a56 0x18cc031888f096a 0x21ac06080c5017e)) (q (w 0x1fec02c88290192 0x231443b40c182ba 0x31e31984fd018b 0x15bc435835d063d) (w 0x18dc0ba85731922 0x1c444a288b304f2 0x38243bd876f0ee6 0x31c2358543085a))) (q (q (w 0x223c06084b5053e 0x20a40ae87fb00c6 0x143c43540c780b2 0x1dbc388822b04f2) (w 0xadc2168e090ef6 0x12d414f846b0a86 0x1fec031888f0182 0x313402c882902ba)) (q (w 0x4ec50b40f3818e 0x1b7438c80fb026e 0x3ee297870f0e12 0x15ec1cd823b1369) (w 0x20ec055831511e2 0x21dc448866501f6 0x3cc27a84fd0a0e 0x12d431980c1018e)))) (q (q (q (w 0x1fec031888f053e 0x30602c882902ba 0x1cbc34782f50055 0x151c379877b0c26) (w 0x18dc1fe88da818f 0x1c943d484390c3a 0x14bc38787071232 0x81c445863d04da)) (q (w 0x18da079c0c1109a 0x1c943d4861d11b6 0x255a07dc63d0182 0x199c5d1410f8316) (w 0x6442ab8580823b 0x5cc08e883b0f06 0x1ce40b18789021e 0x18541c483bb1122))) (q (q (w 0x18dc33584390c26 0x1c1c45989190c56 0x13d439287290e5a 0x30442682071116) (w 0x3ec1fe8438821f 0x3ee38787071232 0x222c07d81e70f05 0x9b4060884d040e)) (q (w 0x17842c3842c826f 0x199c063839f07fa 0x81c44581371076 0x4de0fb80c1109a) (w 0x13c4277853108a5 0xd641e983c90166 0x1bcc1fe84d90b6a 0x47c30a81210cda)))))) (q (q (q (q (q (w 0x4dc4488ebf132a 0x81c44584f502e2 0x1874426802b05ea 0x30431e826d021e) (w 0x318411382f08167 0x1e6c26c85bf053a 0x18ac37987a907fa 0x185418181210cda)) (q (w 0x224475f8995023e 0x71c17a817302c6 0x18f4087861d0056 0x2134103888b01f6) (w 0xae059826d0182 0x18740fb8bb10859 0x2ce060863d04da 0x31c33381e70591))) (q (q (w 0xff437986151122 0x13d407d802b0166 0x9b430e82071116 0x304426810f0c7a) (w 0x6540e386d88057 0xeec30c86170712 0x12ec2c7860d0bb6 0x304426802b0a56)) (q (w 0x13e43a087828057 0x199433388771076 0x186430a88910d1e 0x12c422887110c26) (w 0x1532059c4f5095a 0xc3404f87830aaa 0x1ce43bf850109f2 0x27e0b586c70e6e)))) (q (q (q (w 0x8a413b8b750be1 0x191c0ca8bc1013e 0x1e7425087a90166 0x12742288711098e) (w 0x30442684ad0962 0xbd4252886b0a72 0x1784445409f838e 0x7dc32385730b96)) (q (w 0x292451c40b387fa 0x220434785a7167e 0x20ec2af86671ba2 0x9e43c185e9017e) (w 0x11443888c4d11f6 0x30442684bf0f02 0x184c252886b0a72 0x31e30a88910c7e))) (q (q (w 0x21740bd81dd1101 0x31c0c6834307fe 0x18fc30c83251116 0xbd404f851f0166) (w 0x213430e886b0c1a 0x9b406084a5095a 0x18f425087a90e4a 0x34f4764409f893a)) (q (w 0xad463088c88167 0x11840e38348818f 0x221c1558207068e 0x2efc270835f10a2) (w 0x88c30840fb87ae 0x486611887c821f 0x11ac155838710e5 0x21c4433884707d6))))) (q (q (q (q (w 0x396a09bc5390d46 0x2cc611813b869a 0xab43af80fa82b3 0x43c25087a90e4a) (w 0x14ec3518bbf10a2 0x4dc01482ad0ebe 0x3ee059853900b2 0x18541fa84ab10fd)) (q (w 0x3ec2bc887d1092 0x2cc3518059026e 0x3ee29c84a10f52 0x208441284e1104d) (w 0x43c0648158821f 0x3ec435853b0052 0x14e4156875f0166 0x4de1c3846a81f7))) (q (q (w 0x14d407d41598d46 0x57617e851481f7 0x57e29d80291d09 0x3ea0bfc2fd09c5) (w 0xff432640fb82be 0x60e209898a82bf 0x62e44782ab17d9 0x223c0c5815917d9)) (q (w 0x65436c418b8166 0x9641dd84630802 0x146c2c784bb038e 0xaac2ed860d08d6) (w 0x223c0c585b70c22 0x16629d80590166 0x20cc4328ad302fd 0x27604e889082ff)))) (q (q (q (w 0x57a02cc1a700b1 0x18320afc6350942 0xaac23584bb0cea 0x16629a80588317) (w 0x5640af8207112d 0x14ec5ef41598316 0x214c235851b1142 0x1234414415f8166)) (q (w 0x2d1c4e2418d84a2 0x19c41f585b7122e 0x1e8c29d818d0c3e 0x15cc1c484630e72) (w 0x24640e7858f0976 0x146c15683bb07fa 0x21ac07d80b308d6 0x57e0af853900b2))) (q (q (w 0x9e440b83830e81 0x210427b80c90646 0x5640e3887d105a 0x1c440e485db0c1a) (w 0x57c1dd875f0e4a 0x146c15684a108a2 0x16443580b308d6 0x109c365415f8a72)) (q (w 0x1a8c2a186530ede 0x57e0d3815e831b 0x21ac0598159111d 0x69c02c81c90a72) (w 0x2134055889082b3 0x223c14f818d09f6 0x3ec05988290192 0x57c29c805910d6)))))))) (q (q (q (q (q (q (q (w 0x16629a887702b2 0x185404b855b177d 0x251427d83eb0862 0x2ae4c5876f0f36) (w 0x1b244a183110901 0x1643fd40fb9166 0x35541c08d2680b3 0x1a8c3c286ab056a)) (q (w 0x2c320acc0590a72 0x5cc2fe88d7046e 0x28320afc6a3175a 0x35ec6a9418d8882) (w 0x14e40ec832108f6 0x1a8c143419180b2 0xa5c13b41958a72 0x109c2ff82271052))) (q (q (w 0x1a8c36489430902 0x69e02c85fd0166 0x6c670f831308f5 0x1d7c5df83830509) (w 0x6f6156846b0a36 0x3bb431780d508d5 0x2fc1448d9504ba 0x5c40b786a3069a)) (q (w 0x16415a82ad0ebe 0x35605985391d92 0x219427a85f90511 0x19441f5846b017e) (w 0x3b2406a86a31cb6 0x2cc0148059056a 0x324328813a81ab 0x1d7c06a886b021e)))) (q (q (q (w 0x14e401480b3055a 0x138444040d58a6a 0x5cc2d48ebe8277 0x271459c8e990bbe) (w 0x11ac28d87dd07fa 0x164059813b0c5e 0x354014885d1d92 0x14ec0148e850a6a)) (q (w 0x13f433488128053 0x356059846b09ea 0x35204ac2970129 0x3240bc40d58052) (w 0x2cc1f585b7105e 0xa4764815901aa 0x208404a8ad281ab 0x2cc23580d5108a))) (q (q (w 0x16401481591d92 0xff40fb8a8c812b 0x146c555887901ab 0x396c4248825025e) (w 0x1640598159012a 0x2f1c23740958052 0x1dec397846105ea 0x13d474a8543051e)) (q (w 0x14e43518ea5141e 0xc7209dc0590166 0x16429c86a31d4a 0x2fb409d889082b3) (w 0x5b40b980b307d6 0xeb444b413b80b2 0xb340c8815907d6 0x2540b980b30276))))) (q (q (q (q (w 0x4ee02c802902da 0xbd45e3839910f1 0xa3c3bd872f08c2 0x283c27a8e950a86) (w 0x2cc29c86a31d4a 0x31c68d415980b2 0xd1c1c981f7106e 0xa3c22a877b0e5e)) (q (w 0x7640c88e7f07fa 0x31e764805902da 0x39f441b8e7315e1 0x1ab417a830705fa) (w 0x21e464b877b0e5e 0x1a8c0ac887f018e 0x21e2063ce5b0166 0x31c1668191025e))) (q (q (w 0x5cc09d8e5b1092 0x164059816d012a 0x235204ac5350052 0x39fc04e89891146) (w 0x31c4b5858503b2 0x14d40b68bed02be 0x7dc4d7409d80b2 0x119439484c9068e)) (q (w 0x32414b825b034e 0x25ac41486570cb2 0x1a8c2fe81df109a 0x14d40b68ec90a72) (w 0xa404a809d00b2 0xb340c8896a818f 0x5b404e80c702e6 0xa402c80950a6a)))) (q (q (q (w 0x2761588058812b 0x31e05983eb1121 0x13fc20087530135 0x146c4a1874b07c2) (w 0xd8c25f84cb08d6 0x396c43a887f0137 0x2cc29c80c710ce 0x6540b98095013a)) (q (w 0x14d4014805902da 0x14e45c18262818f 0x4ee2cc86a30bfa 0x2cc431185af1389) (w 0x13d4334811d0276 0x17f4059846b0a36 0x3242f1411d80b2 0x21ac444882f10ca))) (q (q (w 0x26c43a413b8a72 0x26e09d83eb1cb6 0x14e443580b3023a 0x4760148095018e) (w 0x21ac059809d0135 0x4740b98095018e 0xa402c816d0a72 0x14ec04a8e850a6a)) (q (w 0xa403180588053 0x16632881028053 0x43c25f80c91286 0xa601487fa80c7) (w 0x2564a180fb0241 0x1e0a04dc94317b6 0x2762b986371186 0x220a055c4a50155)))))) (q (q (q (q (q (w 0x288a059c85b025e 0x7dc29f40c782b6 0x3e007802881f7 0x7ca014c22704e9) (w 0xaac3d3410389ae 0x4760078394821f 0x272090c53310d5 0x31c45e7849d02ea)) (q (w 0x25ac16f409d83ba 0x56616f888e8277 0x12940afc1dd10d5 0xe2c2e9416d893a) (w 0x10940ee41918806 0xffc2818544832b 0x263c2838528834f 0x6420e3c843100e))) (q (q (w 0x176a0c8c5b90f26 0x302451341c9851e 0x20f4201813a839f 0x12b451341df9066) (w 0x79e0d385230e76 0x27641482990139 0x7a60f483890c71 0x22420fdcab910c9)) (q (w 0x81443b42079572 0x34e00780d2840b 0x1b1c39c850106ad 0x21aa0b5c30102d6) (w 0xfec1fe83750c6a 0x27a426683b307ee 0x1a3210ac00f0006 0x734273409f813e)))) (q (q (q (w 0xaa419f85630ba6 0x16c0e6c5750546 0xa3c2304223976e 0x17c1b487e48453) (w 0x3c2a786c1140e 0x3c10a801480bf 0x1274147854a842b 0x3c223865d189e)) (q (w 0x3c2ca877c8457 0x2a344e6847a846f 0x16142ea85ab12da 0x5cc5d081048477) (w 0x9462c281d907c6 0x1d8c2ea84b916fd 0x1b4a128c58504a2 0x6be318846d035e))) (q (q (w 0x20ca105c20b068d 0x3c3524259968a 0x82e14a820a84b7 0x125212ec2b516b9) (w 0x1e941f38b8f137e 0x94411d4263801e 0x30242354277989a 0xa1e25e8b98850b)) (q (w 0x13d424e81ef046d 0x7be223812f18f2 0xa3c17a89811719 0x94211bc05b176e) (w 0x13b429f4251989a 0x512149c4a10f26 0x6a426741458796 0x26bc54b8465140e))))) (q (q (q (q (w 0x4820d4c00f03ba 0xab448c846b0c12 0x29940be88888243 0x20f20eec17b148e) (w 0x20dc3ea884302fa 0xa76252812e8537 0x188a14fc4050ab9 0x29c28f42b1898a)) (q (w 0x13142c940a7825e 0x18ba15bc843100e 0xb263ea8833098a 0x1f44667862f1015) (w 0xb6e007849a859b 0x13ca16ec00f0921 0x3c1fb42f1801e 0x54e00781528603))) (q (q (w 0x28da181c00f0929 0x3c538430d801e 0xc4e0078aae8623 0x2ada0a4c00f0291) (w 0x3c6154315801e 0xc7e0078436863b 0x1d72190c00f1341 0x3c6134323801e)) (q (w 0xd0e0078aa8864b 0x26ea1a3c00f15c1 0x3c6554349801e 0xd5e0078a04869b) (w 0x28e21acc00f0d79 0x3c489435f801e 0xe1e0078c4e8707 0x5207cc00f01f1)))) (q (q (q (w 0x3c0804015801e 0x2f600780bc8203 0x18ea09cc00f0271 0x3c501438b801e) (w 0xe7e00787be872b 0x24e2072c00f01c9 0x3c4d243a9801e 0x4b6007812c875b)) (q (w 0x27e21dbc00f0bcd 0x3c34a43c5801e 0xd2e007834a8797 0x15a1e9c00f13b9) (w 0x3c4664057801e 0xf8e00785f287c3 0x621f3c00f0c89 0x3c2744019801e))) (q (q (w 0xdbe007836e87e7 0xb1a1fac00f082d 0x3c1be42c7801e 0xae600782b886fb) (w 0x23ca007c00f0d0d 0x21c16680b70a0e 0x162c5ec865a859b 0x1274253815e87ef)) (q (w 0xfee17a853e82bf 0x14921ffc3fd0ab9 0x5ec13d80cb019a 0x90a20bc2d70827) (w 0x20e436188e3007a 0xbe4209845a8487 0x16c1298243045a 0x1c941018bb70416))))))) (q (q (q (q (w 0x114438887030942 0x1bd2121c4bf0f3e 0x440e081b30132 0x1e0c13a8279007a) (w 0x460bd86c311c6 0xbe43c182f702ed 0xd040088839045a 0x15cc33040118406)) (q (w 0xd7421385610bda 0x9ec05f808f0606 0x12fc3c084510e22 0x266435803d8982) (w 0x2224121880302f6 0x16c55c8aeb051e 0x8b425087250c7a 0x2cc42ae884882ef))) (q (q (w 0x9cc1f541b390aa 0x12843dc872509f6 0x94c14a841684e7 0x1c0c29f85db11c6) (w 0x73a14ac4510e22 0x69c06580cd0002 0x73e25281bc8003 0x21121a0c8531092)) (q (w 0xa76429884f053a 0x1cf2209c0c91001 0x1cbc38886cf03c2 0x107460341e185fa) (w 0x2e541fb865e882f 0x16345c98ac487ef 0x10de10185ce884b 0xa4a220c49d08d5)))) (q (q (q (w 0x20f441982590406 0x7ec42f444b9062 0x6ce4ac81b283f7 0x2edc105829104e1) (w 0x13ec198420b80b6 0xcc6060884c84e3 0x112e4b580c10895 0x262229c2970ff1)) (q (w 0x1fec121817b051e 0x1c9444588810022 0x1e7c11687110942 0x1c0c25f883b109a) (w 0x18f406088a908a2 0x222c3718aeb111e 0x22a442684a10e4a 0x47a008c6710182))) (q (w 0x9b4060888b02ee 0xcc445484a10e4a 0x2062008c83b0022 0x80c30e409982aa) (w 0x1284392826d1116 0x177936a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58492319671024737298371927472808845322),(7,120411020517523),(8,1080990366889304119),(9,6125560077941048134439124137754664),(10,126456119214201),(11,136903090692231),(12,4381532852081048213366829793575056),(13,14161666199),(19,963884132261617799),(20,1396214294534086694),(21,4464630030928055828535),(22,113809789468807),(23,1134967583599452208),(25,1121499123834839191),(26,42041886221535592520729387290466631795),(27,128103306305670),(30,41376582542478471766138933679810297894),(31,1414163272303001611),(34,12987489698381862674520),(36,9187514494833447551090),(37,14698537099),(40,8080520683831348519046),(41,8486430115494854262826),(43,936862535705043083),(44,6937153602761000305446508087140374),(45,7583834168),(46,7505115550092362133623752429551632),(47,626472622171585117411285262450),(48,9334975834338937225364),(49,4665494012963407466278392781529113),(52,9150666050928169631809),(55,8855473083357954768918),(57,8486488680434771607666),(59,113813011087502),(64,5111781304273764542745418429825111),(67,9298086840444423880792),(70,9261387039519393898649),(71,118761685827734),(74,8539508527287539113596986302324758),(75,34760380864092824924774478),(76,136349710483484),(77,69955653855569445169670854628402978838),(78,4685796232328693435870563699007547),(79,72844274430694137751076919),(81,1126003273486229651),(83,76473745082646489966706767),(85,4612231017210325950542),(88,5760432135305891039584357900853274),(89,1080990368231374936),(90,1117005966950203407),(91,1135043455740772441),(92,4462655056206179551408873255616652),(93,1121499123901980838),(94,1117024664419754118),(96,193),(98,933978),(99,131955221012561),(101,11437373171306787553299),(103,9224407989026167087218),(105,136354878382214),(106,1121528813869211697),(110,508963938403745857),(114,1035946125621125267),(118,8043748803868984664179),(121,36574249190828692291903510),(122,5111783787106088958546264502444146),(123,4868253728863219585880728854265906),(124,8080637777418975797363),(125,97314161565756),(126,299616250183074024529261182982),(127,14026653788),(128,115458788237401),(129,11142914344908640010254),(130,9187564043226314096808),(134,7932942225992777425031),(135,11806461178467112427545),(136,113809789468811),(142,2072690),(143,11807051250632538669238),(144,1040445321497133148),(150,120410349199507),(151,7584022607),(152,626472924402985975673557475504),(154,1121499123834781831),(155,76473782007658184033443896),(156,569518312461471699435135221875),(157,8855364963431860535361),(158,619036216264346319887313035407),(159,1040432681274458250),(160,16846184635),(162,66498484158208914511577236),(163,846820507706404471567714803734),(164,1532018),(165,8486470663288825004182),(166,75263639108311990523805835),(167,14698537147),(168,1035947225468428422),(169,10335993998),(172,1116954837377482817),(174,37783396492985339442847800),(175,127007485272089),(176,4058576460431671746583),(177,139104395567159),(179,911232676665532743879649370157),(180,1139543210769096880),(181,7139616178290929494418669718274077),(182,127007485534297),(187,1117024661868650551),(188,33248817702643825824178198),(190,1585335795895197713),(191,623987673857896950263894777881),(193,4612095894376352800824),(196,1135039609463693446),(197,4612231014461345374233),(198,9224493557421503586418),(200,1020098864315165356647541768236),(201,193522167373904),(202,9150666051479267893455),(204,13873000950870357991480),(206,1855518784564428829),(207,1080990364070322232),(208,106394327545127532753977398),(209,60479247089693),(210,968387731620216967),(211,193522435743821),(212,74962293187200262151209110),(213,28724166766),(215,123877404608816647665712789729941058289690),(216,616566985868110800645122334872),(217,9298239996920776360000),(219,16846266539),(221,130873304347249115193016334),(222,34760676057034000551305294),(223,8338914727845095194738),(225,824256598410469415),(226,1342132616232787978),(227,623979815102064584239539404858),(228,101712208076848),(229,4464575984433455816763),(230,7464233779847732993276542571749433),(231,36574249289931525943124046),(232,9150512862562154577998),(233,16980598874),(235,1945691385445941304),(236,1121528813870252205),(238,7140032174809223319773941613387815),(239,8855364999166525186106),(240,130870832177251730785239095),(243,1837662170403250255),(244,34348054017427171135392283601465469087174198173750),(245,1130536011514323058),(246,1360149214235279398),(247,106393552768345844042571855),(248,1360147563826987022),(249,1360147563826954254),(250,463043377573797680209985847310),(253,9298239990315115618363),(255,9187460449436949430387),(258,1558365328307273787),(259,138546048933947),(260,1441218405574451217),(261,503671074678136253783732932601010327052338),(262,13577312605488510672913),(263,61146921975066266677517461295383052332),(264,6937123884340047380452213776637977),(266,42041866001036290308741932753682899054),(267,2515303545172688881864884403896348),(269,106394327545145124940087408),(272,1121523315238363340),(273,111225750742073848743387201),(274,9187564036076602826866),(276,175934276116540),(277,38219747258896014386414906490118611047),(279,11142328859914651648017),(280,69521204589647310141726870),(282,495431697165639705),(283,5132066186130200509985746466644027),(285,616566985868164851538708660368),(287,1121528813870309583),(288,100617327632498),(290,819754100241612915),(291,837768498751094899),(292,1139547610493157490),(293,9335174029561080242357),(294,508966137695428673),(295,986404326132990066),(296,76473745654668520271782003),(298,1116992773280178230),(299,981890282352779328),(300,1080977172749492282),(301,250),(302,1121514516997644435),(305,5111783787106089062127956420378739),(307,1139547609352282265),(308,75264672153005564112339058),(309,66527836209232),(311,11879669898),(312,75264524642054433636098107),(313,9187041559140024983611),(314,1396146674501828646),(315,626472924403044522468578951283),(316,1396146674501730326),(317,1396146124410372118),(322,1837529127281418316),(323,9298280541962410467443),(329,297139765641638486613835653168),(330,33249260460530392141062192),(333,106394770366084286807932986),(334,9150666037733089796160),(335,563010432668393489),(336,623997044324473768516387455091),(338,9334894775044209459368),(339,60477501939737),(342,3506286),(344,74961444434278448995614778),(345,136901480038553),(347,76171477058537500743417914),(348,626472924366146531821647741042),(349,134704738541683),(350,130872972157215007465406478),(353,4464526444836547952695),(354,8043748798918967836787),(355,113261979869331),(356,74961001712418480406249530),(357,1121528812796190873),(358,871585959134056323022274560110),(360,9150566931047994024016),(364,563010430923153434),(365,118211594469526),(366,118761685926086),(367,544997684701429825),(370,9187523502031762809013),(376,1126020317460381850),(383,4612231017210124394525),(384,114363102478478),(385,118761685926038),(388,120409141239986),(389,75264524642103368145567896),(390,118211594215559),(391,100954161410918088182521873),(392,1126020317460406426),(393,118761685926023),(394,8486466158589753508040),(395,6899906541816393212058),(398,2072763),(399,1040449725516931207),(400,8486466158589753491595),(401,777500097263769101223275757627),(402,119861331747017),(403,62266764097633006945681464),(404,9150404799262385250352),(405,193528878473295),(406,126458401448087),(407,623997344747949569275357003930),(408,64),(409,544996032413884464),(410,23624032348),(411,1121523864993980569),(412,495431697098473501),(413,463914196288331787),(414,106394770402106484542537815),(416,5030577381595425279029967862743104),(417,981899081869263046),(418,175926223011888),(419,986403780672577675),(420,1040445877024571527),(421,113813212414094),(422,102814606057614),(423,7822351843439678726283),(424,127006881923187),(425,36271058496239748420042776),(427,1135039611141693582),(428,8486466158039661658246),(431,995413729243398294),(432,103670001262959567227592760),(434,846851936235817990384456908807),(435,544979539739222033),(437,932345738515603598),(438,8043302896923440767026),(439,1121523315238314134),(445,8523413693231168536710),(446,84672462856327),(448,116010826260627),(449,9150688560678224183411),(450,463918595677175822),(451,69521167673662056447795350),(453,114363102224523),(454,279807697622416117655392100366),(455,9187564043225575850098),(456,495431697098317841),(457,1441220604597854264),(458,1035949424760234190),(459,544996032413638673),(460,508955141706620984),(461,76473782453554135669293171),(462,69521130482871455388450832),(463,619036216227448328139998052467),(465,495443793270063126),(466,1072111387911905348854332391441),(468,75264118755188602257924300),(469,118211392782471),(470,972895731307700371),(471,96723363809152957745594416),(475,75565944093433429863620630),(476,60478441758734),(479,4612095889978306289712),(480,1035946124077326450),(481,104580127104908851625443387),(482,76171550994158974919737498),(483,1044962122311057585),(485,9224218816399394627726),(487,126453568815132),(488,563010430923399216),(489,75565944363699989470396531),(490,2048207),(494,4058680060817367547919),(495,6715421081181619306611),(496,74053569468954403721560179),(497,777500097263769103972054827067),(498,4868310681360057550745327792291854),(499,65289927201415415838400650),(501,68726859456600),(503,103367400792108542871592982),(504,1360184401627234318),(505,75565981279714385390551155),(506,9150580474289180573846),(507,9335174024611533095065),(508,66527836209177),(509,103911231332400),(511,114907354611803),(515,100949475365900790123339790),(516,1855545176266219568),(517,1135043459901522009),(518,12885827644),(521,9150269673679834505239),(523,132505044304017),(524,7600743172037384085561),(525,5111761497233430989453812193517655),(527,8855419053356431900701),(528,12987642854854053462032),(529,968387731620257906),(530,9187519004480456212649),(532,1139547609016713330),(533,74962256118053580812329020),(534,1884271),(535,74962256181109477985599553),(538,1121523862846480534),(539,13577312605488510992449),(540,193522167382096),(542,118211795902578),(544,14563524700),(546,117112149532786),(547,120410953375858),(549,8855364999166458380346),(550,120410684416114),(551,5091454328829067682164828160983155),(552,3539054),(553,8486186877129209618487),(554,193519885615129),(555,1585314902892027921),(560,175926223011896),(563,4612095889978306289720),(564,563010430923309085),(565,7382728792),(566,414379548592275504),(569,4464634531777360658488),(571,75263749811297729922900116),(573,1121528813870317752),(574,1540279456911474758),(575,1441220604597829661),(576,1540279456911474710),(577,123323421648819865623650326),(578,1540278906820018198),(579,76171514199764863985188979),(580,4612231017211601027128),(585,6491148554827686996453195635974170),(587,8486475169636828995731),(592,3383406),(596,69521019991610429048668275),(603,1135026962529230864),(607,3440750),(613,3473518),(617,1558296054712647754),(618,1558296054712647706),(619,16106659889),(620,72846488431799447537066040),(621,75264524642054433703206972),(624,4243215057748501389391),(629,990912328639266970),(642,1441220608355999797),(644,37480131907821365445066780),(645,1139543210835968173),(646,1396172513092231190),(648,91280983579209283288743950),(649,139102919409821),(651,8043645193032022056987),(652,8782565626846194627026840682053672),(653,7382696016),(654,138553297944732),(655,7382728784),(657,193522167308361),(658,6125560065549484678394083299966982),(659,106394770402106484743864407),(660,4612231017211601059900),(661,66527836176464),(662,12322888959833657188366),(671,60477502095408),(672,1080977169931173903),(673,23623073880),(674,23623073872),(676,60476361097254),(684,1040451924875460722),(686,68726859456592),(691,175926222979089),(692,968390482211733654),(694,1441187618577784849),(701,76473782309405407857532953),(702,69823509831548701609443443),(703,1585335796432035869),(705,1117012560395837527),(713,68726859431965),(714,16846119026),(715,68727060684829),(717,963872582959571002),(721,508966136822898748),(726,75264524642109966758838415),(728,1062963874154807345),(729,119857236893723),(731,9298140903428879745088),(734,5111781300646470593084064571031616),(738,9335169526510470668403),(739,495446542653210650),(740,4243246583495850123290),(742,6125560077941158823912964941512746),(744,972895730301067417),(749,60477502062640),(750,124528251687765581851271193),(754,9150449851753615007760),(757,11437274089914821189654),(758,522480786076221490),(762,138005152817266),(765,8043708243432174370904),(768,1117024662808625240),(769,963872585039945786),(770,1657391190909968401),(771,1139513522008572042),(772,193522167414871),(773,1080943082788626492),(774,60477502095416),(781,4612095894376352800816),(782,1441288233086795824),(784,1139543211641364653),(785,8043618171437345079354),(786,136905641074802),(787,16980598898),(788,960732748443412460455709827110),(790,62129386946608),(794,66527836168272),(803,1693419988130267192),(804,1711436585663037532),(805,1711436585126035516),(807,4612231017211600789533),(808,4243246582945892982806),(810,16644243545),(814,986407080079573106),(817,1135045109437907059),(823,9298280537014675341427),(825,114363102052491),(829,619045283613857858813426843762),(830,1139547610761887858),(831,136354006147224),(832,619038331921460193221548621938),(833,856730375250625764442864574490),(834,2891886),(836,60477502062609),(837,837730007857381402),(840,8892371093801464438904),(843,103916131229846),(846,131956832059503),(854,175929444278332),(858,9187564043225643262066),(860,901317066687058527838989058091),(861,213856219643910),(865,56628540211214),(867,224853617901608),(871,3547451),(874,3514641),(875,13208337187767973437495),(880,3514653),(881,66528037314615),(885,1040449725315334286),(891,3350827),(894,963870386017198219),(896,1126020867820175514),(897,3547439),(898,15938482319629830635534),(899,3383607),(904,3547447),(905,36269877760486248263516184),(906,3350841),(907,3383611),(912,9150404784419448447030),(913,626473226892663756869795537011),(919,3547457),(920,3187015),(921,3099395317538511470598),(924,222656742391880),(929,3187019),(931,118209782366265),(933,3481935),(934,3514703),(936,101167351881842),(938,1040433780785995891),(941,117112015798416),(943,3514711),(946,3383643),(947,96722920826066617038807094),(948,3514715),(955,12987624852546682282001),(956,76171477306276165937889480),(960,3449191),(961,11437499272096421175334),(965,1286168),(971,995410430440046736),(975,3449203),(978,1121528813870227632),(979,1441187618846343197),(983,69520097640877802478682227),(987,1126003273486450860),(989,1139547610090717298),(993,14698111004),(994,495428948319420442),(997,27716862011),(998,137453114974355),(1009,76473782579687363580633203),(1018,1126024166220931186),(1023,9187460451637516640371),(1030,74962256293718162583183510),(1035,1441187618846318617),(1050,1117010367815032890),(1055,75264635363109005356892328),(1072,229400),(1079,1135012669683376192),(1085,6863013045421294633075),(1094,7464543298711831151550780046180406),(1097,1441187618846277661),(1100,69520097640877802478755955),(1101,1139547611097399374),(1103,105562780868657),(1104,1117012562409136157),(1108,16108011631),(1109,1117019161626460249),(1110,8043748803866770071667),(1112,1117024659184681049),(1113,3449209),(1115,544999332760969272),(1120,623997044287575753677314777203),(1122,1794162),(1123,1135043456009175133),(1127,986406526230118514),(1130,1139547609687883890),(1134,968376736571383955),(1135,33853797224871844670505009),(1136,72845455256518530608226440),(1139,1080983767806247005),(1142,193521630511121),(1143,837770147146031219),(1144,990912328974688403),(1146,13824565263),(1147,7637848342013284106256),(1148,118209782169742),(1151,9261351006325603614859),(1154,1040449725315334283),(1155,981902930159935638),(1157,120960977551547),(1158,69520097645399546329890931),(1163,106394770402113085169139856),(1164,3514721),(1167,1139547610761625714),(1170,11807051246232075247672),(1171,1441220607819128861),(1175,9187564034427402395801),(1177,1035946124346056851),(1178,3481903),(1179,113809252540550),(1181,14698111110),(1184,175934276116497),(1186,3383639),(1187,8486488679886492393677),(1189,1117010367546597430),(1191,3416445),(1192,2072795),(1193,1121496924475826326),(1194,213310893555784),(1197,1286160),(1198,12550627462),(1203,136903694032953),(1204,56826413423925238221193362),(1205,16107815023),(1208,9298280541963484414134),(1210,864771402401169472),(1214,842273747645841542),(1217,193521630543889),(1220,1139547610493419634),(1221,193522435842136),(1222,75564800543960885569601651),(1223,1135012671697158205),(1224,1116998272919207993),(1225,9261130318940826394688),(1226,138548934615101),(1227,113262583472192),(1228,1504334222239252494),(1230,75564800543959236167942259),(1233,76473745587107379573063794),(1236,12987489725868378095633),(1237,1121528812863414441),(1242,1966191),(1246,1103481976277581939),(1251,11807033199946923253820),(1255,113809252540554),(1257,1035947773277192231),(1259,463919145500139579),(1260,101167352037514),(1261,14429642890),(1264,1126002723126460554),(1269,136352327213111),(1271,12987642854854590390352),(1272,12282159242),(1273,9298280537012527595635),(1274,75564763627946491797192819),(1275,13651153631026661179442),(1280,9298086840439994327101),(1283,132505379938511),(1294,1121528813870399654),(1297,131955220938833),(1300,13577731441903258107952),(1303,113810661916807),(1304,127008760782983),(1314,1116998273120706712),(1315,1035927979517337616),(1322,5111761497233136021715709961043984),(1323,1035928531555762310),(1325,1441220604597854225),(1329,100617193595030),(1331,119310837670039),(1339,9150666030035837517881),(1348,1121515067826962569),(1349,827009236169686802116526080079),(1350,1121528813870252208),(1355,1040449725517127830),(1357,846849518089030855946956030024),(1358,1085494518957400233),(1361,126455716831366),(1363,11806479223652350386231),(1372,68727060570171),(1374,1035929081647349928),(1379,74962256289203563610619969),(1380,1121523315976364201),(1384,1121530463808970968),(1388,9664208945),(1391,9799082127),(1396,864774699459747904),(1405,12618036865563303231567),(1407,109413756493959),(1410,9187564045975429071030),(1412,981886983818403975),(1416,100615380738099),(1420,103916399558813),(1425,1085495068377948360),(1426,127007553347719),(1429,9335174030110903435433),(1432,1080977173152145472),(1435,118761685926041),(1446,1135039612752437449),(1452,9187446934790850674869),(1460,101167351947411),(1472,1044962122311057576),(1473,9335178535360469369037),(1478,7600923335263932358715),(1479,136903762043084),(1480,1121523315976560841),(1484,9298280541962477576307),(1485,8043645190834743615543),(1486,1540340479873966102),(1488,1139547610493149365),(1490,842273746773524627),(1499,7583834172),(1502,1085495067303846033),(1504,4612104892779514535976),(1505,702645112874147868),(1511,1044962122311327951),(1512,7084369463005371957271),(1513,9335174029561080512725),(1515,1121528814004134022),(1517,846816881224440323224990384150),(1520,1121496924475957398),(1523,128102769434758),(1526,1499200),(1527,9335178538109181067445),(1532,9298280541962209190092),(1533,113811735658631),(1534,138553096110173),(1535,1135039612819472587),(1538,114363102445710),(1540,224306345467980),(1551,15089999668772650590265),(1553,12618090910408166268950),(1554,9261233907786281304210),(1558,1139547609419407541),(1561,1117019163639873575),(1562,1121528813870399686),(1567,213310893596689),(1570,222105711312945),(1574,1859699),(1579,120410952851598),(1580,120409141239978),(1582,98416425255046),(1587,1040455772025569414),(1593,75264635363109004216041653),(1594,8523413693780991590534),(1596,193521630543951),(1598,76473782561660320150421660),(1602,684626314170916880),(1603,927847086018789391),(1614,120409074057386),(1622,118211594363033),(1635,138548934844507),(1639,1116978479696125980),(1640,1117012564556595289),(1651,75264155684704447117074579),(1655,118210855911559),(1668,9335178530960275210428),(1669,9187577558973266985127),(1671,370242004494155684002153376734995344924686),(1677,1121528814205984944),(1678,85766269542459),(1685,5091454329735835829346296296702086),(1691,136349643120727),(1692,136353804386393),(1693,963883580156223566),(1694,10201276503),(1703,1080977172481056822),(1706,119311374590104),(1716,1135020365459718225),(1717,927827294809628700),(1754,842273747646120104),(1778,16779010263),(1786,3283912300072813297704),(1788,1035941176207327271),(1795,131954281414705),(1796,1687663),(1804,6863017558368784269427),(1807,1121530463808970936),(1824,9335174032310597722319),(1828,4612104892779514462257),(1833,103916131229862),(1839,9150404801458388541468),(1840,16643727447),(1855,1121528813870096557),(1858,15436726383),(1861,136343804387383),(1869,1121528812259319953),(1870,83567246254135),(1885,1135024764043100249),(1887,16913219677),(1937,126457193234599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1284392820b1115 0x26d425f879f045a 0x19c42a981770c7a 0x20ec00880c10662) (w 0x5de103888a8023 0x20ec00882078662 0xdcc1a582208023 0x2464195867c8417)) (q (w 0x1ab42d1872d0b3a 0x13d42ce824c8443 0x88417a88d5123e 0x46008811c8443) (w 0x20ea11bc221046d 0x46198801102ee 0x201a0bbc19d1025 0xa6404f416b82d6))) (q (q (w 0xcc419981f70022 0x21ac0df805e813f 0x441368137094a 0x153c31383310532) (w 0x676252813680bf 0xcc414c868912b5 0x109c102816a8487 0x17c0398681064e)) (q (w 0x24643b4860d0a9e 0xccc0fe81f90356 0x4dc25884ad093a 0x304121819d10d6) (w 0x9b419882990c4e 0x34740b5405f813e 0x12c402f816d064e 0x189c1218137095a)))) (q (q (q (w 0x24640fc81fd013e 0x3040d583330c1a 0x17e44783310532 0x27443580c90f15) (w 0x4741368c4d01e6 0xc8a039c88f13d6 0x21dc592804b049e 0x13d427e802b07fa)) (q (w 0x1c5c48c85430872 0x11cc392872d0c26 0x1cc40982fb0f4e 0x20ec4f5888f02da) (w 0x30402f842d1c12 0x2e3c185405f8662 0x169c595819b07ee 0x15ac5828105078e))) (q (q (w 0x3542ed40738b0a 0xf3c3ef409d8a36 0x1e0c34487a702f6 0x114438884a10e4a) (w 0x27e060883b109a 0xa5435d833f007d 0xf443580cd0196 0x5ec13d87fb0c52)) (q (w 0x114436787110e06 0xf614b828f045a 0x304426809f1102 0xfe08e805f1076) (w 0x1274147809d1099 0x1cc62689890492 0x9b4060803f0b0a 0xfe216805f0022))))) (q (q (q (q (w 0x17c1368c4d00e5 0xfe01f811d0022 0x1c9413680c1023d 0x78202fc03f0942) (w 0x21344488881007a 0x304228805f1076 0x224201ec42d007e 0x9cc43b409f807e)) (q (w 0x32e2ca818c8193 0x336503894717f1 0xcec00084830509 0x2174363817b034e) (w 0x1144388876f1102 0x7f40fc82ad0ebe 0x1c941c9829107a2 0x32c43580cd0942))) (q (q (w 0x442a7826d037e 0xfc04f803d00be 0x27c06483311076 0x10b4198883b00be) (w 0x128c2b68bc08003 0x21ac3ea859d0c92 0xe3c07a8d1b0c26 0x176c24e81f715a2)) (q (w 0x9b4060809d0c1a 0xcc402f80010022 0x210c25087b90e4a 0x17d412d403d807e) (w 0x313401e828f1c3e 0x401f801112e2 0x1fa201ec05f04da 0x176c2b381f701ea)))) (q (q (q (w 0x1c944b88c4d0726 0x7dc017409d8942 0x2d34312835b0f4a 0x274147847b1c3e) (w 0x313419880c1007a 0x401f801112e2 0x15aa017c05f04da 0x1e0c0ba888f0332)) (q (w 0x1c9439487071166 0x3a2c62680010726 0x20ec198803f1122 0x1041ec83a6807b) (w 0x109c3a184d509a6 0x12c41de8b3712aa 0x119c325849d095a 0x156443b84fb1316))) (q (q (w 0xf8a020c2fd01b6 0x150c43b861309ea 0x10432a818308e6 0x1c5c3b2894f1232) (w 0x2a9c39287270e5a 0x10617e888f0532 0x25541ed87311535 0x64c213838908fa)) (q (w 0x1c5c48c81d70646 0x13fc28188770c26 0x1cb439784f506c2 0xb0c0c184730e4a) (w 0x223c7308299154e 0x27c17e804110d6 0xbc2a983311076 0x13aa017c001007a)))))) (q (q (q (q (q (w 0xf6503844307d2 0x281c4f784c30d69 0x3134062404187fa 0x213441d889104e2) (w 0xfc13680c112e2 0x60008011005e 0xa1c5ac40119052 0x2e3c1d6835a805f)) (q (w 0x55c584403f850e 0x1f5c02fc0e706fa 0x212c4298605017a 0x88a04ec0c1109e) (w 0x2a43d7409f9572 0x31607588f914ae 0x32e070824114ad 0x20ec445809f1101))) (q (q (w 0x27e45484a10f26 0x33602d81c303d9 0x27e198809f111d 0x44c0d180b10a85) (w 0xbec19c87a709fa 0x1c9415689190dc2 0x35640c80b18942 0x262079c0d30021)) (q (w 0x1f9c40082010672 0xff420e863508aa 0x85204cc2ad1232 0x9424982fb0f86) (w 0xb408584510d9e 0x26460284a10e4a 0x6944358bed1076 0x3cc03e809f01ce)))) (q (q (q (w 0xbf4448842d0022 0x26460280250926 0x42c22886cf10d6 0x10b42508725005a) (w 0x6945f6883b01ce 0x3cc008809f00fa 0xef435c4099911e 0x17bc32084370c5a)) (q (w 0xb5c3bf87910a9a 0x1c0c3cf80130d8e 0xbe415487250f26 0x128422884bf05ee) (w 0x80c2dd8bb700b6 0x1cc44a28a9a8027 0xbfc1558860813f 0xcc441d889102ba))) (q (q (w 0x223c04c816d12a2 0x21ac0de887681e7 0x154c1eb89b5032a 0x2640b680f3189a) (w 0x176414784d881eb 0x15f40d485d70702 0xdcc0758bcf05b6 0x103c04f85dc820b)) (q (w 0x1fec1b383fd187e 0x204c0ab81550fc2 0x25c21884fd09ee 0x154c1eb810510d6) (w 0xcc407a816d189a 0x3cc43b80990022 0x3ce462809f911e 0x7e40fe81e50a31))))) (q (q (q (q (w 0xbf430d81830ef6 0x3afc44881210a86 0x2134000883b10ee 0x2e7207ac0c102da) (w 0x1ec3398c05017e 0x26408e80f4820b 0x26644780f3013e 0x108c48289cf0dd5)) (q (w 0x1fd45e9409f81d6 0x5341a740f38c4e 0x3cc00d82b902a2 0x10a207ac0170f76) (w 0x12c0048241089a 0x3cc4d1411f802e 0x32444840f3823e 0x3904349411f9076))) (q (q (w 0x5cc2d481d91cfe 0x10f413f83028243 0x2e3c312865b0092 0x2ffc180404997f2) (w 0x2407083e0826f 0x5d4685810300ce 0x222c02d828f1c32 0x4412580170096)) (q (w 0x26445484510e06 0xdb4062886a829b 0x40c30982d700ce 0x38640ba8d0b03da) (w 0x5c02d8bb7051e 0x114438180110496 0x222c0a680991152 0x20ea081c83b0662)))) (q (q (q (w 0x40e081814d840e 0x20744158ab9105d 0x45c0b241518002 0xae408880f50982) (w 0x3cc06780eb0012 0x26400b80c10c4e 0x40c2a78011029a 0x19c5b4836a819f)) (q (w 0x3ce02d82bd051e 0x30b43f882470565 0x21ac0de849d094e 0xf5c06089750416) (w 0x74c08e89b50aa6 0x264067801104b6 0x40e0758a9681eb 0x1e3c21b81670b49))) (q (q (w 0x197c39c85730f12 0x6f424e84a3093e 0xa3c0ff810310d6 0x80c02d8bb70812) (w 0x1e4c2a9863d07ae 0x19c444580990942 0x96c0e98665023a 0x26d407a80cf0022)) (q (w 0x106c55c887e81eb 0x263c0ab81550536 0x82c435804b176e 0x33c00b800900f6) (w 0x26d419882ad1232 0x4407a80c10132 0x3cc22840cf9116 0xcc4079c20301c2))))))) (q (q (q (q (q (q (w 0x33c4458011136a 0x31346738380819f 0xaf204fc09f0206 0x298c10e40f58402) (w 0x2a40b4816500c2 0x12a42b480790142 0x12e406287af14ae 0x5c06080eb011a)) (q (w 0x2641eb889b04b6 0xb044ec4061823a 0xea41908aa31aaa 0x18428d83fd0262) (w 0xc9424e8017085a 0x444a883d71136 0x482030c0cf0132 0x16145648ba11646))) (q (q (w 0x25441928c4d00c2 0x33c1eb889b023a 0x22030c0990022 0x96c331804b002e) (w 0xaf2062c0110132 0x19c03c810395b2 0x314070812506d6 0x198c21684510662)) (q (w 0x316030801104b6 0x1e42d681d90439 0x24243836b007a 0x2b2461a8b911276) (w 0x3134331804b018a 0x4412d80170182 0xf60308099019e 0x2402484150ce5)))) (q (q (q (w 0x12600b80eb0846 0x31600483ff0641 0x27ba090c8551092 0xc8440d83fd02aa) (w 0x210c43f80090162 0x7ac024886b0242 0x18401e88c504b6 0x3040678011002e)) (q (w 0x10b404c82ad1232 0x5c0628836824b 0x10b412d81eb118a 0x44030803d0092) (w 0x3240928099019e 0x10b40248121024a 0xf4462825b03d6 0x264008801700c2))) (q (q (w 0x5c06580c1019e 0x12601e80990022 0xa3c23d82691c3d 0x150c3bd872f0ace) (w 0x55c0aa87d50c06 0x20dc27d84db131e 0x231403080c11086 0x8fc12d803d03d6)) (q (w 0xcc404c80cf0092 0x387c3978940818b 0x1043f486250ef6 0x8a2064c41d140e) (w 0x1dec17e8e1f0e5e 0x281c02080c90c4a 0x314004807b026e 0x231403080170662))))) (q (q (q (q (w 0x21ac2c28011007a 0x2640678049047e 0x263c230884c818b 0x1dec057872f022a) (w 0x10422286b508e2 0xafc0b981d9140e 0x3843a88241051e 0x12411f886b018a)) (q (w 0x18401e88c5044a 0x26400880cf0182 0x10622e8508807b 0x18b2024c03d10b9) (w 0x186101805b12ce 0x12d404cc15b0fe1 0xf94429812f190e 0xf44b580c1108a))) (q (q (w 0x732057c01101d6 0x127430080b313ee 0xe1c7918427011e 0x89c25f879f176e) (w 0x25ac25087930e8e 0x3ac02d828f0516 0x77c2018b8c8167 0x4fc08b888f05be)) (q (w 0x2da4123816f0166 0x1d1c15e806711f2 0x16c5db8451051e 0x3ac01e896b0182) (w 0x2be05782030022 0xc0c12b84e504b5 0x321c24e88f902ae 0xf940978c7900ce)))) (q (q (q (w 0x246400880eb108a 0xf44b580c10356 0xb1408d898e8167 0x3ac0608f230496) (w 0x45c5c640c582de 0x154c09f844b0322 0x7b412381c1018a 0xa2447c81750152)) (q (w 0xaf414780670516 0x2cc101805b176e 0x30425084510e06 0x44075803d12d6) (w 0x1c12054c0af0c7a 0xf0c41940af857a 0x24641818c79084e 0x1c94396849d0eca))) (q (q (w 0x2ff44c786ad08da 0x2ce101803d0182 0xa2c01a815510dd 0x1fc416080d912a6) (w 0xa7428f849d094e 0x3044228b31025e 0x21ac008803d12d6 0x31c56340358152)) (q (w 0x21ac01e896b03a2 0x1c4a062c0350152 0x94c41a84a705f2 0x4bc09d862d032e) (w 0x314201805b176e 0x2a4435803d0002 0x218a062c0350406 0xf400088330026)))))) (q (q (q (q (q (w 0x25ac09d82928027 0x4c063c4030406 0xd401e80c50aa6 0x15dc38a82ae8027) (w 0x18b422a82931812 0x94c2048403025e 0x80c250805b176e 0x6ac48c8049018b)) (q (w 0x21ac01a80130c7a 0x25ac00080c10152 0xaf2009c88b007a 0x3ac0338adf1c0e) (w 0x2ff40ab829a806b 0x96463c81ef014e 0x1dbc00983c11066 0x29e01e869d0942))) (q (q (w 0x176c300812f0831 0x8ac3c9809c8153 0x30442588530942 0x276075803d12d6) (w 0x12741478399158d 0x111c32e8387195a 0x127405440c981d6 0x2bfc584808f02aa)) (q (w 0x16c01a828f11f2 0xf44b580c108a2 0xa2a01ac20301d6 0x32401a40a98462) (w 0x4407280bd013a 0x19ea01ac03d0026 0x165422383870a9e 0x7ea04ec03d01d6)))) (q (q (q (w 0x25ac0538451074a 0x3ac059815714aa 0x274060803d023a 0x80c0098011006a) (w 0x8844a540358662 0x353c41389d702a2 0x30440f881d1042 0xd4009803d0002)) (q (w 0x212c0e58852813b 0x30441888451662 0x288c06e40a7807a 0x216c252857502b6) (w 0x372064c863158e 0x21042cd88390aea 0x34e40ad80b48197 0xd8c05789d7094a))) (q (q (w 0x31c201820301ce 0x29c06484030196 0x21ac01e896b017a 0x7ea04ec09d006a) (w 0xf40608833046e 0x246406240a78026 0x25ac00080c10356 0xcc405380b5807a)) (q (w 0xd4435809d0c7a 0x233c18f893a806b 0x100c0ac409d888e 0xf44b583310092) (w 0x276075809c814f 0x224414d83bf10ed 0x295403582bd0ef6 0x100c11080b302ae))))) (q (q (q (q (w 0x44075809d0092 0x30405383310406 0x4c01a803d12d6 0xd603881528027) (w 0x29c024863d0169 0x222c009886b0662 0xd609480348027 0x44c3d38b110f89)) (q (w 0x2763ee87d105f6 0x21ea053c10f0ff5 0x3941628139004a 0x2a2059c03d01d6) (w 0x2a616084c1125e 0x2d601e876f122d 0x1f84062c4050c69 0x21ac064c88f10ba))) (q (q (w 0x20ec05388128197 0x128439281570662 0x56c447803d1d0a 0x14ac1518d0e814f) (w 0x1a24104822f03e6 0x1f540358201080a 0x6ac36a803d1066 0x1c0c25087250182)) (q (w 0xe4440940cf88a2 0xe4440540dd8fc2 0x3a1406e410f8fb2 0x3c406740dd807a) (w 0x144c19880dd0592 0x3a1400a80030762 0x171400880a7007a 0x55416441138026)))) (q (q (q (w 0x45601e80c1038e 0x37408d889902a5 0x140738331022a 0x29c44780150226) (w 0x56008803d1d0a 0x17e008805f01a5 0x29e3f983970fb1 0x2cc435805f0191)) (q (w 0xf47428011002a 0x30443785bc802b 0x56c401405f807a 0x326306864f0556) (w 0x3260648bc30c19 0x19fc1af83b109d5 0xd4004800f0892 0x56c01e80eb1276))) (q (q (w 0x11ac06488c6801f 0x38240078d39056e 0x55c4c7805f02b6 0x304008875512a2) (w 0x102007c015007a 0x224c295826b0a46 0x1c943b783b907a2 0x1f2c0358201080a)) (q (w 0x208441687d30b82 0x4060881f103a 0x2ba42954001807a 0x1f5c02f840502aa) (w 0x3044228853132e 0x27dc6b44041807a 0x1d1c5458427044e 0x1274080860d1276)))))))) (q (q (q (q (q (q (q (w 0x21c4c7810f10d6 0x30406c81550a4e 0x4543e5876f007a 0x12fc3cf84cb0e96) (w 0x23e4033810280bf 0x62c3e740c981d6 0x34e431a84051ad2 0xb3408d80c910d6)) (q (w 0x11443b7805f014e 0x401e81150f96 0x2544447804109a2 0x382426880010eaa) (w 0x600a800f007a 0x333a007c15b0561 0x1faa020ccd10162 0xff42ee87f70162))) (q (q (w 0x4c0ad80410a36 0x55c198800f0942 0x35443e405f8002 0xcc4007805f0163) (w 0xf4704800102ae 0x10142ee87ce80bf 0x21ac69c863507fa 0x55444780c9014e)) (q (w 0xf41638009022e 0x5400887550026 0x1144250833100be 0x210425a80ce802b) (w 0x80420280ae814f 0x174404e835d00d6 0x1294020886b01b2 0x43c24e84a10e4a)))) (q (q (q (w 0x27601e85fb014e 0x542fd80a70162 0x17c0088001007a 0x601e8e090662) (w 0x21143f884570fad 0x1fe200ac03d0182 0x17e3f987cf0a5a 0x1fcc3fb83ef0ff1)) (q (w 0xab43af8058814f 0x1d6c3cb80b880b3 0x10c0b981d91cfe 0xdbc0c08153086a) (w 0x1ebc43d81170b0a 0x4c0ab80eb0012 0x85a021c03d058e 0x12042078a5b0776))) (q (q (w 0x1f64235851b028e 0x1d7c39288331a76 0x12843b78015055a 0x2be435803d1d0a) (w 0x17a058cc850739 0x2c4035840508aa 0x1dbc0998157015e 0x3a14265874b0942)) (q (w 0x1ebc05f886b007a 0x17e021803d058e 0x17c0ab8c4d0475 0x4c06081550086) (w 0x10e01e80110002 0x30c27c8525035d 0xa9c40b8201081e 0x2bc42c846b0a36))))) (q (q (q (q (w 0x20cc69d87f30fb2 0x5422887030e4a 0x3a1443584a10ede 0x13843ee405f807a) (w 0x3d2057c7df190a 0x17c035c0af00d6 0x1144435876f002a 0x42c08d80b30942)) (q (w 0x22640ba815302aa 0x39c0ab88ef1d0a 0xb1c021800b0eaa 0x5601e81330022) (w 0x2432021c4a102ed 0x26ac32d8abd04c2 0xaec1f0405f8026 0xa24113868a8163))) (q (q (w 0x2e0c4c7860d051e 0x139426e8b8f0162 0x94186810b011e 0x22643d7887b11f2) (w 0x4c06080eb01ca 0x3a140008011002a 0x1b439940b1807a 0x2bec1c2843308b2)) (q (w 0xfcc1d083651102 0x146c27a83bb0802 0xab43af874b08d6 0x21ac01e8e850996) (w 0x10c147805f093a 0x3a1433280491076 0x204a024c331007a 0x17c24e88910b26)))) (q (q (q (w 0x1244c7860d051e 0xf474280c10162 0x400a80110662 0x10c30186228093) (w 0x1f12021c28f0582 0xbec14482270b66 0x188c02c8813017e 0xf4742805f093a)) (q (w 0x124059886b0086 0xf474280150662 0xfc2021c0110002 0x1c0c47c826300ce) (w 0x5d449d82e501d6 0x287461a82a108a2 0xf44a88c4d1c12 0x10c00087550b0a))) (q (q (w 0x110434140498026 0x20c4424851704ae 0x16615687690182 0x98a02fc0c102c9) (w 0x17c128898f01f6 0x3ac046843500b2 0x96c2c2803d0182 0x10c00880490026)) (q (w 0x198a00ac001002a 0x4c01e80c104ee 0x44024825b002a 0xf470480010086) (w 0x223a009c8c50003 0xa7c3eb4015813a 0x21144cb884910aa 0x1fca021c03d0182)))))) (q (q (q (q (q (w 0x12842e0886302fe 0x554021803d016a 0x4009811d02ae 0x3c0ad80408087) (w 0x10c5fe801508d6 0x4c0088001023a 0x3e01e8e090662 0xf4704811d023d)) (q (w 0x4c198800f0002 0x2007c2d50003 0x53c0004011863a 0x260c33b820c8027) (w 0x1dbc44f87e10a7e 0x5642684a10f26 0x201ec2330001 0xc6400040418472))) (q (q (w 0x12617380008087 0x202cc12b0001 0xb84000405f824e 0x23608c800080db) (w 0x204ec1230001 0xbbc00040b185d6 0x2d617680008167 0x205cc6670001)) (q (w 0xba400040c385e6 0x33e33680008193 0x2069c23d0001 0x6d400040d585c6) (w 0x39618d800081bb 0x207ac95d0001 0x52400040fb9326 0x40e3e680008203)))) (q (q (q (w 0x2087c3470001 0x316400041138c0e 0x45e5d28000822b 0x208ccc250001) (w 0x25a4000411b869a 0x47e6da8000823b 0x2090c3170001 0x3e400041239632)) (q (w 0x496499800081f3 0x2093c8dd0001 0x27840004129865e 0x4c64c680008257) (w 0x2099c99d0001 0x43400041379216 0x4ee3db8000821b 0x2096c12d0001))) (q (q (w 0x23c400040a38146 0x2ee05d8000828f 0x2019c0330001 0x27d400041498796) (w 0x53e1848000829b 0x20a8c6210001 0x32740004027804e 0x146028800082b3)) (q (w 0x7120aec3e70001 0x25f4000400f801e 0x4d609a800082cf 0x20a0c1410001) (w 0x7d40004169854a 0x225c16c88148003 0x15fc402416b909e 0x20ba0b6c82d105e))))) (q (q (q (q (w 0x5de6a788250aba 0x5fe20f812f1015 0x21643ee80c510cd 0x60e27e85c8818b) (w 0x2ff40ad8d3908d5 0x21640c1880a8317 0x18e25380628307 0x29e05f80d7014e)) (q (w 0x10143fb815b0fb9 0x211420387d6831b 0x8d43f941919096 0x331c2e441939402) (w 0x203c5cd847e832b 0x1cbc0ca819790fe 0x265429f419988a2 0x68e0ee89d28337))) (q (q (w 0x6962df817b0a91 0x69e265893503e1 0x308a0b0c16103e5 0x18220d4c87f0816) (w 0x21ac4a5863503d2 0x2ea0d5c721105a 0x23a0d7c2bf0302 0x130419b80df0aca)) (q (w 0x10e0218bee811f 0x191c19f8e490a51 0xab448c852311be 0x1cbc28284a10f52) (w 0x37e30a85c108a2 0x37c29f8c1f0bb5 0x1704156891903ce 0x11ac37b8c0881bf)))) (q (q (q (w 0x17342cf8677001e 0x94c182886b041e 0x18f402d8bb70406 0x12843c984510e06) (w 0x61c0b788c0801f 0x6d602d828f0176 0x23820dec27d0191 0x5bc4f941bf883a)) (q (w 0x61e05d8bd7030e 0x33c02581670255 0x2405180cc8387 0x2edc17a80b1035a) (w 0x262c44e40a382ce 0xb0405d40b190fa 0x211412b8c78819b 0x71e074837c838b))) (q (q (w 0x240e5c3790589 0x4bc24e8060839b 0x18642b886d108e 0x56c03886fd02a5) (w 0x321a0e8c009025f 0x6b417a81a70c16 0x381c122814d016a 0x1fc62e815283a7)) (q (w 0x6b403381a683af 0x526059814903b3 0x71442741dd85ea 0x28041ae899883bf) (w 0x71435682db00ce 0x222c096810302a6 0x24643a6800901c6 0x716228872f055a))))))) (q (q (q (q (q (q (w 0x222c0f0c9950d59 0x1cbc0e280cf0366 0x87c04841c588a2 0xf34337858d006e) (w 0x1c041e2848b0876 0x100c3fe4037821e 0x5dc28f8193052e 0x43e0d98bfd124a)) (q (w 0x15406e8047006e 0x1c228872f029a 0xdc067810e806f 0x714038815302b6) (w 0x55c00884510e5e 0x215201bc86b038e 0x6ca023c8450b2e 0x222c096815703c2))) (q (q (w 0x43e228872f0012 0x5de1bd84250309 0x11e40978011021d 0x5c40dc4037806e) (w 0x4ac1ef814c821f 0x84011857082e3 0x86626803706fa 0xde03f89db02a5)) (q (w 0x1504643829310b9 0x6165118e07034e 0x154c31e814d035a 0x26f40644193800e) (w 0x299c0c2865b035a 0x26a444841858c7a 0x7fc0c28303093a 0x176c21082f5051e)))) (q (q (q (w 0xab40d989190c16 0x33c6338a231c0e 0x4401b80070326 0xde62680210aa6) (w 0x4640a981d90299 0xdc002837901d2 0x5da01bc0211c0e 0x74a08cc037189a)) (q (w 0x1ff2087c14d021e 0x223414b80d71452 0x2e042ed81530ae6 0x33c0d984251462) (w 0x4640018005021e 0x313401b84a10f26 0x8600880211c0e 0xde5db8c791401))) (q (q (w 0x2ff415689191116 0x96c06781b302ae 0x6b4029410f8022 0x30c00381d68233) (w 0x8402981ad029a 0x196a0bbc10f1c0e 0x4744de816f107e 0x3240eb8007030b)) (q (w 0x67c0d682f5051e 0x33c0d980530c16 0x381c010801102ee 0x4640a64177821e) (w 0x61406441199c0e 0x67c0d682f5051e 0x33c0d980530c16 0x381c0bb80050232))))) (q (q (q (q (w 0x860088021021e 0xab40b58919006d 0x1640468bfd0366 0x4401080378216) (w 0x3ac26b82bc8043 0xf94427410f80ce 0x3ac47c8067021e 0x7b410d411988a2)) (q (w 0x394c1e981750366 0x2d409481ad00aa 0x54c0ad80330186 0x2152061c15700e2) (w 0x47a094c84f002a 0xbd405980b501ba 0x30c7038129068a 0x1c0c39782ad1232))) (q (q (w 0xf7208fc11908a2 0x7cc50088731d76 0x86c1018bb7001e 0x1c40a9815b017e) (w 0xab448c826d02ae 0x3e01c84510e06 0x288c21088f503e5 0xdec0ba800f1c0e)) (q (w 0x47c06781410366 0x24640d785530012 0x4642288703055a 0x2022007c0210022) (w 0xa241478925008e 0x34c44580e1058e 0x381c03381ba8073 0x3c073837d02a6)))) (q (q (q (w 0x44228872f0072 0x15040f9400f8042 0x4a405d81b502ea 0x47c06182bf1c0e) (w 0xab448c81190012 0x114439780390e06 0x11e0088021001e 0x2ec460816f1579)) (q (w 0x24940a9828f0066 0xc3a061c15700e2 0x288c2108061036a 0x33c0d980090186) (w 0x24643a68119008e 0x11443978039055a 0xe60088021001e 0xaf44238191109d))) (q (q (w 0x54c1be80671c0e 0x4643a6803901ce 0x8400782ad08a2 0x8604780cc801f) (w 0x3e0088037001d 0x1f7201bc9370415 0xebc1d184311306 0x24643978bfd06ba)) (q (w 0x1144703815518ce 0x2fc37e8c4d055a 0x24088804b025e 0x3c008803710d6) (w 0xe66268c74806f 0x21bc3f8815f08d5 0x215400a815702b6 0x55c4ca40159116)))))) (q (q (q (q (q (w 0x11e44582030a7e 0x21ac20d8b9b1049 0x7040c78df480c3 0x5540d381f3008a) (w 0x1024030811b00ce 0x2464250886b1116 0x94c2288703055a 0x11c0a480cf008b)) (q (w 0x80c29f85db05ea 0x222c01c8015008f 0x560078011006e 0x541bb8a2f06a1) (w 0x10344454015801e 0x10c12280b505ea 0x249c3f540378172 0x249414b88030ffa))) (q (q (w 0x1860d185488073 0x20a401c81571c0e 0x44402581ad01b6 0xab448c8009029a) (w 0x20ba047c4510e5e 0x55c0ad80390ece 0x4744de8c72816b 0x18441440c38192)) (q (w 0xbd414780c3035a 0x2d4703860b033e 0x213404780cf0ffe 0xab422889190e5e) (w 0x18601b8015001e 0x44437e81551329 0x21340e8860b0012 0xde007803700c2)))) (q (q (q (w 0x1174006803b0e65 0x23b40428083071a 0x291c20484111306 0x1b5448c87030a22) (w 0xab422884a1034e 0x54c03380791c0e 0x36445809301c6 0x52442682f5176d)) (q (w 0x31740a980791c0e 0x222c00380b90226 0xec023884c8077 0x222c00a800f001a) (w 0xedc108400d806e 0x2f443f88279094e 0x114438882ad0ebe 0x10c1224037903e))) (q (q (w 0xda01dc0b90256 0xde425881f02f6 0x381c0cf81a508a5 0xdc414803902ae) (w 0x1144397814d035a 0x1dc1a583b2806f 0xda021c0cf0073 0x8c43580430076)) (q (w 0xb41d5807d01ae 0x540068003000a 0x3a4456400d801e 0x212412b85c8802b) (w 0x21fc183880e806f 0x5ac01b85c9176e 0x54435801117fa 0x164046810b001e))))) (q (q (q (q (w 0x492006c00d01ea 0x3ac0888009013e 0x2e41ea4015802e 0x2643eb403b801e) (w 0x21242db817d094e 0x11e423884f10aa 0xa0c0f681ad0191 0x2405d811102ea)) (q (w 0x16c07982f5051e 0x11443818017176e 0xab448c80471116 0xec00b81c3002a) (w 0x5c07a800d001e 0x364da800f001a 0x1a42a980c7085d 0x56c03f811a801f))) (q (q (w 0x3c4264017800e 0x315a01dc00d1116 0x12c00480e3027a 0x16c0374047819e) (w 0x36c626899118ea 0x68a030c111017e 0x5040f981a1101a 0x19c03c81550172)) (q (w 0x80c0a983290292 0x184004888b01c6 0x10ac48c870305ea 0x3402382ad08a2) (w 0x10aa023c84d0076 0x24445820303ba 0x1dda030c0cf0096 0x29dc2f286e31142)))) (q (q (q (w 0x5542ed81a11cbe 0x44409786fd1c0e 0x1a6156891910d6 0xca405c815b0089) (w 0x222c101805b0292 0x10ac17a80690012 0x34426804700c2 0xedc5ed40458076)) (q (w 0x53a023c2ad0ebe 0x3dc17a8879044e 0x1944023842b00b6 0x21ac69b89910086) (w 0x1f405f80d70046 0x114001802d0756 0x3f201dc00d0076 0x2443c88e70016))) (q (q (w 0x77c007842f112a 0x2282007c2ad1232 0x16c72f854505be 0x1512022c2ad1232) (w 0xab448c804511ce 0x56c20885e4808b 0x11e101805b0652 0x67c235815b1161)) (q (w 0x2c940238a7711ce 0x3d4426804507fa 0x164046809d001e 0x3401d810b00be) (w 0x28a01dcbed001f 0x2edc38182f500a2 0x3c01d80cf08a2 0x73c42b40459116))))))))) (q (q (q (q (q (q (q (w 0x154c063886310b2 0x3c0068119017a 0x11644580450076 0x22023c10f11f1) (w 0x2e4663405b81e6 0x23dc059886702ae 0x154c602838b020a 0x11ac47680bd07fa)) (q (w 0x1ec06c8d390a36 0xbd4023805b0222 0x11445db875f1232 0x1140e1800d055a) (w 0x73a02dc00f0076 0x21e443680bd0aa6 0x114402d8047112a 0xec02283d70386))) (q (q (w 0x114201dc00f001a 0xdf47038067057a 0xec0738153109a 0x95c28f403b801e) (w 0x72408640459662 0xb7c1688870808f 0x5fc69c815b1446 0x2740048203008e)) (q (w 0x234022800f00be 0x116006803b00b2 0x225443c88e701f9 0x164085804510be) (w 0x274004800b011a 0x2e006803b00be 0x2400580ed004d 0xec02f8059013a)))) (q (q (q (w 0x3792005c9b5001e 0x37941e9400d819e 0x33c0a6800900aa 0xee0398970801f) (w 0x11643a81790ff1 0x11e6fc85eb0fe5 0x1140bd8e9d04f1 0x11443888829008e)) (q (w 0x4e405f80db109a 0x3c0058c4d0076 0x192c2ce85b0808b 0xff46b5830708d2) (w 0x12843dc8bfd0a3e 0x14e56c8052808f 0x1fcc3e7840513dd 0x18c02dc04702aa))) (q (q (w 0x2e444882ad1232 0x213402981ad029a 0x4bc626823b10d6 0x2c00780450012) (w 0x2ff4220844e801f 0x2b40818113050e 0x2a340a58449087e 0x1fc04481570116)) (q (w 0x11600380e302a6 0x1fea030c12d001d 0x313401d886b00c6 0x3c00b804500c2) (w 0x1434455400f8016 0x1c4405f846b04aa 0x36c4c88c6708a2 0x54c626848f09ea))))) (q (q (q (q (w 0x1341e982f1026e 0x33c0a6800900aa 0x214c1fc87f0808b 0x11ac05b8ccf08fe) (w 0x264448b815717fa 0x114439782ad1232 0x2244023884c80c3 0x2e4030815502b6)) (q (w 0x116007804504b6 0x5c008812d00c1 0x202007c045001e 0xcf2022c86b1a72) (w 0x116435804502b6 0x140748cef0589 0x16c4484047819e 0x18c053837d109a))) (q (q (w 0xec156875f1232 0x33c05c8c4d0016 0x140b8804710d6 0x11202dc00f0006) (w 0x33c023805b0d0a 0x1400181710172 0x55c0c5400f801e 0x11e19e8916808b)) (q (w 0x147c22f864306a5 0x3c42f6860d010e 0x89c2908165076a 0x109c21d84f50286) (w 0xbc409b815905ea 0xd4027804d00a2 0x3ac47c8bed0012 0xd609680cf08f2)))) (q (q (q (w 0x34e406783b710d5 0x56405f80d90066 0xf4c07c805502a6 0x4b40678035073e) (w 0xc006839e806b 0x33c0968011006a 0x6f44f9400d801e 0x1340b284350246)) (q (w 0x6bc0108a1d0b0a 0x23e409c800915be 0x2ef40b9402181d6 0xfc03f8be10b0a) (w 0x1c069812504ba 0x23e4075800b0042 0x1f9c06f87d88043 0x114415e88910402))) (q (q (w 0x3ac09c8adf0aa6 0x32201ac06717da 0x2a740dc81730d2e 0x5c0928127148a) (w 0x8401a800701a6 0x31342e180eb11f2 0x2c007800d0022 0x2ff407f85de802f)) (q (w 0x32407281d503b6 0xcc4f8817301ba 0x1ac34487da8043 0x59c038884d10ba) (w 0x8452b82c102a6 0xa3c15a82bf08a2 0x4462682a1030e 0x5c005800f001a)))))) (q (q (q (q (q (w 0x2464023886a8043 0x5c0108045055a 0x1f6a00bc00d0022 0x176c10087d9015e) (w 0x2ec066884d051e 0xb140658c4d0542 0xdf40a9801f003a 0x4400b800501ce)) (q (w 0x36005800f001a 0x11da007c3fb0291 0x6fc0b9802f04ca 0xd6c3bc8e9b1512) (w 0x2402580570a3a 0xda4196848f01c6 0x56c20e841702a6 0x313463a815700f2))) (q (q (w 0x51c188835e802f 0x12c0b8810301c6 0x1054017401d819e 0x32406e838b02e6) (w 0x196c32f89bd0b22 0x1a2429f828f05ea 0xcb400487e10402 0x7e0718c4d18ea)) (q (w 0xb745c788ff13b5 0x5c12d884d003e 0x3400d800b0022 0x1f3c25b83f88037) (w 0x264442686890fce 0x5c00e80db0036 0x6e006800b0022 0x20a41f586c31111)))) (q (q (q (w 0x274c0648497093a 0x69c0f982f5035a 0x7e22887030a7e 0x1ffc004884d15b2) (w 0x19c0888c4d18ea 0xa4000402182a6 0x80419f87d3148e 0x7a014c4510e22)) (q (w 0x21344e38029120e 0x54c03380210012 0x5c00e801b0222 0x31d4228872f0022) (w 0x5e626800b001a 0x10c407d81971049 0x56c09583a3019e 0x4bc20b8c5d06ba))) (q (q (w 0x21ac228872f02ae 0x3174095401b817e 0x301200ec0cf0096 0x5541bf8bfd066a) (w 0x24dc156891906ae 0x754064401f81de 0x16442ef826f043a 0xd0c18a8bff0792)) (q (w 0xea45cc402186fe 0xff4010802f86aa 0x1c06880a513de 0x2464626803b003e) (w 0x4400d886b055a 0x3400e800b002e 0x30145fe80fe800f 0x121403d835d02aa))))) (q (q (q (q (w 0x2542c184310012 0xf5c2e181ab0682 0x2c25087a91232 0x1d7c00381a9097e) (w 0x44006801d055a 0x5c07780bf10d6 0x6c2a9801e8037 0x7400580170022)) (q (w 0x1224058401b801a 0x6c0688d391322 0x2fc00e80070352 0xab448c875f001a) (w 0x1e008801710d6 0x3a009c0130019 0x2840a2401b95b2 0x34ac010834301aa))) (q (q (w 0xff4017837f062a 0xec435816513de 0x66a00ec00b189a 0xc541a183c90b62) (w 0x2ff419a802f06fe 0x213400d801d02aa 0x2464626800b0076 0x240098011055a)) (q (w 0x1c088815300f2 0x17200dc00d002e 0x4ac00782270402 0x177a007c4bf0f3e) (w 0x25200ec1b704de 0x4240b6849d02c2 0xb3c100832902aa 0x89c02080a100ba)))) (q (q (q (w 0x16245f3801d0192 0x624633856b07da 0xd044e382f5001e 0x246462683d70aa6) (w 0x1144381872f055a 0x19c08884bf0f3e 0x1872007c15300f2 0x3c42689c70052)) (q (w 0x1e400980090036 0x1c088815300ce 0x21ac228872f0022 0x1e006800b002e) (w 0x3e0b880230085 0xc002807d005a 0x27ca003c00d000e 0x2e442c282810362))) (q (q (w 0x2f044394013943a 0x80410481050a7e 0x146c25b83fd081e 0x2f6c058804508d6) (w 0x11443af89190e5e 0x59200bcd39055a 0x1074064817301ca 0xc8402a82b5057e)) (q (w 0x4c1ab8359030e 0x1ec00880170066 0x2fc07580d913e2 0x340e18c4d0016) (w 0x45f64013800e 0xa340ba815300ce 0x4440b38289051e 0x2fec00680070026))))))) (q (q (q (q (q (w 0x72a000c00d000e 0x203a003c09d00b2 0x172443f800d85b2 0x3a4003401397fa) (w 0x26c0ce8412800f 0x21ac25f8d391322 0x31443e40178172 0x4ec1cd84f50b92)) (q (w 0x5c0ad89c705ea 0x114439780b902c6 0x5e4358829109a 0x5c0cc815b0a4d) (w 0x1c435884d1052 0x42c01d82ad1232 0x3d402c809d011a 0x1e626800b0002))) (q (q (w 0x26f41cd839518f9 0x1fec11a82f50276 0x5ca00dc0b902c6 0x58c00d82cb04ce) (w 0x89c61982748037 0x183417a813b0af6 0x114438889910ff6 0x97c00c401d8172)) (q (w 0x4cc098872302de 0x17ec17a849d0276 0x23400e815b138e 0x3a402c84510e5e) (w 0x58c02f81b90172 0x213407a809d0036 0x6602c808d1052 0xc4a006c5c70019)))) (q (q (q (w 0x11ac24e800d084e 0x3d400c8bfd1122 0x42c02c808d109a 0x78c1dc8738801b) (w 0x18341a28291188a 0x21d200cc4510e5e 0x15cc27a86d70b92 0x4ec098865f0736)) (q (w 0x128c24f801905ea 0x56c02985fb093a 0x1e040c180630ff6 0x5c0b180b9097e) (w 0x56c02981ad1052 0x213443580630ff6 0x2134006886b0026 0x234085800b000e))) (q (q (w 0x1e0008059013a 0x16402f80eb0399 0x654407400d813a 0x1834205830710d6) (w 0x3442682a108d6 0x4409f8bfd051e 0x23402f810b0016 0x1c0008059013a)) (q (w 0x3424285400d989a 0xfd200bc1350b52 0xe0c391868f195a 0xf40368049021a) (w 0x1641628025051a 0x3ac04e805f0012 0x5c10981648033 0x2c00c81350152))))) (q (q (q (q (w 0x1b40248371011a 0x1641628025051a 0x3ac04e805f0012 0x21344ca860c802f) (w 0x24086828f002e 0x404e808d00be 0x632006c00d000e 0x21ac2e48183094e)) (q (w 0xab448c85450a86 0xc410c8090802f 0xff429e85fb00ea 0x1f8c032886b05a2) (w 0x2e409a81b902d2 0x5c27a8bfd02a2 0x2c003800d01ea 0x164046805f0216))) (q (q (w 0x3d400040078002 0x5e1d98076801b 0x3403e83750071 0x1c000805900be) (w 0xddc20a8016800f 0x44009400d8692 0x234085886b006e 0x6003800100b2)) (q (w 0x31d421640079c12 0x4e0038001189a 0x12c44881630371 0xbd443b8615022a) (w 0xac1618097116e 0xec4f5888f094a 0x31342168829109a 0x16fc005801310d6)))) (q (q (q (w 0x4e00380010b82 0xb4c0b281b90241 0x4940c08107148a 0x240ae8117024e) (w 0x3ac47c811100f2 0x1a4469e4009802a 0x224404b80ab093a 0x21ac43b80111d7e)) (q (w 0x4c004842d0386 0x42e085bf0016 0x9c0074009800e 0x1403e802d0756) (w 0xe00380090006 0x3d403e800d0859 0x1c001805f00b2 0x404060800b0002))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h61 h79 h80 h87 h95 h112 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u23 := (R (R (R Z4029 u53 53) u87 87) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3938,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u23 Z1190 23),(R u48 Z2016 48),Z2955⟩,⟨⟨Z353,(R (R Z4153 u53 53) u117 117),Z353,Z353⟩,Z1375,(R Z2193 u59 59),Z3209⟩,⟨(R u80 Z598 80),Z1512,(R u48 Z2342 48),Z3542⟩,⟨Z952,Z1799,(R Z2670 u50 50),Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1231 u87 87),Z2056,(R Z2991 u50 50)⟩,⟨(R u65 Z440 65),Z1406,Z2226,(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨Z654,Z1539,(R Z2381 u112 112),Z3602⟩,⟨(R u82 Z1007 82),Z1852,Z2768,Z3840⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1277,Z2096,Z3086⟩,⟨Z515,Z1430,Z2259,Z3324⟩,⟨(R u80 Z701 80),Z1628,(R u48 (R Z2457 u16 16) 48),Z3651⟩,⟨(R u18 Z1081 18),(R u34 Z1922 34),(R u63 (R u23 Z2826 23) 63),Z3880⟩⟩,⟨⟨⟨Z293,Z4111,Z293,Z293⟩,(R u82 Z1323 82),(R u34 Z2132 34),(R Z3123 u128 128)⟩,⟨(R u79 Z550 79),Z1479,Z2319,Z3456⟩,⟨(R u80 Z814 80),Z1754,(R Z2619 u59 59),Z3724⟩,⟨(R u23 Z1130 23),Z1979,(R (R Z2910 u119 119) u128 128),(R (R Z3913 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3946,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1199,(R u48 Z2025 48),(R Z2959 u123 123)⟩,⟨⟨(R u80 Z387 80),Z4157,(R u80 Z387 80),(R u80 Z387 80)⟩,(R (R Z1390 u95 95) u123 123),Z2198,Z3222⟩,⟨Z615,Z1519,Z2354,Z3574⟩,⟨(R (R Z969 u81 81) u87 87),(R u34 Z1811 34),Z2680,Z3799⟩⟩,⟨⟨⟨Z158,(R (R Z4045 u53 53) u117 117),Z158,Z158⟩,Z1239,Z2065,Z2997⟩,⟨(R u65 Z449 65),Z1412,Z2231,(R u63 Z3266 63)⟩,⟨(R u79 Z659 79),Z1549,(R u63 (R u48 Z2390 48) 63),Z3616⟩,⟨(R u82 Z1012 82),Z1880,Z2794,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4069,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1287 u81 81),Z2103,(R Z3093 u59 59)⟩,⟨Z522,Z1439,(R Z2271 u112 112),Z3333⟩,⟨(R u80 (R u79 Z752 79) 80),(R u80 Z1644 80),(R u48 (R Z2461 u16 16) 48),Z3683⟩,⟨(R u18 Z1088 18),(R u98 Z1937 98),Z2869,Z3884⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4118,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1332 82),(R u98 Z2151 98),(R u127 Z3162 127)⟩,⟨(R u79 Z556 79),(R Z1494 u95 95),Z2323,Z3491⟩,⟨(R u18 Z894 18),Z1777,(R (R Z2641 u119 119) u123 123),Z3739⟩,⟨(R u23 Z1142 23),Z1985,Z2921,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3955,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1223,(R u48 Z2031 48),(R Z2964 u123 123)⟩,⟨⟨Z402,(R (R Z4161 u53 53) u117 117),Z402,Z402⟩,Z1395,(R Z2217 u123 123),(R Z3227 u128 128)⟩,⟨Z627,Z1528,Z2364,Z3579⟩,⟨(R u18 Z974 18),(R u98 Z1827 98),Z2691,Z3817⟩⟩,⟨⟨⟨Z173,Z4050,Z173,Z173⟩,(R Z1259 u17 17),Z2076,Z3007⟩,⟨(R Z483 u2 2),Z1421,(R u48 Z2240 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z669,(R u63 Z1557 63),(R u127 Z2420 127),Z3620⟩,⟨(R u23 Z1037 23),(R (R Z1901 u97 97) u117 117),(R (R Z2801 u114 114) u117 117),Z3863⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4076,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),(R Z2112 u97 97),Z3112⟩,⟨(R u79 Z539 79),Z1444,Z2276,Z3341⟩,⟨(R u79 Z761 79),(R u34 Z1719 34),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3691⟩,⟨(R u82 Z1107 82),(R u98 Z1948 98),Z2883,Z3896⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4122,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1344,(R u98 Z2158 98),Z3177⟩,⟨Z565,Z1498,Z2327,Z3498⟩,⟨(R u82 Z910 82),Z1781,(R (R Z2646 u119 119) u123 123),Z3759⟩,⟨(R u23 Z1153 23),(R Z2005 u119 119),(R (R Z2935 u59 59) u61 61),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1227,Z2043,Z2969⟩,⟨⟨(R u1 Z420 1),Z4165,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1401,(R Z2221 u123 123),(R u63 Z3236 63)⟩,⟨(R u79 Z647 79),Z1533,(R Z2376 u112 112),Z3591⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),(R Z2697 u114 114),Z3831⟩⟩,⟨⟨⟨Z194,Z4059,Z194,Z194⟩,Z1267,(R Z2089 u33 33),(R Z3016 u114 114)⟩,⟨(R Z509 u66 66),Z1426,Z2252,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z688,(R u63 (R u23 Z1568 23) 63),(R u127 (R u79 Z2427 79) 127),Z3639⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R u34 Z1910 34),(R u63 Z2814 63),Z3873⟩⟩,⟨⟨⟨Z276,Z4104,Z276,Z276⟩,(R u18 Z1306 18),(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u79 Z544 79),(R Z1469 u61 61),(R Z2302 u61 61),Z3417⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1739 98),Z2604,Z3718⟩,⟨(R u82 Z1115 82),Z1961,Z2904,Z3906⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4129,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1366 u59 59),Z2170,(R Z3198 u61 61)⟩,⟨(R Z587 u16 16),Z1502,(R u48 Z2331 48),Z3536⟩,⟨(R u23 Z934 23),Z1792,Z2655,Z3763⟩,⟨(R u23 Z1184 23),(R Z2009 u119 119),Z2945,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3939,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1191 23),(R u48 Z2019 48),Z2956⟩,⟨⟨(R Z377 u16 16),Z4154,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1381,(R Z2195 u59 59),Z3210⟩,⟨Z600,Z1513,(R u48 Z2343 48),Z3543⟩,⟨Z963,(R u34 Z1800 34),(R Z2671 u50 50),Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1232 u87 87),(R Z2059 u112 112),Z2992⟩,⟨(R u65 Z443 65),Z1407,(R u48 Z2228 48),(R u127 Z3255 127)⟩,⟨(R u79 Z656 79),Z1541,Z2382,Z3613⟩,⟨(R u82 Z1009 82),Z1854,(R (R Z2776 u50 50) u53 53),Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1282 u81 81),Z2097,Z3087⟩,⟨Z516,Z1433,Z2265,Z3325⟩,⟨(R u80 Z713 80),(R Z1629 u16 16),(R u48 (R Z2458 u16 16) 48),Z3661⟩,⟨(R u18 Z1082 18),(R u34 Z1924 34),Z2859,Z3881⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4112,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1325 82),(R u34 Z2134 34),(R u127 Z3151 127)⟩,⟨(R u79 Z551 79),Z1480,Z2320,Z3458⟩,⟨(R u80 Z815 80),Z1763,Z2624,Z3726⟩,⟨(R u23 Z1132 23),Z1982,(R Z2911 u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,Z1200,(R u48 Z2026 48),(R Z2960 u123 123)⟩,⟨⟨(R u80 Z388 80),(R (R Z4158 u53 53) u117 117),(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1392 u95 95) u123 123),Z2200,(R Z3224 u128 128)⟩,⟨Z618,Z1520,Z2361,Z3575⟩,⟨Z970,(R u34 Z1813 34),Z2681,Z3800⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,Z1247,Z2067,Z2998⟩,⟨(R u65 Z450 65),Z1413,Z2233,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u79 Z660 79),Z1550,(R u63 Z2394 63),Z3617⟩,⟨Z1021,Z1882,Z2795,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4073,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1288,Z2106,(R Z3094 u59 59)⟩,⟨Z528,Z1440,(R Z2272 u112 112),Z3335⟩,⟨(R u80 (R u79 Z754 79) 80),(R u80 Z1646 80),Z2488,Z3684⟩,⟨(R u18 Z1089 18),(R u98 Z1938 98),Z2878,Z3885⟩⟩,⟨⟨⟨(R u23 Z310 23),(R (R Z4119 u53 53) u117 117),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1337,(R u98 Z2152 98),(R u127 Z3163 127)⟩,⟨(R u79 Z557 79),(R Z1495 u95 95),Z2324,Z3493⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1778,(R (R Z2642 u119 119) u123 123),Z3745⟩,⟨(R u23 Z1145 23),Z1989,Z2922,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3956 u53 53) u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1224,Z2034,Z2965⟩,⟨⟨Z406,Z4162,Z406,Z406⟩,Z1397,Z2218,(R Z3229 u128 128)⟩,⟨Z628,Z1529,Z2365,Z3582⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),Z2693,Z3826⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4053,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1262,Z2080,Z3010⟩,⟨Z491,Z1423,(R u48 Z2241 48),(R u63 Z3271 63)⟩,⟨Z671,(R u63 Z1560 63),(R u127 Z2422 127),Z3632⟩,⟨(R (R Z1048 u17 17) u53 53),(R (R Z1903 u97 97) u117 117),(R (R Z2802 u114 114) u117 117),Z3864⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4077,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),(R Z2114 u97 97),Z3113⟩,⟨Z541,Z1446,(R Z2297 u61 61),Z3357⟩,⟨(R (R u79 Z776 79) u95 95),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z3697⟩,⟨(R u82 Z1109 82),(R u98 Z1950 98),Z2884,Z3901⟩⟩,⟨⟨⟨Z330,Z4123,Z330,Z330⟩,Z1349,(R u98 Z2160 98),Z3195⟩,⟨Z575,(R Z1499 u95 95),Z2328,Z3517⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1789,Z2647,Z3760⟩,⟨(R u23 Z1154 23),Z2006,(R (R Z2938 u59 59) u61 61),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3960,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1228,Z2044,Z2972⟩,⟨⟨(R u1 Z421 1),Z4166,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1402,(R Z2222 u123 123),(R u63 Z3244 63)⟩,⟨(R u79 Z648 79),Z1534,(R Z2377 u112 112),Z3593⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),(R Z2699 u114 114),Z3833⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4060 u53 53) u117 117),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1268,Z2091,(R Z3017 u114 114)⟩,⟨(R Z510 u66 66),Z1427,Z2253,Z3317⟩,⟨Z690,(R u63 (R u23 Z1571 23) 63),(R u127 (R u79 Z2428 79) 127),Z3641⟩,⟨(R (R Z1074 u81 81) u117 117),(R u34 Z1916 34),(R u63 (R u23 Z2815 23) 63),Z3874⟩⟩,⟨⟨⟨Z277,Z4108,Z277,Z277⟩,(R u82 Z1316 82),(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 Z545 79),(R Z1470 u61 61),Z2303,Z3422⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2606,Z3719⟩,⟨(R u82 Z1120 82),Z1964,(R (R Z2906 u119 119) u128 128),Z3907⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4130,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1367 u59 59),Z2172,(R Z3200 u61 61)⟩,⟨(R Z588 u16 16),Z1503,(R u48 Z2332 48),Z3538⟩,⟨(R u23 Z935 23),(R Z1794 u97 97),Z2656,Z3764⟩,⟨(R u23 Z1186 23),(R Z2010 u119 119),Z2946,(R (R Z3935 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1192 23),(R u48 Z2020 48),Z2957⟩,⟨⟨(R Z378 u16 16),Z4155,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1388 u95 95),(R Z2196 u59 59),Z3211⟩,⟨(R u80 Z604 80),Z1515,(R u48 Z2344 48),Z3553⟩,⟨(R (R Z964 u81 81) u87 87),(R u34 Z1802 34),Z2678,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1233 u87 87),(R Z2063 u112 112),Z2994⟩,⟨(R u65 Z446 65),Z1410,(R u48 Z2229 48),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u79 Z657 79),Z1545,(R u63 (R u48 Z2385 48) 63),Z3614⟩,⟨(R u82 Z1010 82),Z1867,(R (R Z2778 u50 50) u53 53),Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4067,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1285 u81 81),Z2100,Z3091⟩,⟨Z520,Z1436,Z2269,Z3327⟩,⟨Z722,(R Z1630 u16 16),(R u48 (R Z2459 u16 16) 48),Z3670⟩,⟨(R u18 Z1083 18),(R u98 Z1932 98),Z2865,Z3882⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4113,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1328 82),(R u98 Z2145 98),(R u127 Z3153 127)⟩,⟨Z554,Z1490,Z2321,Z3488⟩,⟨(R (R u80 Z829 80) u112 112),Z1764,Z2630,Z3733⟩,⟨(R u23 Z1133 23),Z1983,Z2912,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3950,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1202,(R u48 Z2028 48),(R Z2961 u123 123)⟩,⟨⟨(R u80 Z390 80),(R (R Z4159 u53 53) u117 117),(R u80 Z390 80),(R u80 Z390 80)⟩,(R (R Z1393 u95 95) u123 123),Z2205,(R Z3225 u128 128)⟩,⟨Z625,Z1525,Z2362,Z3577⟩,⟨(R u18 Z971 18),(R u34 Z1814 34),Z2682,Z3813⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4048,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1248,Z2070,Z3003⟩,⟨(R u65 Z452 65),Z1414,(R u48 Z2235 48),(R u63 Z3268 63)⟩,⟨Z663,Z1551,(R u63 Z2396 63),Z3618⟩,⟨Z1023,Z1893,Z2799,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4074 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1290 18),Z2109,(R Z3096 u59 59)⟩,⟨Z532,Z1441,(R Z2274 u112 112),Z3337⟩,⟨(R u80 (R u79 Z755 79) 80),(R u80 Z1649 80),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3686⟩,⟨(R u18 Z1094 18),(R u98 Z1942 98),Z2880,Z3886⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4120,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1341,(R u98 Z2154 98),(R u127 Z3166 127)⟩,⟨Z558,(R Z1496 u95 95),Z2325,Z3495⟩,⟨(R u82 Z906 82),Z1779,(R Z2644 u123 123),Z3756⟩,⟨(R u23 Z1151 23),Z1991,(R (R Z2933 u59 59) u61 61),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1225,Z2040,Z2966⟩,⟨⟨(R u1 Z415 1),Z4163,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1399,(R Z2219 u123 123),(R u63 Z3234 63)⟩,⟨(R u79 Z645 79),Z1530,Z2374,Z3587⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),(R Z2694 u114 114),Z3829⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4054,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1264,Z2083,(R Z3013 u114 114)⟩,⟨(R Z506 u66 66),Z1424,(R u48 Z2242 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z677,(R u63 (R u23 Z1562 23) 63),(R u127 (R u79 Z2424 79) 127),Z3633⟩,⟨Z1057,Z1905,(R (R Z2804 u114 114) u117 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4078,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1302 18),(R Z2115 u97 97),Z3117⟩,⟨Z542,Z1447,(R Z2299 u61 61),Z3397⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1735 98),Z2598,Z3704⟩,⟨(R u82 Z1113 82),Z1955,Z2897,Z3902⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1363 u59 59),(R u98 Z2163 98),Z3196⟩,⟨Z581,Z1500,Z2329,Z3524⟩,⟨Z917,Z1790,Z2652,Z3761⟩,⟨(R u23 Z1155 23),(R Z2007 u119 119),Z2943,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1229 u87 87),Z2047,(R Z2989 u50 50)⟩,⟨⟨(R u1 Z423 1),Z4167,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1403,Z2223,(R u63 Z3245 63)⟩,⟨Z651,Z1535,(R Z2378 u112 112),Z3595⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),Z2753,Z3835⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4061,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1273,Z2093,Z3071⟩,⟨(R Z511 u66 66),Z1428,Z2257,Z3318⟩,⟨(R Z694 u16 16),Z1606,(R u48 Z2446 48),Z3642⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),(R u34 Z1917 34),(R u63 Z2823 63),Z3875⟩⟩,⟨⟨⟨Z281,(R (R Z4109 u53 53) u117 117),Z281,Z281⟩,(R u82 Z1319 82),(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨Z546,(R Z1471 u61 61),Z2309,Z3437⟩,⟨(R u80 (R u79 Z809 79) 80),Z1746,(R Z2615 u59 59),Z3721⟩,⟨(R u82 Z1121 82),Z1965,(R (R Z2907 u119 119) u128 128),Z3908⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4131,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1369,(R Z2191 u59 59),(R Z3201 u61 61)⟩,⟨(R Z590 u16 16),Z1504,(R u48 Z2333 48),Z3539⟩,⟨(R Z941 u17 17),(R Z1795 u97 97),Z2664,Z3765⟩,⟨(R u23 Z1187 23),Z2011,Z2947,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1197,Z2021,Z2958⟩,⟨⟨(R Z379 u16 16),Z4156,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1389 u95 95) u123 123),Z2197,Z3221⟩,⟨(R u80 Z610 80),Z1516,(R u48 Z2345 48),Z3572⟩,⟨(R (R Z966 u81 81) u87 87),(R u34 Z1810 34),Z2679,Z3794⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,Z1235,Z2064,Z2995⟩,⟨(R u65 Z447 65),Z1411,(R u48 Z2230 48),(R u63 Z3265 63)⟩,⟨(R u79 Z658 79),Z1546,(R u63 (R u48 Z2388 48) 63),Z3615⟩,⟨(R u82 Z1011 82),(R (R Z1875 u33 33) u53 53),Z2793,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4068,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1286 u81 81),Z2102,(R Z3092 u59 59)⟩,⟨Z521,Z1438,(R Z2270 u112 112),Z3328⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z1631 u16 16),(R u48 (R Z2460 u16 16) 48),Z3680⟩,⟨(R u18 Z1087 18),(R u98 Z1936 98),Z2866,Z3883⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,(R u82 Z1329 82),(R u98 Z2148 98),(R u127 Z3154 127)⟩,⟨(R u79 Z555 79),Z1492,Z2322,Z3489⟩,⟨(R u18 Z890 18),(R Z1769 u33 33),Z2636,Z3735⟩,⟨(R u23 Z1136 23),Z1984,Z2920,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1222,(R u48 Z2029 48),(R Z2962 u123 123)⟩,⟨⟨(R u80 Z396 80),(R (R Z4160 u53 53) u117 117),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1394,Z2211,(R Z3226 u128 128)⟩,⟨Z626,Z1527,Z2363,Z3578⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),Z2690,Z3816⟩⟩,⟨⟨⟨Z172,Z4049,Z172,Z172⟩,(R Z1256 u17 17),Z2074,Z3004⟩,⟨Z455,Z1418,(R u48 Z2236 48),(R u63 Z3269 63)⟩,⟨Z664,Z1552,(R u63 Z2399 63),Z3619⟩,⟨(R u23 Z1025 23),(R (R Z1899 u97 97) u117 117),(R (R Z2800 u114 114) u117 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4075,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1293 18),(R Z2111 u97 97),Z3111⟩,⟨(R Z533 u15 15),Z1442,(R Z2275 u112 112),Z3339⟩,⟨(R u80 (R u79 Z757 79) 80),(R (R Z1654 u95 95) u128 128),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3688⟩,⟨(R u82 Z1103 82),(R u98 Z1943 98),Z2881,Z3895⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4121,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1342,(R u98 Z2157 98),(R Z3175 u117 117)⟩,⟨Z562,(R Z1497 u95 95),Z2326,Z3496⟩,⟨(R u82 Z907 82),Z1780,(R (R Z2645 u119 119) u123 123),Z3758⟩,⟨(R u23 Z1152 23),Z1997,(R (R Z2934 u59 59) u61 61),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1226,Z2041,Z2968⟩,⟨⟨(R u1 Z417 1),Z4164,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1400,(R Z2220 u123 123),(R u63 Z3235 63)⟩,⟨(R u79 Z646 79),Z1532,Z2375,Z3589⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),(R Z2696 u114 114),Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4055,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1265,(R Z2086 u33 33),(R Z3015 u114 114)⟩,⟨(R Z507 u66 66),Z1425,Z2247,(R u63 Z3273 63)⟩,⟨Z678,(R u63 Z1566 63),(R u127 Z2425 127),Z3635⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R u34 Z1906 34),(R u63 Z2811 63),Z3868⟩⟩,⟨⟨⟨Z244,Z4103,Z244,Z244⟩,(R u18 Z1303 18),(R Z2116 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z543 79),Z1452,(R Z2300 u61 61),Z3399⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1736 98),Z2601,Z3716⟩,⟨(R u82 Z1114 82),Z1958,Z2898,Z3903⟩⟩,⟨⟨⟨Z333,(R (R Z4128 u53 53) u117 117),Z333,Z333⟩,(R Z1364 u59 59),Z2166,Z3197⟩,⟨Z585,Z1501,(R u48 Z2330 48),Z3525⟩,⟨(R u23 Z922 23),Z1791,Z2654,Z3762⟩,⟨Z1182,(R Z2008 u119 119),Z2944,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1230 u87 87),Z2053,(R Z2990 u50 50)⟩,⟨(R u1 Z426 1),Z1404,(R u48 Z2224 48),(R u63 Z3246 63)⟩,⟨Z653,Z1536,(R Z2379 u112 112),Z3596⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),Z2767,Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1274,Z2094,Z3085⟩,⟨Z512,Z1429,Z2258,Z3320⟩,⟨(R Z695 u16 16),Z1617,(R u48 Z2456 48),Z3644⟩,⟨Z1076,(R u34 Z1918 34),(R u63 (R u23 Z2824 23) 63),Z3878⟩⟩,⟨⟨⟨Z289,Z4110,Z289,Z289⟩,(R u82 Z1322 82),(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z548,(R Z1473 u61 61),Z2311,Z3439⟩,⟨(R u80 (R u79 Z811 79) 80),Z1751,(R Z2616 u59 59),Z3722⟩,⟨Z1126,Z1970,(R (R Z2909 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R Z349 u87 87),Z4132,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1370,Z2192,Z3208⟩,⟨(R u80 Z597 80),Z1510,(R u48 Z2341 48),Z3540⟩,⟨Z951,(R Z1796 u97 97),Z2665,Z3774⟩,⟨(R u23 Z1188 23),(R u48 Z2013 48),Z2948,Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
