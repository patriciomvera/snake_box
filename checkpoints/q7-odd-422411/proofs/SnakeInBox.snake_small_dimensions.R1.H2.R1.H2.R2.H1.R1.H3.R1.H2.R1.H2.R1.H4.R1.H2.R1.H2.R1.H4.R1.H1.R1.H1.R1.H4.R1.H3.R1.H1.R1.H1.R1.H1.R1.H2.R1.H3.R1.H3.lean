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
private def s2526287 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 178126521466952) (lf 13872528070709319761976) (lf 141838208024582)) (node (lf 12282159251) (lf 14027448525) (lf 3424567) (lf 12282159251)) (node (lf 102266259734699) (lf 16711885001) (lf 3416479) (lf 102266259734699)) (node (lf 16443187381) (lf 1117020816129196200) (lf 2064508) (lf 16443187381))) (node (node (lf 2885787659) (lf 1035941177416278150) (lf 2072701) (lf 2885787659)) (node (lf 14698373275) (lf 133604958691475) (lf 3342661) (lf 14698373275)) (node (lf 1433647) (lf 8389369941) (lf 131953073193006) (lf 1433647)) (node (lf 101167352037526) (lf 7449927759) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13691617421) (lf 120410282221707) (lf 1720445433782452286) (lf 13691617421)) (node (lf 30239724199943) (lf 14832836821) (lf 3539291) (lf 30239724199943)) (node (lf 401455) (lf 23757373539) (lf 126456320278586) (lf 401455)) (node (lf 11584834534455804051498) (lf 1666395641519816786) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 10403111059) (lf 1695823) (lf 3424537) (lf 10403111059)) (node (lf 3825606697) (lf 118211661586583) (lf 3391859) (lf 3825606697)) (node (lf 102816619602099) (lf 1908841) (lf 136353804124246) (lf 102816619602099)) (node (lf 8389107771) (lf 13724936103172250435636) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 9799024774) (lf 14228750536) (lf 136904835801273) (lf 9799024774)) (node (lf 14429642887) (lf 16174948559) (lf 3391803) (lf 14429642887)) (node (lf 1417261) (lf 12765570287955625000986) (lf 3383707) (lf 1417261)) (node (lf 1499191) (lf 68727060930605) (lf 136355683172466) (lf 1499191))) (node (node (lf 11476787339) (lf 14027399367) (lf 14020102025498824769596) (lf 11476787339)) (node (lf 1269911) (lf 1089990970954121427) (lf 3457359) (lf 1269911)) (node (lf 97318524510375) (lf 16980353237) (lf 102266795671606) (lf 97318524510375)) (node (lf 3825655849) (lf 111225898279995991998988336) (lf 3825655849) (lf 3825655849))) (node (node (lf 13892706443) (lf 119860459298954) (lf 1056889) (lf 13892706443)) (node (lf 100617059377319) (lf 14832803989) (lf 3228003) (lf 100617059377319)) (node (lf 7583703081) (lf 1892455) (lf 138550948364346) (lf 7583703081)) (node (lf 12685107379) (lf 16443662563) (lf 12685107379) (lf 12685107379))) (node (node (lf 14161240211) (lf 114912858300559) (lf 3178789) (lf 14161240211)) (node (lf 15637749927) (lf 118211594469526) (lf 3309941) (lf 15637749927)) (node (lf 102816619585683) (lf 13282160193960348811304) (lf 131956025983066) (lf 102816619585683)) (node (lf 138551150198956) (lf 139104933028053) (lf 138551150198956) (lf 138551150198956)))) (node (node (node (lf 10134610055) (lf 127007486189767) (lf 136904768684216) (lf 10134610055)) (node (lf 1261056277933637652) (lf 1728595) (lf 3375425) (lf 1261056277933637652)) (node (lf 11879686315) (lf 14832853203) (lf 3506559) (lf 11879686315)) (node (lf 101717107957927) (lf 132507057627309) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13624500363) (lf 15638077641) (lf 139104664527069) (lf 13624500363)) (node (lf 160532187676712) (lf 1089990970954113170) (lf 3408215) (lf 160532187676712)) (node (lf 792729753094504590) (lf 6376087631) (lf 126456051843126) (lf 792729753094504590)) (node (lf 466985) (lf 132506789224625) (lf 466985) (lf 466985))) (node (node (lf 113811198697607) (lf 14027432139) (lf 3219847) (lf 113811198697607)) (node (lf 100617059360903) (lf 12617996333166656897094) (lf 3211625) (lf 100617059360903)) (node (lf 97318457409704) (lf 128108608643271) (lf 1687630) (lf 97318457409704)) (node (lf 12550824091) (lf 16309182643) (lf 12550824091) (lf 12550824091))) (node (node (lf 434197) (lf 936862535504150670) (lf 3162407) (lf 434197)) (node (lf 1400875) (lf 5973401673) (lf 3408249) (lf 1400875)) (node (lf 1089971177462849682) (lf 136904835915977) (lf 1884262) (lf 1089971177462849682)) (node (lf 4228309039) (lf 1117027414004367540) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 13355901063) (lf 118211393151111) (lf 1990875) (lf 13355901063)) (node (lf 12550627475) (lf 133605092925651) (lf 3522881) (lf 12550627475)) (node (lf 11879686285) (lf 14698504347) (lf 113261375242286) (lf 11879686285)) (node (lf 828762948696850582) (lf 138554371571884) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 368653) (lf 50033081278475) (lf 1056831) (lf 368653)) (node (lf 12081004712) (lf 14564368595) (lf 3539287) (lf 12081004712)) (node (lf 96218677297294) (lf 1810641) (lf 136351656640566) (lf 96218677297294)) (node (lf 101717040857256) (lf 132506722107568) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 3422740499) (lf 15906513101) (lf 3482023) (lf 3422740499)) (node (lf 819750800968704134) (lf 12617996332616565440534) (lf 3375473) (lf 819750800968704134)) (node (lf 1466419) (lf 1044962122311188646) (lf 138552290541646) (lf 1466419)) (node (lf 4094124085) (lf 68727597867123) (lf 4094124085) (lf 4094124085))) (node (node (lf 14228553877) (lf 113813011087502) (lf 3408175) (lf 14228553877)) (node (lf 102816082665643) (lf 14564384969) (lf 3539321) (lf 102816082665643)) (node (lf 12685058227) (lf 136904835670185) (lf 138553901154406) (lf 12685058227)) (node (lf 1441222253663977528) (lf 66528306077785) (lf 1441222253663977528) (lf 1441222253663977528))))) (node (node (node (node (lf 1138823) (lf 1679561) (lf 136905641238745) (lf 1138823)) (node (lf 14429642899) (lf 132505178595533) (lf 3506487) (lf 14429642899)) (node (lf 95669055742090) (lf 1117012018962530504) (lf 3441021) (lf 95669055742090)) (node (lf 12685058197) (lf 1117024664621220008) (lf 133057014022256) (lf 12685058197))) (node (node (lf 2885902347) (lf 1035945575462789254) (lf 68727329366077) (lf 2885902347)) (node (lf 981886983751221386) (lf 133605361377491) (lf 3342667) (lf 981886983751221386)) (node (lf 26941189349415) (lf 14832853205) (lf 133052584837166) (lf 26941189349415)) (node (lf 100617260679318) (lf 7449927727) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1171471) (lf 120410416439435) (lf 8658067577) (lf 1171471)) (node (lf 56628540203047) (lf 16443449557) (lf 3318163) (lf 56628540203047)) (node (lf 7583703087) (lf 23757471843) (lf 1523770) (lf 7583703087)) (node (lf 11584834534455804051482) (lf 1666395641519816754) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 12013723795) (lf 100949364644900102929432590) (lf 3522841) (lf 12013723795)) (node (lf 7046832169) (lf 118761685926086) (lf 3424627) (lf 7046832169)) (node (lf 100617462112403) (lf 66528037642343) (lf 138552827412566) (lf 100617462112403)) (node (lf 1024061) (lf 139104933028083) (lf 1024061) (lf 1024061)))) (node (node (node (lf 1105927) (lf 1630279) (lf 136905574121688) (lf 1105927)) (node (lf 14429905047) (lf 16174948557) (lf 3506491) (lf 14429905047)) (node (lf 3288703019) (lf 12765570287955624935450) (lf 3408255) (lf 3288703019)) (node (lf 11437260579666835947558) (lf 1639371844329504812) (lf 138554706460786) (lf 11437260579666835947558))) (node (node (lf 13624270987) (lf 14564270279) (lf 14020102025498287898684) (lf 13624270987)) (node (lf 1269903) (lf 981902380739747986) (lf 3490127) (lf 1269903)) (node (lf 97318524510351) (lf 16980353229) (lf 113261912113206) (lf 97318524510351)) (node (lf 466999) (lf 111225898279995991730552880) (lf 466999) (lf 466999))) (node (node (lf 113811198697611) (lf 119860593516682) (lf 1056881) (lf 113811198697611)) (node (lf 127005338443943) (lf 16443416725) (lf 3342691) (lf 127005338443943)) (node (lf 925745) (lf 57731273482311) (lf 117661569302606) (lf 925745)) (node (lf 12685107371) (lf 16443662547) (lf 12685107371) (lf 12685107371))) (node (node (lf 14161436819) (lf 114912858267791) (lf 3195173) (lf 14161436819)) (node (lf 12416589993) (lf 1777753) (lf 3342709) (lf 12416589993)) (node (lf 133603213631667) (lf 136905372803303) (lf 133055537627226) (lf 133603213631667)) (node (lf 516155) (lf 139104933028021) (lf 516155) (lf 516155)))) (node (node (node (lf 11208351879) (lf 113812943986823) (lf 2072819) (lf 11208351879)) (node (lf 1261056277933637640) (lf 63228026216531) (lf 3408193) (lf 1261056277933637640)) (node (lf 12684992683) (lf 14832853195) (lf 3539327) (lf 12684992683)) (node (lf 101717107957911) (lf 138554573168844) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 7453250302387237781643) (lf 15638143177) (lf 1139544861982818492) (lf 7453250302387237781643)) (node (lf 1417385) (lf 1744981) (lf 3424599) (lf 1417385)) (node (lf 96768768688294) (lf 6376054863) (lf 1490998) (lf 96768768688294)) (node (lf 991289) (lf 132506990739664) (lf 991289) (lf 991289))) (node (node (lf 13892968591) (lf 14832738507) (lf 3326211) (lf 13892968591)) (node (lf 127005875364007) (lf 12617996333166656897046) (lf 3244397) (lf 127005875364007)) (node (lf 131953275027628) (lf 128108608413863) (lf 131955220676686) (lf 131953275027628)) (node (lf 12550758555) (lf 133605898215603) (lf 12550758555) (lf 12550758555))) (node (node (lf 696341) (lf 936862535504150670) (lf 3162411) (lf 696341)) (node (lf 32438747504683) (lf 8120901719) (lf 3424633) (lf 32438747504683)) (node (lf 1089973376486105234) (lf 136904835915945) (lf 131956831289446) (lf 1089973376486105234)) (node (lf 4094107697) (lf 1135041812513849524) (lf 4094107697) (lf 4094107697)))) (node (node (node (lf 13356032135) (lf 127007486173319) (lf 1990843) (lf 13356032135)) (node (lf 14698111123) (lf 118211795902611) (lf 3547567) (lf 14698111123)) (node (lf 15906250925) (lf 990912328639266970) (lf 119858445107246) (lf 15906250925)) (node (lf 101167352135846) (lf 7584211047) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 630797) (lf 1486230763086635018) (lf 909407) (lf 630797)) (node (lf 1368103) (lf 14832804051) (lf 3359067) (lf 1368103)) (node (lf 1450033) (lf 1777873) (lf 138550679928886) (lf 1450033)) (node (lf 136351858475188) (lf 1085497268139327664) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 5570453523) (lf 15906611405) (lf 3514795) (lf 5570453523)) (node (lf 1035923583082487942) (lf 119311441748167) (lf 3457393) (lf 1035923583082487942)) (node (lf 32439284441139) (lf 1044962122311188646) (lf 119861129461846) (lf 32439284441139)) (node (lf 4094124077) (lf 68727597867093) (lf 4094124077) (lf 4094124077))) (node (node (lf 1237015) (lf 1712209) (lf 3457327) (lf 1237015)) (node (lf 96218878664843) (lf 16711885015) (lf 3187075) (lf 96218878664843)) (node (lf 16443154611) (lf 1117024664621465800) (lf 1966192) (lf 16443154611)) (node (lf 1441222253663977520) (lf 13872528070710125199448) (lf 1441222253663977520) (lf 1441222253663977520))))) (node (node (node (node (lf 1204359) (lf 1745097) (lf 136905641238713) (lf 1204359)) (node (lf 118209782145171) (lf 14027448521) (lf 3522871) (lf 118209782145171)) (node (lf 102266125508746) (lf 1794139) (lf 3539325) (lf 102266125508746)) (node (lf 16443220149) (lf 1941613) (lf 136355548954736) (lf 16443220149))) (node (node (lf 10403029131) (lf 5973286983) (lf 14020102025498824900700) (lf 10403029131)) (node (lf 1279072875734843412) (lf 120410953375891) (lf 3408207) (lf 1279072875734843412)) (node (lf 91277957943850287122169894) (lf 14832853197) (lf 136351119769646) (lf 91277957943850287122169894)) (node (lf 1515577) (lf 7449731119) (lf 1515577) (lf 1515577))) (node (node (lf 5301985295) (lf 119860593524939) (lf 1056893) (lf 5301985295)) (node (lf 56628540137479) (lf 14564368533) (lf 3514795) (lf 56628540137479)) (node (lf 7583703087) (lf 1884387) (lf 131953878499386) (lf 7583703087)) (node (lf 11584834534455803985946) (lf 1666395641519685682) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 14161207443) (lf 100949364644899552838074382) (lf 3391773) (lf 14161207443)) (node (lf 11879653543) (lf 118761685926038) (lf 3473779) (lf 11879653543)) (node (lf 133602945179827) (lf 66528037642313) (lf 126458467762266) (lf 133602945179827)) (node (lf 103916332548268) (lf 136905641320661) (lf 103916332548268) (lf 103916332548268)))) (node (node (node (lf 1543626759) (lf 56630687948871) (lf 136905574121656) (lf 1543626759)) (node (lf 118209782145159) (lf 16174948553) (lf 3522875) (lf 118209782145159)) (node (lf 3020251149) (lf 12765570287405265141786) (lf 3441023) (lf 3020251149)) (node (lf 11437260579666835947542) (lf 139104396091597) (lf 138555109113976) (lf 11437260579666835947542))) (node (node (lf 11476885643) (lf 15638012103) (lf 16980549853) (lf 11476885643)) (node (lf 1237135) (lf 1089988771796639890) (lf 3162451) (lf 1237135)) (node (lf 97318524477583) (lf 1135028616763703500) (lf 117659958689846) (lf 97318524477583)) (node (lf 8120639543) (lf 132507057856721) (lf 8120639543) (lf 8120639543))) (node (node (lf 11745222791) (lf 1679437) (lf 3162371) (lf 11745222791)) (node (lf 100616656707719) (lf 9003002018649834406036) (lf 3359079) (lf 100616656707719)) (node (lf 132503030849709) (lf 13208364209916567142438) (lf 119860592590926) (lf 132503030849709)) (node (lf 102816351084699) (lf 16309313747) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7748434236364146507923) (lf 113813078204559) (lf 3309861) (lf 7748434236364146507923)) (node (lf 15637815465) (lf 66526426882133) (lf 3252619) (lf 15637815465)) (node (lf 133602945163411) (lf 132506789404873) (lf 136354072559706) (lf 133602945163411)) (node (lf 516151) (lf 136905641074869) (lf 516151) (lf 516151)))) (node (node (node (lf 13355835527) (lf 127008023060679) (lf 2072795) (lf 13355835527)) (node (lf 1269787) (lf 12470404365078758055954) (lf 3440961) (lf 1269787)) (node (lf 15906218155) (lf 14698569931) (lf 100067235512366) (lf 15906218155)) (node (lf 101717107859607) (lf 138554573168812) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1155085) (lf 1663051) (lf 1056879) (lf 1155085)) (node (lf 1482921) (lf 7852433491) (lf 3473751) (lf 1482921)) (node (lf 96768768688270) (lf 14832836817) (lf 131953610063926) (lf 96768768688270)) (node (lf 136901614297269) (lf 132506990739632) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 927837190347636870) (lf 15906480331) (lf 3350935) (lf 927837190347636870)) (node (lf 127005338427527) (lf 12617969311018801217558) (lf 3309933) (lf 127005338427527)) (node (lf 131953275027624) (lf 127558852821190) (lf 133054732320846) (lf 131953275027624)) (node (lf 846779546229620890) (lf 1099011914909499570) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 12080816274) (lf 114363102478478) (lf 3326251) (lf 12080816274)) (node (lf 32438747488267) (lf 14564384981) (lf 3449251) (lf 32438747488267)) (node (lf 1482805) (lf 136905372803273) (lf 133056342933606) (lf 1482805)) (node (lf 1441185969646010416) (lf 1135043461982617780) (lf 1441185969646010416) (lf 1441185969646010416)))) (node (node (node (lf 73735) (lf 127008023044231) (lf 1794235) (lf 73735)) (node (lf 12550627467) (lf 133605361361107) (lf 3178821) (lf 12550627467)) (node (lf 15906349229) (lf 1810525) (lf 126455514972206) (lf 15906349229)) (node (lf 101167352135830) (lf 7584211023) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11543879818) (lf 120410416455883) (lf 909375) (lf 11543879818)) (node (lf 30239724216359) (lf 16443416787) (lf 3391835) (lf 30239724216359)) (node (lf 3288719405) (lf 14765719760) (lf 113262180548666) (lf 3288719405)) (node (lf 136351858475176) (lf 1990771) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 10134659219) (lf 14832738445) (lf 3547567) (lf 10134659219)) (node (lf 1035927981128999046) (lf 119311441748119) (lf 3482023) (lf 1035927981128999046)) (node (lf 32439284424723) (lf 127558852591782) (lf 1753174) (lf 32439284424723)) (node (lf 499771) (lf 68727597867061) (lf 499771) (lf 499771))) (node (node (lf 5838659591) (lf 5436465225) (lf 3522863) (lf 5838659591)) (node (lf 102815948431499) (lf 136903762043081) (lf 3375485) (lf 102815948431499)) (node (lf 12685090997) (lf 1117024664621465768) (lf 1982578) (lf 12685090997)) (node (lf 1441222253663944752) (lf 13872528070710125199416) (lf 1441222253663944752) (lf 1441222253663944752))))) (node (node (node (node (lf 1204363) (lf 1745101) (lf 136905641107641) (lf 1204363)) (node (lf 12282159239) (lf 132505178595529) (lf 3359035) (lf 12282159239)) (node (lf 102266259726474) (lf 12765570287955625001034) (lf 3359103) (lf 102266259726474)) (node (lf 9002857885867424759956) (lf 68727060930637) (lf 138554572243056) (lf 9002857885867424759956))) (node (node (lf 10403045515) (lf 4899528713) (lf 14020102025498824900668) (lf 10403045515)) (node (lf 1279072875734843404) (lf 133605092909203) (lf 3440975) (lf 1279072875734843404)) (node (lf 91277957943850287122137102) (lf 16980353243) (lf 138550143057966) (lf 91277957943850287122137102)) (node (lf 3825655861) (lf 1974385) (lf 3825655861) (lf 3825655861))) (node (node (lf 11745222795) (lf 113263389532298) (lf 8658034801) (lf 11745222795)) (node (lf 10847144907794660253702) (lf 16443482325) (lf 3162467) (lf 10847144907794660253702)) (node (lf 401449) (lf 1982691) (lf 136351925076026) (lf 401449)) (node (lf 11584834533905444192282) (lf 1666395090623021106) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 12013756563) (lf 114912858300615) (lf 3522845) (lf 12013756563)) (node (lf 12416524455) (lf 118761685827734) (lf 3506547) (lf 12416524455)) (node (lf 102816485367955) (lf 66528037642281) (lf 1785946) (lf 102816485367955)) (node (lf 138551150198964) (lf 136905641320629) (lf 138551150198964) (lf 138551150198964)))) (node (node (node (lf 2617434119) (lf 118211393167559) (lf 136905573990584) (lf 2617434119)) (node (lf 963870385950048390) (lf 1080978823360118984) (lf 3350935) (lf 963870385950048390)) (node (lf 7315267629) (lf 121510733439179) (lf 3473791) (lf 7315267629)) (node (lf 11437260579666835849238) (lf 139104396091565) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 13624369291) (lf 14564335817) (lf 16980484317) (lf 13624369291)) (node (lf 10335993998) (lf 1089990970819895442) (lf 3359063) (lf 10335993998)) (node (lf 96218744414351) (lf 6376087639) (lf 119858981978166) (lf 96218744414351)) (node (lf 8120639543) (lf 132507057856689) (lf 8120639543) (lf 8120639543))) (node (node (lf 13892706439) (lf 7315628109) (lf 3187075) (lf 13892706439)) (node (lf 127005875314855) (lf 1761367) (lf 3457383) (lf 127005875314855)) (node (lf 132503030849705) (lf 13208364209366475784230) (lf 126457662455886) (lf 132503030849705)) (node (lf 12550824107) (lf 16309313715) (lf 12550824107) (lf 12550824107))) (node (node (lf 172051) (lf 114363102478534) (lf 3326245) (lf 172051)) (node (lf 15637881001) (lf 66526426882121) (lf 3375481) (lf 15637881001)) (node (lf 837769598330101906) (lf 132506789404841) (lf 138553095848026) (lf 837769598330101906)) (node (lf 516143) (lf 1135043461982863572) (lf 516143) (lf 516143)))) (node (node (node (lf 11208417415) (lf 127008023109831) (lf 2072763) (lf 11208417415)) (node (lf 6107389979) (lf 120410953392339) (lf 3473729) (lf 6107389979)) (node (lf 12685025453) (lf 14698569883) (lf 102266258800686) (lf 12685025453)) (node (lf 100617327796375) (lf 131957301805228) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 106507) (lf 50033081294923) (lf 1056863) (lf 106507)) (node (lf 1482925) (lf 6241853525) (lf 3490135) (lf 1482925)) (node (lf 96768768655502) (lf 1810649) (lf 133053121708086) (lf 96768768655502)) (node (lf 136901614297257) (lf 132506990543024) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1204243) (lf 13758980237) (lf 3449251) (lf 1204243)) (node (lf 127005875298439) (lf 12617996333166656798742) (lf 3342701) (lf 127005875298439)) (node (lf 131953275011240) (lf 127558852821158) (lf 136353267253326) (lf 131953275011240)) (node (lf 1548349) (lf 2007157) (lf 1548349) (lf 1548349))) (node (node (lf 14228299922) (lf 114363102445710) (lf 3359023) (lf 14228299922)) (node (lf 1342097980676988938) (lf 136903762043093) (lf 3506553) (lf 1342097980676988938)) (node (lf 12416622771) (lf 136905372803241) (lf 136354877866086) (lf 12416622771)) (node (lf 11806492702015303909424) (lf 2039929) (lf 11806492702015303909424) (lf 11806492702015303909424)))) (node (node (node (lf 598025) (lf 963883583378350214) (lf 138554707230906) (lf 598025)) (node (lf 14698111115) (lf 120410819158163) (lf 3293509) (lf 14698111115)) (node (lf 8707709976289488486540) (lf 8389369947) (lf 1425454) (lf 8707709976289488486540)) (node (lf 828762948696850582) (lf 7584210991) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 13691363466) (lf 113813212455051) (lf 778303) (lf 13691363466)) (node (lf 56628540153895) (lf 14295916693) (lf 3490139) (lf 56628540153895)) (node (lf 3288719401) (lf 1859683) (lf 119859250413626) (lf 3288719401)) (node (lf 136351858458792) (lf 64329148424243) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 14161191059) (lf 8707854109071898132620) (lf 3383707) (lf 14161191059)) (node (lf 3288670247) (lf 119311441649815) (lf 3359091) (lf 3288670247)) (node (lf 63225878470707) (lf 127008761233574) (lf 133055269191766) (lf 63225878470707)) (node (lf 8389107771) (lf 13724918087124272185396) (lf 8389107771) (lf 8389107771))) (node (node (lf 5838921751) (lf 7583965263) (lf 3359031) (lf 5838921751)) (node (lf 102816082649227) (lf 16711885013) (lf 3391869) (lf 102816082649227)) (node (lf 12416622741) (lf 1080992019110232232) (lf 2031736) (lf 12416622741)) (node (lf 1441222253529727024) (lf 13872528070710125068344) (lf 1441222253529727024) (lf 1441222253529727024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163e1cd839d0a9d 0x9d22c8c22f0411 0x14722c9c2790452 0x148228ec573073e) (w 0x147628e839b0746 0x1242266c5090999 0x117424c45958a12 0x13ce27a84f28933)) (q (w 0x52c0fe4597892a 0x11de28484768b33 0x166e0f781ed0a29 0x117e22f85070881) (w 0x133a243c509090d 0x8c41c144cf88b2 0x167e07483828b3b 0x222d0c01104ed))) (q (q (w 0x9442c845a38056 0x13622d2c2770b23 0x9222d3c5070a12 0x116c27b45a98406) (w 0x16ae0a181fc89ef 0x14a22d6c5110881 0x9e22d7c1eb03da 0x7ac28b45a58b4a)) (q (w 0x22c05745b183de 0x16d60d6818a8b67 0x16de11683530701 0xfd22dcc1df03ed) (w 0x9641da43f58302 0x5dc0b745bb8772 0x16f6243849082df 0xd5a2c8c2b90b21)))) (q (q (q (w 0x11cc07b45bf81a6 0x3fc004444f889e 0x1706023800888e7 0x12a22e1c1eb03f5) (w 0x131425544a989ba 0x115e22b84808957 0x120627f85010925 0x142425d45c583f6)) (q (w 0x122628084888977 0x11a227ec4bb09f9 0x1282227c0b1089e 0x1286237820108aa) (w 0x9ba2e3c2850411 0xc942e345c9842e 0x143628684408b8f 0x172e19583290411))) (q (q (w 0x15322e6c2a305c5 0x156a2e7c51b00a6 0x11ea2e8c3310666 0x125c09385d388b2) (w 0x175e02480088bab 0x222ecc2810411 0x11fa2edc09b013e 0x13dc1ff447f8a12)) (q (w 0x17762cb83fe89ef 0x63c2efc47f0921 0x116e22d84828bc3 0x12ba241c4f50965) (w 0x178e27784b38a12 0x110423d84dd0a1d 0x117423e447b824e 0x137627b84b688fb))))) (q (q (q (q (w 0x68a27bc483094d 0x140427f45e581a6 0x12be2ca84ae8bcf 0x4d22f4c3230411) (w 0x127410045eb80a6 0x2c422a846e8bdb 0x11be04c800888ab 0x11ac05845ef813a)) (q (w 0x106c0b8445188a2 0xa94172446b83aa 0x17ce02380ae8be3 0x17bc05745f5813a) (w 0x17e602980ae8bef 0x222fdc0670011 0x140425e45fd82d2 0xcf22ffc4b1097b))) (q (q (w 0xdd42e582090516 0x103c208860187d2 0x156414485868c07 0xf8e1f1840a8c0b) (w 0x181e1a684cf0969 0x9dc2dbc0e90b6d 0x34c1ae4609826e 0x183606981388c17)) (q (w 0x9dc13a82230062 0xa4c2b2460f8096 0x165428346118aea 0x78c283c44103f6) (w 0x184e07f81388b2b 0x160230ac1e30a4d 0x3fc09a461783c6 0xb9230dc04b0c33)))) (q (q (q (w 0x8c41c0461d8536 0x15ea30fc3b7076a 0x131428846218736 0x188e0b4819c8a23) (w 0x189611782330771 0x147a313c45909b5 0x9da314c57b073e 0x2d40dd462b8436)) (q (w 0x5040fe41bb837a 0x5042ea81fc837b 0x175621f843b086e 0x922271c4f509c5) (w 0x142426f462d84a2 0xed412c839889bf 0xe041dc45098772 0xe6410182590c5f))) (q (q (w 0x3ac0a846318c3e 0x18d602780088c67 0x175231bc48103f1 0x20c00446398186) (w 0x179c278463b8112 0x7e42de81c289e3 0x18fe07580b88c7b 0x11a4226c4fb0899)) (q (w 0x1382320c0b10002 0x14c28f44e18a02 0x19160d6857e8c87 0x22323c2290445) (w 0x9da324c0870102 0xf641e2464b8032 0x9e432382748c9b 0x412327c2430c8f)))))) (q (q (q (q (q (w 0x4e409b86518222 0x195614382088ca7 0x2ba22ec45d0919 0xd8c200448d80f6) (w 0x116622c84968caf 0x10fc21b81dd0c79 0x116622c84da8c7b 0xfc226dc15f0c79)) (q (w 0x177c0c646598586 0x45c09a465b83f2 0x39409a465d8226 0x19860af81c28cbf) (w 0xab2331c1350a3d 0x5ec0b84665857a 0x5ee22e81c082e3 0xeca333c36d0765))) (q (q (w 0x13ec2564669870a 0x19ae1ec8558895b 0xcf22e3c3230b8d 0x134004466d8512) (w 0x10fc21b85988cdf 0x14860a085208b33 0x1482338c2f30801 0x1482339c1210286)) (q (w 0x10dc32b45218296 0x19d625984d88caf 0x1b40bf82c500f1 0x83c17a820882ff) (w 0x88233bc2e905ca 0xba417286798456 0xbe410782e68cf7 0x19fe0b9819c8cfb)))) (q (q (q (w 0x822340c21704f1 0x6c1744683864a 0xb041044685802e 0x1a2602982748d0f) (w 0x9c6009801b04e1 0xb9a345c0b702ad 0x3b41c045918b22 0x822346c3b3076e)) (q (w 0xb94347c2f505f2 0x1a4e10c82e88d23 0x6fa34ac3010411 0x1a3c17346978166) (w 0x1a6e15d82088d33 0x102c208818107e5 0x1a7e19186828d3b 0x54a350c2f307fd))) (q (q (w 0x6e20a9c1550166 0x3bc1bf415581d6 0x1042351c40b081e 0x3ec0ab80eb01da) (w 0x1762352c1370272 0x14c13c46a7850a 0x1aae144826e8d53 0x1ab60ce80e701b5)) (q (w 0xcc42b346af8346 0x1272359c5510d63 0x11361008001089a 0x1cc037801f003a) (w 0x190200ec0910126 0x15b200fc15b02ba 0x1542039c5570662 0xa3410440918662))))) (q (q (q (q (w 0x14bc198852a82b7 0x12760b581a282bb 0x17442a6832f0a95 0x155e19785668a97) (w 0x15422e8c3610819 0x128405846b58666 0x1ad635a855c8943 0x87a28ac1ab0a29)) (q (w 0xbf420546b78456 0x3bc20746b986f2 0x177c0fe46bb8816 0x58c0ce46bd831a) (w 0x1b0625e850a8d7f 0x113611b82390899 0x1b0e118822906b9 0x7e2362c2fb05c9))) (q (q (w 0x7e2363c44503c6 0xe622eec4490bba 0xdac1dc46c984b6 0x4ec1b083b88d97) (w 0x7f4367c4010d9b 0xbfc34a46d18366 0x56e145815a8d2b 0xee41d9811b0d91)) (q (w 0x1b5610b82e88da7 0x9d232fc65f0271 0x12da36bc02f004e 0xdbc1ab445b88b6) (w 0x39406d46d9819e 0x110428884b68db7 0x1b7628584408a23 0x110427f85010a15)))) (q (q (q (w 0x10aa285c42509ff 0x131425b44818902 0x1b7e22e8512896f 0x12120e3c441038e) (w 0x6417244858936 0x5413746e185c6 0x1b9614486e384ea 0x1b9e370822105c5)) (q (w 0x1ba613786e30445 0xcf2375c2fb0d45 0x5c06d46ed85f6 0xcf2377c19b033a) (w 0x1102378c25b04b2 0x1940ce45a78b4e 0xd5c07384108de7 0x33c1ab46f586e6))) (q (q (w 0x87a37cc3730def 0x1bee1aa83570036 0xd7a37ec21b06bd 0x102a2cfc3550b3e) (w 0x3a41bf46ff86d6 0x80624f82008e03 0x12fa24fc2fb0dcd 0x1b7c22044bf898a)) (q (w 0x1b0418444c58386 0x85c17146c18882 0x1c0e1b583b28dbf 0x66a382c1ab03f9) (w 0x16e2383c19d002e 0x7b42da45b983d6 0x165622285948b6b 0x2352c0470d49))))))) (q (q (q (q (q (q (w 0x11a4058400188a6 0x2c623680b088a7 0x1102234c5130881 0x140423244418a1e) (w 0x118627a846088cb 0x119a231c49b08c5 0x13ec26344678936 0x11c627d847088db)) (q (w 0x80224dc4ed0991 0x123c23a42018986 0x6247800088eb 0x183a247c4450b71) (w 0xbb410044c38006 0x12f425242ed85de 0x46c059862e898f 0x13b634684c98732))) (q (q (w 0x18f227ac0130345 0x7e227dc1b3012e 0x194357450183ba 0x117c248450f800a) (w 0xffc2f182d28a27 0x178e11e86e88b73 0x922307c38d0d19 0x9dc137862f8056)) (q (w 0xee408d83988c7b 0x13f418547098766 0x78418f80970856 0x1c2e1f286fe89fb) (w 0xaaa386c6270751 0x4265470f80ca 0x132e28981fc8003 0x1c460fe85970801)))) (q (q (q (w 0xedc1d9813b06c2 0xd8405d835c8e27 0x1405147158416 0x5b4040819c8e2f) (w 0x1c6e1b586d28e33 0x1c76042808d0011 0xba238fc2a705d1 0xbfc3854721843a)) (q (w 0x131e26383068e47 0x16e2392c49903f1 0x88c13b45b980fe 0x924393c02b0006) (w 0x10a2395c6e90e53 0x4c00445c58b8a 0x16e60d785b88e5b 0x13561c5820109a9))) (q (q (w 0xda622884d106d1 0xe261c483870941 0xeaa228c36b0df5 0x13460fe845988b2) (w 0x143a22cc45903f5 0x54174450f80d6 0xb8c03282ae8e5f 0x8a41d9473185ce)) (q (w 0xdb43844733845a 0x954123436d8406 0x1cde03280088e6b 0xf0c1e0805b0529) (w 0xa56046872080b7 0xd5a390c20b05cd 0xb9a39cc35f045a 0x12440fe473b843a))))) (q (q (q (q (w 0x1cfe033819c8e7b 0x1d060ef85130b85 0x1cc23a1c20d05a1 0x1cc23a2c2050452) (w 0x66a3a3c205042a 0x224173474982d6 0x1d36116869c8e97 0xd5c1aa801b01b1)) (q (w 0x6840bb81728e9f 0x21c06b87518346 0x1d560d2840c8ea7 0x8223abc3750411) (w 0xd523acc2fd05ee 0x23439d475b86e2 0xd5411586fa8ebb 0x1d86163869c8ebf))) (q (q (w 0x1a723b1c36b0dfe 0x7e23b2c20506ea 0x77c2e1476783be 0xfac0da840c8ed3) (w 0x814118869c8ed7 0x143427183c08edb 0x1dc60b481a28edf 0xfca3b9c1b5081d)) (q (w 0x6dc05c4775830a 0x1de60db84108eef 0x1bb23bdc3eb0171 0xfca3bec25104a6) (w 0x1ada3bfc37f016a 0xa4c3a146b78032 0x14461d085110e87 0x10a23b9c3e70ee5)))) (q (q (q (w 0x85c1aa47818c6e 0x9bc11586e88f07 0x1e1e1a3835e8f0b 0x168610c85a105cd) (w 0x1e2610283e90d45 0x1e2e1bb836b01b5 0x1cc23c6c3e90411 0x9d23c7c205041e)) (q (w 0xf6421447918052 0x1e5600980d88f27 0x80610084e907bd 0x9ba1efc2530d0d) (w 0x21417244e9845a 0xeca3ccc2a70f2f 0xa0c32a479b84aa 0xa1c1ba87088cab))) (q (q (w 0xa9c172479d8412 0x1e8607583b88f3f 0x85c2e4862f04ed 0x1e8e107863c8c5f) (w 0x1c22264c2550991 0x132434647a58f36 0x18f411687088993 0x1e9e14382030832)) (q (w 0xc6a3d4c2530d35 0x196a3d5c2e904da 0x9b405747ad82be 0x35c37e47af8636) (w 0x35c10d835c8f63 0x1ed615c82ae8f67 0x85c17380650dbd 0xd54119859e8f6f)))))) (q (q (q (q (q (w 0x1eee1c780b88f73 0x3623adc2110eb5 0xa4c16947bd81ca 0x1f0614982d08f7f) (w 0x1f0e101822b0c79 0xb623e2c3d90bb9 0x103a183c3070bfe 0x11740e247c787d6)) (q (w 0x1f2e14086948f93 0xfca3e6c4190d39 0x44408147cf8586 0x1cde00b87368fa3) (w 0x14e23e9c21905cd 0x78421547d58366 0xb9c15c85a483c3 0x1da23ebc6930432))) (q (q (w 0x4fc05847d98902 0x4b43de40b1827a 0x53409a413d8026 0x1ef615c82aa827f) (w 0x1f6e32f80dd0271 0xd5a341c2c10d05 0x14c13b47dd8196 0x1c3e15c870e8fbf)) (q (w 0x17fe18685ff05a1 0x1c460a183630e21 0x4ca3f0c0e901b9 0x45c1db47e38196) (w 0x1f9e10882088fcb 0x1a8a3b0c7610815 0xb9a3bfc69d0efe 0x196a3f4c2e30e6e)))) (q (q (q (w 0x196e21f84370356 0x6ac35e47eb83ba 0x1fb62f081fc8d7b 0x223dac7b505cd) (w 0x2cc08247ef80c6 0xb432987db01ba 0x18b413b47f18fb6 0x2e23f9c6a90c5b)) (q (w 0x164413b47f5822a 0x17862f081f88b23 0x1af23fbc2a50cf5 0x68235ec43f086e) (w 0x6ac2f047f981a6 0x150a2f0c43f086e 0x85c35447fb83ba 0x4d4073803101ba))) (q (q (w 0x1f6a3fec053026e 0x9dc13a82170062 0x20060d587ec8fff 0xd541af80e901b1) (w 0x57c000834281b3 0xd3c07a800d00b2 0x494093818f0316 0x124423b847f099a)) (q (w 0x10ec21f843703fa 0xae417340018186 0x2006c2190d26 0x196a000c1ab0282) (w 0x85c1af405982be 0xd3e10b80d88687 0x36c05a80e70cfd 0x1ed4174465b8ea2))))) (q (q (q (q (w 0x49623e81248cff 0x1b52401c15f0315 0x164610b86810b22 0xb9a402c0c30a81) (w 0x201e1d987330466 0x2026119822d05cd 0x103c35d817d0371 0xb9400a86789017)) (q (w 0x4c3a8467985d2 0xbac390480d8cb6 0x4c00a835e8e43 0x204610a82e6901f) (w 0x23a409c1270a3d 0x2ba40ac003000e 0x21c3f748178c92 0x109a40cc1a10336))) (q (q (w 0x8b413b44f189e2 0xd5a40dc2870e12 0xa1c111481d86d6 0x18ae027862a903f) (w 0x15ba410c24904f1 0x172a411c56b07b2 0x57c3f548258422 0x209e12982488fd7)) (q (w 0x19c2414c3bd068d 0x8b41114671886e 0x9d411f86949057 0x20be1158222905b) (w 0xbcc0fe85970cad 0x20c621f84370366 0xde01b80390c81 0xeaa01cc3750765)))) (q (q (q (w 0x112c2c3464184fe 0x77c0bd84689067 0x4cc013872c82f7 0x11c3374027826a) (w 0x13c627883fc8e5b 0x4cc09b80fb0cdd 0x1ce410f466f829a 0x3ac0738132906b)) (q (w 0xaae15d82aa906f 0xd6a41cc1eb0a85 0x39c098435b868e 0x34409c483b81d6) (w 0x20fe0f7851e907b 0x6fa420c0f90a3d 0x34c02a484385f6 0x102a423c679108b))) (q (q (w 0x1a72424c6eb1012 0x202419e840b085a 0x210c17382210e8a 0x56c1dc4745837e) (w 0x21361a383569097 0x6e40bb817d03a9 0x6c3da484f9076 0x106c09c88518d0a)) (q (w 0x14ca429c0af0142 0x5f43a2485583da 0x75414d82a7054a 0x39c069812f108e) (w 0x1c00281690346 0x5fe0bf82e48e8b 0x215e044804d015d 0x2404181cf02fd)))))))) (q (q (q (q (q (q (q (w 0x5fe41c80ff10ae 0x215242cc6bb0371 0x20c057812f0346 0x215c004817f00d6) (w 0x68a0bfc83901fe 0x74c0bf485b81a2 0x16cc427417f9072 0x11ba427c09d008e)) (q (w 0x5f40ea80a910a6 0x1cb441d81b902ee 0x11be41c817f109e 0x11bc004804d1079) (w 0x11be41c817f109e 0x211e00288470ee1 0xb9442382fb0375 0x2bc029817f109e))) (q (q (w 0x11bc04188390132 0x20dc3a281b8908f 0x211c03581d502fa 0x26404180af00a6) (w 0x5fe41c817f08de 0x11be3db84090f05 0x20fa423c29b0411 0x54004417f82fe)) (q (w 0x214e02a80ae909f 0x10fc21e84c704c9 0x131e335855484cb 0x19fa335c3d90af9) (w 0x44405c467f8836 0x11aa42fc0eb10bb 0x4e2235c1d500c6 0x7b429741d383a6)))) (q (q (q (w 0x218e0f6853a90c3 0x219610182050659 0x219e40780d5026d 0x4da426c41b1099) (w 0x1fbc434c011002e 0x21b60a680b890d7 0x8cc380486f829e 0x1042438c40d081e)) (q (w 0xfcc16182050e02 0xe7c1d5470190e2 0x21ce094819a90e3 0x21d609b80290209) (w 0x3ac07380b3106e 0x8140ad836c906f 0x21de1b583b486db 0x88243cc15b0679))) (q (q (w 0x21ee1578731000a 0x3bc43ec2330705 0xdcc1ab487f8812 0x16e617985b89103) (w 0x7a2441c3710411 0x18f20f3c1e7016e 0x1ba411181e984a6 0x221e1798538910b)) (q (w 0x8c41bf83b10269 0x814103828e9113 0x1a74446c33d1117 0x214004488f8ec2) (w 0xc94120831a9123 0xb8c11686e68483 0x225601481329127 0x6840cd806302e5))))) (q (q (q (q (w 0xca41cb843280c7 0x12c3ff4897840e 0x225644a81368fff 0x226607680e9026d) (w 0x9da44dc5ef0b65 0x206a444c82b1112 0x9242c9481b8406 0xddc284489d8406)) (q (w 0x188e0408622913f 0x128a30cc0470c31 0xfb410444a388ea 0x228e17c86829143) (w 0x1da216ec2dd0e1d 0xa1c01c470f888a 0x1da62218792850f 0x216a3c9c32f0f7d))) (q (q (w 0xcc43a147bf811a 0x1f0e11787c28e87 0x1d4a320c39d0c81 0xcc42884753800a) (w 0x1ff600187fc8a23 0x227a3ffc0030ffd 0x80c2f1489f8166 0x1e0622287808bc7)) (q (w 0xc1a2ffc32f0bfd 0x7ac3a04307865e 0x20060f688008e83 0x1c420bdc1eb02f5) (w 0x1124389471183de 0x1b4622486d08e27 0x1e3a197c32f0f81 0x107433f47c185fa)))) (q (q (q (w 0x1f3620a87cc8cff 0x1d02452c0530fe5 0x11140bd4741888a 0x1c46225871082f7) (w 0xe5a444c65f1111 0x443974397822a 0x229e06887508e5f 0x1372454c1e30f01)) (q (w 0x123226ec32f07b2 0x226405c48ab8086 0x1c5e0018716915b 0x1f8600d83530fc1) (w 0x4cc44a81150209 0x22c6106834c915f 0x1aa235fc0810d7d 0x142240fc689103e))) (q (q (w 0x5e40ce48b386c2 0x5cc00280da916b 0x22e611082e6916f 0x4ca45dc0110341) (w 0x22ec3f7487590ea 0x4dc44a81a10336 0x1dde0da8776917b 0x22fe040816d0345)) (q (w 0x2294460c89d0445 0x231601886469187 0xe0a463c02d004d 0x68a1c1c3570e72) (w 0x1afc05c47398c92 0x15e41b1858c9193 0xaec147833c9197 0x22466c205040e)))))) (q (q (q (q (q (w 0x1032467c81901a2 0xd8c2c448d1830a 0xd8c2bf48d38aea 0x235e1d5857111ab) (w 0x236606880870331 0x1cfa41ac83506bd 0x19242fc873f8102 0x20405748db919e)) (q (w 0x157c1ec856291bb 0x20d41d8868891bf 0x5fc0ce48e186ae 0x239615e82e491c7) (w 0xfe1c9803f023d 0x2e21c9c0d30705 0xaf41f948e782c2 0x23ae13f855491d3))) (q (q (w 0x23b62c383d90b05 0x61a477c31f0acd 0x14e215fc2bf057a 0x14b229bc53707b2) (w 0xb1c3bf4887910e 0xdfc11884e891e3 0x23ce1b183fc89d3 0x2940378071006d)) (q (w 0x640d04037814e 0x1d2400b819c80df 0x239c0ce407182d6 0x22052c017019a) (w 0x8ac343474990d2 0x1e4a343c2e505d2 0x1efc448486985e6 0x22ee00988ba9123)))) (q (q (q (w 0xfca47ac21304e5 0x6721f9c16b02c2 0x34c0cd48f7810a 0x110c27f876891f3) (w 0x10343e7841089ff 0x23f604587f891f7 0x4dc329803111c1 0x34c41a80530c1a)) (q (w 0x632470c3470ea6 0x1edc00448ff82be 0x10fc21b87ec9203 0x78c0a584588fdb) (w 0x116621d843f086e 0x15c2304c0530c11 0xdac3a749038746 0x1a6e34d86e0920b))) (q (q (w 0x1552483c15f0a85 0x60405c4909808a 0x200e0f588029217 0x14ca486c1050269) (w 0x494234490f831e 0x8a411785cc824b 0x13160f584c49223 0x7ea489c2c307e9)) (q (w 0x30c2b849158286 0x160248bc1270a66 0x20cc0fb4919891e 0x11142404833891e) (w 0xe942a84481891e 0x112c22485849237 0x132e0d684ca923b 0x247e10683a104c5))))) (q (q (q (q (w 0x1bf234bc0b70d2d 0x3c063492181aa 0xd5c44c8382801f 0x248e0258134818f) (w 0x194a492c80f1069 0x34409b492780a2 0x1cde12187369253 0x1032495c24304e9)) (q (w 0x32c440492d86d6 0x21dc08a85089103 0x1f263e48468925f 0x1902498c3230f39) (w 0x1c8c0ad49338296 0x178e14085e2926b 0xcf22e1c13b0b85 0xad41f049378d4e))) (q (q (w 0x11c6238845287c3 0x113a49cc3751095 0x7ac330410b8216 0x19862488487089f) (w 0x7a49dc4310815 0x3cc07a80c1017a 0xf0c1f083c6803f 0x115423684eb0682)) (q (w 0xbac19e40bd88a6 0x3ce14483b88183 0xedc1dc83910ead 0x66c44a886a81eb) (w 0x103a1e1c0d30ff2 0x1dac1f5837f0466 0xf8607786f6878f 0x114e0bc817d0335)))) (q (q (q (w 0x11561cf81430e81 0x15c2275c0c900c5 0x6b429946218c42 0x1d5e09b851e8def) (w 0x147a435c0270a3d 0x45c43b493d88e6 0x14409c493f823a 0x1bf61a386fc9283)) (q (w 0x2e24a1c13b0a11 0xe8c2a7494586ee 0xb1c1f94947874a 0x1f560d587d49293) (w 0x141a4a5c60d0a3d 0x169c438494d8286 0xe8c061847a8b4f 0x11ee072874e8747))) (q (q (w 0x154a4a7c20b065d 0x1cd21d2c3a5073e 0x78c2c347358062 0x254e04b854c92a3) (w 0x6824aac0cf00c5 0x49c0fe80bb034a 0x25661b5841092af 0x25424adc0d70011)) (q (w 0x103a4aec1f90b56 0xc11048a19142 0x2536225894c92bf 0x14224b0c3f3081d) (w 0x24b24b1c3b5023a 0xbac4a7496587ce 0x259e1c68702929f 0x15c42bd88f30afd))))))) (q (q (q (q (q (q (w 0x25a6090862891e7 0x23d23e3c1b50f8d 0x1142a648f58492 0x25ac0a2812692d7) (w 0xd7a0a2c3a50ad2 0xb9a1d2c19505c2 0x17224b5c2170f72 0x167436f87470e6e)) (q (w 0x85c3c187b90b3e 0x256c3a847378706 0x255605a89548e8f 0x85c36f82bd0e61) (w 0x25b610b82e692b7 0xfc24b7c2170b49 0x18f2472c65911ca 0x85c2e483b704aa))) (q (q (w 0x1c06380806292e3 0x18a2d3c3630b4d 0xd5a377c6ef116e 0x9d245bc0cf01da) (w 0x35c40c49738bae 0x1242c849758012 0x1edc034885292ef 0x22c17287530e8e)) (q (w 0x1ede02480ae8e8f 0x238a3d3c4130f4d 0x7ac0e148538116 0x7160f581c48387) (w 0x247a0e0c1eb0381 0x112c49948e38666 0x16ae22585aa923f 0x22d20dec1ef0379)))) (q (q (q (w 0xae446648b582fa 0x20ce0f58832919b 0xe8a499c2051271 0x7ac0e341f183e2) (w 0xe8e0f58916838f 0x132a278c44309e1 0x7ac3e444cb83da 0x23fe0f588fe8f93)) (q (w 0x1db22d5c1ef0b55 0x77c240422f845e 0x137622184dc8903 0x132a1d1c9030745) (w 0x214444d44cb8892 0x1db604580ab0142 0x1cbe39780150f69 0xcf23dac0970989))) (q (q (w 0x8342b24851864e 0x157248bc2d70f26 0x1ed42b3493985e6 0x25e604b85648f6b) (w 0x163c2b983a10aa5 0x25ee1e1851e8b1f 0x187e30f811d0c61 0x21d605c80c910e9)) (q (w 0x226a4bec66b07f9 0x68446780d1008e 0x22c429817f02d2 0x9ec495800892ff) (w 0xd8c32083ab0aa2 0x13ae05a84ea9303 0xd0c4b580e90e6d 0x204410447378f06))))) (q (q (q (q (w 0x25ae18485669023 0x8224c1c31f0a99 0x2616191832506da 0x15024c3c0d10bb5) (w 0x7021cdc5450736 0x5a447b498981e2 0x263606488949317 0x17c24c7c16d11ed)) (q (w 0x21435745f1810a 0x1ac3a8499182d2 0x1ab43b849938346 0x6cc38846ad82d2) (w 0x265628f85710e23 0x16ca4cbc5f10011 0x2042fc4999808e 0xf5420989129337))) (q (q (w 0x267610685549227 0x267e0f785130379 0xabc10282b91171 0x268614180409173) (w 0x15d23c8c0310f21 0x26763c982d7133a 0x17ca45cc8b90cf5 0x183c10449a380f6)) (q (w 0x269e0a780b8934b 0x1a324c6c14f1319 0x18f4137820304aa 0x1e6e3cd82489353) (w 0x26ae10382831349 0x4ca4d6c1b30d41 0x1bca4d7c14f0192 0x17cc00446f380d6)))) (q (q (q (w 0x15c41d085509363 0x244e48988f69367 0xfa4dac31904f1 0x6c4da403f83ce) (w 0x13c4dac0050ea2 0x16f40e149b7810e 0x1ad420c89b69373 0xc5c17249b78142)) (q (w 0x26de4db808d05f6 0x26dc4ddc5570ab9 0x26fe0e881a2937b 0xbec173801b0e2e) (w 0x26de4db89bd011a 0x21c057804f0d69 0x8f434a49bd936e 0x24c619389309383))) (q (q (w 0xbec1738015102d 0xc4db89bd011a 0x16f62de81c4936f 0x15fc2b888310af5) (w 0x28420c89b4937b 0x21c35a804f015e 0x270e0758156936b 0x249a418c8310b19)) (q (w 0x2842d949c581a2 0x14068804d0ea2 0xc5c2d949c7811a 0x143a8880d0d0a) (w 0x10744da89c7011a 0x78c3e243178832 0x10fc2be85810d0b 0x149c30a87c4938f)))))) (q (q (q (q (q (w 0xa8c3c346158a46 0xc5c06b8295043a 0x26d64dd8317936a 0x13c2d9841b0e2d) (w 0x16ca4e4c9b5062e 0x272e4da83170e2e 0x153e2b283310a9d 0x27264e483170d65)) (q (w 0x1400682af0d25 0x1440689ca801b 0x26fa349c9b5011a 0x23400285b30eda) (w 0x1cba349c693136a 0x20ec05c472f800a 0x1efc34b8161039a 0x16cc4e58693119e))) (q (q (w 0x1400189c90e5e 0x26d40468317136e 0x15a419885528d27 0x131c19888228aa7) (w 0xd7443f819e8e5f 0xd7a0cfc34307a6 0x87417a82af079a 0x1a4c06b82950eba)) (q (w 0xa560028317136a 0xbcc0fe84af05a9 0xc5e21f84370366 0x26ea1aec09f0f6d) (w 0x13421e9c4190116 0x10fc21b83630366 0x172c19e44af8876 0x1a9c14c86768d27)))) (q (q (q (w 0xbd41fa475d8502 0x1e644c783d505f6 0x1b5a1fac16d054e 0x2402485b30eba) (w 0xa54209834507ea 0x1efe20c89bb07a6 0x2dc34b88431091 0x20dc016813502ae)) (q (w 0x1abc0ce80470be6 0x2420d83d10796 0xf4c3df867b054e 0xf4e14a84191376) (w 0x19de33e88470ced 0x1a4a3c7c2f90f1d 0x14823dfc7890d4e 0x1572406c13b026a))) (q (q (w 0x208e2bd814b137a 0x193e00480490c9d 0x143c2f883370f55 0xd742fc80af0012) (w 0x208c04587ab8bb6 0x20ee35a8823852a 0x244cc841d0cb5 0x176c33d82a5108f)) (q (w 0xa54411883b0116 0xa54327482387a6 0x178c01f80b88c9f 0x54c0b18701036e) (w 0x266c35686af020e 0x193c00380810136 0x208c20a83d3052a 0xbec1ae8996807f))))) (q (q (q (q (w 0x208c14a803f0116 0x882083c6b5007f 0x19ec17382970e9a 0xfc083808b05f6) (w 0xf4c14a84151046 0x145a083c9bb007f 0x15ec38885cf09f6 0x98401f857f0ae2)) (q (w 0x22c14a86af02b2 0x143c17282eb020e 0xa542d9899b1322 0x243227dc1070116) (w 0x14c064869702ae 0x19c39f86af0346 0xa5400484fb0132 0x1dfa27dc1070116))) (q (q (w 0xb943df86a3057a 0x1e3c04584fb05f6 0x13ee1e98107007e 0x46c15e8433083d) (w 0xb940ab8117055e 0x197c19d8339004e 0xbc016865b0d12 0x1c02485b31136)) (q (w 0xa54083808b09f6 0x195a013c03f07a6 0x10ec1b1834d0e42 0x12542798491099a) (w 0x1336216840a820f 0x884114822d067a 0x41c03982fb05ce 0x13ee2a7854b0b32)))) (q (q (q (w 0xbec44788090efd 0x1cc08385988a2f 0x69405d84fb0a2e 0xa6c03586f30346) (w 0x154c045867b1172 0xfc013854b0a9e 0x2692013c29507a6 0xa2417d82f505f2)) (q (w 0x1a3412d84ec807f 0x1e92083c9a9041e 0xf4e3c284c90466 0x9bc189866d0d2a) (w 0x178c20a87091056 0x26ec0138289052a 0x22c14a87aa89db 0xfc34944fb89da))) (q (q (w 0xfd420f403f8512 0x9d402480091322 0x1a3412a83450d12 0x13ec14a82fb0d1e) (w 0x22c33e803f0512 0x175a1fac02709da 0x1ea434482750a1e 0x19f41fa866d05ca)) (q (w 0xa5414484ed0116 0xfd635a8027804e 0x1fda276c1e30bb9 0x224c36944fb810a) (w 0x8b411045178622 0x13ec15188468a97 0xa54045867b0bb6 0x9c359802707ea))))))))) (q (q (q (q (q (q (q (q (w 0x15bc1988558804f 0x14f418f81e08547 0x201a0f0c6b10a9a 0xc0a1fac5cb085e) (w 0x1b5c18d45d78572 0xc9c4c2464f8486 0x20404d87ae8cb7 0x8442eb864f0012)) (q (w 0x204a327c7b90baf 0x2ec0fe849108ee 0xab43798993034a 0x10c05680ab0636) (w 0x270434482750a42 0x107421d843f086e 0xa5419e864f05fe 0x193e0138419068e))) (q (q (w 0x15fc33dc1b30ba9 0xd7c28f80430176 0x19b414a85d704ee 0x10641a3841d11c2) (w 0x5422ebc64f004e 0x1c0c1b583b90236 0x23841a386d90bae 0x9c327841d0832)) (q (w 0xc4c3f3826e8baf 0x175c1918325004e 0x10bc38445d79376 0x175c35a464f84b6) (w 0x2438e871e8baf 0x1a5c379468d868e 0x2404082e902a2 0xd0c36c80d312e2)))) (q (q (q (w 0x1a3c11e868d0b3e 0xac48082fb05f2 0xa542e4821704ee 0xe4a346c5d7004e) (w 0xac02a88fd106e 0xd1c3dc82db0636 0x16cc19e8419083a 0x9c34685d70bb6)) (q (w 0xcdc408402b852a 0x22c01583250646 0x1d82015c5d7004e 0x82410a83710b9a) (w 0x1bb419383250646 0x175c013802b05f6 0x10fc04881448057 0x1464198851a8123))) (q (q (w 0x1a3401586b28663 0x16cc42281a28057 0x179c20d81e08a37 0x1b1c2ee84930e5e) (w 0xe141c682a303c6 0x10dc03981b30e26 0xbac376868d087e 0xac2eb833d0d1e)) (q (w 0x10fc2ea861483c3 0x1d4405d857f0366 0x1bb40458007008e 0x107420a833d05d6) (w 0x176c2d980430832 0x17362eb829503c2 0x23f40d181771085 0x1b642e6805501a6))))) (q (q (q (q (w 0x10642ed83470b66 0x1a3414a833d03c2 0xac01385d70116 0x1cbc0d9878080ab) (w 0xcdc3b181e300e6 0x1a34151831d087e 0x15404583f5130a 0x78601385d70056)) (q (w 0xb9c1e883530345 0x1b4c19b85cd85ca 0x22c02a83f503c2 0xae01580270bae) (w 0x1b7c39b83a5081d 0x1a3c14c86de80ab 0x19ec28f41e18d4e 0x2ec1a987cd0afe))) (q (q (w 0xa5c4cc841d0ea2 0x17c417382e50012 0x176c2d980430676 0x9c045802b052a) (w 0x16fc34b8632874b 0xe141b0819d076a 0x109c1fe8159067e 0x179c279864d0782)) (q (w 0x124c24a856b09be 0x1e04363831f0922 0x1bfc039872f0366 0xb9414882bd03c6) (w 0x10dc145815b0d1e 0x9c045802b087e 0xaa19fc3a50546 0x1ac28d43f58676)))) (q (q (q (w 0x222c157800700d2 0xb940158295067e 0x9c04583a507ea 0x17540228550867f) (w 0x147c37f857f0366 0x1c15788cd057a 0x264c05d80d30e8e 0xfd4172833f082e)) (q (w 0xabe04583a5004e 0xabc14082170d31 0xabe01580270116 0xc5c2bf433f8d6a) (w 0xe961f08954862f 0xac1448521062d 0x694268857a862f 0xc5c205840f06c2))) (q (q (w 0x10ec21f84370a42 0xcfc015828904f6 0x1a941c943178522 0x82c332831701a6) (w 0x90c03d82790636 0xa24024835d013e 0xabc1fa855d0056 0xcfc20e8347074a)) (q (w 0x9e14a8009004e 0x9a418d829f0d4d 0x9c040809b015e 0xa142f4833f0056) (w 0x26ec015833f0502 0x9a620c8027855e 0x22c3ae42958d66 0x9c01582950aba)))))) (q (q (q (q (q (w 0x1eb2013c2690aae 0x109a015c43f086e 0x9a621f84370c6e 0x1a3a14ac095089d) (w 0x9c299423d847a 0x95409e83b6853f 0x17241a1896f0c5e 0x2402157c3470e6e)) (q (w 0xc5e2e4862f047e 0x9ca19fc7eb0a91 0x94c317430f861e 0x172a083c1070b92) (w 0x23c43514393841e 0x146e2ed831a87eb 0x15fa2eac1b30e25 0x185429245d7938e))) (q (q (w 0xa7c0d585d68a4b 0x17722ebc41505d6 0x14e429b81e30366 0x17a6013843f0a76) (w 0x17c62ba86850af1 0x15da31bc43f0c72 0x14942bbc6370c72 0x23b44a885dc8a4b)) (q (w 0x165c2cc4637887e 0x150231cc6370cae 0x175a326c57509b6 0x1cbc27645d78832) (w 0x1c4a276c43f0546 0x14f2332c43f071a 0x574475827f09b6 0x9401e44db804e)))) (q (q (q (w 0x97c017824a804b 0xe14219865d004a 0x2ac20b84db0752 0x52c21d8437012a) (w 0x962cc84970c4e 0x23ac13f88030a79 0x60c21983850752 0x2420b806d00f2)) (q (w 0x56419880250be6 0x87405d818b0122 0x167c1ab82df05b6 0x52c1a3843b087e) (w 0x189c248847f08ee 0xd8432b854f092e 0x13cc1ff83d70802 0x19942a98599092a))) (q (q (w 0xbac17a868f09da 0x5740d58073086e 0x10aa012c0270bae 0x78c389838511de) (w 0xa8c36384930bce 0xf62098437087e 0xea4215827f1305 0xf741c4843b086e)) (q (w 0x2460a581e307b6 0xd9404884130545 0x189c20083ff06ce 0x125424b85e709e6) (w 0xf42a985990926 0x57403981ab004a 0xbac01384370bae 0x9fc0a5870c804b))))) (q (q (q (q (w 0x17740fc84c7092e 0xf621d843f086e 0x9601288a30d65 0x10fc0f1866b0bb9) (w 0xd0402d857c80e7 0xd8c2f6846d095a 0x10dc4be405b87f2 0x1a7c012833c8123)) (q (w 0x57634f833c804b 0x9a41fc891f098d 0x94359403d807a 0xccc2ac40258d6a) (w 0xe8c40281268497 0x106c13a8043053e 0x9a6013843b087e 0x14840fe849108ee))) (q (q (w 0x41c2e486890a3e 0x9421f843704a6 0x14ca151c0270faa 0x5643ff85210d7a) (w 0xb941ea807b0fde 0xaec16381070d36 0xa8c317832d068a 0x41e0128027066e)) (q (w 0x9c21f87d50d8d 0x41e2e581068547 0x11dc27986cf04d1 0xa8c21b8491092a) (w 0x9542e486890a3e 0x1f54175843f0e26 0x41c19e868f004e 0xf3436a4269804a)))) (q (q (q (w 0x85c4b787b9015a 0x15ec32b85708663 0xcc4151849509e6 0x9c3ea82f505d6) (w 0x41c19e802504d2 0x149c105800084d3 0x1a2435585490af2 0x1c4c12a841b0b92)) (q (w 0x14ec34782eb087e 0x232a000c33d004e 0x125427984010662 0x9a400085870b32) (w 0xbd41758025086e 0x9c083833d0faa 0x22a2000c4130afe 0x1604083c43f0cd6))) (q (q (w 0x9a601387d5063a 0x185402185770bd1 0x10fc264868904ea 0x9c3ea8001004a) (w 0xabc2f8863905d6 0x9a419e82eb05ea 0x94013843f0faa 0x1fc2134c57f0002)) (q (w 0xb7c00485f90132 0x14c3ef87ff0432 0x26542bf4331804e 0xabc01f857b0662) (w 0x9c34982eb05ea 0x61348001004a 0x41a01fc0830f3d 0x41e2c38569063e))))))) (q (q (q (q (q (q (w 0x2134c0830ced 0xb6c28d42af82ba 0x8f4341826f0dc6 0x61578001004a) (w 0xcf434f823d9376 0xb6e20c823c855f 0x13e428f84990379 0xd841d784010c12)) (q (w 0x10fc21b87130f4a 0x1f54157802505d6 0x14dc29d4331804e 0xd841ab80bb031e) (w 0x11fc27983ff0802 0x2bc248849500f6 0x167c31b826d0b32 0x10fc21b83190662))) (q (q (w 0x146c1a380270faa 0x418182b90c56 0x8f4012869f05b6 0x17c2198c2af05d6) (w 0x10fc19883d30c72 0x1f54157800105d6 0x9601282db004e 0x1fc3f5841d0a8d)) (q (w 0x942b085390b12 0x8f4000802705b6 0x1e8a000c23d082a 0x157400086b30406) (w 0xc4417140258aae 0x10a210ac2f9042a 0x26042c3895111da 0x124c24b85e70c4e)))) (q (q (q (w 0x10ec21f843703fa 0x160c3f58544847b 0x52c11e857e855f 0x15c415780270faa) (w 0x1b8403d8083015a 0xc4428b85330d0e 0x21441018419083a 0xcf410a831d004e)) (q (w 0x856000802505f2 0x8f60f183d90f01 0x1ad216dc14b095d 0x92c2b14215842a) (w 0x157c19985548497 0xcf4056830e8663 0xbe4012867d05c6 0x83e0008215041e))) (q (q (w 0x20c2187c4190049 0xd8e2bc85870296 0x8441b3c31304dd 0x84601282150002) (w 0x4369822d06cd 0xd9e0128327042a 0x23b427988d30ce1 0x1e0424a83d911be)) (q (w 0x10fc21b81e303f2 0x158a1c4c0270faa 0xd9c2bf838906c6 0x9418e83270422) (w 0x1fb2108c30f041e 0x14842ae829f00fe 0xd6405d813d0c4a 0xd1c11980270faa))))) (q (q (q (q (w 0xd66102822b0b4a 0xd6420a85250bd1 0x8ac3ef85a50086 0xc3c108833d05d6) (w 0x940008205087e 0x9c3ea820f042a 0x9603f86bc8003 0x1e02107c6ed0d69)) (q (w 0x104420581a507ae 0x14b4199852a8423 0x10643594215804e 0x103c0b783d4861f) (w 0x25ca0b7c3e50532 0x9c0b7832d0efa 0x168418b8345007e 0x106c19b8001061e))) (q (q (w 0x5be21f88a8807f 0x1d2a187c1ab0a65 0xfc2ae42198432 0x1bb42ae403f8aae) (w 0x10640008557007e 0xc44449403f8826 0xc9c3b0869f06e2 0xc4635a83370d66)) (q (w 0xd66295891f0a69 0xc4601f83110001 0x83a1b1c36b0ebd 0x922107c0010622) (w 0x9c34487ff0efa 0x18cc1db43118002 0x10ac0dc8385016e 0x124c1eb85e7081e)))) (q (q (q (w 0x10dc0f186c70f02 0xc740008027087e 0x1d841bb8581066e 0xd9e19b803f0002) (w 0xf5c0f181410b89 0x14540d5840f0a76 0x10dc1888367034a 0x1f04349831d087e)) (q (w 0x9c000820f007e 0xc5c1fa4311866e 0x8643e086930622 0x419b820f007e) (w 0x13a2188c5570aba 0x1a7c1b883790626 0x1e7419b803f0ec2 0xc4419383250646))) (q (q (w 0x26ea188c001041e 0xc5e00083110dda 0xd5c19bc0e5113d 0xb521b3c90506d6) (w 0x1c1216ac4b300fe 0xd9c29082d50922 0x2ac14f831b0522 0x9bc13a855d0416)) (q (w 0x270434484150dd2 0x83c013843f086e 0xcf418082eb0dda 0xfc1a380010622) (w 0x9ec16d4001862e 0xa6424f403f8002 0x1042107c2fb0e16 0x1bd41b583ed0372)))))) (q (q (q (q (q (w 0xfc2b842d58dfe 0xaec16383d485b7 0xa240838584858f 0x782083c0010d66) (w 0xda0f0c0010502 0x124c06280bf08ca 0xa8c2f0831f012e 0x25442b485730a8a)) (q (w 0x2fe01385350b0e 0x2fc062c2db0afd 0x435982890836 0x784000875d00f6) (w 0x31408340bf8d66 0xd1c39b80270faa 0x43598289017e 0x1acc144857a817f))) (q (q (w 0x25c32640c58002 0x312083c5650a82 0x1342083c10711aa 0x10fc21b81070296) (w 0x314000827b0876 0x14e401f8530820f 0x105c01380c5020e 0xa2420983470e6e)) (q (w 0x9c05f87d50d66 0xfe2ab855d0002 0x2a401881d5055d 0x25dc340817700f6) (w 0x202c37581b903c2 0x5bc1eb840f0d76 0x14d4142831f0356 0xa240048049004e)))) (q (q (q (w 0x864000828104d2 0x1ec15740bf85f6 0x104c3df841712ee 0x15a400480bf0c0a) (w 0x86413080270a6a 0xa24142828104d2 0xfc17d86b30002 0x69409d84d0817f)) (q (w 0xd5420787fd06c2 0x24041a3895b069e 0x10fc21b821703c2 0x86413d80270876) (w 0xfc17d86b30002 0x41e2b880c5817e 0x2ec06186a50a3d 0x52c21b80091002))) (q (q (w 0x2fc14082690432 0x1a8c15e82e500f6 0x1a9c1448285018a 0x4359803f05f6) (w 0x3fc3ed403f820e 0x26ec01f829e817f 0x150a062c419007f 0xb9420e807b0056)) (q (w 0x15ec0ad81e3052e 0x419d85330afa 0x31401387d5007e 0x107403d833e820f) (w 0x162c347829705ca 0x161c062828b02b6 0x401381070a76 0x56c2bd4107807e))))) (q (q (q (q (w 0xc8402d416f852e 0xf43b48365070e 0xfc182809100e6 0x137c2be857f03c6) (w 0x13cc24985e70922 0xa8c24b8627092a 0x41c16780270faa 0xfc20a8581018a)) (q (w 0x16e2e38000807b 0xb8c13380a90635 0x824347829705ca 0x16c00082850502) (w 0xf601f803d00b7 0xc9c34f8911045d 0xb5410440738002 0x2a418d877d051e))) (q (q (w 0x4013849f05ca 0x16e17d807300b6 0xd1c000822f02de 0x1ce01e803f0832) (w 0xae0d581df0055 0x1a741b0827b08b1 0x4117805b052e 0xfc20c82fb068e)) (q (w 0x1342048c073007a 0x24429d814b0356 0xa5c34e836100e6 0x10fc21b822f00b6) (w 0x413d80270876 0xbec01f8419068e 0xf601f8415007a 0xaa02dc3d90d41)))) (q (q (q (w 0x92c29e833100fe 0xf42ae8333042a 0x162015c03f0832 0x15144a8858300fe) (w 0x9202cc0270a6a 0xf42ae814b120e 0x164013857d0a66 0xfc20c803d0aba)) (q (w 0x1074000802b0512 0x105401f4001807e 0x132c2bf40018002 0x4ec09c851f1236) (w 0x62436983b70fc2 0x12ec4b540258002 0x20340fe80278922 0x6ac0f68025123a))) (q (q (w 0x14ca012c001063a 0xae20986d30b9a 0x11dc25d83090289 0x69405d81fd0922) (w 0x6740d188530a3e 0x2474299880d0c1a 0xb9c18e80250056 0x104c17283d10522)) (q (w 0x401340258002 0x16ac4a881f4804f 0x147c3398027804e 0x5fc2e687e10d4a) (w 0x1bfc207840b034a 0xb43788221004a 0xf2c051832d0006 0xb9c14882a70576)))))))) (q (q (q (q (q (q (q (w 0x2ac054886505ca 0x25420d8413063a 0x7742228548804b 0x14ca015c1f503fa) (w 0x63a01ec57f0996 0x1f243da8457003e 0x160200fc0010a1a 0x15fc299801f0886)) (q (w 0x110c2c3401f9236 0xce4012403f888e 0x2bc153884e804b 0x9431d82e505ce) (w 0xac07885bc80b3 0x94c1db80330276 0x77419c86f104ba 0x4ec4dc802a80e7))) (q (q (w 0x16dc163889502b2 0xcb415d82e306a2 0x106c44c838100e6 0x77419c86d310ca) (w 0x7c28f402b8826 0x150c20981dd0056 0x15ba00fc41b0b5e 0x5644c4402b812e)) (q (w 0x94c039c1870066 0x1c196807704ba 0x914020807280ef 0x2e403b82070592) (w 0x912020c899029a 0x444019407384a6 0x3b402081510232 0x179c2158385076e)))) (q (q (q (w 0xf5c2488493090e 0xac222878103f2 0x1b4c039831d03ba 0xce43ea801f0a86) (w 0x106c2d7841303ce 0xe742bd401f8376 0x12442a8845f0083 0x448e81dd03f2)) (q (w 0x16bc3ea801f0a86 0x106c03d808b015a 0xf6000803c803f 0xf409d83b70ce5) (w 0x11dc39e40779236 0x15fc3398127007e 0x68c36981a50176 0x1bc403b85cd033a))) (q (q (w 0x147c2d8832d1236 0xaec1e882210086 0xb9417380af0be6 0x2194001841b003e) (w 0xaa00fc3390826 0x124424381c50e82 0xfe00081dd03ea 0x3c401f85950a91)) (q (w 0xedc01981a50276 0xf2c378825d081e 0x83c4d986e7065a 0x104c43280730e36) (w 0x9402c801f0672 0xfe000841b0b5e 0x4d432f811902ad 0x11140fc40778066))))) (q (q (q (q (w 0x71424384910b02 0x31604b85668123 0x77403b80f10122 0xcc01a80a680ef) (w 0x3140ee809101e2 0x1484419849308ca 0x16bc2a181dd00ee 0xc7401f85330356)) (q (w 0x16420980730836 0x19042bd4035804a 0x20cc22284970c4e 0x150c0ee89530056) (w 0x6941b08673004e 0x884207840b0dfe 0xb9c28f82910796 0xd4056804705ca))) (q (q (w 0xc20d831d0b5e 0x16400f841310ca 0x17342054027804a 0xb9417383cb0442) (w 0x9400f80270116 0x104c43280590006 0x5400882e6803f 0x22c2d982e70442)) (q (w 0x9e0f58766804b 0x1a3c2bf825b0ba9 0x7ac175833505f6 0x144c013402b803e) (w 0x16042bf84450366 0x7ac00f841305f6 0xac2a880010082 0x1d0200fc41b0a86)))) (q (q (q (w 0xddc3bc402b8002 0xfe0208550806b 0xb9a02cc4490afd 0x9404580a312be) (w 0x1ce3ea81fc804b 0x245203bc0010a0d 0x11142c0409183de 0x51607f8542820f)) (q (w 0x5be10e80d506bd 0x78615d82c10dcd 0x30e2b980c30a69 0x1b020fac49b09a5) (w 0xb740ce420f8002 0x1b9c0f0887a842b 0x22440d1401f803e 0x86600082d083c3))) (q (q (w 0xb5a10ec0010615 0x416c42218002 0x92e00082d2848b 0x98a129c0010619) (w 0x42ca425b8002 0x98e000845e84bb 0x1432133c00108d1 0x436e42698002)) (q (w 0xa7e00085ac851f 0x16e2151c0010881 0x40e342af8002 0xb0600084fc838f) (w 0x1dba0bdc00102f5 0x428542c78002 0xb3e00084fe8593 0x1152168c0010989)))))) (q (q (q (q (q (w 0x409242d38002 0x7c600081f0824b 0x245a16bc0011299 0x44cf42d98002) (w 0xb76000899c85b7 0x20f2000c0010b4d 0x95439443098022 0xc2e14483b70dd2)) (q (w 0xc3646d87e10271 0x198a00fc69f003d 0x882022c043008a 0x27043c24311896e) (w 0x86218bc2fb0512 0x41a10cc4350c0e 0x8541ea43218826 0x1be00d806e842b))) (q (q (w 0x102c20883e70c7d 0x24cc01c83750236 0xcb6190857c8073 0x209a0aac1550775) (w 0xcc644286e90006 0x56c2e586950071 0x37201cc3290656 0x60447443338026)) (q (w 0x1bd219ac6ff12b2 0x6040dc4339868e 0xdac19b884c8303 0xcfe1458966866f) (w 0x2e40ad838f0e05 0x1a5437f803507d2 0x25ea01ac76b067e 0x2440fc81a50276)))) (q (q (q (w 0xd1c41a435183f6 0x1fe41e181110612 0x35c37e411181a6 0xd963ac88a08613) (w 0x18720b1c16311ed 0x2343e94379810a 0xe2607584ea870f 0x1f921ddc4170f49)) (q (w 0xfa437f43cb871e 0x1c0c08d86ca87a3 0x126423e895687a7 0xf76105822087b7) (w 0x231a1fac047027d 0x7bc16b43f9800e 0x2460f1809085af 0x1aba16bc39f05ad))) (q (q (w 0x2684019443789ea 0x3442fe403384ea 0x1d0a21dc1a1033a 0xd7a21fc8e309ee) (w 0x74c057444181a6 0x86e10d88a48893 0x11560e9801b0fe5 0x1b222cc28907a5)) (q (w 0x68222fc2a900f2 0x22404c80710eda 0x83e149820e80e3 0x15ea234c29304a5) (w 0x1e2c40c446d8896 0x1e9411f804f0812 0xa2c3ef86ab04ee 0x125e3ff851e88ef))))) (q (q (q (q (w 0xc9c19587a30b95 0x126e08382890cda 0xc9c01c878f0b95 0x168c13740398cda) (w 0xb9c03285a104ee 0xcf41c986a705c6 0x225a173c1070d4e 0x1540dc880b016e)) (q (w 0x1b7c14c86bb068e 0x1e244b683e9081e 0xb9c24d891d020e 0xb9e1e5815080ab) (w 0x1e1a1c9c2fb00a9 0x10ca24dc12d0826 0x104c05b83cb0cb2 0xecc1b7849b02a2))) (q (q (w 0x85c4b7838d076e 0xbe44d285cb0412 0xe4c48e828905ea 0x26a202ac10700aa) (w 0xa242e587330cce 0x41c48e866d064e 0x2474083866d085e 0xbe61f4840a85eb)) (q (w 0x414001804b1189 0x44c219436f8202 0x112c2c14393871e 0x127e412863c8937) (w 0x1caa256c3770f41 0x1b2c1dc838d06ea 0xcc421944af876e 0xdd41b583af080a)))) (q (q (q (w 0xdd449d44bb895e 0xbd433685cb050e 0x1482143c46d020e 0x41a17ac13b0bd6) (w 0x12b420844c5882a 0xa1c1808058898f 0x132e17f80588603 0xbfc374833f0411)) (q (w 0xa1c18080590512 0x134e236810700aa 0x100c1bb82e70865 0xa0c1c684af0766) (w 0x13141438055020e 0x26ac144872885cf 0x2542fc44db923a 0x82c41785ff0032))) (q (q (w 0x41a274c2eb0fbe 0x1314180805509b6 0xa4c27444db89a6 0xa1c269855d046a) (w 0xc343ef44e980aa 0x102432884e90b9e 0xb9c1d98121082e 0x1314130832d095e)) (q (w 0xc041ef80550e4e 0xa1c34a8255020e 0x112c2bd84d309b6 0xc0414382ff0bb2) (w 0x132c14342e789b6 0xa1c02a8302861b 0x362265c30d0602 0x4140ab85eb0d7e))))))) (q (q (q (q (q (q (w 0x104c1a38417016e 0x136e225854481b3 0x11e424480c50385 0x1b43398159024e) (w 0x17ac05580ad0a3e 0x2e4089811700f2 0x2421981d701b2 0x100c43f83730176)) (q (w 0x9b4407835506be 0xd1c21c84350086 0x131418684130552 0x136c11f825500aa) (w 0x134c1438695067e 0x41c20b84cb05ce 0xa4c04b85fe8157 0x3142258568818b))) (q (q (w 0x136c05585a50416 0xbac34a833f0936 0x134c11a84c5050e 0x104c265830d05ce) (w 0x15408384170aba 0xa1c18084d307be 0x2ae34a805880ab 0x1542a840c58516)) (q (w 0x114c227853281b3 0x12e404b80bb08ba 0xa4c3a185430432 0x15442b3820d03ae) (w 0xf2c2b880b900aa 0xd8407684030866 0xcac1c683b70766 0x15741a380ab06c6)))) (q (q (q (w 0x16417d8417082a 0xbac02a81070afa 0x2ae2368321018a 0x552062c07d0899) (w 0x224c20541138862 0x10b443c41558dfe 0x154083815507d2 0x11b42ae80590156)) (q (w 0x44a0aac2930522 0x180c0ad8879080a 0x41c1f483eb0156 0x2ac083860310b2) (w 0x5560aa832c8227 0x41c10cc4150acd 0xeb4349415582aa 0x24ec43c428786ea))) (q (q (w 0x2ac236828705f2 0xbe443c4287820e 0x41c055846d085a 0xb32145c0ab0816) (w 0x9601280750562 0x120c12980c50489 0x129425382f1097a 0x83402288e3087e)) (q (w 0x159c2b88543012e 0x9402b83790aba 0x5f408981e50726 0xec41598417082a) (w 0xcf443c843304f6 0xef402a840f0b96 0xa2c300836b06ea 0x11b40aa832d050e))))) (q (q (q (q (w 0x9602c81070156 0x1161bb83e30671 0x36202ac8370a3d 0xf4c05c4025804a) (w 0x1141f585510caa 0x1cf2022c6ff07a2 0x12b43bd405984c6 0xecc208840b071e)) (q (w 0x1d41bb87ba80eb 0x3164a280748157 0x8241f481b9081d 0x9d4393823f0b66) (w 0xddc00480490dae 0x12ea06cc07506ea 0x1054031850f0f2e 0xedc36d8413082e))) (q (q (w 0x41e1bb81b880c7 0xb941368069015d 0x7c429440698e62 0x1a2089c3a30a82) (w 0x97c13b882b0106 0x103c1f4842d0412 0xdd408c8415020e 0xa8c2e981130086)) (q (w 0x18c2cd851f1206 0x104c03a814d01b2 0xedc09d80c50796 0x18e20b80250156) (w 0x1054034c3310cd9 0x18c2d0807506ea 0x2ae36b87b680c7 0x5f420a80390975)))) (q (q (q (w 0x1d403183eb081e 0x18e14982448073 0xe203ac0491255 0xc3f94039808a) (w 0x6c0018820808b 0xa2401c40c58f16 0xd5206cc5510073 0x3da083c6fb0452)) (q (w 0x1042089c23b0946 0x99a08cc1a10d6e 0x14422a41558e4a 0x8a60be88d083cb) (w 0x60620581810821 0x8ee09a83330265 0x2562071c0e306d1 0x49a129c92d0f9e))) (q (q (w 0x13bc368425f8ce6 0x6c401b426d8922 0x6c618f81e303fe 0x7740ffc02500ed) (w 0x834188829e850f 0xf64164428b8742 0x1bb417d801e8593 0xb36407860c803f)) (q (w 0x1602173c9190a85 0xc409a4301863e 0x1ffc3c186810762 0x71a186c0470116) (w 0x116c47f41c782be 0xc46179807f0442 0xc8647f85df004d 0x147a196c4150491)))))) (q (q (q (q (q (w 0x6ac0c743318272 0x81411989608667 0x5840b588fb06fe 0x26bc43681328467) (w 0x22341f9433982c2 0x44417d840f1292 0x5840b580b90466 0x65c07f81930672)) (q (w 0xab415c840e8223 0x18b413c423391d2 0xda61498566867f 0x1e22031c20d00c5) (w 0x17f21b9c6a70f96 0x3fc19c438d810e 0x47e1c8811e871f 0x157414586110495))) (q (q (w 0x7bc13484830aa2 0x90423b89b30a3e 0xbfc17580250412 0x5a4119809d00f6) (w 0x20ac0cb838f06ea 0x23ec1c6808b0006 0x5ac0c9816104a6 0x90630883c48467)) (q (w 0x238c12282931211 0x15d2145c20d0ace 0x15442ae828b0482 0xa7c24184e30956) (w 0x26cc0f7841d04d2 0xcf4336851f04f6 0x8cc20783d71292 0x5ac0ac8253004a)))) (q (q (q (w 0x64c1c7807b02c2 0x105c1c6808b032e 0x12419d82768467 0x22c1c68003105e) (w 0x94e02486128483 0xa2e10582210ab9 0x105c1b0887112a1 0x9ec33980770822)) (q (w 0x120c26c828b04ee 0x940f7826904c6 0x8cc31080490326 0x94c045851f0482) (w 0x90603d8197071a 0xa2e01281ef053d 0x161a1c7c04904ed 0xdcc1c8c87104ba))) (q (q (w 0xd84415838f04f6 0x98c26c84110ce6 0xc0c9802503de 0x22c1198621071a) (w 0x94c28f824105d6 0xe42120c197071a 0x7bc012826309b2 0x147c19e867304f6)) (q (w 0x18a40c9840f1292 0x20b21c7c3610466 0x94c024838f0f96 0x5ac1a38357082e) (w 0x9061c681970482 0xb641c7c675123d 0xe3c16e43918aa2 0xe3e1c885550ad6))))) (q (q (q (q (w 0x15321b4c3690789 0x139c25b82dd05b2 0xd6c2ae857d06d2 0x103408c82eb07ae) (w 0x105c08841198822 0x65c07f813101da 0x247c28c4111871a 0x189c14781ef0222)) (q (w 0xda405684e509c2 0xd84012803f07ae 0x8cc04582410232 0x56403d8193032e) (w 0xbac1c7411182d6 0x4641b08111081e 0x64c12081970116 0x15ec0ac816b00f6))) (q (q (w 0x20d40b5857d0466 0x22c12083470006 0x15740b58197071a 0xf4a088c41d0116) (w 0x9fc12d4119926a 0x8ce0da896482d7 0x5941f382150ee5 0x203c3294215836a)) (q (w 0x90606988350006 0x256436582c302b5 0x1fc110425b925a 0xb0e30d874884ff) (w 0xb760ea865d02ad 0x130c432822b0679 0xc143ef808b0c92 0x25040e681a28457)))) (q (q (q (w 0xd6e2fc85ef01a2 0xd6c32989870a7d 0x14c0f585f90dae 0x159c03a864886b7) (w 0x51c0d8438d86b6 0x2c24c8467006e 0x26410e80090982 0x8ac2fa85f9012a)) (q (w 0x108421c81eb0a86 0xe34344823503c6 0xc242fd85e48017 0x214c46140378bf2) (w 0x17e4004809b00ce 0x23620a3c0530c92 0x3e40e6815701d6 0x3444a081370ca6))) (q (q (w 0x3ae02986490bf2 0x240a380670bc9 0x19e32485f901d6 0x94c32f819705b9) (w 0x17d4161809d01fe 0x19c003854301d7 0x21540f5800b0512 0x3aa005c83f00a6)) (q (w 0x150c075c00700a6 0x215441f81eb0512 0x20bc33680ea8363 0x1d4045860d0a7e) (w 0x6c43ef835b0f22 0x14c42a81eb0006 0x3ac31d107e 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2596448044913134028016010284892207),(5,113807842836543),(6,8929206034605582499975),(7,10847144907794660253719),(14,10330573039829757640714),(15,9187514494833112236232),(18,129),(19,1441222257891827768),(21,68726859194416),(25,596749668299977667944559788171),(26,9335174030110970667191),(27,73148535414792858807484554),(28,9335174030109896728654),(30,136351656558640),(31,16107815023),(32,16107036751),(34,8043712770123626561671),(42,102266997907502),(44,576521229604159536),(45,113643749973274493660618808),(49,103367400792108542871592982),(51,8855369501120509591615),(52,596756620213934444997504524488),(55,109413756493959),(56,7932942225992777425031),(57,11807033199945849487408),(58,932321545165684799),(59,576521229604192304),(72,1441222257892270127),(82,6899911046515666509959),(85,114363102052491),(88,222104838873135),(94,7504798598752878630140239046606888),(95,69520134529876093897367686),(96,14765654105),(97,8855473083357954695207),(98,5050916748836174194180938469269646),(99,74962256293718159898493070),(108,1139547611097399374),(113,33853797224871843798065196),(117,8855369503320070021259),(121,132506722099376),(122,9187564032779745624237),(131,8560329705974331482318),(133,1918682085339187970058),(136,1121499123834839191),(137,23576857725379736531984394),(140,1121529914053157037),(143,72845344643625127272333452),(146,38689684790613918022451238),(158,100067437764751),(159,1085463729074946190),(162,96218744184890),(163,69520872404142641638326335),(169,16107577518),(170,576521229604192312),(173,16174973137),(174,120411020460232),(177,968375087236817043),(181,12322934008474315046926),(183,1040455773166362759),(184,1103514961828012178),(189,563010430520672298),(191,14429921343),(192,1121523865061081256),(207,330794342172799683370721218246018749218966),(221,16644513974),(222,175930450837551),(224,1414163272303001642),(225,1414163272303001626),(226,1414163272302936090),(227,38689869474233485082574874),(233,842269348727054478),(240,7932924208295196278922),(242,65894094963313153764573319),(243,16912982202),(244,8154442779661491069126),(248,4722830383871055749134),(250,2990435),(255,60477300768816),(256,36272091640008665385730100),(263,316947410733069348378386087962),(264,75264192533107112520695868),(266,9187573047676252905653),(268,2072666),(269,8523377660583778271367),(270,1558296054712582170),(272,1540279456911376406),(276,136904768463029),(279,1135044011537080521),(281,9187573055923462529205),(285,8486322025807343861928),(286,4612231017210392854584),(288,69823804974949733995307183),(290,1540278906820018198),(293,1540279456911474710),(297,932347938948300939),(301,1121528813870055600),(302,68726859218992),(303,91282754313489930300735502),(305,227057741971518),(306,227808473316528056540720521230),(307,237503102435390),(308,230906032668734),(310,15201202598604197003326),(312,936862535503896711),(319,1540279456911376439),(323,60477300760624),(325,28723494959),(327,228707009413182),(330,11585253399457786454071),(335,235304079179838),(337,233105055924286),(341,995415378779332754),(343,4722911482202070597687),(351,7859263338288086687922),(352,4722929492202801938491),(355,38689906390267671071047742),(356,316950433453550347811132506174),(358,8523413676186657964167),(359,37783396492997435882717244),(360,4722861911817964634138),(361,68727060521007),(362,75264524642109967363121334),(363,7583793199),(364,846820508149126327687409426454),(365,70376126611503),(371,1441290431706366000),(374,1824024375511933004),(378,131955288260657),(380,1139547610493419733),(384,16912195675),(387,27808651550416138681237526),(388,1089998117309702279),(389,72846267115957694573904048),(390,596756922740532746384017907851),(391,1491001),(392,36574249186331140179820599),(395,9187564042676088807631),(400,38690238431632957477675030),(406,139101912785034),(407,12618090910408166268998),(408,93469629595694),(409,1396149973036613654),(410,76171514204273961841918163),(411,9298280541963484094633),(412,72844680538322124993282214),(415,981898531508961418),(417,1040455773166624934),(423,69823804979453883109982342),(424,96722588789161495926128700),(428,13577884615422711234614),(429,62871780396262181982388287),(430,120410416005259),(433,75264524642109967430238414),(434,9187446934790850674869),(435,76171514199764864320585902),(436,13651572463043227607090),(438,138554640228553),(439,8486466158038588162219),(441,9335174029561080455375),(444,972895731307700371),(449,9150666051479267508390),(451,972895730905047175),(452,8929061901823307538601),(459,131957301805227),(461,1080990366889271354),(466,8929264587446643253417),(477,1085495067505418427),(481,1040432681274704047),(483,626472924366146514227314466984),(489,1121528813870252205),(493,8782736489774992840211283675832334),(494,1540340479873966102),(496,1040455771153162409),(506,1085463729074946187),(508,96768768565387),(539,8486326530506415587471),(541,6899911046515867697290),(543,284757342233196325944519417870),(544,1040455772025577647),(548,842269348727013518),(550,27506161805062804009533446),(551,11585073225236054728730),(552,75264524642109967228846280),(555,3449143),(556,1121528813870244013),(558,3547451),(559,4908882930626186248010804323598483),(560,3449113),(561,3547417),(562,3416349),(564,12765664862997775466522),(565,56826413423925238221193367),(567,75264155684704447117074579),(568,162181455118376),(569,842269349062525062),(570,3350827),(573,70126220951324129169359015),(574,3547439),(575,3383607),(576,4612172457768638677040),(577,3449175),(578,3547447),(579,3383611),(580,3416379),(582,10335928343),(583,1441220604195176496),(587,7933036814229268684846),(588,3547457),(590,1094477526070509718),(591,76473081481802727489659084),(592,3099395317540793450536),(596,3481935),(597,3514703),(599,626472924402985975673557475504),(601,3383639),(603,3514711),(606,3416411),(607,3514715),(611,9187564043775399035049),(612,76171477306276165937881288),(614,1139547610493460696),(615,3481959),(616,316946806270213578210335457328),(618,4132561611054912176172),(622,309521584070549424160954171448),(623,3383667),(624,3416435),(625,3449203),(629,8929061902373466005673),(632,37783396497499936803749944),(633,3449209),(637,69521315270132644193656966),(640,1441222253663969336),(644,1135039612819210412),(648,316947410474810426097557692478),(654,131956831797359),(656,16107552817),(677,1049465170840576134),(711,131956832059503),(712,1040449725315334286),(713,113813011112078),(715,3088705),(718,1117024664621293736),(719,9150666051479267770566),(722,977397681265098894),(724,119860392173706),(727,12483739711),(728,12483674175),(729,118209782169742),(730,1396182408629731366),(733,132506722082992),(735,1044962122311065775),(736,96217066496134),(737,1441249196128043067),(741,16980353224),(744,136905573728361),(749,14698111110),(753,1035948325181448397),(754,1040432131183337622),(755,3416445),(757,113811266068650),(759,12550627462),(761,96217603424395),(762,102816082477195),(763,102814404690054),(764,113811198787734),(766,842273747645841542),(769,1139547611097399480),(773,1044962120432017583),(774,1040432130981970062),(775,76473708761179823231574216),(779,2064445),(780,102816149790859),(783,76171477306276164662591656),(784,16108011631),(785,102816686727315),(787,3481969),(788,16107552879),(789,127007553347719),(792,76171477306276163790143656),(793,101716705263788),(794,113809252540554),(798,981899081869263046),(800,13577380161131920351280),(801,13892706350),(802,16643465271),(803,8486466158039661658246),(804,12282159242),(805,936862532081139847),(807,1085497817895248080),(809,837765749099577482),(810,132505379938511),(813,132506655105243),(814,103915594293390),(815,96218677321870),(816,11843327642267988451354),(817,96768432914478),(820,132506722107501),(822,132505916866767),(823,1085463729074913426),(825,16106528815),(827,968387733029568659),(828,8486470663288824971407),(831,968382784086392978),(832,1040449725315760270),(836,114363102478511),(837,131953543487656),(840,118211594518678),(841,139102718132424),(842,16711885004),(843,16644513965),(846,9298280542513307254996),(847,14832853192),(849,9187577558973267247304),(850,9187559531376926834827),(851,14228791503),(852,113813011087535),(853,132505044336838),(854,69520134534379144305860742),(860,1121530462063894697),(865,127007620407462),(866,136903627784342),(867,175930249560120),(868,138554371711148),(869,1121528813870252208),(870,132505110650929),(873,1135039612819579088),(874,1040449725517127830),(875,114363102093451),(876,1085494518957400233),(877,1035925232752582790),(879,1040450275608510671),(881,114363102478471),(882,132505044336775),(884,8486466158589753508040),(885,9187577558973267239112),(887,599232499111769452597506064552),(888,15906570445),(889,116010826260627),(891,12214804537),(892,1121523315976364201),(893,8560329705974331457736),(895,1121530463808970968),(897,1121528814205984976),(899,101167352135815),(903,175930249535536),(905,72846488431799447537041464),(906,127000640020519),(907,119859250946183),(908,133603012305043),(910,118209782145162),(913,1121529914053157077),(915,69521130771167260804972683),(918,11745247375),(920,8929206035155875692742),(921,132506990485703),(922,130305953980587),(923,74962330121229603585056975),(924,100617260679306),(925,1040450275608019079),(930,35727181026143460592583092875350401167),(935,8560329705972183711912),(936,8929061901822569136274),(937,1089998115900416135),(938,136905574121529),(939,96768164479022),(940,136903762043084),(941,1121523315976560841),(942,1094492920978464918),(946,9298280542513911234761),(948,14020088512500852293692),(949,1139547610493149365),(952,842273746773524627),(954,1135041812513849533),(955,136901614297260),(958,136903627743435),(959,623997044361407791259610415304),(961,1044962122311327951),(963,133056410730662),(965,9187564044322335940742),(966,1139547611365736648),(968,114363102224523),(969,12618090910408166268950),(970,819750800968704143),(972,1094493471136735379),(973,8892375598502281568394),(974,9298280541962209190092),(978,1135039612819472587),(979,133606837706953),(984,1040455772629557383),(985,1044962121035997319),(987,113809789468811),(988,9150666051479267909830),(990,981904030141407378),(992,9187568539678377894089),(993,119861331747017),(994,37783396492985339241529400),(995,1139547609419407541),(999,1135041812513890484),(1000,97318457401482),(1002,16644489273),(1003,968387729405624455),(1004,38690238400125902296408112),(1005,8486322025257252274310),(1006,1044962122311000233),(1007,114363102445743),(1008,128106460790951),(1009,1040428282691272873),(1012,972895730300936330),(1015,98416425255046),(1017,8043712770123626561674),(1018,130304208887976),(1020,1040432681274695830),(1021,1523773),(1024,576490992094724118),(1025,11437499272096421175334),(1034,117659959222411),(1035,100615649869962),(1036,101167352037514),(1037,1135039611141693582),(1038,1121528813870399654),(1039,72846267097939447437975686),(1040,8043712773423704948874),(1044,1859699),(1045,1049465171377447046),(1047,1035947225669755014),(1050,8523413693231168536710),(1052,1523775),(1055,1425471),(1056,102815948431406),(1061,132506722140336),(1062,127558852501670),(1065,118209782366271),(1066,1491007),(1067,118209245298823),(1069,824256600088952967),(1070,98967926169768),(1071,101716906614955),(1072,119858981978175),(1073,138550679928895),(1075,1040455770549117063),(1076,12618117945200271351830),(1077,792727003308638254),(1079,132503232192687),(1081,6789226075725338370219),(1082,6863013053119621095596),(1083,1121528814205984944),(1084,132505916866772),(1086,1117024664621359272),(1088,1121523315976298665),(1089,1121524415823773900),(1090,569519219266552935536223912070),(1091,1117010367546597430),(1092,576949579437753854169768378502),(1093,131955691233486),(1098,96768768655499),(1101,968376736503939206),(1102,981898531710288010),(1103,1135044011469701289),(1106,981898531509231754),(1107,73146875099735434166681735),(1109,10334953487),(1110,1049437680969285774),(1111,1067455378080784550),(1112,108202919607636519172038694),(1113,1135039609061081193),(1114,103916131229846),(1115,1040455771018895529),(1116,599232500292500697545736077446),(1117,101167351849095),(1118,828762948562706598),(1119,133602945056915),(1120,569518312424582741825109966982),(1121,569518312424582728630970433670),(1124,828762948294213779),(1127,828762948495360138),(1131,911198830800934786123073978416),(1134,100615649910926),(1136,73148904457777767224107183),(1138,9150688575523980214422),(1139,842273747646120104),(1140,1135041812513841332),(1145,113648177709826065356980280),(1146,539804728908916651923290013831),(1148,1040432681274720431),(1149,9298280542513306992820),(1150,1040449723772100783),(1151,11437499272096421175318),(1153,15435948079),(1154,75264524642109965081100456),(1157,134702590951592),(1159,11437801014920722300950),(1161,5030639288877022623496438497558675),(1165,13825335343),(1166,16644964481),(1167,202317723664463),(1168,1040455772629491847),(1169,932341891634380939),(1170,8523413693231168536719),(1171,7637789812264853913735),(1172,824255500577259655),(1174,1121530463808970936),(1175,76171514199765414411894955),(1176,9187564037728286400716),(1177,136905372541104),(1179,120960776306895),(1180,14362288217),(1182,842267148361449518),(1183,1121528813870096557),(1184,932341341542989959),(1185,1135039612819177521),(1187,126457662529583),(1189,1040432130646196270),(1191,12618550336945597931607),(1196,1121528813870317752),(1198,96723363809117767064813615),(1201,1135039612819316912),(1204,16107036719),(1206,1040450275608486038),(1208,72846304009446391815987376),(1210,1040432681274458250),(1211,1040449725315334283),(1212,1035947767908229147),(1215,968376736504209471),(1221,968376736571383955),(1222,1085468127255666827),(1223,1094492919300546707),(1224,69521167570066619963170950),(1228,968374536943911051),(1233,96217603334167),(1235,1085466478122492076),(1236,74962293182698311858643142),(1238,1693423836756607063),(1239,1085468127255675049),(1240,788214607252701318),(1241,15436726383),(1248,1121516718302814411),(1249,131953811923116),(1250,7637789816663504404615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1924033828906b5 0xc7c41f885500ea 0x794004400b8016 0x19e2fc80a10132) (w 0x104c01b89c5028d 0xde0f580670a92 0x104c42980b702e5 0x1834144822302ae)) (q (w 0x152435485930cbe 0xbc1fc802d0dae 0xdc00180070bea 0xbe02981eb0bf2) (w 0x222414483bb0065 0x3fc075814d0c1a 0x192441c809d0c32 0x2c01780870116))) (q (q (w 0x154441f805310aa 0xbe069851e8017 0x9da019c2df105d 0x68201bc27904a2) (w 0x21417440678222 0x66a03ac217054e 0x13c057406780ce 0x51e1bb83b881d7)) (q (w 0x33606681b700cd 0xe20b9c0d10a3d 0x264201cc2610eb2 0x1427d419b800a) (w 0x9e22280268363 0x5aa0f2c0fb07e9 0x994005416b873a 0x94600286ac8457)))) (q (q (q (w 0x242132c2ff05f1 0x110c02d40918896 0xb0e20b833680b7 0x1ba216ec1eb0a01) (w 0x7ac14342df8e4e 0xbe60d78310850f 0x230a188c4450641 0x112c268432180a6)) (q (w 0x62238000866f 0x25721a8c44b06a1 0x67c36a435b83de 0xe360f783da833f) (w 0xca0fdc02503f5 0x110c16440338032 0xe3e0da83c68593 0x21c8c91d11e5))) (q (q (w 0x85c0cf4001873e 0xe4e44f857a833f 0x147a1cec5eb0a3d 0x32428f413f827e) (w 0xda627083688743 0x1f8a1d1c1b30a8d 0x9a1d6c7dd01da 0x52c03b43bb835a)) (q (w 0xf1e0ef87d8878b 0x10421e5c2890f21 0x53c0a343d18d2a 0xf6e2908076828f) (w 0x70c0e080230215 0x42e18b815c8047 0xf520aec64f0765 0x1e640b6898f080e))))) (q (q (q (q (w 0xa9c03a83451226 0xaba03ac79902da 0x10bc39941c38526 0x147a153c6210b96) (w 0xa2431e42af8d12 0xa9c193832b1366 0x172c14287de87bf 0xa9c1ef858f0a3a)) (q (w 0x8c41d8837e854f 0xdac076815687bf 0xfa6143854487c7 0x9415186270756) (w 0xeae2d7818106c2 0xf7c20288fd0481 0x20e402c42418166 0x90420883df834a))) (q (q (w 0x4ec01281530756 0x9ec1a384170166 0x104c219820707e2 0xcf4140803f016e) (w 0x1672120c1170236 0xeae05982310f1a 0x94130800b00e5 0x4ec01282670932)) (q (w 0x10cc12083ab04ca 0xcf444582610016 0x15fa1f5c1170236 0x150c2be853305f2) (w 0x167c36f820b0aba 0x222c13283eb0c42 0xd1c20b8205057a 0xcf412083ab0826)))) (q (q (q (w 0xbe608b811b0866 0xbe41f881b907a1 0xeac20980b3016e 0x46c219833d0482) (w 0xf7c1e841b9822e 0xbe601280b707e2 0xfa21efc02500b1 0x2c151862711ae)) (q (w 0xbe4445826504c2 0x940a985bf0c42 0x4ec12083ab0372 0x104c1a38433082e) (w 0x45c08d833d04f6 0x6fc377807282a7 0x2cc05b82670932 0x147c48d80250b62))) (q (q (w 0x1d3c04588e48373 0xa2413281b90df6 0x21e41d8814d051a 0x2cc05b813b02a6) (w 0x104c1a384170866 0x46e08b811b067a 0x46c19583291105 0x6e6467851e82a7)) (q (w 0x7ac120c4170a85 0x90604b8240851b 0x904107c025041d 0xc740a982a7051a) (w 0x46c19385670236 0x15720a9c4130afa 0x172c11681530e62 0x46c19384130652)))))) (q (q (q (q (q (w 0x54c266811a82a7 0x54e179826c8237 0x942ad89ad0ad9 0x9b61de87648483) (w 0xa3643b82590d95 0x4e43ed801b0089 0xa24339404580a6 0xbe61928930854f)) (q (w 0x28418ec08701d5 0x9c613881a0864b 0x9c2194c1e30af1 0xc22139c2730032) (w 0x8c431e43098836 0x84e1bf82030426 0x84c144837500d1 0xc2407783250812))) (q (q (w 0xe042d486e480d3 0xc94001806906fa 0x23d2034c0ef0612 0x3be00182030462) (w 0x3bc1bd80cd06fd 0xdc06240ef9176 0x19c45d80d10036 0xe04076830a818b)) (q (w 0xc2407780c5113a 0x13c19280690006 0x11a412e856e80d3 0x3be28e8058818b) (w 0x9400581210ce6 0x84e0d2830904c2 0x250409b80f91385 0x84c28f805101a2)))) (q (q (q (w 0x8c61b4828e8427 0x640cc81cd0639 0x14406889410fe6 0xda610983250006) (w 0x9ce139801104e1 0x4211840d0b19 0x8d4139827b0752 0x25416b80c50652)) (q (w 0x8c41eb8417063a 0x147c10980690aba 0x136414f84bf0a42 0xda428e857b04c6) (w 0xc9418480250016 0x620d857d04c2 0x84c00081590e0d 0x1b8a062c2890003))) (q (q (w 0xc9400180c50f36 0x3ba000c00100d2 0x21c0d140698a42 0x3440008926818b) (w 0xdac3d940d18006 0xd1a109c57b01df 0x32118c7b10832 0xc38e873b033e)) (q (w 0xc4ba40d781ae 0x69419b419f800a 0x18a43d98361033e 0x35c068851f0286) (w 0x98400580ef0462 0x34413d862a81a3 0x1445340d18426 0x3be00189c481af))))) (q (q (q (q (w 0xc720cfc2fb070d 0x28e00280030146 0x1a2413881a500d1 0x94130800b1382) (w 0x34418b833b010e 0x1a60cf80010146 0x1482109c14b050d 0x1da118c13b1252)) (q (w 0x2c31082310ff6 0x13c068802504c2 0x19b203bc19f0002 0x28c034807705f2) (w 0x192a034c19f0002 0x2343eb40778022 0x34632a89a88147 0x12e001804b017d))) (q (q (w 0x147a05fc1e904dd 0xe7c02c419f808e 0x2d434540598286 0x1e5400b87d683d3) (w 0x131a118c343069e 0x73c0d1426f86ee 0x20d400280190ea2 0x1d4a138c3470f0e)) (q (w 0x20d400a80190892 0x1832139c0d30882 0x21c0048047028a 0x34c1a388bf03d6) (w 0x51424e8542828b 0x215406981eb068e 0x148a0a2c1ef0a3e 0x7be0f785b10836)))) (q (q (q (w 0x21720bfc17f11f9 0xf8409b85e502ee 0x1bc16680150032 0x34c220817f106a) (w 0x21540a281ef002b 0x52037c00b04c2 0xd1c41f800b04c2 0x7b4299806f077a)) (q (w 0x22ac18340158ae2 0x17441a6406f8456 0x2ec0ca83d70afe 0x179c09c84290ed2) (w 0x12c402380ff099e 0x21c1228009096a 0x10f421c807b0102 0x13520a2c00b041a))) (q (q (w 0x740b5842b05e2 0x12c423184a90bce 0x10e412284b9096a 0x9f421f401d8016) (w 0x7403e844d05e2 0x117c05c82b30212 0x32409781d502fa 0x2402b81690ee2)) (q (w 0x10ec021804d034a 0x8e40a285f5015e 0x15f4149806f046e 0x25fc0058305041a) (w 0x78c18f80150836 0x544bf855c802b 0x17bc324885a802b 0x215400a81d1013a))))))) (q (q (q (q (q (q (w 0x15f200ac83f1072 0x6bc0c7401d87aa 0xe2c23a84d680af 0x434010803b01ee) (w 0x44a037c0a70856 0x87408680210076 0x122425e80a7038a 0xbcc13f402188ca)) (q (w 0xf4c1b581068077 0x29e0bb85e480fb 0x32613c80310fe5 0x88c32380311139) (w 0x4261b5892e81ef 0xd52086c0d30ee1 0x44e365836b04d6 0x1cdc17d811b07c5))) (q (q (w 0x21f20a2c3470f06 0x3cc083417785f6 0x183a0bfc36b0d96 0x59443741af8406) (w 0x170a0e8c8f90786 0xe1426083b70932 0xc7c1608097043a 0x48c0e041e383be)) (q (w 0x127a091c15f1006 0xbcc2b641ef864e 0x83611082450526 0x2ba10ec41b0af9) (w 0xa2413a422b8cf2 0x81411680d0846f 0x104c2be40d18702 0x8e623d8356845b)))) (q (q (q (w 0x1672135c0190fe5 0x9e61aa82770762 0x7ba13dc14b0b09 0x9414f41ef8656) (w 0x57c0d3802284fb 0x10642be402381c2 0x5960b2857c84ff 0xfba14fc3e70af9)) (q (w 0xf342be42b3877a 0xb361e7857c8583 0x7f2178c3c90af9 0x940fb41fd804a) (w 0xbe601283fe83ef 0xfea182c0250801 0x941fe4307804a 0xa6614c857c8613))) (q (q (w 0x15f214ec29d0af9 0xef415442a18542 0xab61de82ac8553 0x1092158c3bd0561) (w 0x94215431d804a 0xc9e0128426864b 0x107a195c0250851 0xf942be4337877a)) (q (w 0x5b60b6857c8677 0x1a720fcc02503f1 0xef43984347877a 0xda6391857c869b) (w 0x99a131c02504c5 0x941344267804a 0xa3e012828e84d3 0x15f2151c0250545))))) (q (q (q (q (w 0xef43a9437b8e32 0x8be1de822e86fb 0x1f021c0c0250a21 0x1e9c2be4387877a) (w 0xea61de8750873f 0x1dfa1d5c0251001 0xef43ba43c3877a 0xb1e01282c68793)) (q (w 0x23821e6c0250c81 0x9416843cf877a 0xf561de87ce85a3 0x6f2092c0250249) (w 0x940f841bd804a 0xf861de873683e3 0xb6a1f1c3bd09d5 0xef400642db804a))) (q (q (w 0xf963ae857c801b 0xe921f3c3bd1171 0x9403943a5877a 0xcd61de833480e7) (w 0xe321c4c3bd0711 0xef40b8438d804a 0xfa61de88e882e3 0xb720e3c025038d)) (q (w 0x8cc2be42dd804a 0xfae1de88fa8467 0xd6a08cc1190af9 0x8542be435b804a) (w 0xf6e01283da842b 0x5521e2c0250789 0x941e34155804a 0x70e01281c2878f)))) (q (q (q (w 0x16203ac0750af9 0xef406b4059804a 0x9ce1de827281af 0x9c2037c02500dd) (w 0x22fc2be4271877a 0x5161de814487df 0x78a0e8c1d10af9 0x6c33f4025804a)) (q (w 0x78e04480050892 0xef6430801510c5 0x78a00ac0150b01 0x542b341e3809a) (w 0xfc60f185ee802b 0x1e21f9c1e30011 0xb9403682c50306 0xbec3e2857e80f3))) (q (q (w 0xb1617581ed0356 0xed42bf803f059d 0xb143f487e10422 0x2e408b811d0266) (w 0x20c2fc81ed0312 0x75c2c0821d07e2 0x10742b383010396 0x6b411e411d882e)) (q (w 0x10340bb840e8267 0x5f4099857f125a 0x159c0f68301023a 0xa6c1e48581083a) (w 0xfc404181c900f2 0x87441483ad082e 0xe4c11d40798396 0x6b409d814b0afe)))))) (q (q (q (q (q (w 0x1e44d9815503fe 0x7b40c481d70396 0xfc41f980830bf2 0x1ae43754079882e) (w 0x22cc184411d913e 0x15fc0d683d90722 0xfa408e41338b02 0xd2c0b5411d816a)) (q (w 0xd320b5c14b079a 0x15ec284854b0806 0x15441eb82c702d6 0x12ac13184d90ae2) (w 0x5520b5c9b304fa 0x5ac0c381a50c2e 0x4ac099811d0172 0x1ac27781d501f2))) (q (q (w 0x98c148829b00be 0x7b40f189b30456 0x20c2fc80af0086 0xf64184405f87e2) (w 0x15ec40e857f035a 0x20a44268361123e 0x136420b8581043a 0x10342bf40f989de)) (q (w 0x6943f085b507aa 0x1ac0c582e905ca 0x4bc0ea815902ce 0x9a422b80f90176) (w 0x2bc0f6818904c6 0xfc404185f90aa2 0x107410e841700be 0x754035869081f3)))) (q (q (q (w 0x213409e812f0b76 0x4761f88083015e 0x13e424c861703f1 0x15fc0d683d90612) (w 0xd841b5858103da 0x17c07c803f023a 0x107410e841700f2 0xfcc04185f90312)) (q (w 0x6ac0aa405f87e2 0x14cc3a2898a80f3 0x2404180af0bf2 0x17e1f881e300be) (w 0x4ec2fa807b0755 0x3fc09c80bb0c32 0x2664299805f008e 0xb7207cc05f07e2))) (q (q (w 0x12340c7847f0922 0x2ec0d580f90b5e 0x26c208ec8570b82 0xc42f5413390ae) (w 0x4f602986810012 0x124423f88030a85 0x4742a1416b83fa 0x3e40b5813b07f2)) (q (w 0x2ec0f68189000e 0x4f41868144823b 0x4f6003800312ee 0x516248847f11fd) (w 0x17cc03d81fd0a86 0x225409c813b005a 0x7b402380f9023a 0x5ae3ea83de823b))))) (q (q (q (q (w 0x5bc0d5811d0011 0x34c138411d8106 0x5de18082c882df 0x16041c2801f0afe) (w 0x107420b80150ace 0x540bb401f9366 0x10742b384170b02 0x964101801e82ef)) (q (w 0x7e08a84170732 0x15741c082eb0de1 0xe6400a8567003e 0x154408a8417083a) (w 0x268c031401f8ae2 0x81c15640638ace 0x105436483990636 0x7260168007022a))) (q (q (w 0xb4080855d00c6 0x9f425b8115020a 0x14ca031c54303d6 0x16040bd815f1332) (w 0x4140168101082a 0x7c0318543022a 0x26cc07885510ae2 0x25c0e3417b8e6a)) (q (w 0x5ec2b389990a66 0x4042a1802d00c6 0x15442b8801f020a 0x1cd408a80f11366) (w 0x266408e8532803f 0x7c031c8290be6 0x105c08a8101005a 0x5bc40a85f2823b)))) (q (q (q (w 0x404016801f023a 0x15fa08ec115082e 0x5de414836702ee 0x5ee414889b1069) (w 0x13cc05882ed060d 0xd84134812507b2 0x157422886fb0afe 0x5d40bd80bb1136)) (q (w 0x246c0bb86d90fea 0x3fc101824d0a3e 0xe641ca80150b02 0xc014811d066e) (w 0x20a408a80f1070a 0x7840b74029803e 0x17c41a40b181a6 0x20a41ab83af10ce))) (q (q (w 0x40c0828417072a 0x17e00f8029022a 0x140c27981ad0611 0xd841ec8301063a) (w 0x4a408485090afe 0x1604058853300be 0x40c20b81cf072a 0xe142b38029020a)) (q (w 0x722014c01f022a 0x414080802d00c6 0x1cd408a8029083a 0x4a4084401f803e) (w 0x12640fc4029903a 0x1fec18083250a0a 0x7c10e822d1072 0x7c1168581070a)))))))) (q (q (q (q (q (q (q (w 0xb600f827f0ace 0x1fd4318816510e5 0x404082898d03a2 0x4541168395043a) (w 0x4ec180848080bf 0x160410e8543070a 0x1bda031c01f045a 0x7c01681a500be)) (q (w 0xd1410a402d8afe 0x694031405f8466 0x1fd414f8109125a 0xe6412c8101028e) (w 0x8b408a8395005a 0xb9a031c01f043a 0x126409d83af0eaa 0x26cc06e8267115e))) (q (q (w 0x20e4082800300c6 0x51c3fa805f053e 0xe6412c821d0202 0x4541168395005a) (w 0x9fc2b3801f04fe 0x14c081401f803e 0xa0c12a879104ea 0xb600f81150732)) (q (w 0xb420b83cb0209 0x412016c01f022a 0xe5412c84170f22 0x45400f802d072e) (w 0x18e05a838e805b 0x9a2058c04d0a3d 0x14d2080c7930906 0xdac1ac40918122)))) (q (q (q (w 0x179c193410986c2 0x10c0f841158926 0x4a60a6851e823b 0x25c16e81dd0cc1) (w 0xc120b2c5670a86 0x3ec491416f86c2 0x10540d5816482ef 0x62a0bdc22d082e)) (q (w 0xaa2007c18d001e 0x20a441a418b8572 0x7264148924838f 0x4e205ec1db0179) (w 0xa1a0e7c04d01aa 0x6cc16d41e38282 0x256448586fe83d7 0xfa0a7c14f029a))) (q (q (w 0x6b40fc41ed934e 0x28410d85ee83e3 0x12e424c80728423 0x15b41058293048a) (w 0x844057807b114a 0x12e424c81f08423 0x2c452820b041a 0x1074108421584c2)) (q (w 0x4ec076815706d6 0x14c129813706ae 0x3b641482610016 0x88425c84850665) (w 0x2ec0c082eb0a66 0x264057807b0196 0x82c130800b00a6 0x20542fa418186a6))))) (q (q (q (q (w 0x15fc0c082118012 0x3b607688291242 0x1f7c30c83b103d1 0x60420e87f28303) (w 0x20a40768355115a 0x43423940ed80a6 0x430682530c92 0xaca086c05301a6)) (q (w 0x72c1248187040e 0xec44568689083a 0x14c09b80c706ae 0x121448741819052) (w 0x2294105820d0972 0x2ec130800b083a 0xfdc3ea81bb0302 0x1c00287ef00f6))) (q (q (w 0x14c04c80af00ba 0x14ec44384dc80bb 0x75c10582150a5e 0x4d40ea841d04f2) (w 0x1fbc414805d0cbe 0x26405787d500f6 0xfdc0298005000e 0x176086855d01da)) (q (w 0x17410888291241 0x105c0e3805d821a 0xd8418440ed809a 0x59c396410d87b2) (w 0x4bc02685ef03aa 0x1b403d8332826b 0x103c084818b0012 0xa8c22b86270452)))) (q (q (q (w 0x2ec2f7803f04d2 0x5e420e83bd0306 0x4260be8185125a 0x14ea0b3c31f059d) (w 0x59c120417983e2 0x13cc24c817907b2 0x59e1de826904ce 0x140c27986f70611)) (q (w 0xf641b083010ed2 0xfc2c0856712c6 0x4242bf816703ae 0x2e409a81d7083a) (w 0x3b406580d3025a 0x105c02e804d008e 0x13620e8566808f 0x4dc09d81ed03fd))) (q (q (w 0x2e442a805d0196 0x21543ea81548197 0xf04149804c81db 0x12644a181f6809b) (w 0xc9c278850506c2 0x4262c0803f0afe 0xe2a02dc05b0afd 0x134087834103ea)) (q (w 0x13bc24c84df03ee 0xe9c127805b09f2 0x1362bf83d9007e 0xc2408782ef01c5) (w 0x126427981f705f2 0x1343b485050a06 0xf6429986450212 0x15fc01f8581074e)))))) (q (q (q (q (q (w 0x5d442a834901da 0x185c2ae805d0196 0x55a026c417008e 0x20a44408137103a) (w 0x32e06a85f680b7 0x14ea06ac3330a5d 0xd8c13640e38666 0x89425040ed88a2)) (q (w 0xcac122810f056e 0x38c1498101064e 0x115c104824d01aa 0xa3c2f382690906) (w 0x103c1eb83ed0176 0x7fc0aa81a501c2 0x40406a40e182ea 0x1ec134845705d6))) (q (q (w 0x8141b8834681ab 0x107406a861701c2 0x16c05d80cb00f6 0x157441488810172) (w 0x3b401f405b90aa 0x174026882900b6 0x9ca023c047082e 0x105c02e80471052)) (q (w 0x23406b40478a3e 0x36046800c809b 0x16e10e841d0561 0x20a4361829d0411) (w 0x441af8077006e 0x1760f480b88023 0x20a43ed813d066d 0xa5c00486a90062)))) (q (q (q (w 0x19404480f905c2 0x194a046c0530d4e 0x23c40a8017083a 0x19404682b100a6) (w 0x23c40a826a811b 0x14c0468299053a 0x2082029c6a700ca 0xa6414080ad102a)) (q (w 0x23c00c86a7053a 0x236353829900ca 0xd3c065c6a302d5 0x194130800b011e) (w 0x32a06ac8290c52 0xac400c80170022 0x984005808900ca 0xa24142862901aa))) (q (q (w 0x1a9c15c82a7057a 0x4604680530a3e 0x9da00bc065011d 0x14e00882e1015a) (w 0x440298077002d 0x5e156827e8023 0x19419e82bb0556 0x5a029c0110116)) (q (w 0x19402987bd0572 0x1fea00bc0110116 0x98400583db00b6 0xdba029c2890c52) (w 0xbd409b817701a6 0x1fec0ff408d8276 0x16c130800b0c42 0x31c1c482c08017))))) (q (q (q (q (w 0x3ec09b86a502ae 0x234005860d01a6 0x2b4029800900b6 0x5c35382890572) (w 0x19400880870116 0x461a2801c8017 0x15a00bc1310a3d 0x294033401d80fe)) (q (w 0x25b2029c0b7036a 0xbec02bc6df0016 0x1960f7833c80b7 0x14e02980cd0171) (w 0x147a046c8f90a3d 0x107400a40a581f2 0x3d200ac839082e 0x5413e40c7829a))) (q (q (w 0x33600a82668197 0x1e206ac2170f71 0x51416e4079802a 0x38606983ee81af) (w 0x35a071c1ab0379 0x6ac16e40d78356 0x40600a812681f3 0x7ea084c01503f9)) (q (w 0x540c6410f802a 0x4c600a818e824f 0x97209ac01503f1 0x54363413d802a) (w 0x53600a8262828b 0xa3a0b3c01504d1 0x54151416b802a 0x5f600a871282f3)))) (q (q (q (w 0x4920c0c01503fd 0x541074125802a 0x61600a83508307 0x97a0c3c01507bd) (w 0x541ed418b802a 0x63e00a83c4831b 0x1ca0aac01502a9 0x5402c4073802a)) (q (w 0x54e00a815280b3 0x72007c015001d 0x12140984015802a 0x147c28e80c3019a) (w 0xa241b9401d8a6a 0x4c60d281088187 0x6020ddc7fb05ad 0xe240ab41c78276))) (q (q (w 0x6ee0dd857a8397 0x3720f4c00b06b9 0x7a418d40b38166 0x9d206ec2430646) (w 0x37612180dd0d4e 0x14cc2a183bb0afd 0x12406e41e98b02 0xefc093409f813e)) (q (w 0x147a06ec1ad05f2 0x6cc2c641278ca6 0x43e330810e83df 0x2ce08280b30ca5) (w 0x41614687590dfd 0x147a053c0a70ff1 0x1cb428f41f18c16 0x4dc42f813883eb))))))) (q (q (q (q (q (q (w 0x4e609d8016826f 0xa64008c33b0021 0x25c03781c483ef 0x7e6259815280df) (w 0x115c24180dd0495 0x7cc01140dd89e6 0x534248802b004e 0xb4c011c16b0912)) (q (w 0x7ce09b87f882d7 0x7ca007c471001d 0xb72069c0d3014e 0x37c00741f38366) (w 0x954175817c801f 0x2fc355863d0cda 0x165c18340bf8512 0xecc09d83610e1e))) (q (q (w 0xc1a06fc3d9076e 0x1264279870f0d9a 0xe1419385050a06 0x37e1ec81df01be) (w 0x61a02bc0d500ad 0xb4c2c040d5834a 0x45608a813482fb 0x147a060c0c101bd)) (q (w 0x132411b40df81de 0x18ca077c2891036 0xd8c3658959029e 0x1f61b5810700fa) (w 0x422083c8290b7d 0x53424841098292 0x6a40844149830a 0x58e0da81628213)))) (q (q (q (w 0x31e0a380c70171 0x4143ac83e905c9 0x20a403e4105851a 0x51e17e826c80fb) (w 0x16020c2c1b707c5 0xec2bf40238046 0xcf41ba86d28077 0x6a614483170216)) (q (w 0x40a028c0510a3d 0x4840a841038242 0x3fe07f851e82a3 0x147a097c12f0a3d) (w 0x4ac28f412d825a 0x3ee07d851e8257 0x18ca06dc12101b5 0x197428f41fb8242))) (q (q (w 0x7fe452851e83fb 0x147a102c121069d 0x19bc28f41d383a6 0x8462fc851e841f) (w 0x147a10ac1210f15 0x186428f421b8fbe 0x8a640f851e844b 0x147a115c3210a3d)) (q (w 0xf3c28f42339112 0x8f647e851e8477 0x2412120c8bd0a3d 0x4840cd42438242) (w 0x9164d7851e8337 0x147a127c12104a1 0x263428f42518be6 0x9562fa851e84a7))))) (q (q (q (q (w 0xd9a12cc1210db5 0x78428f425d8242 0x97e090843683c3 0x147a131c7f30a3d) (w 0x4843e841e583ca 0x9a643a851e84cf 0x632135c3390a3d 0x484118418d8242)) (q (w 0x116022851e8463 0x8e2025c04b0a3d 0x32428f42398242 0x7460e8851e8193) (w 0x147a099c1330a3d 0x7b428f414f829e 0x5de0bb851e83db 0x147a014c0290a3d))) (q (q (w 0x38428f41cf839e 0x72e0e5851e81c3 0x147a00ec1210039 0x2cc28f4121826e) (w 0x29e053851e8167 0x147a083c1070a3d 0x34c28f4137830a 0x136026851e81a7)) (q (w 0x52063c0c70a3d 0x73c00440158e2a 0x121c14a8210830b 0x9c188849100f6) (w 0x1c5c07541cf83be 0x1fec03c407780ee 0x52e0a5818684e3 0x200c0ed81d9001d)))) (q (q (q (w 0x3342428155030e 0x48c247400f82be 0x77c24c848508ba 0x26e04d82108247) (w 0xb5c08481a70179 0x124407c40bd80b2 0x4262a18621029a 0x157401b894f00c9)) (q (w 0x16c32186a70412 0x3a01bc8290eb6 0x4241a485430356 0x157403f80d6801f) (w 0xfc084882907c2 0x99202dc00f0a86 0x1d5c06480370fc2 0x122c09d82f5096e))) (q (q (w 0x77404b844f021e 0x16c3218219082a 0x624007803f0a86 0x8c2a140378212) (w 0x150c0d581ce8047 0xdc007803f0b02 0x15ec0a18072801f 0x25a40a684910312)) (q (w 0x124405e857a806f 0x59c271815f029a 0xd2401b83f712d2 0x150c00781090842) (w 0x15ec0b58580806f 0x3c4b48543006e 0x15ea01bc22d001f 0xdc2a1805b82fa)))))) (q (q (q (q (q (w 0xec00a830480e7 0x124a00ac55d1272 0xc7c04b80f90042 0x160413f81df0ace) (w 0xdc2a182710082 0x96a007c073001e 0xd5c121823901ce 0x5ec011402186d6)) (q (w 0x16040d581228047 0x5ec06680230a86 0x15fc0d681ce8047 0x150c481817b0b02) (w 0xc405940379366 0x190c157804500ee 0x5ec0c480370352 0x8c4d982891206))) (q (q (w 0x4a407a4023801e 0xee0bd8580806f 0x240c007864301dd 0x106138817b1366) (w 0x2cc0fb8655092d 0x564108801901ee 0x77c0e281c1012a 0x3c42a1817b0b02)) (q (w 0x190c0c480450192 0x9c4481827f1366 0x8e0118041001e 0x121c24881ab004d) (w 0x150c0bd85810046 0x212c17d82d48047 0xd5a020c36b02fe 0x200c05d857f021a)))) (q (q (q (w 0x124424a847f09e6 0x19144148023004e 0x1162a1817b0b02 0x5ec1d3830100dd) (w 0x3c13f856703be 0x124c24385e708ca 0xec2bf83bb0922 0x30201dc0450a86)) (q (w 0x8c1b681650d3e 0x5ec2c08543001e 0x9fc10b80be808b 0x12cc2798045002a) (w 0xa24248849508fe 0x246c0f4857f0c8a 0x8c13881890076 0xaba00ac00f02f6))) (q (q (w 0x5ec144836b0f4a 0xee00a8023001e 0x77c0d583d70229 0x7ec2c08543125a) (w 0x3cc38183850076 0xdac0bd84590512 0xee0078023002a 0x3b417d814f0081)) (q (w 0x89c10040419052 0xc9c0498221056a 0x12cc2f384610496 0x1c3c2488493092a) (w 0x15740d5807f03be 0xbac17d8175070a 0x53c0f68703049a 0x14240ad82090276))))) (q (q (q (q (w 0x150c020811906d2 0xdb401d891b0b02 0x9c400a83f706d6 0x624007817b0046) (w 0x2200ac533001f 0x8e04f86490136 0x52a01dc17704d1 0x1062a2839b0746)) (q (w 0x1a54196811b0075 0x80c3be8222808b 0x2e413b8275008a 0x11606f80630186) (w 0x18e04282a50d89 0xb2c0c8819500d9 0x8bc1bf86a307a2 0xc54189833d126e))) (q (q (w 0x191c2f189c10632 0x27c093800900c6 0x4dc06f8045066e 0xe1c0618692808b) (w 0x9ec0c0406385f6 0x126402081dd03e6 0x18843218045019a 0x23041314041802a)) (q (w 0x241f280aa808b 0xe72036c0750116 0x191c1158031038e 0x190c01187fb00da) (w 0x188400a80df0082 0x154166808c8083 0x3ec0e58157116e 0x190c19881270eae)))) (q (q (q (w 0x1060208015005e 0x2e202ac14706c9 0xc409f82330ed6 0x105406f8647008a) (w 0x58c004406d8082 0xdc13a80b9047e 0x1b401c82f70506 0x19b201cc0df0082)) (q (w 0x34401983b3085e 0x6bc12482530156 0x8c14482370436 0x190c00a804101be) (w 0x1b6321804101de 0x8c19b803901b1 0x190c0368069026e 0x8e00a804104c2))) (q (q (w 0x94c05c81290075 0xa8400840398082 0x4432a80c68023 0x4613f805f02da) (w 0x190c020822d01dd 0x2402f80388077 0xec034801104fe 0x4600a80410046)) (q (w 0x190c19883cb024d 0x540208011005e 0x53424881f28023 0x442a1857f1206) (w 0x11f4021818a8047 0x33405d85db11ba 0x444b483830012 0x8c41483a506fa))))))))) (q (q (q (q (q (q (q (w 0x1ec1ee4039813e 0xee02480ab04ee 0x1d44bb86350b21 0xe8c02c40418116) (w 0xa1413b406d8a8a 0x24e4197406f8b3e 0x62c021806f0416 0x2ec25b847d0ace)) (q (w 0xe0c06580cd0aba 0x444b4803900ae 0x540118829074a 0x196c06085808073) (w 0x150c0118289082a 0x6cc05f40578072 0x7e4197406f842e 0x81c31e820b0ace))) (q (q (w 0x1f0c037855d0606 0x15c19b806505d6 0xe601180390512 0x8b4008805b00d9) (w 0xd4c33440578072 0x240a083ef078e 0x8d411b86ab0092 0x159c1808581004a)) (q (w 0xa2413f862b0a86 0x5401c822d00ae 0x8e2bf80230022 0xb92012c22d0b01) (w 0x103c0fb82990326 0xe63ce87590676 0xc5c08580d904d9 0x1f5a02bc28904c2)))) (q (q (q (w 0x1b5202dc04f0112 0x11bc37940658116 0x10602080651052 0x2401c82830155) (w 0xe6034808b00ea 0xe32032c1bb0021 0x12bc02180ad0276 0x18c17f882f0b4a)) (q (w 0x240c19b80cd01b2 0x15c03482890022 0x194011801504c2 0x964204881880af) (w 0x221418587a50cda 0xe7c01c86e905be 0x54034822d04fe 0x44032828900ae))) (q (q (w 0x1be40a840398046 0x4400788290a66 0xe414486cb08b2 0x207202bc0650046) (w 0x54449680e505e2 0x1164365805703f6 0x4401c80650512 0x21c1d440118046)) (q (w 0x4ca002c00502e6 0x8e04581b10bb6 0xf9a01cc0110aa1 0x22c1d4802f0046) (w 0x34a011c011009a 0x1fec0aa404d83ea 0x150a02bc1a1034a 0x15ec008858f0426))))) (q (q (q (q (w 0xfc3fd814880c7 0x15ec00a80630022 0x14f4458854080c7 0x16ec1e840658022) (w 0x3c083853280db 0xd2007c06306d6 0x794318403586d6 0x1ce0f9854280df)) (q (w 0x1d6008894703c5 0x15fc0a6849100e5 0x1de00889b280e7 0x6f2042c0a7037d) (w 0x8f2044c1e30746 0x8ec36c808b010a 0x18c00a80771052 0x44039891b00e6))) (q (q (w 0x5400285da80e7 0x2e40ad803680ef 0x8c17d816306f2 0x1cc00a813700c6) (w 0x91c12b811e8047 0x2324379869f0636 0x4ec0d2812f1266 0x240c0815500ae)) (q (w 0x4403b8251015e 0x1fec0f38005026e 0x1cc00a8063082a 0xc6c15f815a800b) (w 0x1a7c00f8031076e 0x9044998663032e 0x2e40da81810276 0x192405480ad03ca)))) (q (q (q (w 0x10540f387fb000a 0x5409b80630022 0x22c44bc400580e6 0xd840ac806505a2) (w 0x904036819d0176 0x6040aa813b034a 0x157403180150ff6 0x8c0398179099e)) (q (w 0x48200fc0050072 0x1f1c3018195015a 0x1ec16c82eb066e 0x12dc01c8005003e) (w 0x1cc03180150196 0x444d980230aba 0x150a002c073001e 0x1f2002c00500ea))) (q (q (w 0xcd2007c0630022 0x22c01a86c505f6 0x1400a8063001e 0x3e13f800580e6) (w 0xdec0dc83a100dd 0x55409d81a50482 0x26cc11687fb0302 0x1400a801100c6)) (q (w 0x5342488088803f 0x444d9801f0047 0x7c4179816e803f 0x125410f855d09e6) (w 0x15fc09a80870116 0x74407081a5009a 0x8b43fd836d0022 0x54031801f000a)))))) (q (q (q (q (q (w 0x7c48d8022803f 0x7940dc401f8022 0x4ec0d2826906f6 0x3c02f802b004e) (w 0x12440318015000a 0x26cc012801f029a 0x3e2a180050022 0x384017820f0eed)) (q (w 0x14031800f03a2 0x2e2002c015003e 0x150a007c1e504a6 0x14008891b03c6) (w 0x12008c417000b 0x5840024015883a 0x8e0508004803f 0x12012c09d0009))) (q (q (w 0x2640024027839a 0xc60ea80048057 0x1201ac21d0009 0x3fc00240379082) (w 0x1360b480048073 0x1202bc0fd0009 0x1dc4002405f8bde 0x1960e9800480c7)) (q (w 0x12036c46b0009 0x894002406f91ce 0x1d60cd800480e7 0x1203bc98b0009) (w 0x954002407d849e 0x2263118004810b 0x12046c2c30009 0x19c002407180e2)))) (q (q (q (w 0x24e088800480cf 0x1204bc26b0009 0x4002404b8096 0x26649e80048003) (w 0x1204dc0a50009 0x17f40024047808e 0x160298004813b 0x28a029c18f0a69)) (q (w 0x19a028c00100a2 0x19a04fc1b70742 0xdc09780b9036a 0x1404c40a1813e) (w 0x1941084005806e 0x1140ff801b0032 0x26c00a804b0c86 0x21c05880ae8037))) (q (q (w 0x7fc00c804480cb 0x26c321804b0422 0x24c042809c8097 0xe405088168147) (w 0x22604481b88143 0x4ec01881d70301 0x26cc04280730126 0x12e00a804a80e7)) (q (w 0x26cc299861700f1 0x60a025c04b0022 0x6ac0a240a58602 0x126405280a78ade) (w 0x15742998011019a 0x8c00d89b3012a 0x6e01a809b0096 0x784008812f01dd))))) (q (q (q (q (w 0x6c0288039013a 0x20ac09583b88097 0x14401c804b008a 0x11614489a90036) (w 0x19b409680330345 0x1bc008815d01de 0x91406883b90252 0x6c00a89a9008a)) (q (w 0x5cc00440458512 0x60409d861e8097 0x4ec098406f83ae 0x1572054c7570332) (w 0x18a052c567014a 0x192404c80af025e 0xe600d80650072 0xc40eb81b302a9))) (q (q (w 0x2ae01c857f0c42 0x2140cf81970661 0x19401c80ab013a 0x9c39c40858036) (w 0x214012802b0096 0x14411540ab8036 0x14601280230136 0x5c09d80d50341)) (q (w 0x188402f80870162 0x94015804b0156 0xc200bc01b010a 0x4402289b300de) (w 0x6c00b8039048a 0x7c007809c8073 0x5c00d80650072 0x26405880a8801f)))) (q (q (q (w 0xac02580270c92 0x26cc0668499004a 0x7e00d800f00a2 0x7c04b80c500bd) (w 0x3c012802b0096 0x172007c01b002e 0x5e321839d03fa 0x55403981a50111)) (q (w 0x28401881d7002e 0x6c0078621013e 0x3c051801a802f 0xa2411987a4803f) (w 0x9e04d86430452 0x75c04481a502a9 0x5c01389b30062 0x1940508011003e))) (q (q (w 0x9c039800f0036 0x284008801f002e 0x5e00d800f00ca 0x2740c380b10271) (w 0x26cc0d286490346 0x14404480050096 0x3c00b80250056 0x18443540058036)) (q (w 0x44c228810500da 0x24fc094813f045e 0xa404680b907a6 0x1400880351052) (w 0x8440fe806c801f 0xdc0c240178c86 0x6e0158025000a 0xfc30b807900a5))))))) (q (q (q (q (q (w 0xdc00d80170022 0x1404d8047016e 0xf640e14017806a 0x5429985810ace) (w 0x26c2bf80110aba 0x1402380b7001e 0x3e01a80170136 0xdc4a586430391)) (q (w 0x3c017809b008e 0x1632002c035000a 0x8c2007c56f10d2 0x5e1a1878301d2) (w 0x85406d80b507d5 0x6ac1ad401b80ce 0x7c048853a803f 0x9e00a833e804b))) (q (q (w 0x1edc004804100e9 0xa603480050116 0x1f5410280590039 0x763db807b1052) (w 0x12000c00d0001 0x22d4018400d8042 0x2e414180548043 0xddc01880570f22)) (q (w 0x75c207841102e2 0x50416d8181034a 0x20a410280330012 0x9a015c083000a) (w 0xc2017c81b0446 0xeda019c151022e 0x9a016c02d04ce 0x126400f40198032)))) (q (q (q (w 0xb6a00fc0cd0a66 0xc3c16d40278faa 0xe600280379236 0x10c06681410719) (w 0xfe48d808b0b66 0xc2020c1eb0ac1 0x10c07880af0126 0x19c05d8101024a)) (q (w 0x61c23e81d7034a 0xc633980cd031a 0x69416d40439236 0x10c076801b8036) (w 0x10e002891b1052 0x1160f781410279 0x246c008804305b6 0xfe0028039007e))) (q (q (w 0xb8c0158903003d 0x20a400b890305f6 0x2e01f800b000a 0x4400580ef0039) (w 0x5c00487b70092 0x2e01f8829000a 0x2c04787b70011 0xcc1db400b807e)) (q (w 0x1bc41e1826f005a 0x19dc14d806b0502 0x1c17d86c5070e 0x240c00a8011004e) (w 0x20a40028083002e 0xca200bc00b007e 0x14cc0c0802f023a 0x14012825d0282))))) (q (q (q (q (w 0x2c003803f1052 0x5c06684990022 0x372005c005004e 0x38c2bf84951272) (w 0x240c299825d00fe 0x1574008800b12d2 0x2e4148005002e 0xf8434b81fb12e1)) (q (w 0x19dc03e80770502 0x22c01487b70012 0x5e00a8829000a 0x5fc22c86d902a1) (w 0x20a4018801b003b 0x240a00dc0050022 0x1400d8969003a 0x3c020401b9052))) (q (q (w 0x32c25b8673027a 0x82c1448276801f 0x12403d820d001e 0x12dc00a80090f6e) (w 0x6c02080110196 0x1401f800b002e 0x6fc0818020801f 0x67412f80cf0d2e)) (q (w 0x13446e808100c6 0x12cc01d4007800e 0x24144893902a6 0x3c4b4855d0afe) (w 0x2c00b801b000e 0x3aa003c005007e 0x1401b804f0032 0xb6a001c0070006)))) (q (q (q (w 0x19c0d280099236 0x21c057801301d6 0x4402280088017 0x21c075800b1236) (w 0xe00280070006 0x1c4052400780be 0x25448d82db034a 0xe400880070046)) (q (w 0x1a004c0050006 0x25a400f40018002 0x2e034805e800f 0x240088005000e) (w 0x11a405340078006 0x33425f84990a66 0x240c11a855d0516 0x17c00686e500b6))) (q (q (w 0x8c0088095000a 0x20a400480070006 0x1e00180090016 0x25a400086730079) (w 0x240018023000a 0x18ac0774001800e 0x402f8289009e 0x1c00880090006)) (w 0x6a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h53 h59 h61 h79 h80 h95 h112 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3913 u53 53) u72 72) u117 117)
  have u12 := (R (R (R Z3935 u53 53) u76 76) u117 117)
  have u14 := (R (R (R Z3956 u53 53) u78 78) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u32 := (R (R (R Z4074 u53 53) u96 96) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3096 u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z550 79),(R u112 Z2039 112),Z3575,(R u79 Z550 79)⟩,⟨(R (R Z1071 u81 81) u117 117),(R u112 Z2266 112),Z3875,(R (R Z1071 u81 81) u117 117)⟩,⟨(R u82 Z1329 82),(R Z2697 u114 114),(R (R Z4161 u53 53) u117 117),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1795 u97 97),Z3177,(R u1 Z200 1)⟩,⟨(R u79 Z660 79),Z2100,Z3641,(R u79 Z660 79)⟩,⟨Z1129,(R u14 Z2348 14),Z4030,Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2823 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1887,(R u63 (R (R Z3247 u59 59) u61 61) 63),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨Z934,(R u98 Z2154 98),Z3741,Z934⟩,⟨(R u32 (R u8 Z1190 8) 32),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4059,(R u32 (R u8 Z1190 8) 32)⟩,⟨(R Z1469 u61 61),(R (R Z2933 u59 59) u61 61),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u65 Z443 65),Z1958,Z3434,(R u65 Z443 65)⟩,⟨(R u18 Z981 18),Z2211,Z3835,(R u18 Z981 18)⟩,⟨Z1262,Z2647,Z4122,Z1262⟩,⟨(R u14 Z1510 14),(R Z2991 u50 50),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3117,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z556 79),(R u112 Z2045 112),Z3591,(R u79 Z556 79)⟩,⟨Z1076,(R Z2299 u61 61),Z3881,Z1076⟩,⟨Z1341,Z2768,Z4165,Z1341⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1826 98),(R Z3200 u61 61),(R u65 Z232 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2111 u97 97),Z3684,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1156,(R u112 Z2367 112),Z4034,Z1156⟩,⟨(R u32 Z1399 32),Z2883,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1903 u97 97) u117 117),(R u63 (R u32 Z3271 32) 63),(R u79 Z341 79)⟩,⟨Z948,(R u98 Z2161 98),Z3769,Z948⟩,⟨(R u32 Z1200 32),Z2594,Z4064,(R u32 Z1200 32)⟩,⟨(R u125 Z1480 125),(R u125 Z2943 125),(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨(R u65 Z450 65),Z1988,Z3488,(R u65 Z450 65)⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3848,(R u82 Z1000 82)⟩,⟨Z1273,(R Z2670 u50 50),Z4129,Z1273⟩,⟨(R (R Z1550 u78 78) u96 96),Z3003,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1778,(R (R Z3122 u123 123) u128 128),(R u65 Z125 65)⟩,⟨(R (R u12 Z588 12) u16 16),Z2064,Z3614,(R (R u12 Z588 12) u16 16)⟩,⟨(R u82 Z1103 82),(R u125 Z2308 125),Z3885,(R u82 Z1103 82)⟩,⟨Z1369,Z2795,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1837 98),Z3220,(R u65 Z239 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2116 u97 97),Z3718,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),(R u63 Z2396 63),Z4044,(R Z1176 u95 95)⟩,⟨(R u32 (R u12 Z1411 12) 32),Z2904,(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩⟩,⟨⟨Z345,(R u98 Z1932 98),Z3320,Z345⟩,⟨Z960,(R Z2191 u59 59),Z3794,Z960⟩,⟨(R (R Z1229 u72 72) u96 96),Z2623,(R (R Z4109 u53 53) u117 117),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u125 Z1492 125),(R u125 Z2957 125),(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z2006 u111 111),Z3498,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1023,(R u12 Z2232 12),Z3859,Z1023⟩,⟨(R Z1285 u81 81),Z2681,(R (R Z4153 u53 53) u117 117),(R Z1285 u81 81)⟩,⟨(R u63 Z1571 63),(R Z3015 u114 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1790,(R u127 (R u125 Z3162 125) 127),(R u65 Z129 65)⟩,⟨(R u79 Z656 79),Z2093,Z3619,(R u79 Z656 79)⟩,⟨(R u82 Z1114 82),(R u125 Z2322 125),Z4022,(R u82 Z1114 82)⟩,⟨(R Z1388 u95 95),(R (R Z2804 u114 114) u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z1867,(R u63 Z3236 63),(R u14 (R u8 Z261 8) 14)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2145 98),Z3724,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 (R u80 Z2476 80) 112),Z4048,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z2910 u119 119) u128 128),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1943 98),Z3335,(R u1 Z420 1)⟩,⟨(R Z964 u81 81),(R Z2196 u59 59),Z3826,(R Z964 u81 81)⟩,⟨Z1235,(R Z2643 u119 119),Z4113,Z1235⟩,⟨(R u32 Z1501 32),Z2966,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R (R Z2010 u111 111) u119 119),Z3538,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z1051,(R u112 Z2254 112),Z3864,Z1051⟩,⟨(R u82 Z1319 82),Z2693,Z4157,(R u82 Z1319 82)⟩,⟨(R u32 (R Z1629 u16 16) 32),Z3085,(R u32 (R Z1629 u16 16) 32),(R u32 (R Z1629 u16 16) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1735 98),Z3111,(R u65 Z24 65)⟩,⟨(R u79 Z551 79),Z2040,Z3578,(R u79 Z551 79)⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z2273 u76 76),Z3876,(R (R Z1072 u81 81) u117 117)⟩,⟨(R u82 Z1331 82),(R Z2699 u114 114),Z4162,(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1796 u97 97),Z3195,(R u1 Z211 1)⟩,⟨(R Z669 u78 78),Z2102,Z3670,(R Z669 u78 78)⟩,⟨Z1130,(R u112 Z2356 112),Z4031,Z1130⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2824 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z300,Z1893,(R u63 Z3265 63),Z300⟩,⟨Z935,(R u98 Z2157 98),Z3756,Z935⟩,⟨(R u32 Z1191 32),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R (R Z4060 u53 53) u117 117),(R u32 Z1191 32)⟩,⟨(R Z1470 u61 61),(R (R Z2934 u59 59) u61 61),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z446 65),Z1983,Z3439,(R u65 Z446 65)⟩,⟨(R u18 Z983 18),(R (R Z2217 u111 111) u123 123),Z3837,(R u18 Z983 18)⟩,⟨Z1264,Z2652,Z4123,Z1264⟩,⟨(R u32 (R u14 Z1516 14) 32),Z2992,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩⟩⟩,⟨⟨⟨Z88,Z1746,(R (R Z3118 u123 123) u128 128),Z88⟩,⟨(R u79 Z557 79),(R u112 Z2051 112),Z3595,(R u79 Z557 79)⟩,⟨(R u18 Z1077 18),(R Z2300 u61 61),Z3882,(R u18 Z1077 18)⟩,⟨(R Z1363 u59 59),(R (R Z2776 u50 50) u53 53),Z4166,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1827 98),(R Z3201 u61 61),(R u65 Z233 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z2112 u97 97),Z3686,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1158,(R u112 Z2369 112),Z4038,Z1158⟩,⟨(R u32 (R u12 Z1400 12) 32),Z2884,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩⟩,⟨⟨Z342,(R (R Z1904 u97 97) u117 117),(R u63 (R u32 Z3273 32) 63),Z342⟩,⟨Z950,(R u98 Z2163 98),Z3774,Z950⟩,⟨(R u32 (R u8 Z1202 8) 32),Z2597,Z4103,(R u32 (R u8 Z1202 8) 32)⟩,⟨(R u125 Z1482 125),(R u125 Z2944 125),(R u125 Z1482 125),(R u125 Z1482 125)⟩⟩,⟨⟨(R u65 Z452 65),Z1991,Z3489,(R u65 Z452 65)⟩,⟨(R u82 Z1007 82),Z2223,Z3849,(R u82 Z1007 82)⟩,⟨Z1274,Z2678,Z4130,Z1274⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3004,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1779,(R u127 (R u125 Z3151 125) 127),(R u65 Z126 65)⟩,⟨(R (R u12 Z590 12) u16 16),Z2076,Z3615,(R (R u12 Z590 12) u16 16)⟩,⟨(R u82 Z1107 82),(R u125 Z2310 125),Z3886,(R u82 Z1107 82)⟩,⟨Z1370,(R (R Z2800 u114 114) u117 117),Z1370,Z1370⟩⟩,⟨⟨Z244,(R u98 Z1839 98),(R Z3229 u128 128),Z244⟩,⟨(R u82 Z906 82),Z2117,Z3719,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2399 63),(R (R Z4045 u53 53) u117 117),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 (R u12 Z1413 12) 32),(R (R Z2906 u119 119) u128 128),(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1936 98),Z3327,(R u79 Z346 79)⟩,⟨Z961,(R Z2193 u59 59),Z3813,Z961⟩,⟨(R (R Z1232 u72 72) u96 96),Z2630,Z4110,(R (R Z1232 u72 72) u96 96)⟩,⟨(R u125 Z1493 125),Z2958,(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z2007 u119 119),Z3517,(R u14 (R u12 Z472 12) 14)⟩,⟨Z1025,(R u12 Z2233 12),Z3860,Z1025⟩,⟨(R Z1286 u81 81),Z2682,Z4154,(R Z1286 u81 81)⟩,⟨(R u32 Z1617 32),(R Z3016 u114 114),(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1791,(R u127 (R u125 Z3163 125) 127),(R u65 Z130 65)⟩,⟨(R u79 Z657 79),Z2094,Z3620,(R u79 Z657 79)⟩,⟨(R u82 Z1115 82),(R Z2324 u111 111),Z4024,(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2811 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R (R Z1875 u33 33) u53 53),(R u63 Z3244 63),(R u14 (R u8 Z262 8) 14)⟩,⟨Z917,(R u98 Z2148 98),Z3733,Z917⟩,⟨Z1182,(R u112 (R u80 Z2479 80) 112),Z4049,Z1182⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z2911 u128 128),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1948 98),Z3337,(R u1 Z426 1)⟩,⟨(R Z966 u81 81),Z2198,Z3829,(R Z966 u81 81)⟩,⟨Z1236,(R Z2644 u123 123),Z4114,Z1236⟩,⟨(R u32 Z1502 32),Z2977,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨Z512,Z2011,Z3540,Z512⟩,⟨Z1052,(R u112 Z2255 112),Z3866,Z1052⟩,⟨(R u82 Z1323 82),(R Z2694 u114 114),(R (R Z4158 u53 53) u117 117),(R u82 Z1323 82)⟩,⟨(R u32 (R Z1630 u16 16) 32),(R Z3092 u59 59),(R u32 (R Z1630 u16 16) 32),(R u32 (R Z1630 u16 16) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1736 98),Z3112,(R u65 Z25 65)⟩,⟨Z554,(R u112 Z2042 112),Z3579,Z554⟩,⟨(R (R Z1074 u81 81) u117 117),Z2276,Z3879,(R (R Z1074 u81 81) u117 117)⟩,⟨(R u82 Z1332 82),Z2753,Z4163,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1801 34),(R Z3198 u61 61),(R u65 Z225 65)⟩,⟨(R (R u14 Z694 14) u16 16),Z2103,Z3682,(R (R u14 Z694 14) u16 16)⟩,⟨Z1151,(R u112 Z2357 112),Z4032,Z1151⟩,⟨Z1394,(R u63 Z2826 63),Z1394,Z1394⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z1899 u97 97) u117 117),(R u63 (R u32 Z3268 32) 63),(R u8 Z310 8)⟩,⟨Z937,(R u98 Z2158 98),Z3763,Z937⟩,⟨(R u8 Z1192 8),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4061,(R u8 Z1192 8)⟩,⟨(R Z1471 u61 61),(R (R Z2935 u59 59) u61 61),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u65 Z447 65),Z1984,Z3452,(R u65 Z447 65)⟩,⟨(R u82 Z997 82),(R (R Z2219 u111 111) u123 123),Z3839,(R u82 Z997 82)⟩,⟨Z1265,Z2664,Z4127,Z1265⟩,⟨(R (R Z1547 u78 78) u96 96),Z2994,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1763,(R (R Z3119 u123 123) u128 128),(R u1 Z99 1)⟩,⟨Z558,(R u112 Z2054 112),Z3596,Z558⟩,⟨(R u18 Z1082 18),(R Z2302 u61 61),Z3883,(R u18 Z1082 18)⟩,⟨(R Z1364 u59 59),Z2793,Z4167,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1828 98),(R u125 Z3209 125),(R u65 Z237 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2114 u97 97),Z3697,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1161,(R Z2380 u78 78),Z4039,Z1161⟩,⟨(R u32 Z1401 32),Z2897,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R u79 Z343 79),Z1905,Z3317,(R u79 Z343 79)⟩,⟨Z951,Z2166,Z3784,Z951⟩,⟨Z1212,(R Z2619 u59 59),Z4104,Z1212⟩,⟨Z1490,(R u125 Z2955 125),Z1490,Z1490⟩⟩,⟨⟨Z455,Z1997,Z3495,Z455⟩,⟨(R u82 Z1009 82),Z2226,Z3854,(R u82 Z1009 82)⟩,⟨Z1277,Z2679,Z4131,Z1277⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3007,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1780,(R u127 (R u125 Z3153 125) 127),(R u65 Z127 65)⟩,⟨Z618,(R Z2086 u33 33),Z3616,Z618⟩,⟨(R u82 Z1109 82),(R u125 Z2319 125),Z4017,(R u82 Z1109 82)⟩,⟨Z1375,(R (R Z2801 u114 114) u117 117),Z1375,Z1375⟩⟩,⟨⟨Z247,Z1852,(R u63 Z3234 63),Z247⟩,⟨(R u82 Z907 82),(R u34 Z2125 34),Z3721,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2472 112),Z4046,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1424,(R (R Z2907 u119 119) u128 128),Z1424,Z1424⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1937 98),Z3328,(R Z349 u72 72)⟩,⟨Z962,(R Z2194 u59 59),Z3816,Z962⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R Z2641 u119 119) u123 123),Z4111,(R (R Z1233 u72 72) u96 96)⟩,⟨(R Z1494 u95 95),(R Z2962 u123 123),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R (R Z2008 u111 111) u119 119),Z3525,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨Z1037,(R u112 Z2250 112),Z3861,Z1037⟩,⟨Z1288,Z2690,Z4155,Z1288⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z3017 u114 114),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z1792,(R u127 (R u125 Z3166 125) 127),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u79 Z658 79),Z2096,Z3632,(R u79 Z658 79)⟩,⟨(R u82 Z1120 82),Z2329,Z4028,(R u82 Z1120 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2814 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1880,(R u63 Z3245 63),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z922,(R u98 Z2151 98),Z3735,Z922⟩,⟨(R u32 Z1184 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4053,(R u32 Z1184 32)⟩,⟨(R (R Z1445 u76 76) u96 96),Z2912,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1949 98),Z3339,(R u65 Z434 65)⟩,⟨(R Z967 u81 81),Z2200,Z3830,(R Z967 u81 81)⟩,⟨Z1247,(R (R Z2645 u119 119) u123 123),(R (R Z4119 u53 53) u117 117),Z1247⟩,⟨(R u32 (R u14 Z1503 14) 32),Z2978,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨(R u12 Z521 12),(R u8 Z2018 8),Z3543,(R u12 Z521 12)⟩,⟨Z1057,Z2257,Z3873,Z1057⟩,⟨(R u82 Z1325 82),(R Z2695 u114 114),(R (R Z4159 u53 53) u117 117),(R u82 Z1325 82)⟩,⟨(R u32 (R Z1631 u16 16) 32),(R Z3093 u59 59),(R u32 (R Z1631 u16 16) 32),(R u32 (R Z1631 u16 16) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1739 98),Z3113,(R u65 Z28 65)⟩,⟨(R u79 Z555 79),Z2043,Z3589,(R u79 Z555 79)⟩,⟨(R (R Z1075 u81 81) u117 117),(R Z2297 u61 61),Z3880,(R (R Z1075 u81 81) u117 117)⟩,⟨Z1337,Z2767,Z4164,Z1337⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1803 34),(R Z3199 u61 61),(R u65 Z231 65)⟩,⟨(R (R u14 Z695 14) u16 16),Z2106,Z3683,(R (R u14 Z695 14) u16 16)⟩,⟨Z1154,(R u112 Z2358 112),Z4033,Z1154⟩,⟨(R u32 Z1395 32),Z2859,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1901 u97 97) u117 117),(R u63 Z3269 63),(R u79 Z340 79)⟩,⟨(R Z940 u17 17),(R u98 Z2160 98),Z3765,(R Z940 u17 17)⟩,⟨(R u32 (R u8 Z1199 8) 32),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4063,(R u32 (R u8 Z1199 8) 32)⟩,⟨(R Z1473 u61 61),(R (R Z2938 u59 59) u61 61),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u65 Z449 65),Z1985,Z3458,(R u65 Z449 65)⟩,⟨(R u82 Z998 82),(R (R Z2221 u111 111) u123 123),Z3840,(R u82 Z998 82)⟩,⟨Z1267,Z2665,(R (R Z4128 u53 53) u117 117),Z1267⟩,⟨(R (R Z1549 u78 78) u96 96),Z2995,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1777,(R (R Z3120 u123 123) u128 128),(R u1 Z102 1)⟩,⟨(R Z562 u76 76),(R Z2060 u72 72),Z3613,(R Z562 u76 76)⟩,⟨(R u18 Z1089 18),Z2307,Z3884,(R u18 Z1089 18)⟩,⟨(R Z1366 u59 59),Z2794,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1836 98),(R u125 Z3211 125),(R u65 Z238 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2115 u97 97),Z3716,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1167,(R u63 Z2394 63),Z4040,Z1167⟩,⟨(R u12 Z1404 12),Z2898,(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1922 34),Z3318,(R u79 Z344 79)⟩,⟨Z952,Z2170,Z3789,Z952⟩,⟨Z1215,(R Z2620 u59 59),Z4108,Z1215⟩,⟨(R u125 Z1491 125),(R u125 Z2956 125),(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z2005 u111 111) u119 119),Z3496,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u82 Z1011 82),Z2231,Z3858,(R u82 Z1011 82)⟩,⟨(R Z1282 u81 81),Z2680,Z4132,(R Z1282 u81 81)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z3012 u114 114),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1789,(R u127 (R u125 Z3154 125) 127),(R u65 Z128 65)⟩,⟨(R u14 Z628 14),Z2091,Z3617,(R u14 Z628 14)⟩,⟨(R u82 Z1113 82),(R u125 Z2321 125),Z4018,(R u82 Z1113 82)⟩,⟨Z1381,(R (R Z2802 u114 114) u117 117),Z1381,Z1381⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z1854,(R u63 Z3235 63),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u82 Z910 82),(R u34 Z2128 34),Z3722,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 (R u80 Z2474 80) 112),Z4047,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1429,(R (R Z2909 u119 119) u128 128),Z1429,Z1429⟩⟩,⟨⟨Z406,(R u98 Z1938 98),Z3333,Z406⟩,⟨Z963,(R Z2195 u59 59),Z3817,Z963⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2642 u119 119) u123 123),Z4112,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1500,Z2965,Z1500,Z1500⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R (R Z2009 u111 111) u119 119),Z3536,(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2252,Z3863,(R (R Z1046 u17 17) u53 53)⟩,⟨(R u82 Z1316 82),Z2691,Z4156,(R u82 Z1316 82)⟩,⟨(R u32 Z1628 32),Z3071,(R u32 Z1628 32),(R u32 Z1628 32)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z1794 u97 97),(R u125 (R Z3175 u117 117) 125),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u79 Z659 79),Z2097,Z3639,(R u79 Z659 79)⟩,⟨Z1126,(R u14 Z2339 14),(R (R Z4029 u53 53) u117 117),Z1126⟩,⟨(R Z1391 u123 123),(R u63 Z2815 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1882,(R u63 Z3246 63),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z926,(R u98 Z2152 98),Z3739,Z926⟩,⟨(R u32 Z1187 32),Z2488,Z4055,(R u32 Z1187 32)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2922,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z441 65),Z1955,Z3341,(R u65 Z441 65)⟩,⟨(R u18 Z971 18),Z2205,Z3833,(R u18 Z971 18)⟩,⟨Z1248,(R (R Z2646 u119 119) u123 123),Z4121,Z1248⟩,⟨(R u32 Z1504 32),(R Z2989 u50 50),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u12 Z522 12),(R u8 Z2021 8),Z3572,(R u12 Z522 12)⟩,⟨Z1063,(R u112 Z2261 112),Z3874,Z1063⟩,⟨(R u82 Z1328 82),(R Z2696 u114 114),(R (R Z4160 u53 53) u117 117),(R u82 Z1328 82)⟩,⟨(R u32 (R Z1632 u16 16) 32),(R Z3094 u59 59),(R u32 (R Z1632 u16 16) 32),(R u32 (R Z1632 u16 16) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
