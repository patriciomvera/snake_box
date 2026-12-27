import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2573637 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138548129792016) (lf 141838208024582) (lf 141838208024582)) (lf 102816082649227) (lf 120410416455883) (lf 1117024664621220008)) (node (node (lf 936836693155217544) (lf 126456320278586) (lf 936836693155217544) (lf 936836693155217544)) (lf 1466419) (lf 50033618231379) (lf 1693419987324829752)) (node (lf 1269787) (lf 94300641405253634983526424) (lf 66526963769369) (lf 3178789)) (node (lf 106113677910161) (lf 9298023808194401697948) (lf 8265136760400524181660) (lf 3539291))) (node (node (node (lf 13356032135) (lf 86871887822876) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14832738507) (lf 1657386792527921200)) (node (node (lf 1466515) (lf 119860592590926) (lf 1466515) (lf 1466515)) (lf 133602945163411) (lf 133605092909203) (lf 16980549821)) (node (lf 102814874558603) (lf 9150449853405433594024) (lf 9150593986187708924056) (lf 3359031)) (node (lf 1417385) (lf 869298094524989600) (lf 53332555800657) (lf 3244397))) (node (node (node (lf 13624254603) (lf 105563719991326) (lf 13624254603) (lf 13624254603)) (lf 96768768688294) (lf 13960339654) (lf 134706483716275)) (node (node (lf 12282224793) (lf 126458467762266) (lf 12282224793) (lf 12282224793)) (lf 12148170901) (lf 14832804051) (lf 3162371)) (node (lf 10478164998020038606868) (lf 103366643826842) (lf 120410617757850) (lf 3473729)) (node (lf 127005875314855) (lf 127008023060679) (lf 1892455) (lf 3375481))) (node (node (node (lf 17043571204103) (lf 102266795671606) (lf 17043571204103) (lf 17043571204103)) (lf 97318524526737) (lf 123709085573321) (lf 136905641320661)) (node (node (lf 963870386419859590) (lf 1966192) (lf 963870386419859590) (lf 963870386419859590)) (lf 12282388647) (lf 14564384967) (lf 3178773)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 123709890977997) (lf 3457359)) (node (lf 12416524455) (lf 14027399367) (lf 1908841) (lf 83572547584016)))) (node (node (node (node (lf 9799024774) (lf 102264782405656) (lf 9799024774) (lf 9799024774)) (lf 3288703019) (lf 119860593524939) (lf 68726792233005)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 50033618214931) (lf 16712016057)) (node (lf 32437673615379) (lf 136901614297269) (lf 136903762043093) (lf 3309861)) (node (lf 106113677893785) (lf 1581121) (lf 9298167940976408625308) (lf 3408225))) (node (node (node (lf 110512261177481) (lf 113260167282716) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 15906611405) (lf 16175145169)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 1089973376486105234) (lf 1089990970819895442) (lf 3129438)) (node (lf 120407194820755) (lf 33539064487963) (lf 12765570287955625001034) (lf 3211577)) (node (lf 1368103) (lf 1745097) (lf 1585320401457315920) (lf 3375473))) (node (node (node (lf 909820593553113227) (lf 123155906297886) (lf 909820593553113227) (lf 909820593553113227)) (lf 1450033) (lf 53331750412361) (lf 134156727894194)) (node (node (lf 14429905049) (lf 138553095848026) (lf 14429905049) (lf 14429905049)) (lf 12685058197) (lf 16443449557) (lf 3227907)) (node (lf 121506572230805) (lf 1548349) (lf 68725987057755) (lf 3178821)) (node (lf 127005875298439) (lf 127007486173319) (lf 1612345848116068390) (lf 3187075))) (node (node (node (lf 25840603750411) (lf 119858981978166) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849705) (lf 123709085573265) (lf 1135043461982863572)) (node (node (lf 1261056277933662228) (lf 133057014022256) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 66524279136309) (lf 53332287348821) (lf 3490073)) (node (lf 1288081172555055118) (lf 106115557187757) (lf 121510733455517) (lf 3277139)) (node (lf 11879653513) (lf 14564335817) (lf 66527500754985) (lf 100065222246416)))) (node (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 1679437) (lf 138554573168812)) (node (node (lf 3422773267) (lf 119859653066816) (lf 3422773267) (lf 3422773267)) (lf 11289920815357093109778) (lf 12470512451469814947858) (lf 68727329366077)) (node (lf 50031738740763) (lf 101717107875993) (lf 136903762043081) (lf 3162411)) (node (lf 106113677861009) (lf 175926223011888) (lf 6510338079) (lf 3539297))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 25841409253391) (lf 44535523106831) (lf 1085497268139327664)) (node (node (lf 99516339658901) (lf 119861129461846) (lf 99516339658901) (lf 99516339658901)) (lf 4094074931) (lf 6241820755) (lf 2072769)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 121510733439179) (lf 3391803)) (node (lf 56628540203047) (lf 56630151028807) (lf 15101272225) (lf 3539313))) (node (node (node (lf 95118293049483) (lf 136350046027806) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446959) (lf 62128917192781) (lf 2007157)) (node (node (lf 12282224775) (lf 133055940280416) (lf 12282224775) (lf 12282224775)) (lf 31339772796967) (lf 16443416725) (lf 3326211)) (node (lf 103914386137229) (lf 68723839311931) (lf 53332555767837) (lf 3293509)) (node (lf 1035927981531652230) (lf 1035945575462789254) (lf 128108608413863) (lf 3416479))) (node (node (node (lf 43433863667727) (lf 131953610063926) (lf 43433863667727) (lf 43433863667727)) (lf 106114751766673) (lf 132506252353681) (lf 2039929)) (node (node (lf 14563877013) (lf 138555109113976) (lf 14563877013) (lf 14563877013)) (lf 66524279136297) (lf 53332287348761) (lf 3490077)) (node (lf 10738720922) (lf 139100906021045) (lf 139103322218709) (lf 3408215)) (node (lf 8560118009301034123400) (lf 14564270217) (lf 13282196222757367775272) (lf 117657408552976)))) (node (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 7315529805) (lf 62129722695729)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 102816485367955) (lf 133605361361107) (lf 1711436585663037500)) (node (lf 102815008792731) (lf 136901614280857) (lf 136903762026649) (lf 3522863)) (node (lf 8265006124671624741008) (lf 12953559201) (lf 6376054863) (lf 3457383))) (node (node (node (lf 2885902347) (lf 136349911810076) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 114912858300615) (lf 1666395641519816786)) (node (node (lf 10671562899) (lf 131955757547606) (lf 10671562899) (lf 10671562899)) (lf 4094074901) (lf 5973385237) (lf 1974497)) (node (lf 8043618172539944263826) (lf 103916399583387) (lf 120960977617098) (lf 3350935)) (node (lf 100617059377319) (lf 12027736546106405347334) (lf 23757373539) (lf 3539315))) (node (node (node (lf 774704907479523466) (lf 119858445107246) (lf 774704907479523466) (lf 774704907479523466)) (lf 35737416572945) (lf 62128917192721) (lf 68727597867061)) (node (node (lf 819742003801768070) (lf 131956831289446) (lf 819742003801768070) (lf 819742003801768070)) (lf 170427993702438) (lf 1540282755513507922) (lf 3514795)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 68725718556701) (lf 3342663)) (node (lf 3288670217) (lf 5973352521) (lf 1044962122311188646) (lf 3441023))) (node (node (node (lf 114909770817677) (lf 113262180548666) (lf 114909770817677) (lf 114909770817677)) (lf 8855301943827497320616) (lf 8855446076609906966672) (lf 66527500640313)) (node (lf 14563877001) (lf 66524279119897) (lf 53332287332377) (lf 3440927)) (node (lf 123705863954589) (lf 106115557138589) (lf 139103322218653) (lf 3211609)) (node (lf 1342097980676988938) (lf 50033081294923) (lf 136904835915945) (lf 1179664))))) (node (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 102266259734699) (lf 113813212455051) (lf 1941613)) (node (node (lf 936845489248239752) (lf 1523770) (lf 936845489248239752) (lf 936845489248239752)) (lf 32439284441139) (lf 63227757764691) (lf 16712114393)) (node (lf 32437673631771) (lf 94300641436780481642561560) (lf 66526426767385) (lf 3195173)) (node (lf 123705863954577) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 100066027552796) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 13758980237) (lf 1657386792527724592)) (node (node (lf 1728659) (lf 123159127523406) (lf 1728659) (lf 1728659)) (lf 133603213598867) (lf 133605361344659) (lf 16980353213)) (node (lf 120407060603019) (lf 9150449853405299277976) (lf 1794139) (lf 3424567)) (node (lf 1482921) (lf 630857) (lf 12986944728738600517712) (lf 3309933))) (node (node (node (lf 11476885643) (lf 113260301500446) (lf 11476885643) (lf 11476885643)) (lf 11812593834) (lf 13893189830) (lf 134706483585203)) (node (node (lf 14429708441) (lf 1785946) (lf 14429708441) (lf 14429708441)) (lf 16443154611) (lf 16443416787) (lf 3187075)) (node (lf 10478164998020038606860) (lf 103366643761306) (lf 1810525) (lf 3506497)) (node (lf 100617059360903) (lf 127007083520135) (lf 57731273482279) (lf 3424633))) (node (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849709) (lf 132505178595529) (lf 136905641320629)) (node (node (lf 963870386419810438) (lf 1982578) (lf 963870386419810438) (lf 963870386419810438)) (lf 101167352135846) (lf 14430134471) (lf 3277077)) (node (lf 8117414157133615890572) (lf 68723570810909) (lf 139103322218715) (lf 3490127)) (node (lf 11342766217) (lf 14564270279) (lf 66528037642343) (lf 85771570872336)))) (node (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 113263389532298) (lf 1639371844329504812)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 63227757748243) (lf 1121530463204868280)) (node (lf 50029859659795) (lf 106115288719529) (lf 119311441764505) (lf 3326245)) (node (lf 123705863938201) (lf 35738222010417) (lf 6510338139) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 117658213859356) (lf 110512261243017) (lf 110512261243017)) (lf 26941189349415) (lf 14832738445) (lf 16175145137)) (node (node (lf 10182981059645284720658) (lf 133054732320846) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1089973376620322962) (lf 1089990970954113170) (lf 2072825)) (node (lf 102815008776331) (lf 33539064422427) (lf 12765570287955625000986) (lf 3277113)) (node (lf 30239724216359) (lf 1745101) (lf 15101305049) (lf 3457393))) (node (node (node (lf 86321394720907) (lf 126454441230366) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622125) (lf 62128917192783) (lf 134156727763122)) (node (node (lf 12282224787) (lf 126458870415456) (lf 12282224787) (lf 12282224787)) (lf 16443220149) (lf 14564368533) (lf 3260675)) (node (lf 121506572230797) (lf 35738222026805) (lf 53332555816989) (lf 3195205)) (node (lf 819750800968704134) (lf 127008023044231) (lf 1612345298024710182) (lf 3219847))) (node (node (node (lf 43432789794827) (lf 123157516910646) (lf 43432789794827) (lf 43432789794827)) (lf 106114751783057) (lf 132505178595473) (lf 1117027414004367540)) (node (node (lf 1261056277933662216) (lf 136355548954736) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 35737953558569) (lf 66526426882133) (lf 3244315)) (node (lf 157236471259150) (lf 106115557187741) (lf 139103053766861) (lf 3293523)) (node (lf 15637815465) (lf 15638077641) (lf 66528037642313) (lf 102264245534736)))) (node (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 5436448843) (lf 131957301805228)) (node (node (lf 5570256915) (lf 123158187999296) (lf 5570256915) (lf 5570256915)) (lf 102816619602099) (lf 12470512453668838203410) (lf 68727329235005)) (node (lf 85232590957988797898440714) (lf 136901614297257) (lf 119311441666201) (lf 3326251)) (node (lf 123705863905425) (lf 175926222979120) (lf 6376087639) (lf 3162467))) (node (node (node (lf 1138699) (lf 1277980) (lf 1138699) (lf 1138699)) (lf 1360113478899417126) (lf 12322848423588720623686) (lf 1990771)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 7852433491) (lf 2040049)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 121510733439131) (lf 3506491)) (node (lf 56628540137479) (lf 56629748359175) (lf 15101206689) (lf 3359091))) (node (node (node (lf 112710479093899) (lf 138549069316126) (lf 112710479093899) (lf 112710479093899)) (lf 62125695688721) (lf 53331750395921) (lf 68727597867123)) (node (node (lf 14429708423) (lf 136354475212896) (lf 14429708423) (lf 14429708423)) (lf 1396146674501828646) (lf 9003002018649834406036) (lf 3350935)) (node (lf 121506572181645) (lf 68723570860085) (lf 68725987057741) (lf 3342661)) (node (lf 1384489) (lf 1646665) (lf 127008828350631) (lf 3359103))) (node (node (node (lf 81605370723237347941498886) (lf 136351656640566) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030833297) (lf 8855446076609906966728) (lf 66528306077785)) (node (lf 10805780617) (lf 66524279136281) (lf 66526426882121) (lf 3522845)) (node (lf 88521357631641) (lf 103916399599773) (lf 123709890928797) (lf 3424599)) (node (lf 1400875) (lf 15638012041) (lf 132506789404873) (lf 119856431841296)))) (node (node (node (node (lf 13355786375) (lf 133051108442136) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 5436448781) (lf 62129722499121)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 133603213615283) (lf 120410819158163) (lf 1711436585662906428)) (node (lf 120407194837147) (lf 106115288604825) (lf 123709622395033) (lf 3162419)) (node (lf 8265006124671490523280) (lf 12953526449) (lf 6376054815) (lf 3211625))) (node (node (node (lf 5033385995) (lf 138548935098396) (lf 5033385995) (lf 5033385995)) (lf 97318524510375) (lf 114363102478534) (lf 1666395641519816754)) (node (node (lf 12282175635) (lf 136353804124246) (lf 12282175635) (lf 12282175635)) (lf 7852236853) (lf 7852499029) (lf 1974465)) (node (lf 8043618172539944263818) (lf 102816351084699) (lf 990912328639266970) (lf 3375425)) (node (lf 96218610196615) (lf 118211393167559) (lf 23757471843) (lf 3309941))) (node (node (node (lf 918828891648401546) (lf 1425454) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446953) (lf 123709085573325) (lf 13724918087124272185396)) (node (node (lf 963857191877623942) (lf 133056342933606) (lf 963857191877623942) (lf 963857191877623942)) (lf 101717107957927) (lf 1540282755513507910) (lf 3547567)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 105180088500219139439820828) (lf 3162443)) (node (lf 7046832169) (lf 7047094345) (lf 1044962122311188646) (lf 3473791))) (node (node (node (lf 114910844559497) (lf 117660227125306) (lf 114910844559497) (lf 114910844559497)) (lf 8855301943827497320592) (lf 8855446076609906933904) (lf 1693419988130267224)) (node (lf 14564139161) (lf 35737953443865) (lf 66526426865689) (lf 3473695)) (node (lf 88521357598865) (lf 106115557073053) (lf 139103053717661) (lf 3359067)) (node (lf 102816082665643) (lf 50033081278475) (lf 128108608430249) (lf 131951059927056))))) (node (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (lf 95669055742090) (lf 120410282221707) (lf 68727060930637)) (node (node (lf 936845490254913676) (lf 131953878499386) (lf 936845490254913676) (lf 936845490254913676)) (lf 63225610018867) (lf 63228026200147) (lf 16712114361)) (node (lf 50029859676187) (lf 106115288719541) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 123708011454623) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 102265050841116) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 14832771277) (lf 1657386792259289136)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 837769598330101906) (lf 981902380739747986) (lf 139104664395965)) (node (lf 120409073885339) (lf 1531963) (lf 51133398278171) (lf 3506487)) (node (lf 1482925) (lf 178126521466952) (lf 1585320401457348696) (lf 3342701))) (node (node (node (lf 13624369291) (lf 117658348077086) (lf 13624369291) (lf 13624369291)) (lf 11812593830) (lf 1712209) (lf 133605898215603)) (node (node (lf 12282175623) (lf 131956025983066) (lf 12282175623) (lf 12282175623)) (lf 12685090997) (lf 14295916693) (lf 3195139)) (node (lf 121506840682651) (lf 846779546229620890) (lf 53332555817045) (lf 3522881)) (node (lf 127005875364007) (lf 127008023109831) (lf 1612345848116297798) (lf 3449251))) (node (node (node (lf 43432789811215) (lf 113261912113206) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783081) (lf 114912858284177) (lf 139104664576213)) (node (node (lf 1253401) (lf 2031736) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 118761685926086) (lf 3375385)) (node (lf 1302559) (lf 95509714816837451367415836) (lf 123709890977949) (lf 3539279)) (node (lf 15637749927) (lf 15638012103) (lf 62129454243881) (lf 86871082516496)))) (node (node (node (node (lf 1006706695) (lf 113259898847256) (lf 1006706695) (lf 1006706695)) (lf 4094042157) (lf 119860459298954) (lf 1639378441399271468)) (node (node (lf 1812111379) (lf 113262583201856) (lf 1812111379) (lf 1812111379)) (lf 63225878437907) (lf 63228026183699) (lf 2072701)) (node (lf 32437673615371) (lf 106115288719513) (lf 123709622509769) (lf 3162407)) (node (lf 106113677893777) (lf 1441187618913452080) (lf 6510338135) (lf 3490145))) (node (node (node (lf 900803498022609030) (lf 119857237147676) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941189349391) (lf 8707854109071898132620) (lf 132506789224625)) (node (node (lf 10182981059645553156114) (lf 136353267253326) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 1744981) (lf 2072817)) (node (lf 120407194820747) (lf 1414163272303001642) (lf 12765570287955624935450) (lf 3326265)) (node (lf 56628540153895) (lf 14228750536) (lf 15101305041) (lf 3482023))) (node (node (node (lf 95117487743115) (lf 1294366) (lf 95117487743115) (lf 95117487743115)) (lf 35737416622121) (lf 53331750412305) (lf 1099011914909499570)) (node (node (lf 14429708435) (lf 1835104) (lf 14429708435) (lf 14429708435)) (lf 9002857885867424759956) (lf 16443482325) (lf 3285391)) (node (lf 121508719730843) (lf 35738222026797) (lf 68725718605853) (lf 3227973)) (node (lf 1035923583082487942) (lf 963883583378350214) (lf 128108608643271) (lf 3375485))) (node (node (node (lf 25840603750407) (lf 126456051843126) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607919) (lf 123709085556881) (lf 1135041812513849524)) (node (node (lf 10268876937) (lf 138554572243056) (lf 10268876937) (lf 10268876937)) (lf 35737953558553) (lf 53332287348809) (lf 3326235)) (node (lf 1288081172555055118) (lf 139101174472891) (lf 121510733389981) (lf 3342675)) (node (lf 15637881001) (lf 14027399305) (lf 66528037642281) (lf 105562780467216)))) (node (node (node (node (lf 4765048839) (lf 126454038577176) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 6241755211) (lf 138554371571884)) (node (node (lf 5570453523) (lf 126456722931776) (lf 5570453523) (lf 5570453523)) (lf 100617462112403) (lf 120410953392339) (lf 68726792364093)) (node (lf 87421711769747) (lf 136901614297241) (lf 136903762043033) (lf 3359023)) (node (lf 8265006124671624773784) (lf 12953559225) (lf 6376087631) (lf 3342691))) (node (node (node (lf 1812062219) (lf 131951865233436) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 12322848423588720623630) (lf 64329148424243)) (node (node (lf 954862087250813074) (lf 126458199326806) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639445) (lf 6241853525) (lf 2040033)) (node (lf 6862900449933387776138) (lf 103916399648939) (lf 121510733373595) (lf 3522875)) (node (lf 10847144907794660253702) (lf 56630687948871) (lf 1013430876934635680) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 100067235512366) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 62128917192777) (lf 66528306159669)) (node (node (lf 14429905055) (lf 138553498501216) (lf 14429905055) (lf 14429905055)) (lf 170428060852274) (lf 1761367) (lf 3449251)) (node (lf 121508719730837) (lf 68723570860077) (lf 53332555702301) (lf 3211591)) (node (lf 3825541159) (lf 5436416071) (lf 127558852821190) (lf 3383707))) (node (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 8265082710607389065360) (lf 66528306077753)) (node (lf 12416458905) (lf 35737953542169) (lf 66526426882073) (lf 3359007)) (node (lf 88521357631633) (lf 139100906021037) (lf 139103322218701) (lf 3490135)) (node (lf 32438747504683) (lf 8560262142083443769480) (lf 132506789404841) (lf 123154966773776)))) (node (node (node (node (lf 1368199) (lf 136349643374616) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 7315628109) (lf 62129454063665)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 102816619585683) (lf 133605361377491) (lf 1711436585126035516)) (node (lf 102814874558611) (lf 136901614182553) (lf 136903761928345) (lf 3277107)) (node (lf 368681) (lf 12953526433) (lf 6375989279) (lf 3309929))) (node (node (node (lf 10403029131) (lf 100066161770526) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 114363102478534) (lf 1666395641519685682)) (node (node (lf 14429659283) (lf 138552827412566) (lf 14429659283) (lf 14429659283)) (lf 12416622771) (lf 6241820693) (lf 1843393)) (node (lf 8043618172539877081226) (lf 846779546229620890) (lf 120960977617050) (lf 3408193)) (node (lf 127005338443943) (lf 127007486189767) (lf 1884387) (lf 3342709))) (node (node (node (lf 918828892453707914) (lf 131953073193006) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446929) (lf 132505178595533) (lf 13724936101522781667380)) (node (node (lf 963870386419859602) (lf 136354877866086) (lf 963870386419859602) (lf 963870386419859602)) (lf 12416639155) (lf 1540282755446358086) (lf 3383707)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 7046897705) (lf 5436416009) (lf 127558852591782) (lf 3506559))) (node (node (node (lf 114910844690577) (lf 119859250413626) (lf 114910844690577) (lf 114910844690577)) (lf 8855301943827497287824) (lf 8855446076609772716176) (lf 1693419988130267192)) (node (lf 119307280490633) (lf 66524816023593) (lf 66526963769417) (lf 3490079)) (node (lf 106113677910169) (lf 139101174472861) (lf 139103053652125) (lf 3391835)) (node (lf 96218878664843) (lf 1486230763086635018) (lf 136904835670185) (lf 133050571571216))))) (node (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (lf 102266125508746) (lf 120410416439435) (lf 68727060930605)) (node (node (lf 936845490254913672) (lf 133053390143546) (lf 936845490254913672) (lf 936845490254913672)) (lf 32439284424723) (lf 63228026216531) (lf 16712016089)) (node (lf 50031738724379) (lf 101717107974297) (lf 123709622509781) (lf 3260709)) (node (lf 88521223381137) (lf 9298023808193998979228) (lf 9298154428528259072156) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 105563585773596) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 14027432077) (lf 16175177961)) (node (node (lf 14161240211) (lf 1687630) (lf 14161240211) (lf 14161240211)) (lf 1089971177462849682) (lf 1089988771796639890) (lf 1139544861982818492)) (node (lf 102815008776339) (lf 33539064487979) (lf 51133398212635) (lf 3522871)) (node (lf 12081004712) (lf 1679561) (lf 1585320401457348688) (lf 3285391))) (node (node (node (lf 13624500363) (lf 119857371365406) (lf 13624500363) (lf 13624500363)) (lf 11745444006) (lf 53331750412365) (lf 134156727894226)) (node (node (lf 14429659271) (lf 136354072559706) (lf 14429659271) (lf 14429659271)) (lf 16443187381) (lf 14832836821) (lf 3219847)) (node (lf 103914386186389) (lf 102816283967642) (lf 53332555817037) (lf 3547567)) (node (lf 127005338427527) (lf 118211393151111) (lf 1612345848116297766) (lf 3539321))) (node (node (node (lf 43433863553039) (lf 117659958689846) (lf 43433863553039) (lf 43433863553039)) (lf 97318524493969) (lf 132506252353743) (lf 139104664576181)) (node (node (lf 48932092846101) (lf 2064508) (lf 48932092846101) (lf 48932092846101)) (lf 35737953558581) (lf 1777753) (lf 3424537)) (node (lf 157236471259162) (lf 106115557187765) (lf 139103053766869) (lf 3162451)) (node (lf 12416589993) (lf 13490512009) (lf 66527500755017) (lf 95667175669776)))) (node (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 119860593516682) (lf 138554573168844)) (node (node (lf 5570207763) (lf 117660629778496) (lf 5570207763) (lf 5570207763)) (lf 11289668611578937106450) (lf 12470404365078758055954) (lf 68727329366109)) (node (lf 50029859659787) (lf 136902151184567) (lf 123709622509721) (lf 3211559)) (node (lf 123705863938193) (lf 175926223011896) (lf 6510338127) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 123155772080156) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189316623) (lf 1695823) (lf 16174948529)) (node (node (lf 86321931657363) (lf 138552290541646) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 5973385299) (lf 2072801)) (node (lf 120409073901723) (lf 1414163272303001626) (lf 12765570287405265141786) (lf 3359035)) (node (lf 30239724199943) (lf 1630279) (lf 15101304993) (lf 3506545))) (node (node (node (lf 112709673787531) (lf 131951999451166) (lf 112709673787531) (lf 112709673787531)) (lf 35737416622097) (lf 62127843434513) (lf 133605831098546)) (node (node (lf 14429905043) (lf 131956428636256) (lf 14429905043) (lf 14429905043)) (lf 1499191) (lf 14832803989) (lf 3293443)) (node (lf 121508719763613) (lf 35738222026781) (lf 68725987057749) (lf 3260741)) (node (lf 1035927981128999046) (lf 1035941177416278150) (lf 128108608643239) (lf 3391869))) (node (node (node (lf 43432789794823) (lf 1490998) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849681) (lf 123709085524113) (lf 1135043461982617780)) (node (node (lf 12416393365) (lf 136355683172466) (lf 12416393365) (lf 12416393365)) (lf 66524816023607) (lf 66526963769431) (lf 3391773)) (node (lf 10805829787) (lf 103916399665309) (lf 139103053766813) (lf 3359063)) (node (lf 15637749897) (lf 15638143177) (lf 13282160193960348811304) (lf 113259361976336)))) (node (node (node (node (lf 1122439) (lf 1245208) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 6241787981) (lf 1974385)) (node (node (lf 1220755) (lf 1572928) (lf 1220755) (lf 1220755)) (lf 133602945179827) (lf 133605092925651) (lf 1711436585663037532)) (node (lf 87421711769739) (lf 106115288703129) (lf 123709622493337) (lf 3457327)) (node (lf 8265006124671624773776) (lf 12953559217) (lf 6376087583) (lf 3424615))) (node (node (node (lf 5033287691) (lf 133051376877596) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 12322848423588720590862) (lf 63228563054643)) (node (node (lf 954862087519248530) (lf 1753174) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 7852466261) (lf 2040001)) (node (lf 8043492070650799079562) (lf 103916399648923) (lf 120410684874907) (lf 3277117)) (node (lf 10847144912192706764806) (lf 12027664488512367419398) (lf 1859683) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 105564793733166) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 53331750363153) (lf 68727597867093)) (node (node (lf 14429905031) (lf 1884262) (lf 14429905031) (lf 14429905031)) (lf 170428060852262) (lf 12617996333166656897094) (lf 3482023)) (node (lf 121508719730829) (lf 68723570860061) (lf 68725987057693) (lf 3293511)) (node (lf 3825606697) (lf 5973286983) (lf 127558852821158) (lf 3408255))) (node (node (node (lf 114908697043081) (lf 105565599039546) (lf 114908697043081) (lf 114908697043081)) (lf 132503030800529) (lf 8855378520966094717072) (lf 66528305946681)) (node (lf 12416393353) (lf 66524816023605) (lf 66526963769429) (lf 3408159)) (node (lf 106113677910173) (lf 139100906021021) (lf 123709890863261) (lf 3539287)) (node (lf 32438747488267) (lf 1663051) (lf 136904835915977) (lf 126453501706256)))) (node (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 11879686285) (lf 14027432139) (lf 1657386792527921232)) (node (node (lf 1269907) (lf 117661569302606) (lf 1269907) (lf 1269907)) (lf 133603213631667) (lf 120410953375891) (lf 16980549853)) (node (lf 120407060603027) (lf 7084382990303170461848) (lf 9150562459341049888920) (lf 3309875)) (node (lf 160532187676712) (lf 12953460897) (lf 1843297) (lf 3342697))) (node (node (node (lf 11476770955) (lf 102265185058846) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 13960339658) (lf 134706483716307)) (node (node (lf 10671562887) (lf 123159932829786) (lf 10671562887) (lf 10671562887)) (lf 12685058227) (lf 14564368595) (lf 1135043461647171776)) (node (lf 1286173) (lf 103366643826858) (lf 120960977551514) (lf 3440961)) (node (lf 100616656707719) (lf 113812943986823) (lf 1982691) (lf 3252619))) (node (node (node (lf 17043571204107) (lf 136351119769646) (lf 17043571204107) (lf 17043571204107)) (lf 106114751783085) (lf 114912858316945) (lf 139104933028083)) (node (node (lf 963870386017157254) (lf 138553901154406) (lf 963870386017157254) (lf 963870386017157254)) (lf 12416639143) (lf 14564384979) (lf 3244303)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 123709890978005) (lf 3359055)) (node (lf 11879653543) (lf 7047159881) (lf 127008761233574) (lf 3539327))) (node (node (node (lf 792721505079361672) (lf 123157785346106) (lf 792721505079361672) (lf 792721505079361672)) (lf 8855301943827363070096) (lf 1728595) (lf 1693419988130136120)) (node (lf 7969822190145161560200) (lf 66524816023577) (lf 53332287234073) (lf 3522847)) (node (lf 123705863954585) (lf 9298023808194401697964) (lf 9298167940976811344076) (lf 3490139)) (node (lf 102815948431499) (lf 1486237360156401674) (lf 1080992019110232232) (lf 136349106503696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e129825d10ad 0x215c3f382510fd9 0x112c2c784328fcf 0x23ce1f483ac90af) (w 0x23d622183e1087d 0x1bd247bc0630469 0x23e639d86f58faa 0x178c46948fb82ce)) (q (w 0x140440a48fd9196 0x1cea480c5e311ff 0x23e41c849038faa 0x233c2808818920b) (w 0x1b6c3a2490791d6 0x237447f88ca8e8b 0xe4c36c874291ff 0x4041a049098dfa))) (q (q (w 0x24363e287c29217 0x44443f490f8e7e 0x14861f485209223 0x1c52489c5130759) (w 0x1f143c549158faa 0x16a43e1c7c3122f 0x246e2c885a89233 0x1e1a48ec5e30cf5)) (q (w 0x24860b5891f8dea 0x248e36e87d30d51 0x1e1a492c7d50f81 0x1f543e949278faa) (w 0x1aa4495c7871253 0x1cba497c5a9125b 0x11643fb472f8faa 0x11643f2493191b2)))) (q (q (q (w 0x1b5c3cc4933909e 0x24a649487c08f33 0x1c8238ac9030e29 0x138c2214925924a) (w 0x24de1f58600926b 0x1f0249cc1e50c01 0x127429c493b9246 0x110420f88f2927b)) (q (w 0x250620f8440927f 0x18943e987d50f51 0xeb24a1c5e30d52 0x136a4a2c45f08ca) (w 0x16a43c386dd0ede 0x251e21683ac8dbb 0x224a4c4030759 0x27c29e494b808a))) (q (q (w 0x253e36d86fe929b 0x1c144a8c7bf0f41 0x25443a649538c1a 0x8ca4a8c3a50c1a) (w 0x9441c949558362 0x23142a5883492af 0x256e3ee86a892b3 0x1bfc35486db0fbd)) (q (w 0x1c5c3d686fa8dff 0x257e1a7883492bb 0x5c24b0c3af0881 0x49c1a04963813e) (w 0x4a429e49658546 0x25a6088816892cf 0x110a49fc93f0885 0x7b4171496b880e))))) (q (q (q (q (w 0x18924b6c1c10bba 0xe4c2d4896f8cf2 0x25c639d87870f52 0x224b9c1c70bb9) (w 0x11a422049758546 0x1c6e3e4871a92ef 0xe324bcc2ef05a5 0xb1c337497b86a2)) (q (w 0x6600c803092fb 0xa92485c3491215 0x1c1c0cf497f857a 0x1b8e37189818d9a) (w 0xe943c187bf0e99 0x7142eb455b8ab6 0x1b0c38881f89307 0xe4447c816a8e23))) (q (q (w 0x1b343a783a4930b 0x22741b5888a8e9f 0xc5e18b81a6930f 0x261c1be837710ed) (w 0x26261008008930f 0x262e1a08343053a 0x26363e787d10f11 0x1d0c4c7c78f0f19)) (q (w 0x1d824c9c5a71323 0x1e3c3b147618f5a 0x1b5636a87228ec7 0x1cf2391c91f0b4d) (w 0xe444cac7cf0fa2 0x47c0918008932f 0x266e09080089333 0x1f543bd499d823a)))) (q (q (q (w 0x1cc24cfc7870ef7 0x268637b87318fa2 0x26664ce899910f9 0x45608a81170011) (w 0x1c02055c6e30155 0x1d4a371c19f0e22 0x1c4638583a50da6 0x10ea4d1c4610759)) (q (w 0x15844d149a5878a 0x1f663ec86a89347 0x15c62ba85710759 0x14fa18bc31b062d) (w 0x244a2bac56b0802 0x1d6c1fe49138a16 0xff61d287490d86 0x1c5a4d3c49d09c9))) (q (q (w 0x1c09c49a98dae 0x116c1d641398276 0x26ae28d85170277 0x4a44d6c12d0011) (w 0x26c63ea8720935f 0x1cea4d9c90f0cfd 0x26de16b89b59362 0x1c924dcc281065d)) (q (w 0x1bf416b89bb8db2 0x26fe3e28772937b 0x270e26d89c18df2 0x1be23b7c7d50edd) (w 0x27c07149c58daa 0x1c5c3d687da938f 0x1eb611b87178d52 0x90a38cc6db0e31)))))) (q (q (q (q (q (w 0x15ac1d649c983fa 0x219c27788729397 0x1dbc3c349cd90d6 0x27463e887ce939f) (w 0x234a37ec6d90df9 0x274e435889305de 0x67c39487cb0e05 0x1b643c685a68e53)) (q (w 0x275609581708db3 0x1c724ebc25f034d 0x1b3638382910d9a 0x1c2a383c7490749) (w 0x1d4c369c19f0da6 0x22385c3a5056a 0x14fa4ecc12b024e 0x9944eb49db880e))) (q (q (w 0x27761b381a693af 0x1b1e3638703033d 0x1502381c7290605 0x10c19f49df926a) (w 0x24543c349e18682 0x26441c849e3846e 0x279e210840a93cb 0x22394c7290601)) (q (w 0x254c0cf49e983fe 0x27ae203800892a7 0x2232fc65f0c91 0x28c4f549ed853a) (w 0x1d7e3ea875e93df 0x1f443be49f18f0e 0x11023b8c77113e7 0x18dc2e549f58776)))) (q (q (q (w 0x133c0aa80b68b97 0x101c29c42c98592 0x27de0e285dc8c6f 0x11c4fcc1c5048d) (w 0x27ee220843f07a2 0x27f646d84871181 0x27fe1a8834f1075 0x1aa41c889030fa5)) (q (w 0x91a500c3611207 0xd844734a038402 0x178c2e44a059066 0x2426484816a940f) (w 0x2642678149016d 0x21342c888cc8133 0x282e2b6815a9413 0x28364178105117d))) (q (q (w 0x5aa507c2010485 0x1f72508c23712ba 0x1bfc0b547dd8f1e 0xd9c149833e8dff) (w 0x285636b87aa9427 0x20bc46a854d117d 0xea41d5847c942f 0x286e1e484409433)) (q (w 0x233250ec24f0725 0x2941534a1f8b1a 0x1eda510c33f0686 0x107c20647b78f8a) (w 0x289601f807e9447 0x1cec3d9c7d50f65 0x6840d283208fab 0x14f44f385408643))))) (q (q (q (q (w 0x287e50f88b693cf 0x2302513c995071d 0x1a02514c8690362 0x163c4534a2b8f82) (w 0x28be0668008945b 0x11142204a3181a6 0x28d606989ac9467 0x28de15e82c50681)) (q (w 0x5c451cc0d313b1 0x7ec0f381a69477 0x81251ec245048e 0x28fe1a08347042e) (w 0x1c04520c7c90d81 0x19fa521c19f0002 0x1f443da4a458a02 0x291e17788968f6b))) (q (q (w 0x1c541c84a4991ca 0x1b040004a4b846a 0xf841e846c18d86 0x293606580088d87) (w 0x7c2204a4f81a2 0x294e329863c94a3 0x295616b89250d01 0x1b0e22186c3087d)) (q (w 0x91c1228215040d 0xbb4177881c94af 0x28b651688cc94b3 0x296e466858b1185) (w 0x2252ec4630759 0x1b6c39a4a5f813e 0x1cd61798a448db7 0xe4a522c5570d2d)))) (q (q (q (w 0x1f0c3404a6185de 0x29962f1868094c7 0x1b5e3d586d70e81 0x272a3d5c2ef1081) (w 0x299e29c89cb8ace 0x29a6098849f0a81 0x90a535c1310a79 0x90a536c217043a)) (q (w 0xb0c3354a6f83be 0x29c6144832e8cd7 0x129a539c24310b5 0x118c2204a758986) (w 0x29e616182a694ef 0x2fc53dc0b90011 0x1d9e3e4876694fb 0x1f243ad4a7f8e92))) (q (q (w 0x2a0632988ae8eb7 0x17624d1c55f1345 0x93c3fd45d98bc2 0x8a4128885d90ba) (w 0x21763f3885c9507 0x22542c2f31135 0xb1c1914a87814e 0x2a2e24e85409513)) (q (w 0x110a3cbc7c50f2d 0xeec1d64a8d878a 0x2a462b083ac951f 0x2a4e121804302e1) (w 0x10ea54ac4c70759 0x69413f4a978776 0x2a6e20f840a9533 0xfc626483f10759))))))) (q (q (q (q (q (q (w 0x2a76283850d0759 0xeb254fc1a10645 0x157c5484aa18982 0x2a9627a867e9547) (w 0x9ee13e81a104f5 0x139213ec5af02e1 0x11421f4aa78872 0x4ea555c27d1553)) (q (w 0x1654461413b88c2 0x29043a44aad914e 0x290a3a4c3a50002 0x19ba141c283050e) (w 0x290635282878596 0x2abe028837b02b1 0x230a558c5b70c91 0xa7c1a34ab38b26))) (q (q (w 0x2ade2cc88a6956b 0x67a55cc3690685 0x2adc45b47118e22 0x2aee0c18170956f) (w 0x2af635282cb070d 0xf32014c0290759 0x27942d24abf87c6 0x160c1d585849583)) (q (w 0x161622c85a88b07 0x1eba561c0450885 0x133432347af8f1e 0x2b1e24c853d158b) (w 0x215642a80630fd1 0x20a366c6cd033d 0x2172564c4250856 0x1692565c2490486)))) (q (q (q (w 0x2b3e0b38acd923e 0x2b462a084210a79 0x193a569c59b02cd 0x1f4437b4ad5853e) (w 0x1aa4494867e95af 0x169256cc6531253 0x27cc3eb4adb925a 0x1524354852915bb)) (q (w 0xfec3a44adf8b16 0xf842ee4ae187f2 0x1142054ae387d6 0x5aa572c53d0a72) (w 0xe3a573c2d5138a 0x26cc1c74ae986c2 0x10a621486149367 0xc230ac12f0681))) (q (q (w 0x59a00dc01b07ce 0x2b5c3be4aeb8222 0x122424087488efb 0x146c28b83ac8903) (w 0x240fe81a68913 0xcfa28bc1c7037a 0x16a256bc2c30596 0x40c0b34aed923e)) (q (w 0x140448c868095df 0x1aac46949198bc6 0x5d44b14af191aa 0x29be537824695e7) (w 0x2bd635e86af070d 0x2bde295899f0b49 0x19223c6c7af0f19 0x46c0b847af853e))))) (q (q (q (q (w 0x26ee4dd877495f3 0xb5257dc3490685 0x245c2d24afd938a 0x2bb40b347738ee6) (w 0x2bfe225861e922f 0x175a4e1c9c302cd 0x16a2580c1c10bea 0x14042d24b038892)) (q (w 0x1aa43ee8774960b 0x1aa2583c4db0fbb 0x155c56d4b098fae 0x2c362a48ada9617) (w 0x1aa43e787d10fad 0x1d4e3a983a48f9f 0x168a390c9270e41 0x1dd23e9c7d3124e))) (q (q (w 0x5fc06f47758f1e 0x249e36d87de8faf 0x2ba2199c6a90666 0x1c9a587c7910e8a) (w 0xb543ef87278e8e 0x2c4e1798b118d52 0xb6258ac01f09c9 0xf3c2724b178e4e)) (q (w 0x740e64b19962a 0x73258dc2e3039b 0xb8a0e6c2e30346 0x7042eb4b1d8616) (w 0x198c14b8648963f 0x1d363a683a49643 0x17542eb80210799 0x2c961e485de9647)))) (q (q (q (w 0x24e62ea89390bbd 0x192a593c1e50bfd 0x14b2594c663052e 0x273c2d14b2b8222) (w 0x1d441d24b2d89b6 0x2cbe2cb86a88ea3 0x191c32782c30cdd 0x2cce10889509663)) (q (w 0x1aa259ac7c30cf5 0x29fc1d247d38fa6 0x1dfe3c7877e94ff 0x1aa259bc1330a81) (w 0x2cc2694927924e 0x2c3e58785a489a7 0x169a493c927065d 0x24ae2a48b2f1256))) (q (q (w 0x2b763548add0a55 0x215a597c36b0681 0xf142724857876a 0x2cee17f89b29673) (w 0x6259ec2ed0725 0xe2442e401983c6 0x29062668a4090bb 0x2b2a575c59715d5)) (q (w 0x163436e4acb8712 0x2c362c58b0c8dbb 0x245a596c58d1659 0x162c57b49178b22) (w 0x24ae2c8892a95ef 0x2367c6cf0001 0x1b1400046d18da2 0x1b2636480008d8b)))))) (q (q (q (q (q (w 0x67a000c6cb0001 0x1c140cf46cb8e02 0x67e384819e8e03 0x1aa21d2c74b0749) (w 0x1f6c35447058fbe 0x1bbe3e886ee8d53 0x1ba2373c7c50dcd 0x1e3c37846e98f1e)) (q (w 0x1bce3a386f28de3 0x1c32384c7c90f25 0x1f2c362470d8f92 0xe963e583a48d8b) (w 0x1c02364c7bf0d91 0x1efc3a647018f7e 0x63d380008e8f 0x1daa3a5c7850ead))) (q (q (w 0x1e14367474d8f0a 0x1d463c287508d9f 0x1c4a376c7390dd9 0x1ce439647138e72) (w 0x1b4639c86d08e5b 0x2c1a39cc00313f5 0x13ac3a847578b36 0xb340d3476b89e6)) (q (w 0x1e3e16e897e8f0b 0x188434c838b0cf9 0x248c50a89d10f82 0xe3a3c9c6a91612) (w 0xf6438847a7869e 0x179c2f487108f7f 0x17a602182048bcf 0x1f1600380a7147d)))) (q (q (q (w 0x1c7a3e4c9230e75 0x96c0cf471f8d9e 0x1f46200843e8f97 0x193a3edc4c11589) (w 0xd023efc6490986 0xd7c36949fb8232 0x2c1e08b8170958b 0x2cfe1a886d70721)) (q (w 0x12925a0ca150c45 0x2a42524b438146 0x2d1e3e48392968b 0x243e1c9890f0d01) (w 0x192a5a4c6d10ed9 0x6a42ee4b4b88fe 0xa045584b4d8bc2 0x2d3e06b80089563))) (q (q (w 0x11fc29e4b51819e 0x2d5626c810116a7 0x59a5abc41f0a71 0x2b825acc95b0dfa) (w 0x1d141c7448d891a 0x2d6e3e6869a95c3 0x1a6a5aec7c9071d 0x265c34d4b5f8c6a)) (q (w 0x182c3a887a2932f 0x17ba5b0c2130f47 0x136a363c6c70f36 0x314004479b92c2) (w 0x2d8e1bc81a692c3 0x2d9630386050e21 0x2d9e36887590771 0x1b5e1c986d70c49))))) (q (q (q (q (w 0x175a53fca7f0921 0x1f4a5b4c5e10352 0x7742f747d38896 0x15ec2be83ac96d7) (w 0x9dc13981a696db 0x139405184a884e7 0x182e3d0860a84ef 0x1e861e085f30ba9)) (q (w 0x19725b7c35f033d 0x191a5b8c681056e 0x19ea332c665092e 0x10542194b7196e2) (w 0x2dac33f4b73882e 0x28c0044b6b8cf6 0x1d1c3c1855c96eb 0x18e404a848e8abb))) (q (q (w 0xdc1ff448f8c76 0x2cca01bc4370866 0x178c30f8625083a 0x18e6369879e87ff) (w 0x16923a3c3c109c9 0x2cce34d8783931a 0xe3c5bbc9910b49 0x177c1f285d696f3)) (q (w 0xdb61b6834296f7 0x7325bec5bd15a9 0xd020e6c66f12fa 0xafc1534b7f824a) (w 0x59a5c0c3470686 0x1cec1c947238e46 0x2e1609083429707 0x2e1e06380bd0011)))) (q (q (q (w 0x2e2629f80a7094d 0x240a5c5c3af0ba9 0xed426b4b8d86a2 0x2e4633b869a971f) (w 0xe323e2c0a90f89 0x195c5b282fd04b6 0xe3634e869b0cb2 0x187a5c9c9e10011)) (q (w 0xf0413b4b958c0a 0x102c29f4b978752 0x129c00380a71733 0xa7c1714b9b95ca) (w 0x3fc04b80b6973b 0x2de1ba81a6812f 0x2e7e2b685690759 0x1d6e01b875b0e0d))) (q (q (w 0x137236cc6d912b5 0x14241d64ba18916 0x17dc2ea4ba38a22 0x17541f18b22974b) (w 0x147428c83ac974f 0x131c21288f29753 0x2e265c4853891e7 0x14f25d5c351071d)) (q (w 0xd441c8411f823e 0x2ebe30d869c975b 0x1ac03786d10eb9 0xed45d08437006e) (w 0x2ece2f085d49763 0x18925dac313034d 0x12142464b3f967e 0x1f742438b8e891b)))))))) (q (q (q (q (q (q (q (w 0x2e3e513869a8fbb 0xeb25dbc4a30c9d 0xa7c1a04bb9884a 0x198c14d864a9777) (w 0x191c5a28648977b 0x2efe0ba8170968b 0x17525e0c1eb0bfd 0x10045c44bc3878a)) (q (w 0x2f1e1e38440978b 0x2f125e4c4f109b1 0x2841a04bc58756 0x2f36172868a9797) (w 0xd025e7c0bf0011 0x7c1e84bd18596 0x2f565cf853e97a7 0x16925ebc6530d35))) (q (q (w 0xe943aa47c38f86 0x95c12d86d28eab 0x2f6e26f868a97b3 0x2f763a887bb0cb5) (w 0x177254ac4211529 0x12dc5ee4bdf8bc2 0x2f8e330864697c3 0x117452e4be5892e)) (q (w 0x118e2318a9694bb 0x5c254bc3c50881 0x2fa62218be7808a 0xd1a5f5c2bf0549) (w 0x10845504bed8546 0xa3e38e828e9543 0x16a238ec7510f75 0xebc51947bb89de)))) (q (q (q (w 0x2fc624d853c97df 0x47a5f9c1c91649 0xf242ee4bf58946 0x17541f7893897ef) (w 0x2cd659a85a897f3 0x1b4a5d2c3bd1749 0x18741c94bfb85ee 0x243439d85a90d02)) (q (w 0x256c3ec8923131e 0x1e363c6862497fb 0x69a5ffc3bf0881 0x121c26c4c0186f6) (w 0x30162f186249807 0xd02603c6531365 0x1dc426e4c0992ea 0xeec27247718a52))) (q (q (w 0xcc2606c49d1817 0x195c5b24c0f8db6 0x108c02d4c118cb2 0x305610a82049827) (w 0x19f260bc1070a55 0x745ba4c1993a6 0x9140e385bc9837 0x208c2ab8874983b)) (q (w 0x21d41bb8822983f 0x2aa610c5490a96 0x39c25c82b5011e 0x50429581d7041e) (w 0x1dec1c783910286 0x1e443c387450de6 0x12e4385408f869e 0x5040eb820f0836))))) (q (q (q (q (w 0x155c58740ab8286 0xd842ab8ac081cf 0x50e17f88728283 0x2c32107c0c3100d) (w 0x264c5d642b58a02 0x1404107441b8a92 0x83e2cf8873139a 0x12e6221845f0819)) (q (w 0x17b62f585ed16c9 0x1bce28082ff16f1 0x69a385c4f70e21 0x2c3e1b9899386de) (w 0x2de6084810d0da1 0x308e17b835b071d 0xe3c15bc2b70d35 0x9343654c2586b6))) (q (q (w 0x43c3674c278496 0x15cc1d64c298216 0xbd41c74c2b8aee 0x9340cf4c2d8696) (w 0xafc1a34c2f8496 0xd0a619c3431863 0x152c57b4c35824a 0x132425f8646986f)) (q (w 0x30ee13182429873 0x91a61ec4bf0949 0x2a4261fca6f039e 0x6f42eb4a91898e) (w 0x310e0bc81709883 0x28c4f34c458232 0x2d0e25f8b42988f 0x267e2d2899f0a51)))) (q (q (q (w 0x2dc2624c29b067d 0xdec5b1471d8e3a 0x312e151834096e3 0x20404281e90035) (w 0x243e2f1890e989b 0x198c3244c4f84a2 0xda44ee4c518536 0xd0c052833e93bb)) (q (w 0x574111805a98a7 0x165c0b4405b82b6 0xef41d64c55820a 0x274c28a881298af) (w 0x272c29e4c5985da 0x317660d84e498b7 0x177c2f081a914a9 0x1c6411a4a558baa))) (q (q (w 0x318615f838698bf 0xb841a34c63843a 0x319e4db839298cb 0x2ee2634c0a10011) (w 0x2ee62a0853f0982 0x30fc0e781a1040d 0xb0c1524c6b94ae 0x31aa636c64f0c8e)) (q (w 0x1102635cc3f0086 0x295a511c4431446 0x28d40b84c6f8086 0x31c624e864e946b) (w 0x127432382c30c9d 0xb0c152864e8587 0x8045c04c73893a 0x31de0e18a5698eb)))))) (q (q (q (q (q (w 0x150263cc3e11771 0x11c61f4c7b89c6 0x31f6220843f078a 0x72a63fc2ed18cd) (w 0x32062ea85df03ca 0x21aa641c39b00fd 0x11ac3fa4c5998b2 0x3216128824f119e)) (q (w 0xd0c1a38367054d 0x32261f785dc990f 0x10fa645c3c50bbd 0x5c263cc44318f2) (w 0xf041d64c8d825a 0x32461e28c80991f 0x296c50f80cd1469 0x5bc5044a1f9412))) (q (q (w 0x1d541db4a1f943e 0x1d56212847c876f 0x8ca51ac7b50c79 0xa241694c938e32) (w 0x2cf61288b3c992b 0x177238ac7150465 0x27ac4ef4c97878a 0x282450f80cd01a6)) (q (w 0x225a4efca2d14b6 0x194c33e4a09871e 0x28b62ba83ac943f 0x22da52dc24f1759) (w 0x177a4efc58d13be 0x130429f4c99803e 0x37a64dcb37094e 0x233264ec003000e)))) (q (q (q (w 0x34463449df93be 0x13042534c9f85c6 0x328e2038c789943 0x192a652c1b11195) (w 0xefc53b4ca78146 0x277c2d9844094ef 0x32ae20684429953 0x16fa656c4210819)) (q (w 0xf941e84caf8c66 0x32ce32889b29963 0x243e17f84f5121d 0x32d603380710fc9) (w 0x32d442180630fdd 0x32de1da8436996b 0x1bfa65cc44f0c49 0x32944354cbb80e2))) (q (q (w 0x32f61b0882e994b 0x21e442181031051 0x213c0818834997f 0x40c4174cc1910a) (w 0x33162ab85a49987 0x331e1f483eb0d15 0x332644680711081 0x69a665c12f068d)) (q (w 0x26241a14ccd83f6 0x33460fd8242999f 0x13042544cd3834e 0x1f7c4be4cd58a66) (w 0x1f0c33f4cd78c92 0x33665bd83cc8f87 0x336e44a83b5111d 0x8fa66ec2c5067d))))) (q (q (q (q (w 0x91a66fc1e703c2 0xdd45104c6f98de 0x338626084a49443 0x338e0fd8a6d0685) (w 0x69a672c5bf0bb5 0xaf466e4ce7863a 0x113422c88a899bb 0x15242a5883a99d3)) (q (w 0xc4618881a699d7 0x200a676c1fb10b5 0x2042677c8390a02 0x30da678c8c70a02) (w 0x152c4124c37820e 0x5840cd4cf390fe 0x33de097834299eb 0x33e651b82a70681))) (q (q (w 0x33ac41685571191 0x22ae54088aa99f7 0x238a540c5e711bd 0x194c3fe4cfd8ca6) (w 0x30e459847fd9002 0x3406102833c99ff 0x79c681c215034d 0x1dce3b98c029a0b)) (q (w 0x1fc043842700b9 0x341e1b8833e884f 0x2f3a684c9d902e1 0x4640b84d0b93aa) (w 0x2d2e3288b4a9a1b 0x161a687c007188d 0x285a2c3c3a70752 0x2c5406c4a1799f6)))) (q (q (q (w 0x344e0e382449a23 0x8f268ac1bb0489 0xeb20ddc2670376 0x912236c46d08de) (w 0x98c0d3446f803a 0x1efa68cc2691a2f 0x8340eb82b3082e 0x188434c86970c3e)) (q (w 0x11e41d3847a8f7f 0x11d61d5847488f3 0x91223dc44b0b4d 0x188268dc1e703c2) (w 0x347e1288d1d8bc6 0x4d2690c3771869 0x49429e4d23808a 0x349e1f786009a4b))) (q (q (w 0x175a694c549108d 0x17d43184d2b8bf2 0x34be234843e9a5b 0x20c0c6803f00b9) (w 0x34c61d383e7010e 0xe061c081a50705 0x1dc21c1c2ed168d 0x13d44044771890e)) (q (w 0x13d44034d339112 0x3440044d3590e6 0x13bc27a88129a6f 0x207427888d29a73) (w 0x14044074d3b9a72 0x18b41214d3d9166 0x22ea69fc3eb0bfe 0x227a6a0cd3b1a7a))))))) (q (q (q (q (q (q (w 0x226a1c80d09e2 0xf9458c4d45819e 0x13c440b4d4789ca 0x352e45b88cd1a93) (w 0xaa617180a10551 0x1af442885011091 0x353642088050d6e 0x21126a7c39f0485)) (q (w 0x11c465a4d518192 0x794122447188ce 0x103447a4d5383d6 0x6f40d34d55874e) (w 0x8046344d578b7a 0x285a6acc3410686 0xba6adc5430a7a 0x24ec48e4d5d87ce))) (q (q (w 0x21c422588649277 0x3586020805c9abf 0x3fa6b1c017005d 0x14345484d658162) (w 0x2d0e26f8b429523 0x304a66ac0a719a9 0x34e469e4c138082 0x2aae2d68aaa9a73)) (q (w 0x1362595c5971655 0x164c6014d3d8b36 0x25a62cb89689807 0x5aa5d0c59b1741) (w 0xe2462c4d678b36 0x35a62c8895a98b3 0x31f23eec5950fb9 0x4a46874c7d8006)))) (q (q (q (w 0x106e2c5841a9a1f 0x3825d8c59d1761 0x2f2206ec0dd000a 0x163c23d40e18b1a) (w 0x2f260038c7488f7 0x1dc23e9c58f0fa5 0x41c04747718b26 0x31d61a78902811f)) (q (w 0x1ca10dc21b0c25 0x10326b5c6c90dbe 0x19226b6c0450a6a 0x2e3a6b7c7df0cde) (w 0x150c29e4d7186c2 0x35d610987109ae7 0x20026bbcd53034d 0x20a26bcc8af089a))) (q (q (w 0xb326bdc7e3089a 0xed446f43818702 0xc245da4d7d915e 0x288c6aa83d0976b) (w 0x360602386c29aff 0x18026c1c0430485 0x23c26c2c5d716f6 0x226c3c8df0bc6)) (q (w 0x9140e180cb1526 0x362e1da88a69b13 0x2231cc6390be1 0x228a6c6cc9f0386) (w 0x16fa6c7c7f5089e 0x178c4774d91852e 0x178c47248ef91b6 0x36563128d9391ae))))) (q (q (q (q (w 0x224a66cccd90bbd 0x19142a04d978d6a 0x300c4594d998b7e 0x36764688d9b917e) (w 0x4da6cfc5491139 0xfcc0184da1813e 0x36960dc82449b47 0x4740044da7834e)) (q (w 0x1c04f8d009b53 0x284c2f483409a03 0x2012509c367034a 0xa7c66b4d519aa2) (w 0x35bc0e085bc9b57 0x36be14f8b9d1b5b 0x69a6d8c5771539 0x130c3364db38526))) (q (q (w 0x23b432988e89b6b 0x1cde4c087369b6f 0x36e626284c30599 0x4da6ddc65310e5) (w 0x36f66298343008a 0x19f2433cd3510cd 0x12743234d358bc6 0x370624e8b149b7f)) (q (w 0x90a6e1c1250a7d 0xdcc6d94dc584de 0xcf26e3c3470686 0x36ca6e4c36f0526) (w 0xcfa6e5c27104ea 0x745ce4dcd853e 0x37465ec87529b9f 0x374e2de83cb0bb9)))) (q (q (q (w 0x36f22ecc3af0bb1 0xa4c33645358a6a 0x4846e4466d853e 0x3726536833e9b7b) (w 0xcfa05bc371016d 0x94c3f24dd5853a 0x37660e282e29baf 0x2f5a6edc47f1ae5)) (q (w 0x2d2c34d47cf8f9e 0x1dfc3e68b4b8a56 0x2d6a6eec95b1246 0x13cc33d4b5b9246) (w 0xb52279cb650bda 0x337c0d34ddf8512 0xdc41a04cdf99ba 0x2f465e887ae86e3))) (q (q (w 0x2a2a6f0c6b913bd 0x10ea6f1c043008e 0x314a6f2c4e50a62 0x6c44324c5383f6) (w 0xa541714de7914a 0x37a6081882c852b 0x37a24b4c16912d2 0xa244414de98222)) (q (w 0x37b62a588329bd7 0x20826f7c50111c9 0x20926f8c1070222 0x14042d14df3820a) (w 0x37de64987049beb 0x37e643981b111b9 0x37ee1f283ef134d 0x37f61f083e9134d)))))) (q (q (q (q (q (w 0x28400484071a8d 0x37044d3864b0b9a 0xeb454a84cd0fb6 0x14f45688a8b1bf6) (w 0x1c44904d47893a 0x93c1c84dfb88f6 0x171c3288ab09bff 0x1b543cb867d12f2)) (q (w 0x1a143d74ab1921a 0x9441c84e019b56 0x3816176838e9c07 0x329a703c2a1194d) (w 0x31c0044ca798d2 0xc6418480d89c13 0x2842705c0070006 0x15c2bf4a1180e2))) (q (q (w 0x3672706c15d02b2 0xed446b4e0f8eea 0x1f9c44c4e11886e 0x6c446b47e79506) (w 0x384e11b886f1507 0x21404081e904f1 0x2d1e1778b469c2b 0x385e1b481ff1b99)) (q (w 0x192a673c31919cd 0x69454f4e19853e 0x8941108084953f 0x8962a1815e8443) (w 0x211270dca6f10b5 0x84434c484580c6 0x387e2a787509c3b 0x2b12710c2ff071d)))) (q (q (q (w 0x11445ca4ac586b6 0x2ede1518bb6972b 0x69a711c04315ad 0x1d4a712c26104ce) (w 0x2c0a713c5530a9e 0x154c70f4b0389fa 0x38a631982a89c3f 0x912592c1c71649)) (q (w 0x77431c4e2b838a 0x38be09980089c5b 0x8cc11a8011036d 0x31062fa8c40836f) (w 0x38c608e82990681 0x7146c281eb1c55 0x354c6c24e339306 0xba43694e358bae))) (q (q (w 0x4645df4e3785e2 0x37261008dc89c73 0x1a4633e86910c41 0x6de365870d036d) (w 0x2542386c4a314d5 0x15242d34951883a 0x38f63688e269c77 0x38fe27b84fd16c9)) (q (w 0x22720c1c30489 0x101c60d4e43960e 0x391e203843e9c8b 0x1b02724c2110f45) (w 0x6f46954e4b821a 0x182e380860a9a57 0x2d72380cc0f0e09 0x97465c4c0f8b22))))) (q (q (q (q (w 0x193c3ef84a49c9b 0x394622686d89c9f 0x2d2a729c82b0aae 0x1f425a5c9d113e6) (w 0x6a411e4e5588b6 0x38ee22c8e3a9caf 0x22cc22c85570db1 0x152439148b393be)) (q (w 0x38a72cc5910222 0x11446e84e5b815e 0x305e2a58c169ba3 0x10fa72ec2090dc5) (w 0x1b623aac8f50eaa 0x4247254e5f8a96 0x171a730c6cb1c97 0x6ac1414e638b76))) (q (q (w 0x6ae0fa81f7035e 0x1b3a0d7c4fd0b45 0x17c20fac06d00d2 0x84c311862107b6) (w 0x257411a41f7841a 0x15240888b4a92bb 0x1412732c1111372 0x221d2c3a50ef2)) (q (w 0x150c56d45058176 0x7b60f68b1e8ef3 0x19f434084b70cb9 0xafc16282e28cbb) (w 0x2c7e1288b8c858b 0x20ea733c1b90551 0x224241bc8370ca6 0x208a734c89d161a)))) (q (q (q (w 0x13bc4724e6b85de 0x1c7e38f82909cdb 0x39be4788549118d 0x2982738cd6f11c5) (w 0x121c31e4e73849e 0x39d649085a88c7b 0x2e1273bcc29033d 0x11344564b858402)) (q (w 0x39e62d285a709de 0xe1a73dc2ef10dd 0x39f61a08347042e 0x1bae36486eb0225) (w 0x30bc3a884190d39 0xa7c4714e7f85ce 0x3a0e6bb885a9d03 0x124c08986ed0ed9))) (q (q (w 0x91442d41138126 0x9240d4822f0ddb 0x1c7e048871e8edb 0xe4a742c23f10b5) (w 0x2bf45694e8784b2 0xd9639b836495fb 0x216a39bc45911d9 0x152434d4e89941e)) (q (w 0x3a3603189849d17 0x1202747c3611051 0x262442d44818822 0x3a4e671885a9d23) (w 0x34f274ac071114d 0xd844194e978ede 0x216c66486fe9d33 0x93c7464e9b9082))))))))) (q (q (q (q (q (q (q (q (w 0x169427787fe9d1b 0x35ec3dd4e799cf2 0x35e43dd4e9d9072 0x39e474e855711e2) (w 0x33a667487f88f77 0x39e6419855711cd 0x2b3a74ec9d710b5 0x13bc4754acf820a)) (q (w 0x3a7e2d385a508b2 0x1772750c6fd1acd 0x1b46144ea38bf2 0x3a9e266866c9d4b) (w 0x1524754c44d1141 0x2d6a755c5a50b52 0x9841214b5b8a92 0x50c4034ead83f6))) (q (q (w 0x2a14405414394b2 0x27e442d4a8594b2 0x3ac6038816a9d5f 0x240a759c2671b49) (w 0x15443884eb584a2 0x1eb60d887ac9d6f 0x1362567c54b159d 0x2b6c5ac87750a4a)) (q (w 0x112c4534eb992b6 0x93c0338a4a9d77 0x1ffc17787e89d7b 0xe441c7824f1d7f) (w 0x223403387ec9d83 0x112c3c6847a9d87 0x20042a487f28f1b 0x34a669488529d8b)))) (q (q (q (w 0x3b1e41a836111d9 0x2312764c1691099 0x255a765c835020a 0x1d4a766c47b1322) (w 0x239a2a8c5550aa2 0x4445ac455586a2 0x3b4603187f89d9f 0x249a769cd790db1)) (q (w 0x7041544ed58502 0xbf41a6819e9daf 0xe3a76cc75105ee 0x31525fdc55117f6) (w 0x10645b04edb8dfa 0xee25b0c6970d36 0xdc40d34edd87ae 0x3b8608288329dbf))) (q (q (w 0x1b644f984130a59 0x3b7a771c5471612 0x255c7634edf9b66 0x9446494ee5871e) (w 0x3b9e5628e269927 0x3fa774c05702b5 0x3b3c4634eeb9752 0x3bbe3848e629ddb)) (q (w 0x249a778c251168d 0x11240d74ef38512 0x14b4246852a835f 0x14b612888e0891b) (w 0x3bd617784ef0d01 0x238277bc29b0681 0x3bee4538ef98896 0x20e24c9c9931051))))) (q (q (q (q (w 0xbbc4564e6b9cd6 0x15244614efd90ca 0x56a780c8e71dff 0x212781c37f0446) (w 0x2ecc57f4f05888a 0x261c4134aff875e 0x2ece2a58826930f 0x394e3f88e531179)) (q (w 0x25a2783c6ad11c1 0x21f4450884700e2 0x238412987f892d3 0x375e6eb884e9e13) (w 0x25a2785c2cb0c91 0x39b445b4c5598aa 0x21e4038883e9e1b 0x3c4606488b69e1f))) (q (q (w 0x3c4e45482530fdd 0x7c262acc551049 0x13c475c41f18352 0x3c5603186fe9d73) (w 0x2bb278bc459125d 0x2362576ceb10896 0x2bb44704f19876a 0x203428088ac9e37)) (q (w 0x3c7e28088889e3b 0x11343ff85010fc1 0x3c862d285a71e3a 0x23c2791c0630fd5) (w 0x3152792c81f0a02 0x202262ac83f1e1e 0x155c41c4f1f9e3e 0x20a42ab88ae9e4f)))) (q (q (q (w 0x16942a48d789e53 0x155c41a4f2b8b52 0x15247924f2d91da 0x13c445e4f2f9e42) (w 0x3c9c4784f31903e 0x3cae7978f2a9e4f 0x169c78e844b120d 0x2052797c59f0b4a)) (q (w 0x133c05a4f3389e2 0x2baa79ac15902be 0x38f2566c549159a 0x1154034806d0212) (w 0x38f645486ff16b2 0x3cde42188790d76 0x112c35d8cbb109d 0x3cde49685a91e6e))) (q (q (w 0x3ce60c682710741 0x1f645ac89bf16a9 0x1f644df879a9e77 0x253c5aa8ad29e7b) (w 0x16a43c3876f0f22 0x3cfe2228f3c96ab 0x213479b854316aa 0x1adc4724b5595b6)) (q (w 0x2bb435d88ec9e6f 0x3cfc4974aed915e 0x2d565aa88e69e7f 0x2b3643c8acd1141) (w 0x39d27a0cb551dfd 0x239a73accb519d2 0x32fc5ac4f438d62 0x3d044644f459976)))))) (q (q (q (q (q (w 0x3cea75cceb915b6 0x3ae279dcadb0a86 0x3cea5aac4f116aa 0x12ec38e4eb989e2) (w 0x2d563588b548e3b 0x1aec2788f1b114d 0x242228a1a9e37 0xd040808131122e)) (q (w 0x16f40d383691c2e 0x13c478d8a131ade 0x8a45aa86b7053e 0x2c3465d88a09e37) (w 0x3c6c79f84f115da 0x3c043b94aed89e2 0x3c6e75c88c311c6 0x2bb635884f115da))) (q (q (w 0x68c6d7c6b71b5d 0x3c6c5aa8aed0616 0x3cba576c6b109e2 0x4042a18167123e) (w 0x16225aac5410a72 0x139c73a818d098e 0x39d429080810b3e 0x139c2648ae507e2)) (q (w 0x2d544d384050082 0x193c32585d30012 0x35c2cf80cf05c6 0x1c465f43f1893a) (w 0x253c263c16b02ce 0x3cbc1e08791173e 0x351c2a182e10bba 0x2d54202804515ca)))) (q (q (q (w 0xa8424e80d70012 0x2c621f8c6b707e2 0x14864be83a90992 0x25f41d584cd15c9) (w 0x2b1c0228b549e37 0x2d5659880d718d2 0x12741f885bd1636 0x8a435d88b70d6e)) (q (w 0x24ba79dcaed01ca 0x22e46a08f418896 0x192a7a3c59f113e 0x127478d8f4985ba) (w 0x3cec18786bb1e8e 0x22da78dcaed01ca 0x2d543274f3b95da 0x127435b83f10b7a))) (q (q (w 0x3c6c18586bb1e76 0x25ac00443f181ca 0x2d5606b83c5019e 0x370431b8c6918e1) (w 0x16f45988c390fb6 0x22dc24e86b716aa 0x25a21f8caed07e2 0x1e444a78c5515d6)) (q (w 0x25a62cf8a171e5e 0x1e1c2d48f2b19e1 0x32d467481690dea 0x5840b18101031a) (w 0x3c9472c8cf096ab 0x33c47554c559e3e 0x3c847958ec51192 0x1e1c58288e49d57))))) (q (q (q (q (w 0x3c6e2cf8a170dea 0x3c4a795c4210091 0x6340424f13886e 0x24847554f3b84e2) (w 0x3c745664f47996a 0x2dc41d04acd915e 0x2b3450882491e97 0xb8c0d48f47031a)) (q (w 0x33a478982369e9b 0x1d7c1d78f3b196a 0x1e443c389390e32 0x15fc2128f2f074e) (w 0x240288b550a86 0x36141bd81a90392 0xa5c32281a7016a 0x125c250859f1e9a))) (q (q (w 0x1adc4b48aed116e 0x1d7e07283f10d76 0x177402a89370109 0x69c16f84e31e8e) (w 0x1d7c182839d0736 0xfc445b80e512d2 0x1d7e35b86bb15da 0x3ce25aacf4d12d1)) (q (w 0x25a47a38f1386f6 0x3ce60d386b70d76 0x1adc35d8b55052e 0x11cc0438f4696ab) (w 0x25f41d483ab0062 0xb7406b859f0c96 0x1d7c5aa839d0736 0x2bb41f888b701ca)))) (q (q (q (w 0x3ce23afc6b70d76 0x8a458d829701ca 0x335a4bec75f07e2 0x3947a34b558b7a) (w 0x109411082269e73 0x58c09e80430afe 0x2d479c80551c1a 0x128424b8969034e)) (q (w 0xfc445b80e50b3e 0xc1435b86bb15da 0x25f41ca839b073a 0x1542908f4880ab) (w 0x22dc35b875f12fa 0x138c2ef405595da 0x3c142d442218c8a 0x3994442439589ce))) (q (q (w 0x10dc22588ed118a 0x8841ca84e5075e 0xd2439887610f0e 0xe8437b86fb0dea) (w 0x12c038818d02d6 0x2b344b48c6904ea 0x2c7435d86b71e8e 0xe5618581c101ae)) (q (w 0xe760d185bd1add 0xcbc44585491331 0x132c58c45218202 0x56c05a83a9092e) (w 0x12c1d083490a42 0x3cbc4b48543031a 0x1e1c1ce82810d76 0x5ac37b86f50e62))))))) (q (q (q (q (q (q (w 0x2b34004827500e2 0x68c06b80cf1e8e 0x15435b83950616 0xfc457680e5116e) (w 0x3b1477f873680ab 0x5aa1cac5a90b4a 0xe543c8894f1da2 0x222c08888c8873b)) (q (w 0xe766f7839c8997 0x148678f8aef19dd 0x1bee50b8f1b15b6 0x220c4618e5911cd) (w 0x110239bc441088a 0xf142ee875f926e 0x241c71d87fe92d3 0x167c792850119e2))) (q (q (w 0xfc41ce497d81ca 0x2ce2566c6b70d76 0xeb424b864b0992 0x2a34220841f08ca) (w 0x349c59c4def878a 0x37bc17082210bba 0xe6403f4221878a 0x183c0188271044e)) (q (w 0x11c0208465034e 0x1aec2218441083e 0x20c22286d89a4f 0x9c4789804d142e) (w 0x24693801b034e 0x2b341108b1b052e 0x35c06786bb0d6e 0x22dc072859f0452)))) (q (q (q (w 0x88657683f100aa 0x1bea566c4250afd 0xe5237dc0e50b3e 0x25a42de439592fa) (w 0x1aec16e82df19ae 0x2bb411088b7061e 0x4443f5422180aa 0x5ac0b380630fe6)) (q (w 0x68c6d68b1c861f 0x1cde1e2873692d3 0x139408084390091 0x315424b8c39122e) (w 0x1fc222845f0052 0x1bec0c6804b010a 0xe7413a87370b7a 0x39406b80cf0012))) (q (q (w 0x2bb445b805507e2 0x8a435d81a10406 0x2d42014c2210d6e 0x284c45b81a71c2e) (w 0xc2c6d74055853e 0xa414f8a1300aa 0x14ea014caed0452 0x2b6447440558246)) (q (w 0x112c794422191da 0x20c21cec5a50b52 0x22a21f8c837123a 0x38f445746fb9976) (w 0x16a437d844b10f2 0x269239bc92d0b4a 0x24dc59c8b971c8a 0xf145e18bf91272))))) (q (q (q (q (w 0x15c20648379b0a 0xe540c680810096 0x138c00d8d5b0a7a 0x4044c78441087e) (w 0x2d644ad84450a86 0x140439b892f15b6 0x1aec072859f11ca 0x24de35b8aed116e)) (q (w 0x31324bec1a31dad 0x356c0208395031a 0x10fc27180090a7a 0x33c0b381010882) (w 0x263c2a180e50b3e 0x256c56d84450dfa 0x22dc35b8737125e 0x68c57682a9037e))) (q (q (w 0xa449b830b0d76 0x1cde2808f36872b 0xa4c5094395872a 0x69c1b48b92926f) (w 0x16fc49b8d8505c2 0x33c06b8229126f 0x88611088ea963b 0x1aec35b8b1d116d)) (q (w 0x2c765768029072a 0x24c43fd87fd1239 0x27a41a149318ffe 0xda406b8b590202) (w 0x2c6c14e8db313d3 0x69c06789e89727 0x2c7445b8b93060a 0x27a61ca8aed0452)))) (q (q (q (w 0x2c761b5818d0741 0x2c7437d892d0739 0x322a37dce7504ea 0x70437d8b938b7e) (w 0xc2c37d4c398616 0x31361ca89e90d76 0x138c13a8b1d1ab5 0x40403184411262)) (q (w 0x2d6437f84450f82 0x167c4978adb1246 0x1adc61c8c4d0616 0x2bb44f486bb116e) (w 0xa639b83950052 0x20a21cac9231455 0xe524f4c8a10a96 0x33cc43e4a2b8bc6))) (q (q (w 0x2134358802895db 0x114422a871c8053 0x24bc56d893b0f82 0x205a38ec5e31246) (w 0x138455f4b1d8052 0x6247a54c39803e 0x335e78a87f8989b 0xde4025877902c5)) (q (w 0x69c0c880090162 0x22dc79f8f448ef3 0x31405d87790192 0x24ba3bcccd7163a) (w 0x2ec004804d1e0a 0x6443bc8271018a 0x2382026cb1d19ae 0x3cfc73a47798d76)))))) (q (q (q (q (q (w 0x224222892e99e7 0xe82693c1890096 0x9d46938191070a 0x6840d18cf3004a) (w 0x13435d80c9116e 0x2c7405d80c50012 0xe1673c8ada809b 0x3c42679c4ef116d)) (q (w 0x2c744728d2789de 0x1892026c6b7009a 0x36b62f1845904a6 0x205a026c04d1099) (w 0x1ac4014804d061a 0x2bbc575882c8053 0x36be70b81a6809b 0x1e1c1ce8f2d15b5))) (q (q (w 0x36a41a04def9246 0x284c6d780089c1b 0x175a4b4c29f12d2 0x24da509c1c103d6) (w 0x8a433880bb12d2 0x3cdc58e86bb018a 0x3cfc37d49378052 0x24dc06488b709de)) (q (w 0xc3479b80290d76 0x394c44f46fb963a 0x24de49187870f76 0x24bc49884591e59) (w 0x25a649187c115b6 0x22e441588b31179 0x167c4b484ef0fe2 0x6241d048b38ce2)))) (q (q (q (w 0xda41d0496986d6 0x2c6c14981a71b96 0x21a1b4c191061a 0x94693892f088a) (w 0x335c0c8836904ea 0x1bec1148029163a 0xa642686b11e6e 0x167c50b8d4115b5)) (q (w 0x35e42ab8d7a86d3 0x206427888b88df7 0x1f8c22c88349637 0x11142208ce8963b) (w 0x24bc5858b1c99af 0x200478b88ec963b 0x13c44154d27963a 0x35046934daf9006))) (q (q (w 0x3447214d278b3e 0x372e01480cb02ee 0xa46e580d51a4d 0x293a693c6b70d76) (w 0x385e0c08dcb960e 0x327e00481c9193d 0x2464680d506d1 0x3440658e170d6e)) (q (w 0x3040148d270302 0x5dc58340298052 0x2141f6803086d3 0x10846b64d2780fe) (w 0x368e0f78da29adb 0x38c23f3c2290fcd 0x9844e44e1786de 0x16662cc8cb69c63))))) (q (q (q (q (w 0x2bba60bc58b182d 0x5d45834cb78b22 0x34060508d009c7b 0x2f42508c59d1421) (w 0x163c5814bd18526 0x329e0028ca69607 0x34c271dc58b1c75 0x166c57343e187c2)) (q (w 0x270e2cd89c29a63 0x38422c8c5910e45 0x163c6fd45938b26 0x6760ce81f68e47) (w 0x32ea0fbc58b159d 0x163474f4acf8b3a 0x1dce2c587729977 0x1eea29ac5350685))) (q (q (w 0x162c732458d8b1a 0x37ee0bb8af88f77 0x6ba708c18512c5 0x162c5ad41af8b1e) (w 0x12362ca848c8b17 0x24c223ac3a908e9 0xeac5cc458f88b2 0x16564f384a70982)) (q (w 0x1894498c4590ff1 0x2e66097817096b7 0xa2721ce3d0011 0x1a62014c8cd0d62) (w 0x27442ac867b0bda 0x2c243e782f9121a 0x194c1ab8ad90fb2 0x391632988e685f3)))) (q (q (q (w 0x1f82729c4f5102d 0x348a732c7ff09ea 0x193c29e85390542 0x34ce699887a9ceb) (w 0x39e61ca8ad91b0d 0x234446a8a170f9d 0xdac61a4e9f91a6 0x3b4635e88cc986b)) (q (w 0x136c60183b51181 0x394e72988b69daf 0x361277fc26510b5 0x13bc43f4d85838a) (w 0x62469c487b90f6 0x24de6748937125e 0x23ba000c001051d 0x216a147c3951cf2))) (q (q (w 0xbe440948ef9b0a 0x214a17ccb0b11a2 0x1bf41f882f915de 0xbe6491895b0f82) (w 0xfc64278aef1069 0x882468ce2b10b5 0x2bbc4254221851e 0x2212147c8811062)) (q (w 0x2bbc42843f187e2 0x209273cc8891072 0x3c56445887f1616 0x22f278bc4ef1199) (w 0x2d6a78dc8d509de 0x33f433e4b5b8bc6 0x171c00a83b69e5b 0xafc17082a8876f)))))))) (q (q (q (q (q (q (q (w 0x2bbc1bd88328553 0x20ca79cc883034e 0x220c79c8aef06f2 0xb8c06a81b9109a) (w 0xaa6382894f0552 0x399a79cccef105d 0x2d943df4e678346 0x322c0f288368f7f)) (q (w 0x40c19741e59786 0x216a1abc357106f 0x14ac46140298052 0x1d1c1d64f3b93e6) (w 0x39d43ed8b308e8f 0x3b844614e75893a 0x399e1858e669e8b 0x11146748f3d0fe1))) (q (q (w 0x256c4c7892f0b0a 0x20e465b88509e7b 0x114c3884f479112 0x22e427788ce88a7) (w 0x112c36e4f4991d6 0x3d3643d88889e97 0x205a7a7c54b118d 0x3d4e2808f518192)) (q (w 0xa27aac1a914ad 0x278452f40298d7a 0x26246a74f578682 0x334a4c4c39f1c82) (w 0xc16185839b060a 0x36cc171823b067d 0x3d5a185c25f04ca 0xe847208989053a)))) (q (q (q (w 0x36944ee430b8616 0xa4182830b072e 0x23945ad88d6860b 0x1aec3548a1511c2) (w 0xc2e014826b0492 0x23fc48389010b8d 0x171e3ec892f0f2e 0x13bc497858f11c1)) (q (w 0x3c9a480c7d9121a 0x32ec4c4cd410312 0x240447587ff0b0a 0x1aec45b895b131e) (w 0x24ba480c6b10d7a 0x3d4c3ec890d0b1e 0x1ac448086bb11c2 0x163e472830b0742))) (q (q (w 0xbe66a082f91e29 0x39e2480c9890db1 0x1e444a783f105f2 0x28c04f8d5b0b4a) (w 0x33ea17ccd4101b6 0x14842d2839d18f2 0x256c66086fd131e 0x90c021804716b2)) (q (w 0x213417c80cf0012 0x163c0c681810322 0xc1435e86bb0d62 0xc2c1d080291c82) (w 0xe764e481a685f3 0x1ffc22c8901125d 0x6e41ce458f91d6 0x39041508009048a))))) (q (q (q (q (w 0xa418582f9052e 0x24060238242873b 0x26262228ce9087e 0x22dc2778f3f126d) (w 0x1aec35e830b0742 0x1aec358858f0d62 0x163e18583a10d7a 0x35342db8c7118a9)) (q (w 0x31c22dbc92f0b8e 0x214472c88c70b7a 0x26242db88f11112 0x32406780d50012) (w 0xe7417181a90b1e 0xc1435e86bb0712 0xbe418580291c82 0x38c40d3439d8d62))) (q (q (w 0x163e15082970012 0xa3c73c891d07e1 0x1e443c5894f121a 0x27c3288d5b0b4a) (w 0x350406d8e070146 0x6040c886bd0d76 0xe8417c839d031a 0xa4182830b1c82)) (q (w 0x24b4797428f8d62 0x33ec32784e30886 0x90c6f180470b7a 0x163c14780cf0012) (w 0x6340c882450372 0xe8472082f9073a 0xa435d86b10616 0x1aec5b888b2831b)))) (q (q (q (w 0x3d1a147ce670d62 0x36244ad86fd16e2 0x399c1cc8397051e 0xa3e014818d060a) (w 0x150c4628bf50011 0x24bc56d8b0d1312 0x3cf44768e41163a 0xe5c14788b709de)) (q (w 0x1ac435d8029031a 0xdec1bc8da6851f 0x1ffc22c86d91e4e 0x1ac435d828f11d6) (w 0xa3e014818d072e 0xa4182818d0552 0xbe66f182428553 0x207a185c6db0f75))) (q (q (w 0x32440888051256 0x354358892f0a02 0x2417c86bb1312 0xa3c15480cf1c82) (w 0xe76014818d072e 0x38ec3c8830b0f11 0x23ac44487ff10a2 0xbe41ce88c711e2)) (q (w 0x1ac415480cf0012 0x39041a483050d76 0xa3c06a8029072e 0xfc782428f831a) (w 0xf42154c243125e 0x90c536844107c2 0xbe45b88dee85f3 0x2394277892f088a)))))) (q (q (q (q (q (w 0xc1435d86b11cce 0xa40c683971c82 0x37ba185c8b7051e 0x381c17c82cb1802) (w 0xaa44978009088a 0x39041cc86bb0d62 0x13bc1cb82450372 0x634147830b116e)) (q (w 0xa5c78542a98052 0x2471881a70b7a 0x3bb475c881d0176 0x6e4154888910a2) (w 0x22dc1858d89048a 0xe5c7208399060a 0xaa61478029031a 0x90c01f80c91a4d))) (q (q (w 0x9140dc80cf0012 0xe5c72083990552 0x3b441478029031a 0x38ac6c889d6831b) (w 0x6340e282e31c66 0x2d520c6c0290d76 0x287a147c24505b6 0x241c3e0881b0bc6)) (q (w 0x248c28088ff1e4a 0xb9435d86b10442 0x88635e818d061a 0xe6c01486b1051d) (w 0x349a110c221031a 0x2392147c2430432 0xe6c71542218442 0x3b440c680290442)))) (q (q (q (w 0x63617f8c4e8053 0x21c041804b0329 0x16f45e88d6e8443 0x167c35f42a9853e) (w 0x252c29c42db8052 0xbfc51542f98a7a 0xc1646088911022 0xc2e2a487831d15)) (q (w 0x1ebc72786a50a7d 0xd041a385bd008e 0xd0c1ba8ede861b 0xe762a58772872f) (w 0xf861a383711999 0x140444780c91015 0xa7c18643f189de 0xe5c0ff8ede861b))) (q (q (w 0xc36003830c872f 0x1a9a2c7c4071149 0x28b22dbcd1f0c06 0xd2452545c78776) (w 0x180e1a3834103e6 0x16da352c9ed0681 0x2b6c3d486510a86 0x16de1a489231276)) (q (w 0x1e0e09581211041 0x276a38ac7150721 0x2302459c88d0a86 0x24b6440884b1d9e) (w 0x35d22dbc5b71d69 0x347c22882fd05ee 0x1cec3d4897112ae 0x13f412889231d6a))))) (q (q (q (q (w 0x16de46b85b709ee 0x22ce56d8f411165 0xb6c44b85b710b5 0x22922dbc8e10052) (w 0x300c1d7871d0882 0x3d043ba844509b6 0x136249bc95b125e 0x1dd42a1830516a6)) (q (w 0x1a344ad8adb126e 0x3540608d41116e 0xc1616d859f0052 0x24de7a089e915b5) (w 0x240c12482e10479 0x924122494b8402 0xd244a588969313 0xa41008343068e))) (q (q (w 0x277676788769297 0x277444883f11165 0x31d441843f19082 0x90c0d48249140e) (w 0x110402383af048e 0x167c49b8aed087e 0x111456d87d90f2e 0x84c68e48b3925e)) (q (w 0x1d4c5ec86d31206 0x24ec17e82f70976 0x24de49187a91456 0x2b6c2288455125a) (w 0x1484402492d925e 0x2bac67845218192 0x277606488051e3e 0x24b42778501116e)))) (q (q (q (w 0x14fa496c95b0dfa 0x11542a189370b1e 0x3d044978adb08a2 0x13bc7a988b68b1f) (w 0xfc4496858f13d3 0x16dc182894b0052 0xa44598896860b 0x163e06a88b687e3)) (q (w 0x45c09683f109de 0x115449b41178256 0xfc64978adb08a2 0x13bc2808b591aa1) (w 0x45c44b88d707e2 0xc1408085b70052 0x13bc067888e822f 0x161475987ec860b))) (q (q (w 0x2414e83e1060a 0x203a182c9230f0e 0x13bc2808d450a0a 0xa418283e187e2) (w 0x95c22a8bfa860b 0x240c4978adb0e76 0x32445a43f19246 0xfc4407c4ef11fe)) (q (w 0xdd40d3883103a6 0x1a941b8834906ee 0xc1444a8009053a 0x281a182c59f0052) (w 0x223422083af1eaa 0x1e5c4978f41088a 0x33c45b43f18fb2 0xf8400483f109de))))))) (q (q (q (q (q (q (w 0x11143cd88a487c3 0x256c4978f410eea 0x5621f8c0cf116e 0x203c1f8479b830e) (w 0xa418283e10012 0x45c2db82db0b3e 0xc165d9889085b7 0x45e16d811714bd)) (q (w 0x1a9216dc56f0a79 0x45c47043e186ee 0xfc60138080822f 0xaa208bc11711c9) (w 0x13440b0430d861a 0x16de3e48a1c89a3 0x256c3ba8c0311c5 0x230c1868cf3116e))) (q (q (w 0x1f26023843e861b 0x203e56d86ad1e01 0x239c36c865316c1 0x248c3e686171e02) (w 0x22ce35684fd09ee 0x140445980c91035 0xc361868117101e 0xc3440dc6ad0551)) (q (w 0x3c0456d430d822e 0x152c41848b399e6 0x22dc3b988e2916b 0xc3445983e11bda) (w 0x206c1868d4519e6 0x203a186c8c3022e 0xf8608b88b709de 0x2772407c80f022d)))) (q (q (q (w 0x203c28088b381aa 0xc344ad86fd07c2 0x24b635688e6861b 0x22ca49bc2fd1d0d) (w 0xe4a459c95b0dfa 0x2d843a88677185e 0x308c56f86d90826 0x248c3e6873b0a92)) (q (w 0x3692209c4fd09ee 0x6e411f494b84d2 0x1c64d49dd84d2 0x33dc3528a1d808e) (w 0x1a9450e8342945b 0x2c763298b32943b 0x2b143698e1d1205 0xbf433d83db1c4e))) (q (q (w 0x2b643e087cd05ee 0x194c4918adb125e 0xa444b88e711c6 0x27a608b86ad13d2) (w 0x1362599ccdb1119 0x13bc45b895b0eea 0x14f423f849d116e 0x2cc25a9c30d13d2)) (q (w 0x35429085bd0ad2 0x140437e88b7093a 0xaa456d895b09de 0x2d4c2a1830d13d2) (w 0x10ea186c1170d5a 0x155c413452194ba 0x48c1c24b53913a 0x2d5675487f2870b))))) (q (q (q (q (w 0x1b0a5adc63715c9 0x1ab46b74bb3808a 0x29c004804315ae 0x45c14f8ad50f5e) (w 0x2b5e2de89e9061a 0x140456b88b307c1 0x29c32743e1901e 0xe1400440a5814a)) (q (w 0x16f405288b709de 0xf844f486ad061a 0x48c73a4385822e 0x38bc1c289af0012) (w 0x16f41f080a50d5a 0xc364f4830d022e 0x354516438591ca 0x203e2358e4687c3))) (q (q (w 0x166e426859b116d 0x277a459cab3116d 0x1af44ef49e98d6a 0x2fee0018c7695af) (w 0x3006478890f103d 0xeb2627c0d10b35 0x36ac6e74c5597fe 0x334e54e89de98ef)) (q (w 0x1676426859d114d 0x313a66dc6af13bd 0xd846034c4f81ae 0x21342cb88c299e7) (w 0x1f563ea8a528b2f 0x4b42038aab0a7d 0x32c62789df0012 0x313c0044aab8b36)))) (q (q (q (w 0x35361008346989f 0x353e2f182ff0dad 0x277a6a8c0b502c1 0x4cc64d4d758b66) (w 0x2a9c29c4c9b800e 0x362609d8aa7892a 0x313e2cd80cf189d 0x18dc24a813b087d)) (q (w 0x313c203859b13be 0x2aa463d843a9b23 0x101c2cd89df0b5a 0x14e221dcd91189e) (w 0x10ec2ce4c4f880a 0x4a45f8443b8b2e 0x276e09689da8253 0x31ee2038aa90a7d))) (q (q (w 0x22ce55b8aab1165 0x2b92555c49f14d5 0x125409d4c4f989e 0x295c021853a9b23) (w 0x2a7424b8b389b4b 0x35421d4dab8276 0x7b60f6897c8877 0x2221dc43b1165)) (q (w 0x289c34c48b393b6 0x289e5ab8ae492fb 0xbbc14487d512f5 0x25ee2008a9c8fab) (w 0x2d5e17781b118cd 0x25323eac25d0fa9 0x2f1c004894d893e 0x31ee2cd859d18f6)))))) (q (q (q (q (q (w 0x31ec22d8cd31b11 0x31ee2cd89df0b3a 0x165a669c4071935 0x2a3c6f24c7b98f6) (w 0x277c2af85610b56 0x277a547cc7b0b3a 0x31ec2ce8d899346 0x165e2cb859b151e)) (q (w 0x236c4188cf311bd 0x36dc76389b28b37 0x165c0c2889702f2 0x9745a0459d93be) (w 0x22ac3fe8741089e 0x165a46dc9b3071e 0x32340048a8f81a6 0x16c455685971a1e))) (q (q (w 0x10ec73d45b193be 0x26ca5a0cad7112e 0x239c63dc36119fa 0x16e424788e299e7) (w 0x178c38387090ece 0x25f430287678ce6 0x24344708f2d0ce6 0xd8439d873f0f66)) (q (w 0x239c29184d515d2 0x205c67984fb0a06 0x13ee4ef859702fe 0x1274679c16f0a79) (w 0x1ae40bc883309f6 0x225c2cb89df0b6a 0x2a8c2d88b4115ae 0x13ee4728cdb13be)))) (q (q (q (w 0x19cc4558e4d0ff9 0x165c0c188db12fa 0x33cc2cb45b193be 0x13ee27d8aac9157) (w 0x2ada46dc25d121d 0x50c57444fb89f6 0x165c21d89df02fe 0x33f474c8b8e921f)) (q (w 0x216c63e800892fb 0x1f9c5ab4b418876 0x225c21d886f0d72 0x165a66dc9df0d7a) (w 0x336c46b4cf3819a 0x277c54b85970306 0x2f1c6798b4111ca 0x15344be4b4189f6))) (q (q (w 0x2f1e41a88ed118a 0x165c0b88d6d087d 0x13ec5a085b519b7 0x138449f4b4193be) (w 0x13ec5a089df0a0e 0x20046b887e28a0f 0x33cc0044b418ffa 0x343e50d800899fb)) (q (w 0x4a46dbca510011 0x276c21f8401075a 0x22dc55989df1546 0x13ee2cb84fb0a0e) (w 0x2ab2283c4a312cd 0x2acc45b84fb13ea 0x217c6fc8c669bcb 0x1ffa42fc43b10e6))))) (q (q (q (q (w 0x9746a74b419682 0x216c5ab88d69a9f 0x6a45bd824710be 0x102c0238acb18ce) (w 0x60c1d3816f0a7e 0x21bc35c817f0286 0x277c2d7843b0b2e 0x16bc455849d0b7e)) (q (w 0x2b5c44b8de513be 0x26b42cb485f89f6 0x3344ef80d304fa 0x143442f85b50b2e) (w 0x2adc6f284fb13be 0x22ae10f805c90bf 0x26b627d89f510bd 0x3b1c41588db1061))) (q (q (w 0x61444b817906c2 0xd843f189df0b2e 0x61444b818302f2 0x3002415c9df0b2e) (w 0x200446f88ed04ba 0x61444b818302fe 0x225abc9df0b2e 0x276c27d850717fe)) (q (w 0x217c6f289df0b5e 0xef42204bff8b2e 0x319e42f84fb1803 0x166c2ce88db0ff9) (w 0x5e427a882b1366 0x165c0c288970306 0x165c0bf881713be 0x319c5ab88e513be)))) (q (q (q (w 0x1abc35c88b717fe 0x61444b8143135a 0x10ec4ef859702fe 0x166c66d885e8b37) (w 0x16d41f1893e8b3b 0x217c27d83a913be 0x269a27dc59d0b36 0xbb4437459b991e)) (q (w 0x13ee4f484fa8b3b 0x235c27d84451a9d 0x13ec2d689de8ffb 0x119c5e388ea8b5b) (w 0x20ae27d89df155a 0x361c42fc97d11c9 0x20ac5a0825d0dae 0x11a4222843b0286))) (q (q (w 0x39427d89df155a 0x25f656b889691b7 0x277c27d845b1b55 0x1ff63fe88e4935b) (w 0x31b24f4cd7509f5 0x10ec0b88cfd0256 0x125c54789e90b2e 0x277c27d813b19e6)) (q (w 0x26b655689ad0b7a 0x1fcc400854d0fc5 0x5e441588db0ffa 0x277c55684690b2e) (w 0x10ec072814309f6 0x24583882a91b7 0x1ff43fc482b8b2e 0x26b42df81e508d2)))))))))) (q (q (q (q (q (q (w 0x13ec4ef8aad08ce 0x33cc547882a93d3 0x10ec0a188db13d2 0x119c4d685bf03ca) (w 0x39427d89df155a 0x30c56b8897102e 0x22dc4ef86af0b2e 0x20ae4ef86b51566)) (q (w 0x37a46dc201187d 0x2a8c51349ad9c22 0x13ec4ef8dfd093a 0x32342cb49e99056) (w 0x2ab66f088e0951f 0x17ac30285590ecd 0x3cb463d85b117ae 0x20cc1b0882b0a46))) (q (q (w 0x23944ef859702f2 0x274439d87b311c6 0x285439f890d0e7a 0x50c419890f0e82) (w 0x165c0bf81790876 0x156655684d513be 0x1594061814310bd 0x165c21d89df0a86)) (q (w 0x220a2d8c9e91056 0x10ec43787f90faa 0x14fc5478a9a8bd7 0x23923a0c82b09f6) (w 0x238c3a0812f0bd6 0x289c23f849508da 0x13ec2cb89df0b62 0x2ab44f485591056)))) (q (q (q (w 0x277c35788e712fa 0x15666c484fa88db 0x116c1d68a9d154d 0x156427d89df08c2) (w 0x277c35a882b08da 0x6a45fb446d956e 0x2cfc63f80090bc2 0x4ec12e87fd0252)) (q (w 0x11143fc8883102e 0x2ab427d89df08d2 0x20ac2cb846d13b6 0x2b5c44b886f0b5a) (w 0x4a45e745598876 0x165c4ed84fb0276 0x16b4415855913be 0x2d3436b455988da))) (q (q (w 0x9743fe8c7f0792 0x11a44008aad088a 0x277c09d81290012 0x16b441589db09f6) (w 0x23c4179859708da 0x25f421d855910ea 0x2405f8559103e 0x277c27d813b0252)) (q (w 0x20ac2cb846d13b6 0x32a40b841298b5a 0x4a4097853f0872 0x11b42d6882b0b2e) (w 0x1ad44ef86af09f6 0x27405a412993be 0x10ee5428862813b 0x3cea204c4210811))))) (q (q (q (q (w 0x75c4c0446d8252 0x2eb461282090ed2 0xe3c34d84b30922 0xcc4236832f012a) (w 0x4a4088852a8413 0x202c15a88928923 0xd4437944b39136 0x233444b88e5102e)) (q (w 0x11d456644fb8252 0x228c78e8ada88eb 0x39443fc45598252 0x15662ac8129119a) (w 0x1eb22cbc1290b4d 0x213443788d700e2 0xbcc52a45ad8252 0x4a476a8ddc8b63))) (q (q (w 0x4a447d8e048bd7 0x1bce4dc8b4a8daf 0x15fa3a0c1291719 0x13ea3b3c3a70752) (w 0x1acc35c85430186 0x1fb227dc8e70d76 0x4a444688931ca2 0x303c4e88b908ed3)) (q (w 0x1ece0948b0915b6 0x4a40d887170471 0x1cf439786f28473 0x30945ee46f38e76) (w 0x274425b84470892 0x162c58686d90e8a 0x12de09487051612 0x213446687b311c9)))) (q (q (q (w 0x1acc44b854306a2 0x239c35d86b909f6 0x1f561a8889689f7 0xf4c1c645eb8bd6) (w 0x238447283511856 0x27440838833112e 0x1c1458485eb0e8a 0x230c27d81290a86)) (q (w 0x23940d7838c8bd7 0x225c1a888cd11c2 0x1d144e8898f114e 0x4a43828b0912b6) (w 0x17ae27d85eb0a86 0x17aa3fec4911099 0x30c40b45eb8d7a 0x23942258df51057))) (q (q (w 0x256c4c788cd11c2 0x1c40fc485f8252 0x254389833302da 0xfe41aa8a7f0ea6) (w 0x12443dd84f707f6 0x1f4c0d781111656 0x233447088e5109a 0x27cc4c788a710be)) (q (w 0x2c244ad894f0db6 0x4a431984d50e0a 0x230c27d85430bd6 0x7e609486f282db) (w 0xb5a1fcc78908f5 0x5b20d6c2f1035a 0x1b6c10443fb8d6a 0x263423d87910f12)))))) (q (q (q (q (w 0x2384466820988f6 0x1fe2248c63303f2 0x112c20d825d177e 0x124408088e1119a) (w 0x1f54453889709aa 0x4440fc82088837 0x18cc4708897109a 0x1f5420d88cd114e)) (q (w 0x150c26a83fb0b06 0x2843c741f989f6 0x5b435b81f88413 0x23120b6c8e71186) (w 0x2b6a0fcc8a10896 0x13442643fb8252 0x106e094895b0dfa 0x205a248c6af02d9))) (q (q (w 0x263c46688e5160a 0x2b6a27dc12912b6 0x17ae09488bf19e2 0x2332379c6ad02d9) (w 0x4a44ad898f1e5e 0x112c36c47138186 0x12442a187128f1f 0x106e20d87138de6)) (q (w 0x1eee63680a10c9d 0x11fc3a380c90b7a 0x263c4668f2f0ffa 0xc94584895b13e6) (w 0x15ec2be85430252 0x106c389849102da 0x1e3c462441b8de6 0x1bcc20d88a1117e)))) (q (q (q (w 0x106e09485430922 0x59a248c26f0489 0x213a2bdc129137a 0x1b2a2bec8430896) (w 0x1aac20d46f385ee 0x25fc6b2441b82da 0x14342b84713854a 0x5b60b6841b119a)) (q (w 0x2262286c4e707f5 0x14340b6457192be 0xe4a0b6c41b0a86 0xa7c0e6441b8286) (w 0x1ae42c141cd8f5e 0x4a40a18b5c8a1b 0x2d2c39e478f912e 0x213c76582ff15d2))) (q (q (w 0x4a447588351032 0x213403886028fa7 0x1cf45a588a70202 0x4a43e982510722) (w 0x22ba3e9c8e7112e 0x28143c747d59d1e 0xb1457a478f912e 0x1ff64f081c51b92)) (q (w 0xd243fe87d310b5 0x35c14f800913c2 0x220c51d878f019e 0x16bc2a1816d0a1a) (w 0x50d8b06 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(12,109962371203209),(13,109412682498185),(20,136352395354206),(27,827043686091145484349154623558),(38,10552519480648845975583),(42,8117553796212875042955),(45,544755278406032920444406988938),(71,874014080886850203925665505309),(75,534854176828936409132123234440),(76,121508115734677),(78,954879131560116373),(82,133605830647955),(85,47189460052425859839010432891090083866),(91,139100906021032),(110,117659959279768),(112,1540284404713799705),(115,37782510954694209209565213),(137,282277532887434866873424109578),(138,87421711769734),(139,74962256289190918019096670),(143,990912328638898323),(148,95),(156,981886983952629915),(157,123709286916303),(160,37782510954694209209499677),(161,1116992773347090489),(182,8966113035201688485947),(198,36574175471422335386771481),(206,111234457600773039487164461),(207,222104838832168),(213,2176963526717933445159),(214,1396182411850997801),(215,12987052816778924777545),(219,6125540256393235927987932551790632),(221,788223404620783751),(230,5111781311830436557243762615967918),(242,74962330121229603585056975),(246,8929264587446643253417),(248,8560118009301033877543),(250,1823983689688825871),(251,436899197539835933),(252,8855419053355559501905),(260,12483764403),(263,9150404803109803728950),(269,131957301805227),(272,4543774792309250200227002211983496),(274,6936696433977169379421),(284,463901001343385614),(313,132503232192657),(315,8929206035155875692742),(317,1080969475564880016),(318,123709890486426),(321,17833685210871661313736710),(323,1135043461982617789),(327,435807790716392139002920181894),(330,828762948898177171),(340,76171477315283363783172250),(346,563016480385097753),(347,14020088496554242416693),(353,1094498968963571893),(354,103916131229862),(356,121508719665298),(365,1139531116342124698),(380,990912328638808198),(386,8043645193034236928064),(389,37783211944483109334614076),(390,74961887142613322434355294),(391,86446239720610825192726559),(392,833266548458487961),(395,106115288629401),(400,1116998273120780461),(409,423370803921633306),(427,11585118260681968443421),(434,37478951172067865624117276),(436,106113543676043),(438,1139516821147566234),(440,1139513522210095258),(448,5111771392894694571468327620935828),(449,423374102792110105),(450,9150620989088540139614),(454,7708107968796173888456230609363004),(458,544992735825428536),(459,9334894775043940892811),(462,4243188036150737166365),(466,36271058496239748084465688),(475,59485062437019035034756677438475403335),(496,599229174639565999459586490502),(504,7674750846159474008204),(508,1873559573903409231),(509,6510313560),(510,3099404326940615180298),(511,7464233779847732961745848897241160),(516,121510666289355),(521,20771641883029241085691881626433757231),(525,11807033199947460124720),(531,53199082463666751790989448),(532,138554371711148),(541,9150449851754151936057),(553,240185758052272508247472406545),(561,1085485721589465289),(566,1878120897555611674),(567,11812593799),(568,8892344068353730928655),(570,76170591772482038329360528),(572,1080987069898670224),(573,1585329197751697487),(576,61960805954529962487791622),(580,123709622419609),(582,856689267197407851383156326406),(583,916177787583101432530488442964),(584,132502896558225),(601,74961665822226730439106624),(603,2535598340523852236007812131987516),(604,8043721782272227156106),(611,708163969013848120574089748511),(613,9298140900131283918875),(616,74054823978158554413744268),(617,73752592536779443454320793),(633,62476251402708055010567876863376916520),(637,136354475475036),(642,100615582728326),(643,1094495670428229779),(646,2810231495502830242609911099620214712248238171),(651,8523206506205483950226),(656,1085484072322023622),(662,131945757810735),(666,66800641758581733673123996),(680,1837521980522823709),(682,138542827675707),(684,9150593980136367980636),(685,29017651170518961222123548),(686,37480131907821365445066780),(696,8855301932278463569979),(698,1139531116141191322),(701,252231818252902426),(702,8855364983771751915550),(705,1135030266232520860),(706,12987016787982040104977),(707,1135028616763613340),(709,563013731606028348),(710,871585959134056323021737304151),(711,12282224726),(712,436899746758778906),(713,100953791849970842697588750),(714,73148092724472930144239754),(715,193520556802128),(716,12322888959833724805134),(717,73450766923757856256327884),(718,100059920670745),(726,8486322015905295761455),(728,69823804902845404135481369),(731,423374102859210769),(739,76472638732920062094139546),(741,108203104070562660382826534),(748,1040455769877454919),(755,36573880323514957748928556),(756,95669055742107),(757,9150593986733437321306),(758,37783396483989687744757812),(769,56523849801464234482458638),(773,4132561606655254822952),(778,986391685037965471),(795,990912328639307915),(796,36271648864101102147436584),(798,13651113095329869389874),(814,931043344219167655751412285492),(815,1139547611231699122),(818,1139544311555875029),(821,1117027414004367539),(822,9298262511619103187123),(840,7627097172625338603273428251639856),(850,6936818045460759527558),(852,3473502),(864,213856219643910),(865,1035945575932575878),(866,216055242899462),(867,33853797224871843798024232),(868,218254266155014),(869,213308745809960),(870,34456525915544702910005266),(871,222652312666118),(872,224851335921670),(873,224853617901608),(874,3449143),(875,2398346975798534291481),(876,53332622934096),(877,3547451),(878,436897548205686854),(881,1918668573440794230794),(883,3449113),(884,3514649),(885,27202970889757340920266758),(886,11812519982),(887,3416349),(888,3514653),(889,14315218372491477352488),(890,3383583),(893,76169927396920719559073873),(894,3514655),(895,6308487182),(896,423371354281426970),(897,36270136028414079079350296),(898,3539038),(899,213310893555784),(900,3187043),(901,299610809242050439560963653672),(902,1094495670428459155),(904,3099395317540793450536),(905,4381461043096104420541146531512456),(906,2398346971951317467174),(907,2482270),(908,3547439),(909,3186995),(910,307045703955184262902547464280),(911,34456525915544701768908806),(912,2892087),(913,4169401060405050466335),(915,3547447),(916,36269877760486248263516184),(918,3350841),(919,3383611),(920,3416379),(922,13872496542762679066649),(923,106109382369305),(924,64685206127272410331078795),(928,68723839295536),(930,3547457),(931,8523368657785053659340),(932,3099395317538511470598),(933,3318087),(934,3318099),(935,220457719136328),(936,222656742391880),(937,224306009833544),(938,8855446083207043825808),(939,48384350666783),(941,6774557567550973927755008600244294),(943,9150666052577504313512),(944,3481935),(945,3514703),(947,1135030266232520905),(948,8265069192107898142784),(949,1824024375511933004),(950,3288653839),(951,3383639),(952,4243165518152533098566),(953,4243188036700694315095),(954,3514711),(956,1581168),(957,3383643),(958,2842911),(959,3514715),(961,842258351797813276),(962,73751411801024293963628692),(966,4169432588352093806640),(967,9298276011422533255320),(969,309521584107542002496432750657),(971,3449191),(972,3481959),(973,56825306493165181198278796),(976,1085494518957662409),(977,4132561611054912176172),(979,1441187618846343197),(981,7084261359569871495198),(982,3800452647788931833870),(983,1099011914909311159),(985,37783396411922745173442591),(986,3416435),(987,3449203),(989,1094498968359354550),(991,4237642504136466491769222900821201007961079848),(993,36574286124868480227016760),(994,116011027513491),(996,114363102224523),(997,14905478154052828536876),(999,4612231017210527318076),(1000,120410483581133),(1002,9298086840439994327101),(1003,68009973379530092304285830),(1004,3440734),(1005,133605831188693),(1006,4243215057748501389391),(1007,133605831123122),(1011,1080969473349263407),(1031,1085487920612253835),(1037,74962367019220798258208922),(1045,14429708312),(1051,11584825526706189361181),(1058,7895918079570966880271),(1066,6715398548333900587023),(1067,100949475365906288218857546),(1070,1080959577744744497),(1075,9150548930945954291766),(1085,8265105217604838694970),(1109,918831641232777354),(1113,8117553794560721830022),(1114,8486204891529866879067),(1128,127005875372078),(1133,8486344547104015343750),(1143,74962256293718160435380270),(1145,14832836817),(1146,13893189833),(1147,11142049619144025038865),(1148,2629919),(1150,9150621011627119288416),(1151,9150621011629736509529),(1152,111612242813067),(1153,51681409073200),(1154,157784281153584),(1155,9150666047626010296409),(1156,3468280650622721843214),(1157,102816283074587),(1158,3449209),(1160,8264979067335235330075),(1161,119311441690777),(1162,3383599),(1163,436897547735523354),(1164,299615645461932319830211756057),(1165,1585320401054597151),(1166,13872496542763753201752),(1167,2892063),(1168,194070110789646),(1169,3383390),(1170,3088695),(1171,423371354281492506),(1172,544999332895195192),(1173,563003285842821151),(1174,1974396),(1175,53332622901328),(1176,79172421296209),(1177,8855148803293056737310),(1178,118211661652170),(1179,1441218405574451217),(1180,9150666051479267770566),(1181,4464634545523806421080),(1182,1094495670428688586),(1183,119311240388806),(1184,113813212455110),(1185,4464621029226762076208),(1186,116562259992721),(1187,71334740879533037279838348),(1188,954876934080757899),(1189,132503433502889),(1190,120960977658003),(1191,3547423),(1192,4575283473772280610860),(1193,4575283464424284061736),(1194,11142297321521979711530),(1195,1441214007528063023),(1196,8855419025868775497821),(1197,3506270),(1198,1292559484488859662),(1200,100615582793866),(1201,10738720915),(1202,1094478076094701715),(1203,990912328638914707),(1204,7121285486749087408281),(1205,120410416398475),(1206,1040440377856114857),(1207,111225640025567413313937456),(1208,1020099166546597750554042572848),(1209,1044962120431952007),(1210,1094477525801844870),(1211,123708951281809),(1212,11437526296992653131814),(1213,8302021240799134081227),(1217,1044962122311065775),(1218,3468280652821745098766),(1219,7084400972808057208860),(1220,11745411121),(1221,6936818045462168944774),(1223,3514721),(1224,2892097),(1225,62266653421680964301078556),(1226,3121473),(1227,4612208486566060326960),(1228,707150362641645626),(1229,842259452384133254),(1230,102814874558598),(1231,29319919527921814285729866),(1232,2580767),(1233,1013431426891784399),(1234,1040449725382910154),(1235,1094495120471548102),(1236,3481903),(1237,1013429227197423769),(1238,68009973429081233077502086),(1239,120407194820742),(1240,3383607),(1241,4464634531777360658488),(1242,2629943),(1243,176475374805030),(1245,2810167),(1247,3449175),(1248,2810143),(1249,396364600662286362),(1250,2547999),(1251,963870386419884166),(1252,96768768712843),(1253,139103053766856),(1254,9150593984536427307062),(1255,2892119),(1256,3416445),(1257,9150593972441799458873),(1258,102815075917963),(1259,106114953126063),(1260,102815008776326),(1261,990912328437588107),(1262,1085468127255675049),(1264,103366643826827),(1265,1589797059895279630),(1266,194068164870192),(1267,986403780940742794),(1269,986402131471908998),(1270,842273747645841542),(1271,986404330764066950),(1272,2892111),(1273,3416411),(1274,118211460325577),(1275,1044962120432017583),(1276,127005875364010),(1277,846779546229530781),(1278,8929260079443331440723),(1279,1134992872366907451),(1280,563001634830286877),(1281,102816082608267),(1282,138548934615101),(1283,13208413754460270542886),(1284,175934745837624),(1285,66196252509633430609363084),(1286,8265123215508995563547),(1287,102816149790859),(1288,355810761995763743),(1289,1040455771018895529),(1290,3481969),(1291,1135030266030686301),(1292,1080987070167130256),(1293,127007553347719),(1294,599229175598801197092744413318),(1295,13872514559911175979064),(1296,76473487157030168680571050),(1297,119860660584586),(1298,6494024117452704669832),(1300,8486484158686758821927),(1301,4464621029226762141752),(1302,4908885406505379406583762569609350),(1303,118208171425926),(1304,14429708426),(1305,13893156945),(1306,1878064824006098994),(1307,102816753819802),(1308,118210050646171),(1310,842274847224881318),(1311,842270998531358858),(1312,136355885326525),(1313,1918659564040838266886),(1314,14020088509751603503133),(1315,105561236906039),(1316,136352327213111),(1317,2398346971951317467150),(1318,100615985381510),(1319,12282224778),(1320,13960339591),(1321,13651153631026661179442),(1323,102266326794378),(1324,1116976274834137143),(1325,11806479192865622056977),(1326,132505379938511),(1327,10403004550),(1328,1441218405574565936),(1329,1589837195895308344),(1330,13872496541113814548536),(1331,1139531116342493384),(1332,986406529451647123),(1333,990912328639144083),(1334,12685009069),(1335,11745444009),(1336,11585073225236054728730),(1337,11812552750),(1338,1103514963975757970),(1339,132505044328583),(1340,1103514961828012178),(1341,87421443195014),(1342,10671562890),(1343,34457559077345613054541842),(1344,5111736710019457214804648511569964),(1345,126447528566823),(1346,1116998270905163831),(1347,116008879734918),(1348,9150688548034176155800),(1349,1094495120404332698),(1350,127008023109834),(1352,1013431426891849943),(1353,792729752423358603),(1354,121510599155912),(1355,127008023118031),(1356,8855301946026721869968),(1359,1116998273120706712),(1360,121510196502728),(1361,123709890977992),(1362,13872496542762007986201),(1364,114363102093451),(1365,990912328974688403),(1367,58337054090517623562469515),(1368,8539496118570289373311757392994342),(1370,1094477526070542490),(1372,869297544030929050),(1373,123705729695889),(1374,9039899997201130422428),(1375,977398780709625990),(1376,29319919527920163474604080),(1377,113812742299787),(1378,1842040971433844776),(1379,1094498968963555482),(1380,995408229403074696),(1381,1080957378721488945),(1383,5301985311),(1384,120410617782426),(1385,157236001497114),(1386,1094498968359362743),(1388,4612231017210527285304),(1389,53332622934104),(1390,423388948615282714),(1391,563003285842837578),(1392,238048629981240),(1393,127007620407462),(1394,990912328639299788),(1395,3468240117676453912590),(1396,1441220604597829661),(1397,157236270161951),(1398,8265123232005697019962),(1399,1288081174434144285),(1400,123153624793184),(1401,87421711704209),(1402,1013413832088191132),(1403,3579082731499056414746),(1404,120407261962397),(1405,102815746965565),(1406,3209985700644520189978),(1407,911193692718559914615343013959),(1408,1085494518957400233),(1409,1585333595798102089),(1411,87971601817739),(1412,3407966),(1413,563003286044213277),(1414,68725987041368),(1415,103916399558813),(1416,51680805052466),(1417,544987235649732633),(1418,118761685926023),(1419,238047958810662),(1420,8486475169637500305608),(1421,8855401009271242760281),(1422,309521584070576449057588969532),(1423,4612194976866689835055),(1424,1121529913046130869),(1425,8560329705974331457736),(1426,1040455772629491847),(1427,1080992019110232231),(1428,1121529911972389045),(1430,3579082729849721847878),(1431,869297544366366874),(1432,9298276039463033012434),(1433,8486466157489234174016),(1434,36574286156395327020269648),(1435,986403780672577675),(1436,1040450275608510671),(1437,4464634531777360658457),(1438,11806425149669825175577),(1441,14631510227),(1442,9003105606939157643476),(1443,544987236320862256),(1444,186368428949510),(1445,8458366497383650343857979038072858),(1447,118209782104202),(1448,14429905034),(1449,9298023790046486437952),(1450,8043708236831950323793),(1452,6308487194),(1453,990912328639283339),(1455,114852565067372739238002739),(1456,940872213068901044927098134600),(1457,869298643475431581),(1458,37783101318056363772248104),(1459,30830486416546749686562822),(1460,127008760471591),(1461,931039717331005828323848421448),(1462,139103053611165),(1463,14905532197248960987176),(1464,106115557032093),(1465,12322848430735546228806),(1466,14161100934),(1467,1445708813008863320),(1468,1842004685268148230),(1469,127008761258150),(1470,1094501167382618295),(1471,986391685037965469),(1472,8929066404872709161106),(1473,226503757856816),(1474,846779546028187787),(1475,14429659274),(1476,8929215044004330766538),(1477,127558852821063),(1479,4612208486566060326968),(1481,1089998117846769830),(1482,13577366650333038387277),(1483,8929264583050610270409),(1484,120409073909919),(1485,73148129640483477639512268),(1486,1094477526137757862),(1487,121510733349021),(1488,12618090908207934595091),(1489,136903762043084),(1490,1121523315976560841),(1491,8560329705974532849870),(1492,136903761952921),(1493,1441220604597854264),(1494,1441220604597854256),(1495,114852565058365539849044017),(1496,56831271429370115420857680558029373471),(1497,8486466158036507517062),(1498,136901614297260),(1499,1094498968963342483),(1500,986403230916870298),(1501,1094478076094898330),(1502,1121529911972421813),(1503,87421711761553),(1504,1080992019110232241),(1505,1044962122311327951),(1506,8929215044004330725581),(1508,8929066404873044705419),(1509,103366643630227),(1510,1121530463204868153),(1511,87421443260554),(1512,8966135536155247419546),(1513,126458200129735),(1514,986399382491603098),(1515,14020088512500852293692),(1516,1842034374364004401),(1517,9187577554574214062264),(1519,127006881923177),(1520,36272091640011414164799540),(1521,1121529913046376658),(1522,1121529913046393045),(1523,111611168940171),(1524,932353985255563403),(1525,851282596369686674),(1526,1094477525197996179),(1527,13892198471),(1528,990912328840200339),(1529,1040455772629557383),(1530,1094495670428213395),(1531,1044962121035858055),(1532,9150666051479267909830),(1533,102266863739015),(1534,36574175444404037701083192),(1536,127007553347785),(1537,1540294300586934359),(1538,13577348635934461657136),(1539,37783396492985339442855992),(1540,8965964399367460831366),(1541,972895731106570441),(1542,8966104026902922125513),(1543,436884902009831455),(1544,37783396502006285545832488),(1545,111611974123661),(1546,97318457401482),(1547,12765583798204147130397),(1548,7626800096939443895885715120914528),(1549,14161338506),(1550,124806382346375),(1551,9297978754050212732982),(1552,57128644878783260614418486),(1553,1441220608355999797),(1554,14020966716625669070901),(1555,1747432393037717551),(1556,1824007878944710662),(1557,123709890822301),(1558,1441187618846318617),(1559,1819489987075645487),(1560,851283146058317978),(1561,102816485294234),(1562,986394433816969373),(1563,3579078226249758760989),(1564,14564311239),(1565,132502896615594),(1566,981904030141407378),(1567,1035927981598785670),(1568,1085494518957334697),(1569,123705729720474),(1570,123707608785053),(1571,986401578427768970),(1572,1094478076094881962),(1573,1094478076094660755),(1574,7121271971551621914777),(1575,990912328639299723),(1576,1121529913046163637),(1577,846779546028318867),(1578,954877484105040007),(1579,1040448076048335047),(1580,67707852753721205614714937),(1581,1139531116342476954),(1582,972895730300936330),(1583,1950085030084952078),(1584,9298023808193931870364),(1585,9298023808193931911324),(1586,842273747042099354),(1588,12013617286),(1589,8486340043504388104326),(1590,8966135548799832473746),(1591,102266326794395),(1592,1094498968963571890),(1593,73450582456316567458594962),(1594,423374103060545565),(1595,76171477315281164759916679),(1596,120410416431258),(1598,7933036814229268979851),(1600,8523413684433464967302),(1601,7121276466353612619912),(1602,67707557569739948162424879),(1603,73147133372170714242826386),(1604,1040450824424702118),(1605,1040455773166624934),(1606,120407261962379),(1607,1040449725651321031),(1608,69823804979453883109982342),(1609,15975389310327646928934),(1610,11437499272096421175334),(1611,1044962121573064870),(1612,127008760971399),(1613,8929210537655118815371),(1614,117659959230603),(1615,8523224525001234464906),(1616,1089992620221554834),(1617,120410416038027),(1618,8486511180284925698087),(1619,134156727246986),(1621,981898531912073354),(1622,121510666264714),(1623,1859699),(1624,1049465171377447046),(1625,9039449580055466311736),(1626,927828394320977935),(1627,1288082823701585949),(1628,13577312602188029493265),(1629,106394622792065170369339409),(1630,8264843975289668640829),(1631,7600896314770914394139),(1632,8855274911783164182555),(1633,8264843959344266731547),(1634,12987070831177568550941),(1635,1121530461661241528),(1636,7600923336362504347663),(1637,986391134678106271),(1638,842272098110234792),(1639,6936818041062713081990),(1640,102816149790893),(1641,8929210537655454359691),(1642,133055739748507),(1643,1080972771884539985),(1644,8523413693231168536710),(1646,102816753819818),(1647,842274846889312426),(1648,995415378779332754),(1649,102816082665626),(1650,1089998668676251814),(1651,136901614207129),(1652,1080977169931051089),(1653,1134992874514653275),(1654,102815948431406),(1655,9150287705671201398812),(1656,9150566928848098377817),(1658,37222846487516248348453008865515143308),(1659,986391685037899935),(1660,73146948904731627220058258),(1661,1135026963334570077),(1663,9298276039463033053394),(1664,846779545961201811),(1665,98967926169768),(1666,101716906614955),(1667,1139513522210095274),(1668,102815075917958),(1669,842261101920067730),(1670,102815075917981),(1671,1040445877024604298),(1672,65289927304997658451706002),(1673,127005405601927),(1674,96768768680071),(1675,1085466478122492072),(1676,132503232192687),(1677,12416573609),(1678,13577348635934797389872),(1679,111225640025577860217970735),(1680,1139531114798727325),(1681,7490215850328657715346),(1682,990912328639144093),(1683,53198934889711963091337350),(1684,9298140884736309698590),(1685,1121523315976298665),(1686,8892393620047616409769),(1687,123708951314577),(1688,3209985700644520189966),(1689,9150548933144977547322),(1690,13872496542763753201720),(1691,100615985447050),(1692,1008923974476701785),(1693,1117015863091470423),(1694,1540279456911474719),(1695,8597218681173656813736),(1696,1117015867252736089),(1697,7896134288640320413774),(1698,118209782038662),(1699,1094502817254269082),(1700,83569393999959),(1701,123159664853081),(1702,842270998598467723),(1704,4462655056206179551408873255616652),(1705,15637799081),(1706,119860660609162),(1707,1022416083205062823),(1708,846779546028163206),(1709,9298167934925336166493),(1710,896308694488260742),(1711,8855364996965891448886),(1712,918845935957803149),(1713,109962438246537),(1714,65288783476248604570755208),(1715,157236001497102),(1716,28723388447),(1717,23575750664013640577925126),(1718,14832722075),(1719,9298276039463032750258),(1720,4612208486566060294173),(1721,120410617364573),(1723,128105185665196),(1724,9298086833846011830353),(1725,7600761199081552486428),(1726,9298194954321929101383),(1727,8486484176286797348998),(1728,8486466158037581258886),(1729,96768768565387),(1730,74962256293718160435437736),(1733,113256610586695),(1734,6789226074074862731402),(1735,8265069165717538734161),(1736,8302021239699354034383),(1737,136354877808745),(1738,13577920657409239023664),(1739,136902083346496),(1740,1022437525493801114),(1741,103371422700298190545748056),(1742,103372086810108647520862296),(1743,9298023757610624966720),(1744,981871590655615114),(1745,128103306305670),(1746,544759813722733562251997175974),(1747,824257699667894444),(1748,842259452384067718),(1750,111225640025575111036100625),(1751,7895909108658951888924),(1752,1013431426757615773),(1753,842273747646120104),(1754,1135041812513841332),(1755,114363102019722),(1756,7859263338288086687922),(1757,9150404784419448447030),(1758,6899906541816393212043),(1759,1099011914909573335),(1760,1094495120471548039),(1761,990912328102273181),(1762,132502896590993),(1763,6899906535768945041562),(1765,100616052662429),(1766,1094478076094898346),(1767,1094477526137757831),(1768,279803768429039432424491483185),(1769,1044959922549473415),(1770,846779546565165203),(1771,8855148803289835233310),(1772,1040432681274720431),(1773,120406858768467),(1775,1396179110363332663),(1777,1094495120404078731),(1779,8486430115490425069607),(1780,981870484633411611),(1781,102262299353139),(1784,711654509138894875),(1785,6862891406993494630427),(1787,423364756406353958),(1788,9150620988537844391975),(1789,120409476554909),(1791,1441187618913378321),(1792,9298253512116429856951),(1793,1441214007528095791),(1796,118207768838282),(1797,1121498024188821643),(1798,6936818042712181784710),(1799,129666223386726832070721624),(1801,11142869348493644128270),(1802,594274090083935937877033230476),(1803,102816485187731),(1804,1099011913835569335),(1805,11409891374),(1807,1824026575072108616),(1808,1441218405574606873),(1809,1103484725190942859),(1810,98967926202513),(1811,1837537373954220104),(1812,6863017558368784269427),(1813,127005875372207),(1814,36271648864101102483046444),(1817,9150666051479267631279),(1818,9150666051479267565734),(1819,1842038771873669164),(1820,102815008792721),(1821,12987070839973862924305),(1822,87421711687819),(1823,309521583996843517607345029160),(1824,100617126535303),(1825,716158662213771398),(1826,138546586230899),(1827,120410483581067),(1828,4132561611054912176177),(1829,1751932692720738310),(1831,8966135553199758000274),(1833,117657945710681),(1834,123709756661965),(1835,96768768688167),(1837,64684246675880554179764358),(1838,1918682085339187970058),(1839,436900847009005597),(1840,17833574498879822037737478),(1841,13209463093723271061542),(1842,9150269686874108518416),(1844,9298140903428007329856),(1845,9150404801458388541468),(1846,136345952133207),(1847,9298276025712023183453),(1848,9298276030114096889970),(1849,11806461178466844139537),(1851,27504981055796855435386886),(1853,100063678832697),(1854,76169411027718040785748122),(1855,4237311744192104740624806865147942091033550895),(1856,102816619585650),(1857,128105185640494),(1858,96768433111086),(1860,102816149495854),(1861,14020088509750865256508),(1862,3468280652821677989905),(1864,842267148361449518),(1865,102815948292142),(1866,113252852031503),(1867,1860035030454779935),(1869,7600923345164905988160),(1870,106114953125934),(1871,5111781311527983705351631355494460),(1872,235851082883086),(1873,1121523314097201318),(1874,14942272553111431372815),(1875,9298262516566905512115),(1877,7140032177226632345236223594078302),(1878,102816082665617),(1879,127005875322926),(1880,1288081175776452639),(1882,508958439301939247),(1883,240188477950899200426019979293),(1885,113257281757265),(1886,2914878330610391531537),(1887,9150404794861318774800),(1888,96723215973965195295293487),(1889,7600923328665922953231),(1890,9298140877039728304144),(1891,9298239962829606625341),(1892,1288116361155002382),(1894,34155733486838174628380719),(1895,51683153895455),(1897,76169927342866528914358364),(1899,846820508149126330986011484239),(1900,299606879753503327853501440057),(1901,1932094270001618958),(1902,12027736552154121953286),(1904,85768014127131),(1905,436900847008981018),(1906,96723363809133160428929071),(1907,37782510950181813489213480),(1908,66498483964537087903039633),(1909,75263159371343042257780872),(1911,14353179240691772743718),(1912,4464621024277013389359),(1913,4243174508307478405146),(1914,113643491624268673533354039),(1915,1094478076094881946),(1916,131947905556559),(1917,131955220553809),(1918,9150512902143969075257),(1919,106114751733806),(1920,138553095626845),(1921,41875144472763757057525538908229812372),(1923,2072688),(1924,131951059410991),(1926,136353803935833),(1927,7600896314764337471503),(1928,12282175574),(1929,869295894763380881),(1931,123153423212631),(1932,8855473044873370263623),(1933,9298167937122211668057),(1934,9150512885652569923662),(1935,9150422813660022513722),(1936,871584748658467005220858347612),(1937,6862837345655286128655),(1938,9298275989428407902297),(1939,9298275991627162722397),(1940,9298086840441269624910),(1941,8154384211972057038987),(1943,871584749913088801011032375388),(1944,9298122867041077305433),(1945,8486186877131357364311),(1946,465519862336850895076083253388),(1947,1581176),(1948,9150593952648576835612),(1952,508960090515767375),(1953,1581180),(1954,119857236664347),(1956,9150666047630171045977),(1957,4169401058206564343878),(1958,9150593984536695742522),(1959,9150566911255912357917),(1960,14429904920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc6b78e230011 0x1e3c14f8c770552 0x14342de8b190942 0x16ac0b688830b0e) (w 0x4a45ac42a98b06 0x30c4268ee10a1b 0x220a154c8c30552 0x1af415445af82da)) (q (w 0xaa62c186b50b06 0x160e3fb81b10fd1 0x5cc0ba86b30ab1 0x156615486b90a86) (w 0x34423e9c29b1999 0x2e145c347fd8142 0x23ee0cc888310bf 0x220c487cb851811))) (q (q (w 0x5b447d826f08de 0xaa435c8145029e 0x1c5c11a48fb8ab2 0x1c5e094885b0492) (w 0x7fc2148d2d034d 0x7cc14d8717170e 0x32d444183430682 0x53c0b684750332)) (q (w 0x216c15486b9028a 0x61c27d45598ab2 0x1ae435985430ab2 0x114a2acc8fb0552) (w 0xd7c12c84f709fa 0x2d1c58686d906b6 0x210c43287ef0f66 0x24aa229c129115a)))) (q (q (q (w 0x114c42687f9089a 0x298a229c769119a 0x4a44568eab1e3a 0x48408e8e088e2f) (w 0xd0c3e98340823b 0x1da41b989928ed3 0x17842fa8717023a 0x1db40b5411d827e)) (q (w 0x253c39382d70726 0x4a475587910e8a 0x69c13486308beb 0x217c1b783730852) (w 0x3bf4432811d0bea 0x47615486b908ea 0x113403289210b4d 0x233408e81290ff2))) (q (q (w 0x34342a18897109a 0xaa435c85590b5e 0x2a7c1008cde823b 0x2e7406780c90012) (w 0x16bc08e81c501ae 0x34543b4411d8d66 0x52c0424429921e 0x12de3d984b688eb)) (q (w 0x69c04480250965 0xdbc0ab8373096e 0x213423a84290692 0x233431986d9088a) (w 0x10a647381290a86 0xdbc0d381bd0489 0x344c4ce890f06e6 0xaa42d7811d04de))))) (q (q (q (q (w 0x4a42298ed2823b 0x11d64ba8a3e88a7 0x239420984f714fd 0x111c37e81690216) (w 0x2b6c36c895b07b2 0x4a4038863309aa 0x185c453884d0827 0x1564686885b119a)) (q (w 0xaa408e85af0d72 0x47647388970a86 0x37345dd80431b51 0x230c359811c8967) (w 0x12de35c88cc823b 0x243c3b482691a29 0x156608c8d0d029e 0x114c14d82731a29))) (q (q (w 0x206c1a0890f0ed2 0x2d643d981010692 0x22bc44688ad1086 0x10a2139c1291146) (w 0x114c27d818704de 0x220c2ac8273119a 0x4740b686b90552 0x31dc4cd42738a86)) (q (w 0xaa444182731036 0x1f6c0b68b310942 0x13ea139c11d0b7a 0x104c44b44298186) (w 0x213445388cd11ce 0x9cc35c842910b6 0x9ce35986170a86 0x1fcc0c3826f0109)))) (q (q (q (w 0x109421586d9089a 0x1ae42bf88bf0bd6 0xb5a209c1290a86 0x1f6417781b10daa) (w 0x104c42c81cd10d2 0x224443e87db118e 0x228435981291182 0x5b408e85bd04e6)) (q (w 0x5dc686411d8552 0x47635d811c84e7 0x15cc2bb8db10e8d 0x14ac485838c8827) (w 0x248c4f989d10e76 0x239444b88e11612 0x191461583d311ce 0x10a6094847f0a86))) (q (q (w 0x31740de8b0f1709 0x16ac61583c116f6 0x15cc2d587470852 0x10a420944538aee) (w 0x320400e8b7a8827 0x104c2298c2b0782 0x1ebc52084b28853 0x104e209842901ae)) (q (w 0x10a65c28da9121d 0x1afa229cacf1099 0xaa408e88830826 0x28f4345441382da) (w 0x1e244e88e8b0ca2 0x233447388e108f6 0x10a42e985cd0692 0x150c5de8b1509ca)))))) (q (q (q (q (q (w 0x17e43c245598d6a 0x25cc0a481fb0d12 0x10a41a0833f0796 0x220a4c63f0c8a) (w 0x80428b85f91ba6 0xdbc1b98347034e 0x12843228149029a 0x5242ac88a68293)) (q (w 0xf2c4b945179106 0xcd40a680488ab3 0xa8c2ac84290012 0x1a0c343842b0c96) (w 0x220c0a485171746 0x145e0de8ea28293 0x15ce1e581c70bbd 0x10a41b98d2b034d))) (q (q (w 0x220c0a48c510ae6 0x104c08e840902da 0x4844ba41498552 0x38322d3c33f0686) (w 0x1fd22d5c1ff12ea 0x8d403387fb1d9a 0x225c1c9873b122a 0xc746888e3d0fce)) (q (w 0x2784320868b05ca 0x2ef40d38d01040a 0x169c2d581f310b6 0x17344538b150966) (w 0x1ad40a4888309ca 0x150c0b6811d0552 0x2ddc59e45a78826 0x22344548865101a)))) (q (q (q (w 0x205a2d5c1291146 0x225c43788e1167a 0x23342d287910e8a 0x12cc42d812909ce) (w 0x173628a86b50a86 0x1e444a78eb11099 0x216c2d588cd0b4a 0x14542e680d701a6)) (q (w 0x52444185a709ce 0x47415484130d6a 0x169e094854302da 0x3b222e6c99d0681) (w 0x2043c08cb5129e 0x150c08081450a56 0x34c00b83410252 0x109421585cd10b6))) (q (q (w 0x11fc26086450afe 0x1ad40a488830b4e 0x169e0b682a90826 0x34443fe8007147d) (w 0x1f9c65a8a4a8b9b 0x10940f98e15112e 0x1304322857f068e 0x216c0b688830b9a)) (q (w 0x32d430188968b9b 0x3fc32080250fce 0x5c42e6831d0d16 0x5b444185f910b6) (w 0x2ed40e082e28b9b 0x5b444185cd053e 0x225c70188e08b9b 0xd242d287910e8a))))) (q (q (q (q (w 0x173427388cd0252 0x5540ab814d0692 0xdbc0d3885b029e 0x1ad444185a706e6) (w 0x150c0b6811d0552 0x7c20aac1490826 0x1c641c9823305ca 0x33a42cb87910e8a)) (q (w 0x225c0d385f9119a 0xb44ba81f303fe 0xd041a1827b0fce 0x464061817102ea) (w 0x2844426402d90b6 0x77c0f18ac90fce 0x69c2fc85d70352 0xd041a1897503fe))) (q (q (w 0x1e320abcc51133a 0xb40ab41f184a2 0x1ad444188a718a2 0x177a0abc85b0a86) (w 0x55c00183cb18ba 0x3af470a87f882af 0x11d4024889703e6 0x9ee1b9834910b6)) (q (w 0x69c62e85f90bb5 0x53c13d80030796 0x229c0ab814d06e6 0x220c628842b084a) (w 0x944038890882af 0x224c4678c591092 0x3ac4427427b8252 0xfec13d442b8252)))) (q (q (q (w 0x139c42d85ab0b4f 0x314401685150966 0x16ac06985a6805b 0x150c01680d710b6) (w 0xb628a84e70d6a 0x253c2158e03112d 0x9ec2d287910e8a 0x229c273885b02e2)) (q (w 0x2d0c56a427b8252 0xd240a6814f04f6 0x15fc4418157005a 0x1d9c0a481550fb6) (w 0x5b42a184130d6a 0xb608e84090552 0x230a0a4c98f08f5 0x354c300402d805a))) (q (q (w 0x10a41e581c70bba 0x229a0a6c88306d6 0x220c139885b08a6 0xaa435e8767029a) (w 0x1adc0b6811d005a 0xd6c3e5402d805a 0xe343488c2906be 0x178c17783d30a56)) (q (w 0x274439d87a90f82 0x21bc4708c2b13e6 0x248c47388e511ae 0x311442688971612) (w 0x150c214800b18ee 0x1f6c598847f1106 0xaa408e802d0b7a 0x23820a6c12902da))))))) (q (q (q (q (q (q (w 0x1a7434d88e51822 0x69c4e883d303a6 0xdcc58488e71856 0x4a42a1834906de) (w 0x225c29685ac82ab 0x5340e6885b114e 0x1f6c4418155188a 0x5b408e802d0b7a)) (q (w 0x1afa0a6c6bd0552 0x25a20aac14d023a 0x275c27d81578636 0x4041a087690536) (w 0xdac58489f30a56 0xb6443241d38252 0x8e4437427b9bce 0xa0413d807111ae))) (q (q (w 0x4041a1834103e6 0x1f644f986d50a56 0x734426885b1612 0x5541b5827303a6) (w 0x5b42a18883029a 0x1f6c598847f0552 0x230c094802d0b7a 0x524470402d8d6a)) (q (w 0x23340a4c12912b6 0x4740168543114e 0x4761248242805b 0x21c20a6c2ef1561) (w 0xb20aac8d90362 0x1ab401641cd8d5e 0x238476688cc83a7 0x344c004427385de)))) (q (q (q (w 0x1d141c98249141e 0x2384466847b0f22 0x9cc42d86a312ca 0xb447282ef0a86) (w 0x7342d788a7112e 0x112c2c8427383a6 0x20cc42688e1020a 0x1db40b4427b919a)) (q (w 0x312c148810112f2 0x80438d80090116 0xd6412186cb1a26 0x92412b825b0692) (w 0x253c3938393071e 0x11ec42c87910e8a 0x231445f82ef1d9a 0x20b44638891108e))) (q (q (w 0x229c13d81290c66 0x5b42a181d304e6 0x5b643781cd0b5e 0xbbc22589191055) (w 0x239444b88d711c2 0x9ce094827b119a 0x1a041ac84fd0e15 0x96c3a2890d071e)) (q (w 0x1e343c8878b04ae 0x22fc2f182ef08f6 0x231c44888c1118a 0x16042088273105a) (w 0x229c01685bd0cca 0x150c0e6816d03a6 0x6c40a6416d90de 0x255c46588fd0e7e))))) (q (q (q (q (w 0xe4a0a6c2ef1d9a 0x3b34470411d823a 0x246440b41cd85de 0x2384225812911ae) (w 0x74e54288e5119a 0x5362a1814d11c1 0x94423d807113c5 0x23ac4698df910a2)) (q (w 0x52c040827e84e7 0x1da41238215028a 0x2b8c2fd83f308de 0x51621481c70ab2) (w 0x233447281cd114d 0x150c5b6814510b6 0xb4356857906ee 0x5160b685af10de))) (q (q (w 0x10a442d814d04e5 0x229c0e980c3018e 0x15e41bb81450d5a 0x150c2d7816d005a) (w 0x2b720a2c89710de 0x1ac40a2414b8252 0x51601686ab005a 0x5365dd80431b99)) (q (w 0x278470c84a1169d 0x16bc14f86a30d3e 0x1f0a016c145005a 0x4a40b341458252) (w 0x5ae094816a82cf 0x16a20b6c12909ad 0x4a42d241cd8252 0x5a6094816883a7)))) (q (q (q (w 0x14a2139c1290a55 0x4a42d1427b8252 0xaa609484da8523 0x13621c6c12909b9) (w 0x4a429743f38252 0x10ae09489708827 0x10da21ac1290869 0x4a421944378252)) (q (w 0x114e09489848867 0x2802259c1290dfd 0x4a456044d78252 0x136e094858489b3) (w 0x2bba26ec12915b1 0x4a448c44fb8252 0x14ae0948b108a53 0x248a297c1291625))) (q (q (w 0x4a449445798252 0x161609487928b03 0x1f622d1c1290e09 0x4a458445a58252) (w 0x16a6094895a8b4f 0xda2d5c1290d51 0x4a419940378252 0x16b60948b728667)) (q (w 0x23a2d7c1290eb5 0x4a4497408f8252 0x50609481408b9b 0xe0a2edc1291669) (w 0x4a436c43838252 0x17d6094893a8bd7 0x249a301c1290f9d 0x4a45a346318252)))))) (q (q (q (q (q (w 0x1a7e0948b1e8d23 0x2d2a354c1291205 0x4a472f46d98252 0x1c160948df68dff) (w 0x1eb2385c1291d9d 0x4a407347178252 0x1c6e0948e9a81cf 0x1c023a3c1291dc5)) (q (w 0x4a474647018252 0x1e060948f208eb7 0x31d23c2c1291e5d 0x4a4778478b8252) (w 0x1e4e0948ae68f1b 0x3bca3d6c1291d69 0x4a438e47c38252 0x1f2e0948a2a8e3b))) (q (q (w 0x3b5a3e7c1291d3d 0x4a402647d38252 0xc3e094830e809b 0x3aaa3ecc1291989) (w 0x4a41ca47ef8252 0x131e09484c6872b 0xa23fec1291615 0x4a458e40298252)) (q (w 0xc36094830c9037 0xc2a2dbc1290b6d 0x4a408b430b8252 0x20ae0948f40822f) (w 0x250a42cc12917f9 0x4a4758485f8252 0x240e094899e91f7 0x16a2094c1290709)))) (q (q (q (w 0x1dd415443859db6 0x242e6c588d69213 0x1bb2136c26d10b5 0x27041c6490f8352) (w 0x24661da838c922b 0x248637b89f304e5 0x22c22c9c593116d 0x164e2c988c10b32)) (q (w 0x16660b38aeb1be5 0x5aa422c8450fe1 0x84c31c48b180ca 0x269231cc6250c46) (w 0x12c0ad49238802 0x19412e8452924f 0x13e427f87529253 0x24be0ba8af889f3))) (q (q (w 0xe4c49dc9910399 0x380c12488d09287 0x1074311495b8722 0x11443c387a90b2e) (w 0x2596038843692bf 0x5a220fc41f08e5 0x4946e349718206 0x25764ae816a92fb)) (q (w 0x25fe001800701b5 0x112c37a87870399 0x24c3a4498191f6 0x75411944b18962) (w 0x12f40468748930b 0x1d264a7816a897b 0x18324c6c9f10b2d 0x26140db460d975a))))) (q (q (q (q (w 0x3a40468166930b 0x56c47980fe811b 0x264e1d782a891e7 0x5a44cdc94f0b45) (w 0x26964e885a6933f 0x19ae35386ab0cd5 0x8124dcc44b1275 0x4c25849bd8432)) (q (w 0x275e1b08e029383 0x23da26cc25109b1 0x36cc68348f784a6 0x4bc29f49df834e) (w 0x27a6601889093c7 0x27c614e809f068d 0x2df2500c131188d 0x28465ce81c51836))) (q (q (w 0xaa2513c1cd1125 0x29bc0d34a2b8ede 0x226a51dc20119c6 0x292e27a84f11b2e) (w 0x11f252ac1c50bbd 0x35b421e4a6380fa 0x29fe6318242887b 0x261a547c4870295)) (q (w 0x216a4c3c111020a 0x1df42094a9b84d2 0x1d944a781688efb 0x1f24206843e953b) (w 0x2ab60018d80954f 0x2ab41024ab1840e 0x2ace3e48048955b 0xcc255bc2ed10d5)))) (q (q (q (w 0x10ea560c2130416 0xa2416c443b8286 0x2b364c1885a9593 0x10d256bcd1910b5) (w 0x1943fc4a9d953a 0x2b6e68d885a95b3 0xe5a56ec5791705 0x1dc443e4ae78256)) (q (w 0x26841984887910e 0x2686243838c8663 0x224c43f87a7105d 0x17ac506850c95df) (w 0x1342cc887c95f3 0x204c50686d6809b 0x28222ccc89310d6 0x32aa36bc5790e76))) (q (q (w 0x150c2cb4a098006 0x2c2614082d4960b 0x16aa585c2ff1019 0x3bf44464b11942a) (w 0x2c7627a83f29627 0x25ba58fc25d0c45 0x25be2d58add142a 0xe32595c54d0db1)) (q (w 0x28d42d34b358eea 0x2b8657085a2946b 0x74a2bbc5771dd1 0x345442d4b3f8a92) (w 0x23e647c81669683 0x2ef25a1c36b0685 0x69413c4a87950e 0x97c1214b478346)))))))) (q (q (q (q (q (q (q (w 0x5ec6854b4b83f6 0x100462b4b4d8172 0x2d5e4a2843f0882 0x165a5acc0a9054d) (w 0xac43664b5d88b2 0x1b3622581cc8563 0x1b1a5b6c1c7048d 0x1d8c2d446c783b6)) (q (w 0xd042f4833e96e7 0x2dde38c8e128bd3 0x8da5bec9a50d39 0x13b43a94b839e12) (w 0x29944364b8589d2 0x155c2f54a6590e6 0x242648485a8971b 0xae45214b91876a))) (q (q (w 0x3a40ec800d041a 0x5ac0758393011a 0x7661a88b7c801b 0xe3c12a82590de5) (w 0xf8c54a42558722 0x14f212cc43f0882 0xe3a15cc5391a46 0x23e41c7400d801a)) (q (w 0x28461008a108de7 0x9c203805d0101 0xe022c3c4210b0e 0x31f40714381868e) (w 0xe06003838105c2 0x1536473854d1065 0x21da521c4890b69 0x16d25bec88905de)))) (q (q (q (w 0x2f1e2348d2f1ada 0x22dc5eec9c31099 0x4045e384e70a1e 0x2f1e2348441075e) (w 0x15dc5ee8f451099 0x108c04088b701fa 0x34bc273850f0912 0x2f1c2348441075e)) (q (w 0x221c6f4857a81fb 0x22dc325884d10de 0x28dc18382bd18fa 0x1334267838105ca) (w 0x9c6158aa1075a 0x10412380810352 0x1abc2068aa70006 0x2f1c22083af07ee))) (q (q (w 0x11a42da84210a86 0x9ac07e81a71a5e 0x2a8a07ec26704c2 0x12242da85650b0e) (w 0xe0635784690802 0xe0407e8be714f9 0x9e207ecd2f04c2 0x9f213cc6b90d7a)) (q (w 0x12242da80ff0132 0x79c0f480810846 0x3f423482790346 0x2f9c4b180088133) (w 0x26410f80810046 0x139c3ab402388d2 0x22dc22083af109a 0x168a04cc50f08d2))))) (q (q (q (q (w 0x8c04c41e796ee 0x26465685b48133 0x253c026409988d2 0x87429a884d0b46) (w 0x16d461586bd1c2a 0x20424480270d72 0x26402380410806 0x8e07e84690046)) (q (w 0x159455188ab07e1 0x100420384890b6a 0x8e69784690046 0x26646281111109) (w 0x168a014c6b70051 0xa2419940fd962e 0x8ce1288232843f 0x253c11a816b1bad))) (q (q (w 0x26ec6ef42798e32 0x12ec32d43818552 0x1f341a881d90d32 0x24540b343f18af2) (w 0x15de1a5819e8a6b 0x279a2c3c73b1c05 0x196e00381310f8a 0x7323e2c09f1795)) (q (w 0x22ae1f98887939e 0x38824ddc24710b5 0x3c7c366493b9276 0x141606285049543) (w 0x27ea2fdc5fb07e9 0xbb416b49fb86ee 0x2c5e3d88624954f 0x2dde12482510dd9)))) (q (q (q (w 0x2225e3c5430289 0x24546b340898322 0x277468b823e9797 0x32e43f249dd8526) (w 0x265474547e5909e 0x2b3c45149958722 0x13c43f04bdd9092 0x1734519884297cf)) (q (w 0x201442784f11056 0xfec6ed83f297fb 0x35245ffc5a5137e 0x22dc5fe850d0202) (w 0x7c06b80c50d66 0x2ff646689ed01a2 0x16a44c78f0108f5 0x288c47088a7119a))) (q (q (w 0xd6c17d8e769813 0x94456e850d06be 0x233c4498af10f5a 0xd6e4248813117e) (w 0x30464648f311805 0x7c35986ab1811 0x2ff635a89ed17fa 0x225a604c4871185)) (q (w 0xed44d04c5984a2 0x108e2118d609343 0x223a4dec9bd0105 0x1f9442149e993d2) (w 0x2e8c5d480da8fcb 0x3a9c268866c98cf 0x2e444fe83f289a3 0x16944df88a7116e)))))) (q (q (q (q (q (w 0xebc15488b693fb 0x173435a8d9c98eb 0x26fc63a8441088a 0x31d614f80d50b4a) (w 0x352a58dcb1b119d 0x31d406a80c10d6a 0x33646a589fc98eb 0x30406a80030b7e)) (q (w 0xa7c1708bfd18ea 0x292c4154c758d6a 0x1eb4405888d1126 0x2c6c5c888a89497) (w 0x22dc66c8a4b11b2 0x16fc06082e10d6a 0x334c0018a2d0692 0x35414f8c750d66))) (q (q (w 0x26ec0148bfd0256 0x4ac63a8a2d066a 0xc170829f01aa 0x130c2544a2d97fa) (w 0x287426f8b369497 0x114a50ec0030266 0x114e421888d0faa 0x31d644c8ec70721)) (q (w 0x210c42481f11081 0x161c44941f1909e 0x161e47d89810dea 0x7c64248d2903e1) (w 0x1c8e39187ad1119 0x1c8a4c0cacf1151 0x22bc45088a30a92 0x31ee0f88981159e)))) (q (q (q (w 0x253c1c888fb1081 0x34a44244c7d8e8a 0x2656128899498ff 0x21244208853108e) (w 0x26544504ca9909e 0x22a445788a3111a 0xd246548acf132b 0x1ad43288a2d0d6e)) (q (w 0x36d433683ab15ca 0xa7c3558ea70526 0xd846544cad8d66 0x32a6420882110a6) (w 0x32e608081210a1a 0x1f541a1803f09a1 0x194444689950692 0x32e46568342932b))) (q (q (w 0x19b41d58ea715ca 0x1aac32882931b6a 0x1acc51686b70d6a 0x32a2656c29f17fa) (w 0xcd401f84d1159e 0x1adc65c8995195a 0x1acc35a8651145a 0x36d433683ab15ca)) (q (w 0x1aac7538bfd0526 0xb84501466d853e 0x178463d499597fa 0x260263dc3430692) (w 0x136442045878b0e 0x228a26cc84f1092 0x13644c087230b0e 0x228c2a488a089b3))))) (q (q (q (q (w 0x14f463f8587115e 0xd0c1a484d90a86 0x32f4449458789ce 0x13641fd8af10e47) (w 0x161c0998121142e 0x1aac35a867109be 0x27f226cc4e70d6e 0x2a5459b45878266)) (q (w 0x129c2c389fd0a7a 0x136406d85190a3a 0xc2738c3919ca 0x19b442d44d990b6) (w 0x1aa438d451d932a 0x101423980830fce 0x7bc0f58bd50082 0x1aac6e38c7b0bfa))) (q (q (w 0xd2435b86b510b6 0x363c46745878686 0x1d9421a866d99d2 0x1f9c65a845318fa) (w 0x107e1f5841e88a7 0x21404180f30329 0x1241fb8453083e 0x161c6318c610446)) (q (w 0x1aac35983430692 0x1adc35a899510b6 0x7c2079cbfd145a 0x3cc08081330a1a) (w 0x1aac35a8bfd0bc2 0x28b435b899510b6 0x136434540f38d66 0xb7414e829f01e6)))) (q (q (q (w 0x28b43598bfd05c2 0x2282079c51d132a 0x2b3c45788a3161a 0x1a2c2738a1d109a) (w 0x33ec2f541f190b6 0x9dc06d8bdd030e 0x11145dc84730756 0x11c01f8a250106)) (q (w 0x1f921e7c003079e 0x32d413c895d0f62 0x7bc0f583cf0fce 0x1a1c0d385fd0bf2) (w 0x7fc02381f10bc2 0x3cc0f983350676 0x1aac4ca885b0a3a 0xa7414f86b70d6a))) (q (q (w 0x1acc5fe82dd0526 0x1b41ad40f3945a 0x23320f8c4b30bd6 0xd6e0f882799e02) (w 0x21241e7cc7f0bd5 0x17e465880c906b6 0x31e40d38443088a 0xcec0ff80470f92)) (q (w 0x2ff400182930ce2 0x1aac35a80f30d66 0x28b435b899510b6 0x107e2f588cc86b7) (w 0x322c6d18bc10441 0x23143b888b70192 0xebc1f283f7080e 0x1d6c3fd8441087e))))))) (q (q (q (q (q (q (w 0xc474884f1132 0x8843d688968443 0x111455483430692 0x2bea110c5bf083e) (w 0x227428687ad0202 0x285a1f2c8ed10a6 0x370a229c1330242 0x2d4c448847393d6)) (q (w 0x11cc41a44d98a86 0x155c26c87ad118a 0x224a239c5430a92 0xd2423988cf0f5a) (w 0x8841f284530686 0x216c35586b50006 0xa7414f835b0d6e 0x28b43598bfd05c2))) (q (q (w 0x11f2110c99501e6 0x10fc02480530096 0x1221adc6b511ea 0x2ff41ad8c610446) (w 0x1aac35986b701e6 0x36d45ed4223866e 0xcde3558b371936 0x19444d282790d35)) (q (w 0x101c2018c670d16 0xb7414e83490446 0x88435a8bfd0006 0x1aac4ca885b07ca) (w 0x1acc51680f30d6e 0x111457c884c8447 0x4cc0908aa908a6 0x32a450b81f084f3)))) (q (q (q (w 0x324345865109a2 0x1b0c19b844509c2 0xfc02387c90886 0xb7414986710686) (w 0x8842df85d70006 0x1aac4ca885b04f2 0x28b407986b70d6a 0xa7c1708bfd0d66)) (q (w 0x3cc19a822281e7 0x7c6286884881e7 0x350a110c3610fc5 0x214a111cb1b0896) (w 0x9e6445883b12e2 0x216a149cc590c49 0xc52b429d84c2 0xd6e1cc87c4866f))) (q (q (w 0x2eca1f2c0031765 0x216a239c04313f2 0x250422144d1838a 0x18c732884489b3) (w 0x161e52e84408a3b 0x17f61e28b39092e 0x17f418680c91039 0x1c6e35984e71e1a)) (q (w 0x2a341d786dd116d 0x1f2402384450886 0x22dc1d78b2c8ee3 0x1142228a8d0886) (w 0x1dc41a38aa908a6 0x202a3b8c6ad053e 0x2ec65382e51966 0x2eec1a481c5173a))))) (q (q (q (q (w 0x297c472829f147e 0x1c6c35987710012 0xd1a38dc6b30252 0x23323b8c7c91552) (w 0x12fc70c471b8e36 0x1dc42fe8a5d0992 0x132614f80cf0012 0x1dc41a484451275)) (q (w 0x17f6280829f029a 0xd244d98651194d 0x17f40048a5f1776 0x231a2fec50105fe) (w 0x1944520830b0e1a 0x2eec1a48ca70617 0x1f96478800914be 0x1e4442d87451bfd))) (q (q (w 0x18bc0e687ff141e 0x1dc41a4844508d6 0xa7c2fe87e5029a 0x350444b86ad0d66) (w 0x1c6c07286b30992 0xd2418544c9919a 0x33c6a0430b8f8a 0x23c40048ca70616)) (q (w 0x29742de87de8617 0x1324186830b0ee2 0xa7c38d80e5119a 0x286a185c6b30d5a) (w 0x7241e485dd0c52 0x229c1858c770b7a 0xa435c86ad0d66 0x2b8c34486008617)))) (q (q (q (w 0x2eea264c96d0bba 0x192470085370d42 0xa7c20685bd15aa 0x110c2648dcf0006) (w 0xa7c00e844109b2 0x17a2264c01f1b9e 0x199c3508a9f147a 0xa7c3248e010d0a)) (q (w 0x22b427a83948bd3 0x16f42ee85e10d12 0xa444f82e50bd2 0x7c06280d7101a) (w 0x324c3e345fd9b9e 0x37342f1867d03e6 0x194434286a1115a 0x22942de86491c02))) (q (q (w 0x6a40e181c910b6 0x1324454888d0bfa 0xa7c0148dcf05ca 0x85c3e241c98616) (w 0x1f1400444c993e2 0x1e1c4ad8a268bfb 0x5b43bb876f0e8a 0x1afc3508e1908fe)) (q (w 0x2bd2300c3491a76 0x22dc4bf8601188a 0xb142f485bd151a 0x17a65ce8bb5029a) (w 0x110c1d7831111c2 0x1dc42228217008e 0x5341628b9d053e 0x224c2a585908c03)))))) (q (q (q (q (q (w 0x1bdc595889d0d5e 0x2104448882702ce 0xdd418885e88ccf 0x1e0c4238b2b10a6) (w 0x1cec39e86f502ce 0xebc02282c512ae 0xd2409081330cce 0x216c0958101029a)) (q (w 0xb9414f8347048e 0x23e44274311973a 0x110c3338311071e 0x4840958133008a) (w 0xb9430083470202 0x11140a68349173a 0x165a188c29f0ee2 0x321470185e992b2))) (q (q (w 0x2b2c6c1846910b6 0x10c22283910492 0x165a300c7870e76 0x214c35788490a96) (w 0x1cf43a18b2b131e 0x1c6e6c1885a8d43 0x1a841c88e030492 0x59c4278783108e)) (q (w 0xd2414f86010dea 0x4840808445029a 0x4cc33381330256 0xd2408081210256) (w 0xa7c3b88445029a 0x16f42718ad48c03 0x69a333c4430d86 0x199c0e085d317a2)))) (q (q (q (w 0x2ad410b80470886 0xc460a683110c02 0x13244f88a110409 0x812300c3110012) (w 0xb2c30082df147a 0x2465389f10992 0x72445383110bfa 0x23320e4c30b0052)) (q (w 0x90a185c8e5061a 0x69451043118672 0x110a264c21b0c26 0x74a300c3c70802) (w 0x13bc0e6461389de 0x1a8607982e28ccf 0x316a3b8c6af1199 0x1a823c1c3a9092a))) (q (q (w 0x216a0dfc1bf0626 0x11fc74b47df8386 0x2fc64680088fcb 0xc6c1d048458172) (w 0xddc5bf48e984ea 0x24ee0038ca691f3 0x30ea474c19111d1 0x5342fe494183fa)) (q (w 0x18de31b8c4e92bb 0x8a4b6c0071401 0x59426340238326 0x14760b2851c898f) (w 0xf82264c4c90c1d 0x4ac51d43e18256 0xa3e0d0828e9303 0x39fa306c20b0c19))))) (q (q (q (q (w 0x19c418649958716 0x11ce0018472861b 0x5a2147c261051d 0x2416031824f120a) (w 0x389a4d9c6b311c9 0x13bc79b49f197b2 0x192a500c7d913fb 0x9245394a119482)) (q (w 0x28862778144943b 0x1d7a512c1331a99 0xf244b98d1303d6 0x289e35688988ebf) (w 0x184a3d5c7ab1079 0x21241c78a2d9322 0x4438f4a3b9082 0xb5c16a8359006a))) (q (q (w 0x1c9c1c78d6715a6 0x25e2520c745129e 0x1db416b49b5936a 0x297e0588d028edb) (w 0x89254fc48714a5 0x896209827b0202 0x1fea0dcc1b910b5 0x2e346d74acb80ce)) (q (w 0xfea578c5cd1e62 0x192a37dc5cd0df6 0x152440842098412 0x7342cb84f11e62) (w 0xf40b14af589aa 0x57209cc13d0272 0xbfc444413d9e06 0xbcc2c041639012)))) (q (q (q (w 0x2bee1bb842895f3 0x21e2595cead10b5 0x2cb642188a10222 0x230c5bfc1111105) (w 0x220c4ff88969767 0x1284151864e93ff 0x210c49588a09773 0x24ae22685ea9087)) (q (w 0xb5c157c2af0e3d 0x11ec453471f85b2 0x2bac4484bc19e02 0x1aa437e884110ee) (w 0x23f460c4bd58b52 0x214247ec8cf11a6 0x2df443047ab8f56 0x226417788ea96fb))) (q (q (w 0xbfc2944bdb90e2 0x2f7641588ea8a53 0x2ff63c2898f0b51 0x1aa260cc2ef1755) (w 0x3c740c64c3984ba 0x2294454880d115a 0x30ee2a488ae831b 0x313e42780711151)) (q (w 0x228209cc13902b9 0x1c842cb4c3b9876 0x318675d862498b3 0x318e29f8ca10a81) (w 0x22a2633c4670f91 0x112c4464c7b9e32 0x112c4424c7d9132 0x10cc20a85ae98ff))))))))) (q (q (q (q (q (q (q (q (w 0x323642e86a88b5f 0x74c0e684491c4d 0x309410886ca9927 0xe441c781d70d3a) (w 0xcb401c8e5c9937 0xf640554ca1865e 0xf661dd85868157 0x139c2778dc1116d)) (q (w 0x156e20e855a8b0f 0x288a532c86714c9 0x29844724ca78006 0x226a530c89710de) (w 0x301644c8895180a 0x2242654cd8d10b5 0x37c44124cad95ba 0x32c66f4887d020a))) (q (q (w 0x2232490c92102cd 0x2242659c829069e 0x164a65cc81105da 0x944311459396e6) (w 0x214427a880496e7 0xede1db85c4900b 0x17164568bdd11a5 0x165c5eec0ab03a5)) (q (w 0x1cec3c38391071e 0xd3c37b86f50dde 0x246c27685508ddf 0x2a2c0164cbd8b2e) (w 0x35ec2a58b54998b 0xe3a5aac3fb0b9a 0x1732666c89b150a 0x846534cdb89de)))) (q (q (q (w 0x12f2653c247187e 0x119c3f343dd87ba 0xd9c77b44bd88d2 0x31261b38c4899d3) (w 0x146e28d84610b69 0x1a1e2ea868717f1 0x47e24d8b9f023d 0x225a679c44d0b99)) (q (w 0xc1c6814cfd8052 0x2c4658886249a03 0x213439d86f515a5 0x28f451b81010726) (w 0x341e122824905ca 0x205c46682ff1285 0x11142338d3b11ca 0x68c13f80c514a2))) (q (q (w 0x92412381fb0052 0x250e0e186a1048a 0x1ea452884451b29 0x69c13488e10af2) (w 0x92412381fb1286 0x7242df8bf3048a 0x341c0e186a1085e 0x7ee45b81c301a2)) (q (w 0x21342dfc0630e91 0x3444a1c5a30ff2 0x7ee67e81fb10b6 0x352a683c01f0885) (w 0x16a44c781cd018a 0x11a4466844508d2 0x26f660a89bc9a17 0x7ee0fd8d0b14a1))))) (q (q (q (q (w 0x305646f83611061 0x2002685ce4110b5 0x2a7e3f987ff153e 0x213a686c01f1445) (w 0x383a688c7fb00c6 0x2b7268ac5a90b9a 0x300c463485d90ba 0x348e3ba85a89a2f)) (q (w 0x11a40c98023010d 0x64e1098b72810f 0xc0e181fb14ad 0x16fe2df85a29a53) (w 0x21fc467869f11a9 0x1732697c6ab1a5b 0x7c22084451a96 0x216c67e8d2f018a))) (q (q (w 0xfca694c1fb1a52 0x35c6944d2f8eea 0x2262694c6b30d6a 0x352644987ed09b6) (w 0xa7c56a80a31c9d 0x2cee69c8b3a853f 0x2aca46dc00311b5 0x13e5548403009e)) (q (w 0x1d042f5861b03b1 0x11be237885a83b3 0x2ace2a1853f19f5 0x34e6124825114e5) (w 0x2a626a6c25115b9 0x25bc2e64a998346 0x19dc2c5496f84a2 0x175a6a7cae107f6)))) (q (q (q (w 0x33fc58a4d618c56 0x35b600e8c9899ff 0x359a6b7c1c71c69 0x253c39383930eda) (w 0x19e43df476d8e8a 0x255a3dfc2f705fa 0x2fac50849b99372 0x26041008c309423)) (q (w 0x97444b4c319ab2 0x18b42204d598ff2 0x32426bac3c51786 0xeb26bdcc8b003a) (w 0x125c58c4d8189b2 0x3602284c3a90a12 0x2c6659c8497078a 0x232a104c2090d15))) (q (q (w 0x7c66c4d819e66 0x33626c3c1c514aa 0x91c00f8201145e 0x13c44814d898bbe) (w 0x193632688e29207 0xfc65ec87bd07e1 0x186430d8e3f0bb5 0x34c71e8a2e8bb7)) (q (w 0x36366168e609b17 0x2cba3ecc4ef0fb1 0x42c2864d8f824a 0x150c4c684349b2b) (w 0x26362a0853d07ee 0xfdc3c38b050a71 0x4040b48a9d0dea 0x1bc4055498d931a)))))) (q (q (q (q (q (w 0x1ff45c68ae10157 0x254a54ec5570b52 0xbcc16b49538832 0x365e17f8baa960b) (w 0xaa26cec44b1719 0x8443054da389ea 0x110c0238a229b53 0x1b0c0238d549b57)) (q (w 0xf6c3634daf87a2 0x70c0e2830c9b63 0xaa45f781cc8387 0x1be437a89bf0f0e) (w 0x36d610e8cde97df 0x143457083290a55 0x37646da833e8653 0x346211fc1c5047e))) (q (q (w 0x34666ec8e2b052e 0x2a226dac4f51211 0xf62544c64b0d0a 0x4ac61843d98752) (w 0x372612e87409b8f 0x2b826e9c25d0fc1 0x1c1a6ebc80b0876 0xeb26edc5450a8e)) (q (w 0x166a4fac94513ea 0x37762b685691746 0x2192638cc7111c5 0x20526f0c7e900ca) (w 0x207640e87e11b5a 0x143425981031e45 0x158e2b1853c9b5b 0x238a6f2c467087d)))) (q (q (q (w 0xa0c196464f8c9e 0x2fb65f688e28507 0x221444c85710d51 0x52c3e68b5e9bd3) (w 0x267a318c5790c62 0xa4c4704b5f80e2 0x35941f68d629bdb 0x364c47043ed8346)) (q (w 0xa241738ca09ac7 0x2e7c02a4ca183ae 0x8c407e4055880e 0x379a10fc21f0512) (w 0x22a2118c58300ce 0x19445e34acb9596 0x127624e88e2978f 0x238a14bc29711c5))) (q (q (w 0x198c471429b8536 0x192632488e28cc7 0x238a323c64711c5 0x18cc334464b8c96) (w 0x25d64ba88e28cd3 0x238a320c64111c5 0x18fc47146458c8a 0xa9e31982a68c7f)) (q (w 0x238a254c6330951 0x12644714497892e 0x129e31984a68933 0x238a255c6330955) (w 0x128447144a38946 0x190e32188e28943 0x238a155c6330555 0xa8c47146618cc2))))) (q (q (q (q (w 0xa8615088e28547 0x29d2545ca8b11c5 0x2b544714a758c66 0x2b1e56388e295ab) (w 0x238a598cb3111c5 0x18cc13b4b299652 0x199633288e284ef 0x238a3edc7db11c5)) (q (w 0x18cc5cb4be597ca 0x269e4d388e2972f 0x2e225cdc6331735 0x2d144714b898c66) (w 0x303660688e2968b 0x238a5facbf511c5 0xb0c4714c7398e6 0x314662888e28587))) (q (q (w 0x2f22643c633190d 0x18cc66a4bc98c66 0x312e62588e299ab 0x238a67cc63319f1) (w 0x3704471465f8cbe 0x36fe6df88e29b27 0x238a6e0cdcf11c5 0x373447147af8f5e)) (q (w 0x2e765ce88e29b9b 0x238a6e7ce1911c5 0x31b44714bbd977a 0x378e6f188e298db) (w 0x238a5e8cbd111c5 0x2edc4714d479a8e 0x24ee49d88e2976f 0x238a590cb2111c5)))) (q (q (q (w 0x1b644714def9c9e 0x1c3638688e28db3 0x1f3a0f2c63303c9 0x31dc47147cf8c66) (w 0xf8631983e098ef 0x334a0f6c63303d9 0x2944714cd38c66 0xb601688e2814b)) (q (w 0x238a214c42911c5 0x24f447147bb8f76 0x5360a688e2927b 0x238a3b4c76911c5) (w 0x11d4471459b8b36 0x141e28388e288eb 0x238a672c63319c9 0x18cc2ca4ab5956a))) (q (q (w 0x19ae319866a8b2b 0x238a53cc63314f1 0x2eec4714a87950e 0x2f163198bc49777) (w 0x238a264c6330991 0x257447141c98392 0x2e063198b8092bb 0x292a5c9c6331725)) (q (w 0x2f8c4714a4b8c66 0x318e3198c6297c7 0x238a57dcafb11c5 0x161c4714cc5998a) (w 0x2ee65dc88e28b0f 0x238a674cce911c5 0x28444714c499892 0x82610488e29423))))))) (q (q (q (q (q (q (w 0x2d6258ccb1911c5 0x33fc4714b598c66 0x142628488e299ff 0x345214fc29f11c5) (w 0x346447146338c66 0x2a2654488e29a2b 0x1fb2471cddd11c5 0x82c4aa4d199d7e)) (q (w 0x1d443ce819f0be2 0x2dcc312841d07be 0x82e1288a151352 0x2e0a2b8c5711109) (w 0x3d3c46945f1996a 0x2dce34888e4942b 0x239a20dc41b112d 0x1e263c489d117ae))) (q (q (w 0x333a5c1cf2511a9 0x12744f34ccf9896 0x37c61768ae09bbb 0x15e435487871a91) (w 0x28e40698c309be7 0x24ac4464a319462 0x2a3448080089257 0x50e0a18adc9203)) (q (w 0x28e645f84ef118d 0x152c61b808f0b2d 0x2224469889b1072 0x234c60b8838811f) (w 0x37d678b88e49863 0x37426fbc28910dd 0xd2c2a28dd188aa 0x2b7457085cd07f6)))) (q (q (q (w 0x21fc57683fa9bfb 0x21fc41588789bff 0xa242954e01910a 0x263c0d7848c9c0b) (w 0x2e220d7c5a90efe 0x10ea246c539097e 0x300a0c2c18502fe 0x8741bf44bf9a46)) (q (w 0x15c03b8a4286ff 0x192a03bc0271856 0x1dc0424a438502 0x8e011808708d2) (w 0x17aa03bc5490bd5 0x18c38b40878d1e 0x2e26131885a8d1f 0x21ee444887b1bfd))) (q (q (w 0x20e2618cc31118d 0x37fe2f58cdb142a 0x1a72577c9d315dd 0x13bc3e546098c12) (w 0xc6478c809c0f 0xf8e1f18c88991f 0x31c2644c21f133d 0x290a050cc730142)) (q (w 0x1e745b54a438ca2 0x2dae4398e1f1b76 0x574160809b054d 0x19b420f409b8682) (w 0xfea704ca170583 0x1372706c5eb0446 0x12fc46488c705e6 0x384625f88109c1f))))) (q (q (q (q (w 0x383e7088e0f10dd 0x20d2708c12b1791 0x1fd261bc885186e 0xbb42db4be797ce) (w 0x224c409886b0fea 0x285c70688cc9c2b 0x1741d380189c1b 0x9141478d27084e)) (q (w 0x2b24437428f9a26 0x121c0708892884f 0x233a564ccb905da 0x39bc4694e199a9a) (w 0x1aac6578e329c3b 0x32bc71a4e218d5a 0x388e42d86ab0d5a 0x71c00480b70f89))) (q (q (w 0x38847088e23037a 0xbbc1c74e2190b6 0x1dbc6a582a89c47 0x225c50283910e76) (w 0x92413f8183177e 0x49c05c89630c56 0x177c00481eb075e 0x2c9450182450bae)) (q (w 0x20c0cd4183995e 0x53c02e84390476 0x1504665861504fa 0x258c003896715a2) (w 0x28c0de80b90036 0xe74466401b824e 0xb2c34584e71186 0x1ad473e8833146e)))) (q (q (q (w 0x49c0de87c5161e 0x2c940038c690036 0x2200dc5d1195e 0x239400d805d9c22) (w 0x6e0c18caf164a 0x2fa4316807d1531 0x23320c1c441141e 0x29ac2af811f15e2)) (q (w 0x2451180b90146 0xfac22283ad0306 0x175422084d91aee 0x6e6578b250036) (w 0x60e0e28a03149d 0x32bc1228d611c69 0xe76711889684fb 0xd244d889678e76))) (q (q (w 0x6a443787c505ae 0x19c405c843b04fa 0x6e0c188b70036 0x17413eccaf1649) (w 0x5c200dc1830036 0x1760958c9d02fa 0x9f4004835b12c5 0x6e00d818300ba)) (q (w 0x32bc4ec81c71b11 0x388400d839f02e2 0x23340bb8af08307 0x37c336812702e2) (w 0xa412281c7135a 0xd6e0be8d0884fb 0x9f40c08af3051d 0x71c1ad80df037a)))))) (q (q (q (q (q (w 0x6c014805d048a 0x60e71081830d76 0x1b5a13eca7b0875 0x283c0e3827d0692) (w 0x2db4004428f848a 0xce6093812b0672 0x230c512896d0b29 0x1cf44e88bd70a9a)) (q (w 0x225c47288e70722 0xdbc15f828f0492 0xa3e00d83390692 0x91462082491be5) (w 0x69c6a081bd195e 0xe1c622817502e6 0xd2419c8171051e 0x71c13e8ae0851f))) (q (q (w 0x1aa41248245141e 0x71c2fe427d912e 0x23346fa8772857f 0x5cc0bf8a171186) (w 0x4ac0b88c9d19ee 0xafe45b82bf0402 0x24341c685d90cf9 0xe4c39d873f0ede)) (q (w 0xd6e53e843a8673 0x11fc24389e71185 0xd6c657816f0672 0x194c502811902e2) (w 0x92447288e7112e 0xafc12382450402 0x6c147827d116e 0x336213ece210306)))) (q (q (q (w 0xa3e657801b1932 0xafe4348cb905ad 0xce643a8aa7103d 0x32740bd86b304fd) (w 0xd6e507812b02e2 0xdbc704817b1c19 0x279c35985fd0d6a 0xd6c4ec8c1b02e2)) (q (w 0x34ac0d3828f038e 0x388413e801b195e 0x32bc6c341838306 0x216c710801b0306) (w 0x60e1fb84328037 0x2162147ca2d1c45 0x17aa1adc2ef09de 0x116458f439f9ba2))) (q (q (w 0x94e129868e8bb3 0x10bc0e48cd30955 0xf644a485208bfb 0x1486088877c87b3) (w 0x1a3e3f987eb061e 0x1b5e5c98ae31631 0x169a290c52115d5 0x131409d473f93e6)) (q (w 0x150c11281610332 0x11fc209827b1962 0x36320ccc0290e7e 0x5ac0b382fb00c2) (w 0x168c3a2894f0726 0x2044448887d069a 0xa41a4833d0332 0x6660148bd480c3))))) (q (q (q (q (w 0x4a46de86b90f9d 0x29b434581a704fe 0x72419e83971496 0x34fc02080610332) (w 0xb7c3fc844114de 0x90c124824705c2 0x101c023804513f2 0x28c26f80d70012)) (q (w 0xa4064894310b6 0x10bc426844307ee 0x666359830a80c3 0x21da112c0a3169d) (w 0x32b217dc8910a42 0x9246588a171242 0x21da19ec07f02b6 0x22421cbc8851a9a))) (q (q (w 0xd241cb852115c2 0xd1c19e807d044e 0x1aac0d380310c1e 0xb741728e0b0626) (w 0x386444942278052 0x131426082270252 0x11ac23286d710b6 0x11041238469128a)) (q (w 0x35c426802908fe 0xb941fb80c909be 0x101c201806105be 0x110c11280450082) (w 0x8962218225008e 0x1a2c04c85e10525 0x1ea4466811701e6 0xb8c42d85790a1a)))) (q (q (q (w 0x35c01482470dae 0x89e261844509be 0xb76593868b0615 0x9ec265854910fd) (w 0x1dec46181670a42 0xb7e3d887a9129e 0xa4c46285211109 0x1784355834705be)) (q (w 0x27e40f28bc310b6 0x11fc11382e105ba 0x111426f80d70052 0x119424b8caf0986) (w 0x1104234894508d6 0x18411283f7109a 0x110c0228047080e 0x18605180d70012))) (q (q (w 0xfcc28e84691a81 0x216c25985a5137e 0x7ec52888b717f6 0x28c23f80db1a52) (w 0x8962828061109a 0x32bc57184990759 0x89e2ef8a5109b2 0xa4e020804502b5)) (q (w 0xb7645f852110fd 0x91c2de82e11bdd 0x28c03084ab13f2 0x230a16fc225008e) (w 0x32c437b89f30826 0x1d6c17d433d809a 0x5840c383490d1e 0xb7c42d833d0526)))))))) (q (q (q (q (q (q (q (w 0x11fc1fb8041008a 0x3384426897f0052 0x8942fe84a5098a 0x230a030c0a300c2) (w 0xb7e44182938a42 0x8944b580610885 0x89659a85a880c3 0x14d217dc5331945)) (q (w 0x11fc17d853f0202 0x213445b8407075e 0x249a17dc06109c6 0x724026433d830e) (w 0x10bc0b38101067a 0x119621781c8872f 0xe343bb894f072d 0x33841d7847f116e))) (q (q (w 0xe5e25284ab098a 0x62c0ad803f13f1 0xc3c026810110b6 0x17f445b891502ce) (w 0x12942628ce108fe 0x14764cd830e8997 0xea450c873910b6 0x216c48a830e8a43)) (q (w 0x340468a4533916e 0x27e40e282451296 0xebc23f85210a66 0xf441cb84cb08ca) (w 0xbec25284ab0752 0x7c06d83af109a 0x2403084e30146 0x1860518061003e)))) (q (q (q (w 0x18c6028d1915b9 0x119c2348445097a 0x1bb206dc5790f52 0xbee54c8a371b5a) (w 0xbec06d8adb034d 0x16c190883302d6 0x16a437e85b301fe 0x119c29b86bd098a)) (q (w 0x268c4d584690276 0x374528844309b2 0x7c00b801d0006 0x213403080a301c6) (w 0x38c00f801d044e 0x16e35a80610146 0x294402d86b308f9 0x184071801f09b2))) (q (q (w 0xbee05184a70752 0x28f2190cd530bfd 0xc843458a570632 0x69415343218006) (w 0xe5e5c08a3f040a 0x4f42cb8ee516a5 0x1a2c17280f50632 0x6446f640f58d6e)) (q (w 0x17842ff831d01fe 0xc8442d839701ea 0x263c3a287a9119a 0x1aac2d485a30af2) (w 0xea426282fb08d6 0x7400184a714ea 0x2944222805b002e 0x2ea422185310a6e))))) (q (q (q (q (w 0x38c00f84d901ba 0xd0200bc0610146 0xb941a4868b0c86 0x1d0456e8c391106) (w 0x239c3fc88e11ab2 0x29741f586b7112e 0x126435583ad128a 0x136406e8ba9002e)) (q (w 0x7c221853714a2 0x5e03080a301c6 0x226a06ecf1b11e1 0x22aa07ac89319b6) (w 0x11fc47288cd09de 0x2944222805b116e 0x5c03080a301c6 0x38c00f801d044e))) (q (q (w 0x282200bc0610146 0xeac03080e3003e 0x5e0518017094a 0x16e3fa8ec50b2d) (w 0x4f616e8cb10b21 0x5a0adc18902b5 0x94c3fc4191926a 0x94e688816a844f)) (q (w 0x12ca16ec5bf0fed 0x89c43742fb90aa 0xbea18cc25305ba 0x216c16e8253044e) (w 0x225a113c5a90dfa 0x1adc12482538706 0x205c28088e5048a 0x1e1c06388cd039a)))) (q (q (q (w 0x111443780090af2 0x138c05182270882 0x6442038c1b1916 0x5c24e8061195e) (w 0x89c52e8db6844f 0x64420384950146 0x25142204191802e 0x12542718191044f)) (q (w 0x90a0c8c84d002e 0x32bc6488d751b56 0x7446d58c3e85bb 0xa4c57642dd85ba) (w 0x32440e8413d827a 0xcf409e801d1792 0x286422183f7008a 0x364220844505ba))) (q (q (w 0x18423f8c5d003a 0x131465780a3109a 0x137c27182770982 0x91a09ec191002e) (w 0xcf402641d19b56 0x87c441404d861e 0x134080816910de 0x74442d85a90dfa)) (q (w 0x28c426800301b2 0x138c13b84c1098a 0x5c09e819109be 0xeac655404d80c2) (w 0x5c26f84e304ee 0x1360c8804d027b 0x2e0209ec1910279 0x110c2868101008e)))))) (q (q (q (q (q (w 0x184051804d027a 0x136426801709c6 0x18c03685830e3d 0xcc46d885b10aa) (w 0x14342598727064a 0x19141a340338b46 0x2c6402383eb1786 0xcc56184410886)) (q (w 0x125c42684df044e 0x18400b84e3009a 0x110c1fb82de8067 0x21340c8803308fe) (w 0x288a019c01709c6 0x5c019819109c6 0x13652e8a508067 0x138c5118d910881))) (q (q (w 0x12ca09ec033002e 0x32bc4268c9101b6 0x110409d849710b6 0x5c27186bd0d6a) (w 0x18409e80030066 0x1ad40f28c3e81b7 0x4ec2338497195e 0x36c2218441008e)) (q (w 0x138c019813d0006 0x2fa200bc061002e 0x34c27180090b66 0x341a019c0170146) (w 0x276c0b880090a6e 0x28c01984ab0b66 0xce00b813b0982 0x28c030cd0d0011)))) (q (q (q (w 0xa942e98e7081b7 0x10c1f28a99048e 0x36c0958be91526 0x1abc35a85b302e2) (w 0x119c23480a30d7a 0xcc24c8497002e 0x2fa465540338276 0x4ec24c801708b6)) (q (w 0xebc11240db8b66 0x22dc23f80db027b 0x12aa06dc13b092e 0x28c0b880d3025e) (w 0x5c05189d50012 0x21da0c8c5b301b6 0x2a146ef87eb0b6e 0x30c45984aa843f))) (q (q (w 0x168c393821f017e 0x1ad442d80170146 0x1af406d819110de 0x11a409d84c10066) (w 0x5c427187d68067 0x29445ba8aa90882 0xce01980170146 0x32344058db51135)) (q (w 0xebc4ff873901b7 0x110455d8c430752 0x391c2fe8aa9094a 0x1ad435c88b70012) (w 0x30401480a30d5e 0x5c01980d501a2 0x5c423980da8323 0x2fa458383af13fe))))) (q (q (q (q (w 0x16cc45b800913aa 0x11a401486af0d6a 0x163c00b40db88ce 0x27240e28ab0843f) (w 0x36c0c84227848a 0xcc06080d101aa 0x90a019c0170146 0x328c25240db844e)) (q (w 0xeac53187388323 0x5c406d81910752 0x28c00485fd08e6 0x5c06a80d10066) (w 0xa4e57a88cc844f 0x2312152c743131e 0x380c6428b1b186e 0xa9444b82dd8722))) (q (q (w 0x85c35389ff088a 0x11fc02482030436 0x3542fe885b043e 0x1304261845f0146) (w 0x1e406080290066 0x251424c822702e2 0x22fa03cc0171c7a 0x1dec4c7827b15ea)) (q (w 0x225c16e873b0e86 0xa9622289ff142e 0x231a16fc0331199 0x1aac16f8cdb011e) (w 0x11fc03c83f7054a 0x17f4222885b043e 0xcc71e80a301aa 0x89c00b80c10052)))) (q (q (q (w 0x12aa03cc9450932 0x28c06a807913b6 0x1e600b89450982 0x34ec0b6888705bd) (w 0x111410f847f0d56 0x23e00b80c10066 0x1dec16e82731121 0xa4c3c887870e8a)) (q (w 0xebc04789ff142e 0x4040b7812d17d2 0xcc23f8e3d00f2 0x216c10f80c10052) (w 0x3542fe8445044e 0x64203cc0a3002e 0x1e450c84a5025a 0x5c06a80330146))) (q (q (w 0x23e527801680f3 0x273c0b6407980f2 0x4f4220416f839a 0x1e603c821f08fe) (w 0x89e2118bbf1825 0x734139c6b31a81 0x9cc0b64293888a 0x263c1498441075e)) (q (w 0x11fc39d87430ede 0x1042628cf4854b 0x10fc2528ce102e2 0xfca16ece471552) (w 0x1dbc23f86b31a76 0xd2416e82930f0e 0x1d412782a50722 0x2f9c45540758052))))))) (q (q (q (q (q (w 0xa4e23f844508d6 0x74c50b8bbf1d89 0x34ec0b6876f0f0e 0x11041d786ad0d66) (w 0x11fc1498e471552 0x1e410f80c10066 0x2c82149c017011e 0x101c2de81290956)) (q (w 0x5ba152c44313ee 0x18b415283af04e6 0x6441d48739088a 0x11cc4a080db034e) (w 0x11fc03a885b1296 0x87c06880c10066 0x35404785fd00f2 0x1d614980a3002e))) (q (q (w 0x22443568d9f1205 0xa423f83f7080e 0x11141d7816e81b7 0x13c406d843f0886) (w 0x11fc04780751016 0x87c00b80c10052 0x1d601988cd00f2 0x221a03cc53119c1)) (q (w 0x350452883f3088a 0x28c23f88b701be 0x33ba047c0750066 0xd24678854b02c2) (w 0x1e1c1c781cd0b2e 0x11402085790e76 0x13142608495081a 0x11042228a5d08ba)))) (q (q (q (w 0xb7c359808f09c6 0x5be355887481b7 0x1d406d86b30875 0x34c5ba40db912e) (w 0xce444e4191802e 0xafc21d8adf0d56 0x225210fc47f05ae 0x6c40aa8815167a)) (q (w 0x5bc21d421f843e 0x21a44388d4d15be 0x1b5423f821f10c6 0x5be2bc873b0b4a) (w 0x5bc10fcc3f10b5 0x5be00b80d300ea 0xfac4808a6302e1 0xb5a139cbc31922))) (q (q (w 0x584542854318b2 0xc7c04e8a6d198e 0x2a6413f819b10de 0x11144808a6f02e2) (w 0x331c20d427f892e 0x1f9c2bc81e10e76 0x27d413f885b0396 0x32bc31f84971632)) (q (w 0x2a5c36b81a904e6 0x1d401980a302de 0x11c00b84df01a6 0x101c02284030082) (w 0x36c16f83f70322 0x21bc129881682df 0x72e24c89450fce 0x1aac50c8bbf15e1))))) (q (q (w 0x72e22281cb094e 0x2740b083490d51 0x2a641138a190336 0x914671824900fa) (w 0x216c52b889702e2 0xcc220808f0396 0x5c00e807905be 0x36c05180df003e)) (w 0x5bc64e840d0a6e 0x7980ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,6491079259499060065926142006337546),(11,14161666206),(12,109962371203209),(13,69823362131476081516896302),(17,8301967166263631487121),(20,1581239),(22,995415378846400626),(25,15101223119),(27,100957481194278136622710854),(38,132505379922055),(39,936862535705043083),(42,8080619774019407945867),(45,106394770294026689950908432),(46,7896075761092322910347),(48,119860660158602),(58,14161666231),(59,68725987041360),(60,7785458356392107180184),(67,563014282167197776),(68,62871263855890825760309384),(70,86448526675474818955157523),(71,9150548946892564398177),(75,534854176828936409132123234440),(76,8855419042361449373723),(77,544750443698991235197847158899),(80,8338914727845095194738),(82,124255217016946),(85,8701381527835383251056709337325594),(91,139100906021032),(110,9298276029016866521177),(112,1540284404713799705),(115,4612122915974116999197),(121,136901748514995),(122,9150593972435423985728),(126,3691397158),(137,282277532887434866873424109578),(138,87421711769734),(139,9150666050926625734753),(142,1441248099435028536),(143,986405429805555859),(148,1117019163707097185),(156,4462669911486872350414054800654482),(157,123709286916303),(158,13355376722),(160,4612122915974116933661),(161,1116992773347090480),(162,4464634536726975152184),(164,131947905646671),(165,50583642456090),(166,846779546564911218),(170,8855473083357954695207),(171,7121285482350571135129),(173,66498041229166870657138828),(177,9150422813657874776121),(179,19193389082),(180,157232243359758),(181,19193389070),(182,1540279456911474758),(183,7933050325029560516760),(193,1504313881341321286),(194,9150598470542459920441),(198,5030631862445306618670890688716847),(200,118211661652106),(201,111225344729030250843201581),(204,1085493969067368582),(206,111234457600773039487164461),(207,222104838832168),(213,2176963526717933445159),(214,1396182411850997801),(215,299616249703458678612812840966),(219,6125540256393235927987932551790632),(220,100616656707630),(221,788223404620783751),(223,1121499123834757255),(225,824254950284402785),(228,102816619053134),(230,193520556769360),(232,981898531509231782),(233,193520556802136),(236,4612194978517769265211),(242,74962256293718162583183475),(243,1035927973074952206),(246,8523413677836462268531),(248,123155906297882),(250,1823983689688825871),(251,436899197539835933),(252,8855419053355559501905),(253,963884132261617799),(260,75264635327072511286788210),(261,4739071709001111392972596249646458043671896104),(263,9150404803109803728950),(269,131957301805227),(271,1035927981262946350),(272,5756032738067560767504),(273,594278926599015239825683587153),(274,5839142982),(280,69520835506133846053937167),(281,11142342363015744405542),(284,463901001343385614),(287,8523238035801391882410),(298,14316114619604186660881),(300,121510599196879),(310,132504104607790),(315,8043753311868605218931),(316,86447494099215538185011214),(317,1558296054712647754),(318,41210753635845696407498759588218298414),(321,6368825186185023938097789209231366),(323,1135043461982617789),(327,36573585126071831024336951),(328,1585320401323098192),(330,828762948898177171),(331,100617462112370),(333,102816485367922),(334,97318390079534),(335,8338910223695779127410),(336,100617327632498),(337,102816350888050),(339,819754100241612915),(340,188022394642502),(341,837769598262722675),(343,34456525938062699905761286),(344,34456636623030742931537938),(346,563016480385097753),(347,14020088496554242416693),(348,66499000698567076326113426),(352,1080987069696835676),(353,1017933926738862194),(354,103916131229862),(356,121508719665298),(365,1139531116342124698),(380,990912328638808198),(386,8043645193034236928064),(389,1117019166458962054),(390,1035928528602734689),(392,851283145722814619),(395,106115288629401),(396,708174246506736410902439256095),(404,292766415130648607),(408,1292566082363932698),(409,32438948806682),(411,102266326794375),(427,11585118260681968443421),(429,4464621025927757307959),(434,37478951172067865624117276),(436,106113543676043),(438,1139516821147566234),(440,1139513522210095258),(447,9298023808194401697969),(448,34759864332729216101974071),(449,35737819283481),(450,50029859676174),(454,188022327492678),(458,66527433523256),(462,1441257441995489335),(463,34155733486840923407417393),(466,36271058496239748084465688),(475,7261360160768925175141195976376392),(487,76170591758938246581190686),(492,8892299034010014236811),(494,230281330858954635311359008774),(496,542274563620424977696712343667),(497,127008157278374),(498,1035945575932190859),(502,534853270134576201759936684176),(504,2535598340524442603861469882122289),(505,188022394642514),(508,1873559573903409231),(509,6510313560),(510,3099404326940615180298),(511,7464233779847732961745848897241160),(516,121510666289355),(521,1558295504352788506),(527,15033139280),(529,111611974221965),(531,1396215947760984102),(532,6936818041062914310258),(533,124523824041332732282282032),(537,1504246261309063238),(538,1504246261309063182),(539,1504246261309030414),(541,1116998272919207993),(542,995409880751325339),(553,9298167922280885215325),(561,1085485721589465289),(566,1878120897555611674),(567,11812266030),(568,8892344068353730928655),(570,6899865994574192230514),(572,1080987069898670224),(573,1585329197751697487),(576,61960805954529962487791622),(580,123709622419609),(582,8117553800061971415155),(583,916177787583101432530488442964),(584,132502896558225),(587,118211795902578),(588,120410819158130),(590,120410953375858),(592,118211661160562),(593,120410684416114),(596,981901281160478835),(600,28110587807869520008265734),(601,253966),(603,1974368),(604,8043721782272227156106),(607,63228026224727),(611,10552465453950152597535),(612,8855504620655008465011),(616,127005875298350),(617,73752592536779443454320793),(619,68723839205405),(620,13893214406),(621,1585329197751664657),(622,563016481593032760),(633,62476251402708055010567876863376916520),(636,1837521980254421017),(637,157234122448925),(642,12282175626),(643,990912325216264306),(644,9187514494833447780466),(646,253978),(651,1121523314097250473),(653,8302025738900263403673),(654,981886983012212767),(660,36574175471427284195876889),(661,3758546994),(662,131945757810735),(663,66524144877593),(666,391858252255846426),(678,138548934844507),(680,1837521980522823709),(682,138542827675707),(684,1044962121572802695),(685,32946770778245046251094044),(686,37480131907821365445066780),(689,1139534415481421978),(696,8855301948774091194429),(697,1040455773166362759),(698,1139531116141191322),(699,14905261979072161218600),(700,413),(701,252231818252902426),(702,8855364983771751915550),(704,66528238829624),(705,8486322008206566809616),(706,37783396497502685851615297),(707,8080281956762583310425),(709,563013731606028348),(710,871585959134056323021737304151),(712,436899746758778906),(713,8486484176278274039822),(714,66196584758190690435940467),(715,193520556802128),(716,4543799551110257259754182165364767),(717,69823546729544850863652978),(718,100059920670745),(721,432),(722,420),(723,416),(724,428),(725,424),(726,1504253408134668358),(727,826972057088732343383112613958),(728,69823804902845404135481369),(731,35737886384145),(735,3154370577),(738,9150666047629634240600),(739,76472638732920062094139546),(741,108203104070562660382826534),(742,6510280784),(748,13577312604388260847633),(749,2535600817008984088950525611352104),(755,36573880323514957748928556),(756,106394327545113236149641296),(757,6510313552),(758,37783396483989687744757812),(760,91282754745888277596069926),(762,544999334170386520),(765,69823436013043914066174088),(768,986406529787338887),(769,563016481593065532),(772,14020088496555383291949),(773,4132561606655254822952),(774,901317066687058527838989058091),(777,1585333595798208599),(778,986391685037965471),(792,37783175028475312430604314),(793,8265123247396108304464),(795,120960977617035),(796,61146921975063847792725458119500890152),(798,13651113095329869389874),(800,134705409581170),(801,134704335839346),(802,124808731189362),(803,134155586912370),(804,134155586650226),(805,134154512908402),(806,1099002567986659442),(807,124258908258418),(813,986401580642582675),(814,931043344219167655751412285492),(815,1139547610090455154),(816,136905641074802),(817,136905640812658),(818,1139534964968824946),(819,1585333595798167632),(820,1135043461982617715),(821,76473265944736565080514675),(822,1080987069696835665),(835,1080990919330308294),(840,66524816007216),(847,563012080190840879),(848,1121499123901980838),(850,6936818045460759527558),(852,4362567728),(864,213856219643910),(865,1035945575932575878),(866,216055242899462),(867,33853797224871843798065196),(868,218254266155014),(869,213308745809960),(870,1585329197751664719),(871,222652312666118),(872,224851335921670),(873,224853617901608),(874,3449143),(876,1032495794575179479632694444058),(877,3547451),(878,436897548205686854),(881,1918668573440794230794),(883,3449113),(884,3514649),(885,27202970889757340920266758),(886,11812519982),(887,86744006640066846743830554),(888,3514653),(889,292766964886265882),(890,3383583),(893,9298086840444423774296),(894,3514655),(895,53332421509149),(896,32989308600346),(897,36270136028414079079350296),(898,26391433527334),(899,213310893555784),(900,3187043),(901,6107389983),(902,990912327095312498),(904,3099395317540793450536),(905,4381461043096104420541146531512456),(906,2398346971951317467174),(907,463901001410535438),(908,3547439),(909,96767426256942),(910,37481165033591828967596120),(911,767557280882864818791282458630),(912,2892087),(913,8265006121920630620221),(915,3547447),(916,36269877760486248263516184),(918,3350841),(919,3383611),(920,3416379),(922,13872496542762679066649),(923,106109382369305),(924,64685206127272410331078795),(928,68723839295536),(930,3547457),(931,53332421484570),(932,29058392078),(933,3318087),(934,3318099),(935,220457719136328),(936,222656742391880),(937,224306009833544),(938,8855446083207043825808),(939,48384350666783),(943,9150666051477992497287),(944,3481935),(945,3514703),(947,1135030266232520905),(948,6936818041063652671602),(949,1824024375511933004),(950,15975272216737939382303),(951,3383639),(952,2072672),(954,3514711),(956,1581168),(959,3514715),(960,106394622638973023098249308),(961,1139531116678127770),(962,106394622792125097779667036),(964,13024536289673212559420),(965,35738087718941),(966,544997681681326127),(967,9298276011422533255320),(969,252231819058208782),(971,3449191),(972,3481959),(973,56825306493165181198278796),(976,1085494518957662409),(977,4132561611054912176172),(979,1441187618846343197),(981,9150449851754554531870),(982,62126769537071),(983,1099002566443196530),(985,37783396411922745173442591),(986,3416435),(987,3449203),(989,1017928976990388338),(991,517290344743233387603466977292448157933625),(993,517946946456313882),(994,12617998483),(996,114363102224523),(997,544997684231733304),(1000,120410483581133),(1001,103371644061172647422779471),(1002,9298086840439994327101),(1004,12987070844371909402653),(1005,124259646742642),(1006,4243215057748501389391),(1007,100616522227758),(1010,1860102650487037983),(1011,1080969473349263407),(1015,871585959134110393705593700449),(1022,68725987016733),(1026,9150296712869919252510),(1031,1085487920612253835),(1037,37783396492990289057349692),(1038,7464540821922143351248998946431000),(1045,62128917250127),(1051,11584825526706189361181),(1057,65894057939193125468241998),(1058,120407261962393),(1067,100949475365906288218857546),(1068,4464621025927824416824),(1070,1080959577744744504),(1071,544997684231667760),(1075,9150548930945954291766),(1085,74961665939354409705373754),(1091,188572754444368),(1112,157235464626193),(1114,8486204891529866879067),(1128,127005875372078),(1133,1035930730847658123),(1137,75264155662188648540119154),(1140,869298093518168209),(1143,74962256293718160435380270),(1145,4239479217460481894408915371786376),(1146,13893189833),(1147,11142342353119804121105),(1148,1139531114798792861),(1149,157235464757279),(1150,7626800101776549316084055187292256),(1151,9150621011629736509529),(1154,2398346971400487780369),(1155,9150666047626010296409),(1156,5906292806),(1157,126457662332999),(1158,3449209),(1159,11811536935),(1160,8264979067335235330075),(1161,119311441690777),(1163,436897547735523354),(1164,1540287703248683087),(1165,1585320401054597151),(1166,13872496542763753201752),(1167,2892063),(1169,8523382168583667310797),(1170,3088695),(1172,4169319980767075622929),(1173,7600923302829278887953),(1174,1974396),(1175,120407194837137),(1176,79172421296209),(1177,8855148803293056737310),(1179,1441218405574451217),(1180,9150666051479267770566),(1181,16375767154),(1182,990912328974811250),(1183,119311240388806),(1186,116562259992721),(1187,71334740879533037279838348),(1189,132503433502889),(1190,120960977658003),(1191,3547423),(1192,4575283473772280610860),(1193,4575283467173063131176),(1194,11142297321521979711530),(1195,1441214007528063023),(1196,8855419025868775497821),(1197,11806956639300933394492),(1198,846779546564870258),(1199,1855545175393804336),(1200,100615582793866),(1201,10738720915),(1202,12322785372643577421855),(1203,1855588607713574967),(1204,7121285486749087408281),(1205,120410416398475),(1206,120410349199507),(1207,4464621025927287545903),(1208,1288061931101593614),(1209,1044962120431952007),(1210,842271545871089778),(1211,123708951281809),(1212,11437526296992653131814),(1213,8302021240799134081227),(1214,8080516178031825715357),(1215,117658348617867),(1216,842272098110136459),(1217,1044962122311065775),(1218,6125540257300004097690147737665578),(1219,58035412769258448464633883),(1220,11745411121),(1221,6936818045462168944774),(1222,66196436693305054948745230),(1223,3514721),(1224,2892097),(1225,188029843734615),(1226,517249968773450285720801619279105248075823),(1227,4612208486566060326960),(1228,707150362641645626),(1230,102814874558598),(1231,2080587790),(1232,12618090917005437362255),(1233,1013431426891784399),(1234,381),(1235,986407080079966322),(1236,3481903),(1239,120407194820742),(1240,3383607),(1241,1974392),(1242,11843354666614263267366),(1243,176475374805030),(1244,34155733468823776118898735),(1245,11409866798),(1246,7674629255016312029320),(1247,3449175),(1248,230281935322067132098109628426),(1249,396364600662286362),(1250,2547999),(1251,963870386419884166),(1252,96768768712843),(1253,139103053766856),(1254,9150593984536427307062),(1256,3416445),(1257,9150593972441799458873),(1258,102815075917963),(1259,11806479219254303776797),(1260,102815008776326),(1262,72844680538322124993282214),(1263,9334894775044209459368),(1264,103366643826827),(1265,990912328102273183),(1266,194068164870192),(1267,986403780940742794),(1268,103371201321342812893675584),(1269,986402131471908998),(1270,842273747645841542),(1271,986404330764066950),(1272,309519165554836406650746077233),(1275,1044962120432017583),(1276,127005875364010),(1277,1139513522008613021),(1278,106109382369367),(1279,1135012671697158205),(1280,12987377091345593851933),(1282,138548934615101),(1283,13208413754460270542886),(1285,66196252509633430609363084),(1286,8265123215508995563547),(1288,614085060385566118166249226354),(1289,1040455771018895529),(1290,9150593986731289845789),(1291,1135030266030686301),(1292,1080987070167130256),(1293,127007553347719),(1294,11408908334),(1295,13872514559911175979064),(1296,4464634536726975143992),(1297,119860660584586),(1298,986391134678147211),(1299,139101106733120),(1300,8486484158686758821927),(1301,227055057428550),(1303,118208171425926),(1304,118210050777247),(1305,13893156945),(1306,63779392602162),(1307,102816753819802),(1308,9150593986729276547159),(1309,4543735167950094162212434165039134),(1311,842270998531358858),(1312,8782565635006665274859172003045405),(1313,115456573587507),(1314,14020088509751603503133),(1315,105561236906039),(1316,136352327213111),(1318,100615985381510),(1319,12282224778),(1320,13960339591),(1321,13651153631026661179442),(1322,1040455772025577647),(1323,102266326794378),(1324,1116976274834137143),(1325,11806479192865622056977),(1326,132505379938511),(1327,6530917609998975705237),(1328,1441288233086795824),(1330,7626800098753644282063944331755574),(1331,1139531116342493384),(1332,986406529451647123),(1333,990912328639144083),(1334,12685009069),(1336,11585073225236054728730),(1337,11812552750),(1339,132505044328583),(1340,1103481976277581939),(1342,10671562890),(1343,76169411036724690083463324),(1344,5111736710019457214804648511569964),(1345,126447528566823),(1347,75262532168530987465097330),(1348,63475689912756135013843058),(1349,986406529451376754),(1350,127008023109834),(1351,517964540790104090),(1352,1013431426891849943),(1354,121510599155912),(1355,127008023118031),(1356,1080969475833340048),(1357,132503030800430),(1358,37782510824074425779068954),(1359,7505115550092362133623752429551632),(1360,871584747920597225230045929530),(1361,123709890977992),(1362,13872496542762007986201),(1364,114363102093451),(1365,990912328974688403),(1366,8486466158037782855851),(1367,58337054090517623562469515),(1369,9298068826046585380957),(1370,842273747041992818),(1371,8264961052934981230617),(1372,869297544030929050),(1373,123705729695889),(1374,9039899997201130422428),(1375,977398780709625990),(1376,1414190210337841178),(1378,1842040971433844776),(1379,1017933926604423282),(1380,56829040619356262716908178265109618713),(1381,8855364976076176875535),(1382,1044962122311065646),(1383,5301985311),(1384,120410617782426),(1385,157236001497114),(1386,1017928977057505394),(1387,132503232192558),(1388,79170139054095),(1390,4362534960),(1391,563003285842837578),(1392,4362567736),(1394,990912328639299788),(1395,9334894775043940933771),(1396,1441220604597829661),(1397,157236270161951),(1399,792356586808465621361402019936),(1400,9298122869241979609168),(1402,106394770266968805148909648),(1403,3579082731499056414746),(1404,544999332492271641),(1405,9334894770645156020338),(1406,3209985700644520189978),(1407,911193692718559914615343013959),(1408,1085494518957400233),(1409,1585333595798102089),(1410,1396182408629633049),(1411,87971601817739),(1412,170436315250743),(1413,7600743172037384085561),(1414,68725987041368),(1415,103916399558813),(1416,62129386946608),(1417,9150512907648506642489),(1418,118761685926023),(1419,1945617168411000880),(1421,8855446079355061403737),(1422,1540297598853333017),(1424,1121520564311597170),(1425,8560329705974331457736),(1426,1040455772629491847),(1428,1121511768218574962),(1429,102815948218414),(1430,8043708259925788049435),(1431,869297544366366874),(1432,9298276030116244635762),(1433,8486466157489234174016),(1435,986403780672577675),(1436,1040450275608510671),(1437,554661820739554943554306932761),(1439,1585335794821455960),(1440,96768365748270),(1441,869297543829495962),(1442,9003029041347177382002),(1443,1080969475833340078),(1444,186368428949510),(1445,106115422871725),(1446,102815008759953),(1448,14429905034),(1449,9298023790046486437952),(1450,8043708243432174264408),(1451,1040451924674601105),(1452,950359589014364275),(1453,990912328639283339),(1454,1585329197751697425),(1455,43433863667738),(1456,940872213068901044927098134600),(1457,869298643475431581),(1458,37783101318056363772248104),(1459,30830486416546749686562822),(1460,127008760471591),(1461,4192877687674215211631825992392432482469347382),(1462,127005338452103),(1463,14905532197248960987176),(1464,106115557032093),(1465,136343804370992),(1466,14161100934),(1467,91267048939569),(1468,1842004685268148230),(1469,127008761258150),(1470,9150449853955188408377),(1471,102260688543771),(1472,6899902032168378056819),(1473,9298276029012705771609),(1474,1837521980254511180),(1475,14429659274),(1476,132503030833198),(1477,127558852821063),(1478,68725986951197),(1479,4612208486566060326968),(1480,56630755123279),(1482,13577366650333038387277),(1483,8523377665534265466995),(1484,120409073909919),(1485,66499000716595771708375155),(1486,842274297670320242),(1487,121510733349021),(1488,12618090908207934595091),(1489,136903762043084),(1490,1121523315976560841),(1491,8560329705974532849870),(1493,1441220604597854264),(1494,1441220604597854256),(1495,114852565058365539849044017),(1496,56831271429370115420857680558029373471),(1497,119859249930267),(1498,136901614297260),(1499,1017933924859535474),(1500,1017931725836279922),(1501,846779546565034098),(1502,1121511768487010418),(1503,87421711761553),(1504,12987642854858214482017),(1505,1044962122311327951),(1506,8117553798412234236019),(1507,9039899958162292932664),(1508,6899902034917157068915),(1509,391858252255846414),(1510,1121530463204868153),(1511,87421443260554),(1512,8338770595064497520754),(1513,126458200129735),(1515,14020088512500852293692),(1516,1842034374364004401),(1517,9150666030035837517881),(1518,58491792259051911386025608731108286490),(1519,127006881923177),(1520,36272091640011414164799540),(1521,1121520566325100658),(1522,1121520566459342962),(1523,8264825971336050040848),(1525,851282596369686674),(1526,842266599142613106),(1527,1292646899019087959),(1528,990912328840200339),(1529,1040455772629557383),(1530,990912325082046578),(1531,1044962121035858055),(1532,9150666051479267909830),(1533,102266863739015),(1534,9150666037730405523548),(1535,986372987299758167),(1536,127007553347785),(1537,1540294300586934359),(1539,37783396492985339442855992),(1540,119854485659731),(1541,972895731106570441),(1542,8080646800015688802418),(1543,436884902009831455),(1544,6937208072123024176724667607556183),(1545,111611974123661),(1546,9298194926832661831741),(1547,12765583798204147130397),(1548,11806479223652350386231),(1550,124806382346375),(1551,9297978754050212732982),(1552,57128644878783260614418486),(1553,1441220608355999797),(1554,14020966716625669070901),(1555,1747432393037717551),(1556,1824007878944710662),(1557,123709890822301),(1558,1441187618846318617),(1559,1819489987075645487),(1560,856729468851422472749632340027),(1561,102816485294234),(1562,986394433816969373),(1564,62126769537041),(1565,9298140911124588765262),(1566,981904030141407378),(1567,1035927981598785670),(1568,1085494518957334697),(1569,123705729720474),(1570,123707608785053),(1571,986401578427768970),(1572,869297544567799922),(1573,846779544618819698),(1574,7121271971551621914777),(1575,8855364983772758269967),(1576,1121520564580032626),(1577,846779546028318867),(1578,954877484105040007),(1579,1040448076048335047),(1581,1139531116342476954),(1583,1950085030084952078),(1584,13577731441902855397424),(1585,8080637785666051260531),(1586,842273747042099354),(1587,1085491219147350155),(1588,12013617286),(1589,8486340043504388104326),(1590,8338874179505261527154),(1591,102266326794395),(1592,1017933926738837618),(1593,68312389450507019835555954),(1594,96723363809152957745594416),(1595,76171477238698530349047922),(1596,120410416431258),(1597,8855473096552094556231),(1598,8855365002463449587776),(1599,8855274878243026100282),(1600,8523413684433464967302),(1601,7121276466353612619912),(1603,58337570698438026057629811),(1604,4243016879570935865370),(1605,1040455773166624934),(1606,1080959577744744508),(1607,571996610391708740530277302411),(1608,69823804979453883109982342),(1609,15054128499941815550031),(1610,11437499272096421175334),(1611,1044962121573064870),(1613,117279825469335655615569980),(1614,117659959230603),(1615,8523224525001234464906),(1616,6368961361402918594352950725189678),(1617,120410416038027),(1618,8486511180284925698087),(1619,8486484172436829233322),(1620,6789226065277897228334),(1623,1859699),(1624,8043618172539943247899),(1625,7600923335263932358715),(1626,927828394320977935),(1627,1288082823701585949),(1628,8043645190834743615543),(1629,106394622792065170369339409),(1630,123323420545417065324077085),(1631,7600896314770914394139),(1632,8855274911783164182555),(1633,8264843959344266731547),(1634,8154429267762761384050),(1636,7600923336362504347663),(1637,986391134678106271),(1638,96723216019005593306497079),(1639,6936818041062712983666),(1640,102816149790893),(1641,8080637788417044865139),(1642,121510196109427),(1643,1080972771884539985),(1644,8523413693231168536710),(1645,66526963753040),(1646,102816753819818),(1647,842274846889312426),(1650,1044962120431878259),(1651,136901614207129),(1652,869297544567668850),(1653,1134992874514653275),(1654,102815948431406),(1656,9150566928848098377817),(1657,53332220174353),(1659,986391685037899935),(1660,56826413437437135541125235),(1661,1135026963334570077),(1662,1499200),(1663,76171477238713925323776114),(1665,98967926169768),(1666,101716906614955),(1669,100617126207534),(1670,119860660093063),(1671,1040445877024604298),(1673,127005405601927),(1674,8892371076209278574706),(1675,103372308143962051557654615),(1676,9150449851753615007760),(1677,12416573609),(1678,13577348635934797389872),(1679,111225640025577860217970735),(1680,1139531114798727325),(1681,343),(1682,990912328639144093),(1683,53198934889711963091337350),(1684,136903090692231),(1685,1121523315976298665),(1686,76171182081785596146622511),(1687,235851150450770),(1688,3209985700644520189966),(1689,9150548933144977547322),(1690,13872496542763753201720),(1691,100615985447050),(1692,93466072195121),(1693,1117015863091470423),(1694,1540279456911474719),(1696,1117015867252736089),(1697,7896134288640320413774),(1698,118209782038662),(1699,1049459124130234482),(1700,106394327572154627270574144),(1701,123159664853081),(1702,62126769504303),(1703,37783396411922746918314044),(1704,4462655056206179551408873255616652),(1706,119860660609162),(1707,1022416083205062823),(1708,105562780868657),(1709,9298167934925336166493),(1710,896308694488260742),(1711,8855364996965891448886),(1712,1085494518957351078),(1713,136355549855849),(1714,65288783476248604570755208),(1715,157236001497102),(1716,28723388447),(1717,23575750664013640577925126),(1718,15503999111),(1719,9150666051479267565703),(1720,4612208486566060294173),(1721,120410617364573),(1724,9298086833846011830353),(1725,8523413693780991590574),(1726,9298194954321929101383),(1727,8486484176286797348998),(1728,8486511163792654278743),(1729,96768768565387),(1730,74962256293718160435437736),(1731,8523413693231168676015),(1733,118208171581585),(1735,986394433817034909),(1737,986407080079450226),(1738,6107160595),(1739,11806479223652350386201),(1740,1022437525493801114),(1741,103371422700298190545748056),(1742,563012082338488349),(1744,981871590655615114),(1745,1540297598853234713),(1746,544759813722733562251997175974),(1747,824257699667894444),(1748,4132561606655254863912),(1749,119860660584619),(1751,69521278372141447976935558),(1752,33853797224876791600390188),(1753,842273747646120104),(1756,7859263338288086687922),(1757,9150404784419448447030),(1759,1099002568590942322),(1760,842274297670066290),(1761,990912328102273181),(1762,132502896590993),(1763,842269348257161350),(1764,563012080190840849),(1765,100616052662429),(1766,846779546565165170),(1767,1098993770350174322),(1768,34155733450810477121011761),(1769,5608458778880814489624),(1770,846779546565165203),(1771,9150449851754151903256),(1772,1040432681274720431),(1773,1747449987975569480),(1774,8080642291464701821042),(1775,1396179110363332663),(1776,7600878292668978028559),(1777,986406527370879090),(1778,132506252337354),(1779,8486430115490425069607),(1780,8855301948774091194416),(1781,102262299353139),(1783,8338910223695174844530),(1784,35738154885145),(1786,136354474958935),(1787,100063276130355),(1788,9150620988537844391975),(1789,120409476554909),(1790,34155733482339522803359800),(1791,74961665939322517894914128),(1792,8855446074959296397370),(1793,1441214007528095791),(1794,63225878478903),(1795,4464621029226963460152),(1799,623996741244247920398138277975),(1800,6899902034917492613235),(1801,11142869348493644128270),(1802,67706930267882242980970543),(1803,102816485187731),(1805,11409891374),(1806,9298276029017134923869),(1807,1824026575072108616),(1809,1441218405574606903),(1810,98967926202513),(1811,1837537373954220104),(1812,6863017558368784269427),(1813,127005875372207),(1814,36271648864101102483046444),(1818,9150666051479267565734),(1819,1842038771873669164),(1820,102815008792721),(1821,12987070839973862924305),(1822,87421711687819),(1825,716158662213771398),(1826,138546586230899),(1828,4132561611054912176177),(1829,1751932692720738310),(1833,117657945710681),(1834,123709756661965),(1835,96768768688167),(1837,64684246675880554179764358),(1841,13209463093723271061542),(1844,9298140903428007329856),(1845,9150404801458388541468),(1846,136345952133207),(1848,9298276030114096889970),(1849,11806461178466844139537),(1853,100063678832697),(1854,76169411027718040785748122),(1856,102816619585650),(1857,128105185640494),(1858,96768433111086),(1860,102816149495854),(1861,14020088509750865256508),(1864,842267148361449518),(1865,102815948292142),(1866,113252852031503),(1870,106114953125934),(1872,235851082883086),(1874,14942272553111431372815),(1879,127005875322926),(1883,240188477950899200426019979293),(1886,2914878330610391531537),(1888,96723215973965195295293487),(1889,7600923328665922953231),(1890,9298140877039728304144),(1891,9298239962829606625341),(1894,34155733486838174628380719),(1900,299606879753503327853501440057),(1902,12027736552154121953286),(1906,96723363809133160428929071),(1907,37782510950181813489213480),(1909,75263159371343042257780872),(1911,14353179240691772743718),(1914,113643491624268673533354039),(1916,131947905556559),(1917,131955220553809),(1919,106114751733806),(1920,138553095626845),(1923,2072688),(1927,7600896314764337471503),(1928,12282175574),(1929,869295894763380881),(1938,9298275989428407902297),(1939,9298275991627162722397),(1940,9298086840441269624910),(1941,8154384211972057038987),(1946,465519862336850895076083253388),(1947,1581176),(1948,9150593952648576835612),(1953,1581180),(1956,9150666047630171045977),(1957,4169401058206564343878),(1958,9150593984536695742522),(1960,14429904920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2761d584010949 0x1e6051816f00f2 0x1acc019808f1199 0x36e50c8440811f) (w 0x37c00f8033011e 0x382047c0a300ea 0x205c49884f1110e 0x13445b88cd11c2)) (q (w 0x14dc0b88181011e 0x37c64e809d081a 0x1d401980a308fe 0x27ba026c01700f2) (w 0x2222047c01701a6 0x207440c40e19862 0x41c209416f8e6a 0x72e45f882f10fe))) (q (q (w 0x230a070c16f01c1 0x3843558a1704f6 0x19241a386510396 0x24342d4877f0b7a) (w 0x3862bc87a90b4a 0x32940d888b504f5 0x38414082d91452 0x169436a85a90efe)) (q (w 0x208c2a58b5c81c3 0x21ac43887e910d2 0x216c4c780e102df 0x72a070cc3f0b52) (w 0xd0c2d485eb0efe 0x11143588399142e 0x6040bb80e1152e 0x644022804702e2)))) (q (q (q (w 0x1d4019847f0d76 0x138c13b80d307ee 0x1e4026808f09be 0x1aec06d4075802e) (w 0x103402281710302 0xcc04780750756 0x134271801700f2 0x16843558dfe809b)) (q (w 0x11142f54075942e 0xfcc220807500f3 0x8944668775075e 0x5c40b9847f0b52) (w 0x103402288b70066 0x5c02680c3013a 0x13405f89eb0146 0x2c1a00bc0170146))) (q (q (w 0x11fc112403382e6 0x110c27188b7075e 0x109c4414017802e 0x136425883d0362) (w 0x1b542d486fd0632 0xfb43e440758b4a 0x27841a18cf9054e 0xc09080d90312)) (q (w 0x355423e408f86d6 0x2400f8a5109b2 0x36c047807481b7 0x2203ac0171672) (w 0x1d406dc0d306d2 0x220c6fb832c80eb 0x11c3aa815f0692 0x31ac0c481f3007e))))) (q (q (q (q (w 0xc04780d9187e 0x1d442d80db00c2 0x5c59c85a30db6 0x1fc0f18c4c80c3) (w 0xfc0c4826b048a 0x1eea03ac1fd062e 0x30fc2de807500c2 0xc0148b3911b6)) (q (w 0x24fa030c6bd002e 0x18203ac4e10a16 0x11c35d88f500aa 0xa403a8b39187e) (w 0x1502030c0170006 0x139206dc4070246 0x28440ac40e1802e 0x16f43dd417782b6))) (q (q (w 0x62401481768303 0x1b5428e804c82ef 0x444644404d8b4a 0x212c43688c11102) (w 0x221450388888323 0x6c416c82890d6e 0x1e5c36a819110de 0x1e6a0e5c0290b4a)) (q (w 0xe84025834314be 0x23c09088e919f2 0x216c0c481cb06d6 0x36c59c8061075e) (w 0xc07180d9002e 0x13340af40618052 0x16f401f86471662 0x23e1b581210686)))) (q (q (q (w 0x2c433787130c95 0x57c0ac84cf01da 0x1ac4047818081b7 0xa459c81890d6e) (w 0x38435d8061002e 0xa400180e301b2 0x23e2de864c80c3 0x364071807500c1)) (q (w 0x4e2030c0290006 0x1fc212827516c6 0x48c0298f130102 0xdec30841818242) (w 0x72e09c842d06fa 0x72c2a182911199 0x19b423c85a9131e 0x1f0c4cf883e8397))) (q (q (w 0x139c0e541e1996a 0x48c02280530397 0x143c0c481810242 0x143c0e541819226) (w 0x282c0ad8513152a 0x14c0c4815906d6 0x9d404441cb9226 0xde41bd81a70396)) (q (w 0x14c0c0815911e6 0x3c407d80f91226 0xc06c818901c6 0x10da044c0610052) (w 0x7842d48b2d0ec6 0x13941d786ed196a 0x7a4336886f01e3 0x12a407f802503c6)))))) (q (q (q (q (q (w 0xb46158317034e 0xd241bc836b06f6 0x14c505815902b6 0x62401483a70756) (w 0xfc0268e8481f3 0x138c2608ce502b6 0x239a026c0f10052 0x1d8c46684371086)) (q (w 0x90442d8cb50b52 0x16d4272803f075e 0x134016849702ee 0x11dc1d6818910de) (w 0x1adc03080e301f2 0xa400180d90112 0x12545cf8b5a809b 0xdf435e866d009a))) (q (q (w 0xeb44b483a10692 0x940f781e303d2 0x22407c81890056 0x36407b80e300c2) (w 0xb32015c0290006 0x269c155856f0cd2 0x1d9a026c029190e 0x331402686b10d7a)) (q (w 0xea41f38c130d6e 0x6240ae8159005e 0x14401f81a70096 0x3dc0158b7102b2) (w 0xc06c818901c6 0xae04480610052 0xac07f8aaf062d 0xa400180d90312)))) (q (q (q (w 0x1c5c437402b8112 0x79a026cb970322 0x3c642d8caf191e 0x3c4639859b0b79) (w 0x12421084091686 0x3c4c42d815f196a 0xa412f8051042a 0x1460c483a10492)) (q (w 0xb6c02086b701b5 0x12745458de31686 0x3c207cc1890052 0x14fa078c029080a) (w 0x80c02440fb82a6 0x363c07880fb02a7 0x92405980f9054e 0xe8405881a704ca))) (q (q (w 0x3c6014818901de 0x3e60298f2b02bd 0xd0c07c804d0759 0x168c38c823503e6) (w 0x8da026c1890052 0x1d8c38c84371bce 0xebc1e085a90b46 0x11e433683ad07ea)) (q (w 0xb40af86bd00a6 0x216c65a80f1009a 0x69c47481eb04ca 0x38c1d0824900a2) (w 0x3bc04480610312 0xac05980b101da 0x136014800301b2 0x1fe40aa822b11ed))))) (q (q (q (q (w 0x32d42f88e13109a 0x216c01485a30e32 0x1441e085fa80a3 0x14635e847916e2) (w 0x228a029c40502a5 0x1d8c47384351086 0x80c02483f70b52 0x14c336885b196a)) (q (w 0xdf435e8051075a 0x39c2024c36b06f6 0x21bc16c85bd1bd6 0x1adc2d286d50352) (w 0x1241328245037a 0x3b405880b302a2 0x2dc407180610112 0x2fac015800301b2))) (q (q (w 0x1341b5837d0052 0x12413a807e8093 0x3b40268b7102a2 0xc06c81890056) (w 0x267c426402b8052 0x8f4024c85b196a 0x3fc01281e303d2 0xdec5b88147062e)) (q (w 0x9602181010312 0x23a41d082650091 0x13608081890636 0x2c401787670271) (w 0x69c35e86b11aca 0xc121825f062e 0x1334334402f8312 0x4e401682ab059a)))) (q (q (q (w 0x9c41cd80ed034e 0xf40c480850102 0x48c0908025009a 0x36403080890056) (w 0x1adc014800301c6 0x35940d340518d62 0x6241d08f1300f6 0x14c07b8c8280a7)) (q (w 0x13401e818900a2 0x184044802b004a 0xf6014800301b2 0x13401e802f0091) (w 0x48c0908043004a 0x364044802b0202 0x1aec03080290006 0x168c1188c5e804b))) (q (q (w 0x2d24249402b8e0a 0x2e4411284af0126 0x143401a806f076a 0xf74075402f8966) (w 0x1a8201ec41701d2 0x2ce2024c309003a 0x1465d1804d802e 0x14e689862f1435)) (q (w 0x24ea030c3c7127d 0x9a4122407b8ca2 0x2061a7883680ff 0x2163a289890725) (w 0x12602481bf034d 0x5a2044c58915c9 0x1fa071c06b021e 0x344721407f837a))))))) (q (q (q (q (q (q (w 0x2b8467e40ed8196 0xd244ce8dc105ca 0x98411e40ef9b9a 0x3de12e8adc81e3) (w 0x59a07cc50107f5 0x12c41f940fb8662 0xb5c01a82ae8273 0x1c9c5698d6705b2)) (q (w 0x10a43914147929e 0x21c20a8c34911aa 0x21c20a9cd4d0a56 0x56647588990d22) (w 0xebc1e28757116d 0x1341f78bc282b7 0x17342a581f882ef 0x2f6c570418187f6))) (q (q (w 0x6462bc873b1c06 0x6fe4548b131a99 0x275c4448c451cd5 0x72e35788f10d3e) (w 0x112c23d84b50415 0xbac0e589d30b8a 0x2b3c3d5886f0f1a 0x263c2d58d4d0566)) (q (w 0x6442bc873b0b52 0xb5a0e5c389037e 0x72c438815517b6 0x72e1c485a50daa) (w 0x12cc0f0c22f05ad 0x169434886d503c7 0xe245ed88eb10e2 0x1b4117814683cf)))) (q (q (q (w 0x7a625985a315ba 0x7be0b58ea502cd 0xd4085801316cd 0x12cc286822509da) (w 0x1652101c487097e 0x376442d420b8146 0x8ae518885a844f 0x1134118c4f10399)) (q (w 0xb544e28166847b 0x94e1e28bf88483 0x986026851503c9 0x9a644c857115c1) (w 0x1c0437e822d12e1 0x221442785a91bd2 0x213a135c571106a 0x1e7c2f742718a1a))) (q (q (w 0x9c6660827084e7 0x233c58d895903a5 0x168c39382d684eb 0x21c442d815504ef) (w 0x3be0778ab484f7 0x9fe2c08a430a55 0x32c2148c1271895 0x1c012429382ca)) (q (w 0x5361f0814c804b 0x371a02ec02900b9 0x28c413e42a58006 0xaae03686d084fb) (w 0xabe203812d18f1 0xe3215fc1671099 0x11fc2038443075e 0x12742d289bf116e))))) (q (q (q (q (w 0xe441958234859b 0x1bf43a2871902d2 0x23d20b4c5a90b46 0x109455442dd880e) (w 0xb3415780070572 0x328c091842f0392 0xeb42de87da85bf 0x48c15c82dd05be)) (q (w 0x72465182cd000e 0x224a16fc2af085e 0x263c39d859712b6 0x220c19787330e5e) (w 0x2a8c2a1810111c2 0x11140148a6713fe 0xeb4266864b0502 0x101c16f843f084a))) (q (q (w 0x1c09182b905ba 0xb34157842f0392 0x241444b42b99946 0xae4407884d0ff2) (w 0x27fc16f89f910b6 0x48c16682dd14ce 0xabc65181010086 0xa4203842f0392)) (q (w 0x914316843e855f 0x26ca15cc1c51306 0x1d0c4c781cd09de 0x233422288b714b6) (w 0x225c6f2843f151a 0xae442d88e70052 0x220c20382af195e 0x25aa15cc80f0ff2)))) (q (q (q (w 0x334c15c42cd878a 0x318a15cc2af059a 0x101c00384d507ca 0x1aa444b42cd855e) (w 0x7c4661887e85bb 0x1acc79341f19092 0xb7e001830d0bd6 0x15416f80d503e1)) (q (w 0x10fc2228a5d092a 0xb3445b84631bca 0x31e202ac4070572 0x15620380550266) (w 0x360c0f8c24905b9 0x1eb413542b98052 0x216c096810100aa 0x33f401489ff0572))) (q (q (w 0x48c65140559946 0x4cc651405580aa 0x139202ac0550573 0x272c1dd843d07d2) (w 0x5c29c42cd99aa 0x1541578407059a 0x19e447242af9946 0x1dd46a68b1102da)) (q (w 0x23842d480f51a72 0x111435686ab0d5e 0x22dc021885b0052 0x14e422183af08fe) (w 0x328c20382af00aa 0x272a157cca31552 0x15420382af11ea 0x220c3c5883280ab)))))) (q (q (q (q (q (w 0x48c6c18249112e 0xa415c805518f2 0x6840e74055880e 0x1eac51d8850839f) (w 0x220c60c88e4855f 0xae6473886f112e 0x3a842d442cd8e8a 0x20845c6885285bf)) (q (w 0x2841f242fb9092 0x15465181330b7a 0xc5e02a886e861f 0xd3c1ab8f43112d) (w 0x220c41982890f86 0xc3c2d186db062e 0x328c09981230202 0xc3e651812d109a))) (q (q (w 0x4b402a8a8d138d 0xc3c65184070006 0xc3e080850c80ab 0x16b427684e90ab9) (w 0x16ac3b085eb1236 0xaa218bc5790f0e 0x127429e43198862 0xc865dc80a0863f)) (q (w 0x19e12780670469 0x2572195c34915c1 0x105c25843319b82 0x18d416a433987aa) (w 0x200219ec2ef0cfe 0x295c42d435796ba 0xd7c17e86ca86d3 0x1cec61186a915ba)))) (q (q (q (w 0x3304135437d8af2 0xcb401c832e84d7 0xd54560869c8073 0xe5e00e8008865f) (w 0x263218ec31d1dd5 0xe6e03883998896 0x73e10381cf14ad 0x81e1b08a9d0d51)) (q (w 0xeae40c8c7b1b45 0x1f045828b690d01 0xaa43bb876f0e4e 0xbcc65785b1075e) (w 0x175c2f0839487a3 0xf7665782d70352 0x26c43e08e450cfd 0xf7635882f307ba))) (q (q (w 0x1b3415983df1c59 0x1cec3c383910726 0xfa6179824087c3 0x1aa21f5c73b14c1) (w 0xfec2f58c0f0156 0x32bc2ef40ab9ad2 0x188c10983e087db 0x1d2458b43e18c4a)) (q (w 0x1b046ed43ef84a2 0x10cc21a801307ae 0xfd6071810b0a4e 0x2be2202c54917ad) (w 0x6c416b44098a02 0xb1c15e864a8827 0xb1e3af885a857b 0x2220dcca505ad))))) (q (q (q (q (w 0x180a210c0bd004a 0x1d4026436386c6 0x109e2de8b3080eb 0x10ce1228d05048d) (w 0x216a21ac4e70099 0x395c42d44379b8a 0x116e3a285a2887b 0x19ea22ec1d50e05)) (q (w 0x389442d445f8ca6 0x1196137885a88c7 0x353c612844917c1 0x1dc5868e8b0c62) (w 0x27443a383510a92 0x11262bc873b0b4e 0x119e0d18b471a4d 0x11ce05f80b91c85))) (q (q (w 0xc50d83c90971 0x11e622088a688ef 0x77e0ef81eb0bb9 0x239427780c3116d) (w 0x152c1fd81eb8d6e 0x211446184731066 0x154004447382fa 0x2fc3568f010172)) (q (w 0x113422c88a711c2 0x11cc3fc85cd07f6 0x11f64fe88b688e7 0x389c3038e370cf9) (w 0x13f41ff861f010e 0x238446b88e51ac6 0x7ac2394087896a 0x108658a842083d7)))) (q (q (q (w 0x11fc239ca531e85 0xa242d387b50842 0x20cc014886f1106 0x7ac4268883196e) (w 0x1adc47285a3129e 0x169c3da84728927 0x11ec1fe447388fe 0x106410987a30076)) (q (w 0x2b7c28684fd09ee 0x2c3403b858b0d2e 0x1ac44738f010ca6 0x11cc1408d8f1186) (w 0x7ac426842108fe 0x1f343c386b711ca 0x19f201dc4930af2 0x2d845b285ed05e2))) (q (q (w 0x29142ab84fd09ee 0x1f0432987fd171a 0x155c1b185790f9a 0xec41986b111ce) (w 0x1adc472802910de 0x98441588a68077 0x139c35d8caf11c2 0x194c7a142618076)) (q (w 0x235c35d88e10bea 0x139c35b88e504c2 0x49418f403b8076 0x150c78088330142) (w 0x98647383fb0ffa 0xedc225808708f5 0x13dc38387090b76 0x239c1308b9509fa)))))))) (q (q (q (q (q (q (q (w 0x16f447284d510de 0x1ea43c38d6311c2 0x16943cb85790f82 0xec01486b111ae) (w 0x4d2043c6b70d76 0xc7c31b8421017a 0x150c38588c3093a 0x139c02688a708f6)) (q (w 0x21c01d81eb109a 0x4d62bc87871106 0x4d44158075114d 0x239a09ac779010e) (w 0x20cc1b688a71b3a 0x378c012813300aa 0x7ac06380bd0012 0xec09a86bb11c2))) (q (q (w 0x1d8c1fa850c804b 0x112c2d485eb0dfa 0xee47088a71056 0x1aec01288c300ea) (w 0x960f5884d010e 0x4041d78dab0685 0x253c3b78ad30552 0x239c59f87910f0e)) (q (w 0x7dc41986b106d6 0x213401288b71186 0x1ac4780407583d6 0x2bac37a878703a6) (w 0x7ac42680751106 0x9445b89fd1186 0x21e22585ea80eb 0x1ac478086bb0291)))) (q (q (q (w 0x117203ac075114e 0xcbc16c861306a6 0x274436a878714e2 0x1bdc37c86f50e62) (w 0x4d61448ad315fa 0x1cac1aa86090e9d 0xada0a4c3030e06 0x13a427681490566)) (q (w 0xb6430981d303aa 0x274436a87871bbe 0xa2437b86f90dea 0xb6400886ce8293) (w 0x1e441aa8727033e 0x184c17882e917ae 0x5246b389a51e6e 0x39409a8109021a))) (q (q (w 0xa2435888e70712 0x213401288b71106 0x46014886f03d6 0x1c944c786131e6d) (w 0x220c144801105aa 0x9445b802910de 0x7341ea89c08023 0xd41c08d3d01cb)) (q (w 0x263c3ba8afd1a62 0x27f414482d50e4a 0x2134014886f1106 0x154c01288b703d6) (w 0x4d635888e70022 0x11e20a4c02508f9 0x7341d78431088a 0x1bd44df87870552))))) (q (q (q (q (w 0x39415441f78df2 0x16a43ba898f1a7a 0x5240fb8ad3021a 0x7ac4268025116e) (w 0x239c00885531106 0xf540e640e58d62 0x154c7138b850552 0x544fe82a88293)) (q (w 0x1b4a00ac025116e 0x2de4538835506a6 0xb640ea8149002a 0x1cc436a89bf0f0e) (w 0x359c37b86f90dea 0x239c008813501ca 0x22dc44182890d62 0x2134014886f004a))) (q (q (w 0x150c309401183d6 0xdac09288e50136 0x22dc01481890d6e 0x5603a8011004a) (w 0x1e1c00a8a011065 0x213445b8ad30dea 0x9435888e703d6 0x39627783fa802b)) (q (w 0x4d679b8025116e 0x20cc0c4836b0135 0x40409a85430aae 0x4435888e7002a) (w 0x9940ab40118052 0x86401f81a7040a 0x49414d834302be 0x560c48d8f06d6)))) (q (q (q (w 0x26e18d82650741 0x69c12f82190485 0x143204dc1890136 0x2c1e98e2716f2) (w 0x101c04e8009075a 0x2b3c29e853f114e 0x2cc057809b10b6 0x940ae815f0162)) (q (w 0x220c0c481eb109a 0x150c2ab8833002a 0x229a04dc0750022 0x216c567853d002e) (w 0x2fac738409d8a86 0x1adc1228bf51aae 0xde40d3809d04ca 0x2134014809b06f6))) (q (q (w 0x155c419801503d6 0x1a3403a80110a86 0x3d0c0f5884d061e 0x560808bfe8023) (w 0x1d43c8894f15a6 0x7ac426801103a6 0x22dc4fe8025116e 0x1cdc40b4011804a)) (q (w 0x20ac3bc40258022 0x1d602a88a7004a 0x27c18f8bc71275 0x235c3af83dd0012) (w 0x238441587cb114e 0xbcc03a80250d76 0x4440b86b711ca 0x192a04dc02910de)))))) (q (q (q (q (q (w 0x1e4432887271612 0x20ca04ec1d31442 0x2742a1855717ea 0x229c3af80090946) (w 0xf4447088e71056 0x1d401286bb0d62 0x22dc35b88e505e6 0x21bc00888170136)) (q (w 0x381c3bc40758052 0x26c45b807511ae 0x205c35b88e505e6 0x1d6014886f0022) (w 0x230c04dcb0d1e85 0x26a012c02500ea 0x205c35b88e50a02 0x1a4c2ae40758022))) (q (q (w 0x74c25d83db082e 0x24343c387350d02 0x6ac37c86f501f6 0x245c120857b02ce) (w 0x239204dc50105e6 0xa443786b70812 0x1b92057c011102e 0x1b8405680e90af2)) (q (w 0x9442d806d1c96 0x1adc472850105e6 0x4440b802910de 0x3c01e40ad8212) (w 0x3ac16b81cd03a6 0x1bd437386d50f0e 0x3e28082f30df2 0x2bc32c86570159)))) (q (q (q (w 0x434007816b11ce 0x9442d80750136 0x21bc42686b711ca 0x1ac400888170052) (w 0x1bf404686ea801f 0x1c9401a806d0dd2 0xa041f482d50f26 0x213400788831b1e)) (q (w 0x21bc179802510b6 0x1adc47285010052 0x230c4198011102e 0x1d44618dfb00ea) (w 0x1ff47a1400f9066 0x3c35b88e50a02 0x24b2007c011102e 0x187c78340118ca6))) (q (q (w 0x19cc32988e712a2 0x13dc27e85790f52 0x170c2dc40258b42 0x151c1b2848f192a) (w 0x1d343a887950aa2 0xb5201ec19f0da6 0x76c773803d050a 0x15e43e080250cfa)) (q (w 0x168c39385a70f6a 0x3c44b84f709fa 0x24b2012c20d09de 0x19f430e88e116c2) (w 0xe7c00888e0807b 0x942f5803d0caa 0x13dc44b8a6115c2 0x1cec167800f09fa))))) (q (q (q (q (w 0x19c42bc87cd0f82 0x23240a088be8023 0x216a012c82d1122 0xb94570403d9696) (w 0x23628b885a80eb 0x216a04dc3511be1 0x26444ad40ad9ade 0x2c608e885a815f)) (q (w 0x16a425987750631 0xcf41f940b38b9a 0x3a648686d5137e 0x4e2075c91f03a5) (w 0xf540098035082e 0x143425983fb0eea 0x18cc45f85a91212 0xce42e640fb897e))) (q (q (w 0x12cc01a801307f6 0x16a43ba83f30a1a 0x4d624c8be2823b 0x1dd4451811d0551) (w 0x232a08ec5a91722 0x47608e88a50166 0x228209ccee71be1 0x16944df84bf0fa6)) (q (w 0x52648888be8283 0x267a0abc38b1941 0x1c3c362806b021a 0x377c16c82f1036a) (w 0x5762d187270512 0x6264df80e91a2d 0x32bc0d5c1ed1b09 0x7561ad88c4836b)))) (q (q (q (w 0x178434089251929 0x112c20a8bb083b7 0x213a0f5c85708f6 0x210442887ab10b2) (w 0x7de2bc83ea83db 0x236210cc26319a1 0x1732120c8a51056 0x372443e424388aa)) (q (w 0x2eaa12fc8c90fe6 0x15e439d874102ae 0x1a7c0abc5a70e62 0x98e243822484c3) (w 0x1c72132c5e10cf5 0x3c040ec42b789de 0x2743f2878685d3 0xbc62be82fa813b))) (q (q (w 0x3462166c2cd0b45 0xc0e1c8838f04ba 0xc6623d86131159 0xc6e46e802f1159) (w 0x309a197c11d09de 0x2dfc28643399846 0x140c363433d9186 0x2b7426e867d06be)) (q (w 0x1f04404816315c2 0xd4e44486530af2 0x21cc478835114e1 0x9bc71543559136) (w 0xd8e21a88b684df 0x95449b834d0aed 0x27e212ac6c10d9e 0x76a1b2c3c51b56))))))) (q (q (q (q (q (q (w 0x322c5e184e70352 0x25bc47241db809a 0x97422c842a86db 0x139c0268f4c86f3) (w 0x38ac54c8e2886f7 0x3dc42d82e5038a 0x3de44287eb0b7e 0x13bc1c0c04d116d)) (q (w 0x6d442d438989ce 0x2df442c887e836b 0x1321cfc37b1112 0x273442c425384a6) (w 0x154c2cb43a190d6 0x13e464943b7888e 0xedc17a86d307a3 0x27fc2ab860285eb))) (q (q (w 0x1d021e9c88b104a 0x1b44578e4b0672 0x168c3a284b300e2 0x392c286433996be) (w 0x1b41a686cb07bb 0x12cc3d682f705fa 0x112c4b743e99a9a 0x19dc3df887487d7)) (q (w 0x13bc05943f585de 0x2de41db8b8487fb 0x15e4286806f0f0e 0xaa2059c4b30166) (w 0x1dd46178e1f07aa 0x35a43a087b305ee 0x13bc1a88cdb181e 0x206c147887487ab)))) (q (q (q (w 0xbbc194440789de 0x424037815c8813 0x22bc038827882bb 0x38ac42d88e50c06) (w 0x16a435486fd0492 0x150c35689ff02ca 0x21fc043888484f3 0x11ec417408790f2)) (q (w 0x59428681031982 0x32fc65980aa882b 0x1e1c20a88a31052 0x9e404381650af2) (w 0x13ec41c42798a86 0x1e1c37e8aef0c26 0x22dc2bc85a90e76 0xd543018874882b))) (q (q (w 0x1b6c735810314e2 0x2e3a1aac5a315c2 0x239447382ef0ca6 0x1e844e589ff10de) (w 0x150c6578883082a 0x208a20ac279067a 0x131c41c882902ba 0x1bf465b850d0966)) (q (w 0x1cec577815d8b52 0x9e420a80870af2 0x233213cc5430b82 0x15e43c388e50c26) (w 0x105665787a1116e 0x1e12210ca5510b5 0x295442d8d2d0192 0xc6447543c18782))))) (q (q (q (q (w 0x22dc46683198c26 0x32bc2bc87870782 0x15bc5cf8415059a 0x9e62a1833d04f2) (w 0xf061d487a11735 0x3247a682651645 0x1d143e08c2306a6 0x222c2d186530af2)) (q (w 0x1ab430b85c11112 0x11c52b4265995e 0xce4453435393f2 0x138c1a9853a8673) (w 0x143452a81c50202 0x1ab4472833910b6 0x105619e8279195e 0x22b446980b311e1))) (q (q (w 0x295400f83cc8857 0x22dc215833910b6 0x99465786ad082a 0x9941d383c084cb) (w 0x99613c8caf067a 0x21cc41c82890101 0x388c60f40819112 0x1cec4ff83d306aa)) (q (w 0x168c36d80810af2 0x1cec35682b88103 0x2212132c2650af2 0xce643c887f07d6) (w 0x1c41aac52d02d1 0xf041f488a88783 0x6ac42d88e50672 0x2f621e0c265195e)))) (q (q (q (w 0x102a1acc55106b2 0x10440af853f0096 0x20942ae81871332 0xd24773857306b2) (w 0x12d442d87eb04b6 0xde43488e231e9a 0x21c19c8b031542 0x21fc44288611c02)) (q (w 0x1cec657852310f2 0xca2043c5790f0e 0x34e20afc87117b6 0x17040ae40438086) (w 0x107457f85ac82bb 0x57409f855c8653 0x11ec25a85230d1a 0x5762bc882b0f0e))) (q (q (w 0xfd409f8bab0ab9 0x12d4194815d0102 0x148c581847b1056 0x1e1c39d8caf067a) (w 0x1d8c2bc87cd0f52 0x2192040c15f0b52 0x1b540408b131bbe 0x274c6ef40818b4a)) (q (w 0x21c040815d90d6 0xf042d286d511ca 0x20613c833d04ca 0x40c2ab86ef09f5) (w 0x21bc4e98e04810f 0x206040889682bf 0x9965f980551a89 0x19ec34c83db1c91)))))) (q (q (q (q (q (w 0xd4432987410a9e 0x15e43e687c111ce 0x336c30986ad082e 0x15e43c3861709de) (w 0x99445b88e51106 0x233419e8caf0102 0x83432a8db084f3 0x1a447118581072a)) (q (w 0xdec4308b7d0b9a 0x76a194c5c110fe 0x21ba0edc86f05de 0x76c45b84ef01d2) (w 0x19ea0edc5a5195e 0x57a19ccb6b07b6 0x1d1413c832903b6 0x20430b88e50b46))) (q (q (w 0xebc241816c82bf 0x111422a84410aba 0x336c30984ef12be 0x16a43ba85790f0e) (w 0x1a7c1a788cd02db 0x9443d688e51106 0x148c0d588e110b6 0x57c0f288b7067a)) (q (w 0x22120edccaf0102 0x1e2c0b64279873e 0x2d5c2568dd1175a 0x336c2bc873b0a46) (w 0xe841bc82f70fd2 0x169427780e910e2 0x9e4472815d0af2 0x22dc2d286d503b6)))) (q (q (q (w 0x32bc19e815f03ca 0x2d42040c8970102 0x2ec54440e980aa 0x2468d84a30542) (w 0x57602a8bfb1a2a 0x14342a18101063d 0x324191415f87f6 0x127468a8d1b057a)) (q (w 0x9e65fa82f883b7 0x166c27380eb11f5 0x9e42a185690ada 0x200a075c49d01ae) (w 0x2b8408182ff0192 0x239435689ff0a1a 0x3ac45342799106 0xcf413c81db10b6))) (q (q (w 0x35e2075c8cd0102 0xb946078cdb06a2 0x76e68a826f0d5a 0x1ab41fe83d5115d) (w 0x220c04081db10b6 0x233447280eb116e 0x159c1f1859a81d7 0x2431b856b1396)) (q (w 0x76e24e80cf01ae 0x13bc00ac0150a19 0x76c13cc8b704df 0x3be44c641db838a) (w 0xa8624e88a700e2 0xa8445b83fd114d 0x1afc19e81db10b6 0x233407588e50102))))) (q (q (q (q (w 0x220c204886e81d7 0x9e2075c0eb11ca 0x2394075833d01d2 0xbbc13f40e9919a) (w 0x134437849d09ce 0x242228a5083b7 0x139c080809f122e 0x1ec06c427f809a)) (q (w 0x150c489801d028a 0x351c18f8ad1192e 0x13424e84e704fe 0x184a03dc05502ca) (w 0x2b4a04ec4ef013a 0x297450d414597de 0x14f425184990012 0x13bc02a81450202))) (q (q (w 0x1ec45b809d0a86 0x3a4075886f05de 0x233419e808111ca 0x74c39082d680f7) (w 0xc7c64b85430352 0x139c177827f1a8e 0x27602a804d10de 0x23820a2c0e910dd)) (q (w 0x27445b814506b6 0x20447280e901d6 0x1ee466807b067a 0x20602684e702bd) (w 0x1ae403dc07b112d 0x59478784b2813b 0x3ae357807a81d3 0x313c038869f115d)))) (q (q (q (w 0x2a442cd414582ca 0x14320afc55f0ac2 0x15944ff895b1982 0x9fe2bc873b02ca) (w 0x143408083530a7d 0x5141aa42a1838a 0x9fc150885b01d2 0xcf403d80eb0d72)) (q (w 0x47c28f40e9912e 0x123424489eb077a 0x2f145f985b50d0e 0x239a08fc56504a6) (w 0x3de07b81458d3e 0x3dc234818f023d 0x1ec07587ad13fe 0x6ac42d833d11c2))) (q (q (w 0x225c04e80e9195e 0x268c6008aa281ef 0x1ee19e80e900f6 0x1cec42d895b04d5) (w 0x1ec0b285790542 0x3ac4ff833d013a 0x5144b08808823f 0x23844ab88e505fe)) (q (w 0x15e4150873b10b6 0x1ec08f8bf500aa 0x27419e80f701d2 0xb3203dc89701d6) (w 0x24f203dc07b01d6 0x276026815f12f6 0xffa074c0d7022d 0x20ac23d8b0309ee))))))))) (q (q (q (q (q (q (q (q (w 0x4442c40eb8896 0x2394470886f05de 0x183414683328023 0x1b2c3d28e4b0d82) (w 0x1a446b8d1f0da6 0xd340b4895f05fa 0x1eb41288d4d0696 0x216c44188e511c2)) (q (w 0x1cec08b800b17f6 0x4403d85790f52 0x1a62008c8cd0d5a 0x13f45b040f79b52) (w 0x152403b8b0d09ee 0x239a08fc5790f9a 0xbf407b415f8022 0x2b843e6855305ee))) (q (q (w 0xd442bc87410f66 0x57c47286530c2e 0x176c47040f79106 0x23943298c230d32) (w 0xd443a08bab03ae 0x15e439d87cd11ce 0x2334008888301ee 0x254a07bc6b90023)) (q (w 0xe2c68e86250426 0x57e2f182f705fa 0x4647386af0021 0x67c0b4c76b1e21) (w 0x58c17e86050c0e 0x19f42c28c2316fa 0x15e42f1873b0f82 0x194c44088850bea)))) (q (q (q (w 0x67c0b4867a8357 0x5a610888d90c32 0x247425a84f31e21 0x1f0443781690c16) (w 0x2b8417b82ef03ae 0x1a641088603083a 0x194c1a885790f9a 0xbfc40b874111ca)) (q (w 0x23940d5835115c2 0x225c008807b01ee 0x1eb40af8d4c8023 0x171c23d887881ef) (w 0xc7c4d387830a86 0x167c38e84e71e9a 0x21fa0afc88b1112 0x1ab4442815f0d5e))) (q (q (w 0x222c44085790f0e 0x109a0afc01100f6 0x127418f81698ad2 0x22dc06e8bfe8357) (w 0x6ae080859f0356 0x20ec0d586b911a9 0x4040af81030d5a 0x6ae03d80111766)) (q (w 0x11ec2738c0d1051 0x316c2a1883507f6 0x1e1c24e831f05b6 0x13bc5ff42118af2) (w 0x23940818211116e 0x445d9810102be 0x36a108c7710356 0x240c38a110082))))) (q (q (q (q (w 0xc7c54580bd022e 0x2e0c2c38801093a 0x1c741bc84e701ba 0x2f647688df0b3e) (w 0x22bc200851b0759 0x2c7440f818b005e 0xc7c23f8499116e 0x23542b2853d0a7e)) (q (w 0x84446f883b017a 0x15e42d487750356 0x148c0af810311ca 0x404008807b1766) (w 0x36e2778f4a817b 0x57e17f80c51019 0x6ae36987bd0cb9 0x143202fc05f04a9))) (q (q (w 0x2fec42d40bd817a 0xc341ea8d0a8423 0x97a109c7410492 0x1ae40c580990046) (w 0x204204cc2130292 0x231c57082ff0192 0x220c28683510222 0xbc4604149817a)) (q (w 0x264596418b8222 0x231c17f88110316 0x2eac0b282930222 0x143434685790e76) (w 0x1ec0a488b71106 0x1a3416680bd0022 0x148c0174099817a 0x1b04617837c8293)))) (q (q (q (w 0x1cec611806903ea 0x5a441c418b8af2 0x205c17f8ae082d3 0x127418f80c902d2) (w 0xcbc46541698202 0x57c1864213805e 0xd4457082131146 0x17c0c58d6a82bf)) (q (w 0x1cec25982250026 0x11fc0af842f0af2 0x148c2de8ac71662 0x22dc084810d0202) (w 0x1a34081816911ca 0x156c34d405f86a2 0xf5c27586770d32 0x2cc423f822507e6))) (q (q (w 0x148c34685bd158e 0x15e43e685a90eea 0x2b84472805f0b3e 0x4040818169116e) (w 0x264008868d00f6 0x143405e888306a2 0x2440d682b080bf 0x2b8429586d506be)) (q (w 0x222400880bd0b4a 0x2df4430807b1102 0x21ba008c50d00be 0x15e439d88e51832) (w 0x225c05e805f0022 0xe8c20b83fe8023 0x266359801080bf 0xe4a05ec6ab0021)))))) (q (q (q (q (q (w 0x31fc43c410384b6 0xde1eb80368213 0x23b2086c45b12b5 0x229c088844b0892) (w 0x40a088c1f90212 0x1bc0b5410385d6 0x44403b88e682bf 0x4404c88c30d56)) (q (w 0x1d243c84111919a 0x11ec4ff80ae82d3 0xfba057c543173e 0xd4c6d241ad80e2) (w 0x138c47080af13f2 0x17dc65781c514aa 0x26447042138022 0x95422581ac84ab))) (q (q (w 0x4442f0821310b6 0x25920d6c0bd0132 0x112c3a487651716 0x260c42d807111c2) (w 0x6b604c81ad195e 0x256a109c0b311d9 0x1cec35582130aaa 0x440d688b70af2)) (q (w 0x6b645380991106 0x2bc41a808711d9 0x21e00886ab11c6 0xe9c1d485110b35) (w 0x216c0e28352815f 0x24f4470839900e2 0x2bc24e86b3010e 0x340c4fc40718022)))) (q (q (q (w 0x1a247158dd9052e 0xcdc1e640878bf2 0x21e0e2808713ee 0x21c109cacf10b5) (w 0x220c0d680710022 0x36646ec40878222 0x295c10a8123176a 0x16241a989f9048a)) (q (w 0xc544bf4123838a 0x128c32280091bb2 0x27dc1e1812315ca 0xea41d381651306) (w 0x2f404382130bee 0x220c0d680710022 0x237a038c8a70222 0x2e145c840878166))) (q (q (w 0xd441ee8c9a8167 0x1e1c39d847b11da 0x1d02091c5790f9a 0x239c61684ff13e2) (w 0x238441580c9102e 0x1bc09185790e76 0x26444180bd0966 0x48e3558086817b)) (q (w 0x2cc09f8447062d 0x5961da816504e2 0x5942258cbd062d 0x5961da85790f0e) (w 0x1b440b283b70165 0x2e84259806f00d6 0x1dd42bc8787076a 0x2f445b81230b52))))) (q (q (q (q (w 0x148c00880991106 0x1ae45380710222 0x150c2738d9305f1 0x12742c889170133) (w 0x378c17082468167 0x2f62de8ddd18e2 0x1274415809908f5 0x1c418780bc8133)) (q (w 0x220205ec11100d6 0xbc0434123805e 0x2f445b81230d56 0x44403580710a46) (w 0x233445382130022 0x1c60ab88e680d7 0x15e43d483e10d51 0x12d409c83a4810f))) (q (q (w 0x73459f81f8817b 0x3e00788cc8223 0x28cc2e641238d7a 0x2e120abc15b0273) (w 0x2f7c1ca415b92be 0x302411241658352 0x11ec5ae8072835b 0x1b2436886df1c4e)) (q (w 0x114402f85ea80e7 0x71627e824280bf 0xd40d8806d0e3d 0x15e43d4805e8427) (w 0xeec48980e080bf 0x84c0b54215875a 0x59e4a7872702ce 0xd8a0b5c4cd0c95)))) (q (q (q (w 0x16a44c783fb0c26 0x258c1cb8c6e8427 0x194c08f424382e2 0x55471d88de823f) (w 0x31b20aac1b10b06 0x141c6874245802e 0x24f2123c4450a86 0x9564918401084a)) (q (w 0x16ba12fc0c317f9 0x13a4225847b076a 0x13bc415426b89da 0x9fe2be83ce84e3) (w 0x13bc088882b11d9 0x44618c8c3b1c3a 0x1c7427b805f0e0d 0x13447f405f838a))) (q (q (w 0x33cc414428d89ce 0x1e02149c7e31e72 0x1bec1498f250aae 0xa361468d408527) (w 0x216a0e3c1c710b5 0x8a410242a192e6 0x806100885a840b 0x216a0dec1bd10b5)) (q (w 0x8ec42d426784ce 0x7f60fe885a8477 0x216a15ec73910b5 0x307442d42f794da) (w 0xc565e4885a85f3 0x324218bc2291901 0x6ec42d43198452 0xc8e629885a8377))))))) (q (q (q (q (q (q (w 0x216a194ccdf10b5 0x262c42d432f9882 0xcde4a5885a8667 0x216a19ec42910b5) (w 0x34ac42d43558ed2 0xd8e1148a3e86b3 0x216a1bcc22908e9 0x344c42d437b8ae6)) (q (w 0xe2e2ac885a86fb 0x216a1cbc2291559 0x260442d439994fe 0xe86114865a873f) (w 0x216a1d1c229168d 0x289442d43a596da 0xc46188885a876b 0x216a1ddcda710b5))) (q (q (w 0x8a464643c193ba 0xf361148d7a8787 0x216a1e7c22910b9 0x361c42d43d3994e) (w 0xf6e46d885a87ab 0x26f2152c2a510b5 0x8fc42d43dd8452 0xf8668a885a847f)) (q (w 0x216a1f1cafb10b5 0x38d442d41c38386 0xfae592885a87d3 0x216a10cc21910b5) (w 0x333c42d43ef9392 0x9f613e885a87eb 0x216a1fece1110b5 0x14c42d43ff98de)))) (q (q (q (w 0x216042885a80a7 0x216a03fc07f10b5 0x54442d40f181e2 0x9ee114827a82a3) (w 0x216a204c43310b5 0x124442d41cf839e 0x8a611484668817 0x216a0e8c1d110b5)) (q (w 0x90c42d435386a6 0xd961b2885a8487 0x19fa0aec15d10b5 0x35041fd44158f8e) (w 0x139c2788380883b 0x5961d781648703 0x192a214c3a50011 0xa0432883f308fe))) (q (q (w 0x22dc729852f154a 0x16a43ba85790f82 0x1e5c777442b902e 0x17e2f185a500be) (w 0x96c12b834b0355 0x15e43488ae10f82 0x1e3413d41ab85de 0x1fda12dc2ef059e)) (q (w 0x6c407e44319b16 0x45608a8bbe81fb 0x227463e80771121 0x2d4c49587ec8867) (w 0x212427781ec886b 0x7b4424444790a2 0x112627784be83db 0x116e44d88931122))))) (q (q (q (q (w 0x29f20eac1d5118d 0x9c4446445d8066 0x9c644d88931132 0xc1437f821318f9) (w 0x119e09188271122 0x3272239c9950b2d 0x11cc1c8447582f6 0x11ce39d87870f9a)) (q (w 0x188223ccdf11031 0x10cc449447d84a2 0x1d7401b87528867 0x120e0918896806f) (w 0x48c244c0111099 0x5c5d184e4891b 0x1232247c3c70c02 0x1c444b44918d56))) (q (q (w 0x124609188830922 0xb62038c0710905 0x1c9c02a83690352 0x10ea249c2890b46) (w 0x377c6d780c30d56 0x124c1e98dab003e 0x168c39382cf0246 0x229c07588d68927)) (q (w 0x1e1c46688e111ca 0x1a34075c5790f52 0x12444418493094f 0x1abc44180710d56) (w 0x124e17688148923 0x1c6441849100e1 0x15e439d8e2311c9 0x48c35a84888923)))) (q (q (q (w 0xa2407e88d68913 0x20e2038c0711106 0x29643d5834f08ba 0xb3c091807b0922) (w 0x220c3558e0505de 0x2982038c48300e2 0x239a03dc8e104a2 0x1c424188e104c2)) (q (w 0x136402840719106 0x178c0d54051878a 0x3f6420884b10a2 0x11fc22e8c17104d) (w 0x2843dd880b1122 0xadc38e88b70a02 0x48c44a88931136 0x6ac47242618d1a))) (q (q (w 0x1c12241ab9ac6 0x28406983d3039e 0x9820e7c5bd059e 0x16a43bf80fd0356) (w 0x48c00882cf0b7a 0x3f603888830d1a 0x1fec58189370e21 0x231445485470a8a)) (q (w 0x2840e7825f1b16 0x233c3c385bd00e2 0xb3c5ed8269109e 0x388c1a58691041a) (w 0x442bc873b11d6 0x48c07e88991106 0x105c25d85e68143 0x184c3338ef50b02)))))) (q (q (q (q (q (w 0xd2c05088b71e92 0x2f6c3488e23041a 0x236444c88cf11d6 0x1cec44182cf01fa) (w 0x48c2bc87c10f0e 0x1c40d588968143 0x3f6091868d1106 0x3f444c825b11d5)) (q (w 0x2162050c1230142 0x362c3fa87e10a02 0xdf408a40fd8186 0x3f445b835b0fea) (w 0x1e9c124825d1066 0x15e439d82ef0d22 0x284441848311ca 0x1ec24140a1891a))) (q (q (w 0xb3c05085790e76 0x132050c8e10246 0x1aac05040fd8a2a 0x28416782cc8143) (w 0x126426941158246 0x2d5c33085690a32 0x73e05088e68357 0x235c0d983b30b91)) (q (w 0x1b8c1418b650c32 0x76412b83f10a9e 0x16943cb85a30db6 0xbac17383510e82) (w 0x8362bc873b1756 0x1e5446b82d11cc5 0xfc45ec80390c32 0x1e5c2d186db041a)))) (q (q (q (w 0xb9c1a887410b4a 0x23842bc873b1756 0x19c44418071039e 0x229a01cc483022a) (w 0x1fe42e681ab006e 0x186c7808833102e 0x155c2a785490aa6 0x76461c83f117b2)) (q (w 0x16a43b187410ce2 0x2b8417388e106a2 0x45405080710136 0x220c0e783510072) (w 0x238201bc8cd0906 0x2844418039828a 0x220a01bc0370906 0x5946d14071828a))) (q (q (w 0x28635780368137 0x90a08acd2f0b51 0xb320a2c179160e 0x28616780a10246) (w 0xde05086b5006d 0x14f201cc0390905 0x1544d780090946 0x1ab401b40a19436)) (q (w 0xb3c09182b882cb 0x1acc0b285790e76 0x26c5824037806e 0x1dd42d1872705e6) (w 0x2b14139409b8b52 0x6ae0e38bf682cb 0x21ba0e7cb9f17e9 0x45c466420d806e))))) (q (q (q (q (w 0x91610682110487 0x263c19681cd10fd 0xe4439d87430e5e 0x89c0b082810692) (w 0x2a6450c8409016a 0x111403e819b0eaa 0x1f240b882491a82 0x35406081f3007e)) (q (w 0xda41ff83530dda 0x134467e80cb1d5e 0x48c122848d041a 0x21dc3858890839b) (w 0x1aac0e642458246 0x238417488e684b7 0x28c29e4245848a 0x76428685430202))) (q (q (w 0x2384004889711ce 0x914694812300aa 0x83412d8883119a 0x35643a04245839a) (w 0x56c26d425b91ce 0x56e3c3880104ba 0x2932122c2451099 0x1d04608425d80aa)) (q (w 0x11c53982490182 0x1b0c46688971afe 0x220c3ba80d5116e 0x97435581230b52) (w 0x8340e68d29048a 0x9861f783ba84bf 0x66c330857f1aa1 0x5c06082e1011e)))) (q (q (q (w 0x100c1bf84631376 0x5c413080470082 0x1b0c6bf800707ca 0x9742de8b2101aa) (w 0x9141068d290d56 0x1060e6812304be 0x66c05a837f02c1 0x1f450c8a990eaa)) (q (w 0xd4c0b887c9007e 0xffc4dd86ed06d2 0x1aac12280c10196 0x734020820d09a2) (w 0x1540e840418246 0x1224020407d86d2 0x2d60608816811f 0x35fc02381f114e5))) (q (q (w 0x9744ff80d50d86 0x844357808f028a 0x5160208123041a 0xffc3e485b302e1) (w 0x134404789bb06d2 0x1060a28041041a 0x10435c82110615 0x23e02086b3041a)) (q (w 0xcdc0d38b8904c1 0x13441b441458082 0xaf20b0c08f041a 0x2dec0b086ed0c5a) (w 0x1046578acd1916 0x586106808f09a2 0x201459f86b91091 0x1ab442988470a0a)))))))) (q (q (q (q (q (q (w 0x514183897e839b 0x2eac3a1898f039a 0xb9467e883f10a6 0x5741b288b707c2) (w 0x58409180110d5a 0x46047820d0082 0x35041c98a2b0e75 0x319c0608249075e)) (q (w 0x26ec376807d06d2 0x5741b288b70022 0xb942688cfd0246 0x104047816107c2) (w 0x4602086b3041a 0x238446b869f01ed 0x23942bc87a91106 0x1bfa020c0110906))) (q (q (w 0x1e9c2a5810717ba 0x263c378834f0f16 0x1f62bc873b0b52 0x83409484b70081) (w 0x834068848c8083 0x106430640418082 0x18ec33a847d1622 0xc9c3ca87a50b72)) (q (w 0x1c643db81b70da6 0xd3417e873b0f52 0x15e42d185a50696 0x23e12887ad1a9a) (w 0x58a083c3511035 0x21dc4428d4d0182 0x123400881298246 0x154527848c828b)))) (q (q (q (w 0x12fc461415d841a 0x5746578253116e 0x239a0b0c0410712 0x220c3568f01020e) (w 0x57424181610712 0x41e46688e50082 0x15410982470b99 0x1041c4848d020e)) (q (w 0x119a083c8cd11ca 0x263c0918d4901da 0x151476c415d8b52 0x230c0e28dfd0f5a) (w 0x5742e6841711c2 0x83400881450426 0x1041c48107091a 0x5767808212828b))) (q (q (w 0x5720b0c9930881 0x41c02081450d5a 0x1102020c8cd11ca 0x4a2083c93908c2) (w 0x10435780110072 0x10435c848d041a 0x42020c6ab0073 0x2384241804100e2)) (q (w 0x11040278c568023 0x1acc0084041928a 0x1ac44b40118072 0x213410680110246) (w 0x13e0da80e88073 0x32bc1ea8211022d 0x13e106804f0022 0x3602035c0c11a85))))) (q (q (q (q (w 0x2e34135883108ba 0x173403588e700ee 0x16a43b185790f0e 0x30ec4978f2880d7) (w 0x42433688af03b2 0x1c601c80110896 0x3a610680d50071 0x1aa084c011114d)) (q (w 0xf54084844b0d56 0x4465780e9116e 0x2384106804f0072 0x304405404f919a) (w 0x2234415812989e2 0xe410680110246 0x6320a2c0e9116e 0xe4008804f017e))) (q (q (w 0x5761068117028a 0x3d34278834d0e51 0x25bc58881dd0566 0x112c6a687ad1056) (w 0x3a445b803702ba 0x576027814504a2 0xdc43c808f1159 0x25bc043408f8022)) (q (w 0x23c0c6c44b04a2 0x514027815d0b82 0x17943968300811f 0x2c441188087170a) (w 0xacc4af844b1056 0x9442bc8d4d0f5a 0x16a44c7810902bb 0x22dc0a2808f0ce2)))) (q (q (q (w 0x2384027803701d2 0x14a405a404f919a 0x229c46b88e50896 0x83424180390022) (w 0x17144158b0a811f 0x2ddc0608d3b15ba 0x134407488b70906 0x44047820d0072)) (q (w 0x120c038806a811f 0x23c3558011116e 0x1ae01c80e9041a 0x3a0c1048abf0119) (w 0xa5c32286411a06 0x3abc0fe8bb5044e 0x34466c83690dda 0x834047806b09a2))) (q (q (w 0x13c01c801101d2 0x16a44c7815c8073 0x112c1b64037806e 0x13e01c84830212) (w 0x13c0848671006d 0xe407488b70906 0x1ad401bc8cd11c2 0x13e24480368073)) (q (w 0x1a02035c1791b95 0x30406a8d3302c6 0x1c644488810bc6 0x293a047c12304b5) (w 0x23c1c88abb0086 0x48c03886af13fe 0x15e43e085a30e8a 0x13c106806b0906)))))) (q (q (q (q (w 0x10e01c88e1006e 0x48c35789ff0219 0x834021806b19fa 0xe44708037091a) (w 0xe61408dee806f 0xda021c1c30815 0xf42027c48d0d66 0x1ab401b406b876e)) (q (w 0x23e08d8bfe80e3 0x204a05ac6531675 0x234c074c8d51b2e 0x1e1c3f7887f1126) (w 0x42600881230e76 0x229c3fc844d19b5 0xc32086c8b711ca 0x51646688e501a2))) (q (q (w 0x21ea0aec04f041a 0x1f479c416381aa 0x1fb203ec0c119e2 0x2234449880b047a) (w 0x2052008c0110246 0x6d640688111342 0x4446980e910fd 0x46c0608bbf011e)) (q (w 0x22dc2bc87870e76 0x83406080d51a82 0x422008c071009e 0x13a038c5790182) (w 0x1ae40ae408f81da 0x2d4c07240e9806e 0x396091889b1126 0x4b40608d4117fd)))) (q (q (q (w 0x233457082e5193e 0x39409189ff0196 0x1ab406a88b70022 0x13c106803701d2) (w 0x1ab404780708023 0x8340278011006e 0xfec03e816280e3 0x1ab40388a17119a)) (q (w 0x44027820d006e 0x1acc01b86b90906 0xde1928011806e 0x150c1fd84e701c1) (w 0x2b841a483410cd6 0x1e0c2e382150876 0x14f2027c0110aea 0x2392038c6a3002e))) (w 0x29ac03ec5430c26 0x47c0110152 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,6491079259499060065926142006337546),(7,1835201),(8,186),(10,986341650614378527),(11,1728719),(12,109962371203209),(13,69823362131476081516896302),(17,8301967166263631487121),(18,623989487689375270816709279792),(20,1581239),(21,69520835506133846121111594),(22,995415378846400626),(23,4206321569051259297823),(25,87421711753355),(27,59),(28,8338910223693027098675),(29,1080977166776885279),(30,106115422855214),(32,1040448076047851659),(33,8892154881982526660654),(36,1121499123834781831),(38,127008090284239),(39,2821381866938777654095027883833782144051454017),(40,136904701567183),(41,1085494517681938478),(42,14698537099),(45,106394770294026689950908432),(46,963876435680026763),(47,37481165033591828967596070),(48,977399330868158599),(51,11142189240628413808657),(53,15054128499941815476249),(56,1139531116141060250),(57,58488567395540522852730423037080453126),(58,12415672380),(59,68725987041360),(60,14026547292),(61,96723216235200369813626927),(62,1585403423108112471),(63,132506654679086),(64,69823546725036846612226079),(66,1950149902479065134),(67,297139765346468063436345974832),(68,623989487726358860651275321500),(70,1121523314097201198),(71,106394622697534661862367319),(75,534854176828936409132123234440),(76,871575984278289154396748783695),(77,8522940745993075220505),(78,8523409192380924551282),(80,69823583636539948538257522),(82,124255217016946),(85,29319845619331283252650010),(86,9150666051479267237934),(87,9187519000632232583282),(88,1441245343609454638),(89,542282722356763579936349085722),(90,4543789635498581694094958332968985),(91,139100906021032),(94,170161123848030020773072641395138564120616),(109,4464621025927757422662),(110,9298276029016866521177),(113,1288079526508879883),(115,4612122915974116999197),(117,9150666050929377788028),(118,100615985537169),(119,842273747042017394),(120,779216205164716078),(121,136901748514995),(122,9150593972435423985728),(123,111225750742073848273313839),(124,66526963793945),(125,67707889642668919230226463),(126,1121523315238363289),(129,1441214007528054825),(131,74962256293718163254272198),(134,1117010369157660769),(136,7140032177227444083076548151484503),(137,282277532887434866873424109578),(138,5906292818),(139,9150666050926625734753),(142,8486511193478528688159),(143,4612231017211735318619),(145,193),(148,58035191565958851121045568),(154,1121520566727778418),(156,113812741824600),(157,123709286916303),(158,13355376722),(160,8486484171882576412759),(161,1116992773347090480),(162,1117019166458962079),(163,1072090531616993042837090328582),(164,8080187371272991793183),(165,50583642456090),(166,66195625441946408410243206),(168,5111721875293159824528658563309614),(169,8855256846250652614703),(170,479159448174896393712337985518173503741991),(171,1040445319886340127),(172,9150666030035837517872),(173,8357362991944184941493934283743297),(175,157235464626183),(176,1540345435662254167),(178,309518863618569940569451634728),(179,130870426294835065087451167),(180,23689682958),(181,995412629731557490),(182,34396289709341801312295583564349964316),(183,871582331471207821086140006454),(187,1040455773166624969),(192,8855419053355559485469),(193,1504313881341321286),(194,9150598470542459920441),(196,1042420474522404676952757116983),(197,309521582225676827065682354182),(198,4169423581151966535727),(200,74962256118053577792389167),(201,111225344729030250843201581),(204,1085493969067368582),(206,111234457600773039487164461),(207,222104838832168),(213,1044962121035604014),(214,119854485659718),(215,299616249703458678612812840966),(218,846820508149536190439751344152),(220,100616656707630),(221,765704855117422638),(222,127004935774254),(223,614090802635648843658031538223),(225,824250549150687278),(226,66528037576777),(227,127004801294382),(228,102816619053134),(229,74962256289203565623779375),(231,986398280094212210),(233,193520556802136),(234,614090803077942808885529681975),(237,571994494771501884832362676289),(239,127006882013353),(240,11437233557518913232911),(241,11437233557518913232927),(242,74962256293718162583183475),(243,74962256072979098611605535),(244,282276625491981290012196331551),(245,479174403896110729694646514368471424950303),(246,614090803299731630316944293918),(247,1824115085355114527),(250,1823983689688825871),(251,136352328237104),(252,8855419053355559501905),(253,963884132261617799),(256,102815813951534),(257,34760380886610822994444319),(258,94569476735023),(259,563003284097572890),(261,66196584780737276411986035),(263,9150404803109803728950),(268,132503701921838),(269,131957301805227),(271,1035927981262946350),(272,5756032738067560767504),(273,594278926599015239825683587153),(274,5839142982),(275,1040432681274720302),(276,4868253728561283468065326133985327),(277,118210050646062),(281,11142342363015744405542),(284,463901001343385614),(285,97318256042030),(287,8523238035801391841326),(288,8855473096551423549528),(289,9150666050929377599622),(298,8523382168583600185458),(300,121510599196879),(305,63228026216518),(306,8523413695980551921847),(307,97318121644078),(309,7140235158587585493544171272331343),(310,132504104607790),(311,986354845357891615),(312,74962256262181968530825280),(314,871582331471207838678326116464),(315,3758546982),(316,986405974259277855),(317,8855473083357954768943),(318,614088081851533394453029871662),(319,623994323614131779300588527646),(323,1135043461982617789),(326,9150593980686123450457),(327,36573585126071831024336951),(328,846779544954364018),(329,7140032177226853706167307669209185),(330,828762948898177171),(333,102816485367922),(334,97318390079534),(335,8338910223695779127410),(336,1044962120431624238),(337,102816350888050),(338,102815008645166),(339,819754100241612915),(340,188022394642502),(341,15089648338520537948170),(343,5030592236878368783466428287647774),(344,34456636623030742931537938),(346,563016480385097753),(351,19194429466),(352,1080987069696835676),(353,1017933926738862194),(354,103916131229862),(355,9150666051477992169518),(356,121508719665298),(365,1139531116342124698),(366,12885393456),(367,5838725134),(376,623994323614077709716646797342),(378,7139717694814575338281875643105305),(379,12684992558),(380,124806382018606),(381,9298167906338033238046),(385,792356585627828941553341571132),(386,8043645193034236928064),(389,1117019166458962054),(390,1035928528602734689),(391,1269791),(392,851283145722650670),(394,6899902023371278147630),(395,8523413684433464639535),(396,69823804979453883109654575),(397,614087780320775510529334239263),(398,75263159303789047847223432),(399,990912328974418034),(400,8338914727844826472562),(401,846779545893888046),(404,842274846687969326),(405,12684107832),(407,1085494518957285422),(408,846779546632380530),(409,6936818045460759494702),(412,281379258510763385941133587263205122780148179197894710),(414,6936818031165765992494),(426,6936818037214422122542),(427,106394769933687040634527836),(428,1121523315976249390),(429,4464621025927757307959),(433,842270997189050415),(440,1139513522210095258),(444,6899775913785283199023),(445,1040455773166034990),(446,127005405274158),(448,1040445319886348313),(449,35737819283481),(450,50029859676174),(453,1044962121572474926),(454,188022327492678),(458,66527433523256),(459,8486466158037648629807),(460,76169411036724689747804206),(461,66196436765371994835640351),(462,1441257441995489335),(463,842272097036230702),(464,986401580642361391),(465,1080969475833339951),(466,127005002620974),(469,846823530906807084782120206423),(474,986391134677852206),(475,1585335794821357645),(480,72844680538322124657705006),(481,1080943079768686639),(486,8523413693780991590447),(487,1080943079768653871),(489,8486484172436829192238),(492,8892299034010014236811),(493,1035930730847363118),(494,7674615729923308978223),(497,9334894760748007702574),(500,9150666051479267491886),(501,1040455772629164078),(502,127006881923187),(505,188022394642514),(506,6936818029516498550830),(508,1873559573903409231),(509,6510313560),(510,6899902026120057217070),(514,114852565094406982325723196),(515,5111617866868770056634003565846588),(516,101716906524718),(517,132502292406318),(521,1396172513092231215),(522,1945621567262883896),(525,767592345856524664549379858479),(526,9150593984534414106716),(527,15033139280),(528,1040455772025577518),(529,111611974221965),(531,9298276032315267891314),(532,1040424982209970222),(533,7895891077219152756791),(536,8486470635247989735440),(537,76171182081803195715682368),(538,76169927559056906368327744),(539,132502560841774),(541,1116998272919207993),(542,96768432128039),(547,614090803299731630316944285726),(548,544998783340732503),(553,9298167922280885215325),(557,74961665939342310312173632),(558,10671595673),(559,13872514559911175979096),(562,132503030603822),(566,1878120897555611674),(567,11812266030),(568,8892344068353730928655),(569,560806111840762265009694851947127504298031),(570,7896026207201227055243),(571,1040451374582734983),(572,8855121764100958814263),(573,1585329197751697487),(576,61960805954529962487791622),(577,64),(583,1121516718168596615),(584,136343804411959),(585,8486186877129209618487),(587,118211795902578),(588,120410819158130),(590,120410953375858),(592,118211661160562),(593,120410684416114),(595,9335169525961453207758),(601,253966),(607,63228026224727),(612,8855504620655008465011),(616,127005875298350),(619,68723839205405),(620,13893214406),(621,1585329197751664657),(622,563016481593032760),(642,12282175626),(644,9187514494833447780466),(646,253978),(661,3758546994),(663,66524144877593),(666,391858252255846426),(678,138548934844507),(689,1139534415481421978),(698,1139531116141191322),(700,413),(704,66528238829624),(710,871585959134056323021737304151),(712,436899746758778906),(713,8486484176278274039822),(714,66196584758190690435940467),(715,193520556802128),(716,4543799551110257259754182165364767),(718,100059920670745),(721,432),(722,420),(724,428),(725,424),(731,35737886384145),(735,3154370577),(741,108203104070562660382826534),(742,6510280784),(748,13577312604388260847633),(756,106394327545113236149641296),(757,6510313552),(769,563016481593065532),(777,1585333595798208599),(778,986391685037965471),(795,120960977617035),(796,61146921975063847792725458119500890152),(798,13651113095329869389874),(801,134704335839346),(802,124808731189362),(804,134155586650226),(805,134154512908402),(807,124258908258418),(815,1139547610090455154),(816,136905641074802),(817,136905640812658),(818,1139534964968824946),(822,1080987069696835665),(840,66524816007216),(848,1121499123901980838),(850,6936818045460759527558),(852,4362567728),(871,222652312666118),(872,224851335921670),(874,3449143),(876,1032495794575179479632694444058),(878,436897548205686854),(886,11812519982),(889,292766964886265882),(894,3514655),(898,26391433527334),(902,990912327095312498),(906,2398346971951317467174),(908,3547439),(909,96767426256942),(913,8265006121920630620221),(915,3547447),(930,3547457),(932,29058392078),(933,3318087),(936,222656742391880),(937,224306009833544),(939,48384350666783),(944,3481935),(950,15975272216737939382303),(951,3383639),(954,3514711),(964,13024536289673212559420),(966,544997681681326127),(967,9298276011422533255320),(972,3481959),(982,62126769537071),(983,1099002566443196530),(987,3449203),(994,12617998483),(996,114363102224523),(1000,120410483581133),(1002,9298086840439994327101),(1004,12987070844371909402653),(1005,124259646742642),(1006,4243215057748501389391),(1007,100616522227758),(1011,1080969473349263407),(1015,871585959134110393705593700449),(1037,37783396492990289057349692),(1045,62128917250127),(1071,544997684231667760),(1075,9150548930945954291766),(1112,157235464626193),(1128,127005875372078),(1137,75264155662188648540119154),(1143,74962256293718160435380270),(1148,1139531114798792861),(1150,7626800101776549316084055187292256),(1151,9150621011629736509529),(1155,9150666047626010296409),(1157,126457662332999),(1159,11811536935),(1161,119311441690777),(1164,1540287703248683087),(1172,4169319980767075622929),(1177,8855148803293056737310),(1179,1441218405574451217),(1180,9150666051479267770566),(1181,16375767154),(1186,116562259992721),(1187,71334740879533037279838348),(1190,120960977658003),(1191,3547423),(1194,11142297321521979711530),(1196,8855419025868775497821),(1198,846779546564870258),(1199,1855545175393804336),(1203,1855588607713574967),(1206,120410349199507),(1207,4464621025927287545903),(1210,842271545871089778),(1211,123708951281809),(1212,11437526296992653131814),(1214,8080516178031825715357),(1218,6125540257300004097690147737665578),(1219,58035412769258448464633883),(1223,3514721),(1224,2892097),(1227,4612208486566060326960),(1230,102814874558598),(1235,986407080079966322),(1236,3481903),(1242,11843354666614263267366),(1243,176475374805030),(1244,34155733468823776118898735),(1245,11409866798),(1249,396364600662286362),(1251,963870386419884166),(1254,9150593984536427307062),(1256,3416445),(1257,9150593972441799458873),(1258,102815075917963),(1259,11806479219254303776797),(1260,102815008776326),(1263,9334894775044209459368),(1264,103366643826827),(1265,990912328102273183),(1266,194068164870192),(1267,986403780940742794),(1268,103371201321342812893675584),(1270,842273747645841542),(1277,1139513522008613021),(1282,138548934615101),(1286,8265123215508995563547),(1289,1040455771018895529),(1290,9150593986731289845789),(1291,1135030266030686301),(1292,1080987070167130256),(1293,127007553347719),(1294,11408908334),(1295,13872514559911175979064),(1297,119860660584586),(1299,139101106733120),(1300,8486484158686758821927),(1303,118208171425926),(1306,63779392602162),(1307,102816753819802),(1308,9150593986729276547159),(1312,8782565635006665274859172003045405),(1315,105561236906039),(1316,136352327213111),(1319,12282224778),(1320,13960339591),(1321,13651153631026661179442),(1326,132505379938511),(1328,1441288233086795824),(1330,7626800098753644282063944331755574),(1332,986406529451647123),(1337,11812552750),(1339,132505044328583),(1340,1103481976277581939),(1344,5111736710019457214804648511569964),(1345,126447528566823),(1347,75262532168530987465097330),(1349,986406529451376754),(1351,517964540790104090),(1354,121510599155912),(1356,1080969475833340048),(1357,132503030800430),(1359,7505115550092362133623752429551632),(1364,114363102093451),(1365,990912328974688403),(1369,9298068826046585380957),(1370,842273747041992818),(1371,8264961052934981230617),(1372,869297544030929050),(1373,123705729695889),(1374,9039899997201130422428),(1378,1842040971433844776),(1380,56829040619356262716908178265109618713),(1381,8855364976076176875535),(1383,5301985311),(1384,120410617782426),(1385,157236001497114),(1386,1017928977057505394),(1387,132503232192558),(1388,79170139054095),(1390,4362534960),(1391,563003285842837578),(1392,4362567736),(1395,9334894775043940933771),(1396,1441220604597829661),(1400,9298122869241979609168),(1402,106394770266968805148909648),(1403,3579082731499056414746),(1408,1085494518957400233),(1409,1585333595798102089),(1414,68725987041368),(1415,103916399558813),(1417,9150512907648506642489),(1418,118761685926023),(1428,1121511768218574962),(1429,102815948218414),(1431,869297544366366874),(1432,9298276030116244635762),(1433,8486466157489234174016),(1435,986403780672577675),(1439,1585335794821455960),(1440,96768365748270),(1441,869297543829495962),(1442,9003029041347177382002),(1446,102815008759953),(1449,9298023790046486437952),(1450,8043708243432174264408),(1451,1040451924674601105),(1452,950359589014364275),(1454,1585329197751697425),(1459,30830486416546749686562822),(1463,14905532197248960987176),(1465,136343804370992),(1466,14161100934),(1467,91267048939569),(1472,6899902032168378056819),(1474,1837521980254511180),(1475,14429659274),(1476,132503030833198),(1478,68725986951197),(1479,4612208486566060326968),(1484,120409073909919),(1486,842274297670320242),(1487,121510733349021),(1488,12618090908207934595091),(1489,136903762043084),(1490,1121523315976560841),(1491,8560329705974532849870),(1495,114852565058365539849044017),(1498,136901614297260),(1499,1017933924859535474),(1500,1017931725836279922),(1501,846779546565034098),(1502,1121511768487010418),(1503,87421711761553),(1504,12987642854858214482017),(1505,1044962122311327951),(1509,391858252255846414),(1510,1121530463204868153),(1511,87421443260554),(1512,8338770595064497520754),(1513,126458200129735),(1515,14020088512500852293692),(1517,9150666030035837517881),(1522,1121520566459342962),(1523,8264825971336050040848),(1526,842266599142613106),(1528,990912328840200339),(1529,1040455772629557383),(1535,986372987299758167),(1537,1540294300586934359),(1539,37783396492985339442855992),(1541,972895731106570441),(1546,9298194926832661831741),(1552,57128644878783260614418486),(1554,14020966716625669070901),(1556,1824007878944710662),(1559,1819489987075645487),(1561,102816485294234),(1562,986394433816969373),(1565,9298140911124588765262),(1566,981904030141407378),(1569,123705729720474),(1571,986401578427768970),(1572,869297544567799922),(1576,1121520564580032626),(1578,954877484105040007),(1584,13577731441902855397424),(1585,8080637785666051260531),(1586,842273747042099354),(1588,12013617286),(1592,1017933926738837618),(1594,96723363809152957745594416),(1595,76171477238698530349047922),(1596,120410416431258),(1597,8855473096552094556231),(1598,8855365002463449587776),(1614,117659959230603),(1615,8523224525001234464906),(1618,8486511180284925698087),(1620,6789226065277897228334),(1623,1859699),(1628,8043645190834743615543),(1629,106394622792065170369339409),(1636,7600923336362504347663),(1637,986391134678106271),(1638,96723216019005593306497079),(1643,1080972771884539985),(1644,8523413693231168536710),(1645,66526963753040),(1646,102816753819818),(1651,136901614207129),(1652,869297544567668850),(1653,1134992874514653275),(1654,102815948431406),(1659,986391685037899935),(1661,1135026963334570077),(1662,1499200),(1663,76171477238713925323776114),(1665,98967926169768),(1669,100617126207534),(1670,119860660093063),(1676,9150449851753615007760),(1680,1139531114798727325),(1681,343),(1682,990912328639144093),(1683,53198934889711963091337350),(1684,136903090692231),(1690,13872496542763753201720),(1691,100615985447050),(1693,1117015863091470423),(1694,1540279456911474719),(1696,1117015867252736089),(1699,1049459124130234482),(1700,106394327572154627270574144),(1701,123159664853081),(1702,62126769504303),(1706,119860660609162),(1708,105562780868657),(1709,9298167934925336166493),(1710,896308694488260742),(1711,8855364996965891448886),(1712,1085494518957351078),(1713,136355549855849),(1715,157236001497102),(1718,15503999111),(1720,4612208486566060294173),(1721,120410617364573),(1726,9298194954321929101383),(1727,8486484176286797348998),(1733,118208171581585),(1737,986407080079450226),(1738,6107160595),(1741,103371422700298190545748056),(1742,563012082338488349),(1744,981871590655615114),(1745,1540297598853234713),(1749,119860660584619),(1753,842273747646120104),(1756,7859263338288086687922),(1757,9150404784419448447030),(1759,1099002568590942322),(1761,990912328102273181),(1767,1098993770350174322),(1768,34155733450810477121011761),(1769,5608458778880814489624),(1770,846779546565165203),(1771,9150449851754151903256),(1774,8080642291464701821042),(1776,7600878292668978028559),(1777,986406527370879090),(1783,8338910223695174844530),(1784,35738154885145),(1786,136354474958935),(1788,9150620988537844391975),(1799,623996741244247920398138277975),(1802,67706930267882242980970543),(1803,102816485187731),(1805,11409891374),(1809,1441218405574606903),(1820,102815008792721),(1822,87421711687819),(1826,138546586230899),(1834,123709756661965),(1837,64684246675880554179764358),(1844,9298140903428007329856),(1845,9150404801458388541468),(1846,136345952133207),(1848,9298276030114096889970),(1849,11806461178466844139537),(1853,100063678832697),(1854,76169411027718040785748122),(1856,102816619585650),(1857,128105185640494),(1858,96768433111086),(1860,102816149495854),(1861,14020088509750865256508),(1864,842267148361449518),(1865,102815948292142),(1866,113252852031503),(1870,106114953125934),(1883,240188477950899200426019979293),(1886,2914878330610391531537),(1888,96723215973965195295293487),(1889,7600923328665922953231),(1890,9298140877039728304144),(1891,9298239962829606625341),(1894,34155733486838174628380719),(1902,12027736552154121953286),(1906,96723363809133160428929071),(1907,37782510950181813489213480),(1917,131955220553809),(1919,106114751733806),(1920,138553095626845),(1938,9298275989428407902297),(1946,465519862336850895076083253388),(1957,4169401058206564343878),(1960,14429904920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c53c807d0d4d 0x1c40088341116e 0x1e1c2ba84c9009e 0x50a027c0110af2) (w 0x1c6063846f0492 0x1c445b8ad3088d 0x13c08081310012 0x253c35888970402)) (q (w 0x3ac46680110b46 0x39ec058404f8d1a 0x1ac42bc873b112e 0x13e027807191ca) (w 0x239c6b18a49143d 0x15e43e0886f11ca 0x42047c00f00fb 0x13c04740a9986a))) (q (q (w 0xc545ac89e6809f 0x3860088c33068e 0x302a072c6ab009d 0x127c2008b9f1746) (w 0x123c7488a691556 0xefc72d40e98022 0x9c0c3844101fe 0x1762013c3a9128a)) (q (w 0x1fe43548b5d0d2a 0x15e43d487871ab2 0x5c69240eb912e 0x352c6738027173e) (w 0x3a445b801509ce 0x56008884d19da 0x1aa45c68557175d 0x3ac00a8a051066)))) (q (q (q (w 0x1f3444b88e111ce 0x394007804f0af2 0xa640084015919a 0x39614d8010804f) (w 0x42074c3670021 0x25d400840ff86de 0x46e09980108213 0x42096c1310021)) (q (w 0x4bc0084125824a 0x4ae0958010825f 0x42098c33b0021 0x46400841218242) (w 0x49e09380108233 0x42099c36b0021 0xd0c008415d867e 0x61e1a2801082c7))) (q (q (w 0x420dbc3410021 0xd1c00841cd86ee 0x766740801083a3 0x420eecced0021) (w 0xa8c00841f18402 0x80619a801083fb 0x420ffc1ff0021 0xdcc008420986ea)) (q (w 0x8464ec8010841b 0x42109ce890021 0x2784008421595aa 0x8f661080108463) (w 0x42122cbed0021 0x31440084247966e 0x96e18a801084a7 0x4212eccf70021))))) (q (q (q (q (w 0x3a4c008425f9572 0x9a6690801084c3 0x42139ca370021 0x36cc008428399ba) (w 0xa5e3d780108513 0x4214ccb9d0021 0x2ef4008429b9b9e 0xade1b880108547)) (q (w 0x4215ccbd10021 0xc8c00842bd9baa 0xb461948010859b 0x42174ce170021) (w 0x1c3400842f3976e 0x2de05b80108603 0x42089c0370225 0x267400843079656))) (q (q (w 0xc8e5878010862b 0x42192cc770021 0x1a9400843278666 0xcb619e80108653) (w 0x42199c3550021 0xd8c00843359cfa 0xcee1bc8010866f 0x4219ecdc30021)) (q (w 0xe7c008433f956a 0xd0e4b680108683 0x421a2c97d0021 0x2b9c008434793c6) (w 0xd3654380108697 0x421a7cb990021 0x2cbc00843519686 0xd565a6801086a7)))) (q (q (q (w 0x421b1cbbb0021 0x1f1400843658742 0xf601e801086cf 0x420e4c1c90021) (w 0x23e40084369876a 0xc46188801086d7 0x421b6c0371481 0x3cc008436f8d42)) (q (w 0xdc61e0801081e7 0x421b9c95d0021 0x27ec00843759702 0xde6229801086ef) (w 0x421bfc6150021 0x33a400843899772 0xe7e62480108727 0x421d0c3db0021))) (q (q (w 0xdc00042a5854a 0xa7e14f80108003 0x420fdc1fb0021 0x30cc008423f847e) (w 0xed666580108767 0x420a6c14d0021 0x3a4400843bb87c6 0x86610c80108783)) (q (w 0x421e8c3f50021 0x8ac00843d59c72 0x17602e80108457 0x4213ec27d0021) (w 0x275400843db87fa 0x6e00d801087c3 0x421f1c9ed0021 0x3bc00840498092)))))) (q (q (q (q (q (w 0xf96632801081df 0x51a1f7ca690021 0x5440084147806e 0x7a601b81e882a3) (w 0x421f8c9df0021 0xa4400843318662 0xa4601b82b08023 0x60a01bc03702cd)) (q (w 0x20cc05e833d0762 0x1aac4738b8d076e 0x20ac23d844b0a86 0x229c46b810303d6) (w 0x21bc46688e1109a 0x1e1c39d8523112e 0x1dd42d587610af2 0x3c02786710b52))) (q (q (w 0x386c0d34015802a 0x59e247821e817b 0x60e1d982610179 0x22dc0f5cad30202) (w 0x542d1894f02ce 0x229a0b3c84d009e 0x87e47388331b3a 0x38409286ab119a)) (q (w 0x23b4103883484c3 0x984158c899119e 0x59c0708101024a 0x13c00780150d56) (w 0x86c32186a6802b 0xdac2b7857505b6 0x2dda027c125039a 0x239446b805f0352)))) (q (q (q (w 0x1ac4346889714c2 0x22da02fc5790e76 0x20bc328836d1b7e 0x21ac44989d311fa) (w 0x59c02f88e082cf 0x168c02786b10b7a 0x5442685790f82 0xccc74e8b40809f)) (q (w 0x494099832d0726 0x424251864e80bf 0x3bfc5a081338782 0x7c40ee8393034e) (w 0x214c3ec88208437 0x31c445b8ad310a2 0x17c10d81010262 0x1e1c4a786bf119a))) (q (q (w 0x542de85790b46 0x35cc2f5404f809e 0xeb41df8cd7002e 0x17e4668c790802) (w 0xc3c424893305f5 0x1aac09a805f024a 0xbcc0048b4104ce 0x16f40278253034e)) (q (w 0x13e0f881dd002a 0x17e63881311bb9 0x1f040b3826f0635 0x148c2bc85a3088e) (w 0x99c5a04167916e 0x232c0a488a28437 0x242c06d41499092 0x238446688a711ca))))) (q (q (q (q (w 0x9ac45340db916e 0x11fc1128c7b11ae 0x2b4c08e810113ce 0x253c2bc87870a46) (w 0x21342d587610b46 0x7c402f88b70292 0x13e00a804f0b7a 0x199408480611b25)) (q (w 0x111a08ec05518e2 0x1aac2d1894f03d6 0x16f4358811d116e 0x2208ec04f002a) (w 0x52624e832119fe 0x7b41cf803d0179 0xf647284ef03d6 0x22dc01e81eb1091))) (q (q (w 0x16f42d1894f0292 0x47402a804f002a 0x31c42478108807b 0x7ac426411d80aa) (w 0x47445b85a3129e 0x13c00a85bd007a 0x34d43588b12807b 0x233208ec8a5115a)) (q (w 0x1e1c3e0811d0132 0x36fc35586510af2 0x2662de88e10642 0x26435886ab02cd) (w 0x9a401e80150b7a 0x1f6c31b4099809e 0x36fc24e81490cde 0xf9c18e411d8586)))) (q (q (q (w 0x8340a789a7034e 0xb240448ba3075a 0xc7c568800301b2 0x36624e81631bba) (w 0x229c426844b0165 0x4d406c8101119a 0x238419082c3023a 0xf402780150b7a)) (q (w 0x10f416c40b38132 0x367441140d98e4e 0x364438886510ea 0x2a614080a91d3a) (w 0xd241248391112d 0x4d406c886e826b 0x58c0e882810152 0x49456982f08153))) (q (q (w 0x1cec45b80a90202 0x2a62d1894f0af2 0x2124465802f1145 0x94c45b85230152) (w 0xf404c80b301b6 0x5600a85bd009e 0x90c017c0d703f5 0x7c406b8594807b)) (q (w 0x87a027c117000a 0x2384253804f024a 0x3146a085cc809f 0x13c0e4805f0896) (w 0x7c447085bd022e 0xf600a803d119a 0xf8c004812d03a1 0x17e10483f0809f))))))) (q (q (q (q (q (q (w 0x233408b87df1375 0xdba01ec015007a 0x2f9a04cc3130372 0x108c1fd84591a4e) (w 0x15046ad8af1116e 0x28c46681950476 0xba405d80cf052a 0x4b40d38309056e)) (q (w 0x7c402483c107c6 0x264470802903ba 0x22054c015007a 0x34a402740b3825a) (w 0x19b4578404f80aa 0x35c062805f01e2 0x26400480490fbe 0x5740e88369025a))) (q (q (w 0x2a40278099068a 0xf40798015007a 0x22da00ac8cd002a 0x2e3c2778543129a) (w 0x239c1778653180e 0x1ab4437889711ca 0xd2400a83c10d76 0x1e24472403d836e)) (q (w 0x14f422285430b2e 0x13e1e384950882 0x101a02fca9b1681 0x239447388970aae) (w 0x17c0d380ff1066 0x1ab402788b70d76 0x29dc63c8401075a 0xd2400a8219007a)))) (q (q (q (w 0x2464456403d836e 0x22dc1f984ef11ba 0x23941ce886e8153 0x1cec1a48353018b) (w 0x10d206cc1b70af2 0x36e12484650d52 0x388c44e8b530c05 0xd240d380e911ca)) (q (w 0x21bc02f85790e76 0x127c00486ad01b2 0x11fc2d487750152 0x6dc466803d13ce) (w 0xf60f880150432 0x20cc42982071081 0xbbc6b8405f95a6 0x20cc44b86530aae))) (q (q (w 0x1aec43788e511ce 0xd8446a40d9802a 0x1ab406c88cc81d3 0x1ab400a40d9802a) (w 0x36609280d881e3 0x1f441d6403d807a 0x2a209aca5d14ee 0x233400481351a46)) (q (w 0x193c23f84a30932 0xf463881f1002a 0x7c4634403d8b7a 0x281209ac03d0153) (w 0x1254027853d173e 0x13e63c8401075a 0x13bc329876d0829 0x21bc47288e705de))))) (q (q (q (q (w 0x225c02788b7109a 0x4d453b86ad0d76 0x13e00a803d0262 0x28d43568e4511c9) (w 0x233402789e708fe 0x4c414081f1002a 0x2b5c5a0404f807a 0x13c08480e50666)) (q (w 0x7c401e81310402 0x36c449403d802a 0x2b4c420404f8d52 0x36e3a2894f0722) (w 0x36410c83b30179 0x168a06cc03d002a 0x22dc124826d01b6 0x31c41a483110202))) (q (q (w 0x4d62de815d03a2 0x4d40728ad714e5 0xf600a803d01b2 0x17e2d1894f00bd) (w 0x17c06cc72311a9 0xf202fc5a301b6 0x66201ec0150d66 0xbc18540db805e)) (q (w 0xf406d8014826b 0x33c68583c081b7 0x5260f889e70416 0x239474281c31199) (w 0x39c20a4c6b30292 0x1acc35681d90572 0x1ab407f804e82cf 0x7440db8d030692)))) (q (q (q (w 0x9245c48a9b0512 0x16f40b380290292 0x13e01e801501b6 0xf0206dc02f0011) (w 0x13c0968a7308de 0x1e1c28282928293 0x135c41741678af2 0x3c447381671126)) (q (w 0x4940a4824908ca 0x46c09680db0052 0xf400a86b3009e 0xe3c5c3843a802b) (w 0x1d1412d81b70692 0x225c12d8c690b46 0x5412d8d7f0d62 0x860108a22807b))) (q (q (w 0x96c01e804f8dda 0xf1c5e9403d802a 0x1aa41a481b70152 0x355412486b1112e) (w 0x96c00a803d1446 0xf604784a700e2 0x224442089870a19 0x8f408280aa80e3)) (q (w 0x388c42688691046 0x1a341a481cd00e2 0x1d5a038c5a30e8a 0xebc1e388b709de) (w 0x1c41e88a23109a 0x233447286b10742 0x1c6253803d002a 0x23e1e083891afd)))))) (q (q (q (q (q (w 0xe4c0d38eff009e 0x16f40ee83a1002a 0x60c038803d0d7e 0x3a745a081a68153) (w 0x21d2055c1dd0726 0x36e6af886900ee 0xe241e080ab0d7d 0x16f401e8111116e)) (q (w 0x5403885790f0e 0x84c00440ab8152 0x69c2f5866d0376 0xd4412f8e9d19f6) (w 0x9140548071002a 0xf601e80ab0766 0xf421982ef15c1 0x2a4038801501b6))) (q (q (w 0x2ac0b1834911ca 0xc546d0403d919a 0xe843488249009e 0x1ac444b88e510de) (w 0x1afa01ec03d002a 0x26ea01ec03d001e 0x860ae81090042 0x230a038c03d094d)) (q (w 0x54038827f0076 0x20a201dc8cd007a 0xea01ec1811056 0x172c16c40718d56) (w 0x1cc1fb81b315be 0x1dc2228455087e 0x12cc51183af11ce 0x1e1c2d187270742)))) (q (q (q (w 0x42c2d587990af2 0x235c43788c3021e 0x54426850d11c2 0x18458a407380e2) (w 0x2f941c48009002e 0x86c368815a80c3 0x42c0878d7f0016 0xe84476889d15a6)) (q (w 0x168c4a78579116e 0x120411240a99186 0x10fc00583af081a 0x2b4c0878d7f1446) (w 0x1dc586844509da 0x168c4a788c30152 0x69c03088b70742 0x94c35b83a103ba))) (q (q (w 0x83405e40618b7a 0x60c01080a5026e 0x184426402184a6 0xe8403985bd0042) (w 0x86038803b002a 0x239c4618efb00ed 0x8600a80710042 0xee1d08d0d1afd)) (q (w 0xd9a010c0211199 0x1d1471180618692 0x2c423783c10b46 0x1d1417786910492) (w 0x225c43788e50b46 0x2d041994071801e 0x84359807080e7 0x2f02038c1350043))))) (q (q (q (q (w 0x23842bc8787094e 0x10c06b810c814b 0x5405288e5061a 0x10e46680710042) (w 0x37442f28ac50d51 0x6a424285c90ea6 0xfdc1d7836f15be 0x69c21f84410612)) (q (w 0xc1c222845108aa 0x239c07585eb184a 0x26446b88971e02 0x1e643e685a30e8a) (w 0x23842bc85ab1186 0x10c35980290d56 0x1c646680150042 0x2660ee80490781))) (q (q (w 0x1aac2bc87871781 0x10c038801511c2 0x1c646680430d66 0x40450b846d07f1) (w 0x11fc04c833f01de 0x197c14f8215019e 0x7240ec80150b7a 0x10c03886b311c2)) (q (w 0x2ffa00ac8cd0042 0x8ac09788b71cda 0x230a010c8cd002a 0x8401d4043951e) (w 0x22a2038c0150456 0xd6c0ea82410fba 0x2394437827109de 0x8ac45b86b10d5a)))) (q (q (q (w 0x239408f88e6814b 0x29408886171186 0x8ac2bc8787116e 0x540108071119a) (w 0xee115803a814b 0x2a62de81311bdd 0xa04599832b036d 0x350421d852b0552)) (q (w 0x16a43ba88b7017e 0x388c18240ab8456 0xeec47283490c26 0x29445b80ab07a2) (w 0x1e1c39d86b10042 0x8ac038886f0af2 0xd6c1d540b1802a 0x2d541828437017e))) (q (q (w 0x15e43c384ef0c26 0x84447285a90eea 0x2c408c81270152 0x29411588b710de) (w 0x5435880710042 0x388c73440a9919a 0x2e41e040b189de 0xd2405888e481e3)) (q (w 0x1cec05280ab07a2 0x1e1c45b81110d76 0x1c411580a90af2 0x1072038c0150042) (w 0x844052ca17017e 0x2a443780710232 0x233400a822b0042 0x4ac0938d368043)))))))) (q (q (q (q (q (q (q (w 0x840a2801480e3 0x22dc6a58bfe8043 0x15411580090172 0x2942054c015025e) (w 0x14f42a180a900f2 0x2a600a812f002e 0x3841ed8c470781 0x2ae0548015025e)) (q (w 0x5f40b986ab0731 0xd0c1e080df076a 0x4bc1e8822b02e2 0x2a400a80210156) (w 0x23842788f4a8157 0x1acc48588a7102e 0x8405480ab017e 0x233400a822b116e))) (q (q (w 0x2ae35580208153 0x742058c4f10281 0xf6c63481b501e2 0xec05885a90eea) (w 0x5411588b70152 0x174019839881c3 0x2e41e08def0212 0x28c32740338456)) (q (w 0x1aac01980df03fa 0x8ac01080e107a2 0xce00a80a90b7a 0x33aa02ec0b10369) (w 0x19b40fc83fb177e 0x1acc3558af50446 0x15e40198787017e 0x8ac45b80210076)))) (q (q (q (w 0x22da019c0a9002a 0x285c6f7822b0086 0x16f41e981310156 0x46408080a90456) (w 0x10e00a8033024e 0x204202ec0bf00b9 0x2ac50b8a8f017e 0x2a445b80b10422)) (q (w 0x10c01981190202 0x88a055c0150456 0x4242f583fb017e 0x1acc3558def142e) (w 0x8ac01085bd0156 0x49c09581190152 0x233402180150066 0xdbc04c83e48067))) (q (q (w 0x10e57082e50196 0x58c19381dd0091 0xa444b80430692 0x10e01980150042) (w 0x2b72024c0cb1951 0xb940148897143a 0x4ac09380490132 0x5401080330086)) (q (w 0x1ae4357807c802b 0x279a010c0150d7a 0x3152019c3c1093e 0x126429e40438276) (w 0x395402140498abe 0x1540c185bd0266 0x109a021c0150092 0x54024849d0ac6))))) (q (q (q (q (w 0x60c0f8813280fb 0x298204cc0210b7a 0xa1c32440a98492 0x16f402481b70157) (w 0x2c601080150d5e 0x229c4858ad91795 0x3940d3821b109a 0x7744f3847f0162)) (q (w 0x1f445b80990006 0x1f60c180210086 0x5204cc6af0029 0x1ae400a40b18d7a) (w 0x3c607282b681c3 0x23a086c2df116d 0x1f42de81f10042 0x13c12481f6811f))) (q (q (w 0x1f405881f1011e 0x51c0af8b12809f 0x1f6487872705ae 0xf041c488b710de) (w 0x2ae10080aa811f 0x23c67f849700e6 0x168c2d486fd009e 0x842de80b10132)) (q (w 0x16a437e807c80e7 0x1cc43788b70b46 0x2a402780b10042 0x2c42bc873b109a) (w 0x1af42bc8966809f 0x540b1834910de 0x2132027c04f11ca 0x13e0278073861e)))) (q (q (q (w 0x7741e0821b034d 0x23e52482d480fb 0x13e00a86b5009d 0x1d145998ae91af9) (w 0x11fc41985a3044a 0xd3c5988179030a 0x1242de86bd0d5e 0x22dc00a812f0086)) (q (w 0x10e010804f0456 0xee021803b009d 0x21c2024c17f02e1 0x2ccc6d140a994ca) (w 0xd241c78dd71136 0x2a416a8281036e 0x1c9c3e080490876 0x168c2bc87750e8a))) (q (q (w 0x1af411588b70b52 0x1ae401d804f002a 0x2fc108403b802a 0xb52058c04f0093) (w 0x2a42d187270072 0x1af42bc87c10876 0x8411580150162 0xec09385bd0086)) (q (w 0x8600a86b9009e 0x8401cc6b50029 0x1f546f8880c8043 0x10e2a68a8e8077) (w 0xf8c0e880bb0781 0x13e010802f00aa 0x239430182ff103d 0x13c051853d0a86)))))) (q (q (q (q (q (w 0xa4357889715c2 0xf0400a83270692 0xbc02a83e303a2 0x1ad4010842f0392) (w 0x33c6bf404f802a 0x84c1f181d10782 0xd2444b86a90492 0x13c0178029064e)) (q (w 0xbfc7a8404f8042 0x28e1a4889715c2 0x840f880d70065 0x239405181628153) (w 0x8401480a90147 0x13c1a183c08153 0x142ca83248163 0x840f880990162))) (q (q (w 0x60c02780a90b7a 0x2b8417282e28153 0x44606b80208163 0x8408880cf0781) (w 0xe1403786ce819f 0xc8c1568833033e 0x6e40eb8257034e 0x38c0588ae10d52)) (q (w 0x16a437e81dd11c2 0x230c4538029112e 0x1f7c058406f8692 0xd24037808b0782) (w 0x840148897036e 0x2c654f87f080df 0x196032844f0b25 0x13c054806f1099)))) (q (q (q (w 0xf8c10d80b080df 0x19403782810512 0x213445385a50f6e 0x7c404c80cf053e) (w 0x238402785bd03ba 0x28a037c0a90042 0xa7414440a38052 0x1f7c1f140cf84ce)) (q (w 0x2c406782131d0a 0x74414088a700ca 0x1edc04c80a3109a 0x2a4037833f0b4a) (w 0x1ad401088e1009e 0xc3c00a86b9002a 0x46c004404f909a 0x7c45274065825a))) (q (q (w 0x374a037c04f0042 0x225c570839105fe 0x238401481870692 0x1d1400a8abb0182) (w 0x2394010804f0b46 0xb844dd401580de 0x1c4010806f002a 0xe40708021009e)) (q (w 0xaa41318a38802b 0x862d48775116e 0xd2444b849110dd 0x69c0de83e88073) (w 0x5405683c0809f 0x48c01c406f995e 0x388c4754039836e 0x279a04cc8711132))))) (q (q (q (q (w 0x9c02740a38946 0x32bc0ee801500de 0x77c237404f8072 0x23c6f0406f8796) (w 0x21342d1810d0e4e 0xccc163807d00de 0x13c08480e503fa 0x540f882010246)) (q (w 0x31201cc0390502 0x60a027c1630692 0x1be35d80398072 0x5dc1f78a951299) (w 0x13bc40d408f809a 0x2a644e889316a6 0x2a471182ef136d 0x1bb4062c1a911ca))) (q (q (w 0x32bc19781a705d2 0x206a067c34903ba 0x208c4e6886b0aae 0x3582070c87310ea) (w 0x382071c0150476 0xcbc0d382e9019e 0x22dc1a481dd195e 0x1bc04780e30d72)) (q (w 0xe465783eb0782 0xf146d5408f802a 0xbbc50686f2819f 0x2a650b80a9080e) (w 0x20e424381050a69 0x36ac1d780a9118e 0xba450b80e1055e 0xd240ee832f034e)))) (q (q (q (w 0x1ae465780cf116e 0xf0403781b7011e 0xcbc0d382b707d6 0x77401c8caf002a) (w 0x1bb42e88daa811f 0xf04013808e8153 0x5419781a707d6 0x23e65781dd0072)) (q (w 0x541e0837b0b29 0x3362067ccaf03e2 0xd240708caf018a 0x32bc19781a701fe) (w 0x127c35c88b703ba 0x279c35680cf000a 0x23c0f88039002a 0x15345eb40c580de))) (q (q (w 0x1cf44e888c311ce 0x21bc47288971c46 0x6dc1a480c501fe 0x1ab419781a700de) (w 0x77400a8039195e 0x230c20288e6818b 0x388c39e89d1119a 0x112446a40e1912e)) (q (w 0x1ab401c40e39192 0x1ee431e88c2821b 0x225c43782ef010a 0xa0403788e70ca6) (w 0xdec45b88e5038e 0x69c01380cf0782 0x5401c8caf065e 0x23c08680c503ba))))))) (q (q (q (q (q (q (w 0xb2c49d406f8306 0xf4403f81dd034e 0x5403780530782 0x7c15040538072) (w 0xf0405582f90c56 0x1ab44f380a30932 0x14c0f88039002a 0x251a042c06f036e)) (q (w 0x17cc313862900b2 0xf040e3838b0816 0xb2c32584a1092e 0x7c40ee801501fe) (w 0x23e03f81a680b3 0xe400a802d00b2 0x103c03781b703ba 0xa3c466405983e2))) (q (q (w 0x285c44b886f11ca 0x2ac07f808e8157 0xd240428059116e 0x1ab435c86bb036e) (w 0x14c0ee8039002a 0x80403f833280a7 0xe40378053002a 0x21bc4da8e2280a7)) (q (w 0x239474281a9112e 0x7441a48ad70502 0x1aec02981630766 0xf0201cc0730072) (w 0x253c15f4053813e 0x37d417780e680b3 0x239444b88e7119a 0x18ac150406f90de)))) (q (q (q (w 0x23bc50988d080ff 0x21600a8039195e 0x134414c82730811 0xb945bb8adc8157) (w 0x33f447080850532 0x21600a803909a2 0xb14062c3670011 0x2c0421081a7003e)) (q (w 0x13440ee81f1195e 0x39e00a8039010a 0xdc45c482d1044d 0x21426880e71d0a) (w 0x11ba073c0150072 0x27c004801f00fe 0x76411f81f10156 0x5401c808501ce))) (q (q (w 0x126c6ad841e8073 0x110426c8445075a 0x1ad415b85d50152 0xd640d3802705d2) (w 0x5401c8ba503ba 0x9645f8407f995e 0x10e4200868b075a 0x543768c790ba2)) (q (w 0x9c0db82cb04e6 0x7741ac81a70782 0x21600a8039174a 0x74c4268a0d1385) (w 0x139c154876f0f0e 0x2a4345409f916e 0xf140428a17013e 0x1ad415b807f075e))))) (q (q (q (q (w 0x6dc16582e904e6 0xd640d383c1004e 0x77400a8039195e 0x1b445c288cc80ff) (w 0xfcc2868013006a 0x1dd437e8d67044a 0xeb4208884d0b52 0x4e01c80150bee)) (q (w 0x22dc0098ba70d15 0x279c019847f0936 0x9cc35a808b03e2 0xf0401381b70596) (w 0xe46578359034e 0x4e03f81dd002a 0x17ac0fc81050a19 0x4c50b884d119a))) (q (q (w 0x1ad4174883300fe 0x69c1e08027056e 0x5401c8caf06b2 0xd2416e401383ba) (w 0x69c01381b70067 0x5401c8caf06b2 0x9241e086b703ba 0x2382009c0390026)) (q (w 0x15e446687a918c2 0xebc0d640278492 0xdec2ef80cf116e 0x5400281c707d6) (w 0x17a009c013195e 0x1fe1be88b70492 0xdf42eb85e1004d 0x14c65781c707d6)))) (q (q (q (w 0xe400a80130d6a 0x2f2009c0730306 0x99c3764027860e 0x261c745889280e7) (w 0x92432881130d52 0x1bb4204868b095e 0x2b4c01a84e7044a 0x12cc37e87cd0eae)) (q (w 0x1adc35a85a90af2 0x19444cb40858692 0x1494376864b0492 0x22e3ba838d08fe) (w 0xe4404fc2490dd9 0x1b62045c08b0e86 0x2b4c37b88cd1e02 0x239c46188970116))) (q (q (w 0xd2435b86b5109a 0xef41e281cf116e 0x2341d781bd0d56 0x22e00a80130072) (w 0x1d0c494898f00b5 0x225c5bb8391114e 0x2384039884d0cda 0x6f435b86b50d56)) (q (w 0x22c05180150072 0xf440848349070e 0x4c35b86ab0782 0xe40ee81a703e2) (w 0x6dc042884c80e7 0x3b12042c8b70c8a 0x17ac37e8c3b1162 0x19b442688cd0b52)))))) (q (q (q (q (q (w 0x21409f83348117 0xf2c04589e70c8a 0xebc03983c90436 0xd6404681bd0bf2) (w 0x1aac0ee81f1034e 0x4c01c86b70d6a 0x271a039c183002a 0x2342fc81ab078a)) (q (w 0x17a042c0150072 0x22dc124808b024a 0x14c10d83cb05f2 0x69c1ac808d010a) (w 0x1adc35a86ab03ba 0x1cc08080150072 0x17e106832c80a7 0x25c2c881510b31))) (q (q (w 0x35745a286830d0a 0x110c2228a190ba6 0x1145548379109a 0xb3400489bb0236) (w 0x17c0cb805105ee 0xe9401380bd0342 0xe435b86b50d56 0x1cc08080150026)) (q (w 0xd844f2402780a6 0x233447388970b2e 0x19b4166800906f2 0x1aac124829d043a) (w 0x20cc05e8a730072 0xe435b86b5062a 0xe94013805300e6 0xa8a013c01500a6)))) (q (q (q (w 0x9c1d981f116ea 0xcca022c0130072 0x92417c40338066 0x68c35b80450066) (w 0x4c01c802704a6 0x2bdc1c888928067 0x11b4273873d004a 0x9241a485cf0d16)) (q (w 0x8c41bc82831376 0xc541e080650e36 0x1adc35a86ab069a 0x198c0728253002a) (w 0xa8c053810108fe 0x189402c87b0804b 0xeb402b842d088a 0x125c01685e10bee))) (q (q (w 0x103c01c88e10716 0x541be82490006 0x36c172876c805b 0x36e4219884d0b46) (w 0x11645b84a5119a 0x1140168a9908dd 0x39435a80ff024a 0x40435581a50c22)) (q (w 0xcc0128017014e 0xe435b80270546 0x127403f402d8026 0x94001802d026e) (w 0x1ad40198101014e 0x1aac01382a30d6e 0x1acc00a80130072 0xc2420440138072))))) (q (q (q (q (w 0x4c268803906de 0x7c0ef4013802a 0x2392012c0ad05f2 0x8ac05c843b0856) (w 0x9f41e0886f0246 0x9400a801303ba 0x9600a81dd034e 0x13a013c2f702c5)) (q (w 0x9409185790e76 0x9141a08008804b 0x2641818896805b 0xd2455d85790e76) (w 0x9f407883330d7e 0x48c01281a3034a 0x10a2012c013002a 0x49c095801503ba))) (q (q (w 0x29446640338026 0xe611586b10d7a 0x2fc21d8add112d 0x2b417c82490072) (w 0x46409581270012 0x4c00a8025025e 0x7740198026804b 0x54009822b0036)) (q (w 0xd2404f82dc8037 0x2340de801f07a2 0x6c01286b7034e 0x2200fc1dd002a) (w 0x92400a837d1276 0x198c199834905ba 0x1adc0f8801f0346 0xb200fc01b004a)))) (q (q (q (w 0x5400f83a50766 0xb0200fc01b0026 0xcc03e8e830356 0x46435a812f142e) (w 0xf0400a80250d56 0x9e009801f024e 0x23340a581f915e1 0xa8c23f8017017e)) (q (w 0x40411583c1004e 0x1ad40978a17024e 0x4c00f81190036 0x49c21480250d56) (w 0x4c00a801f0256 0x540ee808e802f 0x49c122401f802e 0xd0400f83a50012))) (q (q (w 0x5600d80150026 0x7e41986b900dd 0x22dc0d1833301fe 0x1acc35d80150456) (w 0x5c009801b0d5a 0x5408c801e802b 0x5c35686b30d76 0x56009822b116e)) (q (w 0x32c06882a50011 0x3292009c013002a 0x235a00aca2902aa 0x16ac4d481f312aa) (w 0xd240b1801304a2 0x21bc00984830f5a 0xb9c169401791c2 0x2a0c009401b850a))))))))) (q (q (q (q (q (q (q (q (w 0x25e414581f4803f 0x8e44aa88e5185e 0x1b5400d85ab1352 0x8b45b9401b8b4a) (w 0x7c46b801b0966 0x225c426886f0026 0x6e00b86b30d62 0x19f433f83df02c9)) (q (w 0xbbc39d87c11c46 0x9635c800e803f 0x169436a8a4705ad 0x7a013c8e50362) (w 0x22543298691049a 0x9401388dd11be 0x21bc00985790c2e 0x16a00dc01b002e))) (q (q (w 0x1104222847108d6 0x5c359801a803f 0x6e0d88704802f 0x962d589a90469) (w 0x9e031818b0ffd 0x5e426830f002d 0x67a016c05103c9 0x30a4019c79d033a)) (q (w 0x2e8476e8d3c8073 0xcc3a581f50916 0xbac17387750f52 0x35343d685a90af2) (w 0x12ca022c78d00da 0x2134009804f9d2a 0x10bc022889680a7 0xb445b88e10026)))) (q (q (q (w 0x14c2e084b3195e 0x36545b3402d802e 0x3ec0108a3907ae 0x48c0164021916e) (w 0x242358a1a805b 0x37460140458ffe 0x9bc46640579192 0xf3445b88e500b3)) (q (w 0x1ae43598013195e 0x1a4217802080b7 0x12cc02d86b900da 0xf3401686b30b82) (w 0x4c00b8053195e 0x184a00bc86f109a 0x21ac4e68cdb0672 0x866dd8873116e))) (q (q (w 0xb618981c106dd 0xe3a02dccfd002d 0x92c12682f5158a 0x17e39d878700d6) (w 0x294a032cacf0025 0x1b40c580930122 0x16943db850d0966 0x1be036818a80d7)) (q (w 0x279c2a0804703a1 0x233c10188c480e7 0x24090816280fb 0x8cc0f982bd1066) (w 0xb941a4836f0352 0x4c6a687ad13ae 0x34a447388e100ff 0x1acc2d187190e8a))))) (q (q (q (q (w 0x5c02986ab00b6 0x184c1ae8eb6810b 0x5b417e81c512be 0x263c2bc88c7117e) (w 0xcda045c2b30b52 0x236009805507c6 0x25da047c0550166 0x116c3f68487027a)) (q (w 0x64a048c88f1122 0x7cc3e48985088a 0x2332049c2b304a2 0x1eb4128808b0406) (w 0x22dc357807d1a9a 0x23c048842f0d1a 0x2fcc259801300c6 0xa42e08caf03ca))) (q (q (w 0x22ec03588bc8117 0x2ec14680fa812f 0x24e204cc5c10012 0x2c402083a9027a) (w 0x121c0f285a50f6e 0x1046ca80008083 0x1eb415980991186 0x10bc167807d1a9a)) (q (w 0x22c04b806d00d2 0x12cc04780630122 0x79401485c117e6 0xf72020c013195e) (w 0x2ec15e82e30032 0x1f6009800907c6 0x1f40498aa902c5 0xd2400080b108d2)))) (q (q (q (w 0x35343d682e50566 0x1a42bc87a9059e 0xebc5d083bd00da 0x16a43ba8041020e) (w 0x18c048808b012e 0x12cc2d287b7011e 0x168c38c85c117e6 0x4c65781e50052)) (q (w 0x23ac0c588ec8003 0x41c1d78ba10002 0x24404580970082 0x12cc0368063011e) (w 0x2fcc0f285a90eea 0x14c0148013195e 0x234a000c085002e 0x1ea446588cf01ee))) (q (q (w 0xd2406240418af2 0x1fca03ec0130f5a 0x3cd2013c0271b2a 0x63c02580230452) (w 0x8e09080070026 0x1f2013c06d004d 0x275c41980270046 0x12cc3d6834911ce)) (q (w 0x233435785bf0e8a 0x168c0478029022e 0x402d88e10026 0xbc00b8053010a) (w 0x23c2000c01700a6 0x8e46988c7167e 0x2272013c0e311e1 0x207a025c89b08be)))))) (q (q (q (q (q (w 0xe5432982ff0192 0x139c2bc87c10cf6 0x1ae4011405b809a 0x139c2f0804b00b6) (w 0xa402682651786 0x16a44c78caf0d5a 0x116a025c5790f82 0xa4447808f0d72)) (q (w 0xa60258caf17e6 0x1ae403580271179 0x12c014808f11ca 0x32bc5f986ad0026) (w 0x14c0008085002e 0x35c35c830a804f 0x5c04280270002 0x1ae40fd830a8053))) (q (q (w 0x5c00080270052 0x6426808500a6 0x5e0b884750011 0xd2401283c31d85) (w 0xa9c1ba81b703e6 0x13c436e40278fce 0x224c599880b18fa 0x2adc0da402989aa)) (q (w 0x12e2d4877500ba 0xc5a02dca2f0001 0x206202ec24709c6 0x17ac01d82ed0896) (w 0x285c4668ee501b6 0xdd4023805d0866 0x1c2d18745195e 0x1aac009805b06aa)))) (q (q (q (w 0x22dc00080d31b16 0x16e63483368077 0x11d40b8405d8026 0x1354042c05d00d7) (w 0x81201dc0010076 0xdd4153808b834a 0x35b401d408f866e 0x21c453403b995e)) (q (w 0x9470a8acb1d86 0x1eb2048c66d0fce 0x5cc46680870faa 0x2440b88acb1d86) (w 0x1c1ba81f3004a 0x1aac338800100ba 0xec33687e70b82 0x22c01340258026))) (q (q (w 0x94001800506ea 0x1eb2012c0130076 0x22dc014802780c2 0xee47080b9019a) (w 0x11ec63e8ec708f1 0x21bc4668ab30bd6 0x1ac02380c3114e 0xec00483751c7a)) (q (w 0x263c00986ab0002 0x12a01dc0250b52 0x5d40148ee50b2a 0x2fc0698171116e) (w 0x1d1401d8003000a 0x1aac00080130b46 0x1c6344029804a 0xac0f9837503a2))))) (q (q (q (q (w 0x4c01487e7004a 0xdd40f9802a800f 0xa400380050fce 0x362003c013004a) (w 0x263c3d687d508f6 0x285c21985a90562 0x4040978119004b 0x400980070053)) (q (w 0x8cc13a40078d56 0xb1463181a90866 0x6dc19a81f3008e 0x5c40bd80f303a2) (w 0x3ac449402b9c7a 0xa2201dc899113a 0xd240b181b703fe 0xac3f3803b0722))) (q (q (w 0x1c643a285a9131e 0x8da025c0d50b46 0xdbc03f81a91596 0xc4c3f388e70076) (w 0x354004804b0056 0x32c38c85a9131e 0x1aac00385a30e8a 0x406880130002)) (q (w 0x4c3558029000e 0x2d743f940078002 0x31d41128487117e 0x263c3a28a17075e) (w 0x168c3f38173062e 0x1ac64e8caf0b52 0x22dc00483e100aa 0x1c355801300a2)))) (q (q (q (w 0xe041fd40298002 0xf5405c8b531016 0x238444e889301d6 0x4c01488e1004e) (w 0xa600080070d56 0xa41e4801d07d9 0x275c401401d800e 0x3b94176881f1032)) (q (w 0x1f9c00a87048053 0x30c437802902ea 0xdd41f0805503e6 0x263c00080130012) (w 0x225c2d187450b52 0x56355801d000e 0xf8464e81731409 0x225c00b83c30012))) (q (q (w 0x400986ab002a 0xdd40ff8396802b 0x4c01388968057 0x2b2200ac01511c2) (w 0x202c16b84f117fe 0x168c39385a90eea 0x218c0d888631126 0x6c2494027912a)) (q (w 0xa40ba87e7079e 0xdd40f9802710de 0x5c435585a30e8a 0x1406980bf116e) (w 0x4009801d002a 0x22441828a8e802b 0xd84416401b9126 0x6c54787ad1192))))))) (q (q (q (q (q (q (w 0x22dc3558a170562 0x4bc08c810101a6 0x4c00080150422 0x256454788c4802b) (w 0x4a4734401b919e 0x61a00ec88f1126 0x6a4170823303e6 0x35341a482e506de)) (q (w 0x168c38c80130f5a 0x23406a801d11c2 0x1c00086ab1a52 0x546948211002a) (w 0x274a003c001000e 0x17040df8d4d031a 0x238444b80158396 0x9e0038013003b))) (q (q (w 0x9ea014c7e702b1 0x32bc21d83191a9a 0x1c00080130186 0x64201dc897004e) (w 0x4c02a800900c2 0x1e3450a8cba8097 0x39ac5ed89d31a32 0x1f9c0b98add02de)) (q (w 0x22dc1f0806b193a 0xd2406285a9131e 0x225c01d804b0322 0x9c00380010026) (w 0x224c5ff89e8804f 0xdfa01dc5a90eea 0x54c1a488c50502 0x12fc01d81911a9a)))) (q (q (q (w 0x2fc45b8d3b0876 0x4009802701a6 0x25bc50a4027800e 0x35344e98e6b0b2e) (w 0x233a01dc5a9131e 0x16a44c7803b0bd2 0x94405f81428077 0xfec06189068097)) (q (w 0x233c00d8959116e 0x46410888970096 0x4c0138101025e 0x33f400dc0070002) (w 0xd240a6807c804f 0x9c00080130f5a 0x227a025c8e10036 0x63445688a10892))) (q (q (w 0x35446681170b82 0x6c00380010026 0x12e470804b004e 0x4c3d683490651) (w 0x11143e4816280a3 0x3046a08d9b0b9a 0x1dd41a480d500a2 0x1c00985a90f5a)) (q (w 0x6c013804b011a 0x112445c40278002 0x35446788eb118a 0x4025808d004e) (w 0x4068801b000e 0xc142f540278036 0x3502025c89318fa 0x327c020803d017e))))) (q (q (q (q (w 0x2b7401282e50d1a 0x404009825101a6 0x6c09581270012 0x9c09781190096) (w 0x6ba012c0070002 0x233c47588c512b2 0x4bc08080251152 0x49c004800b0232)) (q (w 0x400380270256 0x4ac0938009005e 0x1e000801b004e 0x104c47f400b8d66) (w 0x168c39383fb041e 0x6c20d886a8037 0x168c21d8727062e 0x32bc27185430186))) (q (q (w 0x11c6318541068e 0x400983750012 0xd240708ccc8037 0x10ec29582810462) (w 0x24356886f0186 0x6c2d187450002 0x1c8a00dc0070016 0x1ab42c640259b16)) (q (w 0x1ac0b880df02e6 0x263c00380010012 0x6c45b800b0b52 0x224c03387f4804f) (w 0x9c0f9806b1146 0x400983750012 0x6e00d85a30e32 0x22dc1b286ad1c1d)))) (q (q (q (w 0x2c00380cd1a82 0x4c000801b0172 0xc04780128037 0x107200dc01b000a) (w 0x38f40b8817b142e 0xbe3568006804f 0x204a01ecbff116d 0x224c46988d5016a)) (q (w 0x3040798d41007a 0x5340238349076a 0xd9406a859518c6 0x4009802f01a2) (w 0x354000403d8036 0x9c3f740418036 0x32c6a080091b36 0x263c3ba80010182))) (q (q (w 0x1ab4020800b0b52 0x344003801b007a 0xdd200dc0010036 0x11ac06680090f92) (w 0x334047403d8002 0x106009800100aa 0x1fd43f08ec501f1 0x10ec44b85b70ffe)) (q (w 0xf402080c30016 0x1c00980010d5a 0x214000403d8036 0x4c02a805a8083) (w 0x285c03c882e8097 0xf841d781730882 0xd842438009071a 0x116c0c48ec11472)))))) (q (q (q (q (q (w 0x263c30b80130042 0x15e43e085a30e8a 0x15c2d280070082 0x12c2d487750016) (w 0x22dc01780010036 0x23a010c03d01be 0x4c01085c10056 0x8a010c01b007a)) (q (w 0x2e46a0843b09ba 0x12c00580570042 0x263c3ba801b0002 0xbc01e88b70b52) (w 0xc002808e8017 0x2002c0130016 0x3b9c45e400b949e 0x93c49b81610d52))) (q (q (w 0x1734762844508ae 0x366c011802707f6 0x1dd44c7874513d2 0x1acc6a085a90b46) (w 0x354060800b0d5a 0x23400380010026 0x1406880050036 0x81c41640058002)) (q (w 0x2c5200dc14b0017 0xfec273801b08fe 0x1ab450b88e7119a 0x4bc08c88970422) (w 0x10c005401b8202 0x22dc46686ad11ce 0x40400388970036 0x4002812f0232)))) (q (q (q (w 0x1e3578005801e 0x2e57082211001 0x2a00dc6b50009 0x310c419400b8b6e) (w 0x1f9c44b88e709ae 0x1400386b91576 0x12010c0130002 0x1e3a010c0210d7a)) (q (w 0x4ac0038d370232 0x6c0008021024e 0x168c3a2807a800f 0x8402480068037) (w 0x600286bd0002 0x1600080650391 0x2a543308bcd1d99 0x351c56883ad0a86))) (q (q (w 0x127454580af063e 0x1e0008013025e 0x205a010cf011d99 0x4c00380210b3a) (w 0x225c46686ab11c2 0x5c2003c8a700a6 0x11c044825d029e 0x2a2c18f8ddd15a2)) (q (w 0x207a013c12f093a 0x841768cb900ee 0xbb46a640218896 0xe0c406402b9026) (w 0x21bc013802b0042 0x94400385090d56 0x4c44b805311c2 0x16744dc40078002))))) (q (q (q (q (w 0x2334453881709e2 0x22dc009889711c2 0x35340094007800e 0x9e6a688e08043) (w 0x225c00980070876 0xae2188c14800f 0xbe2bc805f0d51 0x21ac65282ed04ed)) (q (w 0x1a01ec0131026 0x6c413b40418d66 0x3772024c8150087 0x12e097825d1bc6) (w 0x20cc1fd83611e49 0x1e1c3f78d8b19f6 0x9446a40518af2 0xd2402580511c2a))) (q (q (w 0x10ec00086ad15c2 0x14c44b80070082 0xaec54040258026 0x92c20b84bb0d26) (w 0x336c2c083950c26 0x8c5708add007a 0x12e00985790f0e 0xdfc028c2810a55)) (q (w 0x10ec44b8ae10692 0x15e43780530082 0x203440f8b0302c9 0x8c04d83951026) (w 0x12c3c3824d0b82 0x1ab42bc8ae115ba 0x15c43780130c2e 0x10ec01288b71a82)))) (q (q (q (w 0x1e44b80070082 0x6c00940238d6a 0x1ae40118897004b 0x1d414c4007800e) (w 0x8e000834b0382 0x68c1d180310105 0x16241c383a7084a 0x2af414b85bd0046)) (q (w 0x5c424c814f0336 0xfc1a48073068e 0xdfc0018217008e 0x4c0978a4f076a) (w 0x1c0ec889700a6 0x35402940038002 0x1e1c13a4023800e 0x2da018cd4d0af2))) (q (q (w 0xb9414c83310382 0x8c14f85bd0062 0x225c029801306ee 0xc000800703b2) (w 0x2ca461e868a8047 0xa640d385cf0cc6 0x1afc14f8bb5005a 0x4ac19f85bd042e)) (q (w 0x3440658373149e 0x14c01180d5053e 0xe0018001000e 0x20c0d482490e29) (w 0xe9c21282c50032 0x53c2c4819b066a 0xd2424c834702e2 0x1cc0f98047007e)))))))) (q (q (q (q (q (w 0x4bc52783b506fe 0x1ab4009800103b2 0x14c44b80070006 0x8e1b08ae08033) (w 0xb2c14d847f0229 0xb60ec8363066a 0xb940958127193d 0x239c4198023005a)) (q (w 0x22dc000829f0b7a 0xbc3f0402381aa 0x7cc1a48ebd0fea 0x46407780ed06c6) (w 0x643598d410046 0x72444b805301aa 0xc35688e70026 0xf0a001c001000e))) (q (q (w 0x41b183491576 0x225c02980710026 0xa003c003000e 0x224a001c0070d72) (w 0x13427383c50272 0x72421d88e10042 0x1e0008003085e 0x225a00cc0370b45)) (q (w 0x2384355843b1a9a 0xc21781c90026 0x76c46940218002 0x1acc21781c90102) (w 0x1ab401040238002 0x4c17680268043 0x10bc0e4886f102e 0x1acc00188970002)))) (q (q (q (w 0x2740118006804f 0x225c0008003004e 0x40f48012800f 0x1c011c8b710de) (w 0x10bc0e480270876 0x1e44b80010006 0x1e1c470801f0965 0xf142bc8d4d0b6e)) (q (w 0x1a4006401f8026 0x219c39d86e5129e 0x15e42d184b3100e 0x1c00f88b703d2) (w 0x9c21d80210026 0x4001842f0392 0x21d2003c84d112e 0x201c4348873056a))) (q (q (w 0x8bc35c82d7007a 0x35340f38add0966 0x7242d187270026 0x16f408e8001085e) (w 0x1c44b843b0042 0xc21781c9004e 0x225c21d80230002 0xc21781c9004e)) (q (w 0x2a003c84d0002 0x8c408c800908ee 0x44009837f036e 0x1440008ae10692) (w 0x21bc21d88970042 0x9c000842f0392 0x9da004c003000e 0xaa006c0131bf2))))) (q (q (q (q (w 0x8457085b70086 0x24013843b112e 0x421781c9000e 0xa42003c0030026) (w 0x13d42978115012a 0x1c45b80490002 0x2b8456e824b049a 0x724013843b001a)) (q (w 0x225c0008003085e 0x72443780090026 0xe0008003085e 0x1af40014007801e) (w 0x640094003800e 0x2646b80078002 0x11445c2810f0555 0x2c342868d950966))) (q (q (w 0x226444e889100ee 0x1d44019400d9126 0x1ea44af84ed09d2 0x15e40ab82eb05ce) (w 0x17041288d4d0f5a 0x7d45b78472801f 0xbac17384ed09d2 0x7a40ab84b31b2a)) (q (w 0x152400080130af2 0x4471831e8023 0xe6c0094019824a 0x127447088a7003f) (w 0x86001800101fa 0x1aa463a800f0fa9 0x1cec0368147045e 0x2b3c2bc85a30966)))) (q (q (w 0x19c40008021116e 0x1acc46686ab0026 0x2b1401988ec8043 0x8bc3ac874b0d52) (w 0x1b411281470772 0xb9c01a81130f52 0x12cc27684e905d6 0x7a428685790b46)) (q (w 0x19c40008acf17fe 0x49409f85c10a46 0x22dc46686ab0026 0x2435980210032) (w 0xcc86f112e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,152),(2,1499167),(3,6912663583),(4,15435489311),(5,9297861653860683546671),(6,5111761499046967472940991558049823),(7,38385657134217166887830764401639940127),(8,4685749163402310956548483856130079),(9,46),(10,5030631860631918069439663614468143),(11,64684246680382504069898374),(12,9187487475433297330207),(13,9150666030035837132847),(14,74962256262181968531603503),(15,8080619722335448588319),(18,1117024661869609025),(20,74962256118053583094415407),(28,500915584819723044442147087946565055373318),(29,41210936202300299602308591857753923631),(34,614091105789508485208031035408),(38,127008090284239),(39,13824811039),(42,14698537099),(44,1008926721175117855),(53,7896026206101379883147),(55,37783396267782815803916303),(61,96723216235200369813626927),(64,69823546725036846612226079),(80,69823583636539948538257522),(116,9298167872247065714717),(122,9150593972435423985728),(126,1121523315238363289),(129,1441214007528054825),(132,98415552807026),(142,76171477238716124682961010),(145,193),(151,14698143899),(163,130870426222775820641099782),(171,1040445319886340127),(172,9150666030035837517872),(180,23689682958),(181,995412629731557490),(200,74962256118053577792389167),(207,222104838832168),(223,614090802635648843658031538223),(229,74962256289203565623779375),(240,11437233557518913232911),(241,11437233557518913232927),(244,34457595885250522737139743),(247,1824115085355114527),(254,12013690994),(264,10671579270),(271,1135020366264934497),(298,8523382168583600185458),(311,986354845357891615),(312,74962256262181968530825280),(316,986405974259277855),(384,120960977100914),(386,8043645193034236928064),(413,693630217910894639),(423,14698152095),(426,10671562897),(427,106394769933687040634527836),(481,1080943079768686639),(487,1080943079768653871),(490,10671595665),(492,8892299034010014236811),(496,10738720907),(558,10671595673),(590,120410953375858),(593,120410684416114),(601,253966),(621,1585329197751664657),(646,253978),(700,413),(710,871585959134056323021737304151),(715,193520556802128),(721,432),(722,420),(724,428),(777,1585333595798208599),(796,61146921975063847792725458119500890152),(840,66524816007216),(852,4362567728),(874,3449143),(894,3514655),(930,3547457),(932,29058392078),(966,544997681681326127),(982,62126769537071),(1011,1080969473349263407),(1071,544997684231667760),(1161,119311441690777),(1224,2892097),(1257,9150593972441799458873),(1282,138548934615101),(1291,1135030266030686301),(1299,139101106733120),(1308,9150593986729276547159),(1383,5301985311),(1417,9150512907648506642489),(1451,1040451924674601105),(1475,14429659274),(1511,87421443260554),(1517,9150666030035837517881),(1592,1017933926738837618),(1598,8855365002463449587776),(1636,7600923336362504347663),(1676,9150449851753615007760),(1700,106394327572154627270574144),(1702,62126769504303),(1845,9150404801458388541468),(1849,11806461178466844139537),(1888,96723215973965195295293487),(1920,138553095626845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573637 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x31f466481690b2d 0x86009800301fa 0x1524010800d116d 0x4c4498891113a) (w 0x3f4027400d8032 0x22ba010c0130006 0x8e56788ed001e 0xd7c0cf81ef1185)) (q (w 0x51c11786a90046 0xbac17386fd00da 0x7a42d485a30966 0x19c40008021116e) (w 0x3446686ab0026 0x2435980190d56 0x2232004c84d10de 0x40098081159e))) (q (q (w 0x36449889b04f2 0x4c47080810029 0x3c0df40158002 0x7a41378acf17b6) (w 0x40098015116e 0x233c3c688d2801f 0x4c006800f002b 0x1b401c850c801b)) (q (w 0x12cc08188c705ce 0x6442e0878d1a9a 0x23842bc87a90e76 0x21bc00688970026) (w 0x3e356800d8012 0x22b458981e10d21 0x169436a8acf0966 0x4c0048019912e)))) (q (q (q (w 0x13412a89128043 0x8e00180010042 0xc02013c0190025 0x2d5c0fe84a302d6) (w 0x15400087ff008a 0x12cc031802700b2 0x240098023116e 0x2e1a011c86f001a)) (q (w 0x1341e2850b07b2 0x3600680030042 0x23340ab80111471 0x22dc00c88e7112e) (w 0x8c0048013001a 0x289a006c86f001e 0x3e000849d003e 0x3c4468055170d))) (q (q (w 0x72a007c0031126 0x4c004800f0d5a 0x31c084400f801a 0x4638800f00aa) (w 0x3e00685bd0006 0x46137800711b9 0x22dc00880071195 0x21bc004800d001e)) (q (w 0x7a417788dc801f 0x4c0008897000e 0x3c08e88b710de 0x2400685bd0002) (w 0x1cec356807a800f 0x2444b80130af2 0xbbc0f18690801b 0x169436a889711ca))))) (q (q (q (q (w 0x1d22007c0090026 0x21a4286810b00de 0x3c431887310ea 0x4c003800d0b46) (w 0x2134002884d0012 0x92004c6b5000f 0x2444b80070d72 0xa002c84d000a)) (q (w 0x264473940078186 0x1e1c1ab88d48013 0x363d6857906c2 0x23341a78173043d) (w 0x2fc19d400f8006 0x2384007801180aa 0xc0008013025e 0x2f3a007c0050d56))) (q (q (w 0x1400180b907c2 0x285c00688328033 0x4c00c817b02e6 0x1aac00788970006) (w 0x84400b400d800a 0x3600688e0801f 0x184c22285430141 0x224c44d80f504e2)) (q (w 0x22dc00d85790f0e 0x340028001000e 0x1c00240178026 0x35241ea83048033) (w 0x6445b84ef0c26 0x224c44d85790f0e 0x5e00b800d000a 0x1400dc3550005)))) (q (q (q (w 0x136c2768638803f 0x40c1738d1908b2 0x1cec1288d4d0f1a 0xa42bc87a90f0e) (w 0x6444378015003e 0x170400b8019116e 0x3a006c013001a 0x3e00180bf0172)) (q (w 0x1174419858d01d1 0x1cec3c3800f1d82 0x22dc00180130af2 0x4c0978010801f) (w 0x184a008c0030002 0x239478087f90012 0x3c00d8011119a 0x1acc44b8007116e))) (q (q (w 0x4c00686ad10de 0x1ac19d4007800a 0x3622e80028013 0x3e00986ab0039) (w 0x22643f6845910bd 0x1f9c44988951136 0x346422c8158802b 0x541e7803b13a6)) (q (w 0x7c3f3800f0022 0x4c00286ab001a 0x28141e14007800e 0x1444b800d0026) (w 0x22003c01f000e 0x400982110186 0x60028003017e 0x1a004cd190015)))))) (q (w 0x39cc478400f8d5a 0x2c735836110ea 0x225c760800d0012 0x3c35985a30e8a) (w 0x400380050026 0x225c01286b50003 0x1406080010d72 0x1230006)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h53 h55 h59 h61 h71 h75 h95 h117 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3917,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1063,Z1880,(R Z2699 u114 114)⟩,⟨⟨(R Z401 u71 71),Z4059,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1235,Z2065,(R (R Z3096 u59 59) u64 64)⟩,⟨Z618,Z1418,Z2242,Z3488⟩,⟨Z811,Z1549,Z2377,Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3940,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),(R u98 Z1936 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4104,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1277,Z2106,(R u128 Z3216 128)⟩,⟨Z652,Z1442,Z2275,Z3572⟩,⟨(R u82 Z906 82),(R Z1653 u95 95),Z2446,Z3813⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3966,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1178 u71 71) u119 119),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2947⟩,⟨⟨(R u75 Z544 75),Z4127,(R u75 Z544 75),(R u75 Z544 75)⟩,(R u82 Z1322 82),(R u98 Z2148 98),Z3317⟩,⟨(R Z694 u16 16),(R (R Z1496 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨Z952,Z1780,Z2594,Z3858⟩⟩,⟨⟨⟨Z305,Z4034,Z305,Z305⟩,Z1211,Z2042,Z2994⟩,⟨⟨(R u75 Z563 75),(R (R Z4158 u53 53) u117 117),(R u75 Z563 75),(R u75 Z563 75)⟩,(R u75 Z1381 75),(R u75 Z2205 75),Z3412⟩,⟨Z722,Z1516,Z2357,Z3684⟩,⟨(R u82 Z998 82),(R u98 Z1826 98),Z2647,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3924,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1077 18),(R (R Z1899 u97 97) u117 117),Z2773⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,Z1248,Z2077,(R u128 Z3115 128)⟩,⟨Z630,Z1424,Z2252,Z3495⟩,⟨Z815,Z1606,Z2381,Z3759⟩⟩,⟨⟨⟨Z186,Z3949,Z186,Z186⟩,Z1129,(R u98 Z1948 98),(R u128 Z2902 128)⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1286 u81 81),(R Z2115 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z657,Z1453,(R Z2297 u61 61),Z3582⟩,⟨Z917,(R u98 Z1736 98),(R (R Z2460 u16 16) u64 64),Z3826⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3972,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1182,Z2016,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u75 Z548 75),Z4132,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u82 Z1331 82),(R u98 Z2157 98),Z3321⟩,⟨Z704,Z1500,Z2332,Z3632⟩,⟨Z963,Z1791,(R (R Z2619 u55 55) u59 59),Z3866⟩⟩,⟨⟨⟨Z314,Z4040,Z314,Z314⟩,Z1215,Z2046,(R Z3012 u114 114)⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z4162,(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,Z1398,Z2224,Z3437⟩,⟨(R (R Z748 u16 16) u31 31),Z1528,Z2362,Z3703⟩,⟨(R u82 Z1008 82),(R u98 Z1836 98),Z2656,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z1905,(R (R Z2801 u114 114) u117 117)⟩,⟨⟨(R u1 Z423 1),Z4069,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1260 u17 17),(R Z2088 u33 33),Z3195⟩,⟨Z634,Z1428,Z2257,Z3517⟩,⟨Z820,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 Z2392 63),Z3764⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3955,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1141,Z1965,(R Z2908 u119 119)⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,(R u18 Z1293 18),(R u34 Z2122 34),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),Z2307,Z3591⟩,⟨Z935,Z1752,(R u128 Z2480 128),Z3832⟩⟩,⟨⟨⟨Z281,Z3979,Z281,Z281⟩,Z1191,Z2025,Z2965⟩,⟨⟨(R u75 Z555 75),Z4138,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1343,(R u98 Z2163 98),Z3327⟩,⟨Z714,Z1504,Z2342,Z3639⟩,⟨(R Z969 u81 81),(R Z1796 u97 97),Z2630,Z3875⟩⟩,⟨⟨⟨Z320,Z4046,Z320,Z320⟩,Z1222,Z2057,Z3071⟩,⟨⟨(R u75 Z595 75),Z4167,(R u75 Z595 75),(R u75 Z595 75)⟩,Z1403,Z2230,Z3456⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1533,Z2367,Z3718⟩,⟨Z1021,(R u98 Z1840 98),(R Z2671 u50 50),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3936,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),(R u34 Z1917 34),Z2872⟩,⟨⟨(R u65 Z437 65),Z4075,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1267,Z2096,(R (R Z3199 u61 61) u64 64)⟩,⟨Z647,Z1436,Z2265,Z3543⟩,⟨Z828,(R u128 Z1648 128),(R u63 Z2399 63),Z3789⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3959,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),Z1985,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u75 Z539 75),Z4120,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u18 Z1305 18),(R u34 Z2132 34),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z667,Z1481,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z948,(R Z1769 u33 33),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3841⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4024,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1199,Z2031,Z2978⟩,⟨⟨(R u75 Z559 75),Z4154,(R u75 Z559 75),(R u75 Z559 75)⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),(R (R Z2193 u11 11) u59 59),Z3337⟩,⟨Z718,Z1512,Z2348,Z3651⟩,⟨(R u18 Z982 18),(R u34 Z1810 34),(R Z2643 u119 119),Z3883⟩⟩,⟨⟨⟨Z394,Z4053,Z394,Z394⟩,Z1230,Z2061,Z3091⟩,⟨(R u75 Z600 75),Z1410,Z2236,Z3463⟩,⟨Z807,Z1538,Z2371,Z3726⟩,⟨(R (R Z1046 u17 17) u53 53),Z1854,Z2682,(R (R Z3913 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1071 u81 81) u117 117),Z1882,Z2753⟩,⟨⟨(R Z402 u71 71),(R (R Z4060 u53 53) u117 117),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1236,Z2067,(R u128 Z3109 128)⟩,⟨Z621,Z1420,Z2243,Z3489⟩,⟨Z812,Z1550,Z2378,Z3745⟩⟩,⟨⟨⟨Z172,Z3944,Z172,Z172⟩,(R u82 Z1119 82),(R u98 Z1938 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4105,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1280,Z2109,(R u128 Z3219 128)⟩,⟨Z653,Z1446,Z2276,Z3575⟩,⟨(R u82 Z907 82),(R u34 Z1719 34),(R Z2456 u64 64),Z3816⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3969,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2948⟩,⟨⟨(R u75 Z545 75),(R (R Z4128 u53 53) u117 117),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u82 Z1323 82),(R u98 Z2151 98),Z3318⟩,⟨(R Z695 u16 16),(R (R Z1497 u95 95) u125 125),Z2329,Z3618⟩,⟨Z960,Z1782,Z2598,Z3860⟩⟩,⟨⟨⟨Z308,Z4035,Z308,Z308⟩,Z1212,Z2043,Z2995⟩,⟨⟨(R u75 Z564 75),(R (R Z4159 u53 53) u117 117),(R u75 Z564 75),(R u75 Z564 75)⟩,(R (R Z1389 u95 95) u123 123),(R u75 Z2211 75),Z3417⟩,⟨Z723,Z1519,Z2358,Z3686⟩,⟨(R u82 Z999 82),(R u98 Z1827 98),Z2652,Z3896⟩⟩⟩,⟨⟨⟨⟨Z88,Z3925,Z88,Z88⟩,(R u18 Z1083 18),(R (R Z1901 u97 97) u117 117),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,Z1251,Z2080,(R Z3121 u123 123)⟩,⟨Z631,Z1425,Z2253,Z3496⟩,⟨Z816,Z1617,(R u63 Z2385 63),Z3760⟩⟩,⟨⟨⟨Z187,Z3950,Z187,Z187⟩,Z1130,(R u98 Z1949 98),(R u128 Z2903 128)⟩,⟨⟨(R Z483 u2 2),Z4111,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1287 u81 81),(R Z2116 u97 97),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z658,Z1455,(R Z2299 u61 61),Z3585⟩,⟨Z922,(R u98 Z1739 98),(R u128 Z2473 128),Z3829⟩⟩,⟨⟨⟨Z275,Z3975,Z275,Z275⟩,Z1184,Z2019,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u75 Z550 75),Z4135,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u82 Z1332 82),(R u98 Z2158 98),Z3323⟩,⟨Z706,Z1501,Z2333,Z3633⟩,⟨(R Z964 u81 81),Z1792,(R (R Z2620 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨Z315,Z4041,Z315,Z315⟩,Z1216,Z2047,(R Z3015 u114 114)⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z4163,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,Z1399,Z2226,Z3445⟩,⟨(R (R (R Z749 u11 11) u16 16) u31 31),Z1529,Z2363,Z3704⟩,⟨(R u82 Z1009 82),(R u98 Z1837 98),Z2664,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3931,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R u34 Z1906 34),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u1 Z424 1),Z4070,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1262,(R Z2089 u33 33),Z3196⟩,⟨Z643,Z1429,Z2258,Z3525⟩,⟨Z821,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u63 Z2394 63),Z3765⟩⟩,⟨⟨⟨Z194,(R (R Z3956 u53 53) u117 117),Z194,Z194⟩,(R (R Z1151 u31 31) u55 55),(R Z1979 u55 55),Z2912⟩,⟨⟨Z498,Z4115,Z498,Z498⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2309,Z3595⟩,⟨Z937,Z1756,(R u128 Z2481 128),Z3833⟩⟩,⟨⟨⟨Z282,Z3980,Z282,Z282⟩,Z1192,Z2026,Z2966⟩,⟨⟨(R u75 Z556 75),Z4139,(R u75 Z556 75),(R u75 Z556 75)⟩,(R (R Z1363 u31 31) u59 59),Z2166,Z3328⟩,⟨Z715,Z1507,Z2343,Z3641⟩,⟨Z970,Z1799,Z2636,Z3880⟩⟩,⟨⟨⟨Z323,Z4048,Z323,Z323⟩,Z1224,Z2058,Z3085⟩,⟨(R u75 Z596 75),Z1404,Z2231,Z3458⟩,⟨Z804,Z1534,Z2368,Z3719⟩,⟨Z1023,(R u98 Z1841 98),Z2679,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3937,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R u34 Z1918 34),Z2875⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1268,Z2097,(R (R Z3200 u61 61) u64 64)⟩,⟨Z648,Z1437,Z2267,Z3553⟩,⟨Z829,(R u128 Z1650 128),(R u63 Z2401 63),Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3960,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1156,(R (R Z2005 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u75 Z541 75),Z4122,(R u75 Z541 75),(R u75 Z541 75)⟩,(R u18 Z1306 18),(R u34 Z2134 34),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z668,Z1490,(R Z2324 u111 111),Z3614⟩,⟨Z949,Z1777,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3848⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4029 u53 53) u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1200,Z2039,(R Z2989 u50 50)⟩,⟨⟨(R u75 Z560 75),Z4155,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1369,(R (R Z2195 u11 11) u59 59),Z3339⟩,⟨Z719,Z1513,Z2351,Z3661⟩,⟨(R u18 Z983 18),(R u34 Z1811 34),(R Z2644 u123 123),Z3884⟩⟩,⟨⟨⟨Z398,Z4054,Z398,Z398⟩,Z1232,Z2062,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u75 Z601 75),Z1411,Z2239,Z3464⟩,⟨Z808,Z1540,Z2374,Z3733⟩,⟨Z1051,Z1867,Z2683,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1072 u81 81) u117 117),Z1887,Z2767⟩,⟨⟨(R Z403 u71 71),Z4061,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1239,Z2070,(R u128 Z3110 128)⟩,⟨Z622,Z1421,Z2247,Z3491⟩,⟨Z813,Z1551,Z2379,Z3756⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,(R u82 Z1121 82),(R u98 Z1942 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1282 u81 81),(R Z2112 u97 97),Z3222⟩,⟨Z654,Z1447,Z2283,Z3578⟩,⟨(R u82 Z910 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2458 u16 16) u64 64),Z3817⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3970,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2011,Z2958⟩,⟨⟨(R u75 Z546 75),Z4129,(R u75 Z546 75),(R u75 Z546 75)⟩,(R u82 Z1325 82),(R u98 Z2152 98),Z3319⟩,⟨Z701,(R Z1498 u125 125),Z2330,Z3619⟩,⟨Z961,Z1789,(R (R Z2615 u55 55) u59 59),Z3861⟩⟩,⟨⟨⟨Z309,Z4038,Z309,Z309⟩,Z1213,Z2044,Z2997⟩,⟨⟨Z565,(R (R Z4160 u53 53) u117 117),Z565,Z565⟩,Z1394,(R (R Z2217 u111 111) u123 123),Z3432⟩,⟨Z724,Z1525,Z2359,Z3688⟩,⟨(R u82 Z1000 82),(R u98 Z1828 98),Z2654,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3928,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1087 18),(R (R Z1903 u97 97) u117 117),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R u1 Z411 1),Z4067,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1254,Z2083,Z3177⟩,⟨Z632,Z1426,Z2254,Z3498⟩,⟨Z817,(R (R Z1628 u31 31) u64 64),(R u63 Z2388 63),Z3762⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3951,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1132,Z1955,Z2904⟩,⟨⟨(R Z484 u2 2),Z4112,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,Z2117,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z659,(R (R Z1469 u31 31) u61 61),(R Z2300 u61 61),Z3587⟩,⟨Z926,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2475 128),Z3830⟩⟩,⟨⟨⟨Z276,(R (R Z3976 u53 53) u117 117),Z276,Z276⟩,Z1187,Z2020,(R Z2962 u123 123)⟩,⟨⟨(R u75 Z551 75),(R (R Z4136 u53 53) u117 117),(R u75 Z551 75),(R u75 Z551 75)⟩,Z1337,(R u98 Z2160 98),Z3324⟩,⟨Z707,Z1502,Z2339,Z3635⟩,⟨(R Z966 u81 81),(R Z1794 u97 97),Z2623,Z3873⟩⟩,⟨⟨⟨Z317,Z4044,Z317,Z317⟩,Z1217,Z2052,(R Z3016 u114 114)⟩,⟨⟨(R u75 Z593 75),Z4164,(R u75 Z593 75),(R u75 Z593 75)⟩,Z1400,Z2228,Z3449⟩,⟨(R (R Z750 u11 11) u31 31),Z1530,Z2364,Z3706⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),Z2665,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R u34 Z1910 34),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R u1 Z426 1),Z4073,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1264,Z2091,Z3197⟩,⟨Z645,Z1430,Z2259,Z3536⟩,⟨Z826,(R u128 Z1645 128),(R u63 Z2396 63),Z3774⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3957,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),(R Z1982 u55 55),Z2922⟩,⟨⟨(R Z509 u66 66),Z4118,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1302 18),(R u34 Z2128 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z665,Z1478,Z2311,Z3596⟩,⟨(R Z940 u17 17),Z1763,(R Z2483 u111 111),Z3835⟩⟩,⟨⟨⟨Z287,Z4017,Z287,Z287⟩,Z1196,Z2028,Z2969⟩,⟨⟨(R u75 Z557 75),Z4140,(R u75 Z557 75),(R u75 Z557 75)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2170,Z3333⟩,⟨Z716,Z1509,Z2344,Z3644⟩,⟨(R u18 Z972 18),(R u34 Z1800 34),(R (R Z2641 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨Z353,Z4049,Z353,Z353⟩,Z1225,Z2059,Z3086⟩,⟨(R u75 Z597 75),Z1406,Z2233,Z3460⟩,⟨Z805,Z1535,Z2369,Z3722⟩,⟨Z1025,Z1850,Z2680,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3938,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u82 Z1113 82),(R u34 Z1922 34),Z2878⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1273,Z2102,(R (R Z3201 u61 61) u64 64)⟩,⟨Z650,Z1440,Z2269,Z3559⟩,⟨(R u18 Z890 18),(R u128 Z1651 128),(R u63 Z2402 63),Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3964,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1176 u71 71) u95 95),(R (R Z2006 u71 71) u111 111),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u75 Z542 75),Z4123,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u82 Z1316 82),(R u34 Z2135 34),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z670,(R Z1494 u95 95),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z950,Z1778,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3849⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4030,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1202,Z2040,(R Z2990 u50 50)⟩,⟨⟨(R u75 Z561 75),Z4156,(R u75 Z561 75),(R u75 Z561 75)⟩,(R u75 Z1370 75),(R (R Z2196 u11 11) u59 59),Z3341⟩,⟨Z720,Z1514,Z2354,Z3670⟩,⟨(R u18 Z985 18),(R u34 Z1812 34),(R (R Z2645 u119 119) u123 123),Z3885⟩⟩,⟨⟨⟨Z399,Z4055,Z399,Z399⟩,Z1233,Z2063,(R (R Z3093 u59 59) u64 64)⟩,⟨Z606,Z1412,Z2240,Z3465⟩,⟨Z809,Z1542,Z2375,Z3735⟩,⟨Z1052,(R (R Z1875 u33 33) u53 53),Z2693,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1074 u81 81) u117 117),Z1893,Z2768⟩,⟨⟨(R Z404 u71 71),Z4062,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1247,Z2076,(R u128 Z3114 128)⟩,⟨Z628,Z1423,Z2250,Z3493⟩,⟨Z814,Z1552,Z2380,Z3758⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,Z1126,(R u98 Z1944 98),(R u128 Z2896 128)⟩,⟨⟨(R u65 Z450 65),(R (R Z4109 u53 53) u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1285 u81 81),(R Z2114 u97 97),(R Z3228 u125 125)⟩,⟨Z656,Z1452,Z2285,Z3579⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1735 98),(R (R Z2459 u16 16) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3971,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2013,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u75 Z547 75),Z4131,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u82 Z1329 82),(R u98 Z2154 98),Z3320⟩,⟨Z703,(R (R Z1499 u95 95) u125 125),Z2331,Z3620⟩,⟨Z962,Z1790,(R (R Z2616 u55 55) u59 59),Z3864⟩⟩,⟨⟨⟨Z310,Z4039,Z310,Z310⟩,Z1214,Z2045,Z2998⟩,⟨⟨Z581,(R (R Z4161 u53 53) u117 117),Z581,Z581⟩,Z1395,Z2223,Z3434⟩,⟨(R (R (R Z747 u11 11) u16 16) u31 31),Z1527,Z2361,Z3697⟩,⟨(R u82 Z1007 82),(R u98 Z1829 98),Z2655,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3929,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1088 18),(R (R Z1904 u97 97) u117 117),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨(R u1 Z415 1),Z4068,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1256 u17 17),(R Z2086 u33 33),Z3194⟩,⟨Z633,Z1427,Z2256,Z3500⟩,⟨Z818,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 Z2390 63),Z3763⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3952,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1135,Z1958,(R u128 Z2905 128)⟩,⟨⟨Z486,Z4113,Z486,Z486⟩,(R u18 Z1290 18),(R u34 Z2119 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z660,(R (R Z1470 u31 31) u61 61),(R Z2302 u61 61),Z3589⟩,⟨Z934,Z1746,(R u128 Z2477 128),Z3831⟩⟩,⟨⟨⟨Z277,Z3977,Z277,Z277⟩,Z1190,Z2021,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u75 Z554 75),Z4137,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1341,(R u98 Z2161 98),Z3325⟩,⟨Z713,Z1503,Z2341,Z3637⟩,⟨(R Z967 u81 81),(R Z1795 u97 97),Z2624,Z3874⟩⟩,⟨⟨⟨Z318,(R (R Z4045 u53 53) u117 117),Z318,Z318⟩,Z1218,Z2055,(R Z3017 u114 114)⟩,⟨⟨(R u75 Z594 75),Z4165,(R u75 Z594 75),(R u75 Z594 75)⟩,Z1401,Z2229,Z3452⟩,⟨(R u75 Z751 75),Z1532,Z2365,Z3716⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),(R Z2670 u50 50),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z3935 u53 53) u117 117),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u82 Z1107 82),(R u34 Z1916 34),Z2859⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R (R Z4074 u53 53) u117 117),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1265,Z2093,(R (R Z3198 u61 61) u64 64)⟩,⟨Z646,Z1432,Z2262,Z3540⟩,⟨Z827,(R u128 Z1647 128),(R u63 Z2398 63),Z3787⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3958,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z1983 u55 55),Z2932⟩,⟨⟨(R Z510 u66 66),(R (R Z4119 u53 53) u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),(R u34 Z2131 34),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z666,Z1479,Z2320,Z3602⟩,⟨(R Z941 u17 17),(R Z1768 u33 33),Z2488,Z3837⟩⟩,⟨⟨⟨Z288,Z4019,Z288,Z288⟩,Z1197,Z2029,Z2977⟩,⟨⟨(R u75 Z558 75),(R (R Z4153 u53 53) u117 117),(R u75 Z558 75),(R u75 Z558 75)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),(R Z2191 u59 59),Z3335⟩,⟨Z717,Z1510,Z2345,Z3649⟩,⟨(R u18 Z981 18),(R u34 Z1801 34),(R (R Z2642 u119 119) u123 123),Z3882⟩⟩,⟨⟨⟨Z392,Z4050,Z392,Z392⟩,Z1227,Z2060,Z3087⟩,⟨(R u75 Z599 75),Z1407,Z2235,Z3462⟩,⟨Z806,Z1536,Z2370,Z3724⟩,⟨Z1037,Z1852,Z2681,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3939,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u82 Z1114 82),(R u98 Z1932 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4103,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1274,Z2103,(R u128 Z3215 128)⟩,⟨Z651,Z1441,Z2273,Z3560⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u128 Z1652 128),Z2435,Z3800⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3965,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2946⟩,⟨⟨(R u75 Z543 75),Z4124,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u82 Z1319 82),(R u98 Z2145 98),(R u128 Z3316 128)⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨Z951,Z1779,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3854⟩⟩,⟨⟨⟨Z302,Z4032,Z302,Z302⟩,Z1210,Z2041,Z2992⟩,⟨⟨(R u75 Z562 75),Z4157,(R u75 Z562 75),(R u75 Z562 75)⟩,(R u75 Z1375 75),(R u75 Z2200 75),Z3385⟩,⟨Z721,Z1515,Z2356,Z3680⟩,⟨(R u82 Z997 82),(R u34 Z1813 34),(R (R Z2646 u119 119) u123 123),Z3886⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4056,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1234,Z2064,(R (R Z3094 u59 59) u64 64)⟩,⟨Z617,Z1413,Z2241,Z3467⟩,⟨Z810,Z1548,Z2376,Z3739⟩,⟨Z1057,(R (R Z1877 u33 33) u53 53),(R Z2696 u114 114),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
