import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2371415 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 1843297) (lf 15369207836)) (node (lf 113810124955787) (lf 139100905971869) (lf 7852679219) (lf 15033172058)) (node (lf 118209782210711) (lf 1053954476615417994) (lf 3162371) (lf 118209782210711)) (node (lf 53328528793625) (lf 1540279456911376406) (lf 3514795) (lf 53328528793625))) (node (node (lf 4765048839) (lf 12416622771) (lf 106994141370980030466244642) (lf 138549069316126)) (node (lf 1543675923) (lf 1745091) (lf 134706483601589) (lf 138554169589866)) (node (lf 7969822186296669536392) (lf 1695823) (lf 3424537) (lf 7969822186296669536392)) (node (lf 811043) (lf 66526426882073) (lf 3539313) (lf 811043))) (node (node (lf 5033287691) (lf 101717107859607) (lf 1612345298024710182) (lf 12214288438)) (node (lf 14161436819) (lf 118210990497927) (lf 136904835801273) (lf 14161436819)) (node (lf 86871888846986) (lf 6510223433) (lf 3359031) (lf 86871888846986)) (node (lf 56628540137479) (lf 136904298930377) (lf 1425552) (lf 56628540137479))) (node (node (lf 918828891648401546) (lf 136901614297241) (lf 130307900137643) (lf 16241279034)) (node (lf 47832447049751) (lf 15638012103) (lf 141304224719069) (lf 47832447049751)) (node (lf 8117414155484147122316) (lf 133605092909203) (lf 3260743) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 105181121517887267174711324) (lf 113259898847256) (lf 15637881001)))) (node (node (node (lf 1597575) (lf 96218677297294) (lf 1585320401054597152) (lf 138548935098396)) (node (lf 113811198828687) (lf 581699) (lf 133605898215603) (lf 15704342618)) (node (lf 7896026202252887867526) (lf 7315628109) (lf 3293443) (lf 7896026202252887867526)) (node (lf 6509830169) (lf 122609976631495) (lf 3359079) (lf 6509830169))) (node (node (lf 11208351879) (lf 12685090997) (lf 860261) (lf 1597603)) (node (lf 3422773267) (lf 1745101) (lf 9298276040563618513076) (lf 3422773267)) (node (lf 32437673631771) (lf 1504245711217672206) (lf 3326235) (lf 32437673631771)) (node (lf 1859747) (lf 123709622509781) (lf 3375481) (lf 1859747))) (node (node (lf 13624254603) (lf 101167352037526) (lf 127008761233574) (lf 128655075131446)) (node (lf 99516071190675) (lf 127008023044231) (lf 1153058409375531192) (lf 99516071190675)) (node (lf 33537051025429) (lf 114912858284177) (lf 3277117) (lf 33537051025429)) (node (lf 100616656707719) (lf 9150593986187708924056) (lf 15033565280) (lf 100616656707719))) (node (node (lf 43432789794823) (lf 1116994424628740248) (lf 129758144315562) (lf 1597530)) (node (lf 118207768879251) (lf 14027399305) (lf 139104127525053) (lf 118207768879251)) (node (lf 1288047087694594062) (lf 6241820693) (lf 3490127) (lf 1288047087694594062)) (node (lf 129204361732267) (lf 123709890863261) (lf 126454038577176) (lf 129204361732267)))) (node (node (node (lf 1335443) (lf 133602945179827) (lf 141302345474265) (lf 113260301500446)) (node (lf 88520417992841) (lf 1630403) (lf 133605831098546) (lf 126458870415456)) (node (lf 84628054252200188107210760) (lf 13758980237) (lf 3482023) (lf 84628054252200188107210760)) (node (lf 88521223381137) (lf 999917878962176198) (lf 3539303) (lf 88521223381137))) (node (node (lf 13356032135) (lf 16443220149) (lf 1908965) (lf 15704342563)) (node (lf 10403094675) (lf 1630279) (lf 1693419988130267224) (lf 10403094675)) (node (lf 50029859659795) (lf 122609439694991) (lf 3490079) (lf 50029859659795)) (node (lf 1482915) (lf 136904298930391) (lf 3506553) (lf 1482915))) (node (node (lf 11476885643) (lf 8120639543) (lf 136904835915945) (lf 13825065018)) (node (lf 954862087519248530) (lf 8486466157489704943750) (lf 942171) (lf 954862087519248530)) (node (lf 121506840682651) (lf 941365585509941392) (lf 3473729) (lf 121506840682651)) (node (lf 127005338427527) (lf 6241869851) (lf 16241524850) (lf 127005338427527))) (node (node (lf 113809185431691) (lf 4094124059) (lf 139104127639757) (lf 13825163342)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 1153060608667254972) (lf 100615582834823)) (node (lf 999887088878043278) (lf 16443416787) (lf 3490135) (lf 999887088878043278)) (node (lf 1053937981860438178) (lf 1008927826794610844) (lf 86871887822876) (lf 1053937981860438178)))) (node (node (node (lf 1543626759) (lf 1089970077883973778) (lf 9445746397716005126304) (lf 15369224222)) (node (lf 936836693155233932) (lf 696397) (lf 139104933028083) (lf 16242221170)) (node (lf 119309428007061) (lf 15906611405) (lf 3244303) (lf 119309428007061)) (node (lf 1008894837821505680) (lf 999917328870719638) (lf 3375473) (lf 1008894837821505680))) (node (node (lf 110512261243017) (lf 1396146674501828630) (lf 57731273252903) (lf 1425498)) (node (lf 12013723795) (lf 118211393167559) (lf 13872496542763149099064) (lf 12013723795)) (node (lf 85232590957988797898440714) (lf 999912930287337614) (lf 3326245) (lf 85232590957988797898440714)) (node (lf 1876141) (lf 136903762043033) (lf 10201727000) (lf 1876141))) (node (node (lf 95118293082253) (lf 101717107974297) (lf 1117020815994978472) (lf 827450)) (node (lf 47830836387863) (lf 7047094345) (lf 745531) (lf 47830836387863)) (node (lf 121508719730829) (lf 102158438020455122562727954) (lf 3178821) (lf 121508719730829)) (node (lf 8486322021408760414342) (lf 53332555817037) (lf 10939990040) (lf 8486322021408760414342))) (node (node (lf 96217938927759) (lf 4094124061) (lf 1135037413527748780) (lf 123159664394326)) (node (lf 118208171532435) (lf 113813212455051) (lf 17249050873) (lf 118208171532435)) (node (lf 18144022470681) (lf 9003002018649834406036) (lf 3375457) (lf 18144022470681)) (node (lf 15906218155) (lf 14967038159) (lf 13087506460) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 11745444006) (lf 1585320401323098192) (lf 128653330300956)) (node (lf 113811198697611) (lf 139100905906333) (lf 134706483716307) (lf 827482)) (node (lf 118209782145159) (lf 1679437) (lf 3187075) (lf 118209782145159)) (node (lf 6509830175) (lf 1540278906820018198) (lf 3539297) (lf 6509830175))) (node (node (lf 10134560903) (lf 12685058227) (lf 133606435250403) (lf 1425571)) (node (lf 1812111379) (lf 1679561) (lf 139104933028053) (lf 138555109113976)) (node (lf 7969822190145161576584) (lf 1504246261309063238) (lf 3490073) (lf 7969822190145161576584)) (node (lf 1368227) (lf 66526963769429) (lf 3309941) (lf 1368227))) (node (node (lf 9597722763) (lf 100617327796375) (lf 128108608413863) (lf 117659958689846)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 1153058410180968664) (lf 7748434236364146507923)) (node (lf 85772310036618) (lf 123709085573325) (lf 3424567) (lf 85772310036618)) (node (lf 100617059377319) (lf 123709622395033) (lf 1179706) (lf 100617059377319))) (node (node (lf 918828892453707914) (lf 136901614280857) (lf 129207851638955) (lf 16643981370)) (node (lf 84022336846697872777953286) (lf 13490512009) (lf 141304224719037) (lf 84022336846697872777953286)) (node (lf 8117414157133615890572) (lf 963886882651390098) (lf 3342667) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 139103322218709) (lf 117657945423896) (lf 15637749897)))) (node (node (node (lf 1204363) (lf 1466419) (lf 123710025212121) (lf 100066161770526)) (node (lf 7600770206283894702214) (lf 614467) (lf 134156727894226) (lf 16241279066)) (node (lf 7896026205551422750854) (lf 14027432139) (lf 3326211) (lf 7896026205551422750854)) (node (lf 88521357631641) (lf 122609976631447) (lf 3424615) (lf 88521357631641))) (node (node (lf 13355835527) (lf 12416622741) (lf 893029) (lf 737315)) (node (lf 5570256915) (lf 1876173) (lf 9150688575524852891828) (lf 5570256915)) (node (lf 50029859676187) (lf 114912858300615) (lf 3522845) (lf 50029859676187)) (node (lf 160535408967714) (lf 136903762043093) (lf 3424633) (lf 160535408967714))) (node (node (lf 10403045515) (lf 100617260679318) (lf 1908841) (lf 136351656640566)) (node (lf 99516339658901) (lf 7896134315035445444742) (lf 1024107) (lf 99516339658901)) (node (lf 51131384569883) (lf 123709085573265) (lf 3350935) (lf 51131384569883)) (node (lf 127005875314855) (lf 6241869907) (lf 1876112) (lf 127005875314855))) (node (node (lf 1216014781350232070) (lf 1116994424628641944) (lf 129207784521898) (lf 1876163)) (node (lf 87421443301511) (lf 15638143177) (lf 1153060609204256988) (lf 87421443301511)) (node (lf 1288047087694561294) (lf 7852433429) (lf 3342675) (lf 1288047087694561294)) (node (lf 129204227498123) (lf 139103322218653) (lf 128653061865496) (lf 129204227498123)))) (node (node (node (lf 1597587) (lf 133602810945683) (lf 9445746397716005191888) (lf 117658348077086)) (node (lf 720655664502898824) (lf 1663171) (lf 2007157) (lf 128657893703776)) (node (lf 101715094462613) (lf 14832771277) (lf 3514795) (lf 101715094462613)) (node (lf 123705863938201) (lf 999917878962176150) (lf 3244397) (lf 123705863938201))) (node (node (lf 84122371432583) (lf 16443154581) (lf 1941733) (lf 15704809578)) (node (lf 12013707411) (lf 56630687948871) (lf 1693419988130267192) (lf 12013707411)) (node (lf 32437673615371) (lf 999913480378728646) (lf 3522847) (lf 32437673615371)) (node (lf 1417385) (lf 123709622509721) (lf 3539321) (lf 1417385))) (node (node (lf 13624369291) (lf 66524279136281) (lf 136904835670185) (lf 14362001466)) (node (lf 1237015) (lf 1646665) (lf 942139) (lf 1237015)) (node (lf 103914386186381) (lf 1728595) (lf 3506497) (lf 103914386186381)) (node (lf 127005875298439) (lf 6107586587) (lf 16644178040) (lf 127005875298439))) (node (node (lf 87420906365063) (lf 3959840795) (lf 139104127639725) (lf 123159127523406)) (node (lf 118207768879239) (lf 1663051) (lf 1139544861982818492) (lf 118207768879239)) (node (lf 999887088878010510) (lf 14832836821) (lf 3539287) (lf 999887088878010510)) (node (lf 1053936882281627786) (lf 15101321431) (lf 11678220316) (lf 1053936882281627786)))) (node (node (node (lf 2617368583) (lf 4094074931) (lf 9445746397715736690848) (lf 126454441230366)) (node (lf 936836693155233928) (lf 11953940565911115726914) (lf 136905641320629) (lf 128658296356966)) (node (lf 6789122479188201341064) (lf 14832738445) (lf 3293461) (lf 6789122479188201341064)) (node (lf 1008894837687255184) (lf 1777753) (lf 3441009) (lf 1008894837687255184))) (node (node (lf 756688309946753158) (lf 1396146674501730326) (lf 1612345848116297798) (lf 15033811040)) (node (lf 14161207443) (lf 127007486189767) (lf 136905641238745) (lf 14161207443)) (node (lf 87421711769747) (lf 1712209) (lf 3277107) (lf 87421711769747)) (node (lf 1876149) (lf 136904298930389) (lf 10470162460) (lf 1876149))) (node (node (lf 112710479126669) (lf 136901614297269) (lf 1925227) (lf 1876026)) (node (lf 47832447000599) (lf 5436416009) (lf 2072701) (lf 47832447000599)) (node (lf 8117288054694580748428) (lf 133605092925651) (lf 3227973) (lf 8117288054694580748428)) (node (lf 12416524455) (lf 68725987057755) (lf 100065759117336) (lf 12416524455))) (node (node (lf 113810124972175) (lf 8389107771) (lf 860241) (lf 126458199326806)) (node (lf 118209782145171) (lf 129206375243915) (lf 17249050849) (lf 118209782145171)) (node (lf 2214846493) (lf 1761367) (lf 3440993) (lf 2214846493)) (node (lf 12684992653) (lf 14967038111) (lf 113260167282716) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 11745443982) (lf 1585320401323098144) (lf 133051376877596)) (node (lf 96217938911367) (lf 103915929829532) (lf 134706483716275) (lf 1876058)) (node (lf 6715326495144419672198) (lf 7315497035) (lf 3227907) (lf 6715326495144419672198)) (node (lf 2214830105) (lf 122610110882003) (lf 3162467) (lf 2214830105))) (node (node (lf 11208302727) (lf 12148170901) (lf 8634112179769926238370) (lf 475171)) (node (lf 3422724115) (lf 1745097) (lf 139104933028021) (lf 3422724115)) (node (lf 7969822190145161560200) (lf 1504246261309063182) (lf 3522841) (lf 7969822190145161560200)) (node (lf 1400995) (lf 66526963769417) (lf 3342709) (lf 1400995))) (node (node (lf 10403029131) (lf 101167352135846) (lf 127558852821190) (lf 12214550582)) (node (lf 10182981059645553156114) (lf 118211393151111) (lf 1153058410180968632) (lf 10182981059645553156114)) (node (lf 86871821664394) (lf 114912858316945) (lf 3506487) (lf 86871821664394)) (node (lf 96218610196615) (lf 136903761928345) (lf 1597584) (lf 96218610196615))) (node (node (lf 1171471) (lf 136901614182553) (lf 129758144512202) (lf 16912449594)) (node (lf 87421443301523) (lf 14564335817) (lf 141304224653533) (lf 87421443301523)) (node (lf 1302559) (lf 6241820755) (lf 3359055) (lf 1302559)) (node (lf 1044936279962468488) (lf 123709890928797) (lf 10201284632) (lf 1044936279962468488)))) (node (node (node (lf 1335435) (lf 63225610002451) (lf 123710025212113) (lf 10603675678)) (node (lf 7600842271574581174410) (lf 680003) (lf 134156727894194) (lf 16643981402)) (node (lf 1253401) (lf 14832738507) (lf 3350935) (lf 1253401)) (node (lf 88521357631633) (lf 118211661586583) (lf 3457383) (lf 88521357631633))) (node (node (lf 11208417415) (lf 16443187381) (lf 958565) (lf 1335386)) (node (lf 5570453523) (lf 1876181) (lf 9298276040562678857908) (lf 5570453523)) (node (lf 50031738724379) (lf 114912858300559) (lf 3359007) (lf 50031738724379)) (node (lf 1384611) (lf 119311441764505) (lf 3449251) (lf 1384611))) (node (node (lf 11476787339) (lf 1515577) (lf 8121032807) (lf 548922)) (node (lf 117108525703317) (lf 8486430125394151096454) (lf 1024091) (lf 117108525703317)) (node (lf 51131384569877) (lf 123709085556881) (lf 3375425) (lf 51131384569877)) (node (lf 100617059360903) (lf 51133398278171) (lf 15436218470) (lf 100617059360903))) (node (node (lf 87420906365067) (lf 1116994424494424216) (lf 1941613) (lf 15704342595)) (node (lf 100615985504407) (lf 14564270217) (lf 1153060609204256956) (lf 100615985504407)) (node (lf 720663361889681550) (lf 14564368595) (lf 3359063) (lf 720663361889681550)) (node (lf 129204361715851) (lf 139103053717661) (lf 136349643374616) (lf 129204361715851)))) (node (node (node (lf 873787397950750854) (lf 133602945163411) (lf 8302034753247350751392) (lf 10603937822)) (node (lf 7674566190327676371080) (lf 1728707) (lf 66528306159701) (lf 136354475212896)) (node (lf 101715631349909) (lf 15906513101) (lf 3547567) (lf 101715631349909)) (node (lf 123705863938193) (lf 972895731106496662) (lf 3342701) (lf 123705863938193))) (node (node (lf 92919001391241) (lf 1499191) (lf 2007269) (lf 1425466)) (node (lf 14161191059) (lf 56630151012359) (lf 1693419988130136120) (lf 14161191059)) (node (lf 50029859659787) (lf 999913480378728590) (lf 3178789) (lf 50029859659787)) (node (lf 1482921) (lf 136903762043081) (lf 3187075) (lf 1482921))) (node (node (lf 13624500363) (lf 8120639541) (lf 1117020816129425576) (lf 737338)) (node (lf 17044108140563) (lf 5436416071) (lf 876635) (lf 17044108140563)) (node (lf 121508719763613) (lf 50033618231379) (lf 3522881) (lf 121508719763613)) (node (lf 6715398561535624495238) (lf 1810525) (lf 85772107743256) (lf 6715398561535624495238))) (node (node (lf 96216999387271) (lf 1548349) (lf 139104127393965) (lf 136353267253326)) (node (lf 118209782161559) (lf 99740291233316286277107722) (lf 2105567) (lf 118209782161559)) (node (lf 999886538786652302) (lf 16443449557) (lf 3244381) (lf 999886538786652302)) (node (lf 12684992683) (lf 15101321423) (lf 100066027552796) (lf 12684992683)))) (node (node (node (lf 4764852231) (lf 7852171315) (lf 9445746396616225063072) (lf 128653464518686)) (node (lf 936836693155217544) (lf 1646787) (lf 139104664576213) (lf 136354877866086)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 3277079) (lf 7969714099905612644488)) (node (lf 319523) (lf 66526963769431) (lf 3457393) (lf 319523))) (node (node (lf 900812294652502150) (lf 101717107957927) (lf 1612345848116297766) (lf 15704899690)) (node (lf 12013756563) (lf 113812943986823) (lf 136905641238713) (lf 12013756563)) (node (lf 87421711769739) (lf 6510223439) (lf 3309875) (lf 87421711769739)) (node (lf 1026919682631073954) (lf 123709622493337) (lf 10604380190) (lf 1026919682631073954))) (node (node (lf 112711552868493) (lf 101717107875993) (lf 130307900334283) (lf 15435874362)) (node (lf 30238650327059) (lf 14027399367) (lf 68727329235005) (lf 30238650327059)) (node (lf 8117414157133615939732) (lf 118211795902611) (lf 3293509) (lf 8117414157133615939732)) (node (lf 11342766217) (lf 53332555816989) (lf 10201022488) (lf 11342766217))) (node (node (lf 113811198713999) (lf 4094074909) (lf 202317388120144) (lf 136353804124246)) (node (lf 100615985488007) (lf 129206509461643) (lf 17249018081) (lf 100615985488007)) (node (lf 53328528793629) (lf 1540279456911474758) (lf 3473761) (lf 53328528793629)) (node (lf 15906349229) (lf 14966972575) (lf 10469720092) (lf 15906349229))))) (node (node (node (node (lf 1335431) (lf 11745411214) (lf 1585320401323032608) (lf 136349911810076)) (node (lf 113811198697607) (lf 175925887434784) (lf 134706483585203) (lf 15435874394)) (node (lf 7895918115861830975622) (lf 6241787981) (lf 3285391) (lf 7895918115861830975622)) (node (lf 6509830173) (lf 122610110881991) (lf 3342691) (lf 6509830173))) (node (node (lf 10134610055) (lf 16443154611) (lf 827491) (lf 1335354)) (node (lf 5570224147) (lf 1876169) (lf 139104664330421) (lf 5570224147)) (node (lf 1269787) (lf 1504246261309030414) (lf 3244315) (lf 1269787)) (node (lf 1466531) (lf 66526963769369) (lf 3252619) (lf 1466531))) (node (node (lf 11476770955) (lf 101167352135830) (lf 127558852821158) (lf 123157516910646)) (node (lf 86321931657363) (lf 127007486173319) (lf 1153058410180837560) (lf 86321931657363)) (node (lf 1286173) (lf 123709085573321) (lf 3522871) (lf 1286173)) (node (lf 127005338443943) (lf 8265118743802991411352) (lf 1179738) (lf 127005338443943))) (node (node (lf 43432789794827) (lf 1116994424628740264) (lf 129758144512170) (lf 737347)) (node (lf 100615582834835) (lf 15638077641) (lf 139104664527069) (lf 100615582834835)) (node (lf 1288047087694594070) (lf 7852466261) (lf 3440975) (lf 1288047087694594070)) (node (lf 96218878664843) (lf 139103322218701) (lf 123155503644696) (lf 96218878664843)))) (node (node (node (lf 1597579) (lf 92487031319405306755432466) (lf 123710025212065) (lf 13087522846)) (node (lf 7600842271574581174406) (lf 811075) (lf 134156727763122) (lf 16912449626)) (node (lf 84628054252200188107210772) (lf 15906480331) (lf 3449251) (lf 84628054252200188107210772)) (node (lf 88521357598865) (lf 122609976533143) (lf 3506535) (lf 88521357598865))) (node (node (lf 13355901063) (lf 12685058197) (lf 1876195) (lf 15435874339)) (node (lf 10134659219) (lf 1026937276964864194) (lf 2039929) (lf 10134659219)) (node (lf 32437673615379) (lf 113813078204559) (lf 3440927) (lf 32437673615379)) (node (lf 1417379) (lf 123709622509769) (lf 3473785) (lf 1417379))) (node (node (lf 13624270987) (lf 3825655833) (lf 136904835915977) (lf 1597498)) (node (lf 954862087250813074) (lf 8486466154191170060422) (lf 1024059) (lf 954862087250813074)) (node (lf 85837127663781805736280084) (lf 123709085524113) (lf 3440961) (lf 85837127663781805736280084)) (node (lf 127005875364007) (lf 51133398212635) (lf 15704653930) (lf 127005875364007))) (node (node (lf 96216999387275) (lf 4094124083) (lf 13429788191944845590604) (lf 15705071722)) (node (lf 118208171548823) (lf 15638012041) (lf 1153060609204125884) (lf 118208171548823)) (node (lf 999887088878043286) (lf 14832804051) (lf 3424599) (lf 999887088878043286)) (node (lf 783720904639398026) (lf 139103053652125) (lf 138548666662936) (lf 783720904639398026)))) (node (node (node (lf 1006706695) (lf 819754100241744018) (lf 9445746397716005191840) (lf 123155906297886)) (node (lf 936828446616682632) (lf 1859779) (lf 112434676543674628493180980) (lf 15704342629)) (node (lf 101715094446217) (lf 14027432077) (lf 3383707) (lf 101715094446217)) (node (lf 123705863905425) (lf 999917878962077846) (lf 3285391) (lf 123705863905425))) (node (node (lf 110511187435657) (lf 1396146674501828646) (lf 1892455) (lf 1597614)) (node (lf 10403111059) (lf 98531217785703672605851654) (lf 1693419987324829752) (lf 10403111059)) (node (lf 50031738740763) (lf 999913480378695822) (lf 3260709) (lf 50031738740763)) (node (lf 1482925) (lf 119311441666201) (lf 3383707) (lf 1482925))) (node (node (lf 95117487743115) (lf 8120639513) (lf 1049465172316979368) (lf 15033172026)) (node (lf 30238650343447) (lf 5973286983) (lf 876603) (lf 30238650343447)) (node (lf 121506572181645) (lf 47834460741651) (lf 3547567) (lf 121506572181645)) (node (lf 8486285992611741450374) (lf 53332555817045) (lf 86871619387416) (lf 8486285992611741450374))) (node (node (lf 113809185431687) (lf 4094124085) (lf 1067481769849749676) (lf 14362034262)) (node (lf 100615985488019) (lf 129206509478091) (lf 2097374) (lf 100615985488019)) (node (lf 1318945) (lf 16443482325) (lf 3318163) (lf 1318945)) (node (lf 11611234445) (lf 15101321375) (lf 10469457948) (lf 11611234445)))) (node (node (node (lf 4764917767) (lf 7852236853) (lf 1859683) (lf 136350046027806)) (node (lf 1204243) (lf 1679555) (lf 139104664576181) (lf 136355146301546)) (node (lf 7969822190145161576596) (lf 8707854109071898132620) (lf 3375385) (lf 7969822190145161576596)) (node (lf 417827) (lf 53332287348761) (lf 3506545) (lf 417827))) (node (node (lf 1812062219) (lf 101717107957911) (lf 1612345848116068390) (lf 16644423800)) (node (lf 14161240211) (lf 127008023060679) (lf 141303956185305) (lf 14161240211)) (node (lf 86871888846994) (lf 6510223437) (lf 3326259) (lf 86871888846994)) (node (lf 1368103) (lf 136903762026649) (lf 1335440) (lf 1368103))) (node (node (lf 112711552966797) (lf 136901614297257) (lf 130307900334251) (lf 15704342586)) (node (lf 30238650327047) (lf 14564270279) (lf 141304224719085) (lf 30238650327047)) (node (lf 8117414157133615939724) (lf 133604958691475) (lf 3342661) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 68725987057741) (lf 13087473688) (lf 15637749927))) (node (node (lf 96217938911371) (lf 11658900734477227950108) (lf 1990771) (lf 138552827412566)) (node (lf 118208171532423) (lf 927853687049044106) (lf 141304157634784) (lf 118208171532423)) (node (lf 2214846489) (lf 1540279456911474710) (lf 3490145) (lf 2214846489)) (node (lf 15906218125) (lf 1008928926440472734) (lf 123155772080156) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8a215c42b08dd 0x68421e46a5867a 0xb94157419d833a 0xce419b82f70d4f) (w 0xb7419a46a989ea 0x1ab627a86ab8672 0xe5c1b080f30029 0xbdc15782b90722)) (q (w 0x1a72357c4f505fa 0x16dc2c446b18876 0x1ace2db852c8b13 0x1ade0b386b58a9a) (w 0x7b419a83450b81 0xb140748015009a 0x1194241839308d2 0x127415c82af05ee))) (q (q (w 0x13d41cd84df086a 0x5841a2819a8d73 0x414067833502e2 0x2c0268051008e) (w 0x113434a40cf89ea 0xe9c2f4419b8d22 0x1af609b81668d77 0x1a3430f86630306)) (q (w 0x3e406780148c3f 0x1740f740cf8202 0xd1419a831f009a 0xbdc23484f50b82) (w 0x1f41a2833480bb 0x16ba360c4f50d7f 0x16362c684b30a22 0x1a54323843b04a2)))) (q (q (q (w 0x14542aa46c38d22 0x1b161d385b88aab 0x187c2c585ad0a5d 0x187e36186c50d62) (w 0x1ac634e86bb0d21 0x1ac430f844d0ba5 0x7b400a80fb0d82 0x34c35c80cf00ba)) (q (w 0x119420f84830726 0xb1415782f708d2 0x13d415882c30572 0x13ec27c8493086a) (w 0x127427184e109be 0x16aa02ec39b093e 0x187e2a780cf8b5a 0xd242e486c50ba5))) (q (q (w 0x541578027066e 0x119417e82f70d5e 0xe441cb83610906 0x10d427a839b00ba) (w 0x127426f84fb09f2 0xcdc1a485c880bb 0x195a358c4f5004e 0x5fc0b386b9826e)) (q (w 0x1ac400a80f90c2e 0xbf417b8681055e 0xb941e446b181a6 0x119419984830722) (w 0x137c27d84f909ea 0x14542d946bb893a 0x124c3588533096a 0x1112358c43504ae))))) (q (q (q (q (w 0xd8400a46c18846 0xcdc1c88397004e 0x1b1627a82e705d6 0xd8400a80870c75) (w 0x1ac41cb83990d52 0x1a5402e85e709ea 0x10d424e84f909f6 0x11a2358c6bb05fa)) (q (w 0xabc00a82f7009a 0xedc35480e901e6 0x1b1e27a83910732 0x1abc364c3b7055d) (w 0x1b1c241846505ee 0x1abe24e84df086a 0x12d40b586b30b51 0x21c03b85c08d8f))) (q (q (w 0x15ea365c4350d52 0x1b3e2d586cd8b5a 0x60c20446d18812 0x1b562bd85bd0da7) (w 0x175c22682570971 0x113425844b98c36 0x1a1c09b865c8daf 0x145c29681670dae)) (q (w 0x12e40c186d30af2 0x174c36a850f0b56 0x3fc178833b0692 0x1b2c1cb80d30046) (w 0x124c27a8361002a 0x1114358805d09f2 0x127417b82af0d8a 0x1abc35d82fd086a)))) (q (q (q (w 0x2e401380148047 0xe441cc84910d52 0x127421a84f50046 0x8e35786bb05fa) (w 0x198a25cc6b30af1 0x1b5c362c68d09b2 0x5ac29685170b52 0x136430646cb8306)) (q (w 0x1b2e36586d58c2a 0x1b1a36cc5b70b51 0x17a430d818904ae 0x5407c86cb0d3a) (w 0x1aa40698065004e 0x108c24183910732 0x1aec35882fd0046 0x124c21a84f50d5e))) (q (q (w 0x8e02e849d09f2 0x10ec34ec5890b51 0x1b14354c44d0dae 0x1a1c26c865c8d5f) (w 0xac427c86af0d63 0x119420f84930586 0xae415782f709be 0x76c12346af886a)) (q (w 0x7a40eb46bb8496 0x92c12381db037a 0x17435780228d8f 0x6a42334023893a) (w 0x1364329405d834a 0x75410a80148d5f 0x6f419b81e90052 0x112422281df05ce)))))) (q (q (q (q (q (w 0x1abc33b46cb8576 0x137c02e80230d5f 0x1b2e27a86ca8047 0x10f236cc6d90a81) (w 0xa5c232458d8b1a 0x137c01186db8526 0x1b760ef84588047 0x8c36fc4d90cbd)) (q (w 0xcda011c0230d12 0xc2c35346e1804e 0x1b7e36f86888dc7 0x1b9615782f90029) (w 0x173a373c3490b9d 0xaba374c2af068a 0x1bb61a286eb8692 0x10d427a83330b9e))) (q (q (w 0xb7437446ef8cde 0x18f2374c66f086a 0x91a31ec5cf00fa 0x18f419a46f1842a) (w 0x127427a86ef0dd2 0x5406381628dd3 0x64415782f90622 0x180c15d82c70bd6)) (q (w 0xf7434d82570b9e 0x16a420286d7096a 0x18cc24984350af2 0x1bc432445cf8cde) (w 0x10122f5c24d04a2 0x16ac287857b0796 0xbe400a85eb096a 0x1a6c15d82c7055e)))) (q (q (q (w 0x140c2c284210d52 0xd0419f829b0ab2 0x18c423f8493086a 0x1a5c337866d0c66) (w 0xb1c372433f8562 0x12d434d85eb0576 0x15ec28785ab0dae 0xd54069833f0812)) (q (w 0x145c2b6837d0702 0x138424984350b9e 0x19bc319849d09c6 0x1a4c27c869f073a) (w 0xac4374802309f6 0xbc0298014867f 0x180c0b981710276 0x5dc0c181870c3a))) (q (q (w 0x13d41978689067e 0x13ec349866f0c66 0x1b9c157433f8dd2 0x13d402782f9066e) (w 0xc0217cc66f086a 0xcda1a0c66f0616 0xcfc17c83410c7a 0xbe624e84f50dd2)) (q (w 0x108c19c86ad059d 0xbf42348465009a 0x173219fc4f50006 0x1b0a1a0c39d0d52) (w 0xd042e9419b8336 0x12141a2824b0336 0xbdc2328335083e 0xc4017802b055e))))) (q (q (q (q (w 0x13d415882c7057a 0x13ec27c8493086a 0xdec19f8015093a 0x14ca0cdc4df00ba) (w 0xbdc37542bd8a2a 0x13d403b8339066e 0x156c2d385928683 0x170a1a2c29b08de)) (q (w 0xd041aac5c709b2 0xdec19f80150336 0xbe426f805d0046 0x17ca0cdc435093a) (w 0x38c0b482870296 0xadc2b085070a3a 0xdfc2028289003e 0x15ec31d839d06fa))) (q (q (w 0x143c296856d0a9e 0x12cc2d485ab0a2e 0x43408e81770c7e 0x8d4123824d04da) (w 0x7dc03281d502c2 0x2fc0de833703d2 0xbac1a980bb016a 0x112c0ef82e705de)) (q (w 0x1b2c22284490922 0xbdc15782d30576 0x13d421b842308ca 0x13e41908493086a) (w 0x127427184e109f6 0xdec19f805d093e 0x7e04f800509be 0x191407382150d8d)))) (q (q (q (w 0x177204fc0050bca 0x1410a86c701ce 0x17404f84d90c82 0x94421a849f09be) (w 0x1a32071c01f04ae 0x198c27c810d89b2 0x38e071828989f2 0x59c07080d9013d)) (q (w 0x18540c1828704e2 0xac419b409f89b2 0xf2c31a837d00fa 0x60c36984050676) (w 0x27c32a85c30c1a 0xac41be409f89ea 0x101419d83cb066e 0x5c215bc4f50812))) (q (q (w 0x5dc169c173016e 0x19542e1807b056e 0x13d416942b789ea 0xa1c13c85fc85a7) (w 0xb4c0bb818d067f 0xadc26c85c700f6 0x15b42a7857b013e 0x16ac28b850f0a5a)) (q (w 0xa241ce84b50b52 0x127c249843501c6 0x7e00f84df00ba 0x17634084d90cad) (w 0xcda00fc4fb003e 0x170c04fc07b0692 0x198c1ce86a90562 0x13e427a86570cba))))))) (q (q (q (q (q (q (w 0x27c2e340e389f6 0x13d435482b109b2 0xa2626c8686813f 0x81204fc39d013e) (w 0x27c31f82b78112 0x1364340409f8926 0x124c071809f0683 0x119c20f84fb09f2)) (q (w 0x1f431c409f89be 0x13642e38349066e 0xe7414486a90562 0x13e41a0810d09ea) (w 0xf440b440e389f6 0x14b42bd8065080a 0x145c2878349066e 0x16a42d585c30562))) (q (q (w 0xe740c184b10d52 0x198c32a860d089a 0x27c07186570cba 0x107c21182f7055e) (w 0x66c00f846708d2 0x13e4249843509ea 0x137c011849d09f6 0x137c17c86db05f2)) (q (w 0x8e0798396803f 0x27e26a84d70ca9 0x5d2071c13702d1 0x8b4256419b8202) (w 0xb7417283968513 0x814027846885cb 0x60406b816a85f3 0x11be11082168693)))) (q (q (q (w 0x13860fa81f909d9 0x123a271c1cf088d 0x2240b845158932 0x14762c0857e8a2f) (w 0x16042b4452d8aa6 0x143e28785428ac3 0x19922a1c4b9080d 0x522b4c655099a)) (q (w 0x522c2c6690c5a 0xcca2c9c64f0c4e 0xf8c15743338586 0xeb436445ab87ce) (w 0x173e0e782028b9b 0x10cc21a828509d9 0x4fa0dcc1b90376 0xaba09fc1410016))) (q (q (w 0x16dc2a041418686 0x150630f84b48687 0x15122e9c3430a99 0x17ae298823b0a26) (w 0x17ce219843509d5 0x14bc313c5ad0add 0x15b2318c3810c5b 0x143c29746338b6e)) (q (w 0x18f60e7824a8c77 0x14c231fc6330af1 0x141c29d45138a26 0xa6a283c537041e) (w 0x10d427645318ab2 0x143429c453b8866 0x13ec27b450d8356 0x192603f81708a73))))) (q (q (q (q (w 0x1232336c499098d 0xe62337c42f086a 0x5d234bc291052a 0x12320bac08907fa) (w 0x108c233469b8932 0x1aa61fa84f68d3f 0x1592356c1cf040d 0x1b0e2bc85658b6e)) (q (w 0x130a363c2b9066d 0xa4416746c98932 0x1b2e04f86de859f 0x822369c5ad0acd) (w 0x9e433046d7839e 0xa5c22446058c0a 0x113421f46df8522 0x188c31b80148dcb))) (q (q (w 0x18de11280d08c47 0x1b9e21784350915 0x5861f7828302c1 0xd761d6835d0725) (w 0x13120ebc1a303ad 0x1672374c431086a 0x7f423445118a22 0x6d4134459d83ea)) (q (w 0xcec19b426984d6 0x16d62da850084d7 0x1bae0d580010a6a 0x12d2377c44b0965) (w 0xe9c25a4495892a 0x140c28080008de3 0xb7616e82ce8a03 0x140e11d86d9096d)))) (q (q (q (w 0xb7619c82dd0669 0x1b6612782510bd9 0x1bc2379c2530969 0x14c23546f184a6) (w 0x13c235405180a2 0xc41034053809a 0x124c13a84ee8deb 0x1be61ba84aa8def)) (q (w 0x174e14385d30471 0x1bee278823109d5 0x13b237ec1f50409 0xbb40f246ff8926) (w 0x1c0e1bb84f08e03 0x1ee044807b0b81 0x79617182e103c9 0xe5a171c6330b31))) (q (q (w 0x162a2e0c3af0572 0xdcc15747058b5a 0xc4c17283930e0f 0xea41d782ae8e13) (w 0x1c2e16283988753 0x9b21e0c3c1055d 0xdbc157470d8366 0x1c461d084b48e1f)) (q (w 0x130c26381e108ad 0x5061a381408e27 0x75a1a3c0890671 0x1c56125824703b6) (w 0x17662ef85d90029 0x15622efc50f0471 0x156614d80010b6a 0x5c20d6c1ad0029)))))) (q (q (q (q (q (w 0x10bc212417180da 0x18d426c8638884b 0x167e2c0859e8b6b 0x122a011c5cd0045) (w 0xed4261463586ee 0x784263463988a6 0x141c0d547178986 0x25a283c21d0902)) (q (w 0xdfa04bc3130636 0x101218dc1670c5a 0x1c660b3862d8972 0x122a38dc0d902cd) (w 0x18ec0b5471d8846 0x1504143471f8472 0x105c0ca83508a83 0xd4615482a50826))) (q (q (w 0x1c861c0863f0811 0x1c8e1e183bd055d 0x10221ddc3bb0781 0x4a40b343c18972) (w 0xe9c36884b68973 0x7c24746d1889a 0x1c9e0c781728e4b 0x5b22bfc59f0afd)) (q (w 0xc8a036c06d031e 0x8e22cfc4090d86 0x1ca60b3863b8c76 0x1012395c44d0875) (w 0xdfa2b7c56f0d9a 0x14cc2b6816707a6 0x160c2bc85570b6e 0x15b61e081668a67)))) (q (q (q (w 0x59a2dbc33d08f9 0x1b3607086318c62 0x7260e4825d0491 0xa6a396c33d080d) (w 0xc4223455f8abe 0x1cc612b86d08e5f 0x113421d869d096d 0x1cd612984b68e67)) (q (w 0x151a2b8c5810ae1 0xcec23e45478aae 0xe4401783928e6f 0x1cee27f84f68e73) (w 0xe4239ec4f909ed 0x104a39fc739059a 0x13da3a0c4fd0762 0xb40eb474389fa))) (q (q (w 0xdf20ebc245048e 0xcf4159847d05c6 0x1d16070816685c7 0x125c2ae85770b45) (w 0x2ec123455d8536 0x1d260e584468e8f 0x1d2e24d82110919 0x112214dc55b0535)) (q (w 0x13aa2adc4450dba 0x115a36ec4f90932 0x3c4123474d83be 0x126c108848e8e9f) (w 0xe0431f84028ea3 0x124411384ac8ea7 0x38411c47558916 0x1d6606683788eaf))))) (q (q (q (q (w 0x119c232805505fd 0x12dc30f82868eb7 0x162e369858a8c3f 0x13c2352c2b30d49) (w 0xb0c1c846d389f6 0x150612b85408ebb 0x1d7e123802d0489 0x109231bc0b30c6d)) (q (w 0x69c10c44258352 0x7560d181d48433 0x12aa1b1c29506c5 0xa4416844ab886a) (w 0xb2e14882ca85a3 0x7c20f7c1a503dd 0x6940f941f1834a 0xbfe14982fe83e7))) (q (q (w 0xb320ecc1a303b1 0x10d425442cd8522 0x85e0d382168953 0x12b2144c4350511) (w 0xa4c18044ad886a 0x11de21984768603 0x1152371c2930dc5 0x10c422b44558862)) (q (w 0x1166218845888af 0x11ba23cc43308f1 0xfe4199446f834e 0x1be621a86f88667) (w 0x1d021a3c3fd068d 0x10b424b474187e6 0xa2e14582f4892f 0xd62107c19f041d)))) (q (q (q (w 0x68421042f5851a 0xd66074835c8343 0x1c2a02fc05f02c1 0xfcc2e0416187f2) (w 0x3c607881c886bb 0xd420e4c6970e11 0x10b4283435187ca 0x141e28480008843)) (q (w 0x2284c50b0001 0x14d40d540018a0a 0x6ae29b81aa8a0b 0x148a285c5ad0a41) (w 0x155c29245218b02 0x14962ab852a8a47 0xa6a000c5a70001 0x165c0d5429b8b4e))) (q (q (w 0x146e2bb851a8357 0x14a2283c5770a0d 0x152c29f45298a96 0x14262a585088a57) (w 0x520d1c1a30029 0x6a400a41b18362 0x6960d280148353 0x520d3c1a70029)) (q (w 0x16fc00a41af835e 0x1e00381bc802b 0x6f2006c00d0379 0x18a40de40118022) (w 0x109c14781a0837b 0xa3e14b84248343 0x6f20d4c2970351 0x171400a41bd8cd6)))))))) (q (q (q (q (q (q (q (w 0x10860cf8420802b 0x3040d382c906c5 0x8fe11f846e884b 0x14d60068007034d) (w 0x123229bc279050d 0x14f229fc3630182 0x33c25b45078a0e 0x155e09587448a97)) (q (w 0x12422bbc36f0c69 0x11da1b8c48d06e2 0x10622c0c4ef03fa 0xfa61f4834d032a) (w 0x165e1058353091d 0x11e22d3c0d90635 0xdfa2d6c46b03f2 0xa40d145bf81b6))) (q (q (w 0xa1c37b84b48b83 0x15cc31985550b52 0x1ce03981728b8b 0xe622c0c58109d5) (w 0xfbc15746298056 0xd6c3ac463587da 0x624143466b893a 0x1c2e21187548e13)) (q (w 0x122a3aac42308c9 0x12323acc49d06b6 0x1d8e1088761893e 0xc8c02080190a11) (w 0xbd42b58019864e 0x29e1be8381014e 0xa6e14d857507c1 0xc9c19180410515)))) (q (q (q (w 0x11f418483448083 0x14b4202428b889a 0x642b14309850e 0xb8422340198082) (w 0xcf42cf40418892 0x1d54186875a864f 0xb241cb43458846 0x158e2a1816687c3)) (q (w 0x15d63ad848309d9 0x48c09280af01a1 0x167e37b8286815f 0x125c37bc50d0b49) (w 0x1d9616083968eb7 0x111c222803103a9 0x92411082188ecf 0xdb437147698496))) (q (q (w 0xed41d582ae8dc7 0xf141df82ae8757 0xdcc18986a6877f 0x11cc2ce84f08627) (w 0x1dae13d82868d4f 0x13e4252825b0989 0x1dbe12d84c68edb 0x1dc6239828309e1)) (q (w 0x13ba3b7c49b0edd 0x35c0b3477383fa 0x8e42cb837e8eeb 0xa1c2a683430c66) (w 0x14fe29f848a8b2f 0x1b8616286e1072d 0x128e15284a30e25 0x188e03b80710c45))))) (q (q (q (q (w 0x156a2dfc39f0b7d 0x1b3c202477785d6 0x1de615283f08d9f 0x1c1a3bdc0e102d5) (w 0xbf419a4707861a 0x1dfe1b083928efb 0x1e0623e857f0811 0x1d72135c2b104d5)) (q (w 0xb0c1fc83970176 0x1dde3bb84448f07 0x13da3c2c315055d 0xd841c8478787f2) (w 0x3dc0b742b98572 0x1e2e27d86a88f13 0x1c7a3c6c47109d5 0x107c21e471f81ae))) (q (q (w 0x1e4618880608f1f 0x11e23c9c4230ab5 0x137e26f84ad036e 0x1e5601680bb0345) (w 0x1e5e32084d90c89 0x192a3ccc1ed08d1 0x108c235464b84ae 0xe9c12b83088f37)) (q (w 0x4bc09985088613 0x1afe17b86be8a13 0xdb61ba836d0915 0xdb21bac075040d) (w 0x117c102479d8846 0x1e8611184ee8f3f 0x81a3d1c1c7088d 0xc3c17f47a5805a)))) (q (q (q (w 0xc923d3c46b08ce 0x1a7421f46c38d86 0x2c40b1443f896e 0x77c0ec40b182be) (w 0x1d5421185ac8d3b 0x5cc01583968b5b 0x1eae0e382028f53 0x125a3d6c12b02d1)) (q (w 0x14f42d1820f099e 0x1dc19b453d843a 0x1e541cb4077858a 0x6fc28145a38722) (w 0x1e5622284490896 0x85a3d7c0b9034d 0x1ec6248848b044e 0xd1c19b86e3072d))) (q (q (w 0xb320b0c2c502c2 0xb161cc839305be 0x922371c1ed0409 0x68c10447b3839e) (w 0xa4c1a34209834a 0x3fc0b047b58522 0x3e42c241618112 0x77c0ea47b781fe)) (q (w 0x17923dcc4450892 0x3e40b747bb8312 0x1efe16184488f7b 0xfc2220c2b10881) (w 0x1f0627784ed0632 0x1f0e014802b0891 0x16123e2c2bf072d 0x85a3e3c0e501d6)))))) (q (q (q (q (q (w 0x1f2623884ed0446 0x1f2414a83ab0a7d 0x1264246848b0182 0x85a3e4c36d09f2) (w 0x122c06087c90376 0x131a3e4c499091a 0x1f2427c87cb88de 0x1264246848b0182)) (q (w 0x119c187846a8f93 0x1e0619e8780861f 0x1b0e19e86c30811 0x13da3e6c0e106fd) (w 0xdb4245853f070a 0x1f0c0e882068f9f 0x3043e787ca8fa3 0xc923e5c48d0916))) (q (q (w 0x1c2c947cf867a 0x5ca3e9c65b001a 0x80a3eac0eb010a 0x3400381a50346) (w 0x12c2e047d7837a 0x1f4a2e0c2050406 0x443eb47d38022 0x12341b882888faf)) (q (w 0x1fc04281b08513 0x1f6e36784b48fb3 0x76c110823d04cd 0x1f7e02082ca8fbb) (w 0x111a3f0c4230891 0x76c10147e38846 0x1f9e0c780728fcb 0x12aa3f4c5890879)))) (q (q (q (w 0x1dcc27547038e06 0x7a423984668ee7 0x1fc03c80148fd7 0x1c0c25447ed810a) (w 0x1a341d385e48953 0x195c1ee85f68e07 0x1ef609d87bc8fdf 0x92a3f8c3610589)) (q (w 0x126427647f3839a 0x26c18b80628feb 0xe7c3a943178126 0x1c0617587008ea7) (w 0xdd23fbc3f306c5 0xd3c15747f9838a 0x9c3d247fb869a 0x9143fec7af0f4b))) (q (q (w 0xbac3a647ff8492 0x1192400c4c5098e 0x1852401c46700aa 0x7ca310c621099a) (w 0x13ba402c207009a 0xbac22c48078502 0x1b02404c4c103c2 0x1d9a16fc2eb05be)) (q (w 0x6cc0f4880b88b2 0xb2c0028362901b 0x20461248216901f 0x204e33183a10bb9) (w 0x179a173c2e708b1 0x1a5240ac39d0742 0x17b640a85ed073e 0x19e633c83a70bc5))))) (q (q (q (q (w 0x12422f6c5ed0cfa 0x134101467d851e 0x91405c8218902f 0x7b417c42198492) (w 0x205e40b820685f3 0x13c4022831d00c1 0x81a40cc15d02c6 0x5e43ba481b83be)) (q (w 0xa3c0e387d682f3 0xea420d4775885e 0x1260248790903b 0x188a3a6c4310e99) (w 0xfec0cd462380fa 0x19e640a86788337 0x1fd2383c2930e0d 0xfe43ae479189f2))) (q (q (w 0x1de1fc80768ebb 0x14f229ac0110a69 0x3ac3f344818902 0x1f9e08187f28a7b) (w 0x19aa212c2950849 0xfe4370466b875a 0x5861fc81608dc3 0x128a011c0090045)) (q (w 0x1ba440044a3855a 0x234001808e8dd3 0x119c02a82fe811b 0x6f429a408f88ca) (w 0x19ae1f6866a8a6b 0x128a15cc3f90571 0x62418444a389f2 0x15d614a85748613)))) (q (q (q (w 0x1ae000851900d5 0x123228cc65b0fa5 0x18a23e9c371095a 0x1cbc1654629804e) (w 0x1f5a397c6c10846 0x110c34e47f39036 0x7e40f9469d8062 0x91a3fac203102e)) (q (w 0x10cc04748018446 0x10bc155c2ab102b 0x3dc10a824a903f 0x208e02a82dc9043) (w 0x2096223804108b1 0x7ba413c5770a7d 0x20a6233846500aa 0x20ae07b80fd0411))) (q (q (w 0x11e2416c2310989 0x822417c467061e 0x1f7c22448318022 0xc17e82dc8fbf) (w 0x20ce36784b685bb 0x91a41ac31d00c5 0x440d4483781ea 0x20e62178007001a)) (q (w 0x152241dc0110345 0x113425941ab8356 0x1cce15987328a93 0x29a41ec1cb0fbd) (w 0x36c28140a78566 0x20e2281c2530742 0x92241fc25b04be 0x692420c25d0386))))))) (q (q (q (q (q (q (w 0x17f2421c011000e 0x5a407181298252 0x211624c84c481c7 0x1ce2094c1370251) (w 0x178a387c0090e1e 0x17c22f1c0e101ae 0x17da096c12d026e 0x36432947398256)) (q (w 0x190a423c5dd0c1a 0x178e2f185db01b2 0x190e00780130289 0x1a02424c0e10475) (w 0xa1a349c69309aa 0x1692425c24f02fe 0x10c4261452b8a56 0x2c10b45a5886a))) (q (q (w 0x1c360db870c909b 0x19fe33f84cd0ced 0x213e223881b1049 0x1ecc122802b0f5d) (w 0x20940f0881b102e 0x138e27181cf0892 0x1b8a428c041055d 0x20c102485380a6)) (q (w 0x1f7a42bc1ed10ab 0x21c10348598f86 0x5c609e8170810f 0x115a42dc1330a01) (w 0x1fea42ec4c705d6 0x1c8c20d841707ca 0x147439643e587d2 0x5b242fc2870aa6)))) (q (q (q (w 0xd8a0b6c0e50276 0x81a430c49106e2 0x37c280486380ca 0x1bbe24986ee90cb) (w 0x59a433c4230081 0x177a434c6b304e6 0x177e0b3852f04de 0x104a435c54d1095)) (q (w 0xef43fd486d8282 0xa121dec4170832 0x1264277441783ea 0x21be19e86d08833) (w 0x219242dc12f10b5 0x108c3e440dd81ba 0x21c6060821690cb 0x2146211849d10a1))) (q (q (w 0x91a309c5e30c25 0x108c3ef42898512 0x91440b87fc90e7 0x13b23fec1cf0f66) (w 0x1ffa43ac22d0452 0x129442e47ff902e 0x7843a4476d8eda 0x217621187628e93)) (q (w 0x125a428c47110a1 0x21de25984b706ce 0x21e611182290489 0xef21a8c3510ff5) (w 0x94414343bd832e 0x132c266868890f7 0x141e283820e8997 0x16a414384dd0969))))) (q (q (q (q (w 0x4293813889bb 0x4e4294856a8003 0x16d209cc0ab05ea 0x1940df82f5840e) (w 0x67c05485068a4f 0x67e10285b48153 0x141e070863b0e89 0xc6a0d5c1ab04fd)) (q (w 0x17042da427f8796 0x14a63d285b48797 0x122624384890f95 0xf1a2b5c12b0e31) (w 0x131c262837305d6 0x69e03a81a6898b 0x170636c864b0bb5 0xdec2f180db0bad))) (q (q (w 0x176e0e1820686f7 0x18ee0de800d1085 0x192e2528263098d 0xf74316468989ea) (w 0x1c5c41c45578aae 0x18b627a84990d36 0x16da2b5c3dd0ad5 0xe522bfc72d0afe)) (q (w 0x9f42864719859a 0x1082286c2870abe 0x133c34740ad815a 0x10b421484b08843) (w 0x10b629a862c8853 0x12c633b80e10c89 0x14cc20283d104fd 0x16602c815e84ff)))) (q (q (q (w 0x512267c2270a69 0x1902299c003000a 0x16c0ad455f826e 0x166141805882b7) (w 0x132433681df0431 0xa040ae421989ea 0x1364210462d8196 0x19de00182cc8843)) (q (w 0x1e9623982830f21 0x20de12c8211106d 0x111a41ec4231079 0x1852421c1e103b6) (w 0x29a43ec67107fa 0x1a82053c5650c66 0x132e265868f09aa 0x1a3e128839d096d))) (q (q (w 0x1a8614182810a31 0x17ea036c13d00d9 0x7d441445fb830e 0x21c4246487f88ce) (w 0x3c441e48718916 0x2206151879281e3 0x220e29a801110c1 0x221632e85490cc5)) (q (w 0xf761ee85430f59 0x220a2a1c53510c1 0x8c424647ad87f6 0xe1408f42318446) (w 0x20e43d648878716 0x15a621085688f5b 0x20e43d382ab0c75 0x155e0be85568557)))))) (q (q (q (q (q (w 0x134626884d90cc1 0x134432a84d30d15 0x60c0c485d689a3 0x179426c85dc8cc3) (w 0x3641cf827e8d17 0x4441c854284ff 0x3400385848a87 0xe9c33a48898022)) (q (w 0x1a1444445e18bc2 0x17741d386628ceb 0x101c19e85e09113 0x14d434d4407880a) (w 0xdb422983c68bc3 0xf221e3c8450cda 0x40c0d444538552 0x10c4222488b81f6))) (q (q (w 0x223e1618396911b 0x340de80071075 0x194426c86709077 0x1ba2449c33d1123) (w 0x1fbc32a46e98932 0x225609586548fdf 0x1af42fe48978bee 0xe7c32944b98972)) (q (w 0xba401e48998bba 0x20d201ec0930132 0x13e4422409383fe 0xba627c84188133) (w 0xdea20cc4f90cd9 0x62c0b6437b846a 0x5c60c6817082db 0xf92336c43510a1)))) (q (q (q (w 0x97c10c43e58322 0x13e43744219836a 0x15ae0be856a8dd3 0x6920bec17d07b9) (w 0x18ea1eec0fd01ee 0x134c2e1483583f2 0xa5424544d38ba2 0x211605d84908ba3)) (q (w 0xab621a82ad0a7d 0x195a428c1cf1049 0x1ff2329c653073a 0xb723fec1cf0dbe) (w 0x20cc32b42dd8106 0x7a410248338cc6 0x227622687809137 0x198a402c8050405))) (q (q (w 0xac4395489f8ca6 0x188e31183369143 0xbe23c7c78f0919 0x1bc37148a388da) (w 0x20be0d2882e80df 0x17722ecc1890bb1 0x100439d48a58312 0x3b43f681728e77)) (q (w 0x1e439348a782ee 0x22a63da82088e4f 0xd54038c0710ef9 0x16123bec6cb0676) (w 0x46a2c2c59309b2 0x2242455c0c70322 0x21da456c25710de 0xa1c10f86f78dee))))) (q (q (q (q (w 0x92423f824d0966 0x1cac0df84270ed2 0x676226819d0dca 0x109e19e877d1121) (w 0x1444372c8a308f9 0x113421384090afa 0x14123b4c6cb0d62 0x33c0ce477d84aa)) (q (w 0x16642cd85550b12 0xe5c15886e50b42 0x109c345844d01ea 0x1abc00586cb0d62) (w 0x1da41cd839d074e 0x6762da873b09b6 0x22b2213c35b091d 0x39c05d868b0e4a))) (q (q (w 0x16662688215013e 0x22442c4801f0f1d 0x10fc25b82b30b52 0x92c12381bf049a) (w 0x27c10a84f70b32 0x1abc1ce844d09a2 0x13dc39282c4887f 0x134404f821506c2)) (q (w 0x10fc35840fb81f6 0x67439d858501f6 0x93420f858c81f7 0x91c2488493037e) (w 0x1134268848f0496 0x2f405b80bf0d62 0x61c0c185f0833b 0x61c0c485d4858b)))) (q (q (q (w 0x4f600588a7027a 0x10fe3c486490b09 0x4f40ce88a70bb1 0x1b5209ec177087e) (w 0x3ec09e819d8306 0x3dc0ba413d8b6a 0x4f609e86c481ef 0x1e8221fc0c10e8d)) (q (w 0x2fc248458d844e 0xcb417f4599817a 0x166e0c485b8865b 0x21a2d0c1830c31) (w 0x18dc08e45b9839a 0x192604488a88bb3 0x1242213c49d084d 0x1b8a372c21506c2))) (q (q (w 0x172c0a0472580fe 0xec17845cb8696 0xa5414883908077 0x1cee446877685e3) (w 0x1d1e14e82910ab5 0x1e0c2d181a90f7d 0xdec30947698586 0x1ce07f80728c27)) (q (w 0x1dfa3bbc0ef0e4d 0x6bc417477f81f2 0x68c0d68824835f 0x6be0d481ae8f07) (w 0x1ec23c4c1bf10cd 0x1e3e14b82950026 0x474091822b01a1 0xac01383968f43))))))))) (q (q (q (q (q (q (q (q (w 0x16ee0bd85ba8f7f 0x187630a84d50c39 0x66c1cb87bf0599 0x5fc2f3482f8202) (w 0x219e0c186148bcf 0x21de30a817b0bf9 0x164a2eac17f0ba9 0x5bc036853d0276)) (q (w 0x5dc45280ef0b86 0x212c06b86b680db 0x5be21788148277 0x8222cdc59b0b91) (w 0x6922e4c17301fe 0x1a0240ac075042a 0x2e438c484b90ce 0x5443d44719800a))) (q (q (w 0x2e411f47a9859a 0x20bc3d48396847f 0x1c4a3d4c3fb0202 0x1fec2e347138b4a) (w 0x5ec2ea488d8836 0x155412787088bab 0x5c416985c89147 0x5ca169c4f700f2)) (q (w 0x546080819b02a2 0x106a0cdc33d0ce1 0x8a20dc34f032e 0x19dc1cb42c18582) (w 0x50e41781010286 0xb142ff817b0c2d 0x12142708202858b 0x73c42888390496)))) (q (q (q (w 0x16d441b80f51082 0x17ac0b345c989ea 0x1b9c1c484448bd7 0x472218c42f0862) (w 0x13da2ffc0c701d2 0xfc2272c34509ca 0xd1421183190eb2 0x13ec1f984f68cef)) (q (w 0x13643408421105f 0x1de61518778906f 0x191413c825110bd 0x1364338868d0bfa) (w 0x1de41ea877f0286 0x100421086cb0cee 0xcc04b4143906e 0xe5c07182cd00ca))) (q (q (w 0x158c2c180d3057a 0xd542f2833d0e5a 0x185413c81290612 0x1364338868d0bfa) (w 0x1cfc1b783f10286 0x10841ea86770ef2 0x25e41b84010d96 0x10bc21a82170919)) (q (w 0x50e3d486350376 0x4f20abc1570139 0xb4a0a8c1510f7e 0x16d42f283550316) (w 0x1a34128833d0da2 0x1ac426c88910f2e 0x20dc36584e502a2 0x10820a8c421012e))))) (q (q (q (q (w 0x1df4143418b89ca 0x34c2b1827110b6 0x1cac15882b5072e 0x11f4236808f083e) (w 0x15f42aa85890a22 0x1cb422685830af2 0x1a343438615067a 0x199c341862b0ce2)) (q (w 0x10841f783d509b2 0x20dc04b81510316 0x40c3b240978d96 0x19c05086ea82a3) (w 0x38c0a7825500d2 0x155415e8525050e 0xcf439685630b06 0x17f430a82790252))) (q (q (w 0x1a0c31586710d1a 0xfec1ea84d90cce 0x13642db867080d3 0x484203857d0a22) (w 0xbbc1c58535044a 0x12340ef87dd0896 0x139c02086c10e3a 0x108c15f846d08e6)) (q (w 0xfb415783d5068a 0x25c03483ef02de 0x28621086cb106e 0xc1428485950855) (w 0xad429387cf02d2 0x23c20f843b087a 0x162428885b708da 0x15e42be82bd0aca)))) (q (q (q (w 0x1854396844d0b06 0x18ac338868d0d0e 0xfbc05084d90cce 0x20dc04b83fb00d2) (w 0x116c21084db07aa 0xf8c44640978d96 0x1364342868109f6 0x286210809702ee)) (q (w 0x25c26c81870bf9 0x1dfc0a1414f8142 0x18d421985a1068a 0xb940ab811c8287) (w 0x171c43380ef006e 0x53c0a184d90f76 0x5dc36584210142 0xfcc1a040a1812e))) (q (q (w 0x2841fd819d0142 0x108439e8097812e 0xe2c11f85148143 0x53e10185b48287) (w 0x12643bc86770e25 0x15d20abc3f309f2 0xa1c2db827508da 0x160c2be85550a22)) (q (w 0xd0426c86710e5a 0x130c2258419049a 0xd020c5c4f90932 0x10b4344818b0cc2) (w 0x18d417083950f4a 0x50c365815707de 0x1c5c05083f307f6 0x126420c85a50986)))))) (q (q (q (q (q (w 0x10841ea809709f2 0x6e41d785aa812f 0x73407d40a18822 0x191407a87b30492) (w 0x1554143824d04a2 0x9e420285830b6a 0x1a3434085fd030e 0x2843bc83c909b2)) (q (w 0xdcc1cd842107aa 0xb7c36540a1812e 0x95c07dc6d10d0e 0x173419e87bb0bca) (w 0x19c434686810c6a 0xfac1f784d90d0a 0x28604b84210142 0xb1426c80690d01))) (q (q (w 0x25c050840b07f6 0x95c19e80fa80d3 0x1a3434088670bca 0x18d42e684d90ce2) (w 0xfec373806907de 0x108405083850816 0xcf42fd4069812e 0xa12050c4050806)) (q (w 0x1674374864510f2 0x1554384824d049e 0x9d41cd80a10b06 0x136434083b90bca) (w 0xdcc3e083f1061a 0x1b2c33b84f90932 0x1a41d883d50842 0x5bc31a40a1812e)))) (q (q (q (w 0xed436580a107de 0x1a6210809700d2 0x4c004800f0b09 0x17c2034c0690013) (w 0x25e2ea85d7030a 0x1dda050c17b0c11 0x1b430640fb87f6 0x1cfa036c6570306)) (q (w 0x19520a1c36f06e6 0x1bda0abc65f09aa 0x5be297827d019e 0x228a0c2c82f0ad1) (w 0x1f042ee858304ea 0xe6c1b983b9080a 0x17dc0c384f907aa 0x1554286418b8cae))) (q (q (w 0x20cc2c183a3074a 0xf54181844d0e5a 0x193432c86510c4a 0x195c2fb81870cc6) (w 0x1a42b486770cba 0x11b4226857e8373 0x13d410b822309da 0x109c1b981430e32)) (q (w 0x6e41f8836f06ee 0x17dc33b81870cba 0x19442b483d50ef2 0x94436581850cae) (w 0x50e03486630c82 0x6aa0dcc4e50ad1 0xa1c12ac885043e 0x160c2bd8555019e))))) (q (q (q (q (w 0xf540dc806d0e5a 0x1944312856909b6 0x61432b86cb0cb2 0x1a4331864104a2) (w 0x2212036c143028e 0x86c10f82370f12 0x151c06782870356 0x1cb42c1857b0aaa)) (q (w 0x1b41fd860d0306 0x9440a181470c6a 0x196c2b484db07aa 0x1b2c32c86510c4a) (w 0x61432b86630c82 0x62c389406d80d2 0x50e24c84f90ef2 0x112c23688a50afd))) (q (q (w 0x1064261887504c6 0x1e941d586391072 0xf540a183ef0c6a 0x13e432b86410cb6) (w 0x1b443287c90932 0x1a432881850d96 0x179c30b406d8ad2 0xc6423241438cc2)) (q (w 0x6163ac83f1061a 0x14520c5c8390bc1 0x6fc1ba41ab870a 0x162421e85c30b6a) (w 0x1974396844d0af2 0x19dc09e841f030e 0x13dc27d81850cae 0x1b42b483d50bee)))) (q (q (q (w 0x1a433186510d96 0x95c2268832830f 0xb041cd85dd114a 0x6e409e865d02a2) (w 0xfbc1f586350cae 0x1b42b483d5030e 0x1a4331865b0d96 0x15e429387e882a3)) (q (w 0xcf4396844d02fa 0x61433b841f0cba 0x1b2c2b483d50bee 0x60c33186510caa) (w 0xfcc32b83fb0c1a 0x1e020bec06902a2 0x1b0423688890896 0x15a415f83450b92))) (q (q (w 0xfcc32b865100da 0x8540d3418580d2 0x10f40df824b040e 0xbe4047888b083e) (w 0x14442db85b508da 0x15e42be85c30b12 0x61432e872d089a 0x60c0be83ef0c6a)) (q (w 0xfcc1fd86570c1a 0x196c328866302a2 0x1b42b4806907aa 0x15a439e81518d96) (w 0x18e43b7851882fb 0xfbc3d286350756 0x61632d849909f2 0x1f042ce87510509))))))) (q (q (q (q (q (q (w 0x1c4c1b98707070a 0x5f41f987790cee 0x1a432d86cb030a 0x54424c84f900da) (w 0x1a6034864f0ad2 0x1742036c5bb0b79 0x184c3054151852e 0x126c441417d8bc6)) (q (w 0xb4401d41858a7e 0xa601481d88077 0x61e0b386bd0e71 0x41a0d3c4f90c95) (w 0x1562083c0030016 0x1562055c3650156 0x223a0dcc3690146 0x28c0b3423787f2))) (q (q (w 0x1c42051c0d5021e 0x1acc067854d0b3e 0x83a06ac2570a5e 0x1072107c4970a56) (w 0xcb20cbc1970e46 0xcf420442b58616 0xb4e12c824685a3 0x131c172c22909dd)) (q (w 0x21d42634303894a 0x7ec04e4305894a 0xcb618682fe83f7 0xda600680071061) (w 0x8a438b81f50c75 0x20c411436f898e 0x7c60f881f30006 0xdd625c81870ca9)))) (q (q (q (w 0xc2e232830b011d 0x1ffa09dc17f0275 0x16d21bbc25f0386 0x70c2da43ab838e) (w 0xec61fa8890875f 0xd141f184e70a7d 0xed621183f307ea 0x209442c881b088d)) (q (w 0xfb60bf871a8773 0x131c205878d0775 0xf6c20243ef89ea 0x12dc23d840887b7) (w 0x14bc35980cf0af2 0x101e114882c8807 0xa610280290405 0x106a208c3bf0831))) (q (q (w 0xef61de85ab0786 0xdf414c83570031 0x135c2b28633014e 0xacc204857909b2) (w 0x29e21187a68033 0xa1a14cc17b0a6d 0x94433143578d6e 0x17f426c85f68787)) (q (w 0x195443b833e8837 0x9cc13885d2867f 0x108606b824f0bd6 0xef2215c33d0ca1) (w 0x24408f43bd89f6 0x13c15a40918242 0x97412c8674823f 0xad6159863084b3))))) (q (q (q (q (w 0x186c34881810bd1 0x1a4413f85e8885b 0x11ee343861b0cf6 0xf600180570079) (w 0x15e27a878700d1 0xb4a111c22305a5 0x73c2da42d38422 0x12963fe85b4892f)) (q (w 0x5ca25cc0db0701 0x2241fe8517016e 0xb740f686d68987 0xff43da81011056) (w 0x70c40242dd8112 0x110c3a644c78fae 0x13960e685b489af 0x1012286c5b90b69))) (q (q (w 0xe742044517873a 0x14bc06787108a4b 0x14ae21988348a4f 0x43c10f836b0eb5) (w 0x1934000421f850e 0xfc00b81490c4a 0x28c088810f04e2 0xaf4291828702d6)) (q (w 0xc6c1bf85730aaa 0xa3a000c0d902fe 0x126424540a3894a 0xc6e27c86c88293) (w 0xc0a2acc057104d 0x13d4182430389f2 0xbc617885a2860b 0xb02156c42f0559)))) (q (q (q (w 0x6cc01e42c18546 0x15961fc8768807b 0x20720dec1bd06d1 0x13e43b6436987e6) (w 0x9fe0c0827e8aeb 0x11ea055c28d0155 0x12bc09e428d885a 0xb0615382c0885b)) (q (w 0x15d21b7c5a506dd 0x13e41e3425b84b6 0xdfc05684b4878f 0xdac052820e815b) (w 0x1bcc0878239043a 0x148c1d080db04a6 0x18cc2d485730a8e 0x11ee15b85b4841f))) (q (q (w 0x1f6a257c5c506fd 0xe840004575873a 0x14b629685168afb 0x9f401f801b0151) (w 0x1dec3a288490eae 0x155415e8547050e 0x180c26a85fc84fb 0x1656376807689ab)) (q (w 0xcd635587850669 0x167e032889b0b69 0x10cc34c806909d5 0x207c00645a1886a) (w 0x4a444a42ab8556 0x135e17084d68b47 0x195a2d2c2b30701 0xfec36a45b9914a)))))) (q (q (q (q (q (w 0x171602982048b77 0x1fac053884d0fa5 0x108c155885103d2 0x174623c808e8b93) (w 0x7e43d38053033d 0xfe4047875908f2 0xac1ca40538552 0x179406b86448057)) (q (w 0x1d6402984ca8bab 0x4fc022816280a7 0x95c3314045828a 0x1cec1ca44cb8bba) (w 0x16041578487057e 0x1606218805709ea 0x12ee24584bb0729 0x19422ebc8170b69))) (q (q (w 0x17863088671026e 0x13c22f1c69b0ad1 0x1b2c2e4847310fe 0x77c41d85e30fa6) (w 0x12441c484450892 0x10c402b83f909ea 0x85c24b84488bc7 0xe262f1838906c2)) (q (w 0x209412187470b01 0x6cc218847508e6 0x7d42e785b48bcf 0x13d424c85e709e2) (w 0xe3c12445cf80ae 0x179e2238449097a 0x13d41c384430991 0x110c25d84448887)))) (q (q (q (w 0x122c2f38243047a 0x9241c784488887 0x173c29a88430396 0x10c40298443095a) (w 0xe3e1c4848b0bc6 0x7ce0f987ab0b69 0x110e32888890d85 0x1e5c38f82530d19)) (q (w 0x195a25dc68b09b2 0x2740bb84bb0886 0xbcc18880650116 0x20a418587551036) (w 0x7cc33686d503c6 0x82c29a81e30242 0xc4622384990f1e 0x126418881b31049))) (q (q (w 0xc463c78041055e 0xc440f0c1e11049 0xfe42238449070e 0x10c402983f307f6) (w 0x2e4059800b000a 0x12642f1838f0f62 0x7ca188c3890916 0x6cc0e381ef014e)) (q (w 0xa1c35a80e283e7 0x18740ab80910b82 0x1bf416280650116 0x13c41c382750fba) (w 0xa8c02f84750ab6 0x14d40ea87eb0b02 0x13d424c831103e6 0x14c02b83f307f2))))) (q (q (q (q (w 0xfec3c7848b0862 0x2cc2cc800b000a 0xe241c787b10172 0x7a4053405f8bc6) (w 0x17e02f856883e7 0xaac188c1e90051 0xe2642681ee870f 0x38e071889702d1)) (q (w 0x1e9a028c0510289 0x131c2da438f8b8a 0x12e02581448863 0x516002800b0115) (w 0x2102221c0290b69 0x862224c5b501ea 0x7f429a4219870a 0x11d634d82e90dba))) (q (q (w 0x1b121e1c3c30c81 0x13c423685b7089a 0x1444358828704ea 0x13d42d985af0aaa) (w 0x13642a4868c8977 0x224425d88850d62 0x4341288796898f 0x21c424984c70786)) (q (w 0x15c1fc86d50306 0x17402f83fb0ad2 0x1c0c44e44c787e6 0x12ec25b45818ce2) (w 0x19442658889089a 0x1984358858109b2 0xaac22486c500ba 0xfe4047846d08e6)))) (q (q (q (w 0x176a25dc3fb07e6 0x40c1e484870056 0xaac0d684490fce 0x119443f81f505f6) (w 0xc3c23884f109d6 0x1b9425d82a3053e 0x14c02b83f3098e 0xfe42b486cb00be)) (q (w 0x86423a402b89ea 0x1b2c01581490f92 0x11fc2b485a100ae 0x16d2015c4f507f2) (w 0x108c1c340538fca 0xba40fe86dc80bf 0xa7e128876a8433 0xfe42da805f0d95))) (q (q (w 0x108c365405f8056 0x28e23980a285f7 0x1b2c21182f903ad 0x1214123888b0146) (w 0x86438684f50ee6 0x1ab42da40a380ae 0x28e0518568870f 0x30c08b811503f5)) (q (w 0xbe408f81a30116 0x91c3f3824b0dfa 0x1214241813f09e2 0x1dcc353877108e6) (w 0x3d417d828f0ad2 0x20e402f80a30b6a 0x15c1fd83f909ea 0x80a02fc02b052e)))))))) (q (q (q (q (q (q (q (w 0x176c445824b102a 0x17c01582970386 0x3d60f282cc8147 0x3d41ca87010791) (w 0x3d61f983f904d2 0x67408ac3c102d1 0x1b5418f833b00ba 0xe6c2e6812702a6)) (q (w 0x64406385ff0186 0xfcc1fd80f5006a 0x13c410380650ff2 0x21ac34540c389ea) (w 0x1b540b586b30f2e 0x30c06980e90286 0x9d41428485093a 0x19427886dd09d6))) (q (q (w 0x80c103845f08c6 0x10bc02b83f309ea 0x28c21183fb0366 0xa5c3fc81ad06c2) (w 0x30e02f806f0056 0x1a2c21086d10cc5 0x1e5c0a1805d0b82 0x3a445540f58d62)) (q (w 0x224419e80f4822f 0x11041ca40f580ba 0x11c438285cd0d62 0xb1407184f10a5e) (w 0x47e0748117050a 0xa14032879f09e1 0xa5c07a8117023e 0x13d436a842f083e)))) (q (q (q (w 0x6cc02b83f307f2 0x1fe40d6836107f6 0x2640ee81bf052e 0x108c06181df03b6) (w 0x17c03780a30056 0x17342ff402b8ad2 0xae015835480bf 0x16d2051c29706ed)) (q (w 0x21ba015c6cb0056 0xfcc02e40c384a6 0x16340d5830281eb 0x45e015805709ea) (w 0x123c114822f110d 0x15c27a858d09de 0xe2c090411f8056 0x127c08f4121870a))) (q (q (w 0xfcc1fd81990ad2 0x7b4365411f8056 0x24401982050362 0xe141c583610242) (w 0x13bc2478229045e 0xac02b84f50b1a 0x15a40a8811f0b6a 0x24624f85688067)) (q (w 0x198a019c02b0066 0x1a2c184813b0252 0x175208fc2750f2e 0x1534359816709b2) (w 0x47c3f782870252 0x15a424f84ef04ea 0xac02b84f50b82 0xfcc1fd82c501ea))))) (q (q (q (q (w 0x15a2019c0330b76 0x201a019c033022e 0xcc2b480f5893e 0xce27a80570056) (w 0x15a2022c04502b9 0x91c116822909de 0x84402b84f50716 0x123a02bc0330056)) (q (w 0xcc10880570122 0xacc1be402b8056 0x1194295846a8067 0x200c196846480af) (w 0x107208bc4150123 0x24608b84f50122 0x1d4a08bc7eb0b69 0x136432d411f81b6))) (q (q (w 0x217443241218d0a 0x13e40da840708ae 0x14541108838827f 0x9940c541438292) (w 0x52615383c5034e 0x27406d859b0b2d 0x5540ac868b0f2e 0x12640c5825f050a)) (q (w 0x21d4126827509a2 0x47a0a9c4f909d2 0x13f42644155867a 0x1cf42b441598776) (w 0x126417d85588333 0x69e26881990ad2 0x1de420887a50291 0x16743c841498546)))) (q (q (q (w 0x155c3cb41ab88e6 0x13d438b80a30736 0x28e268802b0d5e 0x1f043cb80d31001) (w 0xdcc0d6c5570ad6 0x150c34482630736 0x18d42fb81ab0146 0x9fc34585b50292)) (q (w 0xff432a86570daa 0xa3c15986510d52 0x1abc27a81a70cba 0x156432d864f0056) (w 0x13440cc85690932 0xdcc0d685f68147 0x1a2413186350736 0x1b5413f868b0292))) (q (q (w 0x13d435483fd0cae 0x193c0cc802b0d5e 0x13442b484990cb6 0x2620d3c6550d96) (w 0x1a2413183c508ae 0x12642ac86cb0846 0x6d426881990ad2 0x20fc0aa8796835b)) (q (w 0x13d41ea8657098a 0x12642ac802b0d5e 0x224426881990ad2 0x5560d6868b034e) (w 0x25c13e85910875 0x17dc12687970896 0xfbc36a825b0636 0x5541fb840b07d6)))))) (q (q (q (q (q (w 0x1abc23f81b5035a 0x196c326864f0056 0x1b2c211865d083e 0x6642b484990ab2) (w 0x224c08f415589a2 0x20fc36a879707fa 0xf5434584c504fe 0x156401586af09ea)) (q (w 0x1f0208fc4d10332 0x47c1e28635050a 0x1c5c1b9840b0cae 0x19540d581550316) (w 0x196c32784f50d96 0x13440cc85690932 0x98422140a38146 0x13d41df84110e2e))) (q (q (w 0x118c186865b0c9e 0x12642ac86cb0846 0x13442b480a30332 0x150c0fd85c2823f) (w 0xc6c38b830505de 0x1034207840b0b56 0x196c327802b09ea 0x1564365845d0f22)) (q (w 0x28c26885690932 0x128c1f841558332 0x108c38b86a1034f 0x1e940a941ad8932) (w 0x1c1c18982ed07e2 0x131444c81ad06e6 0x1e4408f81550cae 0x28c18686cb08ba)))) (q (q (q (w 0x196c2b484990ab2 0xac35784f50c9e 0x14a051c4d10332 0x1b2c3c8805388be) (w 0x13440cc84990ab2 0x1eec2b785be823f 0x1e5c08f814306a6 0x1a2c2628153107e)) (q (w 0x18d43d2814905da 0xac35784f507aa 0x28c26c86810d96 0x156421783130736) (w 0x134424c81510332 0x1b2c09f84d0823f 0x1de418681ab050a 0xdcc08f87c107e2))) (q (q (w 0x66424c86cb09ea 0xa0c0d3411f89a2 0x8a42348675061a 0x1b2c21184e906de) (w 0x1c5c05184d90ab2 0x106424c819909ea 0x21f20a9c4d1023e 0x1eec1cf80010afe)) (q (w 0x50c0a483530d16 0x1e4423684730e26 0x1c5c225824d02a6 0x1a0408f831b0832) (w 0xac35784f507aa 0x10bc0a880a309b2 0x12642ac86cb0846 0xcfa000c4d10332))))) (q (q (q (q (w 0x112c21d85910aaa 0x224418d824d0566 0xfdc20583eb07de 0x108c358800107ea) (w 0x136401586af0d96 0x10bc20f81510146 0x13440cc84990ab2 0x1d2c3e540018ad2)) (q (w 0x158435240a38936 0x1b2c175813e823f 0xba427c8303080e 0x50e22f814e827f) (w 0xac26081df078e 0x1b7423883bb077e 0x86409f818b0e2e 0x54427c80010be6))) (q (q (w 0x52626885690932 0x76c12f81430f91 0x62c36e81490132 0x42f98219027e) (w 0x1b2c268856909f2 0x6241a085b88003 0x439e40998d16 0xca09fc5690003)) (q (w 0x1b12019c2d10c7e 0x8442214143827e 0x122c247883908be 0x1dc0d841498e3a) (w 0x1f5c037833b1122 0x16d41aa847d0b6e 0x50c25b85af0a22 0x1e5c160813c829f)))) (q (q (q (w 0x53c12b82510d16 0x4fc1ad8361055e 0x50c2268437052a 0x8443a7813c829f) (w 0x95c128868b0f2e 0x9aa0a9c143027e 0xd541be847d00fa 0x16bc31985110b6a)) (q (w 0x22440a984b70b52 0x53c357854305c6 0x50c226843706a6 0x10b40ec85d6829f) (w 0xd8415782c10b0a 0xe9c357868b06b6 0x13ec02e814f073a 0x11cc236843309ea))) (q (q (w 0x50c21b829508e2 0xa621b8028829f 0xe0c15988551121 0x6fc21e858f0ae2) (w 0x91c122858501a6 0x16d4014875f087e 0x16343b0841f08be 0x13dc01586af0a86)) (q (w 0x11341a984730866 0x1612014c14f0286 0x1e00680070022 0x108c0e888530345) (w 0x20943b082130b6a 0x4fc01486b10846 0xa542198473000e 0x10cc003849f0292))))))) (q (q (q (q (q (q (w 0xd2c1a8400d88e6 0xa61f483690752 0x52630c817b0c01 0x6dc057824d067d) (w 0x26c04e804300c6 0xf8c07186b30a9a 0x102c207840d07ce 0xfdc1f588770c2a)) (q (w 0x1a142d585c7006e 0x19404d414f8cd2 0x171c01b814f02a7 0x103434286690b56) (w 0x10340a9414f881e 0xfac20d4153881e 0x54c36a80e302f6 0x38e35983f707d6))) (q (q (w 0x55a0a9c3f70da9 0x7dc23484d50532 0x10c19680630126 0x24e1f383eb07ea) (w 0x2720aac23f0bb1 0x103c20680938126 0x9340a980e30a9a 0x55e207840d0136)) (q (w 0x9c0d880430139 0x48c05780c90136 0xfac14e8157024a 0x102c207840d07c6) (w 0x3c031809c8087 0x2bc0db81bb0b56 0x10341f383e307d6 0x24a031c40b081e)))) (q (q (q (w 0x103c2068063049a 0x10c0a980e30a9a 0x10e207840d0136 0x1342031c3f70b7a) (w 0x3241b18093891e 0x49405782330c6e 0xfac205840f07c6 0x145413340af87e6)) (q (w 0x19f425440c989a6 0x7a406482610c7a 0x76c41d81f909c2 0x2d40898207040a) (w 0xf8c11583eb01a2 0x81420b84fb0a76 0x2d61f5822b0b6a 0x21242fa85370c81))) (q (q (w 0xbd412681bf0482 0x14bc359850f0a9a 0x2d408e80d3030e 0xfcc35780af02aa) (w 0x53c205840f07c6 0xfac1fb804300da 0x904101406380c6 0x42c045804d015e)) (q (w 0x2340a287a1004e 0xfcc1fa804300c6 0x102c20783e307d6 0x4b42fb402787ee) (w 0x193c2d540438256 0xdc2e1404d8cb6 0x53a013c027009a 0x1952013c02709b2))))) (q (q (q (q (w 0x11a201bc1290086 0x75c08381e9065a 0x13b41368485048e 0x10e21184730f22) (w 0x167419682f90b69 0xfcc156854308e6 0x13636584d107ea 0x59c0a185270d15)) (q (w 0x13b4021849302fa 0x1b2c2398091009a 0x103c20683f509f6 0x150c01380970816) (w 0xfcc35784d1055a 0xfdc1f58153006e 0xc01e803a809b 0x1674196804f08aa))) (q (q (w 0x1b6c21180430b56 0xfdc27d84730122 0x150c207840d07ea 0x10642e083f3055a) (w 0x9c268840b049a 0x1c5a01dc6cb009a 0x72c36f403d8932 0x1b2c01d84d1076a)) (q (w 0xe8406c82b48087 0x10c0a1868b0d62 0x25c1f986af006e 0x54c1f5802707ee) (w 0xe8405640438762 0x50c34584d90a0e 0x189c2a6833f0f2e 0xdd429786b3019e)))) (q (q (q (w 0x54c1f58097006e 0x17041fb817d0d5e 0xf41f98043004e 0x13ec20584d10076) (w 0xacc317821e8077 0xe8421487110c62 0x1a2c28585b10aa6 0xdd429785130286)) (q (w 0x5f42e086d5006e 0x10e357809709b6 0x50c34583a10b4d 0x123c1a986d5006e) (w 0x127c35780970422 0x1340218890809b 0x1b2c1da813f08fe 0xfd41fb849f02a2))) (q (q (w 0xec01383eb07e6 0x95c0a1402789a2 0x181c14c86628077 0x13bc17484930e22) (w 0xec14382750c0a 0x14bc067802709f6 0x1abc38d86b30a9a 0xfdc04b803707e6)) (q (w 0x13623f84d08087 0x1caa021c68b0086 0x1ac415983290b16 0x119c34f82f3083e) (w 0x7d40fe859f0d4e 0x8a400640638286 0x18c14281b50df6 0xfcc357802709f6)))))) (q (q (q (q (w 0x3636583b109a2 0x1b2a031c7fb032d 0x19b2045c4f108e6 0xd52046c5b5038e) (w 0x9c2f9849d00c6 0x11c4365409189f6 0x13c402180090122 0x13ec013800d09de)) (q (w 0x361fb86d509a2 0x108c41481c70771 0x17cc1dd803c8087 0x57201ec4fb004e) (w 0x19d414084ef0466 0x1940ca85db00b2 0x5fc0b585b50b8e 0x13ec09381370c8a))) (q (q (w 0x3641f6800d004e 0x3540a983f30d5e 0x13ec0a1868b02fe 0x54c1f986af004e) (w 0x13ec3b886ca8123 0xf2056c00d004e 0xf601386dd08e2 0x16a431985a50d61)) (q (w 0x43434587110742 0x2be1f986af0762 0x5fc09d82730ba5 0x13bc13a86d50d16) (w 0xf436c80af0926 0x150c11a878f0d96 0x13ec07a85f3015a 0x2441bd800d004e)))) (w 0x2be1fb83f30d5e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072825),(3,125356406571176),(4,195),(6,139103322235036),(8,1026919682631073939),(10,80274013634694),(12,1271282688770091462077457424766480533688680471),(15,9482765999298917818474),(17,68916963040788673358667911),(19,139103322235101),(20,5192861427203010438008051699261585),(21,16309280983),(25,31133418919791602369683488),(27,86871887831067),(29,466969),(30,626472924476849519210381459625),(32,127008761258150),(33,5030639291900001327379459582820521),(34,66497856775239131735425170),(36,111611974123661),(37,86871821664399),(38,115),(40,1058470167850475666),(41,1067482319538299049),(43,1058470170803470504),(44,76472675437228434505547921),(46,1835104),(47,4624921765511848427887129443590280),(49,5192861427202936637526457818751121),(52,133605495595214),(53,23576488605835282509545478),(54,86871888756769),(55,129204361502859),(56,8670969628123867521163),(57,8191322730618527293575),(59,968388282986668167),(61,13892837519),(67,113811198886023),(69,1153060607593250989),(70,626471715551038917278556504233),(71,1062978719843991756),(72,9335065933818939007030),(73,16376283314),(75,86871888822305),(76,15033630753),(79,107),(80,1134992876326101023),(81,1153058410113810613),(83,8966176092742692978826),(84,282270278373146871828672757766),(85,2028471242300489109506482273075206),(86,139103322235053),(87,76473524244196742462111803),(88,8117414157133615882380),(97,36573806509514314957979673),(103,3449209),(106,710654963137306973800625340441),(110,117570471175457090184601610),(120,601709892007956818701038461081),(122,9445872510050443370653),(123,7637776301465502171283),(125,968370137823649937),(134,16643981371),(138,29319698112917294823981070),(139,139103993348269),(143,15827770339336567513162),(144,229),(156,282277532887434866873424109578),(157,270246216292581401),(158,9150621010532305518689),(159,249),(160,8412728724089973891266),(161,120),(164,125904685858849),(172,75264192587205291147804856),(173,66498483964537087903039633),(176,8412683685342639022215),(182,716158662683549838),(183,47688569667190657477850852036970823709),(184,999886538987937931),(186,932341340804694166),(188,10551785325185745502233),(194,616567590220394194411441193128),(205,113256207958097),(206,10603995169),(207,1392782),(208,194621209395299),(209,873790146729820294),(210,873792345753075846),(212,124804368777350),(215,9298217465724473000070),(216,873797843311214726),(220,16617236399593237087901235419493253126),(222,8412526041763293757582),(228,68916963067816319242608790),(234,819750800968704134),(236,1035927981128999046),(240,9150634526281876054182),(247,95669055742090),(248,70730646949646492027420843),(249,73450914551748141218373770),(260,7158124910807975280774),(263,6957173539756478022558477596229657),(267,100067639189650),(273,851280947034923158),(280,133605830926517),(283,1040450275608486038),(298,62478746408962650102050616918283665436),(300,833266547921461338),(319,436899197472727065),(324,76171477315281164491440278),(325,500916249595990120877827675837286534676546),(326,8486511197881273352294),(327,15705358563),(333,2515266406971510306941989988876316),(335,11806479223651947700256),(341,1058459174210732200),(347,113811198918815),(348,8966090515553747280019),(350,3547423),(354,123155906789409),(357,963883583378350214),(359,1035945575462789254),(360,1585320401054588960),(361,1094475326912929942),(366,8670902060383414247575),(367,1094503917571219657),(370,9445872510600199217333),(371,136355079921832),(376,8191327264457341853834),(378,1360014),(383,113263389532298),(384,128656552321162),(389,1062978719844016334),(391,129207784546474),(392,8671005642625088069800),(395,51989713904173907562283144),(403,3579064710502537543712),(409,1040449725382910154),(410,586852495584297529826197651598),(417,3383607),(418,73450951463264434129584322),(419,932356186829086879),(420,10551974489564368805902),(426,144),(427,2213861508018545573910),(428,999917329071677587),(430,1013428127551529110),(433,117661972979858),(438,133605831155925),(440,133605831123122),(451,15503646862),(452,6715425589181172514987),(455,1058470171071865002),(468,8412728726839155589314),(469,15503532199),(471,12282306727),(478,76472970819354881825120401),(481,136351656132665),(485,106664037671058),(493,12987070831177367224352),(494,7158160953350030549130),(496,8523395679932774531207),(498,633894217187867473561049571473),(502,1288077324264357913),(513,10588976087196414443552),(530,8523350641186648252554),(531,1139544310817661106),(533,113256207884346),(534,8486502173637977514081),(536,1053967669412659372),(553,9150593986187239162008),(556,136355079848104),(567,101717040849042),(571,130307833036972),(572,138554371571884),(573,13892927647),(576,1819518576525467666),(580,9445854495651329917107),(586,13872496542212319518776),(587,15503646887),(594,15503655095),(597,1117027414004367540),(598,1135043461982617780),(599,42540427859477222344168563295893323798),(600,963870381855465495),(604,12617969311017995788313),(609,932341340871843987),(613,136349642866745),(615,1103507265045233832),(616,242),(619,15637995687),(622,1020159311048953521966351319072),(623,9482743481300378353868),(625,9150625516331694743727),(626,12282290311),(640,14351864145614343323654),(641,4464580488031405129753),(642,213311967100962),(643,26296202859679909463449626),(644,123615100291544634567647238),(645,3449113),(646,13893034119),(647,3449143),(648,3481969),(649,3514655),(651,12987052816778924843040),(652,98967590600762),(653,3318037),(654,3514721),(656,3514649),(657,3547417),(658,12987052816778589241376),(660,1237127),(661,130304208887976),(662,11843354684208932642848),(664,14315123807345938333762),(665,10604470407),(666,1026919683100868776),(668,16980386014),(670,999886538719502471),(671,1099011914909532372),(672,4464634531777024884761),(673,8966144558197707735208),(675,3547447),(676,1693419988130259000),(677,1896081970556502072),(682,3547457),(683,29319808829440772280672285),(684,1099011914909606109),(685,9150625517433353994438),(686,2515308503280075497729613917339700),(687,819705163584626715),(689,29319845686869884500394006),(690,69823436044572409723961478),(692,252),(694,29319698112917294823981078),(698,36574286124867380379582496),(699,133605831188693),(702,36573326849134051570475033),(706,9799024774),(708,3383655),(713,80273610948666),(714,68916704772862491541774471),(721,85763987578907),(725,9335079445721964413122),(726,9298253517067185127626),(730,174),(732,123155503333409),(736,136351656902713),(740,614091710400100364491519549608),(741,1013426478418354370),(742,8412692696941886718105),(744,9298217483320686117036),(745,2213861520664204410902),(746,819738701105192983),(751,151046518514938761147261861910),(752,113260301500443),(757,16926990787607296603275286),(758,1117015867252736089),(761,140754468774108),(783,4464580488581496635424),(784,16912728094),(785,8191291231262276206737),(788,999917328870269063),(790,76472675473257231524511897),(792,26599578080260235488083990),(793,3383639),(794,9335079443521531822237),(797,1026919682631098536),(798,1040432131183337622),(801,13087522971),(804,7637740263871517638790),(809,1008923972396064826),(821,9335146994218279608473),(823,16309330098),(828,1008923974476701785),(831,16913186902),(837,1245208),(839,13872496536165609562167),(841,15705309280),(843,122060220686486),(846,128106460790951),(847,1094504467595583658),(855,1753174),(856,1884262),(857,3383583),(860,1008859099196284955),(861,100617260703894),(863,8670969627573977735313),(864,1094503917638443206),(867,8191322757010028044430),(869,234),(870,26599578080272879938953242),(871,1697910392007360544),(873,1139540463198109884),(874,1294366),(877,15839617219),(878,1139547611231781084),(880,972895730972352647),(881,129204361478283),(882,1094498968694874259),(886,8412670175645416308881),(887,1693488165703065656),(888,13872496542762679066649),(890,109413152178311),(891,7626493056676983223133020365422626),(892,1117027414004408500),(894,103915594293390),(895,1153060608666992757),(897,1116976276981891161),(901,623996742166823858302160109778),(903,564567761451555793583522513031),(906,8486326530506415587462),(909,10551929440923711389721),(910,1099011915513651410),(911,16926990841650492131713038),(912,29319698144468883111936022),(913,8412728726838417309849),(914,129204361617547),(915,8191142586083274047633),(916,16926990841650492131721238),(917,1612355193965133894),(918,1585320401323024416),(919,73450914556265487358607560),(920,4464575989931013570585),(921,36573806514022864535543864),(922,13872496536165005320217),(923,202324166148200),(925,1117019716349272262),(926,16980582622),(928,1121520017039089872),(929,16711950558),(930,10551929453568162258970),(932,1040455771153162409),(933,1121529913046130869),(938,1094504467595583690),(940,1139544311555875029),(941,37481017459632091190165538),(942,1040450275608510671),(944,1139544311555596466),(945,1139544311555612853),(947,8560329705972183711912),(954,8634098642579275219111),(956,123160135016604),(957,10551929453568162258958),(961,74961924229789240857280646),(963,17181630671),(965,16980385999),(967,16309051574),(969,74962366992199753001402566),(970,571996609764109550677930729494),(971,1490998),(972,1062978718233125003),(973,1094503917571096746),(974,1094503917571219669),(977,1044962122311000233),(982,73450656261288018413158559),(983,873796744135131270),(984,1094498968359321746),(987,968361341193633882),(988,8523413684433464967302),(990,8191322730618527391891),(991,999917878961627271),(993,127008760782983),(994,8523395679932774949014),(995,716156463526002778),(998,12617969311018801094687),(1000,127008761045127),(1001,9298276039463032750258),(1002,8191142586633432539271),(1004,7158151948349799022735),(1005,36574286124867380446691360),(1007,8523413693231168536710),(1008,1094503917571063974),(1009,1094503917638443174),(1011,968374537145409671),(1014,96217938935951),(1015,123155772055610),(1016,601708380518645410685210747014),(1017,8597209658031483486350),(1018,130307832799398),(1019,1013432525933666450),(1020,96218610016391),(1028,15638143161),(1029,74961924229792541808378024),(1030,614089292400864661346956189867),(1031,7896161342680993431751),(1032,6789212565475473670290),(1033,1116976276444995642),(1036,5192923322692562860233022061576336),(1039,15772459214),(1040,1094475325906346131),(1042,1117019716348870822),(1044,1062978719843729580),(1053,1026919682631073959),(1054,601709892007956818701038461062),(1056,824254950418882710),(1058,1094498966211584147),(1059,963857191876902935),(1061,123155906248737),(1063,9150625516330419536014),(1065,129207784300683),(1066,113811198918795),(1067,129206509232267),(1070,9335147005214604058805),(1072,1094498968627724434),(1073,11745411087),(1076,15237276345301798739990),(1078,5192861427203010460538147954090178),(1079,36573806509514315025088537),(1080,1099011914909270196),(1081,73450914551752541345202310),(1082,1153060608666968245),(1083,86871888314401),(1085,1441218405239021600),(1088,74962366992199753001443526),(1092,1116976276981882938),(1096,1687630),(1103,1117015867252219962),(1104,1612398076126617698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2371415,get4 s2371415 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2371415 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x108c021808d10e1 0x150c365803d015e 0xfd407a878f015a 0x3427d80270be6) (w 0x13441f98091046a 0x3541e983ec807b 0x204c33184cb095e 0x9c27d817f027e)) (q (w 0x195430685dd0d5e 0xfdc1f9803d108e 0x47401a8010807b 0x2c05b81ff00c2) (w 0x334022815d02c6 0x10e25586f90552 0x58c40c805b00c5 0x64c27d80270be6))) (q (q (w 0x11da022c00d007a 0x1074248831500a6 0x31c08c846f0fee 0x6cc12e878f008a) (w 0x13c4006803d0326 0x13ec01384ef093a 0x2c432183ca80a7 0x150c29581ff02be)) (q (w 0x13c402183f300a6 0x17cc006803d0326 0x13ec01384ef07ee 0x13ec013808a80a7) (w 0x16d40e387f48117 0x23627d802709e2 0x23421180f10f61 0x31c3fb83f307ea)))) (q (q (q (w 0x3401e81931032 0x13ec01384ef093a 0xa3c21887b0811b 0x127440c80c70fee) (w 0xfcc0458543011a 0x64c27884ef0086 0x13ec2f9800d007a 0x11aa046c3f7004e)) (q (w 0x57c0248061008e 0xebc122404780a2 0x14cc030815e8093 0x124091810b0006) (w 0x121439182af0072 0x2342388047052e 0x150c40c80c7093a 0x13bc02180530116))) (q (q (w 0x3401e819309e2 0xfdc01384fb0be6 0x24031403987e6 0x13ec01385f308e2) (w 0x2c40254047807a 0xc5418e809502be 0xe401a804708ee 0x10c24e808b0a86)) (q (w 0x9c2f984f109de 0x64c1fb83f309f6 0x27201cc00d007a 0x340c9805b069a) (w 0x42a021c03d006a 0x49405d825d0a52 0x1274066811d06f2 0xd402180630e46))))) (q (q (q (q (w 0x64c27d80270be6 0xfcc004800d007a 0x17cc2a1835507ee 0xa0c1f984fb004e) (w 0x191201cc00d0072 0xe426840438abe 0x190c25380448073 0xa0431680cb09de)) (q (w 0x9c1fb84fb036e 0x36006803d0326 0x36006813f0071 0x14e2013c46d0e6d) (w 0x13c2b24039801a 0xf63708333066e 0x11627a822d05c9 0x11e37e82230379))) (q (q (w 0x126002802b0fe1 0xe4a025c7491049 0x13e015835b075a 0x1342028c2db0371) (w 0x12fc39d40538056 0xb7c157405b888a 0x1bd401140618f3a 0x21c2da402380ea)) (q (w 0x21e37e81bc80c7 0x22e2f284cd0bdd 0x13b2046c6790a81 0x127c11484f508be) (w 0x174008842d0ec6 0x92c123878b0386 0x19bc286863d03d2 0x15a40a182150d96)))) (q (q (q (w 0x14342c284d10b6a 0x25635d80108123 0x15a4239866f093e 0x10b204ec2150d96) (w 0x76c02e8011008a 0x19bc12582470f16 0x15a423484730286 0x2442c282150d96)) (q (w 0x147428b40118a1a 0x17421e819d0b1e 0x1c543c581bf01ee 0x15a40a1850d0496) (w 0x1abc00883d50d62 0x27424780bf06c2 0x107c0a18469089a 0x85436584230d62))) (q (q (w 0x4628680910b0a 0x9b42ba80470dfd 0xcc443a819d0d5e 0x10b427a83fd0056) (w 0x1e2c12681db00ba 0xf5412582470e2a 0x50c337813f0a1a 0x1b2c22e84230ad2)) (q (w 0x21c2784047842a 0x10b427a80450662 0x1c543c581db00ba 0x50c286824b048e) (w 0x4422e80470ad2 0x854365866f0846 0x252008c50d0b0a 0x44233876308e6)))))) (q (q (q (q (q (w 0x85433786cb0ad2 0x134428680910b0a 0x10b43c5805c8023 0x1b2c42b85b4808b) (w 0x9c438d40118022 0x23406a80478caa 0x1a2c24984e704fe 0x2e405d80e7091e)) (q (w 0x4428688570b0a 0x1b5427a85690286 0x16d4268802b0d5e 0xff41fa805d033a) (w 0x100c02340878d96 0x124c12b827f011a 0x2ec073848f0d16 0xe7426885850f5e))) (q (q (w 0x11e0a186af00ba 0x1b6c02382fd0f31 0xac008850d010e 0x6742da86d509a2) (w 0x1b2c1fe83f500ba 0x1c3a484a4808f 0x1344090842310ba 0x1142b486cb08e6)) (q (w 0x11c2b481430a1a 0x14340238044810f 0x2112022c1430ad2 0x1d5417e85850f5e) (w 0x21c36d80450846 0x4428684d10d96 0x11600683bc8023 0x17e402284cd0141)))) (q (q (q (w 0x1b404b8149058a 0x16d2023c8770be2 0x138c2da408780f2 0x1f0c0e8884e8123) (w 0x74c0258248812b 0x2760f084468097 0x940ee842d03b1 0x18cc2aa84dc804b)) (q (w 0x21410340a18ae6 0xfec3de40ad8352 0xa60ca8028815f 0x4e2058c3a10971) (w 0x73c21640b5807e 0x1f8426840b7839a 0xf5c1ec85308173 0x32601584f6817f))) (q (q (w 0x1342065c435099d 0xd1426840cd8922 0x35603486dc81a3 0x38e35184cd0d19) (w 0x11a024c04909a1 0x114310404782f6 0x1b404b81490c1e 0x15a2023c047058a)) (q (w 0x108c3e8406d801a 0x14fc152855a812f 0x108c40f85c9044e 0xac439869d038e) (w 0x39e0f4838e8057 0x108c40f88810ba1 0x3d60e885b481e3 0x3de00683f30cfd))))) (q (q (q (q (w 0x41e38584a10e39 0x28a089c69f09a1 0x84426841198846 0x48e10984d0823b) (w 0x1342092c49f09a1 0x122c2684129891a 0x4b621184d08257 0x134209bc49d09a1)) (q (w 0xd6c268401f803e 0x5161af84d08273 0x13420a4c36109a1 0x854268414f890e) (w 0x54e38584d082a3 0x13420aac75909a1 0x19ac26841578d82 0x57e2bb84d082bb))) (q (q (w 0x13420b1c37109a1 0x14fc268417b8eaa 0x61e3c984d082fb 0x13420c5c36d09a1) (w 0x16b426841938572 0x65e3e984d0832b 0x13420ccc72f09a1 0x1ec426841a78ec2)) (q (w 0x6b642e84d08357 0x13420ddc76309a1 0x218426841bd8e96 0x7363cd84d08387) (w 0x13420e8c28909a1 0x20f426841d38462 0x7663d684d083af 0x13420edc71d09a1)))) (q (q (q (w 0x109c26841dd8dca 0x1a603484d083c3 0x13420f2c78f09a1 0x150c26841f58912) (w 0x6160c284d083ef 0x1342053c0a709a1 0x156426841fb8fc6 0x7ce0f984d083fb)) (q (w 0x1342051c0a309a1 0x18426841ff8b92 0x13e02784d080c3 0x1342101c82109a1) (w 0x324268421190e6 0x35606a84d08193 0x1342109c2d309a1 0xac2684097812e))) (q (q (w 0x3c607884d08057 0x1342083c10709a1 0x9440a141198232 0x1dd40e142158f2e) (w 0xe743464219842e 0xa8c229421f8d02 0x24e05e80928443 0xe4401e81390281)) (q (w 0x155c306403d87ea 0x17dc32a86570ca6 0x79c42a40bd8d5e 0x4e009805e8283) (w 0x6d40ea87d90dc5 0x2243ef405f8362 0x14b443d41e7909e 0x89e10485b48447))))))) (q (q (q (q (q (q (w 0x42c016c02d00c5 0x188a031c0110176 0xfe405d82950dda 0x4840318139071a) (w 0x2ec04180148217 0x18c079810b0b6a 0xce417e80148107 0xfe405d80f30106)) (q (w 0x560858063071a 0x4400a802d0209 0x6ba00ac6cb0176 0x19242da406389f6) (w 0x7c2079c0bb0107 0xadc1038141039e 0x82416e808907fa 0x3f405d82950112))) (q (q (w 0x2262da80150202 0x3ca07ec05508f5 0x67a079c01501fe 0x15400a80f30102) (w 0xb4084408181e6 0xb604480810176 0x20a040c2a906c5 0xb407580bb05fa)) (q (w 0x3f418040eb802a 0x5401680ef0102 0x16d2016c0eb0176 0x1cf40ca4081868e) (w 0x85c0da81d5104a 0x4b40d281ed02c6 0xb3c36582a9039a 0xe340178363054a)))) (q (q (q (w 0x541fe80bb052a 0xb4040802d0112 0x4841574015802a 0x20609085aa805b) (w 0x722044c1210b99 0x4841d440bb8242 0x3be090855a81d7 0x61a079c12102a5)) (q (w 0x4840b040fd8242 0x406090863481ff 0x1c3a082c1210a69 0x4841f241098242) (w 0x506090863a8217 0x7da0a9c12103b1 0x4840c241618242 0x1160908044830b))) (q (q (w 0x16520c3c1210dd9 0x48441d419f8242 0x7260908334835f 0x562003c121000d) (w 0x48401441598242 0x18609080608053 0x8a0eac12110d9 0x48408340238242)) (q (w 0xf6090803c820f 0x1fca009c1210025 0x14408841218242 0x8da028c307021e) (w 0x158a00ac75d002a 0xf5419d80bb01a6 0x199c26c864c8177 0xaf4431816a83b3))))) (q (q (q (q (w 0x3d607a80b883e3 0x32402d885305e1 0x4b43dc80b900a6 0x80419b405b81ea) (w 0x5f417f84df08ce 0xb9c15182a5032a 0x13f427d885308b2 0x2e40ab81df09ea)) (q (w 0x16c07a812d0f72 0xaa114c4f703ef 0x4b40d581c303ea 0xaac08c80f08057) (w 0x34015800b03e6 0x16c0fb822907ea 0x55c0ef812d0f72 0x3ca015c0f50172))) (q (q (w 0x11cc3a180fd054a 0x4b409580cd0196 0x44c05c815703be 0xa943a180fc80b7) (w 0x137c094411980da 0xe5c22784f70486 0x16c08c8363005a 0x4b4089830f00c2)) (q (w 0x1b401581570172 0x652007c00b001e 0x6ec22c805b8546 0x3c02a8057037a) (w 0x2e40ab81df025a 0x14e40cb400f8056 0x68c0f78151036e 0x77c0968459053a)))) (q (q (q (w 0xac0e780f502ae 0x1d0c007806d0172 0x5440d1411980da 0x13da095c2a102c6) (w 0x18401e817d09be 0x734187829305fe 0x4ac3a181190226 0x3d4015806d001e)) (q (w 0x3ca007c12d0172 0x8f4065815908e6 0xb402081130396 0xd8c0d5812d061e) (w 0xbfc0be800b0386 0xb415d82e1057e 0xa44096830f039a 0x1b427b402b801e))) (q (q (w 0xbf40cc403d89fa 0x209422c80310346 0xa4409684790366 0x44c0a281390083) (w 0xa94007830f039a 0x2e601e812d0056 0xe4c41282430355 0x11e402081b300a6)) (q (w 0xc3c03081cd0226 0x58c152800f0522 0x2e401e812d0056 0x8140d9880a8083) (w 0x54417f832f08f2 0x73408980410016 0x58c152800f061e 0xe401e812d0056)))))) (q (q (q (q (q (w 0xae2e5830a8017 0xa4415d82f70059 0xbc25e8810807b 0x66406680050062) (w 0x1d040be880f0596 0x3c09684fd0146 0xb240a481b0800b 0x3cc212880f032e)) (q (w 0x23c06882a3000a 0xa44096802b007a 0x5ec02a8039001e 0x4843d1402b8016) (w 0x48c40683890282 0x104c03184fd02a2 0xfd419782c70656 0x62c0b1815f011e))) (q (q (w 0x15401582a50552 0x3c148812d02f6 0xaa40ca402b8016 0x2c01584610072) (w 0x6d408e8766805f 0x72c10b4031825a 0x4b40fd803100ae 0x2740da88108063)) (q (w 0x4b401884d708b2 0x7440da880a8063 0x6944298031032e 0x203c1c682c90292) (w 0xc6418a800501e6 0x3c148812d005a 0x2c01584610072 0xe402d4005805e)))) (q (q (q (w 0xc6005802b08c2 0xfd40e482010b69 0x3c1488031000a 0xbc005802b08c2) (w 0x6d422884ac807b 0x1040c288248083 0xb0c01e817d088e 0x7e40178031000a)) (q (w 0x3c00580390056 0x4d40b44005825a 0x14c1ff400b80ce 0xae0a481a4801f) (w 0x862017c1b30621 0x5b40e2820903da 0x6d40298207040a 0x1e40c783170366))) (q (q (w 0x1572018c1b3006a 0xf60ec83d907ae 0x4b40fd86ef0251 0x8ec10581bf0d96) (w 0x10628780cf0472 0x1a5c01680610f89 0xf84015405780a6 0xae02986970726)) (q (w 0x1e8c0f188090235 0xc9c414810502ee 0x48c05982b1101a 0x3341cc805d1122) (w 0xa8c029814903ba 0xac110839b05e6 0xbdc06a830f00aa 0x15c002847102f6))))) (q (q (q (q (w 0xae365812d02aa 0xac0d282c901f9 0x5ec02a82f701aa 0x15c1518471061e) (w 0x4b4029869702aa 0x1012015c5690d96 0xe740a1405587a2 0x76a02bc3fb0d5e)) (q (w 0x17202dc107024a 0x1c202bc05707ee 0xb0c39d4061830e 0x1e60e7820280c7) (w 0xf2047c0f90055 0x12d420283db043a 0x1acc16a80cf0af2 0x1b342b685070a5e))) (q (q (w 0xf204ec0e10e8a 0x10141ed821d05b2 0x33c2bc84b5096e 0x15b4394852f0d66) (w 0x764145403d82ce 0x2ce0ec829a8147 0x140205cc1d90a61 0x76428440cb83b2)) (q (w 0x3460ec80dc819b 0x6e2054c1d90151 0x76400c40d583b2 0x1ae0ec806a8033) (w 0x14205fc1d9017d 0x534202405183b2 0x1acc2858579021e 0x35c09d81790a5e)))) (q (q (q (w 0x168a06ec183049e 0x59401b40f3828e 0xa61f98028806f 0x752039c3fb00e5) (w 0x14c0eb40f587ea 0x83406580b881f3 0x35205cc239092a 0x102416d801707b2)) (q (w 0x1474088810f080a 0x1ca401f85450a42 0x35c0c0871f0472 0x5c09a8050807f) (w 0x59c1a484050812 0x1484289851d0222 0x120200bc0d70302 0x2941b580c50a36))) (q (q (w 0x14610e8181021e 0xf6416c80b90151 0x101420481350036 0x1acc2c181670692) (w 0x874028851f0a46 0x151437884b70476 0x35c01f80170b62 0x183200bc3a70302)) (q (w 0xa74077401b8306 0x32c05f403f8522 0xc8c192801d05ae 0x2e0058131079e) (w 0x16d200ec1490125 0x6c32b4051810a 0x53c12582668037 0x172042c4f309f2)))))))) (q (q (q (q (q (q (q (w 0x1fb42da4093833a 0x1ae0e0806a814b 0x122054c8530b69 0x5c42c2404981d2) (w 0x6340298073015e 0x2be0c3806880e7 0x17b2051c0a30e59 0x43205cc053027e)) (q (w 0x3dc05c40bf8742 0x3141d080e2818b 0x22c09f80b9001a 0x2ca006c0b9001a) (w 0x44007408b860e 0x11cc0f581128167 0x6b410880f9035e 0x1612001c00300a6))) (q (q (w 0xf7402585b500f2 0x1b2c0968003014e 0x21bc358400387fa 0x224432780038006) (w 0x50c01d83fd09b2 0x64390403b8166 0x19c412b80028097 0xff40a1803b0cd2)) (q (w 0x16d2001c5690166 0x52c05a403b812a 0xaf438d816b04e2 0x2343ed85b306ca) (w 0xd4c0ed8493096a 0x23606c82570afa 0xe04c800300b9 0x14c36a827f0119)))) (q (q (q (w 0x4bc035408d801a 0x1d143bd85030266 0x18ac32a8403089a 0xa343cb86d504fe) (w 0x1340078321011a 0x14c35785c10286 0x15ea035c00d0006 0x30c16886b10082)) (q (w 0xff4448879701b6 0x342e0814300d6 0x1ae02980030d5e 0x16a42a388690471) (w 0x4b43ca408d8b66 0x1ae03586ca812b 0x17ac29784390a95 0x19cc1fe86170e8a))) (q (q (w 0xf4c04a86910566 0x83c058837f0562 0x1a0434984d9099a 0x1a5432380db04a6) (w 0x1abc026800d00d6 0x1740c480530006 0xe09f868b00da 0x360f881bf0475)) (q (w 0xd5a035c6b90d01 0x141c07080bd04de 0x50c00882150f2e 0x3c02986af006e) (w 0x362a3800c801f 0x102416a80210155 0x14741c087cd0476 0x2841ef81330686))))) (q (q (q (q (w 0x88c1ab854d0aa6 0x86128827b053e 0x160c3e683cd0a2d 0x38404e800d0ae6) (w 0x196433183c3113e 0x16d402686570c82 0x2cc26c80530d5e 0xb541b2808a812b)) (q (w 0xe043e684090a2e 0x8400685730b06 0x1954346821f04a2 0x1a0c34086450962) (w 0x1abc2da80950c56 0x2cc007814700a6 0x3636a8093027e 0x13d409281fd09dd))) (q (q (w 0xa8c165400f83a6 0x25c00780f10ba2 0x1b2c0db8053025a 0x8600683fd0b6a) (w 0x7fc04b81c70421 0xff401086cb00a6 0x84a010c5b5001a 0x1cca045c00301da)) (q (w 0x50c44886b1042a 0x107c0078568812b 0x841fe86af012a 0x34045805700a6) (w 0xbcc08f858e801f 0xacc20f84690e56 0x1ac407381e908e6 0x16d40a188910d96)))) (q (q (q (w 0x341fe80530d5e 0x54c02e80218042 0xc2da80ed1082 0xd5202bc00f001a) (w 0x1b2c0b087250062 0x79400185b50042 0x3c02b8053001a 0x1b409f856900ba)) (q (w 0x38401586ae8007 0x1142e1400d81a6 0x860688504801f 0xae1cd8015113d) (w 0x1b2c2da812d09c5 0x14e26c864f0063 0xc602986690061 0x59c396800b05a1))) (q (q (w 0x104297857b0ace 0xf0c32b833d001a 0x196431286630c82 0x2e448803109b2) (w 0x14bc43d827102cd 0x94400680410a9e 0x2c32a868d0c8a 0x14365400b8062)) (q (w 0x52005c00b0063 0x44005401580c6 0xf42bd805480a7 0x195c015800d0082) (w 0x196433186410786 0x13400280530016 0x21ea015c6cb09b2 0x1040b3854f04e2)))))) (q (q (q (q (q (w 0x54357821f0806 0x14096800d0d02 0x1b2c34682510caa 0x2c029802b0c8a) (w 0x594018801a8017 0x212a006c4d90016 0x2c0b2800d0062 0x3600184f68017)) (q (w 0x561bc8225042d 0xe6c27580270825 0x14442a484b70926 0xa1c2a78551019e) (w 0x6e001844d09f6 0x1d4013c0b7040d 0x50c09e83550b6a 0x64c2c2402b8006))) (q (q (w 0x2bc03b8061076e 0x57436580690202 0x21ea018c0030ad2 0x15ec2aa80cf04aa) (w 0x189432c872d0b06 0x31c0ad8012807b 0x19440cf80610b26 0x1640038035007a)) (q (w 0x5740c880310c5a 0xf0c00b85dd06aa 0x1b2c093802b0c82 0x196432780f30ad2) (w 0xdc32a83d10c4a 0x1e001800b0286 0x18cc00887cd0c81 0x145c01985790ca2)))) (q (q (q (w 0x100400386af113e 0xf4c00586b10286 0x170a003c65507a2 0x15a427d864f0052) (w 0x1c01c86568027 0xa0c04240078ad2 0x96412e862908e6 0x92408e868b040e)) (q (w 0x2dc08187e70e62 0x13ec035813d0336 0x4403485b509ee 0x50c01b85690d96) (w 0xc26c800b0d62 0x68445083968053 0x33425b85870736 0x34c06f8589019e))) (q (q (w 0x21ec2e9854d0a9e 0x11340148043042a 0x1ac40a1809f009a 0x18ac13882730016) (w 0x174a014c00309b2 0xae02184b1042a 0x1ac10f819b0095 0x178415984f709f6)) (q (w 0xa4357802b0022 0x136413982710c56 0x5942b486b1000e 0x1e001804d0016) (w 0x170a014c4fb00b9 0x16d405b820700ea 0x13da015c003085a 0x1994331802b0052))))) (q (q (q (q (w 0x494279402b8006 0x8c3fc84710a32 0xc017806f0b26 0x144428e80a28047) (w 0x15442a983a3074a 0xcf4226887b0c3e 0x1a40248022805f 0x1abc44f809c8047)) (q (w 0xbc13a80230067 0x30c2ee85b506aa 0x195433286590802 0xac320809f0d96) (w 0x8e328865d0cc6 0xb41aa834f0825 0x13bc238813701d6 0x1a400d82750da6))) (q (q (w 0x204a00dc0030d96 0xacc31885c3008a 0xa400d86af01c2 0x193c32880230cae) (w 0x190432e86650cc6 0x37400b40238056 0x189432c85dd1112 0x1c40d440178cc6)) (q (w 0x4e41ac81090176 0xc41f8877902aa 0xc04484010d96 0x61c363802c8063) (w 0xd6400a402d8006 0xb409c813703c2 0x1afc03e80890062 0xd542da80030d96)))) (q (q (q (w 0x100400b8033002b 0x195433186590c9e 0x5bc0bc40178c82 0x189432c85dd0276) (w 0x193c00985f7001e 0x5c32b844d0c82 0xac1e186630046 0x199402680070cba)) (q (w 0x86c37b400f8016 0x3842978357019e 0x3c35787450a0e 0xac32083c3089a) (w 0x196431286630cba 0x3e003804d0016 0x1943df839b0229 0xc01340138006))) (q (q (w 0xa4216833d0026 0x50c2b485b50192 0x4e00180111122 0x87c0cd80190c61) (w 0xacc27b84fb0052 0x4444880130d5e 0x136431586b10ad2 0x9dc3ad40118006)) (q (w 0x12dc43d84b306ce 0x1acc067854d089a 0x18ac0a181690a5e 0x1ca2009c4d90d06) (w 0xbc13782770042 0x5e26c86830c56 0x1abc05f82b30d99 0xa4022801b0d16))))))) (q (q (q (q (q (w 0x19c1aa801700ba 0x50c04f85691122 0x85400984d90cd2 0x2c35880110f2e) (w 0x4e0268007001e 0x1754381808d096d 0x13643348569002a 0x50c22682150f2e)) (q (w 0x5e2ef8356802b 0xd741d9808101e9 0x5402e8029009e 0x34c33486b10ad2) (w 0x1e5c10a80170baa 0x5c258801109b2 0x443cb82150026 0x134005800f09b2))) (q (q (w 0x136c2b44007800e 0x5940494007800e 0x24085400f800e 0x15a401483550d16) (w 0x594023800f0006 0x1e003818302fe 0x1922007c297007d 0x198a008c4c30e4a)) (q (w 0x5ca009c5dd0e6a 0xc3ea40158006 0x66001853c802f 0x1c9a00dc0030279) (w 0xc01240218006 0x8e0d487828007 0x16d2012c07f0b69 0x5c2da402781fe)))) (q (q (q (w 0xa60ba85b4802f 0x16d2015c0fb0b69 0x2b42da40218042 0xbe0f385b4805b) (w 0x16d2018c7250b69 0x442da403380f2 0x1e00386d48023 0x1fbc44486cf0025)) (q (w 0x4e32b80730056 0xbd40c680030135 0x101429287ef0676 0x194c34785b10a3a) (w 0x195c2e180130d5e 0x1ec32e8663089a 0x5c0084003800e 0x1c00181770b72))) (q (q (w 0x20c00e80288007 0x1e1c01387b7003e 0x34c00a401388b6 0x17f42a3818d0472) (w 0x9e413783550b66 0x944226861f0d1e 0x1abc358839d09b2 0xc400184d90026)) (q (w 0xe02e800700f6 0x5dc00880170131 0xe0a180070006 0x8400c80e5044d) (w 0x1cc42ee85c3010e 0xd52008c65d0856 0x1a2c3e380138042 0x136444886b110de))))) (q (q (q (w 0xc400482510022 0xe02e80070006 0x4a008c0a5044d 0x26400b801101ca) (w 0x1c018800302ee 0xe42b481430012 0xbd2001c13f0ad2 0x30402f400980a2)) (q (w 0xeac0d7805b034e 0x4b401d8117005e 0x23c05480228023 0x2c36a803b0022) (w 0x8d400181e5025a 0x3400284fe8017 0x1b2c09f80030016 0x600080068007))) (q (q (w 0x4006813f09fd 0xe00187968003 0x400d84e50011 0x941c340058006) (w 0xcc24b8091005a 0x14001800f0002 0x15a2000c05d027e 0x10072)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h93 h95 h109 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2371415 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,Z2435,Z3954⟩,⟨Z341,Z1545,(R u61 Z2919 61),(R Z4124 u109 109)⟩,⟨Z557,(R Z1903 u109 109),Z3317,Z557⟩,⟨Z784,(R (R Z2195 u47 47) u59 59),Z3763,Z784⟩⟩,⟨⟨(R u1 Z104 1),(R u82 Z1316 82),Z2513,Z3980⟩,⟨(R u1 Z408 1),(R u98 Z1732 98),Z3001,Z4161⟩,⟨Z615,Z1958,Z3434,Z615⟩,⟨(R u18 (R u1 Z840 1) 18),Z2233,Z3832,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1375,(R (R Z2620 u55 55) u59 59),(R Z4034 u93 93)⟩,⟨(R u65 Z452 65),Z1781,Z3117,(R u65 Z452 65)⟩,⟨(R (R Z668 u93 93) u109 109),(R u56 Z2028 56),Z3572,(R (R Z668 u93 93) u109 109)⟩,⟨Z937,Z2266,(R (R Z3900 u8 8) u23 23),Z937⟩⟩,⟨⟨(R Z296 u66 66),Z1430,Z2736,(R Z4062 u93 93)⟩,⟨Z531,(R u98 Z1828 98),Z3215,Z531⟩,⟨Z722,Z2106,Z3647,Z722⟩,⟨(R u82 Z1011 82),Z2354,Z3928,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1181 u95 95) u119 119),(R (R Z2460 u47 47) u64 64),Z3960⟩,⟨Z346,(R u34 (R u1 Z1663 1) 34),Z2958,(R Z4128 u109 109)⟩,⟨Z562,(R u34 Z1922 34),Z3325,Z562⟩,⟨(R u32 Z796 32),Z2207,Z3784,(R u32 Z796 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3992⟩,⟨(R u1 Z423 1),(R u98 Z1739 98),Z3013,(R u1 Z423 1)⟩,⟨Z621,(R (R Z1984 u47 47) u55 55),Z3449,Z621⟩,⟨(R u82 (R u65 Z866 65) 82),Z2250,Z3858,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z4045⟩,⟨Z488,Z1792,(R Z3122 u123 123),Z488⟩,⟨Z677,Z2044,Z3602,Z677⟩,⟨Z951,Z2275,(R Z3909 u8 8),Z951⟩⟩,⟨⟨Z318,(R Z1443 u96 96),(R (R Z2750 u119 119) u125 125),(R Z4084 u109 109)⟩,⟨Z542,(R u98 Z1838 98),Z3223,Z542⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z2135 34),Z3686,(R (R Z748 u31 31) u47 47)⟩,⟨Z1053,Z2370,Z3934,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1265,Z2473,Z3969⟩,⟨Z384,(R u98 (R u65 Z1689 65) 98),(R (R Z2964 u123 123) u125 125),Z4135⟩,⟨Z590,(R u98 Z1938 98),Z3335,Z590⟩,⟨Z814,(R Z2217 u123 123),Z3792,Z814⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z4007⟩,⟨(R u65 Z437 65),Z1746,(R (R Z3092 u59 59) u64 64),(R u65 Z437 65)⟩,⟨Z631,Z1999,Z3465,Z631⟩,⟨(R u82 Z903 82),Z2255,Z3863,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1401 32),Z2682,(R Z4053 u93 93)⟩,⟨(R Z510 u66 66),Z1798,(R u63 (R u61 Z3136 61) 63),(R Z510 u66 66)⟩,⟨Z701,(R Z2060 u120 120),Z3617,Z701⟩,⟨Z962,(R u61 Z2286 61),(R Z3915 u8 8),Z962⟩⟩,⟨⟨Z330,(R u61 Z1457 61),Z2787,(R Z4104 u109 109)⟩,⟨Z546,Z1850,(R Z3227 u125 125),Z546⟩,⟨(R Z774 u95 95),(R u98 Z2151 98),Z3722,(R Z774 u95 95)⟩,⟨(R Z1071 u93 93),(R Z2377 u109 109),Z3940,(R Z1071 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1286 u93 93),Z2485,Z3974⟩,⟨(R Z403 u88 88),(R u34 Z1723 34),Z2992,Z4148⟩,⟨Z607,(R u98 Z1948 98),Z3385,Z607⟩,⟨(R Z827 u96 96),(R Z2222 u123 123),Z3826,(R Z827 u96 96)⟩⟩,⟨⟨Z187,(R (R Z1364 u31 31) u59 59),Z2604,(R (R Z4024 u23 23) u109 109)⟩,⟨(R u65 Z446 65),Z1777,(R Z3097 u64 64),(R u65 Z446 65)⟩,⟨Z643,(R Z2010 u119 119),Z3496,Z643⟩,⟨(R u82 Z912 82),Z2259,(R Z3895 u8 8),(R u82 Z912 82)⟩⟩,⟨⟨Z287,Z1423,(R Z2699 u120 120),(R Z4057 u93 93)⟩,⟨Z519,(R u34 Z1811 34),(R u63 (R u61 Z3140 61) 63),Z519⟩,⟨Z717,Z2089,Z3632,Z717⟩,⟨Z967,Z2331,Z3921,Z967⟩⟩,⟨⟨Z334,(R u32 Z1503 32),(R Z2805 u120 120),Z4115⟩,⟨Z551,Z1882,(R u127 Z3291 127),Z551⟩,⟨Z778,Z2166,Z3758,Z778⟩,⟨(R u82 Z1109 82),(R u127 Z2425 127),Z3948,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2456 u47 47) u64 64),Z3956⟩,⟨Z342,Z1546,Z2946,(R Z4125 u109 109)⟩,⟨Z558,Z1905,Z3318,Z558⟩,⟨(R u32 Z787 32),(R (R Z2196 u47 47) u59 59),Z3764,(R u32 Z787 32)⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1319 82),Z2525,(R Z3982 u23 23)⟩,⟨(R u1 Z411 1),(R u98 Z1735 98),Z3003,Z4167⟩,⟨Z616,(R (R Z1979 u47 47) u55 55),Z3437,Z616⟩,⟨(R u82 (R u65 Z859 65) 82),Z2235,Z3848,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1381,Z2630,Z4039⟩,⟨Z455,Z1789,(R Z3118 u123 123),Z455⟩,⟨(R (R Z669 u93 93) u109 109),Z2039,Z3575,(R (R Z669 u93 93) u109 109)⟩,⟨Z948,Z2267,(R (R Z3902 u8 8) u93 93),Z948⟩⟩,⟨⟨(R Z298 u66 66),Z1436,Z2745,(R Z4063 u93 93)⟩,⟨Z533,(R u98 Z1829 98),Z3216,Z533⟩,⟨Z723,(R Z2112 u109 109),Z3670,Z723⟩,⟨(R u82 Z1012 82),Z2367,Z3929,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2462,Z3964⟩,⟨Z348,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4130 u109 109)⟩,⟨Z564,(R u98 Z1932 98),Z3327,Z564⟩,⟨Z804,Z2209,Z3787,Z804⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),(R Z3997 u109 109)⟩,⟨(R u1 Z424 1),(R u98 Z1740 98),Z3015,(R u1 Z424 1)⟩,⟨Z622,Z1985,Z3458,Z622⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2252,Z3860,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1393 u95 95) u123 123),Z2647,Z4048⟩,⟨Z497,Z1794,(R u63 (R u61 Z3126 61) 63),Z497⟩,⟨Z681,Z2046,Z3613,Z681⟩,⟨Z952,(R u61 Z2282 61),(R Z3911 u8 8),Z952⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z1445 u96 96),(R (R Z2752 u119 119) u125 125),Z4090⟩,⟨Z543,(R u98 Z1839 98),(R Z3224 u125 125),Z543⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z2137 34),Z3706,(R (R Z749 u31 31) u47 47)⟩,⟨Z1059,Z2371,Z3935,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1271,Z2482,Z3970⟩,⟨(R Z400 u88 88),(R u98 (R u65 Z1692 65) 98),Z2965,Z4136⟩,⟨Z594,(R u98 Z1942 98),Z3337,Z594⟩,⟨Z816,(R Z2219 u123 123),Z3813,Z816⟩⟩,⟨⟨Z172,(R u82 Z1334 82),(R u98 (R u82 Z2586 82) 98),Z4008⟩,⟨(R u65 Z440 65),Z1763,(R (R Z3093 u59 59) u64 64),(R u65 Z440 65)⟩,⟨Z632,(R Z2005 u119 119),Z3467,Z632⟩,⟨(R u82 Z906 82),Z2256,Z3864,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1404,Z2693,(R Z4054 u93 93)⟩,⟨Z512,Z1799,(R u63 (R u61 Z3137 61) 63),Z512⟩,⟨Z705,Z2064,Z3618,Z705⟩,⟨Z963,(R u61 Z2295 61),(R Z3916 u8 8),Z963⟩⟩,⟨⟨Z331,(R u61 Z1466 61),Z2788,Z4105⟩,⟨Z547,Z1852,(R Z3228 u125 125),Z547⟩,⟨(R Z775 u95 95),(R u98 Z2154 98),Z3724,(R Z775 u95 95)⟩,⟨(R Z1074 u93 93),(R u127 Z2414 127),(R Z3943 u23 23),(R Z1074 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1293 18),Z2486,Z3975⟩,⟨(R Z404 u88 88),(R u34 (R Z1729 u2 2) 34),Z2995,Z4153⟩,⟨Z612,(R u98 Z1949 98),Z3418,Z612⟩,⟨(R Z829 u96 96),Z2223,Z3828,(R Z829 u96 96)⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1366 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),(R Z4025 u23 23)⟩,⟨(R u65 Z447 65),Z1778,Z3111,(R u65 Z447 65)⟩,⟨Z645,Z2011,Z3559,Z645⟩,⟨(R u82 Z914 82),Z2261,(R Z3896 u8 8),(R u82 Z914 82)⟩⟩,⟨⟨Z288,Z1424,Z2700,(R Z4058 u93 93)⟩,⟨Z522,(R u34 Z1812 34),Z3177,Z522⟩,⟨Z719,Z2093,Z3635,Z719⟩,⟨(R u82 Z998 82),Z2332,Z3923,(R u82 Z998 82)⟩⟩,⟨⟨Z335,(R u32 Z1504 32),(R u56 (R u24 Z2878 24) 56),Z4118⟩,⟨Z554,Z1888,(R u127 Z3293 127),Z554⟩,⟨(R u32 Z780 32),Z2170,Z3760,(R u32 Z780 32)⟩,⟨(R u82 Z1119 82),(R u127 Z2427 127),Z3949,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2458 u47 47) u64 64),Z3958⟩,⟨Z343,(R (R Z1547 u93 93) u96 96),Z2947,(R Z4126 u109 109)⟩,⟨Z559,(R u34 Z1911 34),Z3321,Z559⟩,⟨(R u32 Z789 32),Z2197,Z3765,(R u32 Z789 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1322 82),Z2537,(R Z3985 u93 93)⟩,⟨(R u1 Z414 1),(R u98 Z1736 98),Z3004,(R u1 Z414 1)⟩,⟨Z617,(R (R Z1982 u47 47) u55 55),Z3439,Z617⟩,⟨(R u82 (R u65 Z862 65) 82),Z2240,Z3849,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z4040 u109 109)⟩,⟨(R Z484 u2 2),Z1790,(R Z3119 u123 123),(R Z484 u2 2)⟩,⟨(R (R Z670 u93 93) u109 109),Z2041,Z3578,(R (R Z670 u93 93) u109 109)⟩,⟨Z949,Z2269,(R Z3905 u8 8),Z949⟩⟩,⟨⟨Z300,Z1440,(R (R Z2747 u119 119) u125 125),(R Z4064 u93 93)⟩,⟨Z539,(R u98 Z1836 98),Z3217,Z539⟩,⟨Z724,(R u34 Z2122 34),Z3680,Z724⟩,⟨(R Z1021 u88 88),Z2368,(R Z3930 u109 109),(R Z1021 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1251,Z2463,(R Z3965 u93 93)⟩,⟨Z350,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4131 u109 109)⟩,⟨Z565,(R u98 Z1936 98),Z3328,Z565⟩,⟨Z805,Z2211,Z3789,Z805⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),(R Z3998 u109 109)⟩,⟨(R u1 Z426 1),(R u98 Z1742 98),Z3017,(R u1 Z426 1)⟩,⟨Z628,Z1988,Z3460,Z628⟩,⟨(R u82 Z901 82),Z2253,Z3861,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1394,(R u56 Z2652 56),(R Z4051 u93 93)⟩,⟨Z498,Z1795,(R u63 (R u61 Z3127 61) 63),Z498⟩,⟨Z690,Z2052,Z3614,Z690⟩,⟨Z960,Z2283,(R Z3912 u8 8),Z960⟩⟩,⟨⟨Z328,(R Z1446 u96 96),Z2753,Z4093⟩,⟨Z544,(R u98 Z1840 98),(R Z3225 u125 125),Z544⟩,⟨(R Z771 u95 95),(R u98 Z2145 98),Z3716,(R Z771 u95 95)⟩,⟨Z1065,Z2374,Z3938,Z1065⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1277,Z2483,(R Z3971 u109 109)⟩,⟨Z401,(R u98 (R u65 Z1694 65) 98),Z2968,Z4139⟩,⟨Z603,(R u98 Z1943 98),Z3339,Z603⟩,⟨Z818,(R Z2220 u123 123),Z3817,Z818⟩⟩,⟨⟨Z184,Z1341,(R u98 (R u82 Z2587 82) 98),(R (R Z4018 u23 23) u93 93)⟩,⟨(R u65 Z441 65),Z1765,(R (R Z3094 u59 59) u64 64),(R u65 Z441 65)⟩,⟨Z633,(R Z2008 u119 119),Z3488,Z633⟩,⟨(R u82 Z907 82),Z2257,Z3866,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1407 32),(R Z2695 u120 120),(R (R Z4055 u93 93) u109 109)⟩,⟨Z513,(R u34 Z1800 34),(R u63 (R u61 Z3138 61) 63),Z513⟩,⟨Z713,Z2065,Z3619,Z713⟩,⟨Z964,Z2329,Z3918,Z964⟩⟩,⟨⟨Z332,Z1500,Z2799,Z4112⟩,⟨Z548,Z1877,(R u127 Z3251 127),Z548⟩,⟨(R Z776 u95 95),(R u98 Z2157 98),Z3745,(R Z776 u95 95)⟩,⟨(R u82 Z1107 82),(R u127 Z2416 127),Z3944,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1297 18),Z2487,Z3976⟩,⟨(R Z405 u88 88),(R u98 Z1730 98),Z2997,Z4156⟩,⟨Z613,(R u98 Z1950 98),Z3427,Z613⟩,⟨(R u18 (R u1 Z833 1) 18),Z2229,Z3829,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1369,(R (R Z2616 u55 55) u59 59),(R Z4029 u23 23)⟩,⟨(R u65 Z449 65),Z1779,Z3112,(R u65 Z449 65)⟩,⟨Z646,(R u56 Z2019 56),Z3560,Z646⟩,⟨(R u82 (R Z916 u66 66) 82),Z2262,(R Z3897 u8 8),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z289,Z1428,Z2732,(R Z4059 u93 93)⟩,⟨Z524,(R u98 Z1826 98),Z3196,Z524⟩,⟨Z720,Z2094,Z3639,Z720⟩,⟨(R u82 Z999 82),Z2333,(R Z3924 u93 93),(R u82 Z999 82)⟩⟩,⟨⟨Z336,(R u32 Z1512 32),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4122⟩,⟨Z555,Z1894,(R u127 Z3296 127),Z555⟩,⟨Z781,(R (R Z2191 u47 47) u59 59),Z3761,Z781⟩,⟨(R u82 Z1120 82),(R u127 Z2428 127),(R Z3951 u109 109),(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2459 u47 47) u64 64),Z3959⟩,⟨Z345,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2948,(R Z4127 u109 109)⟩,⟨Z560,(R u34 Z1916 34),Z3324,Z560⟩,⟨(R u32 Z793 32),Z2201,Z3774,(R u32 Z793 32)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),(R Z3986 u93 93)⟩,⟨(R u1 Z421 1),(R u98 Z1737 98),Z3010,(R u1 Z421 1)⟩,⟨Z618,(R (R Z1983 u47 47) u55 55),Z3445,Z618⟩,⟨(R u82 (R u65 Z864 65) 82),Z2242,Z3854,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4041⟩,⟨Z486,Z1791,(R Z3120 u123 123),Z486⟩,⟨Z671,Z2042,Z3579,Z671⟩,⟨Z950,Z2271,(R (R Z3908 u8 8) u109 109),Z950⟩⟩,⟨⟨Z315,(R Z1442 u96 96),(R (R Z2748 u119 119) u125 125),(R Z4083 u109 109)⟩,⟨Z541,(R u98 Z1837 98),Z3220,Z541⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z2131 34),Z3683,(R (R Z747 u31 31) u47 47)⟩,⟨Z1052,Z2369,Z3931,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1260,Z2465,Z3968⟩,⟨Z351,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4132 u109 109)⟩,⟨Z588,(R u98 Z1937 98),Z3333,Z588⟩,⟨Z808,Z2214,Z3791,Z808⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1331 82),(R u98 (R u82 Z2577 82) 98),Z4005⟩,⟨(R u65 Z434 65),(R u98 (R Z1745 u66 66) 98),Z3071,(R u65 Z434 65)⟩,⟨Z630,Z1997,Z3463,Z630⟩,⟨(R u82 Z902 82),Z2254,Z3862,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1400 32),Z2681,(R Z4052 u93 93)⟩,⟨(R Z509 u66 66),Z1796,(R u63 (R u61 Z3128 61) 63),(R Z509 u66 66)⟩,⟨Z694,Z2055,Z3616,Z694⟩,⟨Z961,Z2285,(R Z3913 u8 8),Z961⟩⟩,⟨⟨Z329,(R u61 Z1454 61),(R Z2778 u22 22),Z4094⟩,⟨Z545,(R u98 Z1841 98),(R Z3226 u125 125),Z545⟩,⟨(R Z773 u95 95),(R u98 Z2148 98),Z3719,(R Z773 u95 95)⟩,⟨(R Z1070 u93 93),Z2375,Z3939,(R Z1070 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1282 u93 93),Z2484,Z3972⟩,⟨(R Z402 u88 88),(R u98 (R u65 Z1695 65) 98),Z2990,Z4143⟩,⟨Z605,(R u98 Z1944 98),Z3341,Z605⟩,⟨Z821,(R Z2221 u123 123),Z3823,Z821⟩⟩,⟨⟨Z185,(R (R Z1363 u31 31) u59 59),Z2594,(R Z4021 u23 23)⟩,⟨(R u65 Z443 65),Z1769,(R (R Z3096 u59 59) u64 64),(R u65 Z443 65)⟩,⟨Z634,(R Z2009 u119 119),Z3493,Z634⟩,⟨(R u82 Z910 82),Z2258,Z3881,(R u82 Z910 82)⟩⟩,⟨⟨Z276,(R u32 Z1413 32),(R Z2696 u120 120),(R Z4056 u93 93)⟩,⟨Z518,(R u34 Z1801 34),(R u63 (R u61 Z3139 61) 63),Z518⟩,⟨Z715,Z2068,Z3620,Z715⟩,⟨Z966,Z2330,Z3919,Z966⟩⟩,⟨⟨Z333,(R u32 Z1501 32),(R Z2802 u120 120),(R Z4114 u109 109)⟩,⟨Z550,Z1881,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z550⟩,⟨Z777,(R u98 Z2160 98),Z3756,Z777⟩,⟨(R u82 Z1108 82),(R u127 Z2418 127),(R Z3945 u93 93),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1306 18),Z2488,Z3979⟩,⟨Z406,(R u98 Z1731 98),Z2998,Z4160⟩,⟨Z614,Z1955,Z3432,Z614⟩,⟨(R u18 (R u1 Z838 1) 18),Z2230,Z3831,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1370,(R (R Z2619 u55 55) u59 59),(R Z4032 u23 23)⟩,⟨(R u65 Z450 65),Z1780,Z3114,(R u65 Z450 65)⟩,⟨(R (R Z667 u93 93) u109 109),(R u56 Z2025 56),Z3561,(R (R Z667 u93 93) u109 109)⟩,⟨Z917,Z2265,(R Z3899 u8 8),Z917⟩⟩,⟨⟨Z293,Z1429,Z2733,(R Z4060 u93 93)⟩,⟨Z529,(R u98 Z1827 98),Z3214,Z529⟩,⟨Z721,Z2100,Z3641,Z721⟩,⟨(R u82 Z1000 82),Z2343,Z3927,(R u82 Z1000 82)⟩⟩,⟨⟨Z340,(R Z1525 u22 22),Z2912,Z4123⟩,⟨Z556,(R Z1900 u109 109),(R (R Z3316 u96 96) u120 120),Z556⟩,⟨(R u32 Z783 32),(R (R Z2193 u47 47) u59 59),Z3762,(R u32 Z783 32)⟩,⟨(R u82 Z1121 82),(R Z2430 u109 109),Z3952,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
