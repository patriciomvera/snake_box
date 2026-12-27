import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136354072559706) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417126) (lf 118211594469526) (lf 3408183)) (node (lf 113811198697611) (lf 11437512781245968597014) (lf 13208400238713586335782) (lf 3252619)) (node (lf 101165338624136) (lf 1532079) (lf 132507057856689) (lf 14362574876)) (node (lf 1482921) (lf 44535523139599) (lf 8389615675) (lf 15033876534))) (node (node (node (lf 13355835527) (lf 138554169589866) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 120960977617050) (lf 3547567)) (node (lf 1204243) (lf 66524816023607) (lf 108807751488355205353373736) (lf 3506559)) (node (lf 120407194820755) (lf 1745101) (lf 134156727894226) (lf 10603749406)) (node (lf 127005875298439) (lf 62127843434573) (lf 139104597410012) (lf 133053390143546))) (node (node (lf 10403045515) (lf 92487031319405306755432466) (lf 139103322218701) (lf 3490139)) (node (lf 117108257235091) (lf 67623924949035) (lf 129758144512170) (lf 131951059927056)) (node (lf 990895282651873420) (lf 1663051) (lf 136905641320629) (lf 1335360)) (node (lf 1400875) (lf 1080987069898670224) (lf 8658034753) (lf 1753155))) (node (node (lf 25839664226311) (lf 12685058227) (lf 1843408) (lf 3441003)) (node (lf 118208171532435) (lf 68723839311931) (lf 139104127639725) (lf 15033630744)) (node (lf 4362330137) (lf 1053962173263995018) (lf 7986798647) (lf 113261375242286)) (node (lf 8633913990596238000266) (lf 981902380739747986) (lf 3408159) (lf 136353267253326)))) (node (node (node (node (lf 1204363) (lf 15705309290) (lf 1204363) (lf 1204363)) (lf 11879702699) (lf 118211594469526) (lf 3359035)) (node (lf 7600842271574581174410) (lf 12416639143) (lf 128108608413863) (lf 3187075)) (node (lf 50031738724379) (lf 1433759) (lf 132506990543024) (lf 126454307012636)) (node (lf 30239724216359) (lf 12322848423588720590862) (lf 8255266907) (lf 133053121708086))) (node (node (node (lf 84122371432583) (lf 136355683172466) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849705) (lf 68725718605853) (lf 3342663)) (node (lf 5570453523) (lf 66524816023593) (lf 136905372803241) (lf 86871082516496)) (node (lf 120409073868939) (lf 56630151012359) (lf 1099011914909499570) (lf 15033679902)) (node (lf 3825606697) (lf 132505178595533) (lf 1139544861982818492) (lf 13825065024))) (node (node (lf 13624369291) (lf 133602810945683) (lf 139103053652125) (lf 3162467)) (node (lf 954862087250813074) (lf 11585104749883086422042) (lf 1941613) (lf 85772107743256)) (node (lf 2080595991) (lf 129206509478091) (lf 139104933028053) (lf 1753251)) (node (lf 58827831894059) (lf 12470404363979179180050) (lf 3260675) (lf 15704342595))) (node (node (lf 43432789794823) (lf 12416622741) (lf 106994141352965631956762658) (lf 3342701)) (node (lf 118209782145159) (lf 68723839311901) (lf 132507057627309) (lf 131951596797976)) (node (lf 4362313745) (lf 14027432139) (lf 113643749955258445950943288) (lf 126455514972206)) (node (lf 11879686315) (lf 5973385299) (lf 3227941) (lf 1753189)))) (node (node (node (node (lf 1105927) (lf 16913268860) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 104576584825608357357961290) (lf 3506491)) (node (lf 97316510998665) (lf 100617327796375) (lf 127008761233574) (lf 3416479)) (node (lf 87421711769747) (lf 4362575921) (lf 111830139851395719213367378) (lf 136349911810076)) (node (lf 56628540203047) (lf 114912858267791) (lf 68727329366077) (lf 12482797626))) (node (node (lf 1138699) (lf 797232803100295312) (lf 123709890977949) (lf 3457359)) (node (lf 10403111059) (lf 136901614297257) (lf 1925227) (lf 102264245534736)) (node (lf 8043618172539944263818) (lf 127007486173319) (lf 66528306159701) (lf 131951999451166)) (node (lf 12416524455) (lf 132505178595473) (lf 1007735) (lf 827456))) (node (node (lf 95117487743115) (lf 6863008549520194945170) (lf 9298167940976811278492) (lf 3408231)) (node (lf 10256524826167014998022) (lf 12550824107) (lf 68726792478765) (lf 95667712540696)) (node (lf 10671579287) (lf 129206375243915) (lf 1117027414004367540) (lf 15436374118)) (node (lf 129204227498123) (lf 133605361361107) (lf 3416479) (lf 14362984526))) (node (node (lf 96216999387275) (lf 16443154581) (lf 133056343859362) (lf 3457393)) (node (lf 3825410071) (lf 103916399599773) (lf 1135037413930401964) (lf 86871887822876)) (node (lf 811043) (lf 14832771277) (lf 16712106216) (lf 136351119769646)) (node (lf 11879686285) (lf 16443416787) (lf 3408175) (lf 16242098290)))) (node (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 62126769446959) (lf 121510733439179) (lf 3375425)) (node (lf 7674638247921714299016) (lf 35737953558581) (lf 66527500754985) (lf 3383707)) (node (lf 120407060603027) (lf 614467) (lf 134706483716307) (lf 95668115193886)) (node (lf 127005875314855) (lf 114363102478478) (lf 114852675792889672121417788) (lf 15033909306))) (node (node (lf 9597722763) (lf 63225878454323) (lf 121510733389981) (lf 3211609)) (node (lf 14161240211) (lf 833265998702641304) (lf 13355992207350703931434) (lf 119856431841296)) (node (lf 121506572230805) (lf 126458200121478) (lf 68727597867061) (lf 11678277678)) (node (lf 15637815465) (lf 132506252353681) (lf 8658067577) (lf 16241279040))) (node (node (lf 112710479126669) (lf 4094074931) (lf 6375989279) (lf 3539303)) (node (lf 118208171548823) (lf 1548349) (lf 139104396091627) (lf 10201096216)) (node (lf 2080612377) (lf 129207314768011) (lf 8121147495) (lf 100067235512366)) (node (lf 129205167022219) (lf 120410953375891) (lf 3547567) (lf 126457662455886))) (node (node (lf 113810124972175) (lf 65424767508519) (lf 893029) (lf 3424627)) (node (lf 828746454143238280) (lf 139100905906333) (lf 13577380161132188991536) (lf 102265050841116)) (node (lf 1859747) (lf 14832738445) (lf 136905574121656) (lf 12214362166)) (node (lf 15906218125) (lf 16443416725) (lf 3522863) (lf 126458467762266))))) (node (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (lf 1360113478899417102) (lf 14430126230) (lf 3424567)) (node (lf 113810124955783) (lf 11437512780695877238806) (lf 13208400238713586106406) (lf 3375481)) (node (lf 1269787) (lf 1532063) (lf 132506789224625) (lf 119857237147676)) (node (lf 1482925) (lf 52232104501263) (lf 8255332459) (lf 126456051843126))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 97318524526737) (lf 120960977551514) (lf 3195205)) (node (lf 1812127763) (lf 31339772715033) (lf 136905372803303) (lf 3539327)) (node (lf 120407194820747) (lf 1736908) (lf 134156727894194) (lf 113260301500446)) (node (lf 6715398561535624495238) (lf 62127843434569) (lf 139104597409980) (lf 136351925076026))) (node (node (lf 11476787339) (lf 133602945179827) (lf 123709890863261) (lf 3539291)) (node (lf 99516339658901) (lf 11585104750433446281258) (lf 129758144315562) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 58829979639883) (lf 139104664576213) (lf 13825064995)) (node (lf 32438747504683) (lf 1080987069898653840) (lf 8657969217) (lf 14630469699))) (node (node (lf 25840603766799) (lf 12148170901) (lf 1859683) (lf 3457387)) (node (lf 118209782145171) (lf 68723570860085) (lf 130307900154029) (lf 10201374744)) (node (lf 4362330129) (lf 1679437) (lf 2039929) (lf 14362722350)) (node (lf 1417261) (lf 1089990970819895442) (lf 3490079) (lf 138552290541646)))) (node (node (node (node (lf 1335435) (lf 16107962480) (lf 1335435) (lf 1335435)) (lf 11745452199) (lf 1549287205720621080) (lf 3391803)) (node (lf 7600842271574581174406) (lf 12416639127) (lf 127558852821190) (lf 3219847)) (node (lf 50031738740763) (lf 102266796621982) (lf 132506722107568) (lf 128653330300956)) (node (lf 56628003282983) (lf 12322848423038629232654) (lf 8255266875) (lf 136351656640566))) (node (node (node (lf 92919001391241) (lf 138554706460786) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849681) (lf 123709890978005) (lf 3244363)) (node (lf 10134659219) (lf 66524816023577) (lf 131957033582760) (lf 10939924496)) (node (lf 6862900449933387776138) (lf 12027628456416746422278) (lf 133605831098546) (lf 10604027934)) (node (lf 7046832169) (lf 114912858316945) (lf 1056891) (lf 1753152))) (node (node (lf 13624500363) (lf 133603213631667) (lf 9298167940976811344076) (lf 3309923)) (node (lf 954862087519248530) (lf 12685107379) (lf 68727060930667) (lf 86871619387416)) (node (lf 2080595983) (lf 113813212455051) (lf 139104933028021) (lf 14631067738)) (node (lf 129204361732267) (lf 120410953392339) (lf 3293443) (lf 16107044931))) (node (node (lf 43433863536647) (lf 16443187381) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 6715326495144419672198) (lf 95507501207548606221221916) (lf 1135039063399416012) (lf 133051108442136)) (node (lf 4362280977) (lf 14832738507) (lf 113643749955258445950812216) (lf 128654538260526)) (node (lf 12684992683) (lf 7852433491) (lf 3309861) (lf 15436791910)))) (node (node (node (node (lf 1543626759) (lf 128658296356966) (lf 1543626759) (lf 1543626759)) (lf 35737416622125) (lf 104576584825608357357961242) (lf 3522875)) (node (lf 114910844559497) (lf 12282290327) (lf 1908841) (lf 3473789)) (node (lf 87421711769739) (lf 4362543153) (lf 111830139851395719213367346) (lf 138548935098396)) (node (lf 56628003266567) (lf 113813078204559) (lf 114852675792889672658419804) (lf 113262180548666))) (node (node (lf 1812062219) (lf 1080961229026328744) (lf 139103053766869) (lf 3490127)) (node (lf 12013723795) (lf 136901614297241) (lf 13355992207901063921738) (lf 9664200720)) (node (lf 8043618172539877081226) (lf 127008023044231) (lf 66528306159669) (lf 133051511095326)) (node (lf 15637749927) (lf 132506252353741) (lf 1007711) (lf 15435874368))) (node (node (lf 112709673787531) (lf 8929043885775664726162) (lf 9298154428528259072156) (lf 3424615)) (node (lf 87421443301523) (lf 12550824091) (lf 68727060930637) (lf 100065759117336)) (node (lf 10671579279) (lf 129207314800843) (lf 1135041812513849524) (lf 15704809578)) (node (lf 102816082649227) (lf 120410819158163) (lf 3449251) (lf 119860592590926))) (node (node (lf 113809185431691) (lf 1499191) (lf 133056612294818) (lf 3482023)) (node (lf 84122774184073) (lf 139100906021037) (lf 1135039063399170220) (lf 10469269532)) (node (lf 1368227) (lf 15906513101) (lf 136905574121656) (lf 138550143057966)) (node (lf 15906250925) (lf 14295916693) (lf 3440943) (lf 16644751480)))) (node (node (node (node (lf 13355786375) (lf 131957099724906) (lf 13355786375) (lf 13355786375)) (lf 62125695688721) (lf 121510733439131) (lf 3408193)) (node (lf 936845489248256140) (lf 31339772813337) (lf 57731273269289) (lf 3408255)) (node (lf 102814874558603) (lf 680003) (lf 134706483716275) (lf 100066161770526)) (node (lf 127004935774343) (lf 114363102445710) (lf 139104664527069) (lf 126456320278586))) (node (node (lf 10403029131) (lf 32439284424723) (lf 139103053766813) (lf 3342681)) (node (lf 14161436819) (lf 1116994424628740264) (lf 130307900334283) (lf 15033565200)) (node (lf 846763051944411276) (lf 5973286983) (lf 112434676557187076642734132) (lf 12215148598)) (node (lf 12416524425) (lf 1080987069898670284) (lf 8658067569) (lf 16643981376))) (node (node (lf 918828892453707914) (lf 7852171315) (lf 15101296848) (lf 3309929)) (node (lf 100615582834823) (lf 35738222026805) (lf 132507057873101) (lf 113259898847256)) (node (lf 2080612369) (lf 1053962173398221003) (lf 8121147447) (lf 102266258800686)) (node (lf 6862972516324592599178) (lf 133605092909203) (lf 3383707) (lf 128656685744206))) (node (node (lf 113811198713999) (lf 65424633258023) (lf 958565) (lf 3473779)) (node (lf 84122707067016) (lf 851282596235411612) (lf 13577380161132188794928) (lf 10469507100)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 8389615731) (lf 113261912113206)) (node (lf 1433647) (lf 1098999269653364884) (lf 3162419) (lf 128657491050586))))) (node (node (node (node (node (lf 1204359) (lf 1835109) (lf 1204359) (lf 1204359)) (lf 1360113478899384334) (lf 118211594469526) (lf 3473719)) (node (lf 6420178585566483398790) (lf 12416639155) (lf 13208400238163494748198) (lf 3449251)) (node (lf 32437673631771) (lf 1499311) (lf 132506990739664) (lf 15033663516)) (node (lf 98967590600866) (lf 12322848423588720623686) (lf 8255332443) (lf 128655075131446))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 132503030849709) (lf 120410617757850) (lf 3293509)) (node (lf 3422740499) (lf 66524279136281) (lf 132506789404841) (lf 83572547584016)) (node (lf 120409073901723) (lf 1630279) (lf 134156727763122) (lf 14362591262)) (node (lf 8486322021408760414342) (lf 62127843434513) (lf 139104597278908) (lf 138550948364346))) (node (node (lf 13624270987) (lf 102816485367955) (lf 139103322218653) (lf 3318163)) (node (lf 117108525703317) (lf 11585104750433446281242) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 990895282651824268) (lf 99740291179273090748661770) (lf 139104664576181) (lf 13825761358)) (node (lf 58827831877675) (lf 1728595) (lf 3162371) (lf 1835075))) (node (node (lf 43432789811215) (lf 16443154611) (lf 63229100089443) (lf 3506539)) (node (lf 118208171532423) (lf 68723570860061) (lf 139104396091597) (lf 126454038577176)) (node (lf 1946361873) (lf 7315497035) (lf 66527500640313) (lf 119858445107246)) (node (lf 4094009387) (lf 1089990970954113170) (lf 3522847) (lf 14631485530)))) (node (node (node (node (lf 1335443) (lf 16242180210) (lf 1335443) (lf 1335443)) (lf 11745419407) (lf 1794139) (lf 3440955)) (node (lf 7600842271574514024582) (lf 12282388647) (lf 127558852821158) (lf 3375485)) (node (lf 50031738707987) (lf 35738222010417) (lf 1990771) (lf 131951865233436)) (node (lf 56628540153895) (lf 114912858300615) (lf 8255135803) (lf 138550679928886))) (node (node (node (lf 92368641532038) (lf 138555109113976) (lf 92368641532038) (lf 92368641532038)) (lf 132503030833297) (lf 123709890977997) (lf 3359055)) (node (lf 10403094675) (lf 136901614297269) (lf 136355080093864) (lf 95667175669776)) (node (lf 8043492070650799079562) (lf 127008023109831) (lf 2007157) (lf 126454441230366)) (node (lf 7046897705) (lf 132506252353743) (lf 1056887) (lf 14630469696))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 8265136760400524181660) (lf 3342691)) (node (lf 1237015) (lf 12685107371) (lf 62129722712141) (lf 10200834072)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 136905641074869) (lf 1835043)) (node (lf 102815948431499) (lf 133605092925651) (lf 3326211) (lf 16643981379))) (node (node (lf 43433863667727) (lf 12685058197) (lf 133606435250403) (lf 3375473)) (node (lf 7896026202252887867526) (lf 103916399665309) (lf 1135039063399415980) (lf 136349643374616)) (node (lf 319523) (lf 15906480331) (lf 113643749955258445145505848) (lf 131953073193006)) (node (lf 15906218155) (lf 7852466261) (lf 3326245) (lf 15705227370)))) (node (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 104576584825608357357895706) (lf 3326269)) (node (lf 792713258540826760) (lf 828762948696850582) (lf 66528037642343) (lf 3539325)) (node (lf 120407194837147) (lf 11806492703664571351088) (lf 111830139851395719213236274) (lf 10603487262)) (node (lf 56628540137479) (lf 114363102478534) (lf 114852675792889672658419772) (lf 14362820666))) (node (node (lf 2885804043) (lf 1466419) (lf 121510733455517) (lf 3539279)) (node (lf 14161207443) (lf 136901614280857) (lf 13355992207901063921706) (lf 9664225296)) (node (lf 86322065875085) (lf 117661570228358) (lf 68727329415221) (lf 136350046027806)) (node (lf 12416589993) (lf 123709085556881) (lf 974943) (lf 15704342592))) (node (node (lf 112710479093899) (lf 8929061900174174208146) (lf 6376087631) (lf 3457383)) (node (lf 118207768879251) (lf 12550758555) (lf 68727060930605) (lf 102264782405656)) (node (lf 10671546511) (lf 120410416439435) (lf 1135043461982617780) (lf 16241680498)) (node (lf 129205167055019) (lf 133604958691475) (lf 3482023) (lf 15034073166))) (node (node (lf 87420906365063) (lf 31339772796967) (lf 827491) (lf 3359091)) (node (lf 101715094462613) (lf 139100906021021) (lf 1974385) (lf 95667980976156)) (node (lf 1400995) (lf 14027432077) (lf 16712106168) (lf 102266795671606)) (node (lf 12684992653) (lf 16443482325) (lf 3457327) (lf 16913186940)))) (node (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 120960977617098) (lf 3473729)) (node (lf 936845489248256136) (lf 35737953558569) (lf 66528037642313) (lf 3441023)) (node (lf 120407060603019) (lf 811075) (lf 134706483585203) (lf 102265185058846)) (node (lf 127005875364007) (lf 113813011087502) (lf 139104664395965) (lf 128655343566906))) (node (node (lf 11476770955) (lf 63225878470707) (lf 139103322218709) (lf 3359067)) (node (lf 7748434236364146507923) (lf 1531963) (lf 130307900137643) (lf 126453501706256)) (node (lf 990878240020267148) (lf 7047028807) (lf 139104933028083) (lf 12483584058)) (node (lf 15637881001) (lf 1008921229322190992) (lf 8658067521) (lf 16912449600))) (node (node (lf 918828892453732493) (lf 4094107701) (lf 1843420) (lf 3359083)) (node (lf 118207768879239) (lf 35738222026797) (lf 132507057873069) (lf 14362542104)) (node (lf 4362330141) (lf 981897982156300426) (lf 7986896999) (lf 11677466670)) (node (lf 8633913991695816810658) (lf 133605361344659) (lf 3277079) (lf 131955220676686))) (node (node (lf 96217938911371) (lf 11437512781245968695334) (lf 1892455) (lf 3539315)) (node (lf 101165338640532) (lf 1135011022429913260) (lf 13577380161131920359472) (lf 10469531676)) (node (lf 1417379) (lf 8707854109071898132620) (lf 8389615723) (lf 14362787894)) (node (lf 26941189349415) (lf 118211661586583) (lf 3309875) (lf 131956025983066))))) (node (node (node (node (node (lf 1335431) (lf 15436873830) (lf 1335431) (lf 1335431)) (lf 1360112928808026126) (lf 14430027926) (lf 3522871)) (node (lf 7600842263877932630150) (lf 101717107957911) (lf 128108608643271) (lf 3539321)) (node (lf 50029859676187) (lf 1499295) (lf 132506990739632) (lf 10469810204)) (node (lf 1368103) (lf 12322848423588720623630) (lf 8255332411) (lf 131953610063926))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 1810525) (lf 3342661)) (node (lf 3422773267) (lf 66524816023605) (lf 136904835915945) (lf 85771570872336)) (node (lf 120409073868947) (lf 56630151028807) (lf 1099011914909499570) (lf 119857371365406)) (node (lf 7046766631) (lf 123709085573325) (lf 139104060407996) (lf 548928))) (node (node (lf 11476885643) (lf 133603213615283) (lf 139103053717661) (lf 3514795)) (node (lf 810733705035423890) (lf 11585104750433446215706) (lf 129207784521898) (lf 138548129792016)) (node (lf 1302559) (lf 120410416455883) (lf 134706483601589) (lf 1753123)) (node (lf 32438747488267) (lf 63228026200147) (lf 3187075) (lf 15435874371))) (node (node (lf 43433863553039) (lf 12685090997) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 118209782210711) (lf 68723839311925) (lf 139104396091565) (lf 128653061865496)) (node (lf 4362313753) (lf 6241787981) (lf 113643749955258445950943320) (lf 15033810990)) (node (lf 4094042157) (lf 1744981) (lf 3178789) (lf 1835222)))) (node (node (node (node (lf 89070240874630) (lf 16644833400) (lf 89070240874630) (lf 89070240874630)) (lf 792729753094504590) (lf 51133398278171) (lf 3473723)) (node (lf 79724190736521) (lf 12282388631) (lf 127558852591782) (lf 3391869)) (node (lf 50031738707979) (lf 4362575929) (lf 64329148424243) (lf 133051376877596)) (node (lf 30239724199943) (lf 114912858300559) (lf 2072701) (lf 12482773050))) (node (node (lf 92369178402950) (lf 132503030800529) (lf 139103322218715) (lf 3408207)) (node (lf 14161191059) (lf 101717107875993) (lf 136355549880488) (lf 100065222246416)) (node (lf 8043618172539944263826) (lf 118211393151111) (lf 68727597867123) (lf 128653464518686)) (node (lf 11879653543) (lf 123709085573265) (lf 1056863) (lf 1835072))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 9298167940976811344028) (lf 3359079)) (node (lf 30238650343447) (lf 103916399648923) (lf 62129722712109) (lf 10939990040)) (node (lf 87421577519247) (lf 120410282221707) (lf 1135043461982863540) (lf 1835171)) (node (lf 129205167038635) (lf 118211795902611) (lf 3350935) (lf 16912449603))) (node (node (lf 87420906365067) (lf 16443220149) (lf 128658297348258) (lf 3408241)) (node (lf 1253401) (lf 139100906021045) (lf 1080994218401956012) (lf 138548666662936)) (node (lf 417827) (lf 13758980237) (lf 136905641238713) (lf 133052584837166)) (node (lf 12685025453) (lf 14832804051) (lf 3359023) (lf 16107880560)))) (node (node (node (node (lf 10134560903) (lf 136354877866086) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 104576584825607806998102042) (lf 3350935)) (node (lf 936828446616682632) (lf 1515577) (lf 62129454243881) (lf 3359103)) (node (lf 102814874558611) (lf 581699) (lf 111830139851395168316571698) (lf 10940039198)) (node (lf 127005338443943) (lf 936862535504150670) (lf 114852675792889672658288700) (lf 119859250413626))) (node (node (lf 5033385995) (lf 32439284441139) (lf 139103053766861) (lf 3162451)) (node (lf 12013756563) (lf 136901614182553) (lf 13355992207901063725098) (lf 14362476560)) (node (lf 103914386186389) (lf 126457663250566) (lf 68727597867093) (lf 138549069316126)) (node (lf 11879653513) (lf 132505178579089) (lf 1720445434587955294) (lf 16107044928))) (node (node (lf 95118293082253) (lf 1482805) (lf 6376087583) (lf 3506535)) (node (lf 87421443301511) (lf 846779546229620890) (lf 110016824881924623227781164) (lf 10201071640)) (node (lf 87421510402190) (lf 129206509461643) (lf 8121147507) (lf 16644333688)) (node (lf 129204361715851) (lf 133605361377491) (lf 3514795) (lf 13825253454))) (node (node (lf 113809185431687) (lf 65424767508531) (lf 860261) (lf 3391859)) (node (lf 101715094462601) (lf 139100905971869) (lf 13577380161132188991568) (lf 100066027552796)) (node (lf 1466531) (lf 15906611405) (lf 16712007864) (lf 12214337590)) (node (lf 15906349229) (lf 14832803989) (lf 3506479) (lf 15034171482)))) (node (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 990912328639266970) (lf 3522881)) (node (lf 936845489248239752) (lf 35737953558553) (lf 66528037642281) (lf 3473791)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 133605898215603) (lf 10603724830)) (node (lf 127005338427527) (lf 1712209) (lf 139104127525053) (lf 131953878499386))) (node (node (lf 13624254603) (lf 92487031301390908245950482) (lf 123709890928797) (lf 3391835)) (node (lf 86321931657363) (lf 33539064422427) (lf 129758144512202) (lf 128652524994576)) (node (lf 990895282651873428) (lf 5973352521) (lf 136905641320661) (lf 524323)) (node (lf 15637749897) (lf 1080978823360118928) (lf 8658034801) (lf 13825065027))) (node (node (lf 1171471) (lf 12416622771) (lf 15101296848) (lf 3391851)) (node (lf 118209782161559) (lf 35738222026781) (lf 139104127639757) (lf 119856968712216)) (node (lf 2080579601) (lf 1053955576194228362) (lf 7986896951) (lf 11677491246)) (node (lf 8633859947400709554314) (lf 1089990970954121427) (lf 3359007) (lf 133054732320846))) (node (node (lf 113810124955787) (lf 11437512781245968695318) (lf 13208400238713586335814) (lf 3309941)) (node (lf 101165338640520) (lf 1532087) (lf 132507057856721) (lf 113260167282716)) (node (lf 1417385) (lf 1695823) (lf 8389615707) (lf 119858981978166)) (node (lf 25841409253391) (lf 14430126278) (lf 3359031) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20be10d82210eb9 0x20bc35682190d65 0xc5c18e847e8d5b 0x5b40b88480905f) (w 0x20ce19283fe9063 0x13f241ac55908fd 0x1a6432748378d5a 0x177e34c85de9073)) (q (w 0x194c41dc6850be5 0x15840c884850402 0x20f640b878b0ee2 0x20fe4038495101d) (w 0x187a420c6990c31 0x11b4245461f8bb2 0x211634c85ee9087 0x211e24a85590acd))) (q (q (w 0x21262ed86970b6d 0x182234bc6990d2d 0x175432a46098d32 0x20f2426c4851097) (w 0x20f641287710432 0x1a5e2db86970d05 0x17ba423c559108e 0xd4c20e45ef9082)) (q (w 0x213e0d984ae9083 0x19b2428c01d0735 0xeac19148538d32 0x215e1a5832290ab) (w 0x8022f2c5d90bc9 0x146425f48598322 0x1a8635085b690b7 0x1e5a42ec0dd080d)))) (q (q (q (w 0x1df242fc5890b16 0x1e0a430c7f30ab6 0x205a431c5590ab6 0x218e431878b0ac2) (w 0x1ca241bc495106d 0x80a432c7f708ae 0x58c35d48678392 0x5dc127800e90d3)) (q (w 0x17ee34485fa90d7 0x8fe0bd823f0bce 0xc52436c2a104f9 0x9ac2aa486f85c2) (w 0x8042f7886e90e3 0x214c32748738432 0xc8a43bc4f710eb 0x97c12848798752))) (q (q (w 0x7ac0f685a290f7 0x21fe26c850490fb 0x3a440c3ad08c1 0x19cc31848838e92) (w 0x18ce32386328c63 0x174c30145f78bee 0x1a3c348861a8ba7 0x221e34c863c910b)) (q (w 0x22263cb857f0f49 0x182a308c5d70c21 0x1844320488b8d22 0x22362de88108c23) (w 0x1a323a5c74b001d 0x1d04007488f910e 0x1d3e3a7800e8e83 0x189a39ec73d001d))))) (q (q (q (q (w 0x22462f6831f0b9e 0x1106220843d0645 0xcb41ca489388ba 0x225e2168322912b) (w 0x108a34ec69d0b6d 0x1f9244cc437068e 0x10bc22e489b88aa 0x227e2ea85f4913b)) (q (w 0x1f52450c61d040a 0xa02451c74f00fe 0x2409748a5852e 0xe9c191412f8262) (w 0x1c92453c7a90263 0x17fa454c7d108b2 0x8d416245ff8d32 0x1cee39d800e9157))) (q (q (w 0x17d4456c6730d3d 0x22be10285f58b6e 0x1fca2fcc5d90bf1 0x22c63d5877d0542) (w 0x1a3a459c4370645 0x175c2f148b58d22 0x1ebc150880e8baf 0x15ec2cb45e38f02)) (q (w 0x1d263a48184916f 0x22e638d855b0e69 0x173e0bd85cf0bd9 0x100a2f6c53d0ae9) (w 0x1fc3a048bb87b2 0x75426148bd8f52 0x1ddc2ad87ba83ab 0x1e042ad880e917f)))) (q (q (q (w 0x230e05b800e9183 0x1302462c53d0a45 0x18fc20948c788da 0x1a4431f45d18ba2) (w 0x16f42dc87ba8c7f 0xc8c1d9845a9193 0x15d42a484411197 0x233e29e8570919b)) (q (w 0x23462df85c30f75 0x203a469c5b9101d 0x180a46ac7af0b82 0x11404246039076) (w 0x1fea41dc39b072a 0x217e42f879d0b1a 0x1f9639284570fc9 0x123a46bc3550839))) (q (q (w 0xb7c38948d9833a 0xba43b948db85c2 0x115c40048dd8dea 0x125424148df8e6a) (w 0x1cd422c87e091c3 0x239643a84fc91c7 0x2b41fb81390195 0x1d163a2800e8273)) (q (w 0x239e39984650e5d 0x23a640684651011 0x100a475c4e90a09 0x175433848ed879e) (w 0x124261847291df 0x204421487f691e3 0x7dc26148f38e0a 0xc841e148f583d6)))))) (q (q (q (q (q (w 0x23de34c865c8787 0xb1a47cc3310735 0x19e247dc2e50392 0x10c04a48fd8d0a) (w 0x214c32e48ff807a 0x19d634c86748cbb 0x142c283837309e1 0x5fc0c182ba9203)) (q (w 0x24160da82309207 0x1fda483c8f70d19 0x1712484c7d508aa 0x5ec00085e70d12) (w 0x24360ad86ba9217 0x1942487c6910ced 0x233bc6770d22 0x19ba2e2c5c70b8a))) (q (q (w 0x14b42ca45c7916a 0x244e090874e9223 0x182e30586910be1 0x245614f82a10dd9) (w 0x245e3d181c90ee1 0x184a48cc1250841 0x64424245d98bb2 0x11c60bc84708c27)) (q (w 0x1a3248dc2e10f51 0x1754302491d8c12 0x11c02484c6923f 0x248e1a9839c9243) (w 0x24960218045098d 0x18b2493c4d90981 0x175430e462d90a6 0x1f5422c87288bab)))) (q (q (q (w 0x24a6432835310a7 0x16822eac5d50ce1 0x8f428b492b89b2 0x24be21988b2925b) (w 0x5643824931883a 0x18dc34485e69267 0x57c35d463782f6 0x19cc33149358e52)) (q (w 0x168249bc60f0cc7 0x195249cc5a704de 0x8f4162491f923e 0x12dc49b82c69277) (w 0x197e348865e926f 0x1a14330493d8c02 0x144425986798cf2 0x25062ec82c2927f))) (q (q (w 0x24241bf80831145 0x25160c8827c9287 0x225a4a3c3f50b4d 0x252622e88978856) (w 0x10924a5c3ad08b5 0x85c360494d86a6 0x7ec10c894f8eda 0x253e356894e92a3)) (q (w 0x1eea4a9c4cb0b31 0xf5c21242a5854a 0x255e26584fa92ab 0xe72329c6850ca5) (w 0x10b42114685865a 0x256e020839892b3 0x100a216c42d0839 0xb9437d495d81c6))))) (q (q (q (q (w 0x1ea404188bc92bf 0x25861f7845c917b 0x141428481b90959 0x259620187aa92c7) (w 0xa044b3c6030401 0x25ae1b4845e92d3 0xfbc191496d86d6 0x15dc135855292df)) (q (w 0x2e420149718ae2 0xc8c1f7896492e7 0x1ebc230845d06e2 0x25d644b87ae92cb) (w 0x25d64ba845d0f5d 0xae24bbc52d0ae1 0x11843d7497984be 0x15d40de84aa92f7))) (q (q (w 0x25841ff497d8ae2 0x1ebc22a897b114e 0x120a4bfc9750f5a 0x16d42d784fd10ea) (w 0x260e1fa845c9303 0x12543dd89858ae2 0x1ab40c889810926 0xcb43d983090eba)) (q (w 0xeb43db897f064a 0x25ec1cf88a7075e 0x1ebc38f80e70eee 0x1eb422a84570f52) (w 0x229e3d5896512ea 0x1662367c6cf001d 0x242a2edc5db0d1a 0x12024b2c2370476)))) (q (q (q (w 0x239624a819111ca 0x23924bac26f0aa9 0x100a472c5b50b5e 0x115436f497b92c2) (w 0xdc422e497f8db6 0x226c3e8498788c2 0x2246448817a9137 0x6442da89670505)) (q (w 0x1d9c40587810432 0x113c190845092cf 0x2626024839c889f 0x100a4c5c07f02ae) (w 0xfd4290498d87ae 0x26461e88421131f 0x10824c9c3530729 0x6f42ba49958862))) (q (q (w 0xdac21049978ae2 0x18fc34d4999884a 0x16824cdc5b70822 0x1241af499d83ee) (w 0x13c21afc421083a 0x176c31e499f86ee 0xff41fd45db8822 0x15f426584b28c7b)) (q (w 0x268e00d802e9343 0x128c28549a58376 0x26a61d98322934f 0x16241a181070829) (w 0x14140f9899e9357 0x1244ad499f8a16 0x26b60dd802c92b7 0x14fc0c284dd095d))))))) (q (q (q (q (q (q (w 0x13643b949af8a8e 0x26ce26e81849363 0x15d44cb897d04be 0x16e44d8876c936b) (w 0x13c02649b18b7e 0x26e6252848c936f 0x50c37a49bb8332 0x164c2ca842905b2)) (q (w 0x26fe34d85b6937b 0x16dc34786910d35 0xc7a4e0c5930d37 0x1a342ca46278c4e) (w 0x13cc0cd89b89387 0x9c246419b830a 0x66c0bf89af0916 0x11b429085470a86))) (q (q (w 0xa3c20149b98642 0x11743b349c58a4a 0x19524e4c3f5138f 0x125441a85b7115a) (w 0x27244e248ad8eda 0x265c4d9897c938b 0x272e43d85749367 0x2cc4e582471365)) (q (w 0x26ce29f85250806 0x13dc4e6c39f08b5 0x20d432786990cda 0x12540f684c708c6) (w 0x1d9c4a5876d09e6 0x150c1fa83ff064a 0x193e3b483210992 0x1dca34cc8850b31)))) (q (q (q (w 0x1a7c2db857f1126 0x125441a86550ce6 0x1da43ac85610eda 0x195638c84571102) (w 0x1db424a88771069 0x1fc1cc839f075a 0x2cc192800f0caa 0x118c3b3840307fe)) (q (w 0x1dc432785210a4a 0x132439c89c51366 0x15c2327c7650ed2 0x193c3b1465589fe) (w 0x13dc43a847e8c9f 0x21de0ec886a90eb 0xb24442c5d90d45 0xffc3b142c98b6e))) (q (q (w 0x1662327c64f066e 0x26ce17282c5123a 0x193c20e842b0ecd 0x2cc1ab800e8c9f) (w 0x27161ff8403066e 0x1d8a4dec57f1379 0x12ec39c852b138a 0x1884303464f8c9e)) (q (w 0x16dc13f86a30c0f 0xffc01284028c43 0xe640108394804b 0x193c0128762939f) (w 0x274600e839c8c9f 0x9424e9c2e50589 0x21dc27981851376 0xa0a4eac46d03da))))) (q (q (q (q (w 0x68a4ebc7590ab6 0x11b44d7848d0522 0xa3c0c389d68523 0x5fc27984a5091a) (w 0x1a3c34886010522 0x131c01f8049137a 0x334059800f13aa 0x26e419084c90806)) (q (w 0xfe42a3852d0e72 0x1dc4295823507ea 0x14842a187730a7e 0xa0a148c64f08da) (w 0xa443b1468f8c0e 0x12446142918eca 0xfd41488991083a 0x11b44dc85210a56))) (q (q (w 0x26d2148c7390c9e 0x14fc290852508da 0x1ce414889b10ee2 0x9419b83fe8523) (w 0x1a4634f85b68c9f 0x273c19c46738ce6 0x193c3b1469f872a 0x264615885769187)) (q (w 0xddc1b9845f0ecd 0x1d8a148c2910646 0x26c619189af879a 0x116a338c6730ce1) (w 0xc8c339c37706e6 0x1d9c3b183cd136b 0x125441a42918522 0x12340d885769373)))) (q (q (q (w 0xa1429141b1894e 0x129c0cc848c937b 0x1504121852293ab 0x1234013833493af) (w 0x12424edc48b13b3 0x2776245884f909e 0x16824efc4a30ae1 0x4c423049e18a7a)) (q (w 0x27963b3864f13c7 0x1dcc3b3844113c1 0xa404b49e78b76 0x10b61a6842c93d3) (w 0x1d8a4f5c10b0829 0x189418f49e593ca 0x27b623185208c4b 0x148429582650aa9))) (q (q (w 0x15b634b856c93df 0x130c0ec828f1395 0x9405989c5001e 0x190234bc7390806) (w 0x1a5c3b146418c8e 0x279429f85250522 0x1a5e09484248c8f 0x272e3ad83030e31)) (q (w 0x11fa442c8850b6d 0x156445649f18926 0x27244f248ad8ed2 0x41c08489ca9393) (w 0x27ce06283fa9397 0x168c1d6813b08a1 0x98c13088ad07f6 0x1d6c12883990b1a)))))) (q (q (q (q (q (w 0x7640238043007a 0xc944e2800f0986 0x9432780b3051e 0x10343b1840307fe) (w 0x279419082910e72 0x118c29286470ee2 0x1172131c9c90a42 0x60c12844518856)) (q (w 0x2dc09581db060e 0x130c21282d1008e 0x1d6e4208353086a 0x230a456c4330b41) (w 0x1ce413187650eb6 0x272429289e50522 0x1b440b386f484c7 0x1d744e380d9087e))) (q (q (w 0x115c3b387190806 0x230c3ad87650ec6 0x1ce44e4852504c6 0xd72131c9e50522) (w 0x1ce626084bf0096 0x16823adc8850589 0x1d9c2a18885887a 0x1dc413185b90ee6)) (q (w 0x98e14889e50c8e 0x1482323c42b1081 0x25b419149c59306 0x98c23684bf138a) (w 0xcb41ff42638522 0x98e13187668523 0x1dc24e2c4a30a09 0x20da4e3c9e70b7e)))) (q (q (q (w 0x11ba41bc39f075e 0x5dc12a446f82f2 0x68e0b981a284ab 0x94a239c17908e5) (w 0x5d40ed425382ee 0x7760ba81dc83b7 0x77a0f0c17503c1 0x5cc0d241df82ea)) (q (w 0x9460bb8250834b 0x219243dc17710f5 0xc641a249439286 0x128623b84a0868b) (w 0x90223dc47b0a75 0x11e426b424182de 0xf2618d83c889af 0x11a2195c3170655))) (q (q (w 0x5c4233446982e2 0x11ae0b8846a88cf 0x8fa29dc0d511d9 0x160447d423f82de) (w 0x272621f845c91f7 0x23c2439c5c310e5 0x15fc2ed48f182f2 0x66e003819a8bb7)) (q (w 0x22e5c5cb0001 0x172400045cd8b9a 0x17262f3817a8003 0x5ea2f3c5e902f5) (w 0x188c18f417b8bd6 0x16de35185b6863f 0xc7a2f4c6890c91 0x1a042f3431f8d16))))) (q (q (q (q (w 0x633580008bcf 0x18922e5c6450b95 0x185c30a45eb8c8a 0x173630b85cc8c2b) (w 0x3a0b9c173001d 0x5d4007417982f2 0x5de0bb800e82eb 0x3a0bec17d001d)) (q (w 0x1d4400746178e2e 0x18963aa800e8c47 0x3a322c757001d 0x1aac00746498ea6) (w 0x1e0038184801f 0x612005c00b0309 0xc74234400d801a 0x119e18e8466830b))) (q (q (w 0x612234c31d08d5 0x11d4233418588ea 0x11a623a846888cf 0x21b2235c5bd10dd) (w 0x11c478466b8ab6 0x261c4d882628d03 0x1a26192839484c7 0x18ba345c1a104a1)) (q (w 0x12b428546a38c7e 0x258c27881f302fe 0x1aae08489d2895b 0x1482143c28710f5) (w 0xc8c4c1826308de 0x165418685688e2f 0x23bc45a868309f2 0x1d4634889bf1092)))) (q (q (q (w 0x1c5e19189af0e2d 0x1d4e005800702ed 0x142238bc9870e2d 0xcfc448475586ee) (w 0x21b642486188eaf 0x17f2437c67109f5 0x271c3b645fd8b96 0x263a478c3730766)) (q (w 0xfc4295498387de 0x16e43b8498f8a46 0x26be2a1853f0ee6 0x1a8432089cb0829) (w 0xd824d8c3430b12 0xe6c1ca89d3808a 0x26c42ad875893cb 0x15c43b0828f0ee2))) (q (q (w 0xffc2018487065a 0x1d94213876b0ec6 0xa443b0476b8a4a 0x1dac4d8c4550ec6) (w 0xfd44c187650dea 0x1174215843f07de 0x1dae13187170646 0x141428581f309e1)) (q (w 0x16940fb84ee93cf 0xe7c23044ef910a 0x16644478414910b 0x27d617284290212) (w 0x4f24fbc53f13bd 0xf3414849f98072 0x27f631f89be93f7 0x1daa4f6c3c513d9)))))))) (q (q (q (q (q (q (q (w 0x2ec1f0476b930e 0x2806231852a93ff 0x1652501c04303bd 0xf1429245c78b8e) (w 0x281e0668156940b 0x280611a83c51401 0x267a504c91d058d 0x132c4374a0b8946)) (q (w 0x1db44fb877090df 0x10f43b985bb0b72 0x283e2e0875c941b 0x1db427784eb138d) (w 0xc8c50689af04c6 0x1dc24d7c7170ed6 0xc8c4d789f7141e 0x1dc24d7c7170ed6))) (q (q (w 0x1dcc3b685b91416 0x98c1bb8441138e 0x1dac4d788f10e2e 0x26bc478845e84c7) (w 0x230a131c2630ed6 0x165c34988ef106e 0x10fc213875d11ba 0x10ac3b2858507de)) (q (w 0x1dcc131876f0a5e 0x1da43b68323087a 0xfbc1d688c28e2f 0xc8c3b887170ed3) (w 0x1dae34d85968e2f 0x1daa38bc71708c1 0x1dcc213875d11ba 0x1dcc297875d8b0a)))) (q (q (q (w 0x10f421f87710aae 0x1dbc191842b0eca 0x26c43b2476b84c6 0xfbc38b876b106f) (w 0x174238bc3230856 0x18843ae89bf0a1e 0x272c14587590abe 0x109c3b18403019a)) (q (w 0x15d414b85850dea 0x10fc1fa83ef087a 0x1dbc191842b0eca 0x25f2131c71704c6) (w 0xfbc2158263106e 0x98e38b832307ea 0xc8c1fa89df0ed1 0x98e38b826308c2))) (q (q (w 0x8442cc84c90a11 0xc19c839a8ba3 0x1a7c1b086f5808a 0x1aac28784128e2f) (w 0xfc42d246ab8b2e 0x98e131845c8eb3 0x131c3aec1ed09e5 0x196e2f5865a8ed3)) (q (w 0x1dae26a84d31121 0x15d241bc5490b41 0x42435548918a5a 0x261c13146ab8852) (w 0x2376137855084c7 0x5140a080ad0191 0x168446e85a691e3 0xc941e283fe91bb))))) (q (q (q (q (w 0x266e1a1899a935f 0xc8a4d8c0d90805 0x169c4e3c4470892 0x150c1e689f29397) (w 0x19a62e7866893e7 0x127c27e81a90ad1 0x283e2658592941b 0x101c1ff80b507c5)) (q (w 0x284e06f84069423 0x27ba50ac3cd0805 0x11b425f4a1788da 0x150c1e685209433) (w 0x90c2a285229437 0x144405483c8943b 0xd3425f43c98a26 0xdbc04b4a1f89b6))) (q (q (w 0x288e27283229443 0x24aa512c325080d 0x137c1914a27925e 0x283e2978a0e9453) (w 0x77a515c11d12a9 0x1ce2516c1ed0096 0x28be2368a1906d6 0x2f2518c333080d)) (q (w 0xaa42354a33817e 0x87c18a4a35843e 0x14e429b876b0552 0x118251bc5990b2e) (w 0x98c3b34a399352 0x40405580ca84c7 0x10d419140ab81fe 0xddc3ae4a3b8872)))) (q (q (q (w 0x28c23aec4bf098e 0x3942034a3d81ca 0x29060da8576947f 0x1682521c0270345) (w 0x290c2454a4589ca 0xfc44b84a43891a 0x290a523c4a313be 0x12340d885770512)) (q (w 0x292626d84be8513 0x277c525c3f512e1 0x128c1444a4d8946 0x152c17785a4949f) (w 0x1a7447e851094a3 0x295617c85a694a7 0x29042834a5789c2 0x3fa520c4d90952))) (q (q (w 0x7a41184a598056 0x12ac0c0855294b7 0x21fe4d4887e94bb 0x94252fc39f0a11) (w 0x97c05b828505a6 0xddc1b6841c94c3 0x29961b8832294c7 0x299e2a082470a49)) (q (w 0x168a534c3c50c9d 0x13944f04a6b89ce 0x29b61e8892f0646 0x27fe29089ff0a45) (w 0x1172262c4630989 0xd043444a6f884e 0x1aae17286aa8d13 0xc8a2b9c52d0ae5)))))) (q (q (q (q (q (w 0x7b40ed4a718692 0xcbc428840694e7 0x29d62a4897c90a3 0x210253bc0730739) (w 0xc8a53cc3f507e2 0x108a41bc92f106e 0x10c1cc4a7b9476 0x29fe1ab84c714fb)) (q (w 0x2f2524c3491491 0x14bc45b40c18182 0x87410f85ce9503 0x12640c68480843b) (w 0x2a0e23689dc831b 0x2572542c3570731 0x14fc290495d87b6 0xe52544c3cd150f))) (q (q (w 0xf6c2014a8b8692 0x2a3e0da850a951b 0xcb444a89d30735 0x2a461b5896e93a7) (w 0x169429482cf0841 0xe72167c54307a2 0xf4c21045298662 0x101c05a82909527)) (q (w 0x139446e4a95865a 0xadc2bb4a978642 0x68a54dc4a71533 0xdcc1914a9d835e) (w 0x2a860888156953f 0x117a308c611058d 0x10bc22f4aa38882 0x2a9e2a58574954b)))) (q (q (q (w 0x1d9a554c3f50645 0xfbc4614aab88c2 0x1dc44d484a308ba 0x1db43b38aab0b72) (w 0x230e13187730b76 0x98c2dc89850ee1 0x1db455589a91186 0x98c3b387730b76)) (q (w 0x1dc444987668ee3 0x230e2ec82c68ee3 0x1db248fc91f08fd 0x1dc43b985bb1102) (w 0x1d9c449876704c6 0x114622889a884c7 0x14de29c85370ed5 0x5ca3b6c1090825))) (q (q (w 0x101a011c023016a 0xaac3c54771865e 0x1dce23684c68557 0x1daa3c5c86d08d5) (w 0x254a436c49d093e 0x8542e449538afa 0x16344f549858426 0x110c21f832293d7)) (q (w 0x5ea556c45b1557 0x15da109c213042a 0x26964d189a5037e 0x1c006800b0e75) (w 0x2abe040839c8e77 0x268a52fc4c914bd 0x2ac604b809b036e 0x2b60a080ad0289))))) (q (q (q (q (w 0x2ace0f781f30b4d 0x1da255ac1b30349 0x148a3b4ca1908da 0x268255bc2470a82) (w 0x7bc28449ed93da 0x2aee1bb89629573 0x2af6382815d0e51 0xf6455fc0b10805)) (q (w 0x2822560c8650fce 0x282626185970382 0x254a561c0b10e9d 0x23ee17288fb123a) (w 0x247619780770735 0x1f9a562c92f0841 0x292c2b84ac787fe 0x2b2611e85129497))) (q (q (w 0x25c64b88a5d12f9 0x29fa33bc6770a21 0xcbc3a7832306e6 0x24a442984bf0fce) (w 0x297454f899294bb 0xf5c1e58471097e 0x1f9c494893107b2 0x18aa52ec86510a6)) (q (w 0x197427e45e78bce 0xd1c191462b8972 0xffc01184069597 0x214c14887e6959b) (w 0x11bc2968a08959f 0x1e64295852505ca 0x1c143a78127016e 0x109c1b88a3b12b6)))) (q (q (q (w 0x24c420e81031022 0x16bc1a3899914c6 0x2b1c1978acf0b66 0x2de43287e710a6) (w 0x130c3cc84c91365 0x8d43a780470252 0x149408187050162 0x204421384350806)) (q (w 0x29744208a7912aa 0x2b3c2d985af1252 0x2dc1918865065e 0x49e3f38853158e) (w 0x100c05988d70e9d 0x49c237898f1306 0x2b3c43280b70646 0x1f9c4298ac7065e))) (q (q (w 0x1ca421a8932816f 0xcbc3a7853b0dc2 0x1f9c4328853158e 0x49c5608420824f) (w 0x2b1c197874f10ca 0x1c12093c8530fce 0x109c21a88b705ca 0x20342d788d70253)) (q (w 0x49c1aa89311022 0x194445a886510a6 0x2dc474849308fe 0x201c2da8ac7064a) (w 0x24ce2bb8891159e 0x1d9c10783050349 0x1c124d9c1c10392 0x40c082841f086a))))))) (q (q (q (q (q (q (w 0x12d42c882c69413 0x197c32c85d90b66 0x140c4d945918ca2 0x7243b380810732) (w 0x6f423f897d0b22 0xd5440385b50926 0x6f6296885310ca 0x24c405b8a4b11ad)) (q (w 0x49c432885306aa 0x9a407a80c68a07 0x4a420f83fb023a 0x6f423f8651116a) (w 0x282428184930ade 0xc942da85af1266 0x23a4404880d065e 0x245678807016e))) (q (q (w 0x49c1aa89311022 0x1ca44328853158e 0x18da063c7e70806 0xf240e282390932) (w 0x19d416382c508fe 0x1a3417285d91072 0x10d409487050d2a 0x10342d985b50b5e)) (q (w 0xf9c3a6880510ca 0x31c40788d70a5e 0x204434b87991412 0x23a409383551262) (w 0x2b3c40388651012 0x20344298ac7064a 0x2b0a063c729016e 0x131c2128403008e)))) (q (q (q (w 0xcbc43280c71252 0x11c442987e7158e 0x1d3a05bcacf016e 0x10741b8895b1582) (w 0xc8c1a38425065e 0x21944298ac7016e 0x1cc3a740b78fce 0x1d3c0208422818f)) (q (w 0x101c1ce801d024f 0x1f9c43280b707b2 0x56c382412990a6 0xcbc3a78423023a) (w 0x214c1d586bb0252 0x2dc1e5832307b2 0x4a639488650fce 0x4a442881270731))) (q (q (w 0x219405b83d910a6 0xf2c56541278fce 0x219409387e7016e 0x1dc063412790a6) (w 0x219405b83d910a6 0x58c45341298fce 0xe6439481290d76 0x2dc093841910a6)) (q (w 0xf2c0938a6510ca 0x2de3f38865016e 0x2042093c3690779 0x28ec497870505ca) (w 0x3943a741299212 0xd1e0598176837b 0x109421183ef14c9 0xfee13282508793))))) (q (q (q (q (w 0x14aa206c52b0a42 0x994295449987ae 0x242a281c3d70a42 0x94429541e583ca) (w 0x244a281c3d70a06 0x242405b85918246 0x194618480b68c6f 0x122c24881b30345)) (q (w 0x1a5e19684068917 0x214e100860b058d 0x2196249850b1015 0x1c12474c1670e09) (w 0x24a635d891382d2 0x1b84499c0bf01f9 0x26ce3c08297053e 0x203437083db1465))) (q (q (w 0x9f411a823d02d6 0x174c0b487051366 0x1e042da82050be6 0x3841818799060e) (w 0x85c0a9805f0fce 0x2dc48480790d76 0x54e3288767114e 0x54c0c88a95100d)) (q (w 0x1e0432887671212 0x54e3f380b7060e 0x3840a9897302ad 0x1d3a0a9c0b70fce) (w 0x17ce1d8891d12b6 0x86410b880b0d76 0x256c197874e923b 0x44c48949738736)))) (q (q (q (w 0x17cc35d87710e9e 0x250c05b8157114e 0x17ce3f3890902a6 0xc8c0b483ab0d75) (w 0x260441f897d07e2 0x1d9c0c8839f064a 0x100c23e880b0ca2 0x24744c581130e0a)) (q (w 0x250c0ab8973114e 0x1d9c3f3890902a6 0x2dc18387810ca2 0xcb4403447d8be6) (w 0x1dc43a7898b08fa 0x54c3f38909016e 0x17ce0b586ba88fb 0xc8c1a583990756))) (q (q (w 0x11ac53a8810923b 0x25ce4058219107e 0xec41cc803f1561 0x24744b9816b0d76) (w 0x17fc42586190906 0x201c0c882810c0a 0x24242da8325065a 0xc0c3cc86510ece)) (q (w 0x3943a780cd1286 0x364370829f02a6 0x1e0445387e708fa 0x1aea48ec0b7060e) (w 0x85c40589738762 0x16d44b449818432 0x202c0b5897292d3 0x12e432f866f09fa)))))) (q (q (q (q (q (w 0x122c24784630926 0x25a40c38191100e 0xd5c40481c91302 0xe6c1ce839f0682) (w 0x1d3c370829f123a 0x11f406680e501b2 0x1e043cc81531286 0x1d9c45383070606)) (q (w 0x16cc2d789090fce 0x18aa0a9c651016e 0xec41ce880b0682 0x2dc2d985af00f2) (w 0x124c2f9847d873e 0x2604248848f08c6 0xf22315c6510ece 0xcb41c680ed0162))) (q (q (w 0x53c1ce466f8662 0x18ac40483530792 0x3bc0a980b70cde 0x1d3c0418528829f) (w 0xd4c1e481230242 0x16440ab4529816e 0x53c31583310722 0x54c2948809016e)) (q (w 0xe342c883c8829f 0x18ae0a980b70662 0x55c06b80d30e9d 0x2dc1e48355071e) (w 0x454489466f82a6 0x53c3704909816e 0x11f435d89090cde 0x124424784630926)))) (q (q (q (w 0x201c29488090c56 0x61c0a982730322 0x53e32887671302 0x1e6223ec307016d) (w 0x14a440481c90606 0x201c0a980b7029e 0x1d9c23e87810322 0xf4c191414f8ca2)) (q (w 0x130c211842506ee 0x7040e4880906a6 0x4fc497881087a7 0x8f416182d905c2) (w 0x16cc1ee80af101a 0x118c25c462b82a6 0xe4c40484911213 0x18ac212834106a6))) (q (q (w 0x222c32f81690e0a 0x1e641e982030be2 0x1aec45182170606 0x16cc02f80790106) (w 0x61c1bf8153016e 0x11f43c08191100e 0x23a21c9c6510ece 0x2d437084211476)) (q (w 0xcc41aa874f01a6 0xe4c0ab839b0732 0x6444038153016e 0x19443b3847d0f02) (w 0x20c47c4393829e 0x201c0a783930b22 0x1d9c0a980b70322 0x53e23e87810ca2))))) (q (q (q (q (w 0x120c108821910c9 0x183c44f884b0402 0xc9440481c9058e 0x16d44e7839b06a6) (w 0x53c32887670b66 0x45438282df0206 0x23e440381250f32 0x2dc0a985910106)) (q (w 0x25f4472880e8727 0x14a453c8463100e 0x7244048353098e 0xe7c32887670382) (w 0xeac19188531016 0x26040b486bb0762 0x1e6438282df0726 0x16cc0818125022a))) (q (q (w 0x19443b38153016e 0xe4e0a7847d0f02 0x1e0414f866f0dc1 0x281a1e9c39308fa) (w 0x17fc102828100be 0x35c0644529908a 0xfcc13881570e9e 0x16941aa838f015e)) (q (w 0x10ec2108423027e 0xb6416f88110e0a 0x14a430c831508d6 0x16d42d7898107a6) (w 0x19443b38153016e 0xe4c0a7847d0f02 0x4fc1f98322815f 0x1c1444c843b0842)))) (q (q (q (w 0x11ac16c82df1022 0xe4c0a985af062a 0x34c1aa874e84e3 0x2dc0ab839901ae) (w 0x24cc38240d382a6 0x55435d88a302d2 0x1b8406980790106 0x2dc1388297053e)) (q (w 0xe4c23e878106fe 0x34c3704083815e 0x14a4102829f00be 0x16d40418619108a) (w 0x1e043288767016e 0x2bc1c9814f08fa 0xe6c06989a28107 0x142c03c809d037e))) (q (q (w 0x86410b880b0d76 0x2dc05780830422 0x1e641c986510ece 0x1d3a041c0b70606) (w 0x1f9c03a806f1176 0x24b2057c0b702aa 0x131c40683c508c6 0x16cc2da8955084a)) (q (w 0x2bc2f940d38fce 0x1f9c010885c81af 0x35e0a980d70dc2 0x108c0b48a3b0e09) (w 0x1aec06b8087008a 0x20c3288153015e 0xb8426c8810815f 0x34c0e082c312ce))))))))) (q (q (q (q (q (q (q (q (w 0x11944048359097e 0x145c231848b100e 0x9fc300888b121e 0xf5c1fe880d047a) (w 0x19442d985b5078a 0x1d3c06683030f32 0x1b8414f80e501c2 0xc1c3c087e701b2)) (q (w 0x4a416140d3816e 0x8f413f86011116 0x1e042d985b5101a 0x1d9c40481c9060e) (w 0x2dc18187990ca2 0x5ec16e831481af 0x8ec11b85cb0426 0xa0413f8189031e))) (q (q (w 0x12e4333861f0c0e 0x72406b850308c6 0x10841a083591012 0xa7c01880d3084a) (w 0x36407086e10e9e 0x2bc0ab80cd01ca 0x54c2d985b50b5e 0x1d9c3a688050f8a)) (q (w 0xc1c3c087e70ca2 0x2dc18187990106 0x34e20187e6815f 0x64440383330921) (w 0x15d42f140d7830e 0x35c13e82970253 0x145c28a84630a5a 0xb1430685d311fa)))) (q (q (q (w 0xf141eb880d047a 0x54438282df01a6 0x2bc08181150c6e 0xc1c18187810f32) (w 0x54c05b85b30b6a 0x20c3f386510ece 0x2be1bb84f28107 0x12fa05bc60b0585)) (q (w 0x1eba069c4c714e6 0x38436740838106 0xcb424840d78dba 0x54e1e48398829f) (w 0x242a109c32d0915 0x11320c9c1930316 0x9c62d285a306ee 0x13e21c7c4650a21))) (q (q (w 0x15d4249852d0b8e 0x243c28a43938aee 0x11f62fc820087a7 0x802294c23d04f9) (w 0x11d448545c78bde 0x17fc13e45e3863a 0x7e4026460b8c32 0x84248460d83da)) (q (w 0x10ec211401f803e 0x24076460f822a 0x64440340ed8006 0x10cc3ac8ac48c57) (w 0x1946251848c8c6f 0xb8e11b82e30585 0x1174230843f0261 0xe62337c0830ccf))))) (q (q (q (q (w 0x117404146dd86d6 0x16cc2da838e8eb3 0x138417985a2871f 0x265c43d825f0ea6) (w 0x148c29080bb0aea 0xdb426344e18a7a 0xe9427e47678982 0x18ae315878090a7)) (q (w 0x122a42ec4dd0981 0xd740018865866a 0x8c00c80fa9133 0xd5c0bb83310922) (w 0xfcc18082b91132 0x25f41918a8907a2 0x73c263876710ba 0x15d412f875310f6))) (q (q (w 0x148c29080bb132e 0x8e2e188268033 0xb840bbc9410b6d 0x1b438f43318b02) (w 0x1c31248998f52 0xfbc1f146258016 0x1c00586169147 0x263c43848e5801a)) (q (w 0x11b424848718a46 0x244e236848c91d3 0x154248ec3ef07c1 0x142a2a7c54f128e) (w 0x59437c45519352 0x250e26c85069283 0xc8a4a3c3430709 0x261c2294967879e)))) (q (q (q (w 0x14f42d1496988ba 0x262e2968a0492e7 0x268e201802501d5 0x1ca2305c60b0629) (w 0xed419149b388ba 0x28160f688e4876b 0xdc4220892f0899 0x1d5a503c3f5138e)) (q (w 0x79c0d4825d06ce 0x13e42ca859309ee 0x47421141a98b76 0x13f21b3c35903cf) (w 0x165c34988ef110a 0x1c7438f85810432 0x16ec18282ff0e32 0xef619083bc8d27))) (q (q (w 0x185a3abc1b50a0d 0x1c9a03bc07300ee 0x110439b857f112e 0x28ce4c1845a9413) (w 0x169a52ec49509f1 0x141a503c5a3140e 0x5a43544a638946 0x1c7c17c8a658de2)) (q (w 0x1ca2539c4e7140e 0x1db2539ca730772 0xbbc2d1476d8b1a 0x23f428b42ef8a96) (w 0x2b06280857094f3 0x1052561c54b0b41 0xfd44b44ac78686 0x157433b847e959f)))))) (q (q (q (q (q (w 0x284400283368cef 0xa142ba4ad187c6 0x12ee25d80190a46 0x26f623689bd0031) (w 0x18241018033058d 0x2b4e0e4858b108a 0x25f225ac1c90969 0x1ca256ac52308da)) (q (w 0x1c7c17084270d26 0x1ca2349c2ff0e3a 0x1a4c4d94ad788b6 0x2b54296853d0e6e) (w 0x34a349c7310926 0x6640cb82510012 0x150443b88e5032f 0x26ce23685210a56))) (q (q (w 0x2b5637882d90285 0x239425281970919 0x131c3b481ed10ee 0x1bc20cbc46d1432) (w 0x27d40fc81f70286 0x1cdc2bf84c909e6 0x2b6619687248287 0x2b6456dc4030669)) (q (w 0x2b7600280bb0166 0x2b7430b83330e49 0x141f04add8096 0xf6c30b4adf866a) (w 0xd3456f4ae18666 0x263c5708adf8646 0x11b40258add0a56 0x2cc56d4add95b2)))) (q (q (q (w 0x21742574adb800a 0xccc0cd89db02fe 0x151c2a18adb0c2e 0x2b641ac83d10a42) (w 0x1d9c191898f0982 0x290a0cdc46d15ba 0x50c38e83010496 0x1304472885d095e)) (q (w 0x1d9c191898f1306 0x1cd439b85b908da 0x16542148ad48287 0x22e4424868d0b26) (w 0x13cc252848d0332 0x16e42bf814302fe 0x1cdc296854707f2 0xcd41e68a1b0a42))) (q (q (w 0x1154001803f0092 0x260c0cd872706ba 0x13043b384c90646 0x1c8c236834115ba) (w 0x65a0a1c73515b2 0xf3450d85210a8e 0x65e2368321131e 0x65c19186730e51)) (q (w 0x286456c8003066a 0x28a44f7419b8286 0x11b41998ae1032e 0x66c39281431432) (w 0x65e2c086908287 0x28120cdc1b111c9 0x276c3b38a19094e 0x11b4570832315be))))) (q (q (q (q (w 0x50c2a0853f15b2 0x123401389b2866b 0x28640f688e5094e 0x2b5a2c9c14308da) (w 0x1d9c2c9836906d6 0x50c2a0853f0646 0x1c9219ac33508da 0x11b419a852115c2)) (q (w 0x130425d84c6866b 0x11b40a1833503a2 0x12ec29f83228977 0x275447281d10ece) (w 0x11b40a183350486 0x164e3b383228977 0x14fc2a0825110ee 0xcd4004800308da))) (q (q (w 0x12ec00c84bb0286 0x164a25dc14308da 0x19ce23684bb131e 0x150433981d10335) (w 0x50c19a84bb0a46 0x136c191414388da 0x150419ac4af0337 0x23941218523131e)) (q (w 0x75c0e88a190916 0x12440d980030096 0x12ee0a1884308da 0x76c05d819f0c2d) (w 0x150455b85210a46 0x185c0cf81da8ce7 0x148429180bb048e 0x21dc2a3833490ef)))) (q (q (q (w 0x6cc0f688e50ce6 0x50c421846d0922 0xbfc0ed43358976 0x261410049b3833a) (w 0x9f405282410bf6 0x1a1c2fc86070502 0x1c5438f82a10ad2 0x1c640ed82bd0e56)) (q (w 0x61c42184930a1a 0x16e429682570382 0x22e438d87350e6e 0x19cc43b85451366) (w 0x50c24884bb0306 0xf6c39245fb88da 0x27bc2fd819f0c2e 0x19cc43b85470a8a))) (q (q (w 0x50c23684910306 0x1a4c245419f8976 0xf842aa80050946 0x23940e583f10a3a) (w 0x124442181b3033e 0x185a2a2c46d0286 0x19ce05d85fb8d16 0x1512343c5f90c85)) (q (w 0x263c191834d159a 0x286425d86730a46 0x23942c781cf066a 0x11b424881b3033e) (w 0x122a1a6c1431086 0x12442fd8005049a 0x17ee53985088a8b 0xd3439b853d095e))))))) (q (q (q (q (q (q (w 0x73c2a285230a56 0x67c47281e90396 0x12440d984bb066a 0x67e0a1884308da) (w 0x11b40a1884f1085 0xc8c54487248397 0x11b40cf87670396 0x14841e687248397)) (q (w 0x21740cd88e50a8e 0x210c24881b30396 0x11b40cf84c10286 0x66e02481328287) (w 0xe620cfc293080d 0x234c40841cb86a6 0xd3644687ae866b 0x12464e382f90b51))) (q (q (w 0x160c232884d0d21 0x15164c383228977 0x151e4c38aa908b9 0x99428e80bb04a9) (w 0xd162f3834484ab 0x1484059828f07f5 0xfee4c783cd0806 0x179e39681430e65)) (q (w 0x2402339c5590aae 0x21a4394468b8952 0x1c5626f85a68d27 0x130a395c43108b9) (w 0x1172426c36906e6 0x30c080484f9556 0x21a622e878090bb 0x1da43bc6930f5d)))) (q (q (q (w 0x150c456407780f2 0x22b622b89ea911b 0x1d4a469c5bb12ad 0x16041714753801a) (w 0x23962dc8a8085c7 0x26aa480c5bb12a5 0x156c0c6495388aa 0x178e0b885e2831b)) (q (w 0x27d225ac58b0969 0x160c50749578b02 0x23ee2dd88fa930b 0x211a345c17f0d15) (w 0x16244cd48478b7e 0x26ae2df8a0c9337 0x21b23b5c4790ed5 0x10cc167486d88ee))) (q (q (w 0x10ce23c8536859f 0xa520c9c16d0325 0x161435545379366 0x1d462dc87508d57) (w 0x22a1c9c5bb0725 0x27ca044c0890006 0x16fc4c2408b888e 0x261622a899a888f)) (q (w 0x12ea198c5bd0661 0x155429144bb8aba 0x11b44ec499b931e 0x119424049b39086) (w 0x27661a9815293ab 0x9e01384891569 0xd724edc34312ad 0xcdc20349eb86d2))))) (q (q (q (q (w 0x27d6257848c93e7 0x130425f804b03b5 0x1aec1d287d4940b 0x13043b384f2941b) (w 0x204c24a881e941f 0x2c00686449453 0xd0c20b4a73800e 0x1fc429787f49503)) (q (w 0x2ad61a184b89553 0x4b22fdc4e70bf5 0xdec02d412d8162 0x139c2a78a6a80b7) (w 0x2c00681788a9f 0x340b94ab7800e 0x2b5e1fa897095ab 0x9256cc4950ad1))) (q (q (w 0x2bc2614adb87ae 0x2b760b386f0815f 0x239256fc0df0d95 0x23962dc857b0d36) (w 0x262e209898b0b2d 0x1a8442486410d1a 0x155c4724ae18afe 0x50e0a1872e91cb)) (q (w 0x20a571c23d04fd 0x5a43644ae588c2 0x1b240b486d695cf 0x4c41d7843f0d4a) (w 0xc8a574c08315ca 0x225c4bf4aeb8856 0x35a574c08315d2 0x228418a40d781ca)))) (q (q (q (w 0x26764ce85a49143 0x3400580070c91 0x80c2f7831495db 0x3400381748bdf) (w 0x2c003874495df 0x6443bd4745801a 0x4143814af18fb2 0x12d433c851295e7)) (q (w 0x19e611e858708ca 0x24da57ac4a31485 0x1fda49bc58b0392 0xc8a57bc7d50686) (w 0x42c5794af9876e 0x2bee2b785a295e7 0x64425a893d04f9 0x24f611e855f08ca))) (q (q (w 0x12841b283eb0cb5 0x145c289833d0356 0x80424084850972 0x160c23281c9127a) (w 0x1814331884b113e 0x8f413e8601121e 0x920d5c5610322 0x160c3ce433d92de)) (q (w 0x158440a43eb8b0e 0x34003874e8943 0x42c37846018016 0x115c39146058212) (w 0x33c372465b88aa 0x18fc4a940cf8322 0x340038622927b 0x180c29449538016)))))) (q (q (q (q (q (w 0x201c0e481910402 0x20343c087991012 0x189600686248c07 0x17de10185f7070d) (w 0x64423ec47d0b6d 0x2bfe1d8850a95fb 0x7920cbc5bb032d 0xd61028201006a)) (q (w 0x1b820f2c3470805 0xa0a580c72902c2 0x5d2581c0a30476 0x3aa582c0d501ba) (w 0x2400182b5055a 0xd342a588d4960f 0x4ec02c844a9613 0x128c2bb4b0b827e))) (q (q (w 0x2c3e2af87f0961b 0x1eda2a3c5470ae9 0x204a356c9510d5a 0x81443387850322) (w 0x11ac011831492a3 0x11ac2de86989623 0x1e2e2de878a8d33 0x2092589c1b50465)) (q (w 0x94258ac5c30b82 0x6dc1194b178012 0x1d120dbc09b012e 0x149258cc2b5056e) (w 0x184420a424b8496 0x7cc04d46118b1a 0x109c0a04b1b83f2 0x2de05b8200963b)))) (q (q (q (w 0x2b2258fc04f0275 0x1fd42c087f11552 0x2b2608d81789553 0x16da437c57d10dd) (w 0xd2426148c39186 0xebc230434989b6 0x2c8e0a486209643 0x118422e843f0769)) (q (w 0x57435b8701164b 0x1c94593c7e702c6 0xed42304b298f56 0x214e11088529657) (w 0x262a594c3091651 0xc8a4c5c8b50c7e 0x139c4e54b2d93ee 0x2cbe098845a9397))) (q (q (w 0x169249dc5871275 0x16fc56c4b318a7a 0x80413d82c29667 0x64264891084f7) (w 0x2c0c3ad4911918e 0x2c0e2db86070476 0x71c0e1806b1215 0x804102829d0532)) (q (w 0x2c0c2db85f90f16 0x16f417085610322 0x124c2bb406b8b02 0x1e2c13a82009217) (w 0x16f42c085b70bf2 0x182413d43318662 0x9e405b427b908a 0x9ec30c846b04ee))))) (q (q (q (q (w 0x63205bc2e10b02 0x172c2e4864b08d2 0x71c0e180130b8a 0x17fc41c82010502) (w 0x8f411b823b108a 0x11ac30588a10c32 0x9e60c882e10b7a 0x1adc13dc3b908c1)) (q (w 0x86410b87ef166b 0x10641e888ca966f 0xc00280d3081a 0x1066594846d10ca) (w 0x28c32681c70b99 0x24ec23382c3031e 0x2aa411e852915c6 0x16043a387c10fe2))) (q (q (w 0x106444d48658fea 0x21943f5878b1102 0x18642ff86090cea 0x1f9c59b827908d6) (w 0x1f043f487470b02 0x1fcc43088b10962 0x1d8c3fa87ab05c2 0x10663ca877d1652)) (q (w 0x8d44fa81811335 0x2aa610082c3030e 0x5fc27c84931485 0x7044638a0f0992) (w 0x11b420c87ef1552 0x182433a88ef10ca 0x18743f588450bfe 0x2cdc23582790c32)))) (q (q (q (w 0x1d1c3f487c10962 0x1f9c2de87630efa 0x1fd42c087ab05c2 0x21843f987951652) (w 0x171c23542799162 0x106410b8b348833 0x1fd40c888730fde 0x12d22e3c7ed0392)) (q (w 0x172432584d1030a 0x8f411d85c50b96 0x23dc56982c305c6 0x18640c781890c12) (w 0xb842c0846b0832 0x171c59b81858392 0x1f0445882790fda 0x1d8c3be87470fd2))) (q (q (w 0x2ca43fa87ab0fce 0xe0c19542798f2a 0x11a424084850936 0x17342e4864b0c52) (w 0xa0400985c50b96 0x8dc11d85ff1072 0x18640e381c3047a 0x11ac20c860b1142)) (q (w 0xb842de85810f16 0x1ada009c1910ac2 0x5ec59085cb00c2 0x71c0e187d1040a) (w 0x2c0c198806b0bf2 0x1d1c3f487c10b6e 0x158417085bd0b02 0x22442cb40618322)))))))) (q (q (q (q (q (q (q (w 0x160410085f1116a 0x1adc0b4870080d7 0x226a195cb210cde 0x1174030832b15d6) (w 0x4c14e8299130e 0x1fd43a387e90f82 0x1d22009cb370962 0x12340f18541094e)) (q (w 0x172c236817b0032 0x62411e823b0fe2 0xb1c0198187031e 0x17bc20c82c305c6) (w 0x1df43a387e90f82 0x182417085bd0b02 0x2442019c46b0c32 0x14d4289406188da))) (q (q (w 0x172c326817b08ce 0x63c0c480a30b9a 0x8f42c0852915c6 0x1843f8893b161e) (w 0xcc0e081c70386 0x17fc3048675116a 0x1f0423586190c36 0x16043be87470fd2)) (q (w 0x1fac25882e10b7a 0x18614b85468067 0x1df459b80130066 0x109c03540138fea) (w 0x16f420c829708ba 0x1840c2403385c2 0x72459b80330322 0x1f9c13c80130fda)))) (q (q (q (w 0x1d1c3f487c10f56 0x1fd459487630efa 0x96c2cb40138f2a 0x1ae0e481768067) (w 0x28e066829704fd 0x1ada0bbc0cd1149 0x152443c41858436 0x9fe23684e084f3)) (q (w 0x144a14ec1c10b25 0x192c0bd84670a66 0xcae49785a485c7 0x1172198c4d90a11) (w 0x224c0094383888a 0x1c92009c3070fce 0x4c3924419860e 0x7a40f984c28027))) (q (q (w 0x1424274832288d3 0x724161449b95f2 0x134602b809a894f 0x13a613582670b45) (w 0x287229aca1f106d 0x19a426b454788da 0x1eac593801289af 0x1eac59384188027)) (q (w 0x171e21f8a388833 0x17362be857f0ff5 0x1ffa2f7c2a10ded 0x17f412045f18af6) (w 0x123e192848e8483 0x9022fec57f1315 0x130a120c16f014e 0x15fc2f844e389c6))))) (q (q (q (q (w 0x15f42bd881c8be3 0x147428f80188bff 0x7dc0f78a628a3b 0x73e0e784e28c17) (w 0x17c440185851055 0x12a4117850a89c7 0xaac36945f18762 0xa9436b42ab922a)) (q (w 0x61c24742a5922a 0x18760058aee891f 0x152c314c2b50ae9 0x16142c4881c8c97) (w 0x19be33884fc8cd3 0x19c62b08191115d 0x16da3a3c5891011 0x1f7a3a4c5570b0a))) (q (q (w 0x22623bec7db0b06 0x24142bb478b8432 0x1fa611a875a8f2b 0x1fae3e981090dfd) (w 0x200a118c1b90461 0x156c38847f18b02 0x8b426847f38dee 0x1fec2c187fe89a3)) (q (w 0x15c0a046698cd2 0xc0028132908b 0x13461d884d090c3 0x2112432c0590279) (w 0x2b40cd484585f2 0x31409e487386fa 0x3e221ac4351143 0x16343f840f98186)))) (q (q (q (w 0x22be48b881e8fe3 0x3f2157c2af14b1 0x13c04b48b18186 0x21ce43981409223) (w 0x24562af823d0eb5 0x179e2b0855f0bcd 0x245e15a85410ae9 0x173440185891041)) (q (w 0x1f6c26587dc8b9b 0x17be2f787109277 0x1cee39d82a114e5 0x1cb24c5c0c50201) (w 0x4f250ec7350ab2 0x172a0fac2fd03ea 0x187252cc10d021e 0x2aa60dc8a7383d2))) (q (q (w 0x2b4e399855f0e35 0x1e0e2af855d0f05 0x12863c184a10f11 0x2072577c19113a9) (w 0xfae1f587a10b16 0x1dfa40ec5831041 0x27d2581c8010ab6 0x16043ce49f58346)) (q (w 0x24c048837c9653 0x162c2be87a48123 0x1e7c0e4881a966b 0x1e342ad882c966f) (w 0x24562c389148f1b 0x1c6a3f8c7f11111 0x160441545e78bce 0x15ec3d048898b0e)))))) (q (q (q (q (q (w 0x1c12444c8890f4a 0x1e8a486c729121a 0x12d23d1c7750ab6 0x16343d04b3988ca) (w 0x161c3ff4b3b8b0a 0x1b5259dcb3b0f2e 0x209259ec6df0b1a 0x1b923c3c7870ab6)) (q (w 0x2b1a59fc6d30ac2 0xab45534ac78b12 0x1f8c49d8598954f 0x2ca659a8b289683) (w 0x28125a1c7531189 0x20744154b4589b2 0x2ca441045ff8bfe 0xdac026481d966a))) (q (q (w 0x2cd61b8844a9653 0x205247dc8fb0dfd 0x20a240ac5570ab2 0x7244104b478aba) (w 0xd5c53b4b498f4a 0x277619689dc94ef 0x205640a8b47102d 0x205e3ec855d0fbd)) (q (w 0x2b525a3c1d9098d 0x1f4a56ac00b000e 0x15b25a5c7930b1a 0x256c0be4b4d892a) (w 0x156424a866e969f 0x2d4626589c08cdf 0x2c6a5a9c9010ff9 0x13ae27684eb06e6)))) (q (q (q (w 0xba5aac02f0129 0x7e402d402f837e 0x6fe0fd86ac80b7 0x14a206bc0d901ad) (w 0x11544a345298abe 0x214e2e188528d5b 0x29724a3c55f15c5 0x162c2534a5d8b7e)) (q (w 0x13be21e84ee894f 0x19e22a7c1830a9d 0x160434c46798aba 0x1ae2c5806a8d33) (w 0x259226bc47909ad 0x1284301416f82de 0xb8e2ab82e28c07 0x2b1a4b2c5c3146d))) (q (q (w 0x150c2774a3788aa 0x1a66170869889df 0x126a437c5bb10dd 0xbe44e5449b845a) (w 0x2b1e52e87fc9397 0x1c2a571c1ed0c39 0x132c4044b578212 0x1bac2c386d496b3)) (q (w 0x2d76084871296b7 0x1cdc363815b0e25 0x1cdc0ac871296bf 0x1cc40ac870c96c3) (w 0x11742158b2a96c7 0x2d8e5b186e896cb 0x193a1dfc3bf08c1 0x1dac0d44b6787ae))))) (q (q (q (q (w 0x1dae1eb841c8353 0x20024bdc97b0769 0x2032400c7f9158e 0x2022563c7990b0e) (w 0x1c9a5b4c7990b16 0x283a5b5c60515e6 0x1e2c1034a0f82ea 0x1cc542478b8402)) (q (w 0x4fc17b800c950b 0x2fc01589c7108a 0x2db61e68524908b 0x1ea25b7c43b0841) (w 0x2a063da87ad1502 0xf7612683dd0a55 0x29f2351c6a30d59 0x85c4334a7d8096))) (q (q (w 0x2d125b8c6e70d4a 0xe525a2c92703d6 0x2ce43dc4b7390f2 0x2ce63da87b30f1e) (w 0x112a5bac3b11509 0x8e40c94b779306 0x2de618387e48327 0x20a454c3071151)) (q (w 0x106c22e4b7b9292 0x20c20c80e90806 0xbfc18388608837 0x25b44ac441b8836) (w 0x3a420183cb0646 0x106e20d80830832 0x11643e9486196f2 0xc1c32dc65b0e4e)))) (q (q (q (w 0x21840748407065e 0x3a43b8441b8836 0x1cb422c87d881d3 0x1cc422c87dc90c3) (w 0x1fe422b872c92b3 0x200c22b873692db 0xf5c147852a96fb 0x1f8a5bfc3d70806)) (q (w 0x10725c0c73708b2 0x25740bc835915d6 0xf5c5bf846f085a 0x2dfe20d80830832) (w 0x185e30b84570e95 0x1d2e3fe84570e61 0x1c663b284570e31 0x2db23b2c1310729))) (q (q (w 0x1141cd47fd8a86 0xf341fe876496db 0x260c4f147658106 0x2de4073865b0106) (w 0x278a5c1c75916fe 0x1d94147852507ea 0x1d645c1846f06ae 0x38c30b865b0106)) (q (w 0x2dfc5bc80e70836 0x2e0e29f897c8ecb 0x15125c2caa30105 0x2dfc5bc8083079a) (w 0x2dfc5bc87650806 0x2de650a81308ecb 0x2dfe12683db0a55 0x100a5c3c1610d9d))))))) (q (q (q (q (q (q (w 0x26bc1c7496792ce 0x1a3441c86751372 0x115c39749af88ca 0x261c4b34b898ff6) (w 0x2dec20d861701c6 0x20a30bc0830832 0x4c44ad4967913a 0x235c21183cb0106)) (q (w 0x2e2e30b83550832 0x111a5c6c9e30105 0x10ac5c64447935e 0x1f7a215c0831716) (w 0x239c23289af88b2 0x13dc33688f71342 0x1f6a473c5af0996 0x1cca22cc72f08b2))) (q (q (w 0xf141c749af935e 0xd04336841d0cea 0x125429788e709ee 0x26bc22c84cb0b5e) (w 0x11661e5864e871f 0xe7c1c788e312e2 0x2564430808308b6 0x1d944b384191702)) (q (w 0x14bc223438f8856 0x111e44b80828857 0x2484211438f871e 0xe3c3b2835908e2) (w 0x185c1ac875d0c2e 0xe3c3b2847112ce 0x19d64498082871f 0x1cca430c3f301f5)))) (q (q (q (w 0x10aa3ffc7ff08ae 0x19d43ac8b7d084e 0x1d2c4b6841911be 0xe3c5c487650ffe) (w 0x29d40988b848ceb 0xa2c2bb48e38106 0xe7c19288750926 0xfc422d840307fe)) (q (w 0x2df44b884cb07ea 0x119433a897d11c6 0x25b42da85af1712 0x20c20c865b0e96) (w 0x10663b2838f0ffe 0xe9c306889309e5 0x29fc4928921097e 0xe3c32d841906ae))) (q (q (w 0x1d9423880830c2e 0x12cc32e84f6871f 0x2a4a20cc5b30b5e 0xc1c1c741218242) (w 0xe3c4408082871f 0x258c1bb84ac8c1b 0x185e30688a8895b 0x183432d84591351)) (q (w 0x20c1c78ae50c2e 0x5e40a7438f860e 0x11661968a95159a 0x1c0a306c39b008a) (w 0x196a22ac6ff08aa 0x2b9404183ad08a2 0x196c44b875888a3 0x6143f746178106))))) (q (q (q (q (w 0xa4444b88a2830b 0x1976041838f152a 0x20c32e88970fc9 0x4c232ec7590c2e) (w 0x2b9430b838f13f6 0x234a33ac65d0106 0x23643368763030a 0x1064259849311ee)) (q (w 0xe3426583dd08c6 0x13bc44187f50682 0x191c46b841d0fda 0x1fbc098889707a2) (w 0xe9c32e86750fca 0x16cc2288617075e 0xe7c1c7841b0106 0x1dfa0c2c30715ca))) (q (q (w 0x6160c2871b08ae 0x274a1c7c167114d 0xeb4256889506d6 0x196c3f287590106) (w 0x10ac4b643dd96f6 0x11cc1ee874b13ba 0x1ffc46f84271712 0x1f9432d844116fa)) (q (w 0xf765bd80830eb2 0xa441c684710eb9 0x2b9409883ef07fe 0x20c22083dd08a2) (w 0x2dec32d87e50eb2 0xa44237898287bb 0x20c5728131079a 0x1f941ee865b0eb2)))) (q (q (q (w 0x64438c441996f6 0x27bc548875c8837 0x75c20d442b9306 0x132430384c30506) (w 0x12544dc88750cb2 0xc941c68235068e 0x11b41ff852512da 0xf341fa80cd08c6)) (q (w 0xcf4449874b0856 0xe9c1d6813116f2 0xf7420c8ae5073e 0x20c2da85af11be) (w 0x61432d87e50eb2 0x2b5c4be418596f6 0xfd4148897c874f 0xeb409883dd87de))) (q (q (w 0x1f9432d818515ca 0x616041875916f6 0x10660b381690d49 0x1064353816b0d91) (w 0xc841e8835e8833 0x59c0b586a68837 0x115e03f815688a3 0x1142256c0e11519)) (q (w 0x5f450744ef9556 0xba448045af82f2 0x265c4bc85228b67 0x6bc34545b58aea) (w 0x6be57a84a3091a 0xfbc4d8838f12fd 0x614555832308aa 0x2b941b880831136)))))) (q (q (q (q (q (w 0xf34327438f8eb2 0x13ba30bc9f708ab 0x229c5728083075e 0xfbc09844ef871e) (w 0x6142778ae91362 0x1d641c78ae50106 0x5a44e48700830b 0x4c41d786b70106)) (q (w 0x229c5728083071e 0x20e3ac8447030a 0x106a0c2c5d50629 0x11b4206438f912e) (w 0xfbc4d8441b8c9e 0x32a277c45d088f 0x32e07d80ff04d2 0x98a2eac4d90e71))) (q (q (w 0x59c37c4647860a 0x156c3c2465b8daa 0x1e743518a368cbb 0x1dda33ac7970f26) (w 0x28dc401468b854a 0x200a351c8210fc6 0xdac1ad46b796ba 0x4244fe8a368e03)) (q (w 0x1ea43de88bf0b72 0x1e3c3d686fb0f6a 0x1fea38cc0830f76 0x1144573474b96a6) (w 0x8400e840688a3 0x132c2dd89da8043 0x1ed43d487bd0eb3 0x20c3db86fb0f5a)))) (q (q (q (w 0x1bc43ac87308ec7 0x20c39387230e5e 0x16e42dd88248eb3 0x58c0ae86a68ecb) (w 0x1b7c26589da8fcb 0x5645b186e70db6 0x19d23f6c0830eb2 0x1c743cb86f9020e)) (q (w 0x20c08584128ceb 0x1f842ac87d88fdf 0x1ddc2b087b28fff 0x21d61de8b34904b) (w 0x1b82441c5611309 0x223c480489b926a 0x2bdc39482e1115a 0x1ebc40587f71012))) (q (q (w 0x228e5558762911f 0x20c1a186050c21 0x22a60ae8702914f 0x1bec36b81590e3d) (w 0x1cbc0ae870a82b3 0x234e0b086c8915b 0x230a3f6c7ed0eb2 0x7242dc82e50ab6)) (q (w 0x1f8437f87eb0ef6 0x235e04187db0fc6 0x20c08482e50c21 0x240246fc34311b3) (w 0x1a3425b8a37057e 0x1a8442486630c82 0x20c26585bb032e 0x1eb4170874a857f))))) (q (q (q (q (w 0x197632e881e896f 0xc1c18488d704c5 0x25a23a5c2bd0fe2 0x1d2e3a588d78c2e) (w 0x1fa604187e915c1 0x11b41bb898308a5 0x15843f448e3945e 0xc1c3bd88e30fb2)) (q (w 0xb943d485bd0e96 0x1f4c2e386ff0fd6 0xaf43f884270fc6 0x197c484840c8e97) (w 0x1fcc4c289bf078a 0xaf41a181c911b2 0x156c3f448d98106 0x1c2c40f87850212))) (q (q (w 0xc1c184826311b2 0xb8415e87f1084e 0x11841dc86b8903f 0x207e40f870302d2) (w 0x109c40f83070e31 0x237a40fc2bd0fe2 0x1ed437d88d98392 0x12b446b881e91cf)) (q (w 0x239c3d6481f8e96 0x1d2c213881f0b7a 0x184240fc30904c6 0x1adc5a4834311b6) (w 0x207c41088030f7a 0xc24131874b084e 0x1d2e2e38083057a 0x207e32783ef12d1)))) (q (q (q (w 0x1d2c2e388e791c6 0x1bfc0ae87a88e97 0x1fca490c7231213 0x18143f488b902ba) (w 0x249618285bd05c2 0x22b4453c1c9114d 0x235c49248ad85c2 0xaf43f888ad04c6)) (q (w 0x24963a584271242 0x98c18288d70e31 0x1ed437d82e5114e 0x248415e87f1124a) (w 0x1eb238cc4270e96 0x1c64453c7271152 0x9ec5af47198e96 0x1c66473874b0e32))) (q (w 0x1c622fec8ab0bf9 0x1bc0be47198b8e 0xddc278833d1636 0x1c643ea44f18a12) (w 0x12e450084108e97 0x18241a181c9094e 0x22ae04188f7110e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1753274),(12,9187577560622870315190),(15,127008760782983),(16,14429577351),(17,1135039056150757441),(18,14430126215),(19,128106460790951),(23,128103306305670),(25,940873120095352185220413956147),(26,3367548648892260790728930442054176270729756678),(45,130302598029450),(48,16711950393),(53,316948317316762585062955171887),(59,932325396946477086),(65,95),(68,927837191354318991),(69,9335146994218279608473),(72,71334740848004539675189385),(81,11437814574652032737330),(85,7822248248550802792584),(86,990895282651816076),(87,76171182131344440615600298),(91,309520977762821076142776508458),(96,64383048328715367900954771),(99,8265073670418825601158),(101,7822122132917426733192),(103,69518842685763405895426071),(105,8670987639222433071242),(107,968361341193633816),(116,118211393020039),(118,963870386017198219),(124,6789217056979600720008),(144,990912328840241299),(147,1008921229322182800),(148,1099001466730233913),(150,8043492070650799120522),(151,981886983952629915),(152,123709286916303),(156,121508115734677),(161,1094501713648107550),(167,1040455773166624934),(169,986402131404865678),(172,86871888822336),(183,2028404386284037923462673126735878),(185,91819019944070),(186,94018043199622),(187,11437814574652032737318),(188,124804368777350),(189,14905419600110310195234),(190,95117554827398),(194,13614273622888107409456),(198,13208413748962376736809),(201,156547004622481810268906287430199360503818),(203,15643401989337891192891),(205,8043694749126906568850),(207,118210789040295),(209,819750800968704134),(210,1035927981128999046),(212,19084645202558914143219784659779216488306733817225387635441698),(213,163354646046384696539016463816118745096239),(215,623997044324487282064853745838),(216,136904701657257),(219,72543223806133316550246540),(222,8265109706363072823434),(223,131951059410991),(229,1058466322915647630),(231,1058458625931436205),(234,1062978718233223343),(237,837765199746654346),(238,1053944579064430763),(239,1053937981860438154),(240,1053944578930204810),(242,968389380619190406),(243,990912328102027403),(250,623988277693617491513252724884),(265,69823804979453883109982342),(270,123616834470152191827386402),(280,1049436031634735248),(287,282280554095039643588122443794),(288,282270278373146871828672757766),(293,1099011913835569335),(296,837769598330101906),(297,1089971177462849682),(298,134704335896755),(305,1425454),(312,76473561110659443088392348),(316,9335174032310597722319),(317,16175079569),(319,9335174031210683621558),(323,837771247530205330),(324,1121523866068074670),(328,127008023134415),(334,129207784603691),(338,136349642858551),(341,1116992773347090489),(343,824251650810232977),(351,20771662180298961391685178004559446075),(356,316949526648410568763380154394),(359,9335147000265996673211),(369,4505254168279410255556399132841752717999538210),(375,1139547610761617589),(399,14499591248083033849922),(405,139104597270716),(408,1139543212648169648),(410,138555109933185),(414,121510464946311),(418,17614299378252118969355661541422415882),(419,98416425255046),(420,1085496716705767594),(422,16913268865),(431,8634067138824709456076),(435,1058466873409249419),(449,16980385949),(455,8966171585845403492558),(457,616549754764057169553382670384),(467,9298280542513844240605),(474,123709286916241),(478,1008923428546789520),(479,1080987619453141136),(481,1080987070167130256),(484,120410550648986),(489,126035018231867612016033842),(494,9187559534128390643919),(501,133056611958907),(509,1094498968695120058),(518,8966135548799832473746),(524,85772108693569),(525,601709891417642993944024760466),(533,76171477315288864562888925),(534,1058469622188753101),(537,2535600817311215543840439949131810),(538,8080633257327412322444),(544,16980386013),(547,995413729444356249),(551,1135030266232520860),(552,702645114417717265),(554,1094501167718375630),(555,932332544376094859),(556,1040449725315235974),(563,194620672491619),(564,129206173704365),(565,11806479192865622130736),(567,15705358563),(568,16242229475),(569,16242262243),(573,13724936103172250435636),(574,316949526648410562715864875046),(581,8523413684433464967302),(583,127558851551271),(584,1139544861982433437),(588,1094498968963571890),(589,132505379643537),(592,133056343490679),(595,11585037196439035723823),(598,133605092483219),(602,13355929156955920621615),(603,940906974040123966614305194043),(605,38689869460746878073749542),(610,1062978718233084003),(616,8892262983769162653838),(619,307042983687456028022492430370),(624,9335174031210683580598),(625,138554707230843),(628,139104060121269),(629,9298240007368015487118),(631,1013428127953838233),(632,41875570507362069519170567786378444945),(641,73450582456316567458594962),(654,9187573052623585460403),(660,11437499272096421175334),(666,76473745654671270997672155),(667,571983915489858026226276548746),(669,118211795427475),(674,1843412),(675,9335147005214604058805),(679,9335169527061702738093),(680,1085495068646342832),(694,316949526759199144338659147832),(697,136904768422005),(712,1008926723725811846),(713,129207784603818),(727,9298240006262598221958),(729,114852565058373786924490781),(730,9187577560622265974936),(731,1945625415956480094),(738,14351864145614343323654),(739,132506252451997),(740,14315123789751604543522),(741,14942159955973048975366),(742,138554170359931),(743,15089887040847405711394),(744,7707912399355435863853073401610289),(745,3449143),(746,76473450479738995181469900),(747,3514655),(748,3547451),(749,2596457946921700691196017059119164),(751,3383583),(753,29922832695026112912244742),(754,3547423),(755,1058445978594369566),(756,3187043),(757,14942313105852063088706),(758,139104933011640),(759,9150404801458388541468),(760,1121528812259319953),(761,123154966519833),(762,1364661064025686110),(763,232756908816962640674497576974),(764,3547439),(765,9335137965575863779358),(766,4650132808924384453638279838867104348580044826),(767,138554707361915),(768,123157383315624),(769,4908922549543589407519677033611311),(770,711654509138894875),(771,3547447),(772,3383611),(773,1121528813870096557),(774,69823399119559065517736070),(775,1139531115805270173),(776,232760536037143348928926007322),(777,108203214751035348977377327),(778,3350845),(779,9187573055922389033166),(782,98967590625448),(783,3547457),(784,316949526648410567114448322582),(785,1035908187906162790),(786,1089970077414260850),(787,15052993570294320398402),(788,136905573703833),(789,1035951071811723303),(790,3023183),(792,3481935),(793,3514703),(795,1139531116543705242),(798,73752592532275843088703636),(799,3416411),(800,3514715),(802,1116972981198831736),(803,1499182),(804,1053922586415644778),(805,139104932503705),(807,126458267320526),(808,1121528813870399654),(809,3449191),(810,1121530463809020113),(813,837755302798958650),(814,1117021362663121002),(815,3416427),(817,3481963),(819,15101190301),(820,133056612221051),(821,11437526296992653131814),(823,316949526759176625790766415920),(824,316949526095008244352936173582),(825,1058432781971808286),(826,38884340952089902412651269946035716154),(827,302092432677621179267322363974),(828,287236849716500806075570118703),(832,1090000867430719627),(834,1040449725315760270),(835,2842927),(836,114363101438023),(837,1116992773347082297),(839,15975411822828426936342),(840,1909596618937516126),(841,123155906691137),(843,127008023109782),(844,37782916774043986778587184),(845,1715941834960584798),(846,1891582220428034142),(847,1035945575999725770),(848,1927611017446998110),(849,856730678146176996341057290266),(853,63145348290971402350547985950191345693),(854,12322906976431257542726),(859,9298140883638609731611),(871,684627416971264024),(878,995409880751382670),(890,8486466158589753516171),(896,1053963823470985419),(906,1139539913106628796),(907,70730646931632093585334476),(908,5111768931825396303678264219123771),(917,15101288605),(924,8707921672962785788108),(925,74960116241692341310070841),(926,837749804301860922),(928,80273610948672),(930,927840490828922958),(931,128657893843035),(932,15938563406965527789659),(933,5111768931825248716213225788129339),(935,123155101335686),(936,20771662187728113116807956206896005185),(937,98968060395688),(938,1085489020191482032),(939,1085497268139139241),(940,4868357726708844398926162876129310),(941,316949526648410569313740013594),(942,9298240006267967611082),(945,623994323983066660774645071931),(946,136355549028477),(947,129207784546474),(948,76171292834334579537576138),(949,1094495670428688586),(950,104575551798932480008347677),(952,118211392749703),(953,1094503917571096746),(958,1089999766509543502),(961,126456051982451),(963,1117024661198004336),(965,91281500151093737711550502),(966,1135043457754038391),(970,9187523481139364069520),(977,1116994974384054330),(1010,85771571175455),(1012,40377896829917973465956702211768016922),(1013,8043708243427744768027),(1014,326709956585053006364697732131140177240123),(1015,104576584816600607743238175),(1016,138553096355963),(1017,1116992773615968284),(1022,1139544310817661106),(1023,1117019165250478158),(1024,911198831170329092483483123760),(1034,136355684073591),(1035,1089997567486255182),(1038,138554170097787),(1039,623991301336489748274848841884),(1042,126456051982400),(1047,1612353544764842051),(1048,1612353544764842019),(1049,14430126151),(1050,13208413749512468447302),(1051,1139547610761879756),(1052,3383655),(1053,62871780463815627174445190),(1054,41210936217144699076994581777021935658),(1055,1117019166458388585),(1056,1058466873409683663),(1057,1094503917638443206),(1058,76470351061902905220145289),(1059,36876702132791713634959448),(1060,1860057023036440670),(1061,3481959),(1062,129206643695786),(1063,1843357),(1064,118211460325511),(1065,13577312602188029632529),(1066,116562259992721),(1067,116562125742219),(1068,11142297321521979711530),(1069,9039999100585275711690),(1070,828761847775830152),(1071,128657491705979),(1072,959382729375531144),(1073,136354878374007),(1074,8117490716677812420753),(1075,11142315338119512449038),(1076,14765441078),(1077,1094477525801844870),(1078,2535600816102142132265419658395682),(1079,37783285803524145237590064),(1080,9298276039463032791218),(1081,39216688545572550453213186462703657100),(1082,76170591772482038329360528),(1083,15033680016),(1084,132505379938511),(1085,837771247731761298),(1086,139104596893867),(1087,9335137998015416770772),(1088,16175079631),(1089,316944992623175702087767547959),(1090,1843281),(1091,3383643),(1092,138554706968699),(1093,3416379),(1094,1139544312226996437),(1095,4868357728522676066379757293109307),(1096,16711614581),(1097,2072801),(1098,1040449725382910154),(1099,15101305051),(1100,927828388952268815),(1101,123155906756752),(1102,16980386011),(1103,3481903),(1104,8117526745474831425676),(1105,5111761502069540407071013163499579),(1106,11437814556505862881302),(1107,119857371906138),(1108,981870486714064927),(1109,68626324210019681040490317638229516335),(1110,38883123883701240829875723672859664431),(1111,9150639005139001606187),(1112,828761847775830166),(1113,139103053766868),(1114,3416445),(1115,114852675792886374056296508),(1116,1116992773750186014),(1117,120410952876179),(1118,716152614697943104),(1119,136351656632384),(1120,136354475720823),(1121,316949526648410569313739948058),(1122,1139547611231699122),(1123,1094504467595583658),(1124,16644055165),(1125,132506252443860),(1126,1139547611097473208),(1127,139104933011688),(1128,16644055153),(1129,702645109115838492),(1130,16644833409),(1131,5111783787710920951873634811101340),(1132,309517351981630540618521763869),(1133,1134992872366907451),(1134,9335169527061367455956),(1135,309517351981630540618521722909),(1136,108203325499062034197168166),(1137,623995230714383414939600142492),(1138,4612231017210527318076),(1140,1094503917571063974),(1141,1085495067505434797),(1142,118211795402899),(1143,3481969),(1144,66498742345067553988214924),(1145,1135030266030686301),(1146,129206173802669),(1148,1040445877024571527),(1149,34230785256878919311625955396861419546),(1150,3449203),(1151,792727552393306248),(1152,14020088508102268911676),(1153,136351858475181),(1154,833263249520951440),(1155,3121515),(1156,113260167282719),(1157,16711614569),(1158,123155906789520),(1159,3416435),(1160,7674552679528794251400),(1161,1094503917638443174),(1162,38689869402176441069002778),(1163,136905506594969),(1164,990912328639144095),(1165,927810247950049339),(1166,995415378779332754),(1167,11474406295784888483910),(1169,1058466322848465038),(1171,1139543212648317098),(1172,123155772473409),(1173,1139544862318485724),(1174,916112505662629218849355423799),(1175,16980353243),(1176,139102919475402),(1177,828748653367836819),(1179,32644945066126123295170586),(1180,139104060407989),(1181,8855491110951476633678),(1182,126034464712438064106168349),(1183,2474746160557867147875230319001674),(1184,837755296490397713),(1185,1139543212648366256),(1186,93696104915636708130045999),(1187,11437499272096421175318),(1188,1843419),(1189,132506252443855),(1190,1058466323049865370),(1191,1080959577744744497),(1192,747786514375139103323181146126),(1193,1035926881885814886),(1194,1094495120404332698),(1195,316950432973840415854866948125),(1197,114363102093451),(1198,133605092679827),(1199,702630265642000443),(1200,15101239507),(1201,1117025214578606288),(1202,34714232176002165848896478907955065038720685539362),(1204,1135030815786959004),(1205,123709823754443),(1207,14832787660),(1209,1139547611231781052),(1210,1135043461982617789),(1211,16712007797),(1212,833265998635532440),(1213,1013428127685329041),(1214,136905574187238),(1216,8265082711147815510063),(1217,133605831188693),(1218,38689980141205272815878223),(1219,1843405),(1220,932353984919879819),(1221,959367886237016200),(1222,133605361377430),(1223,133605831123122),(1224,136904768413865),(1225,1058466322915647686),(1226,1013430326775750810),(1227,16712106153),(1228,120410617782426),(1229,9298276039463032750258),(1230,139104597278893),(1231,9298244509318241820880),(1232,13356005721448725102666),(1233,7933045807683017572498),(1234,136902553567369),(1235,1121528813870252208),(1236,132506252378321),(1237,931042135182654066981213962281),(1238,101714490368134),(1240,118211594150041),(1241,8966176093294126874830),(1242,15906644180),(1243,61057026490673648194666635),(1244,13208413754460270772294),(1245,1085494518957400233),(1246,9187577560622870356153),(1247,1873567821918552158),(1248,316950433490457350055968620636),(1249,124524082349806706056069180),(1250,1121528814205984976),(1251,16980353181),(1252,15101239453),(1253,139104395567261),(1254,15101296721),(1255,114363102478471),(1256,932356186828890247),(1258,108203214805083494590242854),(1259,1121529913046130869),(1260,1058466322848104590),(1263,136905574195431),(1264,1139547611231781084),(1265,15101231311),(1266,8634058125577939419334),(1267,9298244509318241714380),(1268,7674534665130284777607),(1269,981899631557959818),(1270,896342341883292443312474710090),(1271,9298276039463033012434),(1272,13208918160367315337286),(1273,1035946125620854918),(1274,614090803558139169737283010694),(1275,1121529914053157077),(1276,8117274542246028501131),(1277,1094501717474189519),(1278,1562819447629987934),(1279,9003105606939157643476),(1281,1053937981860438159),(1282,8707921672960638042284),(1283,139104060317884),(1284,1013431422797439006),(1285,76171514199766513923891408),(1286,1008919575893254225),(1288,1089990971021230278),(1289,118210789040281),(1290,133605092925590),(1291,76171477315286115515269330),(1292,1094504467595583690),(1293,1139544311555875029),(1294,1117019162029252638),(1295,1085496717980950733),(1296,7674768884196946591880),(1297,139104396091604),(1298,14429634631),(1299,1139544862318485723),(1300,9150639029324163661929),(1301,8966104026352293486731),(1302,1067481768171782315),(1303,73450951463264434129682638),(1304,127008022642823),(1305,1094498969366208720),(1306,96718677800186443045756969),(1307,12765628834750780792858),(1308,16175079636),(1309,14832853149),(1310,127008022716551),(1311,118210788843655),(1312,1139547611097555113),(1313,8560329705972183711912),(1314,1139544862318362829),(1315,9298280542513911357651),(1316,1085496717980852429),(1317,1135044011537268957),(1318,9298280542513911357661),(1319,1121528813870399662),(1320,1139547609687875765),(1321,316949526648509678744729534546),(1322,1139540462862180509),(1323,1139539913106366621),(1324,122407096840672632358789126),(1325,797232803033186448),(1326,13577348635934797389872),(1327,132502963200081),(1328,12416606363),(1329,1121528814205984944),(1330,711654512695713822),(1331,1121529911972421813),(1332,126458267287635),(1333,1139544862318100653),(1334,9335174031211086176467),(1335,1843293),(1336,129206845038795),(1337,98967926169768),(1338,1139547611030405333),(1339,1058459725174284427),(1340,127243944051481690294075442),(1341,120410080518298),(1342,114363102224523),(1343,1058470171206344843),(1344,7018293144695921301700897181007898),(1345,9150679567226556440774),(1346,1058460275534078091),(1347,1121529913046376658),(1348,1121529913046393045),(1349,1058460275534569670),(1350,133605092409491),(1351,1085495067505270953),(1352,14832787659),(1355,9335169527061703000269),(1356,136904768299161),(1357,136904701190297),(1358,819752450638798982),(1359,15906537681),(1360,716158662482223246),(1361,16980386000),(1362,139103322202320),(1363,139104932520117),(1364,128105185681579),(1365,15101304989),(1366,15101198493),(1367,932356186829086859),(1368,7674741834561635860620),(1369,139102986313901),(1370,109412288162616967747461162),(1371,124806650757288),(1372,1085497266528559277),(1373,9150670554528803848397),(1374,123155906789441),(1375,118211594117267),(1376,1121530463809020081),(1377,1139547610761887925),(1378,139102919475354),(1379,133055940870267),(1380,8375664068916520566918),(1381,120410752016587),(1382,118210788909194),(1383,9298262518768210755740),(1384,73148498570861901959028942),(1385,1089971175985963038),(1386,98967590600871),(1388,930969599633477189230731780152),(1389,133605361377415),(1390,711654507393826841),(1391,7932924197298468274200),(1393,130304208887976),(1397,123709890977996),(1398,1053941280395296874),(1399,886400735683243987683269599279),(1400,8486430115490425069607),(1401,981870484633411611),(1404,132505379938449),(1405,9335174027362258354361),(1406,2596450522304111578331673136586794),(1407,1085495067438088337),(1408,123155906756673),(1409,1117012566570098778),(1410,968367938397724810),(1411,9187311814154826997899),(1412,134705208270977),(1413,5111721883152100232445456947511441),(1414,136905372786872),(1415,133055269232695),(1416,792357796324009019919118565424),(1417,1080965627274182828),(1418,136355549028417),(1419,837769598330101899),(1420,9187406391946964574286),(1421,1067467472507117710),(1422,846763051944345693),(1423,6936682921528617214091),(1424,15101190289),(1425,2596450522303779365801560658665499),(1426,15100780689),(1427,14361829407),(1428,66800715464475091397607563),(1429,15101231249),(1430,1121529914053157068),(1431,123709823811791),(1432,1139547611231649980),(1433,113643491687329515422146616),(1434,9298167940976811344081),(1435,8855491099955487432747),(1436,896341737088814160764230697007),(1437,133055538217083),(1438,981886983549706264),(1439,1035927980054863896),(1440,63143441561285572801942744025963020348),(1441,76473745663672969002844328),(1442,76473450479738993235148974),(1443,1058470170803527819),(1444,9298212957725321977899),(1445,981897980947685454),(1446,2596450523211359430959640590614584),(1447,7674777874904198037638),(1448,2596457951153826611661244591751260),(1450,53198934853679317580349574),(1451,8633778846318163615771),(1452,1053965466496540781),(1453,1089973374606598168),(1456,1134993977985957913),(1458,15101288593),(1459,1094501167986827470),(1460,128657894359163),(1461,981871590654828571),(1462,936862535571259531),(1463,1139531116342124698),(1464,6125867102185684126416274194628622),(1465,1085484072322023622),(1466,1085496716705276043),(1467,76171292771278136769462476),(1468,8966131047950527881366),(1471,1094498968694874259),(1473,1121529913986040021),(1475,5608467799828595220511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5441288261163d 0x260c201852502f2 0xcf41f783f707ea 0x113c27883710896) (w 0x4a21fbc307095a 0xc542cb82970a5a 0x1a342e886190d1a 0x109c43a88091156)) (q (w 0xb841a682bd0fe2 0x1cec06c88b08253 0xa5c29685750556 0x186434683150b2e) (w 0x1746455880889e3 0x844117822d09e2 0x109c183812907ee 0x1c641a6844f0fe2))) (q (q (w 0xaf418482630e96 0x2124278412985c2 0x844117822d016e 0x1fda1fbc08305c2) (w 0x277a094c7190252 0x4a43d744f18a82 0x17cc37041298e32 0x14140f482308be7)) (q (w 0x112c1bb84c30a12 0x106a118c3ef1522 0xfdc3c0441b895a 0x8c426185090382) (w 0x112c1b8837706d6 0x98c183841b07de 0xaf43f884270612 0x4a438c834d089e)))) (q (q (q (w 0x8442b08afc8463 0x130c28487b30382 0x112c1b88377145e 0x1ddc20d83ef1522) (w 0x1fc41848263060e 0x20c38c834d057a 0x2042094c1290462 0x4a609482318e32)) (q (w 0x100c24380d50819 0x4a443b43f787fe 0x17d4103441b8e32 0x17d604181910ac2) (w 0x4a638c81290e51 0x14941b883ef0895 0x8d429684c90a12 0xb142cb85990456))) (q (q (w 0x7242ec868d04c6 0x28dc3088643110e 0x109c404810b0686 0x20c1a682bd0fe2) (w 0x1c643ea841b0252 0x6c19b441b85c2 0x1eba39dc40701fe 0x1c643fb841b0e32)) (q (w 0x11b41bb8b768837 0x18242fe474b945e 0x1cea2fec6190c36 0x203c3c082b301be) (w 0x201c37085590ac2 0x4a408581610fd2 0xaf43f8842705c2 0x1c6420d874b069a))))) (q (q (q (q (w 0x1d52094c7190f5e 0x4a43fb441b86e2 0x15644fe41298e32 0x282c4fb8b348c13) (w 0x1c661b88aba8c37 0x112c39dc3ef0c9d 0x106a3aac74b0e32 0xfda43ac36b08d2)) (q (w 0x15843bf43f787de 0x22c625489908eff 0x2d02094c1290461 0x1ed2118c7a905c2) (w 0x18fc3f48a3705c2 0xafa473c083137e 0x1edc3da82bf8686 0x1c3415f870a91ef))) (q (q (w 0x10fc59583be857f 0x239c08482bf0886 0x1d944df88b50462 0x109c15e87f10252) (w 0xc1c3bd43bf8106 0x110e39187e10ab6 0x132c4ab8aab0fe5 0x1d943c3865d0686)) (q (w 0x110c183865d8106 0x1d621dfc129077e 0xefe09483bf1556 0x110e3f488e71235) (w 0x8fc1fa82570aa9 0x8d405483c50a4a 0xb1c16287ef038a 0x187c2ec8887146a)))) (q (q (q (w 0xb842ad86950d1a 0x1f6c3d487e10462 0x143421387d70fba 0x191a054c10b0eca) (w 0x51c5558427115a 0x110c054865d1146 0x1fc421383bf0216 0x2a60948765057a)) (q (w 0xc1c3938aab1151 0x12dc34688491606 0x1fc421380a90f5a 0x20c0948765057a) (w 0x2024265880a8153 0x23dc1708599047f 0x26fc45a8231077f 0x20c3b282bd0fe2))) (q (q (w 0x223c18388c08887 0x2a43fb84270886 0x4243f440a98252 0x2aac37f444385ca) (w 0x176a25bc4270886 0x27bc3ae83c50682 0x28bc23684c91306 0x1ea417084b70ffe)) (q (w 0x1d9415e87f1084e 0x2aac38644b78106 0x4a43b284270886 0x178a2aac2bd0fe2) (w 0x20d424186f7032a 0x135429c8327060e 0x1254087810d0c0a 0x1fa42cc859712ca)))))) (q (q (q (q (q (w 0x1bf41708a350e12 0x1bec47187070de6 0x109c22180a9096e 0x26fc45a85b70c3e) (w 0x4a43b2869d0ca6 0x20c2aa82bd0fe2 0x2aac38844b79556 0x1fc42138443096e)) (q (w 0x12de0948765057a 0x1ecc183815d0ce5 0x156447188630e12 0x17f22aac0a9096e) (w 0x2aac2aa45db8106 0xc1c0ae87348aab 0x12dc471871110c6 0x12de2aa87bb0152))) (q (q (w 0x12da2aacb250d89 0x1d0c1a244b79556 0x1e040ca88e0868b 0x10cc0bd832714b2) (w 0xd1440384951062 0x193c1e284110632 0x14e423c810f060e 0x1ca404184d309aa)) (q (w 0x28d43d7410f8216 0x16642cb880b021e 0x18fc2db861f0fd2 0x1a7432989bf116a) (w 0xb843d7410f8106 0x201a087c10f032b 0xaf43f8810f0ab2 0x12dc3a5880f0eca)))) (q (q (q (w 0x2a42588129084e 0xd16236842a821f 0x4a41a28aab103d 0x2a608780a90fee) (w 0x20c4df88b5077d 0x22d411882bf1556 0x1fc421389bf0886 0x43e0418129057a)) (q (w 0x43c4718aab0e95 0xafe296897c8463 0x25f41a2c5190eb9 0x193c1e284110682) (w 0x1fc44df863f084e 0x2a4118810f057a 0x1f6a087c0830252 0x237a118c7dd11f6))) (q (q (w 0xaf440d870d166e 0x8640308b10877f 0xb842ed8231077e 0x2404455868c80c3) (w 0x1fac385870d0463 0x228c17080610212 0xaf43f8842711c6 0x4a418482631556)) (q (w 0x57437f40618152 0xfdc4b443bf8eb2 0x2b3c15e85710fda 0xefc4568263060a) (w 0x4a421388e31146 0x18655580610152 0x2c4414b8b590725 0xa5c1c943bf8432))))) (q (q (q (q (w 0x1f743d482190d32 0x174430c43939276 0xc24131880b077e 0x1edc11887b4877f) (w 0xc241318393077e 0x223c15e87f1032a 0x4a421380610e96 0x15843bd40618152)) (q (w 0x15843c242318fb2 0x2e0c4b443939026 0x2a403083bf8252 0xb8441243f79556) (w 0xa1e05982868867 0x10441a183450725 0x14b42cb868d110e 0x25f404183c5084e))) (q (q (w 0x2a409482bd0fe2 0x193c1f7844b06d6 0x1841fb83070462 0x43c1838433021e) (w 0xd14327410f80c2 0x223c1fa844b06d6 0x4a403083f7021e 0x184054897d084e)) (q (w 0x16f43db40618252 0x4a4030810f8b76 0x15c4243852080c3 0xfbc1fa834587fe) (w 0xfdc555896887ef 0xefc03087f70152 0x27a2054caab0152 0x2a43fb43bf8042)))) (q (q (q (w 0xfdc4b4406180c2 0x10ce26487388153 0x98c18280a90f19 0x18fc30889bf1692) (w 0x236c41086a30686 0x1fc421388e30d6e 0x170c3f18803057a 0x20c0948061104e)) (q (w 0x1843de88111556 0x1844088aab103e 0x2a60ae88d280c3 0x2682094cb010f5d) (w 0x1dfc3fc44b78686 0x17460b386da8a73 0x1eda2edc1690d71 0x1822f1c8d1162a))) (q (q (w 0x42438245fd8882 0x26fc31f8a370c23 0x23043fb88090106 0xaf442f87d5060e) (w 0x271c2fe842711aa 0x271c030464780c2 0x19ce55e87ae8cbb 0x14aa2fec6470bfa)) (q (w 0x191e201840d0166 0x3ea2fec65d0bf9 0x113232ec0bf01aa 0x28bc23683771436) (w 0x1a662c687ee8d2b 0x193c38c83ef0899 0x1ade26c8a2f0882 0x1db234ac4410d29))))))) (q (q (q (q (q (q (w 0x203c38288070c12 0xf1422080830b1a 0x18434a84270c9e 0x182603089c70bfa) (w 0x23542f184450d6d 0x1c0c1da85da8bc7 0x1fdc21e844508c2 0x17f42f186090f5a)) (q (w 0x86418a443d80c2 0x99c06c82b8888b 0x1ff42438271080e 0x17b4183887b118a) (w 0x12b429e89970ae2 0xc1c43d85228bb7 0x14f425685db08de 0x110415e86730bda))) (q (q (w 0x1844e38061087a 0x178e29e89bc8bb7 0x2a4413388f505f5 0x14f415e844104e2) (w 0x1eba2fec3ef0bda 0x271c2fe46098be6 0x17b42ed85e30c9e 0x1cb2030c061087a)) (q (w 0x10f639a87311372 0x1eba2edc3090ce5 0x1ef22f1c70502ce 0x1706464882d0b82) (w 0x1bec38f893d137d 0x20c3d488bf0f6a 0x1a564b4844e8bfb 0xc0c3c784510d61)))) (q (q (q (w 0x7c428340eb81d6 0x224026805d03f2 0x19d418082d305a2 0xe7c1dc80eb1362) (w 0xc9424389e7051e 0xffc32783470166 0x260c19e85250806 0x1a5419083ef07ea)) (q (w 0x113c3808061084e 0x22632d878e80bb 0x5640548add0d95 0x22e434d85b28153) (w 0x57439b872f0e62 0x14b44f640eb8106 0x26fc5a889850cbe 0x1c2c3f9870d0686))) (q (q (w 0x17f407587130dfe 0x16ca075c0830b82 0x1e3c3cf84b7120e 0x1e4c3ce87a50df2) (w 0x92c18180ea82b3 0xfd44c1846302b2 0x173402e869507de 0x1a5202ec061084e)) (q (w 0x17602e88e30e76 0x1e5c0ae83030e4d 0x1743d6870300c2 0x17446b844e80bb) (w 0x25a41fb8b8281d7 0x176227805d01d6 0x22643d985f50eed 0x566555879881d7))))) (q (q (q (q (w 0xc040fcc06100ba 0x1b4419838a8497 0x18c41e283030e52 0x23041a18691130a) (w 0xd3421387d51012 0x20c1318aab0f32 0x17412580610b9a 0x174555879905fe)) (q (w 0x186c3fb828f80c2 0x1e6219ec05d1556 0x11bc4c180611472 0x220c3c043f7867a) (w 0x1f545348809100e 0x171c1a68427089f 0xfdc17f833d00ba 0xcf42e387f6867b))) (q (q (w 0x45c0bc433d80ba 0x12dc483890087ef 0x114640888091016 0x45c0efc1df05ad) (w 0x2adc54d89a30012 0x354564813a896f 0x12dc0bf82b901ea 0xfd428d844b06f2)) (q (w 0x121c18183450aee 0x100c01283ff05fe 0x2aac125879914ce 0x3d6147806100ba) (w 0x21da1a2c11b07ed 0x101a00bc017012e 0x15d42438ab7160e 0xc0c0e68571132e)))) (q (q (q (w 0xd161a2817905ae 0x28f45188021002d 0x8fe11f8810802f 0xdc41bc80170689) (w 0xfbc28f85190896 0x2aac3cc80f507b6 0x3d6030805d051e 0x1f54213846308a1)) (q (w 0x17455580f505b2 0x2aac3ea40f5867a 0x13e4316838a868b 0xa242458493064a) (w 0x8fc1a1821900da 0x20243d7880b0e52 0xc0c0418263069a 0x5c5558799068a))) (q (q (w 0xbfc555837906e2 0x260c2258aab0f32 0xa3c555824b01ea 0x5e19e805d00c2) (w 0x17400b8aab0fed 0x3d6555805c802f 0x8e08780230f79 0x5c07a8427089e)) (q (w 0x1740ac82ff067a 0x3d43fb401780c2 0x75200bc017021f 0x20420acc37706d6) (w 0xc0c39b42898afe 0x5c07a8754851f 0x644067872c867b 0x1a742e9862104fa)))))) (q (q (q (q (q (w 0x218c15587810106 0x1ddc3458944819f 0x1a742e980cf0f66 0xca067c08310c6) (w 0x33c408824105ce 0x218c19a89bf116a 0x165c40840338106 0xc64120825904b6)) (q (w 0x20c59140cf806e 0x10f441e80cf0542 0xcc5828407064a 0x16bc18c80370022) (w 0xf141ed84110826 0x18fc131850d0c9e 0x1a7432989bf116a 0x70443183350f02))) (q (q (w 0x130c23181d90106 0xce18184270856 0x6440e084c50901 0x1eec3bb80eb092a) (w 0x194c01987b70f66 0x98c43183350d3a 0xdac14480830606 0x18439d844b06ee)) (q (w 0xcf400b874b03f2 0x7e417f824b01ea 0x193c42d897c8067 0x15d41348b0a819f) (w 0xb5452d861d0a82 0x73c26184a9059a 0xddc1b8841b0a0a 0x33c225815906d6)))) (q (q (q (w 0xdac1bb803300ba 0x1d2c39d844b03f2 0x5e087801701ea 0x5a019c15d0e39) (w 0x1843cc805d8882 0x33e181867280c3 0x5c4e3805d00c2 0x17655b8b42802f)) (q (w 0x21da030c4a90a09 0x1f9453240eb812a 0x43e23083b901eb 0x5c327873b15a1) (w 0x536041814c82b3 0x10420e7c0830829 0x20c20b41f98106 0x92e04183868483))) (q (q (w 0xe12144c0830711 0x20c1c542d58106 0xcd6041862085cf 0x1d4219ec0831091) (w 0x20c2db43458106 0xe16041869c86f3 0x1a821c3c083137d 0x20c34843898106)) (q (w 0xb2604182c88717 0x12ea1fbc0830d55 0x20c52944118106 0x105604188468827) (w 0x270220bc0830bed 0x20c472442b8106 0x113e041875a887b 0x1aa0cbc083032d))))) (q (q (q (q (w 0x20c437406b8106 0x11f6041847c88a3 0x19c225bc0830e91 0x20c46144bb8106) (w 0x146e0418914898b 0x2d422dbc0831699 0x20c2b645c78106 0x17d60418a808adb)) (q (w 0x562041c0830cdd 0x5a43dc45f7912e 0x213c38783b90d86 0x16f43fa45fd88c2) (w 0xa1443d461b8f56 0x18760af86b2850b 0xfbc2ba89790a49 0x185c30d46218a7e))) (q (q (w 0x17f423083ad1352 0x185e22e84410bfb 0x1ce2337c0091345 0xd821d9c3b309fe) (w 0xe6c1cc83390cde 0x19be10782628673 0x1c3a22cc02108b1 0x19d64068671909e)) (q (w 0x151622e83ef0a89 0x2032348c04f0279 0x1a5658789b10a8a 0x20343618b250e1d) (w 0x1a54569816302ba 0xae234ac2730f72 0x72420b426b84d6 0x59c33a469b8686)))) (q (q (q (w 0x19d634a86eb0f72 0x1ee4399815d0ce1 0x19d418387888ce3 0x151420146718ce2) (w 0x38c476454581be 0x1a5603682888ceb 0x15d414a82ff04a9 0xa562738ab884ab)) (q (w 0x203234ec54913bd 0xb6c18a46718ce2 0x71c2e5817b0532 0x80c0c4818f0386) (w 0x5ee30f85f9040a 0x6260a685e506f1 0x20320e1c45d1019 0x2aac38741c78882))) (q (q (w 0x1b0c3dc880d02d2 0xa6603989108407 0xa8429685751051 0x1a342358597052e) (w 0x8641bc833d0c3e 0x1e243d088890ede 0x1ccc18383030612 0x2c94387815d05d2)) (q (w 0x16f4213880d0ce2 0x80c3dc81c71056 0x71c13d8822838f 0x22820e3c203101a) (w 0x71c0e14203809e 0x71e18482628387 0xb6e02781130279 0xb222cbc181095d)))))))) (q (q (q (q (q (q (q (w 0x56c35945bd8392 0x18b6316824a8b97 0xa6e14d82a309ad 0x24fa151c4e90ae9) (w 0xd72350c5ad0b56 0x293439d46ab86d6 0x186c1d689a908ba 0x17041a685fd0a1a)) (q (w 0xfc02d40238046 0x118202dc3990132 0x2d3a011c34d0046 0x2662248141015a) (w 0x1e640d5829b0cf1 0x1b5c18383030eee 0x1e9c3d987b50f72 0x13d42c787b10e7e))) (q (q (w 0x8c49381e306c6 0xa7c30140ad88e2 0x1b8418383030f02 0x2640558877015a) (w 0x98c14a81f1124e 0xb4300822503d2 0x14b458488510646 0x15d443c84a908e2)) (q (w 0x23342f68577161a 0x26610880230ac6 0x2354055c4411295 0x13a430040ad8046) (w 0x2ac0da832309ca 0x6ae05680990046 0x15bc0d582950b45 0x8c19184e50a0a)))) (q (q (q (w 0x266056809910f2 0x21e404c8a230a11 0x170c3d740998046 0x4c455141ab9016) (w 0x26604c80230356 0xa6e01188930355 0xffc14a838d11e9 0x13a41f785a30c02)) (q (w 0x265c05584d91256 0x2b401185490aea 0x26c4185434d8536 0xe4401382b9041e) (w 0xfbc20183ff0516 0x7bc17982950ae2 0x15d4133860103d6 0x2b40558549132e))) (q (q (w 0x139c2d080230536 0x265c05582670c02 0xa6c05685490aea 0x16921b1c0230132) (w 0xa6c056854907de 0x247c4a343918046 0x2024406878108ca 0xce2224c5ad100e)) (q (w 0x1804583864b010a 0xc0427f8303125e 0x1e642d185a514d6 0x124c4cb80230892) (w 0x3342ba82970ae2 0xffc01283250516 0x286c1b183910806 0x1a742ba834d08de))))) (q (q (q (q (w 0xa6c05680ab0a92 0x1f9c01180990642 0x2ae2548a8e8133 0x14244d384e50e2d) (w 0x99c30040ad8662 0x2bea145c023052a 0x26219cc0ad0a02 0xa5430040999102)) (q (w 0xd3601185a71272 0xa2a04cc0990535 0x2d5a1b1c8d50156 0x15d21c8c7fb094e) (w 0x180458485a506c6 0x6ac2f8834d09ce 0x8c04c845f11aa 0xec41d781aa869b))) (q (q (w 0x24bc01143638132 0x18045848ac08893 0xd8c22480ad045a 0x6ac04c85f10046) (w 0x76c49344a791aa 0x1bd41b5847106c2 0x13a4177869f0bda 0x180458489df094e)) (q (w 0x1124056822d0456 0x17c41b1834d0046 0x129e46a80990356 0x8b43008b090545) (w 0x17c41b180230a12 0xa8e46a80990356 0x280c09682d70615 0x100c03d807300f2)))) (q (q (q (w 0x1404156825f00b6 0x15d432589a507de 0x18044f283230ae2 0x139426c859f0b36) (w 0x24bc4e382a309ce 0xd8c1a68023094e 0x235404c81ab0be2 0x1f5404cc36308c2)) (q (w 0x1804158887a8547 0x2314290825f0176 0x1aea158c8d50046 0xd8e151834d80ce) (w 0x2d1416381c91011 0x6ac01185ab05b2 0x18020fdc79903f6 0x8c11282291586))) (q (q (w 0x1a2a0d5c1ab11aa 0xc2404342298556 0x277c327408782ae 0x8c44988d48557) (w 0x8c44987e6894f 0x193c50389c489ff 0x26401182ab0b3a 0x182c57c89048b83)) (q (w 0x193c4e28b0d14c6 0xaac2a483090b4e 0x17062e080230132 0x13fc15585491446) (w 0xa6c04c8023094e 0x241ae44ff878a 0xc0c14288750986 0x1d4c26c892b10fa)))))) (q (q (q (q (q (w 0x128c292846f04be 0x233c29e85210952 0x8c30b880d0bda 0x224c01145c38132) (w 0xa5424d81268bfb 0x24e42d3854905f6 0x49e04c80230b42 0x49c27284d906bd)) (q (w 0x10742108919022a 0x15e2093c0230132 0xd7e0118b0909d2 0xa6c011892f024d) (w 0xf2c3f3412791aa 0x8c14d84e50646 0xdc0c9441d824e 0xb0c24084b9014e))) (q (q (w 0x1764425866303f6 0x72418b867d0cf6 0x1e6413186770a22 0xbcc184846503c6) (w 0x14b4404860105b2 0x287c49c85a7101a 0x29b42388807148a 0x12a42518837125e)) (q (w 0x23542d685ab0926 0x141a01bc023100a 0x8c21b85a703de 0x29e01188d5106e) (w 0x6ac125836304c5 0x1414283839f15f2 0x183c33d83410c62 0x14b42a482fb0a2a)))) (q (q (q (w 0x8f422485a10b4e 0x29c30088b10f02 0xd7c2d685ab0f32 0x107401b88cf101a) (w 0x235414d84ff024e 0x141201bc3030046 0x23542b8859d140e 0x2be43ca40a78046)) (q (w 0x16842d3854903de 0x141428381ab0046 0x29e46a829b014e 0x1524093cad107bd) (w 0x26401189e10b42 0xa6c05384a3006e 0xa2c4b9419391aa 0xc8c1b881270bda))) (q (q (w 0x12a4251819307de 0xa6c04c8023014e 0x17b2053c03711aa 0x64e46a80230562) (w 0x20bc120832914b1 0x190433f847f1062 0x1984332847b0ca6 0x203423284b30d42)) (q (w 0x95c52887990326 0x11bc1f3854907de 0x128c1918601100e 0x16b42d584930952) (w 0x158c14d80230b1e 0x64e404834311aa 0xd0c23289770d41 0x8c46a88cf101a))))) (q (q (q (q (w 0x201c34e83228357 0x136440481930356 0x29c26484e709ca 0x235427f829b0046) (w 0x293a053c0370fee 0x64e26c84730612 0x6d430081ef140d 0x15dc0c989c514c6)) (q (w 0x8c4ef84a30a96 0x235405385c30a1a 0x1f9a0c9c29b006e 0xa6c46a80a70b82) (w 0x14b415587e68357 0x20241a184650d42 0x201c0d584c909b2 0x1fdc05385c30326))) (q (q (w 0x26401188d5006e 0x8c44984ff0536 0x2664d489c4806f 0x2952053c4d90a69) (w 0x12a454c419389ce 0x6c452084728357 0x4a20fdc4a9119e 0x129c01b829b0356)) (q (w 0x8a12bc0231126 0xdc2fe8673138e 0x64c32586008517 0x17f433981290516) (w 0x129c01b829b0046 0x1a7404c403784ae 0xdc44982a28133 0x2643ea40238046)))) (q (q (q (w 0x152c0fd874509ce 0x288c4e2403793be 0xde34e803710f2 0x2ac2a5894b0c01) (w 0x15dc2b884e70b36 0x1a2425940998a0a 0xe1c329865f08fe 0x160c2ae8465070a)) (q (w 0x2bb44a988c50c4a 0x139c26c8ab70ea6 0x12a424980230992 0x224c30040ab8132) (w 0xae20fdc0990952 0x15242ba85a9088e 0x1bd41a583070646 0x21da12bc07f0732))) (q (q (w 0x15bc2d4828b8882 0xd2c145837c8537 0xa6c2ba85490646 0x95c28481f1045a) (w 0x12a405581fb052a 0x5f60fd817d0132 0x2161b580850731 0x169c2a48323060e)) (q (w 0x1dd212bc0090b46 0xa2e4a8879b0976 0x152414dc6dd0645 0xa2c02f85a30b4e) (w 0x8c1f5838b113e 0x95c13184a10422 0x249c112822d02fa 0x7a414a897308e2))))))) (q (q (q (q (q (q (w 0x95e055850903f6 0x152418180850645 0x2412b85a30b4e 0x1424112822d02fa) (w 0x21605581fb052a 0x1524191836b139d 0xa5404285a30b4e 0x77a042c0ab03f6)) (q (w 0x100c1818b07025a 0x9c41f78301015a 0x271c22084d90a02 0x26452882ef125e) (w 0x15d4133825f0306 0x2ce2055c0850a96 0x16c1c3865f0be6 0x2a4184815504c6))) (q (q (w 0x11041f780ad0806 0x8c2d2892f138e 0x15d415684a104ce 0xc8c28084c90a96) (w 0x2ac26c83eb09ca 0x264042864b005e 0xcac19c885109d2 0x2142a5857504ce)) (q (w 0x1104138405b8132 0x16c5988621138e 0x15d413382ad0656 0x12a4042854b0c96) (w 0x24bc090405b8132 0xdc02d40858646 0x12a43ab857880b7 0x2ae49487ae8133)))) (q (q (q (w 0xeb430082670ae9 0x2662cf859d0132 0xeb404c82f90155 0x195450340998762) (w 0x168204cc09904f2 0x16c04c82790caa 0x12fc1b4873880b7 0x2b649785a08133)) (q (w 0x1b6c0b384910dfd 0x1d1427385750566 0x11f2090c8b1154e 0xd9426b82150316) (w 0x197c0e484b50972 0x29c3e9412d870e 0x29e3ef877d0b0a 0x249c43a81eb0b4d))) (q (q (w 0xc143b0417d89ce 0x23f42898239025a 0x11943a18793070a 0x5f43ed82ff0fbe) (w 0x13d42c78323014e 0x2a9c3a281e30fb2 0x11c42a4852d1162 0x1ea4090853d102e)) (q (w 0x48602d8023006e 0xc9406684050fa1 0x124c14b847f066a 0xe1432985710aea) (w 0x144c28b852d078a 0xe1447e87d9047a 0xdc09082310ef6 0x1f52096c02300b6))))) (q (q (q (q (w 0x62e02d817d885e 0x12a42bc8b190ba1 0xbcc17a87450dfe 0x10120efc5a514a2) (w 0x124c192857702ee 0x1d8457884810822 0x174c3ec87d10602 0x4b43c983850ca6)) (q (w 0x8c2968413078a 0x4843bd80370462 0x1f520bbc05b0fbe 0x5dc0ef81e38882) (w 0x1ea43ef812d0f26 0xbcc128412d80b6 0x192c58c80bb14d6 0x14f42da85210a46))) (q (q (w 0x2ee02d81210bda 0x2ec3ef84650259 0x16c3ec84b108de 0x62c355412d806e) (w 0x136425f804b1256 0x16c09687db124e 0x5f60be86aa82ef 0x1d14254887f0fa9)) (q (w 0x15240be85a703d6 0x12fc02581770a96 0x4b43ed84d9124e 0x78c4f0417780b6) (w 0x1f6c26c817708e2 0x4b601b805b025a 0x2d2a053c4e1014d 0x13a40568ab705e6)))) (q (q (q (w 0x29042f6853d12e6 0x48426c80a708e2 0x29e096803700b6 0x29c23780bb0ef9) (w 0xde01b805b025a 0x110a02dc8ef0715 0xf4c1c340ad8852 0x486036814c8177)) (q (w 0x1c92096c3b10a11 0x1eac59380130606 0x1641db809e8027 0x5f605f813c82ef) (w 0x62e0c081830465 0x77e2b8826b0aed 0x270a0f1c6630715 0x15f426585bb067a))) (q (q (w 0x856319838883f7 0x4a118c3430481 0x14bc215423381ca 0x58c3db42398af6) (w 0xe1a12bc7310d82 0x574386425f8046 0x78e0f184b884d7 0x9c6385815d0f69)) (q (w 0xb2213cc68f06f1 0x1aa2151c55f047a 0x1f220b0c6a502c2 0xaae18c831d0966) (w 0x782156c55d0ce1 0x83c53e81ed097a 0x4b41cc839b004e 0xc14115807b15fe)))))) (q (q (q (q (q (w 0x18b427d40278762 0x7b61b48a2083c3 0x3ea158c9c90775 0x227456342b98052) (w 0x45c09d42c99676 0xbee1818b3a85df 0xca645383830fed 0x138a195c06d05cd)) (q (w 0x70c2c282fb0652 0xca6073801285f7 0xe22028c05116a9 0xfc41f143398046) (w 0x130a1b1c57506bf 0x46c348436586a2 0x202a1dbc67310ee 0xc02843d3941a))) (q (q (w 0xe2640e838880a3 0x1c121f5c58d0fed 0x202440887d511b2 0x101647987990fee) (w 0xe6a20ec3a50511 0x4f2214c39d06d2 0x38c204442b8206 0x2022071c32d07b6)) (q (w 0x160c2ff8669113a 0xc0451644098386 0x2dbc339444385ae 0x207444e885e888f) (w 0x164191444996d2 0x169c221842288f7 0x108e17a811f0876 0x3d437d85cb0e3d)))) (q (q (q (w 0x108c44e80ce8887 0x1d1c3fb40cf8892 0x33e06788930847 0x1126404857d1021) (w 0x2ad221bc437152d 0x5fc02844818b12 0x12462ac85b680a3 0x171a11cc5570471)) (q (w 0x16fc04144a18b76 0x2b62bf80ac8107 0x1242253c55911c1 0x158457744918b7e) (w 0x8e62dc8238896b 0xac21d9c3ad0765 0x252422442b18642 0x1e42067c0cf0b9a))) (q (q (w 0x2b32224c7c90b16 0x84c0a7832d0006 0x7e40818b1c8973 0x16043cc44d78482) (w 0xda41ad44e19022 0x10402283c886d3 0x13a6143852489c7 0x2642848aa90a09)) (q (w 0x51227ac76709b6 0x4be099812f0076 0x8c20fac1f5027d 0x2c5c0ed42318216) (w 0xf6c127852a89ff 0x4ce0208132849f 0x19ca0a5c14b0495 0x15843cd424b8282))))) (q (q (q (q (w 0x7dc4f045018eea 0x6e428245119662 0x35405e41b98a12 0x1be417487a4817b) (w 0x4bc09f453591b6 0x117422085cc825f 0x2b8c26344238846 0xb24444454b897e)) (q (w 0x24bc22083ea8593 0x28aa2b1c4410f32 0x158c270457986b2 0x13862b187f1112e) (w 0x6c623681b10a95 0x62030c4db00c1 0x14aa00cc54113ae 0x10841a380b102f2))) (q (q (w 0xf5c01283590806 0x207400983478ed6 0x158e16484e10fe2 0x1e622c1c0190a95) (w 0x14f44cb43eb87d6 0x167616485630b0b 0x167402e82670bd9 0x13842b185111662)) (q (w 0x39c56f44e18592 0xc8c27285a68ac7 0x2fc177459d938e 0xed41dc82b085df) (w 0x1dc43b459f88c2 0x38c237852a8b4b 0x2ab2071c24d07b6 0x3d40b5856316f2)))) (q (q (q (w 0x158e03b86a90b4a 0x225207acaab01e9 0xa441f7813116da 0x3d438f45a5865a) (w 0xa6a03bc95d00ee 0x1dc2f340f58262 0x38c2b1871e80ef 0x1cb42d2845881c7)) (q (w 0x1dc071871b0ac2 0x38e1ee80f480ef 0x28743428a910521 0x5a03bc07701c6) (w 0x1c9403b80e3912e 0x3d645a825e80ef 0x109c39880770b66 0x1bc422087371412))) (q (q (w 0x95203bc71f1556 0xacc20384030912 0x1514392425581be 0x43a14dcaab0152) (w 0x1c7c0a180771556 0x1a342d9871e80ef 0x2824213872f067a 0x1dc5698aab0de2)) (q (w 0x1cdc39885bb0536 0x22541ef41438882 0x225c1f78a910262 0xf74148872487bb) (w 0xba438f43dd80ee 0x1cd422cc43d07bf 0x110439b8733084e 0x122655586f100ee))))))))) (q (q (q (q (q (q (q (q (w 0x1bc422083df0e6d 0x9d418a45459556 0x145c38f878b0432 0x130c23182630382) (w 0x7e41a0875d03aa 0x243c2fc86190e36 0xe1c31f83f70e3a 0xde42ec88970e4e)) (q (w 0x13243998aab0de2 0xcf434685450b32 0x1dc569814307ba 0x1cc42dd8a090536) (w 0x50e21384410e6e 0x4c2ba80a30805 0x14b40a183c50a1e 0x181c2448545116e))) (q (q (w 0x109c19e83790d1a 0x2b4c399871b1412 0x1cc42dd829b00ee 0x1cca051c4410e6e) (w 0x293439a8427087a 0x110439b80a300ee 0x1bc4220873707be 0x109c22c40779556)) (q (w 0x1cd455586f10e6e 0x22da051c7330882 0x1a3439982e9057e 0xab439885bb067a) (w 0x109c051871f0e5a 0x1dc22087371412 0x17da051caab0de2 0x1dc39281439102)))) (q (q (q (w 0x9a407d40778146 0x181437c40a381fe 0x7565798797020e 0xdf20fcc1c90989) (w 0x9ac3984269808a 0x6160c284fa84d7 0xa6e428860d1129 0x33a156c955002d)) (q (w 0x269a123c409048e 0x15d215fca6306e6 0x14fc1e8852514c2 0xe1e1a988790792) (w 0x17b42c2826700b9 0x7944c7405d9662 0x287c27a41e5879a 0x186413a846a8793))) (q (q (w 0x2dc19e806b08fa 0x1b8213ac2e10392 0x18cc17343d18bc6 0x176288805c87bb) (w 0x13c064826d0281 0x42c12040c98012 0x16e02d84fc87bf 0x16a1fbc3ad0d25)) (q (w 0x202c0118219107e 0x15d41fc83228883 0x223443c81b888b3 0x2d4058894c8373) (w 0x12264bd84608163 0x37c27ac6730886 0x143e00984fb8152 0xd2c0298a7d0099))))) (q (q (q (q (w 0x73a029c07312b6 0x15940d4414b8296 0x1bea0d4c2a70552 0xb8a0e7c58f0a6a) (w 0x2b6424f886d04b2 0x15ec2ab85bf0ad2 0xbaa153c4d50a5e 0x6a412e81cf057a)) (q (w 0x189c2f58615054e 0x1a3447e84d509a6 0xe1421e82390cda 0x1bf43798707067a) (w 0x14bc2ab84a10b7e 0x10b419141a98af6 0x104c1e283c70e06 0x173c1f3864d08ce))) (q (q (w 0x8e412e84d510da 0x1bf43798707087a 0x155c250870b0b7e 0x159c0d6857b0a5e) (w 0x10542ab85bf0ad6 0x1a0a0d6c52f0af6 0x1c142df81ad067a 0x6b62bd87110aae)) (q (w 0x15a427e830d0df5 0x73e2df849d067e 0x119c24a88530df5 0x26ac37f85c90bd2) (w 0x2d941cf81310d4e 0x1bcc383846112d2 0xfa405d841304b2 0x13540e781a907ce)))) (q (q (q (w 0x10f411c866d0d06 0x16fc25081ad067a 0x14bc2bd85570b1e 0x1c1453787050e22) (w 0x39407086448353 0x1c442cf86c4835b 0x1eec0b3816b1182 0x1bb4091842506aa)) (q (w 0xf5c4c680d9035a 0x9cc2af86710026 0x155438841ad8ab6 0x9cc0b3816b1182) (w 0x5c22e41cf8ab6 0x19c400986970473 0x1bc0ab425d8abe 0x97446042a78226))) (q (q (w 0x1bb406c8863035a 0x4c2ad87bb039e 0x156c39a81ad84e6 0x9761de8a9e839f) (w 0x244c18483331539 0x2be412e42a99086 0x77a12eca63134e 0x128c4ef85191362)) (q (w 0x2b520efcb0d036a 0x77c24681af044a 0x13c458682a9036a 0x9720d7c4a3119e) (w 0x6bc2a889a710f2 0x4c0d684a313ee 0x6be2af867104e6 0x19420efc2bf1659)))))) (q (q (q (q (q (w 0xc2a12ecad5156e 0x13c40da825d044a 0x19c413981df161a 0x6be0d782bd0abe) (w 0x6bc2ad845d101d 0xaa6196829a83bf 0x27ec43c42bf802e 0x230215fc017057e)) (q (w 0x77c15f8273112e 0x157c3388013035e 0x15842308806835f 0x11ba171c1af03bf) (w 0xb8c323864f070e 0x157c338801307ae 0x9cc0d78863057a 0xc36274857485d7))) (q (q (w 0xcb620188790a7e 0x106c1a4806114e5 0xc3429f85410646 0x98c13a87b280c3) (w 0x15842d885ad044a 0x149a112c211035e 0x106a143c575050e 0x15041918953044a)) (q (w 0x267c25482870a7e 0x2064030839308de 0xcb41bf8403006e 0x218c2b082eb002e) (w 0x157c33882bd035e 0xa2a01bc2730026 0x1cb413186990d0e 0x84402f807f0102)))) (q (q (q (w 0xd24548841b0732 0x21443118a7d0646 0xf141ed83cd10f2 0xbac29c8017006e) (w 0x4c2d885ad084e 0x158415e855f0ce2 0x201a01bc273035e 0x15840d783a908b6)) (q (w 0xc342014037806e 0x18619183cd0a7e 0x157c3388013006e 0x9cc0d78863057a) (w 0x201c22a89a8806f 0x4c2af8671006e 0xde0d7856105c6 0x2c41b8895b0c45))) (q (q (w 0x11bc1918841129a 0xf5c4c68adb0c8e 0x4c1eb8b830c9e 0xdc15e855f0ce2) (w 0x8e42b0827310c6 0x201c2af86710026 0xdc4be40818ac2 0x201a058c27310c6)) (q (w 0x2042b081df0262 0x9cc43180b10a7e 0x191a040c55f0ce2 0x93a058c3ff090e) (w 0x2c61ff80b1090e 0x6be45783090e69 0x77e17984e70b4d 0x532112c61d0e3d))))) (q (q (q (q (w 0xebc09442878216 0x42608486fa8517 0x7ea171c2e90dad 0x232a0fdc5570a5e) (w 0x1172174c94b08aa 0xeb415441438286 0x85610a86ac8553 0x10fc36482e30879)) (q (w 0x26a4376845d084e 0xb8e37781c308c2 0x50c1718a4d08b9 0xbae1c7823885c7) (w 0xbac236898308b9 0xaa423089a905c6 0x70a0a1c8930286 0x1b4c2af81cf00c2))) (q (q (w 0x1694575801680c3 0x20c5c186ec8553 0x225c00b8b3d0262 0x50c37482a90dca) (w 0x15dc11442a9873e 0x16c19a8493052e 0xaa40e182c9047a 0x261c10c839f00c2)) (q (w 0x1b44066845d08c2 0x50c374830902ae 0x1b540a386d70046 0x1bba030c6d30606) (w 0x2b60118893015a 0x2b459f86850471 0x1b2416f851b0386 0x48c02481130dbe)))) (q (q (q (w 0x8c36980610206 0xc1c18186d50dae 0x2d6c4aa8b3c80c3 0x2dc45558366815b) (w 0xe2c0b4889f0d92 0x1b5c4aa81c30abe 0x1072114c0230d4a 0x18c42498205091e)) (q (w 0x157c1c5805b113e 0x1a6c37387730386 0x12ec37282290dbe 0xe9418386d3015a) (w 0x1a9436d86d1129e 0x1fc03e80410086 0x18402f804500de 0x1b5c01181430dd2))) (q (q (w 0x1b3a030c3030daa 0xde451e817b0142 0x1b3425d855f0dca 0x1b5c01186e30db2) (w 0x2b618386d280fb 0xc0c36a81c300fa 0x1b3a03ec05f00c2 0x71a114c4ad0042)) (q (w 0xc0c1148b5b00fa 0x263459e407d80c2 0x86403e422996b6 0x1ba418486d102ae) (w 0x18406b86d70286 0x18406b848880fb 0x19c25d80ac8553 0x28f419786e50db6))))))) (q (q (q (q (q (q (w 0x101c20180b90d9e 0x18401180d70452 0x1a94110807d0606 0x1b5c0a186e90552) (w 0x2c940544061838e 0x1b5c0b186a500cf 0x13f2030c0610d96 0x2ea03ec5690626)) (q (w 0x8f421e851b081e 0x2b62c0855b0a5e 0x11f206bc8e90385 0xb6a0a1c4c50622) (w 0x16455840c98192 0x8861d58429038f 0x8f429481fd0585 0x8a624c81c283fb))) (q (q (w 0x70a154c42f0841 0x28bc0e142db8a56 0xa1e036828685c7 0x70a175c01713c1) (w 0x2c84221430d951a 0x1eac27d8776865b 0xb9438f81050a36 0x1bec33988930f7a)) (q (w 0x2d9411c42e58046 0x70c3d582399642 0xb96339844305ca 0x4c33982390885) (w 0x52e1a1814a8473 0x1e3a172c2e50f1d 0x8c222432f8ec6 0x16e011805a867f)))) (q (q (q (w 0x7c60f881ef11e1 0x5840b581630d95 0x11b41d989b282c3 0xd2e514881a82d7) (w 0xd9e08582e10589 0x9e21c3c071136d 0xa8c2af823d03fe 0x231c0e141ff8046)) (q (w 0xa8e1eb81c284f3 0x70a121c2430385 0x148c0e142498492 0xe4e29081c2871f) (w 0x70a1d4c5250385 0x14342a943ab88da 0xf1e43581c2877b 0x70a1ebc50d08e5))) (q (q (w 0x14640e143e98a3e 0xc560118314882b 0xf8a129c50d04a5 0x14f40e143e38a1a) (w 0x10762a181c28837 0x70a212c0230ad1 0xf540e143cd879a 0xf9628683e487ab)) (q (w 0x13da1edc3db0385 0x8c2cc442d8046 0x10fe01184f8885f 0x70a222c0230b29) (w 0x9340e144558a7e 0x119e01184fc849b 0x11c2236c50d0d01 0x8c19a44718a1a))))) (q (q (q (q (w 0x11ce4f081c2866b 0x2372247ca170385 0x143450844998a1a 0x127e4fb81c2893b) (w 0x70a251ca1b0385 0x8c19e44a99086 0x22e04581c2867b 0xe121bcc02306f1)) (q (w 0x8c1c543858046 0x134e01189848717 0x70a26ac9830385 0x22340e144e9931e) (w 0x13de54481c289e3 0x70a27cc50d1499 0x27fc0e144fd9432 0x14662868a968a2f))) (q (q (w 0x70a28fca830385 0x140c0e142cf859e 0x14863b481c28a07 0x1042291c50d1495) (w 0x8c20944118046 0x149651981c28827 0x70a293c8710385 0x14342a7452b9336)) (q (w 0x14f64b981c28a73 0x70a1fdc3fb0385 0x8c227440d881a 0x14fe4c681c2889f) (w 0x70a035c02300d5 0x9fc0e145418a8e 0x150e3b981c284ff 0x12da23ec02308f9)))) (q (q (q (w 0x8c25d44b78046 0x131601184c48977 0x205228dc0230a35 0x143444445458a1a) (w 0x153e5b381c28a8f 0x70a2a8c0230ad9 0x143421b455396fe 0x15565bc81c2886f)) (q (w 0x70a00bc0170385 0x12b40e145638c8e 0xe9e28683a6895b 0x291a28ec51d0385) (w 0x8c0bd45658a1a 0x49e286812682f7 0x7822b3c9130385 0x8c0f141e18046))) (q (q (w 0x626011818883c7 0xbea1b1c50d06c5 0x143420442fb8a1a 0xe2601183888813) (w 0xd7a05dc0230175 0x2a1c0e1435f8a1a 0x144628881c28ad3 0x70a1a3c3470385)) (q (w 0x6c40e142ad855a 0x6600c81c28363 0x70a2b5c0230b79 0x1434164456d8b0a) (w 0x1de28680768593 0x70a286c5790385 0x8c0c2424f849e 0x15e62c181c2830b)))))) (q (q (q (q (q (w 0x70a15fc2bf0385 0x8c0fc41b98372 0x17602e81c283f3 0x70a0f2c1e50385) (w 0x8c13a4583942a 0x2c605881c284eb 0x852174c2e90385 0x8c03e42158046)) (q (w 0x38e07181c280fb 0x50a056c0230159 0xbac0e140238046 0x8e611c81c28287) (w 0x70a175c9170385 0xb840c2416b82d6 0x70e4058811047e 0x2a240c4650901))) (q (q (w 0x2752111c2270446 0xcd2113c557092a 0x8f42b54585847a 0x1a6034814c8ad7) (w 0x4a2cac8930f01 0x26c4009459981b2 0x2d9422e896907de 0x57438d81670da6)) (q (w 0x1e040b486af0b2a 0x2c4a2cac6f70eee 0x167e04a809715f2 0x7822d2c1ef05f9) (w 0x1e020f0c4cb0686 0x132e43485951556 0xffc14d83cd0261 0x165621880168537)))) (q (q (q (w 0x1654465849f05d1 0x127e01b87a285d3 0x165657c89a90155 0x218c24f82bf03bd) (w 0x16a613980130abe 0x14f415f82f30f35 0x157c27385a90a22 0x14f600980370ac2)) (q (w 0x77a288c92f0a21 0x14f4288849f125e 0xa520efc2730abe 0x24bc2d381930b2a) (w 0x2aa14ac4e709e2 0x152446581930936 0x1e620c9c92f133a 0x7f418a449f9126))) (q (q (w 0x187c13188af0542 0x8f42ec82c30c0e 0xc242fd45118812 0x146c0f789470292) (w 0x181c0c9853905b2 0x52614a81df06f2 0xa842f78105035d 0x176416185110292)) (q (w 0x77c13983790a36 0x14e417c82f305b2 0xa5411e84090326 0x52644985da820b) (w 0x98a0d7c52d0849 0x4143da806b0292 0xbe416c81df047a 0x127c14a81930a72))))) (q (q (q (q (w 0xa540c9853905e6 0x146c15c8088820b 0x2b140bc810302a2 0x224c0558673010a) (w 0x289c19183f907e2 0x41426184c106b2 0xb6417982f903d6 0xa540c984370a72)) (q (w 0x17c25d408589ce 0x3f41f989b08113 0x2ae41e88af901b2 0xbe427380ab0ce6) (w 0x224c0bf81830576 0x21e44b1410584e6 0x168c00b82bf083a 0x41427385390b4e))) (q (q (w 0x4a082c0850026 0x1ac1c841498286 0x11c411e851b168a 0xde42ec87990292) (w 0x2ac096830904c6 0xb6404281df09ce 0x13840f782f90c16 0x224c339810505e6)) (q (w 0x564009406b85f2 0x8b40968a630b4e 0x214082806b0156 0x1ae44989cb09ce) (w 0x1eb2042c0630975 0x18443fb41058212 0x5264e386728213 0x7f20a8c0e10379)))) (q (q (q (w 0xaa422341938622 0x8a4059853e837b 0x12e43c140b38a06 0x7f626d837c83bf) (w 0x97a114c8fd0709 0x187c18a422d8c7e 0x257c3de429586f2 0x18c41c542a98a6a)) (q (w 0xafe10884ba8577 0x21da042c21b0109 0xebc0b040c7818e 0x1c7c4f183ef08b6) (w 0x4a210dc72501be 0x86e392821b01be 0xb0e0398855072d 0x182179cb870e81))) (q (q (w 0x86c43b81610c3a 0x2d4179435981be 0x3a606f80e90436 0x1cc06f828b0735) (w 0x582074c0e906b2 0xa2e09480a9164a 0x36c3a78b21001d 0x2d43d581630516)) (q (w 0xe72007c0e90436 0xd54287872b018e 0x262409e40db8006 0xc0638877009e) (w 0x12409e421b8472 0x117410d403f807e 0x24741f083e507e6 0x2d4074800f01b6)))))))) (q (q (q (q (q (q (w 0x3c1fe8012801f 0x1af425a86be801f 0x14d43c740db8d5e 0x2a2c19140e98552) (w 0x4c1e683fd10aa 0x5d40bc85928437 0xe5454f84c28517 0xf3414583570086)) (q (w 0x4c1fe80dd016a 0xe741ab874e8517 0xff405a80dd0516 0x86e10d889b0026) (w 0xd5c1ce804113f1 0x226c06e890d0e9e 0x12741f783f3016a 0x86e00983fd0436))) (q (q (w 0x2d400980dd0e9d 0xff410d8a770252 0x138c491421b8026 0x5e4263428b9326) (w 0xd4c00e828b02ea 0xff405a821b1246 0x743a741798026 0x37444d421b816a)) (q (w 0xff410d839c8517 0x15cc362421b8026 0x119411384930826 0x194c04286bf01b6) (w 0x22940c88409070a 0x10241bc86070322 0x1ca440588070996 0x2abc131821303be)))) (q (q (q (w 0x2dcc10d80030586 0xff400783c5019a 0x4c15183d70796 0x4c1e58acb02f2) (w 0x36e3488672810b 0xc844f283b110ed 0x12406d41df893a 0x77c1e18073073a)) (q (w 0xc840bc8acd13ca 0xff424e83ef07e6 0x19ca06dc0850026 0x86e55781df807e) (w 0x4f401f80390739 0x5340ff8798844f 0x536265822703aa 0x175c0a680411311))) (q (q (w 0x33410d82630672 0xfbc1f987290846 0x1e0c04283fd093a 0xf5c00980db029e) (w 0x29e20a6c00f02f2 0x1cf42328385047a 0x132c4e886490c46 0x53c3c18423078a)) (q (w 0xd8400783d701b6 0x4c1fe849d0642 0x21405a814d02f2 0xd844e8874e801f) (w 0xff424e8321016a 0xedc0bc8013010a 0x12741f983ef001e 0x3e009808507fa))))) (q (q (q (q (w 0x1402042c8570585 0x21443b40818102 0x4c00783cd07fa 0x2d4145874e810b) (w 0xe6a042c013010a 0xf34042885507fa 0x31a007c013001e 0x3e05a800f003a)) (q (w 0x7623089610261 0x216194800f801e 0x8cc05a801d0e9d 0xfcc01f40b5801e) (w 0x10a41e883231522 0x7407683fd073a 0x3c05a807f010a 0x5a007c00f0b32))) (q (q (w 0x17e41bc401d87c6 0x1545948140810b 0x2d61be832280ab 0x161206dc0c50645) (w 0x10e400e40ed8592 0x29241e4414d8642 0x98c0e481e2829f 0x12c4224831d0632)) (q (w 0x3c34b41798f22 0x297c155400f8522 0x97c319865f05aa 0x1e4422480370672) (w 0x12c418c83170602 0xce403283dc83ab 0x1e442248721006e 0xc6418b83010612)))) (q (q (q (w 0x1960ea822b0d6a 0xc0c39041d58962 0x18cc0ffc32b03c7 0xc5c19c81790437) (w 0x89e0ea82630632 0xc0c11c82e90f89 0x156c3c887cd0f82 0x1efc11380370abe)) (q (w 0x12341f481bc844f 0x17e40368205030e 0xc5c390832b0c6a 0x2be435a42058632) (w 0x81410882170a16 0xc0c16982cb0c6e 0x1ac3a984a50f4e 0x162412387cf0f86))) (q (q (w 0x11242be80cf0812 0x1efc0ea8263044e 0x3c3e041d58962 0x1c820eac1d5040b) (w 0x9ec35a42278612 0x1f1442786fd02b6 0xc742c3892c8467 0xaec195427b8636)) (q (w 0xc6c18c83de8517 0xc6418b828a8523 0x78e11981e28517 0x136c0a781831409) (w 0x1c8418483fb0646 0x7543e483ab0466 0x9ea0a7c7c103c6 0x161c2af81d58452)))))) (q (q (q (q (q (w 0xc0c3c8414f829e 0x53e1198721029e 0x78e1518a3b1081 0xfda114c58d0521) (w 0x8ce3d3854f004e 0x8b6114858d0459 0x1c84119827b8f86 0x8b439042338f22)) (q (w 0x2afc095422d8f22 0xa8c0f1894d12b6 0x8b43e182a30c9e 0x1f0418483010466) (w 0x4ae0a787c70ac2 0x7520f1c229044d 0x1f1c2b081d58b0e 0x1e42095c14f0256))) (q (q (w 0x4ae095822d8602 0x6ba119c1d50f21 0x8442838a270926 0x1f3c3e1820109b2) (w 0x16042c682c10f9a 0x1c820d7c79109c2 0x276435a812500c6 0xe7c16a87bf0762)) (q (w 0x18e02f8319062e 0x1f12092c1ff0f7d 0x18cc18c81251102 0x181c13e81af0cae) (w 0x19642fc88390d06 0x644242884b0716 0x1d7c2b08317063a 0x4960a787c70256)))) (q (q (q (w 0x4b43d382170d69 0x72a095c21109b2 0x1f3c2bf87c300c6 0x81c42c805f0256) (w 0x212c2fc86330716 0x64424286590cae 0x1f1c2b0831d062e 0xc043af4063829e)) (q (w 0x86c32b406380c6 0xc043af8191090a 0xc6418b80630f7e 0x53c3e38561063a) (w 0x18cc18c81fe80c7 0x1d7c0c884850cae 0x1f1c2b08317063a 0x1154191412b829e))) (q (q (w 0x29c3e785750af6 0xa5c3d382a10f9a 0x18c0e087bf0692 0x1214425838b0256) (w 0x158418b831d0322 0x4940a787c70ebe 0x242c23f40638602 0x1f3427083850ca6)) (q (w 0x158418e83170542 0x1e9c14b814f0f8e 0x1122031c12500c6 0x1943e440a78602) (w 0xeb43e2406580c6 0x194c23f84930a0a 0x12cc2648317070a 0xc742b0838b0cc6))))) (q (q (q (q (w 0x18c3e483010892 0x1efc18c814f0f8e 0xb3c511406580ca 0x1d4c09587bf0372) (w 0x91c3e787c300d6 0xe2c2be80cf0b12 0x64420884851096 0x11bc032875f02f2)) (q (w 0x1f1c2b080630f92 0x18e18e8317029e 0x19618e83170c25 0x1f12035c8930f89) (w 0x8e40b186b5164a 0x1f3a067c7a70e42 0x4962bd806b80d6 0x1f04032800f0f8d))) (q (q (w 0xe1414586530f7e 0x157c3af8721024a 0x49618180cf0606 0x4ae1cf8aa50f89) (w 0xc5c16a88850f89 0x13c4459412d8632 0x12cc26485a10286 0x106c096862f0cbe)) (q (w 0x1f3c3df831d0632 0x864092879104ea 0x4b603187cb0ebe 0x1f3c27b829d016d) (w 0x4b43e4827f0756 0x156c3e687a70432 0x9cc2d880810abe 0x1e443af80630f96)))) (q (q (q (w 0x1f1205bc37f024a 0xe2c31882d5139a 0xc5c3e180170b1a 0x1f3a096c37f0632) (w 0x18cc0cb82d50256 0x1f1c03286571096 0xc5c09680b30756 0x1f2c3af82730632)) (q (w 0x5e43e4879100c6 0x2dc0ea8125016e 0x8ca05bc1250f22 0x2dc3e0412b824a) (w 0x4b61028080816f 0x2dc3df812504e6 0xeac51e82128287 0xa8c1a98930829f))) (q (q (w 0x16340b1c7cf0f86 0x194425838b032e 0x1f243e0814f0f8e 0x1d7c13981790256) (w 0x4943c880630f96 0x9cc09680b70f7e 0x4b605b87bf024a 0x19040cb822902c5)) (q (w 0x1f1c03286571096 0x4ac3e487c1001e 0x4b4390814302f2 0x4943c880b70f7e) (w 0x19603187cb0ebe 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,15503909071),(9,214),(11,995415378846400626),(12,1121525514999603314),(14,66801195282514881545879698),(15,127008760782983),(16,14429577351),(17,302093035295653886437638848538),(18,14430126215),(19,1085481322133446801),(23,128103306305670),(25,837756396472057885),(26,3367548648892260790728930442054176270729756678),(27,132499137585207),(31,990903528989032587),(40,6494033120253912924299),(41,936862535705043083),(42,61964384996719718646792331),(45,4501537040870547259440),(46,139104932823154),(48,123709487775768),(49,16173785143),(50,11677491255),(51,123705662570641),(52,10551893411576601034759),(53,1015875),(59,1013431422797373470),(62,7627097171416302116710106389938241),(64,1035930181091385399),(65,4501550551669362262064),(66,20334985334),(67,62265546468405657786728582),(68,5276318300864011173935),(69,9335020892325443477618),(72,71334740848004539675189385),(76,8707921672962785812686),(81,99516071198856),(83,128654605508675),(84,10604478616),(85,15033663632),(86,37783396492986988374745143),(87,76171182131344440615600298),(88,70428452356703584060072050),(89,8338914727845095194738),(90,8707854111271122714764),(93,4501537042520552914994),(94,64987511238522682488291475),(96,64383048328715367900954771),(99,8265073677015962476678),(100,544757696220778661555605741707),(101,7822122132917426733192),(103,10604134467),(105,8670987639222433071242),(107,1058472919313989746),(109,112160723378325),(113,1013431426623324274),(116,138550948626493),(117,8264934065427245531272),(118,56219404561628048577191958),(122,25569476726),(124,6789217056979600720008),(130,981870484969185307),(132,1008926173767884827),(135,1085491215858892865),(144,10551893420373029634070),(147,8486484175187554713715),(148,15033680024),(151,544759510679549846363074363538),(152,123709286916303),(153,8043618172539877081231),(156,121508115734677),(164,139103255109790),(165,7018540703685906116568544099033119),(166,66801084584032741841150098),(168,1008924524702523530),(169,986402131404865678),(172,1035949424961577166),(176,86871620321345),(181,4888642616122284800380874824204402),(183,2028404386284037923462673126735878),(185,91819019944070),(186,94018043199622),(187,8892253978219175354504),(189,589385676195812714046778662438842814054414),(190,8117274542246364078220),(194,34156139261156903793131568),(196,4501536995785335554062),(197,131953543487662),(198,13208413748962376736809),(201,52178486683627208630595031178334838831),(202,123153691418683),(205,8043694749126906568850),(207,118210789040295),(209,819750800968704134),(210,1035927981128999046),(212,9150287690829002579996),(213,136905372278937),(214,136350113128503),(216,9187537021626939244658),(219,72543223806133316550246540),(222,1139531116342132890),(223,131951059410991),(225,5111761502069502878491195780562992),(227,62871706681333585712128142),(231,136347428249630),(237,837765199746654346),(238,1053944579064430763),(239,8265132248550935265419),(240,309519165923762285324668370958),(241,1558341684445077563),(242,8338896712343852466290),(243,990912328102027403),(246,923349533773119624),(248,66498742309037108775592088),(250,76170444040882567483965588),(252,36876591411765734720004122),(253,4612231017211802509372),(254,72846451592402332255076492),(257,66498779098929819039178891),(266,36876591411782778559782982),(270,123616834470152191827386402),(272,7637875370761229836430),(273,810745251450986635),(274,86871082795033),(275,11744600094),(276,1558295503346032671),(278,11744600122),(280,856691383370994500845236084767),(281,837734409595019319),(284,10604478578),(287,1135039063198007405),(288,12765696388194831515674),(289,100617462112370),(292,99517816004722),(293,8265132240304598106252),(294,100617327632498),(295,1017931725836279922),(296,837769598330101906),(297,819754100241612915),(298,9187528014428556943513),(299,131951999713392),(302,9187564043223227007144),(303,27918286966),(305,1425454),(308,71334740861516985543000203),(309,1080950782457413697),(312,128653330300959),(314,309521886006739313103517122607),(316,1062978720179241074),(317,981849594449584159),(322,102266997989522),(323,86441553765684210439544854),(324,1504246261309030414),(327,138551015473182),(330,4501537014479315206192),(332,7674777866107433869448),(333,8523409190181364351090),(337,120410953375858),(338,136349642858551),(339,716158662482206859),(342,8154429267762761384050),(343,824251650810232977),(344,1080981022584717469),(348,689133216293068935),(349,22482468982),(351,6530696897876260675598),(356,12483256435),(365,124258908258418),(369,71335294367430789385797746),(370,102265185861696),(371,1504245711217672206),(373,136901345615986),(375,6936818031167041331340),(381,14630740083),(390,118207567519858),(394,1441187618913452080),(399,14499591248083033849922),(406,123708950954140),(407,623994323983066660776659091520),(408,1139543212648169648),(410,4501537009531177287702),(412,28723593334),(414,27716960374),(415,11806425149670160793647),(418,2535603294400404433204096216662081),(419,1058466873409724530),(421,9150666053128802877545),(422,1008885486670176271),(431,1103501769634365555),(433,9187460449436949430387),(434,1062978718434410635),(435,777464128104497187087668625439),(436,1053962173599563979),(444,28992028790),(449,16980385949),(450,28186722422),(451,61057211016662830317445259),(452,1927679194684670070),(453,28455157878),(455,134155586650226),(457,134155586912370),(467,9298280541413661450355),(468,134154512908402),(469,129208120270962),(473,72846451650959024357851345),(474,123709286916241),(475,8265132239754842243211),(478,1135041810500321395),(479,7933036784539971715207),(483,842271545871089778),(486,118211795902578),(488,15033663640),(489,1080987069696835665),(490,117112149532786),(493,118211661160562),(497,981901281160478835),(501,123159933567099),(509,1017931727581429874),(514,623992510225402357358705999919),(516,15704481907),(518,8338874179505261527154),(522,134705409843314),(523,24181431311148993462222862),(524,85772108693569),(530,13872496543863466164280),(533,990878239617548315),(534,1657386792527921232),(535,14020088513050138345532),(537,8670987648019868516461),(538,8080633257327412322444),(542,563016481593065532),(543,1657386792527921200),(544,5030631862445970566361100417769519),(545,10604478608),(546,14020088513050675347516),(548,128655343706179),(551,4501537011730468978714),(552,4612217505313005895728),(554,136905641074802),(555,932332544376094859),(556,136902889373845),(563,1657386792259289136),(564,129206173704365),(565,11806479192865622130736),(566,1062974317032202355),(567,15705358563),(568,15436898419),(569,1139547610761887858),(573,116558769823885),(574,4501537005132593840166),(576,109412029908202684592807978),(580,123709487759505),(581,8523413684433464967302),(583,76171477279255118197964914),(584,4501550551669362327608),(588,9335169523761758765171),(589,132505379643537),(590,981902930495455347),(592,37783433399999682128470108),(593,1139534964968824946),(595,13208413754460270542886),(596,1058473471284658290),(598,118208171499634),(603,237502632714331),(605,4501469454986541129742),(610,4501537011730468913178),(613,1490998),(616,8892262983769162653838),(617,4353913537139225280591),(618,124259646742642),(619,856711332491913247970353102922),(624,16711630971),(628,124259109585010),(629,9298240007368015487118),(631,1013428127953838233),(634,118208104464534),(636,9298280541963484373107),(637,118209782202524),(638,1062978720179503218),(639,56221766037669437796352171),(646,8670956121169920614514),(651,9003029041347177382002),(652,9335169526510537777267),(653,517946946456313882),(654,9187537010630480781426),(655,9150666053678626553970),(656,76171182131349938308202610),(657,1135044010866090099),(658,1017937225139748978),(659,9298276030114432434290),(660,11437499272096421175334),(661,9298276030114096889970),(667,571983915489858026226276548746),(669,118211795427475),(671,120410952876146),(672,9335110974215340597362),(673,1058472919582457970),(674,136354877857907),(675,138550948356211),(677,1058470170803470504),(680,4501550554418208505912),(681,1017931725567844466),(682,8302003222002040750194),(689,8338896710697806643314),(690,9298280541963484291187),(691,1058473471284396146),(692,1121520566325100658),(693,302093037140544473188650049562),(694,139104932405362),(700,9187537018878160076914),(705,118211795402866),(712,1008926723725811846),(713,129207784603818),(715,136355549880501),(718,1139543211104501917),(719,524942495896400049667514138760),(722,1135011022429913265),(727,9298240006262598221958),(738,14351864145614343323654),(740,14315123789751604543522),(743,15089887040847405711394),(746,76473450479738995181469900),(747,3514655),(748,3547451),(751,3383583),(754,3547423),(760,1121528812259319953),(762,856725237389638830773229846554),(763,1035951624186159310),(764,3547439),(771,3547447),(772,15033630864),(787,15052993570294320398402),(788,136905573703833),(789,1035951071811723303),(793,3514703),(798,73752592532275843088703636),(799,3416411),(800,3514715),(805,139104932503705),(807,126458267320526),(809,3449191),(813,837755302798958650),(814,968360241816297608),(815,3416427),(817,3481963),(819,15101190301),(821,11437526296992653131814),(823,792727004046802990),(825,15033680028),(826,118211795673235),(834,1040449725315760270),(840,8117274542246028517515),(842,12322785372643577421855),(844,12765561280206010277919),(845,264946674421302480245042307086),(849,856730678146176996341057290266),(854,12322906976431257542726),(906,1139539913106628796),(917,15101288605),(924,8707921672962785788108),(935,123155101335686),(937,98968060395688),(947,129207784546474),(952,118211392749703),(1010,85771571175455),(1016,138553096355963),(1024,911198831170329092483483123760),(1038,138554170097787),(1048,1612353544764842019),(1053,62871780463815627174445190),(1055,1117019166458388585),(1058,76470351061902905220145289),(1062,129206643695786),(1063,1843357),(1066,116562259992721),(1068,11142297321521979711530),(1070,828761847775830152),(1072,959382729375531144),(1074,8117490716677812420753),(1075,11142315338119512449038),(1081,39216688545572550453213186462703657100),(1083,15033680016),(1093,3416379),(1096,16711614581),(1097,2072801),(1098,1040449725382910154),(1099,15101305051),(1107,119857371906138),(1114,3416445),(1117,120410952876179),(1118,716152614697943104),(1141,1085495067505434797),(1142,118211795402899),(1144,66498742345067553988214924),(1145,1135030266030686301),(1148,1040445877024571527),(1151,792727552393306248),(1152,14020088508102268911676),(1153,136351858475181),(1156,113260167282719),(1158,123155906789520),(1159,3416435),(1166,995415378779332754),(1171,1139543212648317098),(1173,1139544862318485724),(1177,828748653367836819),(1179,32644945066126123295170586),(1184,837755296490397713),(1185,1139543212648366256),(1187,11437499272096421175318),(1188,1843419),(1189,132506252443855),(1201,1117025214578606288),(1205,123709823754443),(1207,14832787660),(1210,1135043461982617789),(1214,136905574187238),(1216,8265082711147815510063),(1219,1843405),(1221,959367886237016200),(1226,1013430326775750810),(1227,16712106153),(1228,120410617782426),(1232,13356005721448725102666),(1238,101714490368134),(1240,118211594150041),(1242,15906644180),(1244,13208413754460270772294),(1245,1085494518957400233),(1251,16980353181),(1263,136905574195431),(1269,981899631557959818),(1272,13208918160367315337286),(1273,1035946125620854918),(1274,614090803558139169737283010694),(1289,118210789040281),(1298,14429634631),(1304,127008022642823),(1309,14832853149),(1310,127008022716551),(1311,118210788843655),(1313,8560329705972183711912),(1314,1139544862318362829),(1323,1139539913106366621),(1326,13577348635934797389872),(1329,1121528814205984944),(1336,129206845038795),(1337,98967926169768),(1338,1139547611030405333),(1341,120410080518298),(1342,114363102224523),(1343,1058470171206344843),(1346,1058460275534078091),(1352,14832787659),(1357,136904701190297),(1360,716158662482223246),(1365,15101304989),(1366,15101198493),(1369,139102986313901),(1371,124806650757288),(1404,132505379938449),(1410,968367938397724810),(1411,9187311814154826997899),(1414,136905372786872),(1421,1067467472507117710),(1426,15100780689),(1431,123709823811791),(1433,113643491687329515422146616),(1435,8855491099955487432747),(1443,1058470170803527819),(1456,1134993977985957913),(1458,15101288593),(1460,128657894359163),(1461,981871590654828571),(1466,1085496716705276043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9ec1a388970f89 0x2de03283010f22 0x8a2092c30100c9 0x2cc19c87c30c82) (w 0x11bc09287910892 0x1941138273016e 0x49411940b78f82 0x8b205bc0b7024b)) (q (w 0x1f02095c0650b0e 0x1634059c7c30166 0x9cc1d583010f22 0x2dc09580a700ca) (w 0xc2406740a780ca 0x4ae0538338819f 0x4ac32081e30165 0x49418087910756))) (q (q (w 0x2ce1398065016e 0xe2c33189a100d5 0xc6405380b30f92 0x18e03187cb063a) (w 0x18c2af80cf00c9 0x249c539833080c7 0x1961d589bb0a82 0x60c12185270a6d)) (q (w 0x39c24486b480d7 0x2aac37e84fb02d2 0x18c3bc87a708ba 0xbea031c7c10f8a) (w 0x2d943f240a78e56 0x12ba053c2fb014e 0xd7447c813108aa 0x152c13c876709ba)))) (q (q (q (w 0x103413282d10ea6 0x12a40d9839305b6 0xeac00f80050006 0x147a00fc0d70342) (w 0x13a4292851d0766 0x1172059c4a90756 0x2cc1f0800f002e 0x35c0d08005003e)) (q (w 0x82c1fd8592803f 0xeac24580d70602 0xf542b440b7803e 0xe6c09883b3095e) (w 0x33e0d9817306ba 0x2420680b307c1 0x8342a18767019e 0x12a406b83010416))) (q (q (w 0x2dc00f83ab0916 0xeac14682da8167 0xa3427440b781ae 0x33e05980d70756) (w 0x2dc067819f07c1 0x2de00480b301ae 0xb6c1918a9112d5 0x6cc1d58579051a)) (q (w 0x194035852a819f 0x147c1d98293051a 0x12a406b83ab019e 0x5ca032c0b70166) (w 0x20ea035c4e9049a 0xc1c2cd8453164a 0xa6c0988517165e 0x9e42a1876706ba))))) (q (q (q (q (w 0x67405b806b00ca 0xeac06b801f0166 0x1961d58592803f 0xeac03284d508b9) (w 0x1ae098809880cb 0x1ac53882e308bd 0x116a035c4fd0756 0xc8426a8739071a)) (q (w 0x7c1d584fd00d6 0x1ae1d58524803f 0x1ac0b582d107f5 0x13a426a85211296) (w 0x12f444983ab0642 0x290a032c065003e 0x1ae1d581810486 0x1ac2a5819904a1))) (q (q (w 0x7a035c3ab0ace 0x132a00fc065136a 0x29c40840658ac2 0xa3c2bd87bd0af6) (w 0x1e62053c5470af6 0xf6c0ba40b38b0e 0x3061e780c0816f 0x33e22583ef0805)) (q (w 0x35e0b082250dad 0x1fc2073c3ab0a55 0x2c9436341258606 0x1cdc5b0815f1022) (w 0x1c4c08a89948257 0x4ac15187bd02ce 0x4b63fa80a71022 0x49609681250255)))) (q (q (q (w 0xd442018a31016d 0xc8c3b384df09fa 0x123a05bc3ab0946 0xeac00483db03ca) (w 0x9442cb806a8257 0x14ac0c089f480d7 0x1d9c1b681d700d6 0xeac20683cd0646)) (q (w 0x1ae518812b0b5e 0x1aa096c5830645 0x136c2d7836d168e 0x28c4095812d0756) (w 0x7c17e824a80d7 0xe3c4ba824a8287 0x1ac18381430486 0xdcc53f803d055a))) (q (q (w 0x12c0e881d909fa 0x28c40958175008e 0xeac09687670642 0x640d8403d803e) (w 0xf41d5812d06a2 0x5fc27f4019816e 0x159c124820b0346 0x93c2a980b105b6)) (q (w 0x28c400c817507b6 0x14fc1d5812d0ece 0x11341b880528033 0x2154542403d802e) (w 0x1ae15d86948097 0x2fc32e81bb01f9 0x21604288668163 0x98c0bd83130325)))))) (q (q (q (q (q (w 0x18c0ab830900be 0x4ae1ed80bc816f 0x189a000c0630001 0x18c18f412d80c6) (w 0x53e03185c48287 0x5ba01ac0630069 0x9cc040406380c6 0x9e18080268103)) (q (w 0x2cca0afc14709f5 0x7448e41618ab2 0x58e0c181f0803b 0x19ca0b4c55f0ad5) (w 0x2d94221416b865a 0x1e3c28d877682df 0x474091816a82e7 0x26b407e412382a6))) (q (q (w 0x54a0b5c3f310c2 0x29ec486415386aa 0xd540a9807f00e6 0x117c1e5813080ff) (w 0x4c03f8897083e 0x104091407f86aa 0x1082020c35500fe 0x2894144407f8546)) (q (w 0x4c624488108247 0x56c389884f1021 0x4c639b81310d8e 0x54e17d855d0679) (w 0x202a090c12104c5 0x1edc1358257164a 0x5d601580fa82b7 0x250a0bcc3ab0819)))) (q (q (q (w 0xadc080417b8456 0x60615980fc82ff 0x277c0d5854d04b9 0x37401480a28327) (w 0x14a40788282832f 0x3b2078c23d0abe 0x1ac2076c2bd0abe 0x59438541999282)) (q (w 0x6a4386419d8d7e 0x16406d419f8e26 0x68e099809a8343 0x32e06588610805) (w 0x19720d4c62b08f9 0x2143cc402d805a 0xf8a042c80916d2 0x101c00d802510c2))) (q (q (w 0x55c0558115000a 0x9420d5c0e50042 0x200207cc28501f2 0x6fc1e9834b0d5a) (w 0x169c2ce87150992 0x1f54407852b084a 0xf4a0d7c3230156 0xd34144839f11d6)) (q (w 0x6bc15b856f000e 0x18cc191852d082a 0xcf4341866d0672 0x7f20d7c2970faa) (w 0xb9c1cf83d30682 0xe3c237834d0512 0x3ec09a8137035e 0x3e401280a301fe))))) (q (q (q (q (w 0x6c04083390c66 0x132c00283250666 0x5c1f587d50156 0x6ac20385830646) (w 0xc2413180ab022a 0x1dc40ab8303060e 0x17da051c0e50042 0xd207cc45d147a)) (q (w 0x2cdc24b8259014a 0x9f4140817108ea 0x64424288590906 0x1fe410a8812806b) (w 0x17d414a80350fb2 0x19042fc86070ca6 0x13841c48379070a 0xe7c1088ab308d2))) (q (q (w 0x2540f689030936 0x454191859f012e 0xc9409c8135052e 0x3fc06583c510c2) (w 0x26c40cb84070572 0x55c0818011000a 0x98c07c80a30052 0xc0c04087710612)) (q (w 0x39401083070996 0x42ee80d08023 0x2741ba80948003 0x4651e8010806b) (w 0x1eb43da83a50d35 0x22f43c786b30f6e 0x182204ec1bf00be 0x5a440440a3909e)))) (q (q (q (w 0x662052c4090f32 0x28c204819d02d2 0x4405280610912 0x40c18183070996) (w 0x84184826302ae 0x27ac55640a381ca 0x1bea052c003022a 0x34620c86b302ca)) (q (w 0x443048061014a 0x28c069877102ae 0xc2451e84710006 0x29607280210606) (w 0x101c4f581c706b9 0x12241e8811501f3 0x1dc405180d3014a 0x840ab83090606))) (q (q (w 0x44072800308e2 0xc07c40a3947a 0x122400883d1022a 0x39403a877102ae) (w 0xb640fc8808814b 0x62c0ed88f10986 0x1641b9803502c6 0xf4413183bb0642)) (q (w 0xf3401240d38f32 0x25c57c80d281f3 0x6c07c832300b2 0xfac00b80a5147e) (w 0x40c04083d1022a 0x55c26587710912 0x1d418383090606 0x28f400880e50006))))))) (q (q (q (q (q (q (w 0x38c22e40038146 0x182405180e50aaa 0x182200dc0030022 0x6c008800308c2) (w 0x4623088768007 0x4a200dc003077e 0xc00d807588c2 0x1d600180748037)) (q (w 0x21dc01481a101f5 0x6c03a80dd155a 0x1184339401b8006 0x35a00dc0030036) (w 0x4a403ac0a9164a 0x29642784428147 0x4a2054c00310ee 0x2a4014806780ce))) (q (q (w 0xc03a40298006 0x37442780ca80eb 0x1d6014800500ea 0x158440782b30995) (w 0x4a42be84510106 0x32e26188088153 0xe7c2d381310152 0xdcc0f68a31100e)) (q (w 0x1c0f78a730422 0xd40cb80ff036a 0x2be40ad80210646 0xa406e80fb018a) (w 0x21dc00d86730252 0xc8c0a6800300ea 0x31442a8005004a 0x4a401480dd01f6)))) (q (q (q (w 0xc03a88770ce6 0x46420f40038036 0x79c3a7400587b2 0x163398003000a) (w 0x160028a3b0ce5 0xf6408c81bd0261 0x1e339812901aa 0x10ec0ef834f01b5)) (q (w 0xc00388110e9e 0x6e00286730252 0x1a440a080c30b49 0x10d41914021809e) (w 0x19cc094804f069e 0x9840fa402590ee 0xf6405e8a3b027e 0xc012874f017e))) (q (q (w 0x962c786730252 0x9408e81190e9d 0xc33980050036 0x140b7872b000b) (w 0x6e07088ba800b 0x252400d80030e9d 0x11453d4025800a 0xa92014c0d902ae)) (q (w 0x3b405d82971122 0x25a01ac23d0abe 0xf1401789990776 0xa5c01a8577161a) (w 0x6443d980ed054a 0xde414f860701e2 0x13c037855f01da 0x1b8430482a7019a))))) (q (q (q (q (w 0xbe020830904c6 0xbc01aca3b00fd 0xa43cc83070996 0x144a48003004a) (w 0x55c037874e804b 0x941e880ab01b2 0x144a4801b0006 0xc00289490b22)) (q (w 0xb7c28d830c800b 0x1ebc3a787050212 0x132c1e880d90006 0x6e3cc8005060e) (w 0x1a8a012c8550731 0x23cc3468641085e 0x139419e833901d2 0x2c6c0db803709b6))) (q (q (w 0xa6191837d0992 0x10140fc84730359 0xc8c1b984c31012 0x9428d803d0052) (w 0x132c1848263000a 0xec0248103060e 0x6c0378157008e 0xb7c1e880d90156)) (q (w 0x963cc87af0e0a 0xb7c012851b0b05 0x132c08187af0e0a 0x6c037830702ae) (w 0xf443cc80ab01b2 0x544550874e8037 0x2043158022804b 0xd5c02686850382)))) (q (q (q (w 0x1e40128113009e 0x1e6418384cb0006 0x6c18482630f5e 0xf341d5864e8047) (w 0x1b8414f80ed07f6 0x132c15380cd01b2 0xa63d78799060e 0xbe0a888ed0e9d)) (q (w 0x6a2014c0030052 0x1a144c081c10102 0x13c1ab8a85009a 0x1e401180250206) (w 0xc1c26580030052 0x6c18482630f5e 0xfec007846e8047 0x364370829f01da))) (q (q (w 0x1e401282a7019a 0x1e6418384cb0006 0x9600d80230f5e 0x1340ee81e900a1) (w 0xa9c037804f01b2 0x941ad802f0226 0x1400183090046 0x322011c3210036)) (q (w 0x4440be40258226 0x181c2ec80b68053 0x444256855f06f2 0xc153874f0142) (w 0x20143a683070996 0xbe00d87af0f32 0xc8a01dc0ed002d 0x9414f803b0442)))))) (q (q (q (q (q (w 0x3640a881550dc2 0x1e643d7802f019a 0x1418384cb0046 0x44c22b40238036) (w 0x12ec0078806804b 0xc1c265402f84c6 0x4440ab805f005e 0x1ebc35d82170e9e)) (q (w 0x9418482630006 0x21a017c60901b2 0xc3a780030222 0x26c201dc60901b2) (w 0x244e380cf029a 0x182406c802f0076 0xf62af8084805f 0x203c0e782a10529))) (q (q (w 0x6fc04e803d0ada 0xbf400584df09ca 0x98c004814703ee 0x17c18384cb0612) (w 0x4f40a0826d05b2 0x182406c81570072 0xec0898005005e 0x48a01ec01b0046)) (q (w 0x73c020c3390c66 0x132c3ea814700ba 0xdf41cf805f060e 0x55c01c8045007a) (w 0xec30480d90226 0x8c002801b005e 0x182406c80408093 0x298c04040418faa)))) (q (q (q (w 0x132c2d28041035a 0x504136805f060e 0xdf41e0839f027a 0x55c01c8045007a) (w 0xec30480d90226 0x8c002801b005e 0x1241af89b08083 0xdf41e08041148a)) (q (w 0xe40228009007a 0xbc30480d902ae 0x8c01d8113000a 0x4f406283230036) (w 0xec08981570072 0x8c017860901b2 0xc8a01cc0050036 0x364001840302d6))) (q (q (w 0x84428481be8077 0xf40448398807b 0xdec1ba8895100e 0xec3a7802906de) (w 0x9413183070996 0x36401780390612 0xc00d80230c12 0x8e4c3801b800a)) (q (w 0x182012c96f1361 0x1174427802501a2 0x9d2011c01b0046 0x1c4c386870b0432) (w 0x9619781670cb6 0x86400b855f0529 0x59c14f870d08ba 0xf3400f864e8053))))) (q (q (q (q (w 0xa43c7810502e6 0xee42658005004a 0x2c940748061076a 0xc241318893060e) (w 0xed4277801b0046 0x11841d780230036 0x146a00dc01b0046 0xcc37c401f96d6)) (q (w 0x7c44980e88047 0xb9427d80230996 0x2c9400d80050472 0x146c18780ec803f) (w 0x6c00f80a48047 0x18fc1188728803f 0xf8a012c6ad0c5e 0xc841b8837502fa))) (q (q (w 0x314348874e8053 0xa419180cf0cea 0x37c43b86730006 0x1ac394402f8252) (w 0x98c2b2880f0aae 0xf8c19083050776 0x202400c802f0172 0x1e641cf858f004a)) (q (w 0xc943ea80050fee 0x4a406f8003066e 0xbe1e2801b003e 0xd7c190892b0775) (w 0x2e4422403387c6 0xcc00c40398cba 0xbe417b800a8067 0x18bc31f84d70077)))) (q (q (q (w 0xcc40486ad0686 0x271c01c874f009e 0xf14157802f1022 0x1fdc43b8673073e) (w 0xcdc19287d5000a 0x7c09480df0006 0x4a406f84030036 0x1ca2017c01b003e)) (q (w 0x145433e85d906ce 0x641e2823d0a5e 0x2b2019c55b0806 0x3541fe817905c2) (w 0x1fdc3cc81290066 0x6c40884cb000a 0xeec26e81928067 0x80a01ec3730646))) (q (q (w 0x3aa020caf909f2 0x1a44010804301e6 0x1041dd8371109a 0x13c094809908da) (w 0x1d3c0bc88770ce6 0x203c01e80d507fa 0xcdc002802f0066 0x6c00f81290006)) (q (w 0xa405c83e28083 0x642b283bb0642 0xcc40780410806 0xc19b86730252) (w 0x6c00f8005005e 0x61410f80628033 0x202c13b81c500d2 0xb1c4028729047e)))))))) (q (q (q (q (q (q (q (w 0xa601b82e1058a 0x42c20789010e61 0x3543a780310052 0x176445a8403019a) (w 0x18bc01b83c50bca 0x1ab410a80250c6a 0x204417080191012 0x1fdc3cc8129073e)) (q (w 0x6c00f87d5000a 0xbc2658003064a 0x157c02e880e8033 0x2adc04c40258ab6) (w 0x192c01e8a571536 0x5ec1584029938e 0xeac24384990616 0x85440480290132))) (q (q (w 0xc9426589c7004a 0xcdc3fb87d5073e 0x4a433988770006 0xa6002801b003e) (w 0xa41b984d90775 0x271c01282151012 0xc9401784cb0ce6 0x143fb87d5073e)) (q (w 0x6600f80190036 0x8a014c3cd07fd 0xffc06683ef0856 0xbe0628029080e) (w 0x4a450984cb15f2 0xce43b8673009e 0xa5419f82110cdd 0x4f416c8133008e)))) (q (q (q (w 0xde19e8619025e 0x69c16e818f00c5 0x16c18a826308ee 0xf601882110446) (w 0xf404a80710615 0x56c01b80c301e6 0x19cc02787990252 0xcd419e861910ee)) (q (w 0x203c1508281030e 0xde430384cb019a 0x2c1c42e4037873e 0x202201ec2230126) (w 0x83c1a181a504f2 0xdcc08180470482 0xac07983bb027a 0x4a4038803d012a))) (q (q (w 0x21dc339804f0faa 0x98c14387288083 0x175c32080370082 0x284c3ea87f70672) (w 0xc3a780330252 0xf1420380cd0f32 0x7c1ff801d093a 0xde00280190036)) (q (w 0x1864235827706cd 0x17842ef82191116 0x87c2e44049850e 0x20240e1814f038a) (w 0x150c13b82370476 0x1a41b382c7008e 0x17942ec813d007e 0x10404a864301e6))))) (q (q (q (q (w 0x1241318071007a 0x42c3a688051016 0x203c40882e10e52 0xdc2ad8081004a) (w 0x1fdc1cf849d003a 0x284c26587d5000a 0x19cc02780310252 0xc3a7803310ee)) (q (w 0xf1420380cd0f32 0x6400d801f07fe 0xc3a7804f005e 0x132c3cc88770ce6) (w 0x7c09480191426 0x354203401d8036 0x7c0948019003a 0x6600f87af0036))) (q (q (w 0x157426580df0b05 0x11541d4401d8ac2 0x37c0c0402f879a 0x8d4017851b0996) (w 0x29d440882e106ce 0x222c0858673018a 0x3c403801d04be 0xcec253402f8252)) (q (w 0x83c31d81870816 0x154412d81c1043a 0xc44189844f098a 0x119c03e807b0422) (w 0x203c220883f04c6 0x19b43418653005e 0x202c085833d070a 0x743a688050e52)))) (q (q (q (w 0xf9c00788070f5e 0x1fdc07783b110aa 0x1409488770f32 0x7600c839f0036) (w 0x741d786670885 0x11ea00cc01b0032 0x8243a7809b0a76 0x1ec339800314fa)) (q (w 0x14c3a7401d8022 0xfec2b1832307b6 0x1324260880908ca 0x741078211087e) (w 0x26e40c38463060a 0x9c0ad8495094e 0xc03d839b064a 0xe14329833d0cda))) (q (q (w 0x203c2ac80190022 0x7600d801f100e 0x197405c808f0279 0xd041cc80c7017e) (w 0x42c34c8241084e 0x37c2018729078a 0x6400880030616 0x143fb87990ce6)) (q (w 0xce4320801d0036 0x7c403880f0ab2 0x6400d801100ce 0x7600d80a28023) (w 0x9e29783450f5d 0xd443a78b051265 0x132425f87390982 0x12540b08297004e)))))) (q (q (q (q (q (w 0x19cc238801d0006 0x201c00281530d06 0x203c29785450022 0x1112013c01b003e) (w 0x56a017c52f032a 0x132400c802712c6 0x54c3468811005e 0x1e64002880f100e)) (q (w 0x132a013c01f0036 0x72411e8263060a 0x202423284810a26 0x14bc12f890f0cbe) (w 0x201c4088027101e 0x143fb80110faa 0x9e2a2801f0f32 0x14cc29885cf0259))) (q (q (w 0x132c11e818d0a26 0x26e419283271426 0x20c423284cd099e 0x11e41c28653092a) (w 0xcdc01c8400805f 0x13041a8874f160a 0x19cc00184bf0e72 0xbc259403390ee)) (q (w 0x18e2017c4650686 0x10941f6840b0286 0xc4c1d083a30922 0x297421688050f5e) (w 0xbc40480330992 0x1fdc23880ef092a 0x54c341866d101e 0x201c12f890f0cbe)))) (q (q (q (w 0x1e6401385450faa 0x6c008801d003e 0xbe00f880b000a 0xd0c25984c912c5) (w 0x14642ea880908ca 0x197c3fb84710292 0x15143ea880704be 0x1400f8027005e)) (q (w 0x9e00880190036 0x27ca017c0d50619 0x98a019c0030022 0x844111805f0976) (w 0x30c079809f012e 0xe042164037809e 0x132426d880b107e 0xc8c394837d0312))) (q (q (w 0xf3412083431012 0xce432087f7078a 0x201c2ac833d0cda 0xfc081864f101e) (w 0x37c2658037027a 0x1d3c0278033019a 0xc43b87d5100e 0x5c00d82390032)) (q (w 0x74013802f000a 0x9c00b845b0022 0x4600c80050022 0x15dc25082b300c9) (w 0x25f40ad84ab0a5a 0x2c4e384d11022 0x2a1414c88090056 0x21dc339812900e6))))) (q (q (q (q (w 0x1d3a00ec427100e 0x5c175801d005e 0x9e23081290006 0x3f424d82b50019) (w 0xce06a80bf0a76 0x14c191854d0c51 0x17c4019874f003a 0x19cc00189c7074e)) (q (w 0x9c230812910ee 0xd8c327401d82b2 0x37c26580ed052e 0x9e00189f3019a) (w 0x35429d81270805 0x2192013c129004e 0x14ec20183230172 0x15c2019c0d5017e))) (q (q (w 0x101c1af832513e2 0x169201cc55d0806 0x15d4097826f0076 0x194c01c80f701e6) (w 0x20240158465070a 0x13c54282990136 0x9c019874f018e 0x21dc33980030aba)) (q (w 0x1e6400e8129100e 0x6c00c801108c2 0x2441914027800a 0x5140cd81f3018a) (w 0xac2d280210016 0x31c02782990136 0x21dc33981290e9e 0x1a442d281a28073)))) (q (q (q (w 0x132a01ec04f025e 0x8201fc0df006e 0x8604f80970266 0xe401e803f13e5) (w 0x174175802f0e9e 0x14001801d004e 0x4a440388770ce6 0x4400d801908c2)) (q (w 0x7602780208023 0x132c2af84d30195 0x7ac04d808d060a 0x4ec133800d0b4a) (w 0x3f401583c50172 0x64001865d0806 0x1fdc05f80d50012 0x5c00d87d5000a))) (q (q (w 0x1641bb836b001e 0x1455589c70646 0xcc21380110a76 0x84058802c8043) (w 0x35427a80d50006 0x146c26540218036 0x203a013c52304aa 0x42c013802d887a)) (q (w 0x1e6417084270fee 0x3c00b89c71022 0x7c3398011000a 0x6c00f87290036) (w 0x15da013c01f0f5e 0x1eba017c2b304aa 0x3141f14033803e 0xb6406681450806))))))) (q (q (q (q (q (q (w 0x100a011c51b0046 0xec1f1801d01e6 0x40c3488141018a 0xbc26580330046) (w 0x1e6400c80051536 0xc010874f009e 0x7c01388770ce6 0x2017c01b0022)) (q (w 0x42c086816d002a 0xa84011866b128e 0x3bc2658033047a 0x1d3c02780310f32) (w 0x21dc33980030042 0x1fdc25b8607004e 0x600d801f000a 0x4bc133803b0079))) (q (q (w 0x100c1f180c501fa 0x6400280df055e 0x7c3a788770ce6 0x9c001801b0042) (w 0xbc000880e802b 0xa2000c015003e 0x8ac13140158c7a 0xdf426484eb126e)) (q (w 0x99c07e80150646 0xec005834304de 0x150c01581ef1012 0x11c16c80970136) (w 0x77c09781030266 0x1fdc3cc8019027a 0x4400787d5000a 0xc010874f009e)))) (q (q (q (w 0x6c00f88770ce6 0x212007c001004e 0x10c01282630a86 0x844111805f008a) (w 0x132c04f8097003a 0x1400c80df01e6 0x843a7804f0022 0x401388770006)) (q (w 0x7c339800f0186 0x6d407f40018036 0x26a008c02b013e 0x2c2d281f704d2) (w 0x419180110076 0x843a7804f0032 0x30c01388770006 0x7c339800f018a))) (q (q (w 0x7cc43940018036 0x26c015800b0646 0x41258133012e 0x9c00780c3018a) (w 0x19cc43b874f009e 0x6c0028003003e 0x6c05180210032 0x252444987f08003)) (q (w 0x492007c001000b 0xb242c0807f0876 0x1b841e88799022a 0x4051800f07d6) (w 0x429f83ea801f 0x4059800f01b2 0xd1a002c001000a 0xe0c3f8881d0862))))) (q (q (q (q (w 0x3e00280010472 0x1c404850d0e9d 0x1e641f585810b16 0x141648239001e) (w 0xd2000c0030002 0x160008673023e 0x12c02780170281 0x4aa003c0010236)) (q (w 0x1d3c1e38117017e 0x19cc09480010006 0x56c0418806801f 0x2be4108880f01ce) (w 0x167c04a839f08b2 0x4200ac877012e 0x13cc4038af9006e 0x5402284c30a86))) (q (q (w 0xedc17f84cb009e 0x20442bf804b002e 0x2c01587f705ea 0x1400382f105da) (w 0x19cc18088770252 0x46000800f03b2 0x17c40382bf013d 0x130c026854306e6)) (q (w 0xc04131801106a2 0xbfc26581d9009e 0xbd4408857f0236 0xbb4005802b0fee) (w 0x14007800705e2 0x21dc09480010ce6 0x21dc00280070596 0x1e0008673001e)))) (q (q (q (w 0xbc41ab8b75015d 0x22c1db813b002e 0x4a40ec8007018a 0x13c000811b000a) (w 0x1e43b8673001e 0x5c1db80c50169 0x24001804d018e 0x3c027811b000a)) (q (w 0x21dc09480010ce6 0x78410c87ae8023 0x202c2768011073e 0x98c00388090fee) (w 0xbc43ea805f070e 0x5c12582f51022 0x24001804d018e 0x3c027811b000a))) (q (q (w 0x46339800110ee 0x4457c822f013d 0xbb4062800b0056 0x5c12583b705e2) (w 0x4a4001804d018e 0x408d8009000a 0x21dc339800f009e 0x30c176813a8023)) (q (w 0x105c0368728802b 0x31442a87d50686 0x8440da839f0202 0x2c01588ff012e) (w 0x7340e9804304c6 0x202400287f70382 0x21dc0278015000e 0x4a4339800f0236)))))) (q (q (q (q (w 0x262c42a40178002 0x25c04a8369036a 0x15406d40198056 0x6400582f10276) (w 0x5400b8011008a 0x3c08d804f000e 0x19cc0948001000a 0x94c16b400590ee)) (q (w 0x46c0e6800785fe 0x15c17882ef0e9e 0x4a400080030306 0x3e00288770ce6) (w 0x1e0008015000d 0x1112008c22f02ed 0x20241b284c901ea 0x203a00bc52f03f6))) (q (q (w 0x132c2af8017132e 0xac008880b000a 0x21dc007800b0252 0x37c15740118ce6) (w 0xc841de8010802f 0x5c00280a71022 0x4a443b800f0016 0x5fc213802c8023)) (q (w 0x21dc094802b076e 0xbd4408801101b6 0x24002800705b2 0x19cc08d80150016) (w 0x1600780010252 0xc8c1b882cd0495 0x25c0da8101018a 0xac002804311fe)))) (q (q (q (w 0x408d80150016 0x3c43b86730252 0x540ba800c800b 0x1d3c08b80d5017e) (w 0x4a40008003000a 0x1600788770ce6 0xc8c00682450181 0x197408b80d50056)) (q (w 0x1402780590e9e 0x4a43398877001e 0x2c94001c0010006 0x1e2308002800b) (w 0x13d406683010241 0x1eb419c81070bae 0x1c1d787a9112e 0x224c05386fb0002))) (q (q (w 0x1c7c0af84cb0abe 0x117400180050472 0x1600180a50006 0x1e00186670659) (w 0x10b2004c8930005 0x124c24382710866 0x25f42b8814b07fe 0x67c31986410cda)) (q (w 0x5744848339067a 0x229c1f783f50abe 0x2d941da84cb00ee 0x110c087826b09f6) (w 0x29c1cf8427130e 0x14230845d01c6 0x213c00480070006 0x4c00083030006))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h16 h43 h48 h55 h95 h96 h97 h100 h108 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4131,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2218 u108 108) u111 111),Z3574⟩,⟨Z342,(R Z1366 u31 31),(R Z2616 u55 55),Z3854⟩,⟨(R (R Z617 u80 80) u108 108),(R u127 (R u95 Z1594 95) 127),Z2898,(R Z3950 u43 43)⟩,⟨(R u82 Z907 82),Z1962,(R u63 Z3128 63),(R Z4041 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z406,Z1401,Z2673,Z3885⟩,⟨Z657,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z3967⟩,⟨Z963,Z2014,(R (R Z3224 u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z231 65),Z1260,Z2369,Z3739⟩,⟨Z489,Z1465,(R (R Z2748 u119 119) u125 125),Z3914⟩,⟨(R Z721 u80 80),Z1852,Z2995,(R Z3988 u96 96)⟩,⟨Z1023,(R Z2062 u100 100),(R u63 Z3271 63),(R Z4081 u43 43)⟩⟩,⟨⟨Z306,(R u82 Z1319 82),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3805⟩,⟨Z551,Z1504,Z2788,(R Z3931 u48 48)⟩,⟨(R u16 Z783 16),(R Z1903 u97 97),(R u63 Z3036 63),Z4022⟩,⟨Z1074,(R Z2112 u97 97),Z3462,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4136 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u95 Z1157 95),(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨Z350,(R u95 Z1372 95),Z2630,Z3866⟩,⟨Z628,(R u127 (R u95 Z1599 95) 127),(R (R Z2909 u119 119) u128 128),Z3955⟩,⟨Z922,(R Z1983 u55 55),(R u63 Z3138 63),Z4047⟩⟩,⟨⟨⟨Z172,Z4165,Z172,Z172⟩,Z1215,Z2339,Z3651⟩,⟨(R u1 Z426 1),Z1412,Z2691,Z3897⟩,⟨Z664,Z1765,(R Z2963 u125 125),(R Z3972 u48 48)⟩,⟨(R u18 Z981 18),Z2040,(R Z3229 u128 128),(R Z4067 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1271,Z2375,Z3765⟩,⟨(R Z509 u66 66),(R Z1473 u31 31),Z2753,Z3918⟩,⟨(R u16 Z725 16),Z1881,Z3003,(R Z3996 u43 43)⟩,⟨Z1038,(R Z2086 u43 43),Z3323,Z4093⟩⟩,⟨⟨Z318,(R u82 Z1328 82),Z2512,Z3817⟩,⟨Z558,Z1516,Z2795,Z3936⟩,⟨(R u16 Z791 16),(R u98 Z1932 98),Z3093,Z4028⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3491,(R Z4116 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4140 u48 48),Z88,Z88⟩,Z1182,Z2297,Z3595⟩,⟨Z391,Z1381,(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨Z645,(R u16 Z1620 16),Z2933,Z3959⟩,⟨Z935,Z1991,Z3195,Z4051⟩⟩,⟨⟨Z194,(R Z1229 u96 96),Z2359,Z3684⟩,⟨(R u65 Z443 65),Z1429,Z2700,Z3902⟩,⟨Z668,Z1791,Z2968,Z3977⟩,⟨(R u82 Z998 82),Z2047,(R u63 Z3237 63),(R Z4071 u96 96)⟩⟩,⟨⟨Z276,Z1282,Z2379,Z3786⟩,⟨(R Z534 u43 43),(R u95 Z1484 95),Z2762,Z3922⟩,⟨(R u95 Z762 95),Z1888,(R Z3015 u114 114),Z4006⟩,⟨Z1059,Z2096,Z3331,(R Z4103 u43 43)⟩⟩,⟨⟨Z329,(R u82 Z1334 82),(R (R Z2538 u97 97) u114 114),Z3829⟩,⟨(R u16 Z571 16),Z1534,(R Z2804 u114 114),Z3940⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4032⟩,⟨(R u82 Z1114 82),(R u98 Z2151 98),Z3538,(R Z4121 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4157,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1191,Z2307,Z3614⟩,⟨Z402,Z1395,Z2656,Z3881⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),Z2946,Z3963⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),Z3201,(R Z4056 u48 48)⟩⟩,⟨⟨(R u65 Z221 65),Z1242,Z2364,Z3726⟩,⟨(R u65 Z450 65),(R Z1441 u96 96),(R Z2726 u55 55),Z3908⟩,⟨Z704,(R (R Z1796 u97 97) u100 100),Z2978,Z3982⟩,⟨(R u82 Z1009 82),Z2057,(R u63 Z3265 63),(R Z4076 u96 96)⟩⟩,⟨⟨Z288,(R u18 Z1293 18),(R u63 Z2402 63),Z3792⟩,⟨Z545,Z1500,Z2781,Z3926⟩,⟨(R u16 Z778 16),Z1898,(R u63 Z3023 63),Z4017⟩,⟨Z1069,Z2103,Z3339,Z4108⟩⟩,⟨⟨Z335,Z1350,(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨(R Z612 u80 80),Z1546,(R Z2881 u55 55),Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1949 98),(R (R Z3123 u108 108) u128 128),Z4036⟩,⟨(R u82 Z1121 82),(R u98 Z2163 98),Z3543,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3575⟩,⟨Z344,(R Z1367 u31 31),(R Z2619 u55 55),Z3858⟩,⟨Z618,(R u127 (R u95 Z1595 95) 127),Z2904,Z3951⟩,⟨(R u82 Z910 82),Z1976,(R u63 Z3135 63),Z4044⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1211,(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨(R u1 Z417 1),Z1402,Z2678,Z3886⟩,⟨Z659,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R (R Z2960 u123 123) u125 125),Z3969⟩,⟨Z964,Z2017,(R (R Z3225 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z232 65),Z1265,Z2370,Z3741⟩,⟨Z497,(R Z1469 u31 31),(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨Z722,Z1866,Z2997,Z3993⟩,⟨Z1025,(R Z2063 u100 100),(R u63 Z3273 63),Z4083⟩⟩,⟨⟨Z308,(R u82 Z1322 82),Z2488,Z3806⟩,⟨Z554,Z1507,Z2789,Z3932⟩,⟨(R u16 Z785 16),Z1905,Z3071,(R Z4023 u43 43)⟩,⟨Z1076,(R Z2115 u97 97),Z3465,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4137 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 Z1166 95),(R (R Z2245 u43 43) u48 48),Z3591⟩,⟨Z351,(R u95 Z1373 95),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨Z634,(R (R u95 Z1600 95) u96 96),(R (R Z2910 u119 119) u128 128),Z3956⟩,⟨Z924,(R Z1984 u55 55),(R u63 Z3139 63),Z4048⟩⟩,⟨⟨⟨Z184,Z4166,Z184,Z184⟩,Z1218,Z2356,Z3665⟩,⟨(R u65 Z434 65),Z1413,(R (R Z2696 u100 100) u114 114),Z3899⟩,⟨Z665,(R Z1768 u43 43),(R (R Z2964 u123 123) u125 125),Z3973⟩,⟨(R u18 Z983 18),Z2041,(R u63 Z3232 63),(R (R Z4068 u43 43) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,Z2376,Z3773⟩,⟨(R Z510 u66 66),(R u95 Z1474 95),Z2755,Z3919⟩,⟨(R u16 Z726 16),Z1882,Z3004,Z3998⟩,⟨Z1053,Z2091,Z3325,Z4095⟩⟩,⟨⟨Z319,(R u82 Z1329 82),Z2513,Z3823⟩,⟨Z559,Z1521,(R Z2800 u114 114),Z3937⟩,⟨(R u16 Z794 16),(R u98 Z1936 98),Z3094,Z4029⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3495,(R Z4118 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4153,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1184,Z2299,Z3596⟩,⟨Z398,(R u95 Z1384 95),Z2647,Z3877⟩,⟨Z646,(R u16 Z1623 16),Z2934,Z3960⟩,⟨Z936,Z1997,Z3198,Z4053⟩⟩,⟨⟨(R u1 Z205 1),(R Z1230 u96 96),Z2361,Z3686⟩,⟨(R u65 Z446 65),Z1430,(R Z2721 u55 55),(R Z3903 u96 96)⟩,⟨Z670,Z1792,Z2969,Z3978⟩,⟨(R u82 Z1000 82),Z2051,(R u63 Z3239 63),(R Z4073 u96 96)⟩⟩,⟨⟨Z277,Z1285,Z2380,Z3787⟩,⟨Z539,(R u95 Z1485 95),Z2767,Z3923⟩,⟨(R u95 Z764 95),Z1892,(R Z3016 u114 114),Z4008⟩,⟨Z1063,Z2097,Z3333,Z4104⟩⟩,⟨⟨Z330,Z1341,(R (R Z2539 u97 97) u114 114),Z3830⟩,⟨Z593,Z1535,(R Z2805 u114 114),Z3941⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z4033⟩,⟨(R u82 Z1115 82),(R u98 Z2152 98),Z3539,(R Z4122 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1192,Z2309,Z3615⟩,⟨(R Z403 u80 80),Z1397,Z2657,Z3882⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),Z2947,Z3964⟩,⟨Z953,(R (R Z2009 u111 111) u119 119),Z3220,Z4059⟩⟩,⟨⟨(R u65 Z225 65),Z1247,Z2365,Z3732⟩,⟨(R u65 Z452 65),(R Z1442 u96 96),Z2732,(R Z3909 u48 48)⟩,⟨(R Z718 u80 80),(R u34 Z1801 34),Z2991,Z3984⟩,⟨(R u82 Z1010 82),(R Z2058 u100 100),(R u63 Z3266 63),(R Z4077 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1297 18),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3799⟩,⟨Z546,Z1501,Z2782,Z3928⟩,⟨(R u16 Z779 16),(R Z1899 u97 97),(R u63 Z3025 63),Z4018⟩,⟨Z1070,Z2106,Z3341,Z4109⟩⟩,⟨⟨Z336,Z1356,(R u34 (R u18 Z2561 18) 34),Z3839⟩,⟨(R (R Z613 u80 80) u108 108),(R Z1547 u96 96),(R Z2883 u55 55),(R Z3946 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R u63 Z3125 63),Z4038⟩,⟨Z1129,(R Z2166 u108 108),Z3553,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2220 u108 108) u123 123),Z3577⟩,⟨Z347,(R u95 Z1368 95),(R Z2620 u55 55),Z3861⟩,⟨Z621,(R u127 (R u95 Z1597 95) 127),(R (R Z2906 u119 119) u128 128),(R Z3952 u48 48)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1979 u55 55),(R u63 Z3136 63),Z4045⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1212,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R u1 Z420 1),Z1404,Z2680,Z3895⟩,⟨Z660,Z1746,(R (R Z2961 u123 123) u125 125),(R Z3970 u43 43)⟩,⟨Z967,Z2021,(R (R Z3226 u125 125) u128 128),Z4064⟩⟩,⟨⟨(R u65 Z233 65),Z1267,Z2371,Z3756⟩,⟨Z498,(R Z1470 u31 31),(R Z2751 u125 125),Z3916⟩,⟨(R Z723 u80 80),Z1875,Z2998,Z3994⟩,⟨Z1032,Z2064,Z3317,(R Z4085 u48 48)⟩⟩,⟨⟨Z309,(R u82 Z1323 82),Z2499,Z3808⟩,⟨Z556,Z1510,Z2793,Z3934⟩,⟨(R u16 Z788 16),(R u34 Z1911 34),Z3091,Z4024⟩,⟨(R u18 Z1081 18),(R Z2116 u97 97),Z3467,(R Z4114 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4138 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u95 Z1172 95),Z2276,Z3593⟩,⟨Z352,(R u95 Z1378 95),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨Z637,Z1617,Z2912,Z3957⟩,⟨Z926,Z1985,(R u63 Z3140 63),Z4049⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4167,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1224,Z2357,Z3680⟩,⟨(R u65 Z437 65),Z1424,(R (R Z2697 u100 100) u114 114),Z3900⟩,⟨Z666,Z1789,Z2965,Z3975⟩,⟨(R u18 Z985 18),Z2045,(R u63 Z3233 63),(R Z4069 u96 96)⟩⟩,⟨⟨Z244,Z1277,Z2377,Z3774⟩,⟨Z512,(R u95 Z1475 95),Z2756,Z3920⟩,⟨(R Z750 u31 31),Z1886,Z3007,(R Z3999 u48 48)⟩,⟨Z1057,Z2093,Z3327,Z4099⟩⟩,⟨⟨Z320,(R u82 Z1331 82),Z2525,Z3826⟩,⟨Z562,Z1532,(R Z2801 u114 114),Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3096,Z4030⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3496,(R Z4119 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,Z2300,Z3604⟩,⟨(R Z400 u80 80),(R Z1391 u123 123),Z2652,Z3879⟩,⟨Z648,(R Z1628 u31 31),Z2935,Z3961⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),Z3199,(R Z4054 u43 43)⟩⟩,⟨⟨(R u1 Z206 1),Z1235,Z2362,Z3688⟩,⟨(R u65 Z447 65),Z1436,(R Z2722 u55 55),Z3904⟩,⟨Z702,(R (R Z1794 u97 97) u100 100),Z2972,Z3979⟩,⟨(R u82 Z1007 82),Z2052,(R u63 Z3242 63),(R Z4074 u96 96)⟩⟩,⟨⟨Z282,Z1286,(R u63 Z2396 63),Z3789⟩,⟨Z542,(R u95 Z1487 95),Z2768,Z3924⟩,⟨(R u95 Z767 95),Z1893,(R Z3017 u114 114),Z4012⟩,⟨Z1064,Z2100,Z3335,(R Z4105 u48 48)⟩⟩,⟨⟨Z331,Z1343,(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z594,Z1536,Z2859,Z3943⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4034⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3540,(R Z4123 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨(R Z404 u80 80),Z1399,Z2664,Z3883⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),Z2948,Z3965⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),Z3222,Z4060⟩⟩,⟨⟨(R u65 Z226 65),Z1248,Z2367,Z3733⟩,⟨Z455,Z1447,Z2736,Z3912⟩,⟨(R Z719 u80 80),(R u34 Z1802 34),Z2992,Z3986⟩,⟨(R u82 Z1011 82),(R Z2059 u100 100),(R u63 Z3268 63),(R Z4078 u96 96)⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1299 18),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3801⟩,⟨Z547,Z1502,Z2783,(R Z3929 u43 43)⟩,⟨(R u16 Z780 16),(R Z1900 u97 97),(R u63 Z3029 63),(R Z4019 u96 96)⟩,⟨Z1071,Z2109,Z3427,Z4110⟩⟩,⟨⟨Z340,(R Z1363 u31 31),Z2594,Z3841⟩,⟨(R (R Z614 u80 80) u108 108),(R Z1548 u96 96),(R Z2884 u55 55),Z3947⟩,⟨(R u82 Z902 82),Z1955,(R u63 Z3126 63),(R Z4039 u43 43)⟩,⟨Z1130,Z2211,Z3560,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4135 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3579⟩,⟨Z349,Z1370,Z2623,Z3864⟩,⟨Z622,(R u127 (R u95 Z1598 95) 127),(R (R Z2907 u119 119) u128 128),Z3953⟩,⟨Z917,(R Z1982 u55 55),(R u63 Z3137 63),Z4046⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2329,Z3641⟩,⟨(R u1 Z423 1),Z1407,Z2682,Z3896⟩,⟨Z663,Z1752,(R Z2962 u123 123),Z3971⟩,⟨(R u18 Z974 18),Z2039,(R (R Z3227 u125 125) u128 128),(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1268,Z2374,Z3763⟩,⟨(R Z506 u66 66),(R Z1471 u31 31),(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨Z724,Z1880,Z3001,(R Z3995 u43 43)⟩,⟨Z1037,Z2070,Z3318,Z4091⟩⟩,⟨⟨Z310,(R u82 Z1325 82),Z2511,Z3809⟩,⟨Z557,Z1513,Z2794,Z3935⟩,⟨(R u16 Z789 16),(R u34 Z1916 34),Z3092,(R Z4025 u48 48)⟩,⟨(R u18 Z1087 18),Z2117,Z3488,(R (R Z4115 u43 43) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4139 u48 48),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1178 u119 119),Z2283,Z3594⟩,⟨Z380,(R u95 Z1379 95),(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨Z638,(R u16 Z1618 16),Z2922,Z3958⟩,⟨Z934,Z1988,Z3177,(R Z4050 u96 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),Z1227,Z2358,Z3682⟩,⟨(R u65 Z441 65),Z1428,(R (R Z2699 u100 100) u114 114),Z3901⟩,⟨Z667,Z1790,Z2966,Z3976⟩,⟨(R u82 Z997 82),Z2046,(R u63 Z3235 63),(R (R Z4070 u48 48) u96 96)⟩⟩,⟨⟨Z275,Z1280,Z2378,Z3784⟩,⟨Z518,Z1479,Z2757,Z3921⟩,⟨Z761,Z1887,(R Z3013 u114 114),(R Z4000 u48 48)⟩,⟨Z1058,Z2094,Z3328,Z4101⟩⟩,⟨⟨Z328,(R u82 Z1332 82),(R (R Z2537 u97 97) u114 114),Z3827⟩,⟨Z565,Z1533,(R Z2802 u114 114),Z3939⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z3112,Z4031⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3536,(R Z4120 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,Z2302,Z3613⟩,⟨(R Z401 u80 80),Z1394,Z2654,Z3880⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),Z2938,Z3962⟩,⟨Z950,(R Z2006 u111 111),Z3200,Z4055⟩⟩,⟨⟨(R u1 Z212 1),Z1236,Z2363,Z3697⟩,⟨(R u65 Z449 65),Z1440,(R Z2724 u55 55),(R Z3907 u43 43)⟩,⟨Z703,(R (R Z1795 u97 97) u100 100),Z2977,Z3980⟩,⟨(R u82 Z1008 82),Z2053,(R u63 (R (R Z3247 u31 31) u55 55) 63),(R Z4075 u96 96)⟩⟩,⟨⟨Z287,Z1288,(R u63 Z2398 63),Z3791⟩,⟨Z543,(R Z1498 u125 125),Z2779,(R Z3925 u96 96)⟩,⟨(R (R Z772 u80 80) u111 111),Z1894,(R u63 Z3019 63),Z4014⟩,⟨Z1065,Z2102,Z3337,Z4106⟩⟩,⟨⟨Z333,Z1345,(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨Z599,Z1545,(R Z2880 u55 55),Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4035 u96 96)⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3542,(R Z4124 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,(R Z2324 u111 111),Z3619⟩,⟨(R Z405 u80 80),Z1400,Z2665,Z3884⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z2958,(R Z3966 u96 96)⟩,⟨Z962,Z2011,Z3223,Z4061⟩⟩,⟨⟨(R u65 Z227 65),Z1259,Z2368,Z3735⟩,⟨Z486,Z1455,(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨(R Z720 u80 80),(R u34 Z1810 34),Z2994,(R Z3987 u96 96)⟩,⟨(R u82 Z1012 82),(R Z2060 u100 100),(R u63 Z3269 63),Z4079⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3803⟩,⟨Z548,Z1503,Z2787,Z3930⟩,⟨(R u16 Z782 16),(R Z1901 u97 97),(R u63 Z3031 63),Z4020⟩,⟨Z1072,(R Z2111 u97 97),Z3460,Z4111⟩⟩,⟨⟨Z341,(R Z1364 u31 31),(R Z2615 u55 55),Z3848⟩,⟨(R (R Z616 u80 80) u108 108),(R u127 (R u95 Z1592 95) 127),Z2897,Z3949⟩,⟨(R u82 Z906 82),Z1958,(R u63 Z3127 63),Z4040⟩,⟨Z1141,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3572,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
