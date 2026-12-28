import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568945 : Store4 := (node (node (node (node (node (lf 155655) (lf 8781442908838841073806) (lf 66526963769369) (lf 3342663)) (node (lf 79174434898054) (lf 66524279136281) (lf 16040878247) (lf 95667175669776)) (node (lf 88520954929289) (lf 47834058006599) (lf 7852679219) (lf 548899)) (node (lf 106113677893785) (lf 53331750412361) (lf 3326211) (lf 786510))) (node (node (lf 11208302727) (lf 62126769446929) (lf 14832722075) (lf 3408225)) (node (lf 7674638256168252850316) (lf 103366643761306) (lf 59930564976683) (lf 95667712540696)) (node (lf 32437673615371) (lf 14027399367) (lf 139104664576213) (lf 11677769774)) (node (lf 100617059360903) (lf 131955422724240) (lf 3490077) (lf 16107044960))) (node (node (lf 1812062219) (lf 16308986035) (lf 68725718556701) (lf 3539307)) (node (lf 46731190542357) (lf 16980091067) (lf 68727060930605) (lf 100066027552796)) (node (lf 85837127663781805736280076) (lf 13758980235) (lf 8121131097) (lf 136351656640566)) (node (lf 58827831877675) (lf 7852433429) (lf 3162411) (lf 136355683172466))) (node (node (lf 86321394720907) (lf 3825655847) (lf 12986944727638820388896) (lf 3309943)) (node (lf 100615582834835) (lf 106115489988768) (lf 16040943791) (lf 12482723870)) (node (lf 35736342749213) (lf 14832771277) (lf 1711436585126035516) (lf 12885688384)) (node (lf 3288703019) (lf 119311441649815) (lf 3522875) (lf 3288703019)))) (node (node (node (lf 1204359) (lf 1450033) (lf 136903762043081) (lf 3342667)) (node (lf 44533509398541) (lf 11511308765289750265880) (lf 130857454813350) (lf 9664225296)) (node (lf 7969714099905612644488) (lf 13490512007) (lf 134706483716275) (lf 15704342563)) (node (lf 105563922071704) (lf 53331750412305) (lf 3547567) (lf 16241279054))) (node (node (lf 13355835527) (lf 132504104607889) (lf 122060556353738) (lf 3539297)) (node (lf 1543675923) (lf 35738222026781) (lf 1630361895557480490) (lf 10201096216)) (node (lf 10537361547) (lf 14564335817) (lf 16980582645) (lf 136351119769646)) (node (lf 100067236438150) (lf 16309199059) (lf 3473695) (lf 15704342629))) (node (node (lf 10403029131) (lf 133602945163411) (lf 14832738461) (lf 3285391)) (node (lf 1237015) (lf 139101174472861) (lf 139104396091627) (lf 10469621788)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 8120901689) (lf 12482887738)) (node (lf 58827831861259) (lf 14832836821) (lf 3457327) (lf 58827831861259))) (node (node (lf 112160656171146) (lf 3691307031) (lf 16242262243) (lf 3219847)) (node (lf 118209782161559) (lf 811075) (lf 1657386792527921200) (lf 14362001438)) (node (lf 53328528793625) (lf 14832738445) (lf 139104597278908) (lf 133053792796736)) (node (lf 7315267629) (lf 999917878962077846) (lf 3408193) (lf 7315267629)))) (node (node (node (lf 1006706695) (lf 62125695688745) (lf 136903761928345) (lf 3490127)) (node (lf 97316511015053) (lf 1414163272303001626) (lf 1908841) (lf 9664503824)) (node (lf 972865490711117960) (lf 5436416071) (lf 134156727894194) (lf 16912449571)) (node (lf 417827) (lf 62128917192777) (lf 3457297) (lf 14362124374))) (node (node (lf 22541666230281) (lf 131954281685136) (lf 120960373571738) (lf 3178857)) (node (lf 10403111059) (lf 35738221912093) (lf 1071986469458690218) (lf 128653061865496)) (node (lf 837755303000948874) (lf 14564270217) (lf 991319) (lf 12214362166)) (node (lf 3288670217) (lf 16309182611) (lf 3195173) (lf 16912449637))) (node (node (lf 11476787339) (lf 2007219) (lf 1135028616360984732) (lf 3482023)) (node (lf 47830836387863) (lf 1441187618913452080) (lf 138554573168874) (lf 128653330300956)) (node (lf 17044242358287) (lf 5436448781) (lf 16712106216) (lf 128655343566906)) (node (lf 102816082649227) (lf 5973401671) (lf 3309875) (lf 102816082649227))) (node (node (lf 43433863553039) (lf 12282380454) (lf 958565) (lf 3473789)) (node (lf 963853893275631750) (lf 630857) (lf 132507192107185) (lf 16107044894)) (node (lf 53328528777241) (lf 1504246261309063238) (lf 1958111) (lf 14362001475)) (node (lf 11142049619144025096206) (lf 53332287348809) (lf 3547567) (lf 11142049619144025096206)))) (node (node (node (lf 2617434119) (lf 35737416605713) (lf 14967087307) (lf 3211609)) (node (lf 114910844690577) (lf 102816351084699) (lf 16712016073) (lf 136349106503696)) (node (lf 32437673631771) (lf 7047094345) (lf 13724918087124272316500) (lf 11677491246)) (node (lf 1368103) (lf 132505178546321) (lf 3424537) (lf 136353804124246))) (node (node (lf 109961364447366) (lf 11289920813158002606098) (lf 53332555767837) (lf 3359083)) (node (lf 14161240211) (lf 12953559227) (lf 68727060930667) (lf 138548666662936)) (node (lf 51131384569883) (lf 58829174300683) (lf 712759) (lf 12214640694)) (node (lf 7046766601) (lf 7852466261) (lf 3326245) (lf 138554169589866))) (node (node (lf 13624500363) (lf 134153036513428) (lf 1585320401323098192) (lf 3342709)) (node (lf 30238650327047) (lf 106115557105825) (lf 16175194347) (lf 138548935098396)) (node (lf 1288046537603203086) (lf 14027432139) (lf 2072701) (lf 138550948364346)) (node (lf 102266259726474) (lf 122610110882003) (lf 3359035) (lf 102266259726474))) (node (node (lf 43433863536647) (lf 100617260679318) (lf 16040927431) (lf 83572547584016)) (node (lf 48932092846089) (lf 1745097) (lf 1085498367919390896) (lf 11677319203)) (node (lf 53328528744465) (lf 1712209) (lf 3195139) (lf 16241279043)) (node (lf 1360112928808026126) (lf 66526963769429) (lf 3293509) (lf 1360112928808026126))))) (node (node (node (node (lf 548871) (lf 1071953480082866318) (lf 103972048106303450790821912) (lf 3162443)) (node (lf 95667109314694) (lf 35737953443865) (lf 15235342503) (lf 100065222246416)) (node (lf 119307817394327) (lf 47834057990151) (lf 64329148555315) (lf 639011)) (node (lf 106113677893777) (lf 62127843434569) (lf 3350935) (lf 827470))) (node (node (lf 13355786375) (lf 106114751783057) (lf 14967005387) (lf 3473761)) (node (lf 7674638256168252850312) (lf 102816283967642) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 10404224881745549475850) (lf 14564270279) (lf 16980549875) (lf 128654538260526)) (node (lf 12282355879) (lf 1728595) (lf 3359007) (lf 16241279072))) (node (node (lf 2885804043) (lf 16308920467) (lf 16980353237) (lf 3244397)) (node (lf 86321931657363) (lf 139100906021021) (lf 110016382146554406048989228) (lf 102265050841116)) (node (lf 86322065875085) (lf 15772246155) (lf 8121131065) (lf 138550679928886)) (node (lf 32438747488267) (lf 14564368595) (lf 3244331) (lf 138554706460786))) (node (node (lf 112709673787531) (lf 3825655831) (lf 1859683) (lf 3342711)) (node (lf 118207768879251) (lf 12953452704) (lf 1958063) (lf 12885426206)) (node (lf 53328528793629) (lf 15906513101) (lf 139104664527037) (lf 12885729344)) (node (lf 4094009387) (lf 118211661586583) (lf 3277117) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 35737416622125) (lf 119311441666201) (lf 3359055)) (node (lf 82209907356971112272592904) (lf 1531963) (lf 127558517047462) (lf 9664315408)) (node (lf 972865490711134356) (lf 14430036103) (lf 134706483585203) (lf 16107044899)) (node (lf 105563922071696) (lf 62127843434513) (lf 3383707) (lf 16643981390))) (node (node (lf 11208417415) (lf 105564995960976) (lf 999920077649821850) (lf 3162467)) (node (lf 1812111379) (lf 68723839311931) (lf 130307900334251) (lf 10201186328)) (node (lf 12550643867) (lf 15638077641) (lf 16712114389) (lf 138550143057966)) (node (lf 3825541159) (lf 16309215443) (lf 3490079) (lf 16107044965))) (node (node (lf 11476770955) (lf 133603213598867) (lf 16980353181) (lf 3375473)) (node (lf 17044108140563) (lf 16980091037) (lf 132507057873101) (lf 117658213859356)) (node (lf 8117414155484147122316) (lf 6241755211) (lf 66527500640313) (lf 117660227125306)) (node (lf 90067113590792198824411146) (lf 16443449557) (lf 3506479) (lf 90067113590792198824411146))) (node (node (lf 1171471) (lf 11437233557518980268054) (lf 827491) (lf 3375485)) (node (lf 118209782145171) (lf 598083) (lf 13577312604388730732592) (lf 786462)) (node (lf 35736342749201) (lf 15906480269) (lf 139104060407996) (lf 136352327729216)) (node (lf 4094009357) (lf 999917328870719638) (lf 3473729) (lf 4094009357)))) (node (node (node (lf 1543626759) (lf 35737416622097) (lf 977398781112287384) (lf 3539279)) (node (lf 97316510998665) (lf 1414163272302936090) (lf 13282196222757233557544) (lf 128652524994576)) (node (lf 1269787) (lf 5973286983) (lf 134156727763122) (lf 100067235512366)) (node (lf 811043) (lf 53331750363153) (lf 3490065) (lf 128657222615126))) (node (node (lf 84122371432583) (lf 1466419) (lf 122059885199514) (lf 3211625)) (node (lf 12013723795) (lf 68723839311917) (lf 1071986469458493610) (lf 131951596797976)) (node (lf 1286173) (lf 15638012041) (lf 991287) (lf 12214452278)) (node (lf 7046832169) (lf 1089988771796639890) (lf 3227941) (lf 131957099724906))) (node (node (lf 13624270987) (lf 1548437) (lf 1827031) (lf 3506545)) (node (lf 47832447000599) (lf 1441187618913452064) (lf 131957302051020) (lf 131951865233436)) (node (lf 1288047087694594070) (lf 7315628109) (lf 16712106200) (lf 131953878499386)) (node (lf 129205167055019) (lf 5973401623) (lf 3326259) (lf 129205167055019))) (node (node (lf 43432789794827) (lf 12282380438) (lf 16040927459) (lf 3506557)) (node (lf 963870385950048390) (lf 696393) (lf 132507057856689) (lf 16241279006)) (node (lf 35736342732817) (lf 1504246261309063182) (lf 1949918) (lf 786499)) (node (lf 1360113478899417126) (lf 66526963769431) (lf 3178821) (lf 1360113478899417126)))) (node (node (node (lf 4764917767) (lf 62126769446957) (lf 14967087259) (lf 3277145)) (node (lf 6493974569610265067656) (lf 846779546229620890) (lf 136905372803273) (lf 138548129792016)) (node (lf 32437539397651) (lf 7047159881) (lf 139104933028083) (lf 11677581358)) (node (lf 30239724216359) (lf 131955422757064) (lf 3522841) (lf 138552827412566))) (node (node (lf 1138699) (lf 12550856883) (lf 68725987057741) (lf 3391851)) (node (lf 14161436819) (lf 106115557187741) (lf 62129722712141) (lf 10469228572)) (node (lf 51131384569877) (lf 12175202411205714526218) (lf 1684412238985347126) (lf 128655075131446)) (node (lf 1400875) (lf 5973385237) (lf 3162407) (lf 133057014022256))) (node (node (lf 15944059559947) (lf 1499191) (lf 1585320401323098144) (lf 3162487)) (node (lf 47830836371463) (lf 106115489988768) (lf 1974511) (lf 286750)) (node (lf 1318945) (lf 14832738507) (lf 1711436585663037532) (lf 12885450816)) (node (lf 128655344124075) (lf 119311441748167) (lf 3391803) (lf 128655344124075))) (node (node (lf 43433863667727) (lf 35737953558569) (lf 16040927399) (lf 85771570872336)) (node (lf 84628054144109948558278664) (lf 1745101) (lf 1085498367650955440) (lf 12214255651)) (node (lf 53330676293657) (lf 53331750412365) (lf 3227907) (lf 16643981379)) (node (lf 97318524510351) (lf 53332287332377) (lf 3342661) (lf 97318524510351))))) (node (node (node (node (lf 9518817198302440800262) (lf 1071953480082833550) (lf 136903762043093) (lf 3195211)) (node (lf 1187857) (lf 66524816023593) (lf 16040648871) (lf 102264245534736)) (node (lf 119307280507017) (lf 12027664485213765386246) (lf 7718330419) (lf 14362001443)) (node (lf 106113677861009) (lf 44535523123217) (lf 3482023) (lf 15704342606))) (node (node (lf 10134610055) (lf 132504104607919) (lf 14967005339) (lf 3490145)) (node (lf 7674638256168252833928) (lf 1548349) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 10537361555) (lf 15638012103) (lf 16443662549) (lf 131953073193006)) (node (lf 11745419399) (lf 14430150867) (lf 3408159) (lf 16643981408))) (node (node (lf 2885902347) (lf 102816619585683) (lf 14832803997) (lf 3309933)) (node (lf 10537345173) (lf 12953559197) (lf 110016824868412175078228012) (lf 105563585773596)) (node (lf 6936696433977169445004) (lf 128656552321162) (lf 8121032793) (lf 105565599039546)) (node (lf 58827831894059) (lf 14832804051) (lf 3359023) (lf 138555109113976))) (node (node (lf 112710479126669) (lf 3691405351) (lf 13060808269526108487714) (lf 3449251)) (node (lf 100615582834823) (lf 581699) (lf 1974385) (lf 548894)) (node (lf 18144022437905) (lf 14027432077) (lf 139104597410012) (lf 128655746220096)) (node (lf 4094042157) (lf 999917878962176198) (lf 3350935) (lf 4094042157)))) (node (node (node (lf 9799024774) (lf 62125695688749) (lf 136903762043033) (lf 3408207)) (node (lf 82209907429036952849072140) (lf 33539064422427) (lf 130857454583974) (lf 117657408552976)) (node (lf 972861642219094152) (lf 117661167575174) (lf 133605898215603) (lf 16241279011)) (node (lf 319523) (lf 62128917192781) (lf 3195149) (lf 16912449614))) (node (node (lf 13355901063) (lf 131954281685166) (lf 122060556353690) (lf 3309923)) (node (lf 1812127763) (lf 68723570860077) (lf 130307900137643) (lf 117657945423896)) (node (lf 12550627475) (lf 14027399305) (lf 16980549845) (lf 102266795671606)) (node (lf 7046766631) (lf 14430134419) (lf 3522847) (lf 16241279077))) (node (node (lf 13624254603) (lf 1548467) (lf 139103053717661) (lf 3408241)) (node (lf 17044108140551) (lf 1581121) (lf 139104127639757) (lf 10469769244)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 136905641238745) (lf 12483035194)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 3522863) (lf 90068884478223274941366282))) (node (node (lf 25840603766799) (lf 100617327796375) (lf 860261) (lf 3391869)) (node (lf 118209782145159) (lf 630851) (lf 1657386792527724592) (lf 827422)) (node (lf 53328528793617) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 138551351017536)) (node (lf 7315365933) (lf 1777753) (lf 3506497) (lf 7315365933)))) (node (node (node (lf 2617368583) (lf 62126769446959) (lf 1117012018828214424) (lf 3359063)) (node (lf 114910844559501) (lf 1414162721943142426) (lf 16712081641) (lf 131951059927056)) (node (lf 17044376608787) (lf 7047028807) (lf 133605831098546) (lf 102266258800686)) (node (lf 368681) (lf 62128917192721) (lf 3522833) (lf 131955757547606))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 1810525) (lf 3309929)) (node (lf 14161207443) (lf 68723839311901) (lf 1071985919098699946) (lf 133051108442136)) (node (lf 33537051025429) (lf 1663051) (lf 942167) (lf 117659958689846)) (node (lf 3825541129) (lf 1744981) (lf 3260709) (lf 133056611369066))) (node (node (lf 11476885643) (lf 2007229) (lf 53332555800657) (lf 3539313)) (node (lf 30238650327059) (lf 1441187618913386528) (lf 138554371817676) (lf 133051376877596)) (node (lf 1288047087694594062) (lf 6241755149) (lf 136905574121688) (lf 133053390143546)) (node (lf 129204361715851) (lf 5839052823) (lf 3359031) (lf 129204361715851))) (node (node (lf 43433863536651) (lf 100617260679318) (lf 15638225095) (lf 3539325)) (node (lf 1253401) (lf 11953940565911115726914) (lf 1085498367919587536) (lf 16643981342)) (node (lf 53328528777233) (lf 1504246261309030414) (lf 3162371) (lf 15704342595)) (node (lf 1360113478899417102) (lf 53332287348761) (lf 3195205) (lf 1360113478899417102)))) (node (node (node (lf 4765048839) (lf 35737416572945) (lf 14832787659) (lf 3318163)) (node (lf 7674566190327676371080) (lf 103366643826858) (lf 136355549880520) (lf 85772107743256)) (node (lf 32437539397643) (lf 5973286921) (lf 136905641320661) (lf 117659421818926)) (node (lf 30239724199943) (lf 114912656949392) (lf 3277083) (lf 827488))) (node (node (lf 1006739467) (lf 12282388627) (lf 53332555702301) (lf 3457387)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 62129722712109) (lf 10469269532)) (node (lf 85835946946058649289785356) (lf 12175328511995280900106) (lf 2039929) (lf 131953610063926)) (node (lf 32438747504683) (lf 7852499029) (lf 3211559) (lf 136355548954736))) (node (node (lf 24740957921293) (lf 3825655859) (lf 1585320401323032608) (lf 3252619)) (node (lf 47832447049751) (lf 12953551024) (lf 16175194287) (lf 11677319198)) (node (lf 18144022470681) (lf 15906480331) (lf 1711436585663037500) (lf 12885540928)) (node (lf 128654538793098) (lf 119311441748119) (lf 3473723) (lf 128654538793098))) (node (node (lf 96216999387275) (lf 35737953558553) (lf 15637995687) (lf 9663922192)) (node (lf 84628054252200188107210772) (lf 14228750536) (lf 1990771) (lf 12482723875)) (node (lf 53330676293649) (lf 62127843434573) (lf 3260675) (lf 16912449603)) (node (lf 97318524477583) (lf 66526963769417) (lf 3211591) (lf 97318524477583))))) (node (node (node (node (lf 1138823) (lf 1071952929991475342) (lf 119311441764505) (lf 3244363)) (node (lf 44531361898509) (lf 66524816023577) (lf 130857454813382) (lf 105562780467216)) (node (lf 720660063086346376) (lf 14430052551) (lf 134706483716307) (lf 786467)) (node (lf 88521156264080) (lf 62128917192783) (lf 3514795) (lf 16107044942))) (node (node (lf 11208351879) (lf 132503030849681) (lf 14161633435) (lf 3514795)) (node (lf 1204243) (lf 35738222026797) (lf 1630362445917274154) (lf 105563317338136)) (node (lf 102814874558603) (lf 13490512009) (lf 139104933028053) (lf 133052584837166)) (node (lf 12282290311) (lf 133605092925651) (lf 3440927) (lf 16912449632))) (node (node (lf 5033385995) (lf 133603213631667) (lf 16980353229) (lf 3342701)) (node (lf 117108525703317) (lf 16980123837) (lf 110016824881924623227781164) (lf 10469531676)) (node (lf 8117288054694580748428) (lf 1679437) (lf 8121032761) (lf 12482797626)) (node (lf 58827026554891) (lf 16443416787) (lf 3408175) (lf 58827026554891))) (node (node (lf 112159850864778) (lf 3691405335) (lf 16309379299) (lf 3187075)) (node (lf 118207768879239) (lf 614467) (lf 1657386792527921232) (lf 639006)) (node (lf 35736342749209) (lf 15906611405) (lf 139104597409980) (lf 131954281152576)) (node (lf 3288702989) (lf 999917878962176150) (lf 3375425) (lf 3288702989)))) (node (node (node (lf 1105927) (lf 35737416622121) (lf 136903762026649) (lf 3457359)) (node (lf 82209907429036952849072136) (lf 1414163272303001642) (lf 130857051930790) (lf 9664462864)) (node (lf 972865490711134344) (lf 1646665) (lf 134156727894226) (lf 16643981347)) (node (lf 352291) (lf 53331750395921) (lf 3326221) (lf 14362083414))) (node (node (lf 13356032135) (lf 131953275027600) (lf 122060556288154) (lf 3342691)) (node (lf 3422773267) (lf 68723570860061) (lf 1071986469458690250) (lf 10201333784)) (node (lf 12550627467) (lf 15638143177) (lf 991347) (lf 105565330604086)) (node (lf 3825606697) (lf 133605092909203) (lf 3178789) (lf 16643981413))) (node (node (lf 10403045515) (lf 1466517) (lf 139103053652125) (lf 3457393)) (node (lf 30238650343447) (lf 35738222010417) (lf 139104396091597) (lf 10469810204)) (node (lf 18144022454287) (lf 7315529805) (lf 136905574121688) (lf 12483076154)) (node (lf 90068884532266470469812234) (lf 1761367) (lf 3162419) (lf 90068884532266470469812234))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 893029) (lf 3416479)) (node (lf 819738705199775878) (lf 696387) (lf 1657386792259289136) (lf 15704342558)) (node (lf 53330676293663) (lf 44535523139599) (lf 1139544861982818492) (lf 639043)) (node (lf 1433647) (lf 53332287348821) (lf 3522881) (lf 1433647)))) (node (node (node (lf 4764852231) (lf 62125695688721) (lf 14967087315) (lf 3178841)) (node (lf 97317584773257) (lf 103916399648923) (lf 16175145161) (lf 133050571571216)) (node (lf 17044376608779) (lf 5973352521) (lf 2007157) (lf 105564793733166)) (node (lf 1315106069726691362) (lf 132505178579089) (lf 3162391) (lf 133055269191766))) (node (node (lf 109960827576454) (lf 63225878470707) (lf 68725987057749) (lf 3342697)) (node (lf 12013756563) (lf 11658900734477227884572) (lf 1941613) (lf 136349643374616)) (node (lf 33537051025421) (lf 58829174317131) (lf 942135) (lf 12214599734)) (node (lf 7046897705) (lf 6241853525) (lf 3309861) (lf 136355146301546))) (node (node (lf 13624369291) (lf 2007189) (lf 53332555735073) (lf 3309941)) (node (lf 47830836371475) (lf 1441187618644951072) (lf 138554573168844) (lf 136349911810076)) (node (lf 1288047087694561294) (lf 7315496973) (lf 16712007896) (lf 136351925076026)) (node (lf 129205167022219) (lf 12617969311018801217558) (lf 3211577) (lf 129205167022219))) (node (node (lf 43432789794823) (lf 12282282134) (lf 15638225063) (lf 3383707)) (node (lf 48932092846103) (lf 1679561) (lf 1085498367919587504) (lf 16912449566)) (node (lf 53330676293661) (lf 1504245711217672206) (lf 3187075) (lf 16107044931)) (node (lf 1360113478899384334) (lf 66526426882073) (lf 3260741) (lf 1360113478899384334)))) (node (node (node (lf 9597689991) (lf 62126769446953) (lf 14832787611) (lf 3375457)) (node (lf 7674638247921714299016) (lf 103366643826842) (lf 1925227) (lf 10200793112)) (node (lf 32437673615379) (lf 7047028745) (lf 16712114419) (lf 11677728814)) (node (lf 10846928731713944436742) (lf 131955422757008) (lf 3391773) (lf 15704342624))) (node (node (lf 5033271307) (lf 16308953267) (lf 68725987057693) (lf 3506539)) (node (lf 1220629) (lf 12685107357) (lf 68727060930637) (lf 95667980976156)) (node (lf 85837127663781805736280084) (lf 15772262603) (lf 8121131113) (lf 133053121708086)) (node (lf 58827026571307) (lf 6241820693) (lf 3326247) (lf 138554572243056))) (node (node (lf 9887797121271134789642) (lf 31339772698647) (lf 1585320401054597152) (lf 3277175)) (node (lf 84023517546404981246148614) (lf 12953551008) (lf 1958123) (lf 12214255646)) (node (lf 18144022470673) (lf 13758980237) (lf 1711436585662906428) (lf 117660629778496)) (node (lf 128655344099466) (lf 122610110881943) (lf 3506491) (lf 128655344099466))) (node (node (lf 96216999387271) (lf 66524816023607) (lf 16040878279) (lf 9663963152)) (node (lf 84628054252200188107210760) (lf 1630279) (lf 7852679267) (lf 12885426211)) (node (lf 88521223381137) (lf 44535523155985) (lf 3293443) (lf 14362001486)) (node (lf 1071953480082866342) (lf 53332287234073) (lf 3293511) (lf 1071953480082866342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1e34782170e3d 0x1c5a262c46f0989 0x1a1a3e4c2170442 0x1a063e48681042a) (w 0xbf23e4c38706e1 0x1b40fa47cb8652 0x1f3e33b85a28f9b 0x1f4e0a987d18bce)) (q (w 0x1aca3eac6770bcd 0x1f5e3de87a10802 0x17b22f7c5890bdd 0x1f662d582d70b0e) (w 0xbf23edc467090d 0x19dc2e247dd8816 0x1f860b7845e8fbf 0x55c3f1c7cf0c3d))) (q (q (w 0x176633b85d88fcb 0x1f2a3eac7d50b89 0x19dc32547e786b2 0x1fae2c485ac8fd3) (w 0x81a2c9c6270b25 0x6ec15047ed83a6 0x17140aa81f50226 0x9da3f7c58b0b46)) (q (w 0x1fce07287f18342 0xb5a3fac7df0c95 0x19442d447f7842a 0xaa436947f98b92) (w 0x1ff606482728ff7 0x1ffe39485310e39 0x200629885390e81 0x20043cc85330e69)))) (q (q (q (w 0x20160e281f49007 0x1a3a403c6dd0dc2 0x13ba404c16f02d6 0x192c16b845f0a96) (w 0x322a5c5e70c3e 0x199c2e7480b8496 0x173e0cb82390b5e 0xfa2406c0210071)) (q (w 0x552407c573090a 0x33c0ab48118ff2 0x17642f3481382d2 0xaac169828f102b) (w 0x132427a481782de 0x206e0d184889033 0x55a40ec40d0aad 0x188240fc2d50fa2))) (q (q (w 0x153a410c66d0cde 0x162c33548238936 0x209e3138624904b 0x20ae22e88298bda) (w 0x1842307c6510c1d 0x20b62e586118c4e 0x11722d1c8250b45 0x19bc2f448258fc6)) (q (w 0x4a4006482f8cda 0x176a419c1251063 0x20de2d288358cde 0x1f72415c82b05a9) (w 0xeac1f24407880e 0x20e641482d48fbb 0x7dc2e4c5850b91 0x17140fb483b8bd6))))) (q (q (q (q (w 0x19dc2ea458b8b16 0x175611982908b8b 0x1f1230ac6770c29 0x195241ec79b0a62) (w 0x1cca41fc4ef0b12 0x1cba420c78b0a66 0x21163af88438a72 0x211e36f85390dd1)) (q (w 0x1e62424c5890b99 0x212e3af873504fe 0x9e2426c5390e85 0x111c17e484f8346) (w 0x185630a861e90a3 0x16aa336c66f0cd9 0x10342a948538b0e 0x175c33485b090ab))) (q (q (w 0x14c43d24857832e 0x161c2e548598f1e 0xbd22c3c5ab03ee 0x14c43ab45ab8be6) (w 0x14c437a485b8e96 0x14cc37a485d8dd2 0x16e2430c6df10bf 0x17ec2c1c1970b06)) (q (w 0x146c2a945b985ea 0x219628f855290c7 0xa72433c2bd053d 0x187a434c29f00aa) (w 0x744006486b8fbe 0x21be1d683e690db 0x21c63b5852f0ed1 0x21ce39785330ed5)))) (q (q (q (w 0x21d639b85330f49 0x21de3af85350ed1 0xb7243cc0b70019 0x146c288487b844a) (w 0x21fe27786b290fb 0xb52440c4670961 0x19dc30548839076 0xdd4443c61f110b)) (q (w 0x222e24a87be9113 0x16a2446c51b0a9d 0x22461ba888f8c1e 0x13e2449c4950f29) (w 0x22440ab4895899e 0x22661268270912f 0x138c246489b8346 0x68c103489d8346))) (q (q (w 0xaac15486d8913f 0x1b5415487549143 0x1f663ec81569147 0x1ebc42bc8570511) (w 0x229e3078374914b 0x80a454c449028d 0x1fe40ab48ab83a2 0x8ec14e48ad83ee)) (q (w 0x91413948af8572 0xcbc27d48b181c2 0x161432748b38652 0x1ca245bc4ef116b) (w 0x18e245cc71d07e6 0x71414946398cee 0xb5a45dc2af0cef 0x20bc16948bd8426)))))) (q (q (q (q (q (w 0x23061d282fc917f 0x15d2461c8150521 0x142d788c58cce 0x6fc0e388c7832e) (w 0x23260e281f8838f 0xb52465c331006d 0x9ba466c1f50faa 0x15d400248cf8466)) (q (w 0x19b432645758aee 0x176c33785c68aef 0x9f413f86b68bb7 0x205640a829291a3) (w 0x234e3ab81c50e51 0x19aa2c4c5890bc1 0x15c25a45e18bb2 0x1fa430548d580aa))) (q (q (w 0x193c2c285ea8c17 0x193e26485648b0b 0x10a43f4c44310a1 0x235e096842c90a3) (w 0x177431ec6510c79 0x236e11b829091b3 0x236625388d90525 0x15aa31dc66f0c75)) (q (w 0x125c27a48dd896e 0x1fd63fa81f491bf 0x17cc301c6670c05 0x15a2470c2f50676) (w 0x149c2b448e3857a 0x239e10484ec91cb 0x23a639282130d29 0x23a2475c1ef042a)))) (q (q (q (w 0x12e42b048e98d02 0xa06140876a91db 0x13b2477c3ab0865 0xabc36248f18972) (w 0xac01783ea91e7 0x23de1e482fc91eb 0x1d1247cc0570689 0xf1417e48fb838a)) (q (w 0x23fe248855691fb 0x17ca2e6c83f0b99 0x20fe17a8005118a 0x154211ac235118d) (w 0x91c15148c58922 0x240e26f87929203 0x116a482c3230619 0xe5422f48399072))) (q (q (w 0x24263138652920f 0x143a485c3ab07cd 0xc8c1f343cd879a 0x137c440490d87d6) (w 0x243e3f1845a9103 0x10a4089843502a6 0xeac22988ef1223 0x10cc1ad842c9227)) (q (w 0x245e0688152922b 0x246619583210919 0x46448b88370525 0x10b447c84289237) (w 0x247615a82d291f3 0x128a48fc36709a9 0xc9c01c49218972 0x125427d43278046))))) (q (q (q (q (w 0x116a492c5711247 0x60416f492787a6 0x247e48f84f49253 0x24ae12882550539) (w 0x554496c7e308bd 0x24c60378389125f 0xe2499c11902a5 0x7e05280a1003e)) (q (w 0x12d2312c9090c49 0x149428749098686 0x117c4438370926b 0x24e615282a0926f) (w 0x139a49dc92d02a5 0xe0422f493d870e 0x250616482de927f 0xbd215dc2bb1251))) (q (q (w 0xcc08345fb8bf6 0x251616489289287 0x24724a3c82f0ac1 0xb8a4a4c6290bde) (w 0xb41f3494b830a 0x252422d494d87ca 0x139c31284589293 0x182e30584e6929f)) (q (w 0x155a4a8c3870f92 0x1f8c0aa495387da 0x255e1c384ec92ab 0x256628782510a29) (w 0x3740a9495b88ce 0x18ac33385f292bb 0x2d413945f385ea 0x147c11f85108c57)))) (q (q (q (w 0x1c7429c871312bf 0x2586233895b0756 0x258e244802f0619 0xeac3ff4965890e) (w 0x153a4b0c96112b6 0x146c2b24967892a 0x25ae076827692d3 0x144a4b6c7e912d1)) (q (w 0x10524b7c51f047e 0x25c61f283eb01d2 0x55a2fcc5f905e9 0x16b62f880c90b5a) (w 0xdcc4b9c88708b9 0x117a4bbc06f12eb 0x103c2a949799112 0x25f6097843292f7))) (q (q (w 0x324bfc4430ac9 0x17842af49818166 0x261619f82fc9307 0x5524c3c49509e9) (w 0xac138498980de 0x22440aa498b84e6 0x114c477489180de 0x23a616688e891df)) (q (w 0xc120e6c18f0399 0xb9c19e430585ca 0xcee173833a867b 0x124a0e7c18f039d) (w 0x11c428c449388da 0x8e60c882388a33 0x130a263c46f098d 0x63c0e544c388de))))))) (q (q (q (q (q (q (w 0x67e0c6819e8397 0x173a0c9c19308c9 0x1c3c45244658322 0x71e0c781c68b9f) (w 0x122bfc57f0009 0x15e400245818b02 0x15ee2bd80048af3 0x65a002c57d0009)) (q (w 0x16c40cb457d8b5e 0x16c62d981968b5f 0x65a2d9c5b5032d 0x17d417a41978b6e) (w 0xbd62fb82f48b6b 0x14ea2dbc65f0a75 0x198c29d45f58cc2 0x14ee32d853a8bef))) (q (q (w 0x16622cfc66f0b3d 0x19442c845998cca 0x168631385a08b23 0x166a2cac5f10b29) (w 0x199c2cb459b8be2 0x16ee33385ba8b2f 0x14ea2e0c6670b81 0x19a42c6453b8cce)) (q (w 0x17c633486048b1b 0x16ba2bcc6690af1 0x19a42da45af8cd2 0x15ee32e857a8b6b) (w 0x122d8c65d0b61 0x19242d940058c92 0xbd632482f48b67 0x15fa2ffc61d0bfd)))) (q (q (q (w 0x18742fc457f8c3a 0x163e2f2858e8bf3 0x174a2dfc5e50b7d 0x17942c045d38bca) (w 0x11ac17481928b03 0x11ae0ae891a8327 0x15722f2c16d1261 0xaa416946058bc2)) (q (w 0x189e02a81dc8c3b 0x2e4324c1dd0545 0x161427646518016 0x19760cc82768cb7) (w 0x14521e6c3c50799 0x5521e3c511078e 0x19861bb865f911e 0x13d2331c4db0ae5))) (q (q (w 0x35c2c0466589aa 0x160a06dc15701b6 0x14744b346678566 0xc0c180883e8cd3) (w 0xaac2c282d48607 0x22964a382d48cdf 0x157232dc65b05a9 0x82416a491b8aee)) (q (w 0x251e0cc848c9263 0xe2c32fc65f06e5 0x11dc138498d80de 0x125448f498f8aa2) (w 0x12dc10488a4923f 0x229624a84f509f6 0xfaa4c8c2bd0ad5 0xbfc1b849938616))))) (q (q (q (q (w 0x239e25b88e6932b 0x139a4cbc0c907d1 0x18d24ccc565096e 0x17e4322499b8bf2) (w 0x324cec1ed0986 0x267e1f3894d0162 0x10b405880570019 0xe941f3894d0852)) (q (w 0x268e11782e29343 0x54a4d2c4b909cd 0x134c2b249a78226 0x44c21749a98a4e) (w 0x10a24d6c3351357 0x145c2a949af866a 0xb5c2c284ee9363 0x26d612a856a9367))) (q (q (w 0x15924dbc02907d5 0x5dc41c49b9936a 0x5e00b83049377 0xbf24dec077107d) (w 0xb4a226c44d089e 0x12e42ad49bf82f6 0x130e32184c29383 0xc1c26d8497090d)) (q (w 0x270e128829e8c87 0x13da4e2c307090d 0xdc24e3c4f90656 0x1f6a00bc373002e) (w 0x8a427d47db89be 0x272e23384ae9393 0xe9c28749cd89be 0x148c28849cf8a42)))) (q (q (q (w 0x274e16382de93a3 0x27560ad81770e2e 0x275e265833f095d 0x10a421783ad1061) (w 0x8a4171483188a6 0x2724edc18313b3 0x136440c49dd86be 0x277e07689929033)) (q (w 0x14541f5848304e9 0x277c00680b701d6 0xeac214842d00ae 0x14cc29787130e4e) (w 0x1ffc22984350e52 0x278e1d6800c93c3 0x15ca4f2c5830c6d 0x208422d49e789b2))) (q (q (w 0x114c33149e98abe 0xb4c414845a93d7 0x139c29f855a93db 0x19b44ad87230972) (w 0x11643118621116a 0x27844f58725070e 0x1ca429787270756 0x26544b8453f8ffe)) (q (w 0x10a417b82fb066a 0x24024adc45311f2 0x244c089871500b2 0x340b481531266) (w 0x32407586a10dba 0x1afc1f283eb080e 0x1fa4223844b060e 0x1fac442896112b6)))))) (q (q (q (q (q (w 0xe1c22c86290c3e 0x14fc39589eb0e4a 0x1c4c39383ab13be 0x1ffc22985330a5e) (w 0x242a29fc9e10e52 0x14bc389872701d2 0x100422986a10a66 0x1ca429f83ed1172)) (q (w 0x4bc1a184308a7f 0x1ffe127810c8e53 0x15ca45cc5170a21 0xc94244490189be) (w 0xaf41504913891e 0x25c6095829e92b7 0xfa24cac2a91375 0x20940a949e18616))) (q (q (w 0xca4197881893df 0x10bc05c83b29033 0x144c08985d493e3 0x2ec32849f3885a) (w 0x27d625f84e68ca3 0xbdc26d84970cc9 0x27e619a842e93ef 0x2c05c8345085d)) (q (w 0x9c24fdc8f90766 0x118c45c49fd848e 0x14fe29f871e9173 0x27fe224844505f9) (w 0x2806257836709ad 0x157c501c5170aa1 0xde422e86210cda 0x170c0e648a5914a)))) (q (q (q (w 0x12544524a058b62 0x266e4cd8492914b 0x1174410c8210ac1 0x6a2503c43f055e) (w 0x133c2b2402f805e 0x122401784869413 0x247e26d891e805f 0xde41c38a0b8e4a)) (q (w 0x281c4ff86be941b 0xce424981cb061e 0x248425286370b86 0x79427f85830b62) (w 0x13b42ad85610366 0x1be439084b909ce 0x188c45a861f0c72 0x10d422e86210cda))) (q (q (w 0xc1c20483e88367 0x170e1f685528397 0x1be6204840505f9 0x2782390c4991389) (w 0xfbc22c49c581da 0xc8c4b24459886e 0x103c17e4a0f890e 0x34449d4a118822)) (q (w 0x10c4350811302d2 0x284e1f683c3081e 0x114c50ac5350e39 0x26f250bc7271202) (w 0x12542ab49bd80e6 0xf241b087ca9433 0x126e24d85568f97 0x27fc50dc4990aad))))) (q (q (q (q (w 0x10a250ec1630d7e 0x278c1f249f193e2 0x254417e82ff0682 0x155c19a84910932) (w 0x254622989a11062 0x1afa50fc2ab05a5 0x271422e843f12a2 0x1c7422985370e26)) (q (w 0x14fc39583870a6a 0x11f413b49518e4e 0x2886074855707d2 0x139a511c1690d42) (w 0x254431188b511fe 0x114c29b87131446 0x1c941c385350e3a 0x2546393853f1432))) (q (q (w 0xeb4512c1250859 0x114c4188341001a 0x1c9425c8950944f 0x254629f872b1432) (w 0x283a514c2ab05a9 0x14fc26d849513d6 0x27ae391846912a2 0xbfc1ed89af126d)) (q (w 0x156a49bc45307da 0x289c35f843f1406 0x124449b848b034e 0x1c7438984e70df2) (w 0x14d429b88b50cda 0x1cac22f86230c42 0x26be1c383ed0a7e 0x5a4350840d1429)))) (q (q (q (w 0x12e44d78a158a7e 0x1c9c4a889eb0e4a 0x1c7c395872308d2 0x267a4a8ca170dba) (w 0x114c214842d0682 0x12dc2948564935f 0x1c7c1c3853f09ce 0xfa423c857293d7)) (q (w 0x1c543f589330192 0x10bc4f5812f0caa 0x26bc1d6800d0682 0x126417e8a270d7e) (w 0x288c4e289a10922 0x155c29f871f08a6 0x1c4c22986630e4a 0x1c9c29a85370e3a))) (q (q (w 0x1c564a8853f0dba 0x10a426787e709e9 0xf6c22986f9080a 0x136c24a8487141e) (w 0xfb450a845e87b7 0x15344cc4405870e 0x14a42a847e78922 0x188c45a87e71333)) (q (w 0xf6c3928387080a 0x1c9c4a887150a7e 0x285c23486dd0e3e 0x28740d9872487b7) (w 0x14fc29e8a0d1432 0x101639587230e4e 0x1a840b481b31415 0x283429a871d081a)))))))) (q (q (q (q (q (q (q (w 0x1cac391853f0a7a 0x6ce39384050f96 0x14d438e86f91435 0xf6c0d987e9088e) (w 0x1c7c393853f142e 0xb042b441b38dba 0x91413c43db8a52 0x1c562958552880b)) (q (w 0xafc4a8c23b053d 0x19be33784ee9343 0x6ca4d7c47704ed 0x22fc2af496192c2) (w 0xc8c19787da917f 0xe1c25c894e93d7 0x283615588a49417 0x124450584950e49))) (q (q (w 0x285606781529417 0x285e1b3835d0851 0x25a250ec6630e49 0x147c2a84a23888e) (w 0x1cac50581b3144f 0x1c7c4b0872307da 0x12dc4a74a0b8a7e 0x1fa43928969070e)) (q (w 0xfb4248832f092a 0x14fc505851b0aa2 0xfaa505c1b30e3e 0x24dc49d8a2b8192) (w 0x114c216811307da 0x24dc1c38a1c926f 0x103435086dd02d2 0x104a350c3ab08a6)))) (q (q (q (w 0x1b740068a1301ca 0xcd42188129135e 0x143c12484631242 0xcbc38e871f0a26) (w 0x17cc0c949378a9a 0x26be0d382768be7 0xb144944a1381ca 0x1b743f08717143b)) (q (w 0x209c49b83c30826 0x139c32586530c72 0x1c4c1f68491065e 0x1afc350871d0a72) (w 0x6cc5058435087e 0x12e438f83870a7e 0x1c4a391c9610e46 0x1a8438e853912de))) (q (q (w 0x14fc0d98a0b086a 0x104407849378e3e 0x4a4217834105fa 0x9cc13881a7001a) (w 0x141c2858a0f0ae2 0x24dc1e183b10aa2 0x1a8438e85390e26 0x282c21a843f0d7e)) (q (w 0x1c8c38f853f0366 0x24dc28385508a17 0x1c9424a84db141e 0x6cc39586a10a16) (w 0x282c21a871f0a7e 0x114c50b86f88a17 0x209c22f46a18756 0x1f9c35f865313aa))))) (q (q (q (q (w 0x125439282cb070e 0x146c2b4855107da 0x14fc50584350a16 0x14fa285c1b30e3e) (w 0xa7a0d9c1b310ca 0x142c0d9453f848e 0x142e1c389a48367 0x1afe28f82410a25)) (q (w 0x1a8637c86a11445 0x1c7e23384df0e41 0xbf2391c00701dd 0x133c50847258996) (w 0x1f9e4d482fc8e57 0x24de0aa811701b5 0x10ba4b0c62509d9 0x3240ab49a993fe))) (q (q (w 0x86c10f858293ab 0x288e06e81569417 0xb74248820909d1 0x60c16f4a2d8aa2) (w 0x17e432b8518945f 0x28ce1ad88f69463 0xf9a1dcc3b91461 0x143a51ac3af01d6)) (q (w 0x28e61d38a378a3a 0x10ca1dcc3b90ab5 0x13d251dc3b1025a 0x117a51ec66506ba) (w 0x117a51fc4e70c4a 0x7242544a4187e6 0x28961d88a249487 0x231a522c4cf1371)))) (q (q (q (w 0x189427741c98392 0x29261ca8907148f 0x9c2525c0d102ad 0x6cc38d4a4d8466) (w 0x1c6e29485528367 0x13d2527c5290ad1 0x13d626785650a9a 0x116a528c20905b9)) (q (w 0x258448348219042 0x5d44f44a53872a 0x291c22f4a55887e 0xd7e1af806694af) (w 0x16e252cc49109dd 0x6bc0f383510776 0x1b7a52dc141027e 0x10fc4a44a5d82de))) (q (q (w 0xad421f88389293 0x2986143874094bf 0xbfc2f3888506e9 0x299602a800c94c7) (w 0x1582533c4670969 0x16144784a69855e 0x29b603d873294d7 0x16023eac7d503e9)) (q (w 0x15f2537c11f0242 0x28a2538c20b041e 0x2252539c2ab102a 0x83c0cb4895872e) (w 0x9341514a758416 0x7f40d44a778542 0xf0c28741fd804e 0x1fc1024a798796)))))) (q (q (q (q (q (w 0x29ee2338a7880ff 0x15a253ec61f0fc1 0x77c1034a7f849a 0x10bc05c84289503) (w 0x2a1621a845a9507 0xdca543c2410539 0x5a439b4887910e 0x92c14f4a898dbe)) (q (w 0x2a3616282de9517 0x7a193c3270139 0x1b0200fc0a50666 0xe1c3994333887e) (w 0x2a4626b89ca951f 0x283c549c32f05f9 0x2a5623384df14f6 0x90454bc51f0a21))) (q (q (w 0x2a6e0ba86ba9533 0xabc45d85e111d9 0x2a763f4842c8bc3 0x2a7e424819903ed) (w 0x1fd22e6c5cd03ed 0x10b23fac8f1038a 0xb52550c2fd0792 0xeac28a4815902a)) (q (w 0x2a961d589589547 0x2a820f1c1e3118d 0x29ac5144aa1922a 0x68c13b4a6b8442) (w 0xaac14f874a954f 0x6a42474aa9854a 0xaa40b982d49557 0x2ab62ed828e82e7)))) (q (q (q (w 0x2abe154844b0d95 0x1182558c30705f9 0x1782230c8f10c4a 0x85c3424ab3887e) (w 0x145c48d84e8956b 0x246e2ab85530922 0x2ade28b83ed0a9d 0x123a556caad03f1)) (q (w 0x2a82014c0270052 0x2a861f583e7060e 0xbf255cc30707d1 0xf142174abb9166) (w 0x29321e2c97d0766 0x7cc1478a4d8332 0x2afe4248589157b 0x1c92560c4950911))) (q (q (w 0x17446347259166 0x2a4c2a8405b80b6 0x1334126856680bb 0x29e428d851100ba) (w 0x12d2549c51b0aa6 0x19f2561c4b106ba 0x1a2a562c07100f6 0x2b1656286e700da)) (q (w 0x28fa563c38b09dd 0x221c22f4a3f870e 0x5b43434887870e 0x1ba2564c7610dc6) (w 0x24145554acb80f6 0x13a2566c1d9000e 0x2b463118acf916a 0x1d2437381190d91))))) (q (q (q (q (w 0x1bc408c86d295a7 0x4643664ad58ea6 0x14e43c74ad78dd6 0x2b6e21f845a95b3) (w 0x28fc3c686c915a2 0x2b4429c889295a3 0x1cda568c49115b2 0x1ccc39e8ad9947e)) (q (w 0x8c083815b15a2 0x8142478209005a 0x7540068029034a 0x904127814b159a) (w 0xbdc2488413049a 0x12d450784b706d6 0x109420b89cd1522 0x240426f83d90846))) (q (q (w 0x144428780bb1526 0x1721ecca7907da 0x29e41ec84d913ae 0xeac287405d8aa6) (w 0x29e61c3837287b3 0x1aea566c2150eb9 0x1ec3714ad182ee 0x7541034add8eba)) (q (w 0x88c3b44adf89c2 0x10d44c84ae18d2e 0x114c3744991896e 0x684072827895c7) (w 0x13ec1b184d495cb 0x244c18644d589ee 0x2ba6233848e95cf 0x1e1a575c4670911)))) (q (q (q (w 0xd12576c389072a 0x117a577c433122a 0x137c2464af18712 0x2bd628d856695e7) (w 0x134a57bc2b905bd 0x159c0e984d386ce 0x13843f64af98ad2 0x2a2c05c85128fdb)) (q (w 0x2bee25c86ee9517 0x2bf62b384d30ad1 0x2bfe1f3894d01dd 0x2c0601481a50409) (w 0x2c0e012802b0409 0x9dc13889810ae2 0x2c1e3f4856a960b 0x2c261a18129085d))) (q (q (w 0xe7e1cf82f70741 0x9544958055053d 0xe1c22e43a184a2 0x81402881de9617) (w 0x2c3e01a8108961b 0x1bca588c2bd05b9 0x26d43274b138a6a 0x136c46f464f8992)) (q (w 0x125426d84f691bf 0x2c562258186936b 0x159a58bc0570261 0x1b7a58cc5290582) (w 0x19f258dc6f30a6e 0x13242b34b1d8426 0x2c8629c86de963f 0xbf2591c4951331))))))) (q (q (q (q (q (q (w 0x125442e4b258732 0x2ca61658568964f 0x2bc2bf85d10471 0x7d41478293002a) (w 0x179c3ef85d903e6 0xa4a2e8c1c505a2 0x1f7c2ec81f50082 0xb442e885e71657)) (q (w 0x71459545d1838a 0x2cb60e284a49657 0x2172597c4531541 0x164121800d0616) (w 0xc2c1d7800c8487 0x2cc61d8800c875f 0x14541e389850612 0x90e23380590486))) (q (q (w 0x26161d883430019 0x2cce233830912b2 0xbf449ac3a91269 0x137c1218ac31666) (w 0xebc4ac424388ce 0x2174477805508ce 0x119c26f8243096a 0x2a4a1d7c51f0487)) (q (w 0xebc02e4b3388ce 0x2a5c1218467047e 0xbf2121c4670486 0x2a421d7c4cb092e) (w 0x148c1d7849d05ee 0x14441e3851f1523 0x7544e68aab047e 0x119c26f800700b2)))) (q (q (q (w 0x3254bc2430fb6 0x14440ec80bb034a 0x2cd628f8a990a1e 0x90400681a503b1) (w 0x2ee28785110176 0x2cd405d85251521 0x119c26f848f095a 0x12b654b82430fb6)) (q (w 0x272c0ec8427053d 0x9444ac8255095a 0x90c2478a970176 0x261205dc46709be) (w 0x123c4ac80bb034a 0x12b44e5824308ce 0x10d42b540bb89be 0x144411f8860884f))) (q (q (w 0x12b62338b330a46 0x12b4292cac309ad 0x137c23380bb0962 0x12b449a83ae895b) (w 0x2ec25882430fb6 0x1bd205dc4df08ce 0x90e1f683f30aae 0xebe1f983f70d5d)) (q (w 0xebc35b83f50f49 0x1e3c20086ac875f 0x1dfa1d7c3af0f32 0x9c21fbc6ab07ea) (w 0xfd43d144ad84a2 0x1440ff49358d6a 0x2616270857292b3 0x8124e5c45307d1))))) (q (q (q (q (w 0xdac033495992b2 0x5240a6856b0092 0x2a5e05d86f29523 0x13542a883cb0e49) (w 0x57450a47258aae 0xfb42ab83ae942b 0x2cde2718572966b 0x11b417283011335)) (q (w 0x16d4001819e8603 0x124c31886330b76 0x1baa001c46d035a 0x5f6404867d02fa) (w 0x1cf2404c3890e65 0x14ac17e4a8f951e 0x2cee0b687369673 0x96259ec0c50221))) (q (q (w 0x157c05f82330a2e 0x20d4336813f0522 0x117a59fc2af0b3e 0x14b417e4b41870e) (w 0x2cee59d86de8a5b 0x20ae15481771055 0x104a59eca111679 0xd7a5a1c2f705f6)) (q (w 0x114c3ee404d809a 0x1f7626c89d686bf 0x2b224c3c4db130d 0x14844bf49d782fa) (w 0x11c62388a3092ff 0x2292518c17714bd 0x92c54548a589b6 0x1e9c0b186d894bf)))) (q (q (q (w 0x26de01289b69517 0x15d415882830af9 0x2d16271889e9593 0x258e3ed846712c5) (w 0x116a5a3c3630739 0x2d2e21f8b49904e 0x2d363c683890d35 0x2d3e33d83890d91)) (q (w 0x1e6a586cb0d03fd 0x2d46365878f140e 0x9da5a9c24d04e5 0x19b44764b55804a) (w 0x12e42524b578c42 0x1224489849c96b3 0x244e1c386e6893b 0x12bc5adc05903b1))) (q (q (w 0x2d6c4e644af8962 0x3042dc49cd9102 0x27964f2849296b7 0x14425aec469090d) (w 0x9542a84b5f8902 0x1a3c1c5878096c3 0x1544128827296c7 0x2d9e11f846896cb)) (q (w 0x9c25b4c23f04e1 0x2db611f8b6b8346 0x123a258c5250961 0x1434219452595ce) (w 0x112c2b44ae788d2 0x2564012808096df 0x1fa42b44081840a 0x2dce058829e96e3)))))) (q (q (q (q (q (w 0x22bc313c627053d 0x3a413948af8572 0x2dde229857296eb 0x2de634b838b0f11) (w 0x178a5bdc06f0e65 0xeac4a645b38b66 0x45c08a85808bc7 0x2df65ab8b0a929b)) (q (w 0x16025bfc4530e69 0x4ac2174b81819a 0x2e1611d88ae9707 0x23c25c3c12f0545) (w 0x80a2bbc8ed0aee 0xa8a5c4c4dd044e 0x8ec14d4b8b8476 0x137c259429b857e))) (q (q (w 0x2e3e123829c971b 0x91c4fe802b04e5 0x2e4e11d82729723 0x282c2fd4b958056) (w 0x2e6622983ea972f 0xf9c1f5832311ed 0x2e6e191841491ef 0x12325cec35d085d)) (q (w 0x2d525cfc4e30616 0xca42ab4b55804e 0x68410343298656 0x49e093829a8657) (w 0x9ca14dc2170cf9 0x192c4784ba181d6 0x2e9629786f49747 0x2e9e37980bb0ddd)))) (q (q (q (w 0xc325d4c2c1053d 0x1644774bab88a6 0xf540ab4bad80aa 0x2c062b88b00975f) (w 0xd540f581b50b71 0x23c16a82d708ba 0x16442f3861f011a 0x16a43e783f107de)) (q (w 0x1bc1c489890bca 0xc741f785b89763 0x11741aa81eb036a 0x23c16a82d70fc2) (w 0x16442f3861f011a 0xe720f5c5a90f9e 0xc7627b84fb099e 0x15421aac23d04e1))) (q (q (w 0x14a416e856709e6 0x280e2488a028b73 0x15422dcc2c70b71 0x71446c4bb38a36) (w 0x2ed626d802e91b3 0x2ed25dbc2bd0539 0x6ec0ff4bb5892a 0x37406786ac9773)) (q (w 0x1cb40e2873a9777 0x9c0ef8202977b 0x3443a54027800e 0x1cd25dfc6a50dc2) (w 0x2eee5dd86a301a2 0x2f060b281690d1d 0xdca435c86b03e9 0x2a82416c1f5105a))))) (q (q (q (q (w 0xd7a550c4530756 0xd7a192c325065e 0xbf451983cd08ea 0x10b448a88ef064a) (w 0x1f921e6c3ab08a6 0x2f165858bc380f6 0x1baa5e3c07b06ed 0x9044e84bc982c2)) (q (w 0x1bac03d87809797 0x2f3e10a82d4979b 0x2f4613e816705a5 0x7325e9cb9504ed) (w 0x7361478291008a 0x325eac1ad0925 0xac12a83a116e6 0x2f5e128827104e6))) (q (q (w 0x216429a851f0f45 0x1ec4564bd98f1e 0x2f7625b888097b7 0x1e3a5ecc45317b1) (w 0x1b43ec4bdf88a6 0x174c32c4be18426 0x1e5a11cc2390a32 0x170a2e9c5370a72)) (q (w 0x170e2af845b0a2e 0x1a0647586810ecd 0x1dfa475c4b91659 0x5bc3744be3870e) (w 0x2f9e3af878f17cb 0x27d25f4c4370bf1 0x10c0e749f5871a 0x73e21b84708087)))) (q (q (q (w 0x12e4476855d0876 0x10ec21b85fa97d7 0x7cc02181f697db 0x24fe1fe893e8087) (w 0x12725f4c43b17d1 0x540cf4bef8346 0x17ca5f8c1f303ea 0x10ec21b84ff0722)) (q (w 0x22d4476855d11e2 0xb542f485eb0cda 0x139c18d845e8be7 0x12e42f94bf38722) (w 0x10dc1c388e08be7 0x23b44788bf30876 0x17b433688b5104e 0x12e416a85e90bd6))) (q (q (w 0x2fd603d877e91c3 0x2fde2be85bb17e1 0x1f825fcc0c902a5 0x119c2e94bfb87da) (w 0x14bc233879697fb 0xec446b4bff8f32 0x300e072810a9803 0x18ae124862b0a29)) (q (w 0x1ba2455c07d1155 0x18041824c0582da 0x2b2c0fa4c078b02 0x302e19a8a789813) (w 0x3022606c43f0d95 0x1ec0aa4c098376 0x19cc2a48b48981f 0x27b25a4c55f117e))))))))) (q (q (q (q (q (q (q (q (w 0x15065a485430a82 0x18e414989ad0951 0x2ff428845438bb2 0x15d24d6c7930e6a) (w 0x12542a849ed8242 0x304651f877e9693 0x26b4609c51f1005 0x130e2d884c2935b)) (q (w 0x16c639a89ad0ba5 0x1e524d6c1190d95 0x2fcc5f54c159692 0x18e4413864b0cd6) (w 0x305425c84a50c7e 0x1e3c0dd877102de 0x144423188030a66 0x1ba43af82ab0e6a))) (q (q (w 0x304c27e874b0b62 0x286a2d8c7350ba6 0x2b0c1e382fd13d6 0x138439a880317fa) (w 0x174c39a43c78f26 0x259a1e3c3c71437 0x1a3428b838917f6 0x13ec25b82270aba)) (q (w 0x2fae24a84e3130e 0xfb4609c51f12cd 0x2fac1bc87e1182b 0x124455b87e097d7) (w 0x12e428583870aba 0x1dfc55bcbeb0f2a 0x17b433688b5104e 0xb4c40185e90bd6)))) (q (q (q (w 0x1ba4155878f02de 0x196632c8518982f 0x304260cc51f1691 0x15442a9849107da) (w 0xcec4904c1b82de 0x182449e89f50326 0x282c02089e50c5e 0x55c0a98bf30436)) (q (w 0x18e445a882705aa 0x19c433985ef0fd6 0x145c2ae86750cd6 0x30643ca84b91836) (w 0x1e443c7816f04c6 0x9fc27e82ab0e0a 0x1cd460b884b04f6 0x174c1e386e90ebe))) (q (q (w 0x9fe3a587350b62 0x23121e3c16f0f1d 0x1e543468ac70a3e 0x16c610482250446) (w 0x16c2304c4dd0ae5 0x204c2d48803116a 0x1a340378a1d0d5a 0xb8a2d8c7350446)) (q (w 0x60c17146718302 0x212e037868d0ce7 0x16c44fac2c505b9 0x1d2c08c86cb182f) (w 0x187c5854c1b84fe 0x1b2c4c4843f0f9e 0x88c2d887950d1a 0x252c3464c1d844a))))) (q (q (q (q (w 0x252e0a989891776 0xd3c18b83c108e1 0x158422e813f0abe 0x27d4365843f08b6) (w 0x167c336861f0a66 0x30744a585a50f9e 0x1dc43c7877f1836 0x9fc27e86e90e6a)) (q (w 0x22c01f805e9297 0x10ec0cb858f0062 0x11741b98be917da 0x187c2f2838907fe) (w 0x1f3c34685910c1e 0x5540c186ad0b52 0x16c442582e10ce2 0x1dc43c7877f1836))) (q (q (w 0x1b2c13f87050f22 0x1d2c15782ad054a 0x15da018c6e91296 0xc450d408b872a) (w 0x1b2c50e86ac8063 0x562170c16302d2 0x16c6149858f906e 0x1ba401882e10f1d)) (q (w 0x2ff4258403184fe 0x156455b8beb0f26 0x9fe401877f09c6 0xc842a78509090d) (w 0x12541b1839d1422 0x1f6a338c925136a 0x1e4c16a849114c6 0x1e5453582210cde)))) (q (q (q (w 0x1dfc03783890ce2 0x1e3c15588030ae6 0x6ec10046718d1a 0x9ac147806b0332) (w 0x17142ec84e302ae 0x9f45e885e70f9e 0xaac39a86ad1776 0x19b413f87348403)) (q (w 0x209c2f588b50bd2 0x176414781bb0bda 0xaac10482d50bce 0x1e3c3a580310466) (w 0x284433482fc84d7 0x9fe49283970732 0x13b40dd8bdd0f25 0x22d4413828f156e))) (q (q (w 0x17ac2f685d90cda 0xaac16a85e70bd2 0x302c25a45c5870e 0x1e4c1018bfd00d6) (w 0x209c1478ab70376 0x1764442866d116a 0x179c2f485eb0bda 0x2adc0e644b58556)) (q (w 0x20d433688b50c3e 0x7bc2d285a90f9e 0x1dc2ba41cd8556 0x54c0ab811f0242) (w 0x98c2be85c1039a 0x86c10f84b505a6 0x1dfc13f87950b8a 0x1dc433888030ae6)))))) (q (q (q (q (q (w 0x8cc39a87050f22 0xc427186e90556 0x1d7c374874b04d6 0x1ba43af83c70f1e) (w 0x59c1358200839b 0x8cc3a581cd0d5a 0x174c374875f0062 0xc5c41f41cd8e6a)) (q (w 0xf41e080a90026 0x116c22e855f06a2 0x50409f815502a6 0x168442988270cd6) (w 0x10fc14885df0bb2 0x1dfa009c2af0232 0xb8400986cb182e 0x1ba43b887910e0a))) (q (q (w 0x1d2c0188233039a 0x2dba018c78f1436 0x12dc21340a98a46 0x22d441384ed08ba) (w 0x1dfa0e6c5eb0bda 0x148c2b442019312 0x1e6c16580a884d7 0xe345cb43518062)) (q (w 0x109e1fc85fa8783 0x1f8225ac2270315 0x4342e2c3ed17c6 0x1f3c41389330192) (w 0xb543c785e70bda 0x12d43ca8231012e 0x1b2c3af82a904a6 0x25e104874b0dd2)))) (q (q (q (w 0xf41c883bb107d 0xe3441c80d501b2 0x1e3c4998155039a 0x1f3c38287910ee2) (w 0x46409f81410bce 0xaa416a85e90b3e 0x4363ca826b086a 0x1e6c39a8097096a)) (q (w 0xd44365875f0062 0x25e104874b0dd2 0x42c08380211195 0x21c415413f84a6) (w 0xb542f4859f0282 0x1c0ef40878552 0xcc401b82070c9e 0x42c083813f086a))) (q (q (w 0x554064806b010e 0xb542f387cf1266 0x1d2c08c82a90f1e 0x89c34682530412) (w 0x171408540878dd2 0x1f3c3c789330192 0xb542f688270bce 0x138c04387950552)) (q (w 0x1b2c04b820904a6 0x1e6c3af86e906a2 0x200a043c74b0062 0x1e3c4ca83ed0a9e) (w 0x15a42b3843509e6 0x21c08682090a46 0xc43cd87350412 0x1ba41a886cb0ebe))))) (q (q (q (q (w 0x11dc58640878e96 0x200c43e8bb308ce 0x25e018879b09c6 0x2eca086c4170a25) (w 0x21c04b41df892a 0x1f3c2f38bd0810f 0x1b2c1548119142a 0x1d2c04386ad06a2)) (q (w 0x21e374875f0e6a 0x286a04bc4c91369 0x4641484253810e 0x200c28d8a7e8663) (w 0xc4129879b1436 0x8dc043879684a7 0x21e39a874b0466 0x284211bc1191185))) (q (q (w 0xd4628d8553088e 0x35406c803d0ae9 0x15f408c893302aa 0x1684429814103ce) (w 0xb4c13d82910bbe 0x1c143c8877105aa 0x46421a875f0e6a 0x1ba422586cb046e)) (q (w 0x21c129875f155e 0xf1c018879b0e96 0x3201ec75f0dd2 0x7040e4408780a6) (w 0x36628d856881ab 0x112c36581190401 0x70622e86290fd6 0xf401882c70f35)))) (q (q (q (w 0x72406c85d28393 0xc43cd88030e6a 0x1a341ca81c083cf 0x16e43ca84350446) (w 0x706374878f05c2 0x1d2c0e081c905b9 0x1e6c0f3803d1006 0x17cc47540318062)) (q (w 0x261a01ec2150556 0x15743f084b706f2 0x2d242ab851707da 0xa3a0e0c7951126) (w 0x6ec0e4c1f304ca 0x1e4c26f8bfd0962 0x209c0e084e5007a 0x1f7c2ec86390cda))) (q (q (w 0x28a42f385e90bda 0x1cd43c887710412 0x5bc3cd82ab0e3a 0x1c920f3c75f0dd2) (w 0x1e5444989b509b6 0x1dfc03d88cc8403 0x157425b88810376 0x1e4c5fe805d0a2e)) (q (w 0x174c31c866d007a 0x85451485e70bd2 0x5bc40181e70402 0x1cd43c887710f1e) (w 0x1e6c3af82ab0e3a 0xf6018874b0dd2 0x7263ef85d90391 0x1720f3c25f02ad))))))) (q (q (q (q (q (q (w 0x8de39a8bfd0a3e 0x94e59688b90ab9 0x12e43ca82290401 0x55c0b6868d04a6) (w 0x214c147823304ce 0x172c41a863b0cda 0x80212fc79b0b8e 0x18bc31e819311d6)) (q (w 0x16c41478a6f0bba 0x8240ce826904ca 0x1dc412f81f503f2 0x2fd427e879b0e0a) (w 0xc438e82370f26 0x97e39a803d0e96 0xa52133c11f13d9 0x66c2be82670b1e))) (q (q (w 0x9ee0ce826904ca 0x214c40989290d59 0x1dc413d81f90b96 0x1cd438e87050f22) (w 0xabc36582ad054a 0xc438e825f17ea 0xf601e874b0f36 0x2b0c17e8499005d)) (q (w 0x2ff402e84df0a3a 0xf40dd81c50f26 0xc438e87350e96 0x99c2be402f8f1e) (w 0x200c01785d2807b 0x8d2017c6e90e6a 0x6f40e1819d0336 0x6f610b8576833b)))) (q (q (q (w 0x82410a89b50f29 0x71425281f3096e 0x70e23184670f26 0x7260e485e705a1) (w 0xf0c11ac4cf05f9 0x136c4b389b51166 0x72410482150f2a 0x144c5fe8793038a)) (q (w 0x146c119825d10fa 0x1cd45fe8a9284bf 0x136c507896684f7 0x70c10a87951126) (w 0x17742e4863d03e6 0x9ec3c981c5051e 0x70e28d873504be 0x259c4da872b0d59))) (q (q (w 0x8542f38795137e 0xa3c0e485d90412 0x9ec1308793038a 0x1d2c28d81c304be) (w 0xbc018871d0e6a 0x200c39a85d30f1e 0x112c06c40318ebe 0x1b2c15285d30387)) (q (w 0x1d7c01888030552 0xc601787350e96 0x2bd20e4c20903ed 0x16e4163856909a6) (w 0x12645b8425f8a36 0x97a156c2c704f7 0x200c01780311666 0x124a017c7350ba6))))) (q (q (q (q (w 0x7b427684e90632 0x136427c403183ca 0x2eec374425f8992 0x2bcc234848a85a3) (w 0xeee3fc81f485c3 0x99c10481bb14e5 0xa40078b01168a 0x1d2c38287710a4a)) (q (w 0xa6271802f0346 0x54c0ab807714dd 0x10d4043843084cf 0x44c5378b45001e) (w 0x143440b82910376 0x32413c82330492 0x2fb42d5802904ce 0x10dc59b877f127e))) (q (q (w 0x209c2a081a30876 0x179c2f687cf0bb2 0x1e443b8816f05a6 0x1d2c155878f0e0a) (w 0xa6374802f0f32 0x7e41bb81c50679 0x29bc30180190036 0x55c5f685ab0242)) (q (w 0x1dfc03d893f02aa 0x209c2a0843b086e 0x17b43e787df110a 0x1dc40b782d30bce) (w 0xaac3c787050f22 0xa438e87990e96 0x1e5a014c6e90f36 0x1e6401480878a5e)))) (q (q (q (w 0x1640298b448053 0x1494094850d0862 0x2a9c5b580e51302 0x10d421f86cb0346) (w 0xaac59b85710a82 0x1e6414386ad0e96 0x1e3c374816f005e 0xf1e5f48a7484cf)) (q (w 0x179c30f8a29127e 0x134e11f8272896b 0x12d43e781570192 0x1c742a0877f00f6) (w 0x1dc4374816f04ce 0xaac3c787050f22 0x1e64014874b0f36 0x14bc3cc4029805e))) (q (q (w 0xa601482678f2e 0x29ba25ac2f50b6d 0x186420144f3819a 0x280c2ae45a18b6a) (w 0x2cac47084a68b63 0x179c31c81c50972 0x16de155821505aa 0x7da2e2c3971649)) (q (w 0x179c06487df0cba 0xa3a2f9c2d5103e 0x2bc2324619838a 0x702338c293051e) (w 0x17a42f6866d104e 0xaac3c7820905aa 0x706014874b0f36 0xa3c03581bb1689)))))) (q (q (q (q (q (w 0x9c40648233103e 0x179c2ec81a3154e 0x1d2c3cd82ab05aa 0x2c0c006472b805e) (w 0x68c553895906aa 0x1c7439582090fb7 0x1d7a395c6e9005e 0xa410086e90382)) (q (w 0x2fd42f940298ebe 0xbc3a5879b0556 0x1d7c3958029042a 0x136c3ca40298dd2) (w 0x7042db89028383 0x1dc401484e30e3a 0x1e6c3c7874b0f22 0x1e3c3af8be50ebe))) (q (q (w 0x8fc291810c8053 0x7064ac8b04821b 0x1e640178b6d010d 0x205e4e38b068e57) (w 0xa439588931331 0x1c745ff8bee8e57 0x11a2415c4e5005e 0xbc2728bef16da)) (q (w 0x1cae38e872b1056 0x1dfc16b83870399 0x14a4126827a9057 0x212e0178b6b1332) (w 0x1caa45cc3ed11fd 0x1cae014871d1096 0x119c425c23f13a1 0xa4043802f1187)))) (q (q (q (w 0x17c419d48cb8f32 0x12a42de834906de 0x2cac4138bf108be 0xa142a487df0c72) (w 0x23342e885e70bda 0x1c143b882a505aa 0x1d2c0e2802f04b6 0xb5c2a4845a86df)) (q (w 0x190431f85ef104e 0x15a425b8435165a 0x212c231836f0ace 0x13f4017874b0a46) (w 0x12a41a684c686df 0xdbc3c744c7965a 0x1764338436f8f32 0xb542e885e7050a))) (q (q (w 0xdbc04345f1838a 0x46c232436f8f32 0x131a470c28f0526 0x191c47085dd0c7a) (w 0xb2c2c184630d96 0x96c38287911096 0x1d2c0e28559005e 0xe6427d44c789fa)) (q (w 0x133c47e45dd892e 0x131c28985670ad2 0x1394017823f0a46 0x148417e44c78bba) (w 0x11342b58569099e 0x131c15282a90d96 0x1a3404385dd0e96 0x824109820f0416))))) (q (q (q (q (w 0xdbe3c9879906de 0x174425e854709d1 0x17ac29788b50be2 0x15aa25ec21505aa) (w 0xb5c25b8549150a 0x18ec41385e7165a 0x2fc42e385cb0fbe 0x16bc31785bd0326)) (q (w 0x131e27e81c50b06 0x20aa2e8cbe30399 0xa9410a84c7050a 0x1e643ca84bd054e) (w 0x1c143a5802f04b6 0xdbc04387710f22 0x1d7c3cc88cb0f26 0xdbe39580290f1e))) (q (q (w 0x160423484fd0bed 0x66400a80af0912 0x2cac0f98293051e 0x23342f387df0bb2) (w 0x1592244c1c505aa 0x266429484990fd2 0x13a225ec36f0052 0x12f425b8563118a)) (q (w 0xa9416a85eb116a 0xdbc5918795042a 0x12f63af872b0052 0x159a263c5d10f1d) (w 0x113447245d18a52 0x13344cc849905fa 0xb5415486cb0ba2 0x85425e874b098e)))) (q (q (q (w 0xa41b78b230f2a 0xcea25ec72b0ebe 0x13bc25484bb070e 0x17d4248850509d2) (w 0x15fc2bd86070912 0xa4c1478015015e 0x18e459588b503e6 0x179c2f587df0bb2)) (q (w 0x1dc415282d5119a 0xbc29e825b0e0a 0x1d2c3c981c5042a 0x1f7c2ec8abc802b) (w 0x71410a82d50bce 0xcee017874b0f26 0xfb42b784b71821 0x124424c8553089a))) (q (q (w 0xaa436589990a52 0x2c8c3ca80150676 0x155a00ac74b0f1e 0x12f400a433b941e) (w 0xa43af872b06de 0x12642088556802b 0x1e3c5f2801486df 0x138c38e40158ebe)) (q (w 0x1d2c56588048913 0x8541c3854b0fbe 0x122426d87950efe 0x1e3c26f87930f32) (w 0x12f627180148913 0xc6c25d83b7107d 0x13b4585845f015e 0x209c147829309de)))))))) (q (q (q (q (q (q (q (w 0x1d403c85d9116a 0x23342f385eb0bda 0x1dfc10a838705aa 0x1dc415284db0f2a) (w 0x1c740e287050f22 0x137c3c9874b097a 0x1d63af878f002a 0x293c22684991331)) (q (w 0x73416a82a90d96 0x1e543bf8215070e 0x12f438e807509b6 0x1d7c3c7874b0912) (w 0x1e3c5f280150052 0x32413b40158ebe 0xa4a03ac1570332 0x1e60e288050bb6))) (q (q (w 0x2be126813f04dd 0x5209fc72509ed 0x14d43e041cd951a 0xe243c5426f8a62) (w 0x12f63f2845e8913 0x7c2263c06f0f15 0xa8413b81bb0332 0x55c15281130192)) (q (w 0x21243f582d502aa 0x21b45c544f78bde 0x4ac45881c10342 0x15be10984f68a97) (w 0x117c2a586290366 0x1bd43c5838900de 0x7022a5c5310ed6 0x744093457b8342)))) (q (q (q (w 0x1fcc45885d1801a 0x17c6298878a8bb7 0x13dc314845f0712 0x21740d9820900da) (w 0x152e2a585db079e 0x152c2fbc5310ed5 0x15ee2bd85d08a97 0xe242e8c3d106e9)) (q (w 0x1b427b86130f16 0x1bd42bd81b30426 0xbfc246457b87e6 0x15ec2ed822a8c0f) (w 0x22c42a583f30ed6 0x152e0ad818b1002 0x152c2bdc5310d31 0x176e0958b8a8a97))) (q (q (w 0x116c22e83f30911 0x18f603d878a8913 0x340e8823b170d 0x1c964ac800c8e3b) (w 0x1c763f988b10e39 0x1cae0ab87f903f1 0xa8c0cc80c90376 0x18f43f2c27104e6)) (q (w 0x1c740d9826f048e 0x1c760ad85310dea 0x1242f38931013d 0x343e78379009e) (w 0x404072815313de 0x44c37a815b0192 0x4bc0d3800c813f 0xad438e809f04ee))))) (q (q (q (q (w 0x14c43e286d7087e 0x20042fb88b102fe 0x1b4456409f8a96 0x152e3e881548203) (w 0x216238ec12f0019 0x1a0a04fc3cf013e 0x19b42e147d19012 0x170e3e7861f0b4a)) (q (w 0xdd21d9c3b30861 0x187c3f58885175e 0xf4444b48098c52 0x20ae404845f07a6) (w 0x1a0c3e8873300de 0x1b7c41fc5390fa3 0x212e0bf815b0a72 0x6ca15bc5b3056d))) (q (q (w 0x284c00645b3954e 0x232e09589a0912f 0x91c589484b9096 0x2396036881e91c3) (w 0x23f629c85350e7d 0x155a481c2b50d91 0x116c58583ed1116 0x6bc10d88569297)) (q (w 0x18a42f7891d05aa 0x1ccc452873d1616 0x10fc37d87390a7a 0x14e44d0c6c1056a) (w 0x27c07a815b137f 0xfb452a49d19096 0x10fc35d49ed8a2e 0x27464e8884c9407)))) (q (q (q (w 0x286e09788b1112d 0x91c139810310c9 0x298e45287ba94ab 0xad4539c5350da9) (w 0x1f40e8889e950b 0x6cc03d8808913f 0x298c44f83871616 0x14d444b86f30f12)) (q (w 0x7e244bc8b102b6 0x29ca44fc199008a 0x2a140c58897087e 0x14d43e1489794aa) (w 0x212c4e8889714aa 0x210e421884b813e 0x3942a983a10019 0x22c444bc2730206))) (q (q (w 0x2744123887693a3 0x212c421809f079e 0x212e10988e49087 0x210c472c5390e6d) (w 0x295629a87a293a3 0x22c444b8a63848e 0x27e4e8809f1086 0x2c840c2815b107d)) (q (w 0x116c1f986989087 0x2d3c52044898912 0x2d3452049d18dae 0x12244e8843f0f8a) (w 0x274624a873c8913 0x2bb434583870d29 0x22c411d8896950b 0x9ba44bc09f1086)))))) (q (q (q (q (q (w 0x21b41514a93848e 0x54c56281130366 0x122431487eb02ae 0x9cc07282730192) (w 0x6040ad88971526 0x27c42188b1030a 0xa740728a6490db 0x238444bc273053e)) (q (w 0x210c458886d0572 0x21b64728843813e 0x39400682b910d1 0x21b453188b104e6) (w 0x154a04fc09f1086 0xcbc209484384aa 0x21b62a985510792 0x1a8a470ca6d0dbd))) (q (q (w 0x1a9a530c8d114c2 0x181a140c8d10502 0x34c34f46078332 0x65a069c3cf1776) (w 0x1ec0ab4a658506 0x15aa557c0d114db 0x2ade22682fd099e 0x1fa416a82a501b1)) (q (w 0x104427486550bde 0x12dc2a888630922 0x2bf255ec2150a36 0x2bb61608acb8a52) (w 0x133c580ca110e35 0x2bb62b8809f15da 0x27c57684cd1601 0x111c5804aed8ae2)))) (q (q (q (w 0x2bb447e89691607 0xa72576c571013e 0x1c4466429d8c4e 0x2c0c1ed4b058426) (w 0x4ac4e185689607 0x1cf2583c44b0586 0x2bb44004b25870e 0x255e10a895695db)) (q (w 0xb044a8841b07b5 0x13bc45c845e8837 0x17ac2f688b5104e 0x254610a838705aa) (w 0x21a2595c0e517a5 0x22c4595800d14c6 0x27c20d8aec9657 0x2a4c14f441b8ae2))) (q (q (w 0x262c0064a1b9436 0xa5e09782971527 0x21743f2c07b0fc9 0xf3c0ad82470be2) (w 0x6cc50d829704de 0xa5e576841b1162 0x106e4ab86251615 0x2c2a50dc21515b9)) (q (w 0x552523c387148e 0x8545234aed8b86 0x1b4c15a87be96df 0x270e15f89c2975f) (w 0x1fac45e81e703ed 0x79e10985ef1092 0xd2c21b83130b41 0xdcc1ba845d08be))))) (q (q (q (q (w 0xe240f386130c52 0x1cd43cd86e90d1a 0x1dc43c8875f0efe 0xa5c0ad80f508a6) (w 0x2f7c0d98ac50a7a 0x2dbc44941e7852e 0x22f621f85570922 0x28c410482150401)) (q (w 0x8063cd88bd07da 0x114c3af877f0d96 0x79c0bf8bdf117b 0x79e0d9829702b6) (w 0x79c5b7c4531005 0x2c1e583818a83cf 0x179a5e9c4530ebd 0x109a3f7c2d70fde))) (q (q (w 0x116c4a6842786f6 0x209c0aa893f08ba 0x25362f385ed0f9e 0x17ea40bc571102d) (w 0x116a5eec43d0872 0x2dba213c45d084e 0x2dd20f3c1e71606 0xa5c3bf8be38476)) (q (w 0x10d422e4be583ce 0x2fbe11d87e497d7 0x62c0ad86e90256 0x6cc0f3829717c6) (w 0xfb450c4be397ca 0x1d7c0ad820097cb 0x2c0c0d9817f0d96 0x2f8c14b878f0efe)))) (q (q (q (w 0x199c582420188a6 0x1fbc15082850376 0x2fb415f821300e2 0x15bc314893f08ba) (w 0x1dc40ad86e90256 0x1e3c1c487050f22 0x1d7c0c5877f00e2 0x2a7c13b456f8d1a)) (q (w 0x1e6a5f1c629153f 0x1e640f3856f160e 0x15be14b81b30402 0x1e6c15a843f0a81) (w 0x24fc2134b078f32 0xa1427b85830c52 0x1ec15282b10fde 0x1f7c00c81f6884f))) (q (q (w 0xb5440f85e7129a 0x21a213c07b084e 0x21e264829d048e 0x8543ca8209102e) (w 0x56c21382c10366 0x1b2c38287910ee2 0x109e0d986e902fe 0x160c30f893f17b9)) (q (w 0x1fbc0aa82850f9e 0x1ec15282b10272 0x642c08bdc89ef 0x7dc49f80ad022e) (w 0x1f3c3ef882702aa 0xb5440f85e70bda 0x15aa27bc07b09ee 0x1e541608799010e))))))) (q (q (q (q (q (q (w 0x109c21a84f7042a 0x5fc36586e9160e 0x1d7c3bf87990ade 0x1dc43c887050f1e) (w 0xa5c0d981e702b6 0x212a043c4530402 0x1a3c3a682ab01ba 0x22920f3c7a70e6e)) (q (w 0x1d643618753056a 0x5441f81e68403 0x56c41f88e483cf 0x21c00a8b21002a) (w 0x109e29c872c852f 0x13de29c89a10e85 0x15be3d9827f0f69 0x15bc59980970f75))) (q (q (w 0x205e59186f08fdf 0x7143f7493f842a 0x82410a82930a6a 0x1f3c41a85e705aa) (w 0xaa408c81550b4a 0x1ccc36f86c100f6 0x3d427b84270a72 0x23940bf81b302b6)) (q (w 0x20040438015052e 0xa5e4228087002a 0xfb40818be30fc1 0xf4c0f581568fdf) (w 0x1b844a6c8090fc2 0x84c3a4838900e2 0x540d9815b0d0a 0x21c3a787470dfa)))) (q (q (q (w 0x2c1e1f6871a9343 0x1f8422d838117b9 0x24de4298827126e 0xac4590c1ab10ad) (w 0x17b416a82d703ee 0x254410042b18b96 0x1b0c3ac843f056a 0xac410a87528403)) (q (w 0x2c1c28d89371692 0x1ec29a87550402 0x5fc36186e10e92 0x1bf43a3874f1342) (w 0x540d9815b01ea 0xa5c29e825b010e 0xf4c524888a8403 0x7ac2ab81570922))) (q (q (w 0x1c4434d8b4d0fde 0x17cc155877d0f62 0x26d20f5cac502b6 0x23a41b78925168e) (w 0x24ca0f5c1eb0412 0x1f3c413843f124e 0x179c2f6878d0d92 0x22842f982d500f6)) (q (w 0x1e1c21f8a0c8fdf 0x249e2b8878d0d92 0x2b544d0c43f15d9 0x252a576c6d30f7e) (w 0x252e3e7861f0b86 0x15ba5a3c27f0da9 0x1f0c0e2836f12c6 0x46421f82931116))))) (q (q (q (q (w 0x169441a894b168e 0x1f824a5c8a10ae2 0xf4c49283791012 0x14d4576894b02ae) (w 0x249c03d82091142 0x5fc3f7c7ef042a 0x7ae0d9815b03d6 0x1eb4404c3891299)) (q (w 0x1e2434b870d0ef2 0x17cc29a82a501b2 0x15345944927958a 0x23a450c8411063a) (w 0x62c22589270412 0x7ac0d9815b0ae2 0x21c00a82970402 0x3242ea8272863b))) (q (q (w 0x179c3e785d91266 0x1b2456982a905aa 0x228c1a880d88bab 0x1ec2f98535054a) (w 0x9fc3c443518baa 0x82403d87870a6a 0x119c43e45d5842a 0x71411987bb0f66)) (q (w 0x20d414982910a6a 0x2b5415481550b4a 0x77c451494b8da6 0x71404b856e9147) (w 0x20d45a381190526 0x77c36a40978b4a 0x228c04b81550232 0x17540d9894b0a6a)))) (q (q (q (w 0x15be1a88209042a 0x56c0f5831d02fe 0xa5c04380150366 0x124452441eb8402) (w 0x218c5d983ed063b 0x7145d345d59626 0x2b1415588cd0a6a 0x228e58e815b0dee)) (q (w 0x10fc4a88a0d0de1 0x228435d86e70dee 0x56c2b888a302fe 0x24fc2ea88169147) (w 0x7ac451815b0cfa 0x21c0d980150402 0xaa44a888168bab 0x17540bf86bb0dce))) (q (q (w 0x56c10081eb1146 0x7ae04380150366 0x1f3c2f3885705a5 0x5fc366811902aa) (w 0x82c109820f0d1e 0x56c07a82ab0be6 0x806383879d04b6 0x14d415281c30f45)) (q (w 0x1a3c0c582130be6 0x14d404b418b82b6 0x55410482150f42 0x1b3415481190be6) (w 0x8043d3818b02fe 0x6cc0ad878100f6 0x1d3414b853d002a 0x7ac375808703d6)))))) (q (q (q (q (w 0x1a64404878a812f 0x14c43bd87af0e1e 0x15ea0c5c15b158a 0x25c00a818b0426) (w 0x1b5a0c5c0870366 0x80615481eb8a62 0x1f3c0aa811903d5 0x17c20f5c2d50bce)) (q (w 0x8040f585d580f6 0x179c2e782d283d7 0x1b5c08c81550f9e 0x8042ea85310b9f) (w 0x5fc0f5820b041e 0x56c07a885b0316 0x96c04380150366 0x25c42c8097052e))) (q (q (w 0x286204bc09710ba 0x1db20c5c2730206 0xe2441545d58026 0x20263b0815b0d0e) (w 0x40c11988630ba9 0x1da40cc827704e2 0x1bfc3b1853503ee 0x5542d485c90eb6)) (q (w 0x1d9a2eac15b0232 0x21dc415838704fe 0x5fc36285d50412 0x56c3ae8add1012) (w 0x1d8414b80150366 0x17dc04380970e8a 0x1b8c0438097002a 0x14cc36b4087812e)))) (q (q (q (w 0x8cc5ba40978d82 0x21e2298086852f 0x84c2eac16f0be5 0x8ec44b480980da) (w 0x5bc41f48179162 0x2024152881690af 0x1dfc34588570366 0x157c1a7899c902f)) (q (w 0x29642ab434f8ab6 0xa7244bc3ed08aa 0xda450848a38482 0x270c0a481450aa6) (w 0x2724a5c0c5057e 0x14e4399494d80ca 0x41a4cec77f12c7 0x3944c589c3849e))) (q (q (w 0x8ec5d44a0d8066 0x4bc096800c94b3 0x414116809a95db 0x1442a98b931692) (w 0x8ec5eb82a30096 0x2834458800d15da 0x17c40438817133a 0x4ac4a5404b8efe)) (q (w 0x205e043880300a3 0x2fb22eac07b0ba9 0x232c40b494b8cce 0x267621f86d4902f) (w 0x26fe07a816f137d 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,14794586003383372562438),(9,20771215915279992755492794126762762269),(10,117660630597718),(11,100957333602311148436799560),(15,70427603630808318149271692),(19,71939720181063231424749703),(20,1135024766727962710),(23,117660227911766),(24,111234457600773036735569960),(30,2028404386283632045547957453545478),(33,747805852612901954708832616486),(37,37056571293585210202473397717731647519),(38,13624279181),(40,1121499122291155097),(45,2028404380540865417948601748922374),(46,9187577560622870315190),(58,10552361790336296804366),(60,32340979549718945017839630),(63,8781442908838572466311),(64,8781442908838572515472),(67,1004408281698148505),(69,309519165923789313518227292177),(75,136351656935452),(79,76171108290306255799656535),(84,139104529907869),(87,6973693506565218418832),(93,16309379102),(105,819738700904062999),(106,2170465435548038744536191313526790),(108,1139547611231649980),(109,8296213655892576140887563882840074),(128,14508844000472858901004305),(134,1139544311354597559),(147,842273747042017419),(159,9298280541963954225328),(185,11806208973588706598929),(190,9664208929),(197,9187564016834813632665),(201,23757471843),(203,1819509227992186914),(206,2028404386284037923464322595741730),(207,1324087979945549830),(217,1425454),(222,309519165923766788923020664849),(224,8781654582419776725158),(225,1139547611231387805),(227,264949393987743655112111964166),(228,1360184397399375886),(229,1121518367435989142),(230,963872585577373782),(231,2535598341431173812536387584983106),(239,139104933011697),(241,2028404386888058061867123749240838),(243,41875022778305228305402149842394021919),(245,5030423845294406222871223085563935),(254,100067437764751),(256,9150287669934925783099),(282,1139543212782420168),(283,9187573052623786786902),(284,36272091640008663909163026),(289,1044888445837303838),(297,63145672633752686771464434882573721647),(303,1139543212648169648),(307,136355683942486),(309,139104530170044),(311,16644980823),(317,1139547611298865340),(319,75264598474120606522744977),(320,1116998270905163831),(331,118209782161459),(333,648580472037040158),(334,1053945679448522926),(342,1139547611298865345),(344,4772522824638343840398824986836989585221943310),(347,307039355139028683867243692060),(349,106115422724249),(360,963870386016665623),(368,133056477839526),(378,14794739153262386675778),(384,297137346941367964621597106216),(385,16617114724944771795730637837180223498),(386,1468220762355195910),(398,70424098393610353373347857),(402,133606300901577),(403,62871485144761566481203340),(404,16711819465),(405,8781474434036232470663),(408,11584825526706189361181),(409,6715317473098133643318),(413,1121527164670066902),(414,1486246156249423882),(423,517249969260297448407461202620828797698114),(424,23112771336272609700693418499811384071482962608159),(426,12282282131),(431,133605160050886),(439,16711753881),(463,16107839632),(464,16443203723),(471,136353804386393),(473,73148129617964379319517330),(476,517249969341432039186687935647780430217282),(477,1292559484488859662),(480,18777373921608059924081185397051629602),(482,599230082293228958457462407307),(483,20771215915288153484462613427749511202),(486,133606300901530),(492,134156727894231),(493,139104932823227),(507,963853889651286094),(514,842273746773524627),(515,119311441690777),(525,279807093454708262015361998880),(531,102266795909178),(550,139103053611165),(556,12987070831177098764368),(560,2535581007247682056356713288040480),(562,34458075451054093767082002),(565,26296350451642499535708185),(568,36272091640008665385730114),(580,871585959133831136440144814112),(585,1621361843598065704),(589,136905372664009),(590,1117024664956977318),(598,16443170982),(599,8781713157805590397102),(600,9298240007917839073450),(602,2434171432993476226266909538533430),(606,29319698112917294823948302),(609,277331515939669825595971534882),(610,13429788191944845393964),(611,1116958680366063631),(617,16308953238),(618,9298244511517399384240),(633,1012654901588333646378166329367),(634,626472924403076050965243756749),(635,5111783769271665679725228890259480),(645,111225787599529900205940815),(652,1675405039932162132),(658,1071980970490773638),(662,139104664256712),(669,1751966233395904566),(671,1094478076094898330),(672,37783396411922745173442592),(673,1022605575949762050458300932138),(677,1445673074652561422),(695,1551071831648772855528412372734115228973094980305792794655),(698,14351864145614343323654),(699,37783101309053563100954672),(700,14499438098204019736582),(701,136349106233360),(702,1747451633954258978),(703,14942159955973048975366),(704,15089733908562725388294),(705,1842027226129039394),(706,3023169),(707,1292559484488826894),(708,3547451),(709,1860013037537509390),(710,3219725),(711,1418650926796947470),(712,3481873),(713,3514641),(714,3547409),(715,3186967),(716,3449113),(717,3547417),(719,3416349),(720,2434136767347830231678982132613144),(721,3121439),(725,14315123807345938333762),(726,1950141653927059470),(727,1769969632091111458),(728,14020646961053199835196),(729,12282150958),(730,14499591248083033849922),(731,20771479611373918284407259527203119136),(732,139104932995265),(733,3186983),(735,3350823),(736,3186987),(737,86749614598901636551639072),(738,132505379938449),(740,3481903),(742,34155991687194967395319822),(743,22655015000100817937369039062872767123310774517774),(744,12322825909438941618190),(745,16242098231),(746,453115373744453165981024772127),(748,3383611),(749,102816619511965),(750,1085498365570318481),(752,309519165923766777377276010522),(753,1094496769738989703),(754,3579064710499651502097),(759,3547457),(760,16643711054),(761,453105701636843405805099409422),(762,1819520227806462006),(763,136352327458880),(764,14942313105852063088706),(765,15052993570294320398402),(767,3318087),(769,3187019),(770,1418702609883955260),(771,130857453543463),(772,16175055023),(773,1508768004824694864),(775,3481935),(776,3514703),(778,2892119),(780,11585037196439035723823),(782,11806208973589243494429),(786,3023201),(787,8633923006042299809963),(789,133605830877331),(796,3383659),(797,3416427),(798,1116958681439920143),(801,132506319511753),(804,8633918497494601515146),(807,139104396075228),(808,1053958323832209555),(812,1837534626517499988),(813,34156139261156903793066016),(814,12282150951),(815,24181431311140196295327758),(816,23879015370781403396653070),(817,1974494),(818,76171219038350535755956428),(819,123617277192009961460531234),(820,1121529914053034197),(822,3416445),(823,309519165813032273038830600224),(824,6368958896100940945218756199923752),(825,106114684526737),(827,11585037196439035699226),(832,8855301942176215605295),(848,1139547611231625431),(863,136905506832571),(892,136903762043084),(906,16711876821),(909,16980582616),(910,102814740267142),(911,1121529913650372809),(912,1121527164267323593),(913,819738705199775883),(914,8781442908838572474502),(916,1058466872805515403),(917,14206428078128464511811598),(995,783705507583754289),(996,12322934001327489499206),(997,14832836817),(998,11142049619144025038865),(999,3383583),(1000,55011437891655852034883615),(1001,1445673074652561430),(1002,1445681871819456526),(1003,1117024659184681049),(1004,19647110820264355939139598),(1005,130854166069423),(1006,132506923581645),(1007,3383599),(1008,12986944725439260139551),(1009,2892063),(1010,463044889616714080114094374943),(1011,76473745650166570851860680),(1012,16980353224),(1013,3547423),(1014,1058448728514674830),(1015,12656163630986211447706764885164155572887413858037838091911199),(1016,100617059221639),(1017,100617059246215),(1018,309519165923712734181814820878),(1019,11806425149669892284448),(1020,2482463),(1021,8855139778499468304443),(1022,12282380311),(1023,972875936071598216),(1024,16644489303),(1025,16644751542),(1026,11142315338119512449038),(1027,91280762353385084899541006),(1028,55311935208486548678107153),(1029,1094477525801844870),(1030,109962371203209),(1031,999917878961823894),(1032,1364608281359892494),(1033,10551974489564368805902),(1034,19647258443765338347929626),(1035,67405510514773068648521881),(1036,1139543212648243401),(1037,1071984269831102639),(1038,136904768675993),(1039,19647258394216945615552526),(1040,37782916796576830268604448),(1041,1121530463808848073),(1042,1292586425543950368),(1043,3514721),(1044,2892097),(1045,29319661219454985995280398),(1046,24181431311148993462222862),(1047,3121473),(1048,990910129078771846),(1049,10537361542),(1050,3416379),(1051,2580767),(1052,29319845722916825407553568),(1053,1445681871819423758),(1054,138555109851260),(1055,6715263414508770820127),(1056,16644489294),(1057,16711876797),(1058,117660630564928),(1059,14362787870),(1060,3547439),(1061,19647258389713345988182033),(1062,138550679928919),(1063,100617260753046),(1064,1139532765609935048),(1065,3514655),(1066,136905573982361),(1067,6715263414508771090463),(1068,16644751456),(1069,136353804664890),(1070,16644751390),(1071,16643448862),(1072,16644489246),(1073,139104933011672),(1074,16712098008),(1075,1139516821147631770),(1076,103366643826827),(1077,1589797059895312398),(1078,1121530462466654360),(1079,999917878961684627),(1080,136355683762240),(1081,136352328237120),(1082,16644489312),(1083,133055269830720),(1084,98416693690502),(1085,132504104698031),(1086,1139547611231699122),(1087,111230030526305587991805976),(1088,133606502391978),(1089,19647258394225192422604814),(1090,3383631),(1091,34155733468823776722681870),(1092,1589814654229069838),(1093,1135044010932404336),(1094,1139547611231748312),(1095,2744607),(1096,24181431293125797785845777),(1097,1121524414682103894),(1098,9335137999662871871633),(1099,111230362392054681878339632),(1100,12685074598),(1101,12685074607),(1102,127556637876399),(1103,11142585547498675355659),(1104,1134992872366907451),(1105,1094503364929478830),(1106,616566981956874076480680198176),(1107,1914073827399745550),(1108,7563885732483294199948),(1109,8781492448984833335435),(1110,14508844000472858901004302),(1111,8633945524040772239534),(1112,102816619372691),(1113,1085498366644265136),(1114,3481969),(1115,1914091971019407408),(1116,16710967385),(1117,94905289007684416478355482),(1118,5111783781664483762066362001121312),(1119,37783211921949166198521888),(1120,118211661627592),(1121,139104530292919),(1122,16712106089),(1123,247607956756593337525648572422),(1124,11142315338119445266446),(1125,12550856861),(1126,19647258394225192691040270),(1127,100616455241779),(1128,1116976274834137143),(1129,9150422825756194070571),(1130,1071985919098314891),(1131,999920077649698963),(1132,32644945066126123295170586),(1133,11585073225236054728730),(1134,139102986403949),(1135,132506990543049),(1136,100059182391311),(1137,1139544860908855483),(1138,12214599767),(1139,1657454966879428688),(1140,1080959577744744497),(1141,109412398870107956040917039),(1142,14020088508102268911676),(1143,133605092835482),(1144,13577366650333239574576),(1145,7084252354570109820987),(1146,999917328870465671),(1147,8191349782456284315798),(1148,1053964373361049804),(1149,7084387452663326171179),(1150,16241836119),(1151,16711876713),(1152,1925342),(1153,702630266581557309),(1154,119311374540934),(1155,12987016787981636993041),(1156,1071985919098437771),(1157,1094496769738989718),(1158,999917328870744214),(1159,1292586425544015904),(1160,4503214927883643511930915215630358),(1161,62128917192734),(1162,122059885224090),(1163,10551929440923711389721),(1164,130855911104678),(1165,75263601827462591728287792),(1166,11806479192865420607517),(1167,9298280541963685699792),(1168,13356005721448725102666),(1169,1121528814340014256),(1170,1121528813333381296),(1171,2821383225409059003712583618482699397448859679),(1172,106115489833113),(1173,16443203754),(1174,1292586425275514912),(1175,29319698112917294823981070),(1176,1441249191900184608),(1177,10551803340134145040406),(1178,1089954680358510679),(1179,39187627820238942663536384255086930921579285291022),(1180,102815746965565),(1181,29319698112917294823981078),(1182,13577312604388730871887),(1183,9335173933341664993310),(1184,139101174235293),(1185,5903647236803349586055),(1186,139101174210713),(1187,130857454583847),(1188,37782510927659966457446429),(1189,20771215915288153484462613428554760226),(1190,62871706505693199774892168),(1191,34156139369260889183813712),(1192,616528295297547660582319415328),(1193,16712007769),(1194,1589788262728417294),(1195,111225344855148633803726895),(1196,1071953480082833547),(1197,1139516821147566234),(1198,10551929453568162258970),(1199,136905506963639),(1200,1589832798117167152),(1201,12214526030),(1202,1071984269831356616),(1203,136905574195416),(1204,1139547611231781084),(1205,118209782268039),(1206,1139547611231781064),(1207,136905506832567),(1208,103366643826845),(1209,1508759207657734176),(1210,29319845686895725909377038),(1211,240188175867049786649616834577),(1212,29319698112943135964528654),(1213,136905573965977),(1214,999914579554689163),(1215,139104530301141),(1216,98416425255046),(1217,1418702609883824188),(1218,15772401839),(1219,136905372827856),(1220,10551893412126692425745),(1221,12282380423),(1222,34155069322960886986653713),(1223,1121530462869053618),(1224,1139516821147066461),(1225,999917328870326407),(1226,29319845722916825340444701),(1227,999917878962077719),(1228,16980582632),(1229,297137347420983308888509530152),(1230,8928926761944420720733),(1231,8191327264458147061898),(1232,5050629505637752159707425436549134),(1233,1080970025119252624),(1234,13577366650333239771216),(1235,1288114707726852118),(1236,999910181373714586),(1237,122060556288027),(1238,7895909072372517560347),(1239,12282151047),(1240,16711876725),(1241,34155991687204313848217632),(1242,136905372827824),(1243,999917328870269063),(1244,16980476124),(1245,29319845722916825407553565),(1246,16617053865335653605904364094353457167),(1247,5050770648637318045643307362033695),(1248,14020088509751939129436),(1249,806232304498425992),(1250,999917878961954951),(1251,1085498367919333552),(1252,8892402627796627103889),(1253,118761685827734),(1254,1094504467595215022),(1255,1139544311555875029),(1256,1121524412534620214),(1257,16980123808),(1258,1288112508703596558),(1259,12886081569),(1260,132504104468625),(1261,132504104444049),(1262,62871706699349633019265160),(1263,999917328870596743),(1264,999917878961684615),(1265,118211661086854),(1266,36271648855093902355791906),(1267,16175161566),(1268,37783211944482009621430304),(1269,133606435135689),(1270,74054712901327310658183185),(1271,29319845686869884500394006),(1272,8929224051753341321418),(1273,777500098112332844916797833275),(1274,12953452701),(1275,1135039612953690313),(1276,122060555894859),(1277,73148646162831639058219212),(1278,133603213631654),(1279,14832697501),(1280,76171182144862937690120394),(1281,702630267856855070),(1282,262473513171289620815049670666),(1283,37782916796570231252451357),(1284,1139544862318362829),(1285,15089945614032249954338),(1286,824246703007867015),(1287,1071984269831381206),(1288,136903761952921),(1289,12282175623),(1290,10551785325185745502233),(1291,130307027779789),(1292,16712081624),(1293,864753254150823951),(1294,12953297049),(1295,11806479192865622130720),(1296,9187478466586318659737),(1297,10551929453568162258958),(1298,1094496770006950035),(1299,16712098024),(1300,11806479192865622065184),(1301,999917328870719511),(1302,111230362982079015997546604),(1303,106115489833105),(1304,4612122915974116933661),(1305,121510599155912),(1306,8966117537701804040339),(1307,1121529913046376658),(1308,1121529913046393045),(1309,1094496768799236243),(1310,76171219038350535755956427),(1311,34156139369260888915304480),(1312,12987052816778589241376),(1313,13355924648406880313355),(1314,139104395952333),(1315,34155991763780352463994912),(1316,34155991763778151360233489),(1317,10551929440923711381518),(1318,12281339943),(1319,139104932823228),(1320,12953550897),(1321,34156139337730741036646417),(1322,16241131607),(1323,34155991763778153507848224),(1324,139100771770522),(1325,212523165492200682788326650029407069528578917757329434),(1326,819708462857895969),(1327,1099011912359174291),(1328,1116992773347090489),(1329,842273747645497431),(1330,122105197422657603369189401),(1331,1094505567106973866),(1332,14020088505352482938909),(1333,309519165923712737481087778833),(1334,10551893420373096783894),(1335,123615100291544634567647238),(1336,14315123796898765725730),(1337,133051376656412),(1338,14905419607257471377442),(1339,12550750362),(1340,12322934001327489499150),(1341,133606435135701),(1342,15200554014284406333471),(1343,139104597278899),(1344,71939720181062681064751242),(1345,122060556288147),(1346,131951059804241),(1347,133603280773290),(1348,100059182276633),(1349,1134992876326101023),(1350,12953321629),(1351,1080963972637270070),(1352,76472675504782428916056208),(1353,100617260515466),(1354,1094503916631670988),(1355,15771516958),(1356,136905506963643),(1357,702614870398582801),(1358,1139532765609918618),(1359,15975704609030874193934),(1360,133605092442262),(1361,133605831139506),(1362,16309305559),(1363,12282355862),(1364,64684099083895969310842941),(1365,8781668101465398689926),(1366,18136064235225958058344462),(1367,86441406191725022686732313),(1368,118211728736455),(1369,309519165923789295375412863002),(1370,6862837375892594237487),(1371,9335137985368885264541),(1372,999917878962102422),(1373,8892402619550558421168),(1374,5132066197314424724028084787208224),(1375,130872971751863002314694698),(1376,1121528814340161702),(1377,1071985919098724522),(1378,9664061455),(1379,13577312602188029493265),(1380,136123914217848281091900132054675910377478),(1381,1139547611030438076),(1382,864753256096997423),(1383,1914091971288039472),(1384,702614872546091038),(1385,102265051004955),(1386,1080966175620202523),(1387,85768349900827),(1388,450644330439247676003790012448),(1389,12987070831177165439005),(1390,105557411618831),(1391,1058442130840731787),(1392,8929021365024385925136),(1393,14965981214),(1394,824256600088977543),(1395,8634098665670831399066),(1396,1094505567106941094),(1397,1094505567107219622),(1398,12550627462),(1399,1053964372689502346),(1400,12986944725439192760337),(1401,129208187142310),(1402,1139547611231781052),(1403,12953542816),(1404,76473561182700542774075563),(1405,1053911039865626654),(1406,1139544862251368636),(1407,67103352950441142543122578),(1408,139104932692121),(1409,139104932552857),(1410,23878683284360327426474001),(1411,16980582489),(1412,1058467972987986059),(1413,12987016787981905813536),(1414,8781704123664945242278),(1415,65289410570967669760229521),(1416,139101174456496),(1417,16241057822),(1418,1139532212565377168),(1419,914332989407846546),(1420,139104932954299),(1421,16241836062),(1423,1139544862318485692),(1424,297135834677153674679797694488),(1425,16980582641),(1426,8855256863844516618294),(1427,132506789265438),(1428,139104597278877),(1429,6936818045460692074583),(1430,13355929156955920621615),(1431,118211594109078),(1432,133604823875718),(1433,139104933011691),(1434,127557711364185),(1435,1818799),(1436,136905641001160),(1437,100059182276625),(1438,9187397371002807853192),(1439,1032498816889629418867927523354),(1440,12987016787981637378080),(1441,119311374590104),(1442,100617059385486),(1444,16712106225),(1445,15827869418528436387869),(1446,1134986279256858705),(1447,702640713217220636),(1448,623986463087051628251510693920),(1449,12685074582),(1450,12282093703),(1451,13023964328121953124412),(1452,13356005721448725102634),(1453,16616891588724640494861850376637980693),(1454,1090001967412740294),(1455,1099011915781652647),(1456,16712007869),(1457,79172421288017),(1458,136904768413846),(1459,128658095661235),(1460,16308953254),(1461,12282380463),(1462,16308953263),(1463,16644825270),(1464,139104597115068),(1465,846779546229465235),(1466,118209782366361),(1467,1949911),(1468,1089950282312196177),(1469,819684821075894287),(1470,309519165923789313519502458912),(1471,122607761014838),(1472,1012654900665982928595003260938),(1473,999920077112828061),(1474,1053948428227633326),(1475,102816283967627),(1476,1085463728873414798),(1477,102816619511962),(1478,129758144315562),(1479,1094478076094898346),(1480,133603213631623),(1481,12550856854),(1482,102816619487367),(1483,2292159898610742275262897157709858),(1484,118211594469526),(1485,1117012018828206232),(1486,1067475172243120282),(1487,1044953322795352199),(1488,118209782366355),(1489,15200680128819680116784),(1490,16643940382),(1491,7651278878),(1492,139100771729562),(1493,122608969900166),(1494,133605092581515),(1495,9298239962829606625341),(1496,1115169303941853409147990304052000283252965393),(1497,139104933011688),(1498,1121528813534494894),(1499,1139516821147631786),(1500,1071953480082833451),(1501,963870386016215063),(1502,8633913996085943459883),(1503,963872585039691799),(1504,79167052046361),(1505,13023757126250176700438),(1506,279803768724178316658479456278),(1507,12322780866295170981919),(1508,52780920479773),(1509,139104530219195),(1510,6442835983),(1511,11806425149670160719904),(1512,11806208974138932191257),(1513,122608432103488),(1514,1621361843598065703),(1515,16443203767),(1516,16443498592),(1517,23878056036510077672480790),(1518,123314123386407213708361757),(1519,14966063190),(1520,19647110815760756311769105),(1522,16712081497),(1523,117660629778465),(1524,122408351372412926619615298),(1525,1585388571379499040),(1526,123315045737123898500644930),(1527,56524034268912668092137503),(1528,91284746309640615218200616),(1529,111234162421339913628229664),(1531,6125535304632931208008994249834530),(1532,1288112508703596570),(1533,12987485162342346924063),(1534,129207851728951),(1536,1094496770007195795),(1537,7969817686545534189703),(1538,963823652342865937),(1539,212947450041573385342862573574),(1540,91281795357530870960750639),(1542,7895909093815544946774),(1543,10551893420373096783898),(1545,136905507086552),(1546,136905507086425),(1548,16712098033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568945,get4 s2568945 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568945 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0c5d9838713a1 0x2c7629c88fd1056 0x6cc03d816f137e 0x22f24dfc8170096) (w 0x6cc0b789bf1606 0x270a40bc803102e 0x3944c582770042 0x26fe15a8808917b)) (q (w 0x5bc0d9871d17dd 0x205c45e88b10096 0x253459e404b810e 0x154a38ec00d0066) (w 0x2cf450880351672 0x12c4b18014902f 0x205c2278568917b 0x20aa4a6c5290596))) (q (q (w 0x544e1c539164a 0x12c0b781b300f6 0x126c17e4b03917a 0x94083449b9422) (w 0x31438e800d0066 0x1c741cb88168e3b 0x79c09481251606 0x21c0d9804b02de)) (q (w 0x270e0b789c28e3b 0x270a581c0c5028d 0x19440b49c38936 0x11144e14b259606) (w 0x1c7403d8b250892 0x6cc0b7808703ce 0x79e0258015117a 0x21c0f3894d10ad)))) (q (q (q (w 0x4420f3c04b002a 0x126c17c80c7006e 0x31c601471d9422 0x126e508849b0e3a) (w 0x8ae2b8822b09f1 0xaac0d988090d15 0x51a38ec78d0e92 0x41a063c445018e)) (q (w 0x3940198857818a 0x2c0c0948125001a 0x22f640b844900ca 0x79c02580870e3a) (w 0x3141658a908e3b 0x1a2c10989269387 0x1c74225894d02de 0x12c00a81b3010e))) (q (q (w 0x2a14415468b83ce 0x6cc03d816f0936 0x9dc01088568937 0x494006402181ca) (w 0xa9406281488e3b 0xd9411586810baa 0x126c2248b0306d6 0x8ae01088330366)) (q (w 0x205c03284491605 0x8601088330456 0x8ae225894d1385 0x21c0f380210d15) (w 0x13da010c04b002a 0x2c720f3c01502de 0x79c2ac896300f6 0x540b781b301ea))))) (q (q (q (q (w 0x1b0a0f3c0210096 0x126e3ac8685137e 0x19ec34d81191341 0x2b1424d88a11012) (w 0x1d2224dc16f0366 0x4fa27bc16f0fde 0x1d4c104868b892a 0x1b0c15a89510baa)) (q (w 0x6cc0b785710eb2 0x6cc24d84f70fde 0x4e422e449b82de 0x202415888271762) (w 0x1a1436182130712 0x1bf43a3874f0e92 0x13de562825b02de 0x2c043f7c4471489))) (q (q (w 0x13dc1a888e91013 0x14f40b781b301ea 0x854404875286a3 0x1ec58389370562) (w 0x1d1c3a787490d86 0x14f40b780f50dfa 0xd442b781b304b6 0x6cc01081e70936)) (q (w 0x86025801502de 0x9620f3c8d30f6d 0x227c2bf4259847e 0x2a43e242b184ee) (w 0x9bc2ea82a50556 0x6cc3c5816f03d6 0x27fc13587c48153 0x7ae15282010556)))) (q (q (q (w 0x11540ab85a30771 0x1572100c53507a6 0x16943368561039e 0x36c5f68820839f) (w 0x8040e781550242 0x9620e7c53502de 0x1f1406282cb0a46 0x12dc0f585cf039e)) (q (w 0xde41bd838109f2 0x1a64137882b0bba 0x82c109820f0f7a 0x1ec0548209042a) (w 0x1dec3d7870f0f16 0x96c0b780f50ae2 0x200c29881b310b6 0x8602580150042))) (q (q (w 0x12e130826317b5 0x2a62f382690b15 0x2bca0e7c52f0f11 0x9442a941eb8616) (w 0x966206820196ea 0x1982130c23f16e9 0x2252135c2e505ce 0x114c01043518ae2)) (q (w 0xee6434800c8043 0xa9429c8b2b0e6d 0x126e010878f0042 0x13de01088e50f1d) (w 0x15be4258a630ff9 0x340978a630fc9 0x1e3c2b7868f141a 0x13dc0d987811162)))))) (q (q (q (q (q (w 0x126e24d8021010e 0x126c0b080510d99 0x14601080870f4a 0x14224dc8691525) (w 0x146010878f0a62 0x84c3d0827f0d1d 0x1e9a13fc209042a 0xaa415586cd0456)) (q (w 0x14d43d1827f0be6 0x1e04472807b10b2 0x843c780510e9a 0x1a2a028c0870366) (w 0x29340fc427f8ae2 0x22f442c44f7851e 0x1440b0817d0d9a 0x843c7808711ca))) (q (q (w 0x146423802188a6 0x1bca0bec3690139 0x1ba429a849b048e 0x9bc13343699162) (w 0x1b84010836884cf 0x2a5a028c02100a2 0x114c02843698a6e 0x1e1425c878680a3)) (q (w 0xe1c2bb873a8937 0x14e439e87331102 0x21343cd456f91fa 0x20e41f6891a8aef) (w 0x229437882150972 0xafc35d8a0302ee 0x14d437980bb0dde 0xa9437486f710ba)))) (q (q (q (w 0x173e53986ca8b17 0xb0436e84530b15 0x8437080510042 0x162e49f885c80a3) (w 0x162c42e827f0de1 0x8436e8209042a 0x2844031809a84ff 0x2b4455e4105820a)) (q (w 0x2d24378822b12da 0x8ae42e836f0a36 0xde41cb89d708bd 0x28442ae84b7130e) (w 0x2d2412185570a2e 0x23c2121c85d164e 0x1bc447685b708ae 0x18a432a86750486))) (q (q (w 0x8ac37b82ab157e 0x1bcc05d86ef038a 0x9fc37286ed108e 0x8436e80150a6a) (w 0x114c028828b010e 0x8ae17f88a680a3 0x8601080510dd5 0x14601084531089)) (q (w 0x1542121c5710675 0x58c362427f8a12 0x275c4a686c48677 0x12dc3b38a3f02c6) (w 0x25b40ef83ed0922 0x1b8c3b088631766 0x20cc5c5874483bf 0x7e436281bb038a))))) (q (q (q (q (w 0x1954415884902c6 0x149424881990a16 0x1d7c50985710486 0x1c5c56e86e308a6) (w 0xc02121c75d070e 0xdd422c850b066e 0x1844413864b14f2 0x23ac108863f0c72)) (q (w 0x1542180c3870fea 0x27f400684770742 0x118c18087451162 0x1db460c87670486) (w 0x1d7c56e887703be 0x1c5c3b0808708a6 0x144509836f0a7a 0x21e01087650eba))) (q (q (w 0x21c43b846712bd 0x146028802104b2 0x1d7a043c5970b55 0x84028876b0a62) (w 0x114c3ca402188a6 0x77e08c815480a3 0x14dc5bf424382c6 0x114c2e9430191fa)) (q (w 0x90a180c3010e7e 0x1e1437786d100f6 0xb1c01042438ea2 0x115e01082df0743) (w 0x1166017883f108d 0x6145b78863081a 0xc04010845702b6 0x58c0b6867a88af)))) (q (q (q (w 0x17561638afc8b17 0xc0422b82bd1145 0xa6c37844578042 0x93412a85108537) (w 0x1bd408c88ba8a23 0x17ce3ab87c50dae 0x1b761808c1916dd 0x823f2c495128d)) (q (w 0xccc2b74809943a 0x215401785770a72 0x82418088090a3e 0xb8c26881db054a) (w 0x115c36e802105be 0x1d2440287848603 0x134654586f68667 0x1eca180c3011005))) (q (q (w 0x1a522b7c753038a 0x1a14349869b0fea 0xc0622983009013 0x56c0c2845308b1) (w 0x1f12180c0210602 0xc0240bc7430a66 0x6f2410c02115ee 0x1b2c3468793087e)) (q (w 0xa9422985770f2a 0x27c1178a8505ba 0x1b744108181030a 0x842b884570602) (w 0x1c43fa41bd8366 0xc063c0868f16c6 0x6f439b853917bd 0x115e04f8bde837b))))))) (q (q (q (q (q (q (w 0x1b441f981190bc9 0x1edc37786930f26 0x1b7622987510f0a 0x1ffe07487ff16e9) (w 0x84410c2c705b9 0x148c0868568907f 0xb64229810d84ce 0x6f44e985b9107e)) (q (w 0xf4c365483f8042 0x5540ab845f0232 0x20142e58853104e 0x212e0d9885b10ba) (w 0xe84426c22f05b9 0x844e98185107e 0x20fe0c289d88743 0x90c36e843f0b85))) (q (q (w 0x62a36ec7b90da2 0x6f417182dd049a 0x11dc28848578042 0x99c2b884d51132) (w 0xb741d0885708a6 0x19f242bc021037a 0x2172434c58b1536 0x2b145a48869115a)) (q (w 0x9540cc80c901d2 0x6cc16c8899015e 0x215c41f8a1d0412 0x1b72057c021037a) (w 0x1d443dc86d1055e 0x22061288b488dbb 0x214c4ea48958316 0x201411f85cb04e6)))) (q (q (q (w 0x114c42d826710ba 0x2b140ad86dd112a 0x287405782df0366 0x6f441f88570412) (w 0x2f6a057c3a10042 0x1e1437786d102c6 0x1d2403d86e090af 0xe1c47886f6912b)) (q (w 0xa4c5698ad5029e 0x7cc32a85c7106a 0x53e44a81c5157e 0x2b4c56a838711e1) (w 0x1e40ac86e0913f 0x214c32584d1113e 0x53c0fb85cb0fbe 0x227c03d86f6829f))) (q (q (w 0x171c41a829315a6 0x71455f81f30caa 0x227c03c48a3912a 0x1f7c37086f70c96) (w 0x53c45181f7115a 0x6645a980c910ae 0xa941048a1d1132 0x6cc0c282df05c6)) (q (w 0x2bc1d08021037a 0x1bdc3fa86f0829f 0x6044d148a38dc2 0x20d40e284f6914f) (w 0x13de2d485c90b4a 0x13dc3a4882b0e95 0x22c606480e902ae 0x1d4a45ec1c51559))))) (q (q (q (q (w 0x8cc0cc88bd156a 0xa6c458827304ee 0x1d4a469cac5150a 0x22f43ef87591746) (w 0x9dc119819903ee 0x234c45188b104e6 0x1d4a458cac5150a 0x201419988bd958e)) (q (w 0x155c45a85c90922 0x40c0ab884b0b52 0x202416f80c901d2 0xa9416e82091146) (w 0x21a436e8ac51162 0x2a1401081bd114e 0x6cc1d080af029e 0x227c09b86d89097))) (q (q (w 0x214c325808d02aa 0x7dc2e587df0b26 0x228c42582770332 0xa9416e82091012) (w 0x2b1443486dd1162 0x2bc0a78a85114e 0x840de81b30742 0x4de15c82dc815f)) (q (w 0x2bc0108b850379 0x53e0c2822e815f 0x61457b43a185be 0x1b7621f8bc48b27) (w 0x1e543cd86cb0efe 0x1a32404c0c901d2 0x2024374484b88a6 0x8bc09b480981d2)))) (q (q (q (w 0x2944402489f8b26 0x16a427b85c9054a 0x1bac08c8988914f 0x22c60ad81810d9a) (w 0x82403c8a1d15ad 0x22c416f82e3054a 0x20fc3478071114e 0x234c5c2874c91a7)) (q (w 0x234e3cf80210366 0x1a3c56284f71161 0xb8c16e8185054a 0x13fc3d144f78f02) (w 0x19d459682530aba 0x1e9c55f84b90c82 0xb7c4e982a5049a 0x13dc10481c5030a))) (q (q (w 0xa4a129c79f0e9a 0xb7c41a8119054a 0x251445885c70d9a 0x1bac3d388a7100a) (w 0x94c347830100e2 0x1d340e284f70412 0x234c3d0879f0042 0x2bc0d981bd0f02)) (q (w 0x2c4422b82e284a7 0x8ba22bc0210ae2 0x234c12984570b26 0x840de80af0f02) (w 0x6f62338510815f 0xb7c057802f11fa 0x24ca129c4530042 0x29141ce445782c6)))))) (q (q (q (q (q (w 0x15c412f89c70fd2 0x6a448c425f8992 0x12cc0ec88df000e 0xb642b584190fd2) (w 0x6a6264857104be 0x840c2815b08b1 0xb661b486de84bf 0x97e129845304bd)) (q (w 0xb721b4c217158d 0x1e8c0fb8209037a 0xa4c14888db033a 0x1e740d487a7055e) (w 0x1d3439b87730e0e 0x1244275419d8d9a 0xbfc25984b715e6 0x224419a81bb0332))) (q (q (w 0x2d8c4c681f503ee 0x17240ce87a10f8e 0x16942d48835116a 0x1a3c37588b10232) (w 0x97c3c0874d0d9a 0x56c0c08185158a 0x6cc057857104a6 0x2b402d419d8042)) (q (w 0x55c046819b0032 0x1fac2ca81f702aa 0xe2422e86291092 0x1dc43c8878f087e) (w 0x1cd43bf868d0e0a 0x27c37486cb0f36 0x114c15c82df02b6 0x2b1410485710b72)))) (q (q (q (w 0x16e15d8593026e 0x2dba04fc7e30911 0x840d9819d00b6 0xb7c0a782dc80b7) (w 0x67444f8020829f 0x1444133405b80b6 0x66c23382668337 0x27e04f81568337)) (q (w 0x2dd4171818b0335 0x84057805b049a 0x66e50e88688317 0x67637480bb1625) (w 0x2b140cd81a9915a 0x57c366419b907e 0x1a3c5ed8a1d02bf 0x8240cd87810dd6))) (q (q (w 0x9c406481990316 0x20fc1268b7504e6 0x84057805b0366 0x173c25b89cc8317) (w 0x7dc3ef864b09da 0x1b24369807b070e 0x8240d9819d02c6 0x10fc2e185f08337)) (q (w 0x2f6c3c686c91266 0x20240d48895033a 0x6cc02d80af0336 0x5620cdc0c90412) (w 0x1ec08c81f70ff2 0x1d3437586cd02b3 0x9cc064819b0f02 0x287444c824d0332))))) (q (q (q (q (w 0xa94010805b058e 0x66e10481b30316 0x16c0cd824d16e9 0x154c04f829a8337) (w 0x32408188090352 0x954126819904e6 0x2b140c0815b1132 0x19ea04fc1b3030a)) (q (w 0x2b5410b86850232 0xb8c0c5809e833b 0x2bc02d82c70336 0x664579409f8042) (w 0xbfc27781f70922 0x16a444888b50b92 0x1f1c5b188b10232 0x1bac3d0868f0d9a))) (q (q (w 0x62c04f87810e9a 0x614562818102b6 0x84057819b05c6 0x1b2204fc4530366) (w 0x11720c0c78d0026 0x7c41bc85cb104e 0x9c40dd88df0332 0x1fa45ec82510966)) (q (w 0x15ac2b384350832 0x56c0d985710992 0x62e16e820905be 0x9c406481990351) (w 0x114c104815b04e6 0xb7c0c28ac505ba 0x2bc02d809f0366 0x154c133419b8042)))) (q (q (q (w 0x40c2298251047e 0x8fc58941a984ee 0x26b43a541bd8dd2 0x209c0aa848903e3) (w 0x1e0c0c0425390a6 0x172c0fb41818ede 0x216456281bd04a6 0x66c0d481991102)) (q (w 0x8240ad89290316 0xb7c0c28ac505ba 0x84057805b013e 0x61411784530366) (w 0x8404f82df05ba 0x262c576829e813f 0x62e15c80af8476 0x86010805b013e))) (q (q (w 0x115a02dc52315f9 0x21b42b4409f8192 0x5a4353419b8a52 0x5ec34f41a982de) (w 0x14cc3de417b82de 0x66a129c73d037b 0x58c34e419b858e 0x5c435d425f82d2)) (q (w 0x61a15dc25f0d3e 0xe7616f82dd0452 0x106655783871259 0x1ef222cc5310d6d) (w 0x46449744898a62 0x1aac352807b070e 0x303a275c69d0d66 0xb1c08641f183e2)))))))) (q (q (q (q (q (q (q (w 0x4360f780210336 0x66e35584010f15 0x1bca086c4530219 0x14c43bf44f78a5e) (w 0x10643de45938f16 0x170e1d786b70f32 0x7da3fcc4010ead 0x1d642487eb00ea)) (q (w 0xe2434c84010cf1 0x202622d845d0336 0x2f4a448caaf17a5 0x148c438489f87ea) (w 0x116c21a85690a52 0x100438d876a914f 0x187c45388b187da 0x1d7416588910f9e))) (q (q (w 0x43437181a90d4e 0x19da469c1ef0042 0x193c3a287650232 0x10d415282c10ece) (w 0x117c22d88a7070e 0x1f3c30f85a5106a 0x6a446986c51122 0x1d740f780210d4e)) (q (w 0x1a9c458810d0dc6 0x4360f78021021a 0x1dfa33bc7f90d49 0x2abc35b47f988a6) (w 0x1fac1e7853110ba 0x28bc34c48a78c52 0xeba458c3890a62 0x7c437448d388a6)))) (q (q (q (w 0x1e6a0f8c7f908a6 0x7c246dc453181a 0x236c22d86290fd6 0x1aac569891691d3) (w 0x229c48bc6e711fb 0x234c47486290fd6 0x1b5a48cc1ef0042 0x14c441e8927887e)) (q (w 0x10fc3c64937879e 0x24dc22d493f8d92 0x251603a8ae2926f 0x229c3738a4b0d55) (w 0x18a43f58ac5128a 0x1f924a3c1ef0042 0xdd411781f705fe 0x1d433e86e70712))) (q (q (w 0x8240f78571158a 0x187c44289471092 0x212a3f2c2090c52 0x17c2425c7f90712) (w 0xb7c0c1884b1162 0x7bc01088d308be 0x1422f8c2df02b6 0x117444b83ed1432)) (q (w 0x2514425865508be 0x1a5a028cac50412 0x212e1c485351832 0x22b43c4819916d1) (w 0x212c35580d10a6a 0x84104845f150a 0x2a1443f484b83de 0xfd459a8a190922))))) (q (q (q (q (w 0x1d432a884b07da 0xf3c10481ef0042 0x21fe1fa8af09097 0x212c34f867d0dce) (w 0x8456285f100a2 0x56c0c187e503de 0x1b4a028c2dd05be 0x10642f8c7bf087e)) (q (w 0x1f9622d84eb127e 0xfd443285350d69 0x7bc01087e507da 0x1bc45018b0a9097) (w 0xeba44bc6f70dce 0x841e787e51096 0x2cfc369484b83de 0x16943df8ad50ea6))) (q (q (w 0x236c0f887f91616 0x23f2425c8971096 0x1d63f5807500f6 0x12dc12189cd0de5) (w 0xe1c27684610a6a 0x1b9c3788a0307ea 0x8403a86f70d3e 0x7c43f5820903de)) (q (w 0x18a431187eb116a 0x56c028839d1096 0x7bc01082df05ba 0xfd43cd4051815e) (w 0x249c3e240758d72 0x10c42578344815f 0xf0c00580b109ae 0x104c078886d05f6)))) (q (q (q (w 0x11dc5a4849907be 0x9cc4c585530aa2 0x15c412682551132 0xfdc49f845a83e3) (w 0x1bc447682428863 0x7bc01081f08487 0x24dc47441f180a2 0x24640f7802111a6)) (q (w 0xae40f88051058a 0xb1415d41f180a2 0x1440f7802103e2 0x66c1c387d680a3) (w 0x1a7a0f8c45b08ba 0x19e20bcc16d02f2 0x12be0bc867d02d2 0x1e32425c5310d95))) (q (q (w 0x12243ca48978936 0x1e3424d85608913 0x14c460c876a9163 0x1d9c229802910ee) (w 0x1f3c30f845f070e 0x6a4353875d1122 0x8408680510dc6 0x144353889f03de)) (q (w 0xa60f78021021a 0x2cfc13985a517f1 0xca446f48918232 0xf2c2ad8413096e) (w 0x12545a485570a2e 0x10fc46586c48653 0xfd44878aae913f 0x1a9c229875f0eba)))))) (q (q (q (q (q (w 0x7bc01086e30352 0x434028876d113e 0x60c54640298052 0x198c086ca8500a3) (w 0x4343f244318862 0x117c2b984db0de2 0x1bd433185c2821b 0x10c41c3810c8b87)) (q (w 0x43607a845f079e 0x10c61e785310b85 0x3440ab80511589 0x1f9607a86e711fa) (w 0x201c44fc9010ddd 0xb7c1048183158a 0x2abc35d82c505ba 0x1fac42481ef0fca))) (q (q (w 0x10fc08688078c52 0x56c54682ba821b 0x43607a810d1197 0x90a3f2caaf0fc9) (w 0x4cc15780bb0652 0x229c29a88070de6 0xf3c3f286e10dce 0x19b431487eb01ea)) (q (w 0x232c086845b0c42 0x10643c6410d81ea 0x5a42b984db0f7e 0x164a086c10d0dee) (w 0xf3c16680290862 0xb3401486628487 0x2b1454284bc8653 0x1f961648a2e8863)))) (q (q (q (w 0x1eea403c2c701b1 0xfd40b487890832 0x146c43688068833 0x90c2dc8419100f) (w 0x14d41e7816901ea 0x170e2e185928487 0xb3401482430219 0x12044af410d87ea)) (q (w 0x198c20c424393fa 0xb3401485730486 0xa42e1810d0a6a 0xf3c0b480f5059a) (w 0xa4480410d8a62 0x1f8c0f84243859a 0x10a4089843502a6 0x2d4410489f48833))) (q (q (w 0x1ec25c83870fea 0x1d2c3bf87930f2a 0x120428a45c38f36 0x11cc13f448184e2) (w 0x155c23c835e84ff 0x9dc24283ea88e7 0x9b41f0848a914f 0x9fc1ec84730a9a)) (q (w 0x10ca13fc3ab0902 0x8fc24043d98832 0x15cc2e184198756 0x2b4a239c2cd0052) (w 0x15360ab815300f6 0x434331824308e5 0x11ce166802902d2 0x1b41ca82170fe9))))) (q (q (q (q (w 0x7360c181cc91a7 0x105246fc48307d5 0x240445748e985f6 0x91c13948af848e) (w 0x243e076800c91fb 0x22bc239491981d6 0x11ce166802903de 0x268c11789f5030d)) (q (w 0x24fc44886c8915f 0x8245ed87490f1a 0x22bc12a805105ba 0x15cc331847b0aa2) (w 0x6640f782cd0052 0x1ec395492784e2 0x2b4c2f086c8926f 0x1d243c68787127e))) (q (q (w 0x1b4242bc85717b6 0x1ee43c287b30dba 0x2516089893a8dbb 0x1782493c0c9124d) (w 0x249a4a3c43f0232 0x22ba493c16901ea 0x4c3658183092a 0x1c143b887910e96)) (q (w 0x2442382c1ef0f36 0x1be4488c9150682 0xfb41668029001a 0x1c1407683dd0aa6) (w 0x94416f85530aa2 0x249c11980b3049a 0x324086816901ea 0xb8c16281868e0b)))) (q (q (q (w 0x2b14456820905ba 0x25362f987b6924f 0x14bc22d899d0f85 0x20d430f894d0802) (w 0x276c2a685a50f9e 0x3240b480f5124e 0x249e0cc870508e6 0x3d44a8c1ef115d)) (q (w 0x24fc1c387ba9317 0x25340f8845f0a5e 0x16943e788350c3e 0x20d42f9494d8a9a) (w 0x15344a685a50802 0x262c02886dd8dba 0x1c14064816901ea 0x90c138892708e6))) (q (q (w 0x117c1c385f0924f 0xcd4215494d927e 0xbfc1f1812906ee 0x2cc26d848f001a) (w 0x187c1998809086a 0x16a43e785c90c1e 0x99c56280ed02ae 0x5a407a82cd0052)) (q (w 0x11cc234826d0192 0x82407a839d0452 0xcce136889905ba 0x60c0b480f50db9) (w 0xb7c1218333115e 0x1c14493826d1132 0x11cc07a81ef0192 0x1e241c486968667))))))) (q (q (q (q (q (q (w 0x1b7623d857288e7 0xb34014827716ca 0x52c026842e8e0b 0x5544048113086a) (w 0x7dc2e58853104e 0x93c16e839d0412 0x9cc1668029049a 0x1c1456282770332)) (q (w 0x13619980f502d2 0x134114824d05b9 0x1b5a026c33304e6 0x1c3c3d787c50026) (w 0x1eea1cec7570ef6 0xe1c49f48098a5e 0x602493c45b08be 0x7cc03d8895031e))) (q (q (w 0x253422d418183ee 0x8240c085cb104e 0x93416f82dd0306 0x7bc45782730466) (w 0x221e03d88868303 0x22be07a804d12a1 0x60420080510739 0x9cc13b82330332)) (q (w 0x5a41998705009a 0x1ef2026c8af01ea 0x1f1434c87b711a6 0xe1c25e41818eae) (w 0x1dfc25ec07b0667 0x24045c247058f2a 0x24040f78b84915f 0xb34014804d129b)))) (q (q (q (w 0x73e0e7878a809b 0x9c2404c8090f79 0x14bc3de49518476 0x26363f58a6c9317) (w 0x268621f8b5708b5 0x253616680291299 0x11ec403827f04ed 0x15c4c0427f9766)) (q (w 0xeac24083d9085a 0x116c21a80ed0192 0x1f942a687cf0c3e 0x9fc06487050862) (w 0xf6616680290ae6 0x134a240c3ab114d 0x273c20a43d987b2 0xf9c1f5832308fe))) (q (q (w 0x5a407a83d889a7 0x201e0268329021a 0x229e1f38b9b07d5 0x17fc3078337002d) (w 0x14ec2fa85a90b56 0x203c13b49a382ae 0x1ec1c389a30192 0x1dec3d787b70336)) (q (w 0x96c13f87d7075e 0x24041f6857309fa 0x5a407a82cd0052 0x201c20083ff07f6) (w 0x201e194804d021a 0x1be454e89110261 0x32438d840907ba 0xe1c0e7480f81d6))))) (q (q (q (q (w 0x187c22f880f1012 0xa43f2854d0f9e 0x1c140648431059a 0xca4026810d02d2) (w 0x1752086c0c9100e 0x434139843184a2 0xb34014804d1202 0x13cc0aa410d8652)) (q (w 0xcdc42985fb02ae 0x824402882d0b96 0x1edc03d838705ba 0x1dec38787af03ce) (w 0x1f5c33b819b058e 0x24040b480f5160e 0x10041ff83fb03de 0x1341668029021a))) (q (q (w 0x177a026c94d0652 0x19cc35d410d9696 0x23c450382090536 0xa444f86f10972) (w 0xe1c37b86e1059a 0x22d402686e70de2 0xe1c22f819b8c46 0x13437383290de2)) (q (w 0x227a19bc0f51196 0xe1c14d8ac51146 0x2c2a279c6e70de2 0x155c24a86f10336) (w 0xcdc1f684010dea 0x13ca0cdc04d0dce 0x66c21f86bb00a2 0x1bd42ab84950dee)))) (q (q (q (w 0xa419b83ed0802 0x19f20cdc04d059a 0x66c15d817900a2 0x15ca0bcc04d01ea) (w 0x14a45b8419b84fe 0x1ba438d8409058e 0x5e40cd86f30a6a 0x134166802901ea)) (q (w 0x217420c857282f3 0x134166802902f2 0x9fe48986f08337 0x5e437a819b09ed) (w 0xa94516404d809a 0x5e62ad88ed0a2e 0x2242026c94d0099 0x60c34e823f087e))) (q (q (w 0xb1434e419b85be 0x234c33c819b128e 0x1a9435c86b10d66 0x1e219bc04d0337) (w 0x1b4c34a82af00da 0x1efc3a987b315aa 0x1b44aa89068833 0x1d4436886930232)) (q (w 0x1a144a3867a89e7 0x241a27bc4b914a6 0x1a6c0e2806d10d6 0x106427984f70eb2) (w 0xb7416f8209030a 0x43445d44199252 0x1ecc50e8ad50da6 0x27a086c7bf0ea6)))))) (q (q (q (q (q (w 0x8cc31482730fd6 0x1b4421f801308b6 0x1dd438487a9143a 0x154204fc7510f72) (w 0x13ce28f88990dba 0x6743428ab30cf5 0x1e20cec4f7042e 0x1a6c08c806d042e)) (q (w 0x1e60ce87590db2 0x240419b84f30831 0x67616680290cc6 0xcde01683e11209) (w 0x56c279c4f305bd 0x6761668029033a 0x240402686630335 0x170a0cdc2cd0052))) (q (q (w 0x17cc29880c90902 0x18a43f585890a9a 0x198c0868a1d124e 0x6740cd809f0ae6) (w 0x66e16680291202 0x212a240ca1d0b15 0x232c50e86d704c2 0x66e0ce819b02c6)) (q (w 0x67603081290289 0x1ef43db89470dad 0x153629786b689ef 0x251c33c80510d39) (w 0x1ae435986b111a6 0x32442b458b8d4a 0x2264126819904e6 0x1e40c282e30412)))) (q (q (q (w 0x1064152809f021a 0x90c194858b143a 0x10342e74079809a 0x12e415282091236) (w 0xb7c17186d30da2 0x1e40ad816309a2 0x90c194858b143a 0x1b5204fc04d0336)) (q (w 0x1e40b186d70a5e 0xca42c5809f143a 0x1e60cd804d0486 0x27e117825505b9) (w 0x4360c2825505bd 0x3a45ba824f0215 0x1e6c469874a8217 0x154c0f7809e8337))) (q (q (w 0x434194807907da 0xfb402685530b16 0x436121832900f2 0x1acc35888d30cf1) (w 0x1e5220cc6a50d72 0x66e3c9868d0336 0xfa418380370ffd 0x10640cd80e9138a)) (q (w 0xde1f6818107e6 0x13419482430b15 0x1f1427b87568303 0x1e6c4a3874a8337) (w 0xfcc3c987950d96 0x61450e810b0336 0xb3401480370302 0xca403c83ed009a))))) (q (q (q (q (w 0x7d201bc10d0486 0x287434f4079958a 0x2d22085c037009a 0x22a086ca1913da) (w 0x19f408686f10536 0x614279408b887e 0xabc05d86ef0116 0x22e37b86e10d76)) (q (w 0x162430c829710b9 0x198c37888ed0cea 0x1aec21f82af0116 0xa405d86ef0216) (w 0x1bdc026869f059a 0x2882045c0370dc2 0x14d437440bb881a 0x2e9437980bb0217))) (q (q (w 0xb34014808b0de6 0xde01b804d0d3e 0x7bc16e87e5045d 0x22e01b82c90652) (w 0x218c086c3ed09d5 0x13434f825f006e 0xd7a0c0c3290116 0xe1c0aa85a90456)) (q (w 0xf641f686ab00f6 0x46412f85310d5a 0x1a9434f808b0d3a 0x1adc01b83290d66) (w 0x154a0c0c04d0302 0x97c01b8529021a 0x134194808b0d3e 0x1340c086b50a9a)))) (q (q (q (w 0x22e10b8a48809b 0xca40f782c7029d 0xde4a68037009a 0x7d2026c15b15ed) (w 0x10fc5a7410d9022 0xcb401c414f969a 0x178a0c0c09b0142 0x7bc340419b88a6)) (q (w 0x90e26f8a668457 0x52069c25b01a5 0x138c40d41cd839a 0xa5e26d85dc84bf) (w 0x1f6a14dc0b316e5 0x15c40e0432989c6 0xcb623689e48383 0x2f821ecc46f0985))) (q (q (w 0x58c009416b82d6 0xc60ca80308027 0x4120cac1771291 0xe241b941058206) (w 0x155c29384128833 0x13ae2bd868c8987 0x1e7a279c4b90f3d 0xdc42c44f79202)) (q (w 0x15ee06889328a9b 0x162e378815d0da5 0x1e3a2e1c15d1265 0xc043cf45cf94aa) (w 0x2d605a8aee8603 0x12760d184e30939 0x1acc378857b0da5 0x1a3c0af86ea8bbb))))))))) (q (q (q (q (q (q (q (q (w 0x17743a9415f90d2 0x2cdc0d945dd8f2a 0x162c35945e38a9a 0x17ce0ae86cc8b17) (w 0x265a33bc06f0f11 0x1b4378468185fe 0xe761ce87a48d27 0x1b760d980370f49)) (q (w 0x6cc01b852f0f45 0x2404234849d0e0b 0x15cc27188ae8e13 0x1d461d584288e97) (w 0x178446c8435066a 0x1e7c15781190972 0x1ea6366874d0dd6 0x1ea23dcc2af0661))) (q (q (w 0x24043a581b3006e 0xdc3d085e30e12 0x6cc01b87a70366 0x240418045e3966e) (w 0x1d343d387a10f8e 0x6cc01b85e30306 0x2cdc2f18a8d0e96 0x1b72180cb370dba)) (q (w 0x40cf45e38e0a 0x6442d784650b7a 0x64633183008003 0x6ca180c22305b9) (w 0x189c5c746dd8a9a 0x414a4627848e 0x8340c186cd0232 0x17240fa82110f8e)))) (q (q (q (w 0x1cac2d285a9106a 0xeac26980c902ae 0x9843c086eb00f6 0x7142f184fd0ae6) (w 0x1e8427b874d0f3a 0x22bc0d980370a9a 0x274c0c8825b02b6 0x63318b370322)) (q (w 0x25420c8c2451741 0x5ec37142618346 0x286c0fc417b8352 0x209c5a044d383e6) (w 0x1536155875489ef 0x2e1a2f1c3870eb9 0x12dc2b641d183a2 0x1d7456e83328e0b))) (q (q (w 0x151c2f787f68667 0x85422f8a570c52 0x1c262c287f68a8f 0x8542a2854909de) (w 0x30c0bf81068a8b 0xcee19d86e28e97 0x24223d4c07b0f0d 0x3ac20247d783aa)) (q (w 0x5160bf8144880b 0xcec0bb816f0d75 0x1f6e225842c8677 0x29fa3f2c16f0de9) (w 0xaa414947ff84a2 0x1db421f86c4900f 0x2dc05c85149013 0x20461048958901f))))) (q (q (q (q (w 0xf12324c2450c91 0x10a21e2c00b025e 0x4bc217481b8682 0x85441d482d8682) (w 0xeb446b483b8fee 0x206e40d88f89097 0x215e54080550855 0x12a2434c2091771)) (q (w 0x34c168486b838a 0xbec1d488f881a7 0x1a6034809c85a3 0xd7a448c2b511d9) (w 0x29ac396489f9562 0x44c14848a38d06 0xa06140872e915f 0x1a6a469c06f0cf5))) (q (q (w 0x2f0437548d780de 0x1d92257c4af0d5e 0x2416377879f02de 0x1f4a303c60703ed) (w 0x26223e9cbd1019e 0x143a483c389104a 0x2f122a7c54f08ea 0x1bc2484c169019e)) (q (w 0x13cc3d0491195f6 0x244e000887489e7 0x1b322c6c58d0c65 0xcee19d87611792) (w 0x422319c2270409 0x1d9a48dc0c301c6 0x240c3c647fb8ff6 0x20be4178bce9207)))) (q (q (q (w 0xa7a493c38912ed 0x69403f49298482 0x1e1424d84a480ff 0x69424749478f1a) (w 0x1e9a0d2c4e30616 0x20bc476494989e6 0x25360678a6c905f 0x2462493c16d124d)) (q (w 0x8843ec495583aa 0x5dc3d0497780de 0x1f943d249978da6 0x268e52e87368fcb) (w 0x2e3a4d6c7eb0c81 0x1f024dfc53f00aa 0x1d024e1c5330a6e 0x271e4e1873f0a5e))) (q (q (w 0xcaa1cec39d0de9 0x80c0d9432b804a 0x2eec06986de8407 0x2736037815681a7) (w 0x13bc27681ed0659 0x276e2718b7693b3 0x1e2448489e58366 0x6143d18b1b0d6a)) (q (w 0x1ed24f6c25b0ba6 0x12440cc84a115e6 0x1f624fac1f509da 0x283610a87f70152) (w 0x82410a82e30ed1 0x288642182de9437 0x28be4e185d3081a 0x1e8c0b7804b0fb1)))))) (q (q (q (q (q (w 0xfa40648b1b00f6 0x10343c4855708f2 0x1c9c50d85710ba6 0x96c26d87bb09c6) (w 0x286e51787691386 0x28be4e1881d0ba5 0x1ec10a804b1419 0x6141b48696941b)) (q (w 0x16a445a8a0d0ed2 0x11e41f480c914da 0x56c58d8a2f0922 0x138c3dd87271436) (w 0x1e2412d857109b6 0xda64e185d3081a 0x13bc134898d0ca9 0x1a5c5bc82170b9a))) (q (q (w 0x1e8a23cc78900f6 0x2ddc2e9498d870e 0x4e40a9436986d2 0x98c2f787eb05aa) (w 0x13bc52389b30caa 0x2a416b4139870e 0x1a041ba40a98fb2 0x286e03081468d03)) (q (w 0x149c1ff894b0f85 0xbf422e87e112ce 0x2f441b183790df2 0x187c14b89b509f6) (w 0x1254104820f0bce 0x1f6434b87cf09b6 0x1ec0b58a6d0f76 0x1c343bc87ad141a)))) (q (q (q (w 0x33c3c485d31386 0xda435a816704fa 0x1be450c45278f46 0x89c4da84fb06c6) (w 0x138c2e989c3092a 0x96c58d85270366 0x4d40a586d49297 0x2f4407e82a5017e)) (q (w 0x44c31485ef0b36 0x1f2c49d845f06ca 0x174c4e183ed0df2 0x1ad40b3827d019e) (w 0xffc5cb40bf86d2 0xffc2fd413587f6 0x2ac463436587f6 0x204c07e807300ee))) (q (q (w 0x117c31487eb0b36 0x4d4517c0cf1276 0x1de43d6821b043e 0x1ad40b3827d0e1a) (w 0x1e243d1838706d2 0x254c3f04a45868e 0x17b42488a49904e 0x270c52282d71366)) (q (w 0xda435a816704fa 0x29163c487a3070e 0xe1c0b388ff1365 0x292c38681349497) (w 0x1e8c2e98a450df2 0x1e241b486b504fa 0x4d63d687791386 0x22d400b834d1279))))) (q (q (q (q (w 0xe1c30f8623110a 0xd4c3058016869b 0x124c1a68b0b0696 0x282c1c386010c6e) (w 0x1c3429c8167043e 0x1eec2e986f91496 0xda435a827d0f46 0x1eb44e185330f12)) (q (w 0x1e8c52283ff026a 0x28bc3dd83690d6a 0x1be4525821b043e 0x252c3dd8387148a) (w 0x270c38687790f5a 0x59c13e87890ba6 0x2c6c3d183690d6a 0x2fc50c401784b6))) (q (q (w 0x1eec104849509f6 0x11cc03789770fb2 0x6cc27180170d2e 0x9f40b387a30a4e) (w 0x2c6c06787891386 0x5e1b486b504b6 0xe2405fcbe508bd 0x187c3d189c30f12)) (q (w 0x1bc0b281570f9e 0xda435a80cf0f12 0xbf437c8714826b 0x8a44e48297072e) (w 0x136c24a81350d2e 0x27b209ac5d31386 0xb8a10fc183133a 0x1ec1a6c1b315c2)))) (q (q (q (w 0x28844e145278ed2 0x87c3d146018ed2 0x4d43dd87c30c02 0x96c58d80170ed2) (w 0x3c182421f8d2e 0x2a0c2da80ef0bfa 0xbfc19a83ff07d2 0x187c1ba837308be)) (q (w 0x29b42d487cf0c1e 0x114c59b872700f6 0x10d421e8439070e 0x60c4f687a30daa) (w 0x174c3bc87ad02b6 0x1ad406787890a72 0x1da409a87bb06d2 0x10f612d8b1b002e))) (q (q (w 0x124c49e84a10989 0x2f6c3958211041a 0x17f4182801d069a 0x17e42da86350c8a) (w 0x117c1a583fb07fe 0x187c1ba83731616 0x16a43e788b50c1e 0x149c3d1881302d2)) (q (w 0x87c2ac843d131a 0x14e429987790f5a 0xda435a80cf0f12 0x5c3b481350f76) (w 0x7634b825b1636 0x18a43f58a6d13c9 0x1e8c0b4838708be 0x1e242e9801d07da))))))) (q (q (q (q (q (q (w 0x1eec1b486b5019e 0x2c6c00b8769026a 0x276c2e9401d84b6 0x11e44fa8bda843f) (w 0xbfc10f8727042e 0x1724307837506e6 0x5940ab85a9116a 0x74042806f0716)) (q (w 0x5c3b481350f76 0x96c58d80cf0f12 0x60200bc3690d6a 0x6ca00ec2090092) (w 0x21610480498652 0x12610482170091 0x21616a8bcf0109 0xb5416b81ed1641))) (q (q (w 0x17242f384e903ee 0x8542d487cf116a 0x5962568552826b 0x60608c854b02e5) (w 0x221410fc68102ad 0x1ec3c4434d8f9e 0xdc10a876886d3 0x10f63d180170e7e)) (q (w 0x266a23cc0ed0fe1 0x23c22e83530372 0x164430f84ed09de 0x55c2d487cf116a) (w 0x12433b839502da 0x1e8c3bc87ad0d2e 0x5c39f8a190f76 0x14940ea84688093)))) (q (q (q (w 0x2a9c13880e51302 0x6cc27181a3168a 0x5c39f878900f6 0x1da450e86d48373) (w 0x12863d1816f02c6 0xb7c01b889b0365 0x28a43e14527830a 0x82411d871b0eaa)) (q (w 0x1da40d1832904e2 0x5c39f87a30a4e 0xc1c689d88a97 0x10f44568135035a) (w 0x179c042854b0e4e 0x55c2d487cf116a 0x28643dd870d0f5a 0x1e8c29387690942))) (q (q (w 0x6e209ac0170e7e 0xfb4024813500d6 0xfd41f885310de6 0xf3c1e987a307de) (w 0x13b2024c26f126a 0x187c325845d06a6 0x2b406f4135871a 0x55c0fb81550032)) (q (w 0x1f3c3ef836901bf 0x186c2cb82f5026a 0x1eb407a84030c2e 0x1da40b780490ef2) (w 0x1bcc00b873f006e 0x1bca0d6c53d0f46 0x23fc27441b986d2 0x17e4141819703da))))) (q (q (q (q (w 0x192c09a87f7179e 0x1c343bc87ad0bce 0x5c39f80370ed2 0xe3445b41358f46) (w 0x18c42d585eb17aa 0x3dc022857505ae 0x5540fa80cb019a 0x1f7c0dc815703ee)) (q (w 0x6b435a81350f9e 0x1c343bc87ad0a7a 0xdc3b4816f07da 0x1e8c37980170e7e) (w 0x4d61c3878881ef 0x5bc07b87c10a8a 0x5c39f80370ed2 0x21a07bc7a30de6))) (q (q (w 0xddc06f834d0692 0x221417f878900f6 0x179c1f487cf0fbe 0x1ad416b80e90042) (w 0x1eb43e084010a92 0x1243cb83ed0ef2 0xdc3b4816f03de 0x1e8c37980170e7e)) (q (w 0x37e03d8374810f 0x3dc3dd8be5010d 0x6cc0d18164810f 0x1cfc3b487a3006e) (w 0xc742a840f7802e 0x226c16f825102b6 0xca4138820915c2 0x1e8c01b81b30346)))) (q (q (q (w 0xfb400b873f0ed2 0x114c00040f781ee 0x99c00b873f0ed2 0x89419440f781ee) (w 0xdc0d980f70f76 0x1e8c00b873f0ed2 0x6b6229860881ef 0x187c04780f908bd)) (q (w 0x1f3c11089770b22 0x1a5c23987890b52 0x1e8c035807d02ae 0x10d447640f981ee) (w 0x9be4478a788373 0xbd600b83290e7d 0x10d4337856d0f85 0x9443aa8a47070e))) (q (q (w 0x8ec3dd84ab1132 0x123c248849508d2 0x2604016832b113a 0x1cfc27181a304e2) (w 0x5bc17a8209002e 0x1e243d180f70de6 0x11cc3e78a7c8477 0x2d14035807d02ae)) (q (w 0x68c292846903aa 0x1cfc3cb804909c6 0x3dc379816f002e 0x227217ac0070f46) (w 0xc7624a8a1907c2 0x11a424783e102c9 0x1eec07c8b4503aa 0x5bc27181a3063a)))))) (q (q (q (q (q (w 0x1ad43d180f70de6 0x32411d82f501d2 0x117a07cc0170e7e 0x3e4553423b88e6) (w 0xf9a07cc0170e7e 0x32c2c042f588a6 0x1ad414387d8863b 0x32407486f302f6)) (q (w 0x3dc16687a3154e 0x2d1403587c104ce 0x68c27181ff0412 0x7fe00b873f01f2) (w 0x3a4379817b0fb1 0x1e8c00b873f0192 0x1cfa1a4c0f7059a 0x1bca1a9c017154e))) (q (q (w 0x89c34b438d82de 0x1f6424e878900de 0x5ec2348209050e 0x7544ac86f30d6a) (w 0xd4c064891901d2 0x1f0427181a303fe 0x5c39f80f904ce 0x3e607b82cd0f46)) (q (w 0x1b40ffc3bb02ad 0xeee2568b4886a7 0x1bcc07c83690e4d 0x1c00580f08807) (w 0x3dc1c687a28943 0x1e245e1845e8957 0x1c9c3d184fb06f2 0x1bcc25580c901f2)))) (q (q (q (w 0xdac1b3814c895b 0xdae20982fd0206 0x12340cc8bdb0f11 0x17144c3836b0646) (w 0x14ac12b8a310daa 0x2d2450c87c304aa 0x125425682091332 0x1c9c07b87a309b6)) (q (w 0x99c25580c901f2 0x95e37987970092 0x1bcc02484bd0f11 0x3e439380c90956) (w 0x6ac0f9436b8f46 0x95c1b587ba83e7 0xfec04342578f2e 0x3e439387a307fe))) (q (q (w 0x12b61fd84b486d7 0x11741a5840107fe 0x12b225ac37308be 0x29d41a444ad8802) (w 0x3dc38685f5050e 0x1ad420180f90e4e 0x95c1e7873f01d2 0x28621a4c7ad002e)) (q (w 0x1f0422987db07ba 0x1b5407e8129050e 0x2fa421c83bf0f86 0x12b422d83490bf2) (w 0xe1c1c0837b0f76 0x1de43d68789096a 0x24641e780f70f46 0x1cfc12b80e90d6a))))) (q (q (q (q (w 0x183c2d38599002e 0x55c3e7861f0b52 0x1bcc25580c90806 0x1ad41b5823a84af) (w 0x1e8c00b873f01d2 0x1f3c30f80f70426 0x95c34b806d02ae 0x12ac06480f90e4e)) (q (w 0x12411d43498de6 0x187c3d183490f2e 0x12ac03681570f9e 0x32437982570d2e) (w 0x78a036c0f90e4e 0x2b402280190356 0x55c0aa81f703ea 0xda40d5c7eb1092))) (q (q (w 0x1de43d682d705aa 0x3e439380f70e1a 0x1e8c22f86290bde 0x11c2ba8a7083c7) (w 0xdcc0aa80ad0036 0x1e2403d8a6d01be 0x187c3f5888503c6 0x1de43d6845f0c52)) (q (w 0x1c9c07b87a30e1a 0x67c0fc41e381f2 0x212403d857f008a 0x16ec3f58a6d015a) (w 0xa3415087548477 0x8ec00c81f90376 0xb4c1528a7514e2 0x5c38687790f5a)))) (q (q (q (w 0x44c07b820f00f6 0x1c9c3f58a6d1092 0x150211dc78901f2 0xa5c11a425797da) (w 0x136c12b87c309f2 0x3dc3d187790f5a 0xa2406682b0846b 0x17e42eb83b5046a)) (q (w 0x1eb453a85830b5e 0x5c39f870d0ef2 0x82c107820900da 0xb3c05680f90e4e) (w 0x136c491423581ee 0x29b411a823a851b 0x11cc1bc88490fd6 0xe0407c872700f6))) (q (q (w 0x1e8c0f1878906f6 0xed42fc8a74846b 0x13e414b84cf05fa 0x136c1e387c30477) (w 0x1eb411a862908b6 0x1c9c07b870d0ef2 0xe04239837901f2 0x1e8c0f1878906f6)) (q (w 0x1eb411d42358412 0x1c9c07b870d0ef2 0x8ee26d820901f2 0x8ec3e1858317d9) (w 0x1e8c38687790f5a 0x3e4393820b041e 0x209c11dc45b01ee 0x11cc1bc82350bda)))))))) (q (q (q (q (q (q (w 0x78c3c4837b0702 0x187c11d42358f46 0xde411a81550f9e 0x3e4393807b08e6) (w 0x78c3c4837b0702 0x64c59642358f46 0x160c3178bdd056e 0x6ac32085590f46)) (q (w 0x1c9c07b82d705aa 0x1eb43bc870d01f2 0x1ad458087c08477 0xa1607b8283050a) (w 0x8ec1538b930ea9 0x1cfc16b82d5050a 0x1ec03680f7002e 0x48a11dc0f90e4e))) (q (q (w 0x142c0859d17ba 0x20140568019008a 0x29b40aa81f703ea 0x8ec2f387cf0fbe) (w 0x1eb426484cf0f6a 0x1ec3d1870d0ef2 0x1625b80f90e4e 0x2b400c80450b01)) (q (w 0x29b40aa81f703ea 0x6603d87cf0fbe 0xa0c35a80210cc5 0xb5c16a80458cce) (w 0x1f0c5f680190bce 0x1c343bc87ad000a 0xe0407c872701ee 0x8d43d181e30f12)))) (q (q (q (w 0x1c343d68044800b 0x3dc16b82d501f2 0xa942b587c317da 0x1e8c3bc87ad05aa) (w 0x1f0a022c43501ee 0x179c00c8bed1372 0x1eb421a8005008a 0x3e4393870d0ef2)) (q (w 0x1e8c0f187890702 0x6ac16b4005846a 0x116c41c86290bde 0x1e2403d8235000a) (w 0x1e8c38687790f5a 0x1bcc07c872701ee 0xff41fc8086800b 0x1c9c3d18a190f82))) (q (q (w 0x95a022c3ed01f2 0x1eb42c18b930a9a 0x5c39f870d0ef2 0x21e03680f70f46) (w 0x1f0c27c84cf1181 0x82c10784db010e 0xfa418383e707fa 0x1e5c1f6806d0042)) (q (w 0x1f0420086b50092 0x3e439387a3051a 0x14022820901ee 0xb540d58612808b) (w 0xbfc2f380df05ae 0x1ad401083e9069a 0x1c343bc87ad06d6 0x1e5c1f6806d01ee))))) (q (q (q (q (w 0x3e4393807b0092 0xe941f340878de6 0x1e5c1f6845300da 0x84c34b85c50092) (w 0x143c48379010e 0x11407b80f90e4e 0x71451484c4800b 0x1262a28546808b)) (q (w 0x12e43e184c30acd 0x1c9c21e828b0086 0x1d5432e84b701f2 0xf3c14480f5008a) (w 0x170429d86470bae 0x160c2d7830f05e2 0x7b45fb89d90afa 0xb5427681b7054a))) (q (q (w 0x17bc42488b505ae 0x117c24886290c46 0x1cfc38687ad14ae 0x1b407b87a3002e) (w 0x1c9c00287bb087a 0xcb200bc7c101f2 0x7cc5fb4043836e 0x1e8c09a8016808b)) (q (w 0x151a00bc0050f76 0x3dc3d18017026a 0x3e439380050f76 0x1e8c1c38086802f) (w 0x1c9c00287bb087a 0x163c4801701f2 0x17bc16b81ab05a9 0x3f40558152802f)))) (q (q (q (w 0xe34002406d8196 0x532002c7a301ee 0x7842c14087812a 0x3de03d86608157) (w 0x1c1207cc38712f1 0x22d416a8957054a 0x117c31486230bde 0x2f3a091c387042a)) (q (w 0x85c3e64135856a 0x91405882a28357 0x3c20f0c24504e6 0x4b405a41e38656) (w 0x6e615281b8816b 0x1d820f9c1a3091d 0xf6c00a40298052 0x77402c83c4846b))) (q (q (w 0x91653082808477 0x95e26784c911f1 0x19820edc23b03b5 0x10a454e83350226) (w 0x5ec0b387608477 0xa160b387d28503 0x121a144c2151365 0x13b2158c9650642)) (q (w 0x93428942cf8442 0x3444e642f184aa 0x58c3c7432b8d3a 0x1340e686e90d96) (w 0x30143c7404d97ce 0x422026c04d0d1a 0x2940518143004a 0x14e439d40a38066)))))) (q (q (q (w 0x12c05441098f26 0x1343bf804b80f6 0x2a62054c6e90e6a 0x2aa20a1c79308ce) (w 0x15dc50781130a12 0x2ecc2ab855102a6 0x1fac16b82d504c6 0x291c31484910bde)) (q (w 0x200c026877f1616 0x174c05481b309c6 0x7363c786e90e6a 0xd2616a82a51251) (w 0xd360268c1508b5 0xb5c1a48263134d 0xd3431485ef0fd6 0x13401781cd0f2a))) (q (q (w 0x1ba439a85d31006 0x2ecc46d41cd8f1e 0x125459b83490256 0x74c5d984d48693) (w 0x1ac3468b89044e 0x13401781551312 0x1ba427187350ba6 0x24a21a6c803092a)) (q (w 0x44c11a88db057e 0xd242f387cf069a 0x1dfc21a82cd009a 0x2cdc401878f039a) (w 0x174c01780a90366 0xa98e6a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354341593271),(1,36271648783038509220282407),(2,1982578),(9,2535548817783202240660741470543901),(10,117660630597718),(11,71946493676246668789299004826024402958),(12,8377647825138995449960361045000223),(14,396187664055295053276566831153),(15,70427603630808318149271692),(16,14966702233),(19,71939720181063231424749703),(20,1004408282301333551),(23,117660227911766),(24,13578425000094364835885),(27,106115153797167),(30,2028404386283632045547957453545478),(33,4427691495237410455586),(34,6125535305539846938154099674529826),(36,36574175444396339576037408),(37,23878683261842879380979743),(38,14362001441),(40,12953297041),(45,1139544312495554748),(46,9187577560622870315190),(52,515044717463179285298995609736),(54,708186330525489717430808944659),(58,9298122867041077305433),(60,1360166255524700202),(63,1071953480082661511),(64,8781442908838572515472),(66,11806740428032691372064),(67,544756790596415182150296567953),(69,34155991763778151293124625),(75,136351656935452),(79,1103513863054540944),(81,4381515510643743258064598974210183),(84,8892294513909591187504),(85,15089887039198071160866),(87,9298275991627162722397),(90,8634076128427818246282),(93,1121518367435841689),(95,12987629356696400953376),(99,7859033637662647066764),(105,117659959230487),(106,2170465435548038744536191313526790),(108,1139547611231649980),(109,8296213655892576140887563882840074),(111,12322785372643577421855),(123,23879015370789649801011226),(124,34155733468823776454246414),(128,14508844000472858901004305),(130,616559730283776518244101374091),(132,128657223237738),(133,14362239006),(134,14508844018487257410519054),(145,42041784819369028507202486142413168672),(147,842273747042017419),(154,96718677764131256539545629),(155,12953542832),(156,18777455051244962783115981449398050845),(159,9298280541963954225328),(161,9187573041077102133334),(162,56825306493165181198278796),(167,9297861653862831333457),(172,195612359634028520365793452054),(175,10470162465),(178,136903694672038),(181,2398328957001978265617),(185,11806208973588706598929),(188,7708226848519302078217482333413468),(189,105563317608481),(190,66800826302568819349110920),(192,160950038533970314825782403086),(197,12953542839),(200,118210050842771),(201,23757471843),(202,4612122915974116999197),(203,1819509227992186914),(205,133605160050823),(206,6936696433976766767243),(207,1324087979945549830),(210,124259243778183),(212,864774697848676383),(213,11142342353119804121105),(214,16174997679),(217,1425454),(220,14020520895449146466411),(222,136355548889143),(224,1004403334030155942),(225,1139547611231387805),(227,264949393987743655112111964166),(228,1360184397399375886),(229,1121518367435989142),(230,7896026169263176294448),(231,16644980814),(232,102816284008587),(237,8929278096048381083819),(239,10551803340134145040398),(240,102816619511955),(241,589324142983486947894005784722),(243,9150639005139001606187),(245,1058473470210654343),(248,106394622792095407274688544),(249,1071980969417171119),(254,100067437764751),(255,14508844018487257410486286),(256,1121515068900958361),(257,1071953479747092526),(271,55501070142877549440903508809371344910),(277,1080969473349263407),(283,9187573052623786786902),(284,36272091640008663909163026),(285,42041338606387068421567555897875750926),(289,133606435012778),(290,1116998272919207993),(297,136355549462640),(299,9335137999114257268946),(300,136903627563161),(303,127558516924591),(304,12550856879),(307,16644980950),(309,2914887322415409610766),(311,10588940058398791647246),(317,1139547611298865340),(319,131947905556510),(320,864774693553692697),(322,2398346975798534291481),(324,34155991687204313848209440),(326,136905372598448),(331,132504641470609),(333,103366643605651),(334,1053945679448522926),(342,1139547611298865345),(344,1071984269831356625),(347,307039355139028683867243692060),(349,85772108308513),(359,13577312604387119996945),(360,1094503367211450581),(364,15772074014),(368,133056477839526),(376,16309174461),(378,118761685926038),(384,106115489980561),(385,16617114724944771795730637837180223498),(386,1468220762355195910),(398,1012654900665982928595003195398),(402,133606300901577),(403,62871485144761566481203340),(404,12282364079),(405,5801155429879026014521381324292113),(406,4427691495236538007586),(408,11584825526706189361181),(409,3894502447669697258207946639400982),(411,14564253847),(413,12886179873),(414,1486246156249423882),(423,517249969260297448407461202620828797698114),(424,9335137991416534663313),(425,14508844018487257410486289),(426,12282282131),(431,133605160050886),(434,123314123386405014953541657),(439,16711753881),(462,76171477058537498595442720),(463,16107839632),(464,8855306453474639986841),(471,136353804386393),(473,73148129617964379319517330),(476,846779546229424262),(477,136905372393638),(480,18777373921608059924081185397051629602),(486,133606300901530),(492,33853944816841030470271010),(493,139104932823227),(507,963853889651286094),(514,968376736504135827),(515,119311441690777),(524,12322861933837510909966),(525,279807093454708262015361998880),(531,102266795909178),(536,1139542662825124019),(550,139103053611165),(555,10551974491763392094230),(556,136349643104280),(560,2535581007247682056356713288040480),(562,34458075451054093767082002),(565,26296350451642499535708185),(568,36272091640008665385730114),(572,118209782341767),(576,7121132342366221639711),(580,136355549724784),(585,1621361843598065704),(589,1080992561818869838),(590,1117024664151318703),(592,117657945956491),(599,10201727009),(600,9298240007917839073450),(606,279803768576604364068803043350),(611,1116958680366063631),(616,138548935098401),(617,11142698173774585741350),(629,136353804320784),(633,1080992561818869856),(634,626472924403076050965243756749),(635,15827815375332908326944),(645,111225787599529900205940815),(648,16309305533),(652,1675405039932162132),(658,1071980970490773638),(662,139104664256712),(671,1094478076094898330),(673,1022605575949762050458300932138),(679,9187577560621595115719),(695,8855491099955487432747),(698,14351864145614343323654),(699,138552827887740),(700,14499438098204019736582),(701,86441406101644783734988825),(702,1747451633954258978),(703,14942159955973048975366),(704,15089733908562725388294),(705,1842027226129039394),(706,3023169),(707,1292559484488826894),(708,3547451),(709,1080949682677350433),(710,2957581),(711,1418650926796947470),(713,16644751438),(714,3547409),(716,3449113),(717,3547417),(719,3416349),(720,2434136767347830231678982132613144),(721,3121439),(725,14315123807345938333762),(726,1950141653927059470),(728,14020646961053199835196),(729,12282150958),(730,14499591248083033849922),(731,20771479611373918284407259527203119136),(732,139104932995265),(733,3186983),(735,3350823),(737,10551803339584254976022),(740,3481903),(742,34155991687194967395319822),(743,16242098272),(744,12322825909438941618190),(745,16242098231),(746,1139544862251368641),(748,3383611),(749,102816619511965),(750,708174245916458613843268861984),(752,309519165923766777377276010522),(753,864753257372328000),(754,3579064710499651502097),(759,3547457),(760,9298239962829606887517),(761,702614320642777113),(763,136352327458880),(764,14942313105852063088706),(765,15052993570294320398402),(767,3318087),(769,3187019),(770,1418702609883955260),(771,91282681075957737871237134),(775,3481935),(776,3514703),(778,2892119),(780,11585037196439035723823),(782,11806208973589243494429),(786,3023201),(787,8966171565502290649262),(789,133605830877331),(793,8892402596457726746766),(796,3383659),(797,3416427),(798,1116958681439920143),(801,132506319511753),(804,70729060353993773749002378),(807,139104396075228),(808,1053958323832209555),(812,1837534626517499988),(813,34156139261156903793066016),(815,24181431311140196295327758),(816,23879015370781403396653070),(817,1974494),(818,76171219038350535755956428),(819,123617277192009961460531234),(820,1121529914053034197),(822,3416445),(823,309519165813032273038830600224),(824,6368958896100940945218756199923752),(825,106114684526737),(832,827011049595584393299989028878),(837,1135044011470209200),(841,1080925486374330383),(848,1139547611231625431),(863,136905506832571),(878,1117010368285565102),(892,136903762043084),(900,13614206068893428342816),(909,16980582616),(910,86322065784966),(911,1121529913650372809),(912,1121527164267323593),(913,819738705199775883),(914,8781442908838572474502),(916,1058466872805515403),(917,14206428078128464511811598),(933,5792966772361025167496),(936,1094496770007425226),(980,1080925486374445071),(988,11585118260681968443421),(995,783705507583754289),(996,12322934001327489499206),(997,14832836817),(999,3383583),(1000,55011437891655852034883615),(1002,1445681871819456526),(1003,1071985919098478731),(1004,19647110820264355939139598),(1006,132506923581645),(1007,3383599),(1008,12986944725439260139551),(1009,2892063),(1010,136347495440417),(1011,76473745650166570851860680),(1012,16980353224),(1013,3547423),(1014,1058448728514674830),(1015,16980517069),(1017,100617059246215),(1018,309519165923712734181814820878),(1019,11806425149669892284448),(1020,14965981262),(1021,8855301932278463569979),(1022,12282380311),(1023,16980345011),(1024,16644489303),(1025,16644751542),(1026,11142315338119512449038),(1027,11584848044703789326362),(1028,9298023790046486437952),(1029,1094477525801844870),(1030,109962371203209),(1031,133605830647955),(1032,1071952929722818609),(1033,10551974489564368805902),(1034,19647258443765338347929626),(1035,138555109589116),(1036,1139543212648243401),(1037,1053964373361049739),(1038,136904768675993),(1039,19647258394216945615552526),(1040,16980123824),(1041,1121530463808848073),(1042,1292586425543950368),(1043,3514721),(1044,2892097),(1045,29319661219454985995280398),(1046,999920077314154635),(1047,309519165923766780676683456544),(1048,990910129078771846),(1049,10537361542),(1050,3416379),(1051,2580767),(1052,29319845722916825407553568),(1053,34154552733070276633559054),(1054,138555109851260),(1055,132504104411281),(1056,16644489294),(1057,16711876797),(1058,117660630564928),(1059,14362787870),(1060,3547439),(1061,999920077985243283),(1062,1080970026058891408),(1063,100617260753046),(1064,1139532765609935048),(1065,3514655),(1066,136905573982361),(1067,323987697730849815110430316208361703784590),(1068,16644751456),(1069,136353804664890),(1070,16644751390),(1071,16643448862),(1072,16644489246),(1073,139104933011672),(1074,16712098008),(1075,1139516821147631770),(1076,1071952929722081323),(1077,13355924648406880313391),(1078,1121530462466654360),(1079,999917878961684627),(1080,136355683762240),(1081,136352328237120),(1082,16644489312),(1083,133055269830720),(1084,98416693690502),(1085,132504104698031),(1086,1139547611231699122),(1087,106389051186294267465375761),(1088,16712081587),(1089,19647258394225192422604814),(1090,3383631),(1091,279803768576604378913216659487),(1092,1589814654229069838),(1093,1135044010932404336),(1094,1139547611231748312),(1095,2744607),(1096,114852565058373786924490781),(1097,1121524414682103894),(1098,102258474082319),(1099,1135039063197065294),(1100,12685074598),(1101,12685074607),(1102,127556637876399),(1103,1094493471136973004),(1104,1134992872366907451),(1105,30908242657111673064529238687224348704),(1106,616566981956874076480680198176),(1107,74961592138866218084008086),(1108,7563885732483294199948),(1109,8781492448984833335435),(1111,1414215499172503602),(1112,114857251103395480815124540),(1113,1085498366644265136),(1114,3481969),(1116,16710967385),(1117,94905289007684416478355482),(1118,911196411325873973292039536657),(1119,37783211921949166198521888),(1120,118211661627592),(1121,139104530292919),(1122,16712106089),(1123,247607956756593337525648572422),(1124,11142315338119445266446),(1125,106113073422369),(1126,19647258394225192691040270),(1127,100616455241779),(1128,1116976274834137143),(1129,5756032712776511356943),(1130,1071985919098314891),(1131,9297807599670978142223),(1132,32644945066126123295170586),(1134,139102986403949),(1135,8375821726793006899350),(1136,100059182391311),(1137,1139544860908855483),(1138,12214599767),(1139,1657454966879428688),(1140,1117012018358452376),(1141,109412398870107956040917039),(1142,14020088508102268911676),(1143,133605092835482),(1144,13577366650333239574576),(1145,7084252354570109820987),(1146,999917328870465671),(1147,8191349782456284315798),(1148,1053964373361049804),(1149,7084387452663326171179),(1150,133603213631638),(1152,1925342),(1153,1134992873239355453),(1154,128655746220065),(1155,29319845682366284873023505),(1156,279803768724178321057532600345),(1157,1094496769738989718),(1158,999917328870744214),(1159,968374535333232778),(1160,1080992561818869790),(1161,136354341593184),(1162,122059885224090),(1163,86445058993886516537311264),(1164,118209782145162),(1165,65289927079803932852248712),(1166,11806479192865420607517),(1167,9298280541963685699792),(1168,13356005721448725102666),(1170,1121528813333381296),(1171,3579082724901046706193),(1172,133603280773274),(1173,16443203754),(1174,1292586425275514912),(1175,29319698112917294823981070),(1176,1441249191900184608),(1177,10551803340134145040406),(1179,23878019120503932116525078),(1180,102815746965565),(1181,29319698112917294823981078),(1182,13577312604388730871887),(1183,1134992874514653262),(1184,139101174235293),(1185,5903647236803349586055),(1186,46849454574777929994330134),(1187,109417084915129649931599914),(1188,1135039063197065312),(1190,86441110935733452277014553),(1191,34156139369260889183813712),(1192,12550856870),(1193,16712007769),(1194,8670938089180433309847),(1195,111225344855148633803726895),(1196,1071953480082833547),(1197,1139516821147566234),(1198,10551929453568162258970),(1199,136905506963639),(1200,1589832798117167152),(1201,12214526030),(1202,1071984269831356616),(1203,136905574195416),(1204,1139547611231781084),(1205,118209782268039),(1206,1139547611231781064),(1207,136905506832567),(1208,103366643826845),(1209,1508759207657734176),(1210,29319845686895725909377038),(1212,29319698112943135964528654),(1213,136905573965977),(1214,999914579554689163),(1215,139104530301141),(1216,98416425255046),(1217,1418702609883824188),(1218,15772401839),(1219,136905372827856),(1221,136355548913776),(1223,1121530462869053618),(1224,1139516821147066461),(1225,999917328870326407),(1226,29319845722916825340444701),(1227,1080949679992610849),(1228,16980582632),(1231,8191327264458147061898),(1232,309519165923789311319203905565),(1233,100059920646177),(1234,13577366650333239771216),(1236,999910181373714586),(1237,122060556288027),(1238,2973983),(1239,12282151047),(1240,16711876725),(1242,136905372827824),(1243,999917328870269063),(1244,16980476124),(1245,29319845722916825407553565),(1246,16617053865335653605904364094353457167),(1247,1094478076094898315),(1248,14020088509751939129436),(1250,999917878961954951),(1251,16644980918),(1252,8892402627796627103889),(1253,118761685827734),(1254,10551893412126692392977),(1255,1139544311555875029),(1256,1121524412534620214),(1257,16980123808),(1258,1288112508703596558),(1259,12886081569),(1261,1761455),(1262,62871706699349633019265160),(1263,999917328870596743),(1264,999917878961684615),(1265,118211661086854),(1267,16175161566),(1268,37783211944482009621430304),(1269,133606435135689),(1271,29319845686869884500394006),(1272,8929224051753341321418),(1273,777500098112332844916797833275),(1275,1135039612953690313),(1276,122060555894859),(1277,73148646162831639058219212),(1278,133603213631654),(1279,14832697501),(1280,76171182144862937690120394),(1281,702630267856855070),(1282,262473513171289620815049670666),(1283,37782916796570231252451357),(1284,1139544862318362829),(1285,15089945614032249954338),(1286,34155069282441135797829663),(1288,136903761952921),(1289,12282175623),(1290,10551785325185745502233),(1291,130307027779789),(1292,16712081624),(1293,66496823744058005491163275),(1294,12953297049),(1295,11806479192865622130720),(1297,10551929453568162258958),(1298,1094496770006950035),(1299,16712098024),(1301,999917328870719511),(1302,111230362982079015997546604),(1304,4612122915974116933661),(1305,121510599155912),(1306,8966117537701804040339),(1307,1121529913046376658),(1308,1121529913046393045),(1309,1094496768799236243),(1310,76171219038350535755956427),(1311,34156139369260888915304480),(1312,12987052816778589241376),(1313,13355924648406880313355),(1316,129666481677106131577085983),(1319,139104932823228),(1321,34156139337730741036646417),(1323,34155991763778153507848224),(1324,139100771770522),(1325,212523165492200682788326650029407069528578917757329434),(1327,1099011912359174291),(1330,122105197422657603369189401),(1332,14020088505352482938909),(1334,10551893420373096783894),(1335,123615100291544634567647238),(1336,14315123796898765725730),(1338,14905419607257471377442),(1339,12550750362),(1340,12322934001327489499150),(1341,133606435135701),(1344,71939720181062681064751242),(1345,122060556288147),(1346,131951059804241),(1347,133603280773290),(1348,100059182276633),(1350,12953321629),(1351,1080963972637270070),(1354,1094503916631670988),(1356,136905506963643),(1359,15975704609030874193934),(1360,133605092442262),(1361,133605831139506),(1362,16309305559),(1363,12282355862),(1365,8781668101465398689926),(1367,86441406191725022686732313),(1368,118211728736455),(1371,9335137985368885264541),(1372,999917878962102422),(1373,8892402619550558421168),(1376,1121528814340161702),(1377,1071985919098724522),(1378,9664061455),(1380,136123914217848281091900132054675910377478),(1381,1139547611030438076),(1382,864753256096997423),(1383,1914091971288039472),(1385,102265051004955),(1386,1080966175620202523),(1388,450644330439247676003790012448),(1389,12987070831177165439005),(1390,105557411618831),(1391,1058442130840731787),(1394,824256600088977543),(1395,8634098665670831399066),(1396,1094505567106941094),(1397,1094505567107219622),(1398,12550627462),(1399,1053964372689502346),(1400,12986944725439192760337),(1402,1139547611231781052),(1403,12953542816),(1404,76473561182700542774075563),(1407,67103352950441142543122578),(1410,23878683284360327426474001),(1412,1058467972987986059),(1413,12987016787981905813536),(1414,8781704123664945242278),(1415,65289410570967669760229521),(1416,139101174456496),(1418,1139532212565377168),(1419,914332989407846546),(1420,139104932954299),(1421,16241836062),(1423,1139544862318485692),(1425,16980582641),(1428,139104597278877),(1430,13355929156955920621615),(1431,118211594109078),(1432,133604823875718),(1433,139104933011691),(1435,1818799),(1437,100059182276625),(1440,12987016787981637378080),(1441,119311374590104),(1442,100617059385486),(1444,16712106225),(1446,1134986279256858705),(1447,702640713217220636),(1449,12685074582),(1450,12282093703),(1452,13356005721448725102634),(1453,16616891588724640494861850376637980693),(1454,1090001967412740294),(1455,1099011915781652647),(1456,16712007869),(1457,79172421288017),(1459,128658095661235),(1461,12282380463),(1462,16308953263),(1463,16644825270),(1467,1949911),(1469,819684821075894287),(1470,309519165923789313519502458912),(1472,1012654900665982928595003260938),(1473,999920077112828061),(1476,1085463728873414798),(1478,129758144315562),(1480,133603213631623),(1481,12550856854),(1482,102816619487367),(1484,118211594469526),(1486,1067475172243120282),(1487,1044953322795352199),(1488,118209782366355),(1491,7651278878),(1492,139100771729562),(1493,122608969900166),(1494,133605092581515),(1495,9298239962829606625341),(1497,139104933011688),(1498,1121528813534494894),(1499,1139516821147631786),(1502,8633913996085943459883),(1503,963872585039691799),(1506,279803768724178316658479456278),(1507,12322780866295170981919),(1509,139104530219195),(1510,6442835983),(1511,11806425149670160719904),(1514,1621361843598065703),(1515,16443203767),(1516,16443498592),(1517,23878056036510077672480790),(1518,123314123386407213708361757),(1522,16712081497),(1524,122408351372412926619615298),(1525,1585388571379499040),(1526,123315045737123898500644930),(1528,91284746309640615218200616),(1529,111234162421339913628229664),(1533,12987485162342346924063),(1534,129207851728951),(1536,1094496770007195795),(1539,212947450041573385342862573574),(1540,91281795357530870960750639),(1543,10551893420373096783898),(1545,136905507086552),(1548,16712098033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568945 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50a11aca490ca5 0x12dc4b4857711e2 0x1dfc1c3843509da 0x1cd42e9802f1006) (w 0x1b2c09589288287 0x124416a8139054a 0x50c32a82350bde 0x1dfc0548795070e)) (q (w 0x1343c786e9039a 0x1cd42e9802f1006 0x12e458c879a8153 0x289c2e94139896e) (w 0x1afa0a1c8030e6a 0xae459b8929084a 0x13460786e8839b 0x44c60482a0846b))) (q (q (w 0xae40e681b3046a 0x195442487eb0efe 0x1244449813909d2 0x1cd42e988030286) (w 0x2a6054875f005e 0x174c05482370f25 0xee2054c8030e6a 0x147c1208b6114be)) (q (w 0x824110868d00fe 0x7343af84e30152 0xbc40187350ba6 0x304c1e18aba8273) (w 0x26d449283630d7e 0x2564598414389c6 0x4e435f8a9908ee 0x1e54110868d00fe)))) (q (q (q (w 0x7343af8b370286 0xbc40187350ba6 0x4e627180a90412 0x9044498b610539) (w 0x85409b875e8287 0x6cc54c8bfd0286 0x174c05482090272 0xbe39a802f1006)) (q (w 0x2a64318a1110d9 0x8543fb807b0fa9 0xa7c21285148273 0x11720a1c2410a22) (w 0x264427641cd872a 0x159a0e6c395039a 0x144a11ac2c11256 0x148c5d488e3083e))) (q (q (w 0xfc42fd42378482 0x794463434987de 0xb5c03681b10022 0x10b2008c15701fe) (w 0x1872036c429162e 0x4416940ff82c2 0x81c03e82308023 0x5bc3d041b192b2)) (q (w 0xda60d189fc869b 0x1ee21b5c5350f29 0x4642c7438d906e 0x128c3ba43958f72) (w 0x255a1dac2e705d2 0xd644ee43b98b0a 0x4b43288aee877f 0xee45e743c58016))))) (q (q (q (q (w 0xf1e0bf8b0e8773 0xfe613e80cf0fb1 0x21a1fec96108b9 0xa0437540878132) (w 0x1e3a04cc17b0d5e 0xfd433c417b8a6a 0x100610a88f08503 0x2b02201c5350009)) (q (w 0x2ebc16a443d89b6 0x2b343c344738ece 0x29b44478bc6890f 0x2a145b187a08957) (w 0x12d622985ce895b 0x2daa14dc29b0019 0x143a261c56704a2 0xb1c2614417882e))) (q (q (w 0x13160728b148987 0x56c25b8a8507f9 0x274c41082230412 0x10d426182c710f6) (w 0x55a1fec2710ffe 0x2b7c0358a85104a 0x130c262800c8987 0x88c0ad83fd0de2)) (q (w 0x9dc06483551042 0x21ec12885d513a6 0x9c43ff8435058e 0x1f8c56d42c78346) (w 0x1b640ef86f687fb 0x13e413f44c38eb2 0x2162262c57106f2 0x2db425a44d588a6)))) (q (q (q (w 0x8fc234849c896b 0x68c5b5816515be 0xbec1b383b289f7 0x14c23484b309ae) (w 0x13c163849d03f6 0x40c006816509f6 0x2a9c25a87f301d2 0x15c4194822506aa)) (q (w 0x40e5b5823f0346 0xa543a488bd0d09 0x18a43118589116a 0x52c542811308be) (w 0xfb420982fb00ce 0x99c2a9886d0932 0xb40dd889d0922 0x62c07884a103c6))) (q (q (w 0x8241aa889b096a 0x93c1288233044a 0x40c0c38b6b047e 0xca4111815b154e) (w 0x19e22981a30ae2 0x19e033889b05bd 0x1a3c3e384af0201 0x2f645a488588203)) (q (w 0x19c22981b3006e 0x3de07b81b28207 0x4fa0a5c3190085 0xca439e89d11766) (w 0xca43a0413f89c6 0x86c10581b3027e 0x22cc209413f8412 0x136c5a48a190796)))))) (q (q (q (q (q (w 0xc4418a84e683c7 0xb1e1c6893283f7 0xc460d980370f01 0x60c4264319966e) (w 0xc421aac2c5151a 0x2262188c31900ce 0x15cc123825516be 0x26fc5c8829a8633)) (q (w 0x192218cc8fd0632 0x237a1c6c00b025a 0x229a1d9caa30756 0xea428944b388a6) (w 0x2dac01044b58a42 0x139e161897089af 0x1d4227dc4e10fad 0x137c575451188a6))) (q (q (w 0x14ae229884a8a4f 0x1fa29dc15d0af5 0x26fc14d407f89c6 0x2d600580b48537) (w 0x17720b3c16707f1 0x5b448343f98b16 0x15060c78a0482db 0x28a0b0c1610301)) (q (w 0x10340cd40a382fe 0x151603d81b28303 0x2bd2109c21306a5 0xb0417e856906ce) (w 0x55a2a3c51b0932 0x141c1f2426f84de 0x152e03d86ea8a93 0x422980670db9)))) (q (q (q (w 0x153646b86f68003 0x429482ad1331 0xe541aa86cc855b 0x1d3406486eb00f6) (w 0x9c44a882770466 0x6cc01b87a70622 0xb143664355855a 0x5760ad815d05be)) (q (w 0x1d3436684650f71 0xb8c09b88350306 0x83410885a509fa 0x2f6c0ab85cf0412) (w 0x1bac03d810102ba 0x2e8406480e10d5e 0x34053823d04e6 0x1e9c1aa8199034e))) (q (q (w 0x6cc01b87a10f3a 0x406156831104b6 0x4060808067166d 0xe1c09bc4b9140d) (w 0x123c4c2846882bb 0x138c11f8165066e 0x9c413b835500ce 0x27c2a840678002)) (q (w 0x2d8c03885cd0922 0x66400087c70d1e 0x6cc01b87a10622 0x77a04fc0670346) (w 0x56c375807b0b0e 0x3240ac86ea84e3 0x1b3413882df16a6 0xdc3a6809f00a2))))) (q (q (q (q (w 0x19c0cc81a30366 0xf7c42141598622 0x8cc13984a11202 0x77c2d288350f72) (w 0x1bac0ad818500f6 0x56410482dd05c6 0x1b343a687a70622 0x4080809f00a2)) (q (w 0x19c0d181b3006e 0x140c11c4101855a 0x23b42ae811b0882 0x19b445d861911d6) (w 0x46e15788350c76 0x46c2e3854b03f1 0x404279879f038a 0x1d3404f80510d9a))) (q (q (w 0x664000853d04b6 0xdc3d387a10622 0xab403381a30366 0x40c4f340378316) (w 0xcdc5ae4067806e 0x125426d8a191832 0x220401b800104e6 0x6000803700ce)) (q (w 0x153a01bc4db0d15 0x17cc35740678a3a 0x1f943b5409f8576 0x15ac47382dc8203) (w 0x1e0409c87a08207 0x8ac086411b8dd6 0x98c50f4139958a 0x62e155828482b3)))) (q (q (q (w 0x8ae37882210cf9 0x246a11cc0e30e95 0x1ea43784263880e 0x62e0c5876084e3) (w 0x1d6205ec0e30179 0xab645086c3056a 0x225a16ec5231651 0xc4627784e9070e)) (q (w 0x27c45c684cd0df1 0x10a421783c300aa 0x7645c640558686 0x15419f84cd03b3) (w 0x40174055888e 0x178c3b34015802a 0xe561c3875286ab 0x17628f895f00b9))) (q (q (w 0xf0e31485ef179d 0x2fb20d8c1d50361 0xf7e22d845f0702 0x1baa18bc31714b5) (w 0xaa43ae42bb8576 0x1ec10144658d92 0x212101c57100d6 0xe2c16744a18552)) (q (w 0xe2e10a84ec859f 0x140e20189510029 0xb4c22e831708b5 0x167c2f3861f05aa) (w 0xc5e15485a50f9e 0x54c2a5c0c9154d 0x153e36b87570232 0x1d044ae84530029))))))) (q (q (q (q (q (q (w 0x1b5c3ab81190a9e 0x153c31e81b28a9f 0x153e36b875703be 0xd8e4da83630519) (w 0x1bac3b081610e99 0x119c40745598d9a 0x15b641480848acf 0x2ba22bdc9830525)) (q (w 0xeac4db458589be 0x36c1a4458788a6 0x163e15c8a868b17 0xbf2054c51b0151) (w 0x1a522c8ca7b13d6 0xd3437845978d26 0x167610a8a56869b 0x2d022d7c5390d81))) (q (q (w 0x7da2e0c7f71052 0x171610b84ef17aa 0xbf419085490c85 0x1c7c26d84530cca) (w 0x19a44b3888d05fa 0x152624a83630df2 0x14e42e7cb77005d 0x1b22e9c4db04b6)) (q (w 0xf922ebc3ab08a6 0x114c37c82fd00ce 0x7ce27181f280cf 0x74e0e984e10961) (w 0x10b419a843512e9 0x2fac21444b18866 0x197c3e783350c3e 0x1776258811302aa)))) (q (q (q (w 0xd9226ec4dd0c65 0xc3444e431d863a 0x443b430d80fe 0x6c41dd88708bc7) (w 0x68c13b8b551302 0x45b68b6b09c6 0x243c13b43bb968a 0x68c1dd81d5047a)) (q (w 0x1c5c5b685e316d6 0xcdc0b2423d8002 0x8f423481f30346 0x9dc43880010e2e) (w 0x8f600087170346 0x411e8b6d0e2d 0x10bc0dc82a0847b 0x248425283350376))) (q (q (w 0x1a044e641b98972 0x1f7454a42a180de 0x1614002433788ce 0x111437c889e8777) (w 0x2a8c00244458892 0x192c30f81cc894b 0x16165bd8682839b 0x2be2263c4c70d31)) (q (w 0x2c44112858f0a46 0x40178403057a 0xf6c294886c8807 0x178e00088030b1f) (w 0x178c20180210ae5 0x100c15e83a08be7 0x8d21d0c5e31622 0x1364278829d0532))))) (q (q (q (q (w 0x2c442f983a1057a 0x1f7c0e642358806 0x2b140ff41ab8356 0x1e214cc68301ba) (w 0x1bc437581cd0fbe 0x1e64ad81bb0cfa 0x6cc00081ab0531 0x7fa0d5c95b0376)) (q (w 0x6ac39e859701ba 0x256c0dd81b30002 0x1a3c06e83528357 0x403c81ab0e6e) (w 0x256c0dd82090366 0x94458f81da80f3 0x256c4338079046e 0x56c0c28021046a))) (q (q (w 0x100c2f18b1105be 0x1e6000802f057a 0x11a20d5cbc70edd 0x424a8bb5144e) (w 0x76e28a8004839b 0x175211ac2bd0539 0x114c4f342378a46 0xa6014823c84a3)) (q (w 0xa762298299908a 0x8404c80211195 0xe86465809886a7 0xb8c11184810dbd) (w 0x13429c815b0002 0x13429c89a28807 0xd4c1d084030532 0xa661a98b6d08a6)))) (q (q (q (w 0x27321a9c22305c5 0x4da1d0c389104a 0x99414a440382c6 0x534127851284cb) (w 0xeac0c18065058a 0x2b6c22d86c9086a 0x1aac0b486e68903 0x13c6233805c89b3)) (q (w 0x1e3432988270901 0x136427882370622 0x1be411787870f02 0x21545a4849107da) (w 0xbc28f8a2710ca 0x7bc39988410a72 0x1bba117c2090002 0x1afc231889511d6))) (q (q (w 0x1bdc27883ab154a 0xc443258639108e 0x13c4248807b0002 0x1ec10486f1144e) (w 0x13c411b4481845e 0x218451384950902 0x8de117807b0002 0x1baa240c00110e9)) (q (w 0x8be117807b046e 0x14dc399807b1635 0x8be000822f000a 0x1211bc3ab0009) (w 0x904002423f847e 0xeae28f80048483 0x1226cc5230009 0x144c002450f8a1e)))))) (q (q (q (q (q (w 0x119e23380048a27 0x11a228ac80b0009 0x1424002446989fa 0x143628680048a13) (w 0x12283c5070009 0x1484002451b8a36 0xe9e1d380048a3f 0x121d4c3a90009)) (q (w 0x91c00243b18762 0x147628e8004848f 0x12125c24b0009 0x219400242498492) (w 0x148e27e88768a43 0x122cbc4fd10e1 0x25a400245e391de 0x17d64b780048be7))) (q (q (w 0x122fdc9cf0009 0x28e4002460192fe 0xd7e1af80048c13 0x12305c4fd13f5) (w 0x27cc00246178d42 0x187651a80048c37 0x12317ca3b0009 0x2a940024631944a)) (q (w 0x18f643e80048c6f 0x120cdc19b0009 0x2ecc002464595ea 0x192635f80048c8f) (w 0x12329cbad0009 0xf34002465d92da 0x197e5508004879b 0x12332cbcb0009)))) (q (q (q (w 0x3640024325864a 0x19a6431800481b3 0x120e1c1c30009 0x257c00246779186) (w 0x1a2e59980048d03 0x12121c2430009 0x13f413346939802 0x16e02d800484cf)) (q (w 0x120e7c4fd039d 0x18ac002469791fa 0x1a8640780048c57 0x1235ac4fd138d) (w 0x144400242d185a2 0x1afe44f80048a23 0x12170c4fd05c1 0xda400241438286))) (q (q (w 0x149e293800486d3 0x1236aca270009 0xbc4002453f8a7e 0xc6618c800485e3) (w 0x1236ccc190009 0x151c0024417882e 0xa6e14d80048a8f 0x1209fc13f0009)) (q (w 0x60400243b38766 0x12d625a80048303 0x140a36eca370009 0xb74002450389fa) (w 0x189e313800485bb 0x1202ac4fd00a9 0x175c002405d80ba 0x2a6054800489fb))))) (q (q (q (q (w 0x122b3c5670009 0x19c00245918b22 0x175e485800480cf 0x122a4c5490009) (w 0x2db400245878b0e 0xcde19b80048de7 0x12222c4450009 0x13c400242998532)) (q (w 0x13c63fd8752800b 0x22a2382c47b0aad 0x89401b470d82fe 0x8dc57740378b72) (w 0x15a4267852c8e2b 0x2b644e844cf8ad6 0x52c274452d8e66 0xe441e0414b89da))) (q (q (w 0x1b440b186ee8723 0x1c5e28b8a2c8783 0x22444e082a50e5e 0x240439d84b911da) (w 0x1d0c22989870e7a 0x22d437c83670f96 0x116c310866d0c46 0x1b0420686a302e2)) (q (w 0x111c39b83ed086a 0x321b3c6b50df2 0x1a0c455807f0a56 0x1d0c51882090442) (w 0x1b041f684e307b6 0x1c7e35a873706ce 0x1c9e15a843f1149 0x6b638f81ad0e79)))) (q (q (q (w 0xae457b8301030d 0x1ad420681ad0e5e 0x6b61b1873c830f 0x2702180c36707b5) (w 0x240439d84b90e2e 0x6cc09a872f08a6 0x15440dd892a86cf 0x1cbc104822f03ea)) (q (w 0x1cf44e8872706c6 0x212437c81870366 0xc043a18adb0c52 0x1034351873702e2) (w 0x1cba117c3ed0d82 0x8bc09a83670572 0x18842f788b50cda 0x10fc56d86290c46))) (q (q (w 0x1cdc0b883010e86 0x1b041f6840d0d46 0x4d635a81870366 0x61e35a84691769) (w 0x17b44138b410e65 0x5dc0c3873d179e 0x1cb436082a907da 0x61e39b81b3026a)) (q (w 0x6b2117c4cd1371 0x10d44dd8209042a 0x61c39b86b5045e 0x1b0415483ed0366) (w 0x276c3a181350e5a 0x6b637c86b4830f 0x86c476811d0a81 0x19b41478291042a)))))))) (q (q (q (q (q (q (q (w 0x1884280873d0b12 0x27a40d787270c52 0x65451886b515b6 0xfb439c8177087e) (w 0x4d439686c10552 0x47639b81ad030e 0x23720c3c2f711d1 0x18e42a18b2d054a)) (q (w 0x44c5ce856a835b 0x14141478295054a 0x18a430f8589035a 0x6cc5de87331682) (w 0x1cb41f687e9166e 0x26820d6c4530e76 0xfb40d68743055e 0x1cdc0b881350e5a))) (q (q (w 0x1ad420486f90d82 0x8945da41ad8e76 0x6b439e421b86c6 0x1ad437c84690436) (w 0x15208ec11d0e5e 0x1be409a89db08a6 0x1b7a02ac11d0d6a 0x27a42c485010f72)) (q (w 0xabc56d843f0c52 0xfb40b880550e86 0x1cdc09a872d0d82 0x1a8c20686b480ab) (w 0x14d4017405580aa 0xa7a02ac055023b 0x1540958149049e 0x1ad209ac055057e)))) (q (q (q (w 0x47409a89ff0812 0x112437c413580aa 0x4d402a8535002a 0xfd449641358d6a) (w 0x2a243514171955e 0x1b7c0b18736835b 0x268c4a0872e8437 0x86c360422582b6)) (q (w 0x1a0a112c2250437 0x2844401422f9676 0x93e0ad8111080e 0x93a147c9a30e5d) (w 0x56c04e8065018a 0xb8c397424f8436 0x25604a815b1346 0x21c147c2c5051d))) (q (q (w 0x86c0ad81110f96 0x93c04a809b018a 0x512043c21b02b6 0xb8a04ac21b058a) (w 0x268c39780950122 0x41c012800d0162 0x178a048c08702b6 0x13c0798147026a)) (q (w 0x244005806100a6 0x56c0888107004a 0x86c06280870436 0x246147821a810f) (w 0x21c01a89ff0435 0x26e062821a812b 0x2540a6809305b5 0x2444d1872f0136))))) (q (q (q (q (w 0x8bc10d815b010e 0x2461198512810f 0x6b2049c467082d 0x9140084087810e) (w 0x91450f40958e5e 0xa8204dc0870e5e 0x1572079c7cf110a 0x74a083c5e90cda)) (q (w 0x114c1f2411188ce 0x429b8224826b 0x85456785ea828b 0x164435f4147979e) (w 0x197a0d6c443088e 0x2ce25286a10166 0x264a0e9c46711f1 0x89611b821b88a6))) (q (q (w 0x89401688f50775 0x1cf2016c453046e 0x61c39989871682 0x24ec1bc81d3142e) (w 0x54c3e787370c3e 0x89406480e70dbe 0x18dc043819b07da 0x114c11b842d0226)) (q (w 0x23845408712830f 0xecc330847f00d6 0xf2c17e833f0e66 0x175c28982ff0646) (w 0x2c405b86df07d6 0x15c0c3800d0d26 0x144421683350226 0x18dc11b8453010e)))) (q (q (q (w 0xa4428b809080af 0x21c39682af13d2 0xc2c51540918e86 0x4bc00686df13de) (w 0x178c08980910c5e 0x27fc3f48a330d82 0xe1c21a823708a6 0x1cdc5a086290b12)) (q (w 0x21c1f6873300ae 0x2e7c25e8712830f 0x4bc00686df11ea 0x1c8c38a41d3810e) (w 0x11440d680b503a6 0x1ccc39b83c90266 0x324205832507da 0x15c0c382f711ee))) (q (q (w 0x1cea0d6c23708a6 0x178c19a89210b22 0x1b04225812b0e86 0x18e431b8463035a) (w 0x1ccc39b8b410c3e 0x15c17b808707da 0x119c39d41ad830e 0x1cf423187431242)) (q (w 0x1b042e186de83a7 0x1fac31b81d30896 0x2d0430f86390c52 0x21c1f687330e6e) (w 0x23dc064840b0d46 0x114c02b818705ee 0x1cf40d6872d046e 0x44c4f786de835b)))))) (q (q (q (q (q (w 0x3240d683350bc6 0xe1c0c382f711ee 0x8dc22980870e7a 0x1ccc02b8737086a) (w 0x111c04886c0830f 0x54c06488f70892 0x8dc22981130dbe 0x116c31485890fd6)) (q (w 0x10d41f680870e6e 0x26c3a1409180ae 0x1b04341844b1392 0x10d40438933124e) (w 0xcd437c84070dbe 0x197c2f189150192 0x114c3968091079a 0x1fac2f787cb046e))) (q (q (w 0x21c39b845b0c52 0x1ccc02b843507da 0x252048c18709b6 0x55c02086831392) (w 0x3243518153124e 0xf3432f86f9080e 0x1ce419a842106b6 0x17bc3e587310df6)) (q (w 0x116c314859b0fd6 0x10d41f680870e6e 0x136c36f873300ae 0x18cc3894095830e) (w 0x161c47a868311c2 0x44c006816d02aa 0x2542f1862f12fa 0x61c26d80910dbe)))) (q (q (q (w 0x1fac11b84530e66 0x21c39b845b0c52 0x24602b843507da 0xd3a04ac4670c6d) (w 0x117422d8b0b07f6 0x1b7a04dc61f0cd6 0x157c33a87eb1266 0x175c0648435010e)) (q (w 0x27fc36082af08a6 0xd7c18387e90e86 0x1b7a0c3c0570122 0x145c28982330026) (w 0x1bec39c872d030e 0x27fc36082370e62 0xc1c3f487430e6e 0x61e02b809106be))) (q (q (w 0x14c25582070e25 0x344be8653066a 0x120c0c380b50dbe 0x18dc11b8087012a) (w 0x3241af82ff0336 0x1ccc22980910bae 0x1b7c5e28736812b 0x136c271873d0e26)) (q (w 0x175c0648733012a 0x114c02b84350122 0x20644114057810e 0x246264865d0a36) (w 0x11a439e8bb50d69 0x1ad437c802e812b 0x6dc15b41878a6a 0x1fdc5e7859d03da))))) (q (q (q (q (w 0x18a42f7838712ae 0x6b65a08623116a 0xcfc2668b0903b1 0x44c49741d3889e) (w 0x21c4d486df11c2 0x2d041e1872e83b3 0x15ac39e82a50592 0x21c1ac835d130e)) (q (w 0x2ed439e41ed889e 0x11a40f681d9070e 0x1541f6873303a6 0x1c4c0c382f70e6e) (w 0x1ad408e84530e86 0x1cbc45a810283a7 0xe1c5a081ad0c46 0xa2c04386fb0e72))) (q (q (w 0x2adc39e87330e86 0x1cdc38982f705f6 0x74c16183ed0266 0x61c3a18055089e) (w 0x221430383748207 0x18a430f80711092 0xde41cb845f0d06 0x132c3998209130e)) (q (w 0x274404a84db06c6 0x1cdc04383ed0e7a 0x25635a8713030e 0x12340cc88e103ed) (w 0x1c4c1048a570922 0x18a4424838709be 0x1cba0d6c0871682 0xfb4248859d00a2)))) (q (q (q (w 0x19cc3974051810e 0x12340cc81f7042a 0x137c38981ad11c2 0x21c5a086291092) (w 0xbfc4708374835b 0x1541cf8051035a 0x22141c384e50e26 0x25439b8b410c3e)) (q (w 0x12320d6c3ed010e 0x74e193809d101a 0x12340fe880d0149 0x74c03580f905fe) (w 0x238410a801683a7 0x74c0c1872f0dbe 0x1bec39c806500a2 0x18a41c382f70e62))) (q (q (w 0x1461f680871682 0xfc02f858d0b89 0x23c20c831f0982 0x85c5298071011a) (w 0x6b402886830116 0x21242ca8885116a 0x2d04314861f0c46 0x4cc04383ed070e)) (q (w 0x61c1a3873700aa 0x103429e81030e26 0x25435a8535005e 0x19cc341403f89be) (w 0x100410482170e5e 0x188c39d88b511e2 0x1ccc1c38b41007e 0x15404383ed012a))))))) (q (q (q (q (q (q (w 0xfe08187130e6e 0x104a028c22706c5 0x61c17d82f713b6 0x103408e403f807e) (w 0x47201fc03f0d6a 0x12e42d8405588a6 0x19b431188b50a16 0x89c146405f8c42)) (q (w 0x2d340ba845c80e3 0x11a2045c7a70d36 0x236006852503aa 0x12b2047c2810d1d) (w 0x1db204ac379051a 0x2c2a081c2ad11e6 0x5fc50d4133886a 0x40c156874482eb))) (q (q (w 0x1d1409b876c8207 0x1b143b087650ece 0x117c30a83d68307 0x6b637c8afe830f) (w 0x74e29c84e30b9d 0x74a0eac0010e6e 0x14e401741d38002 0x40e986de83b3)) (q (w 0x7b65ca895083a7 0xb942e586110355 0x9dc39841ab85ce 0x7f60cc80c904d2) (w 0x1d6c0fe8939103d 0x9ac3b741fd92b6 0x1d1c0fb81fd0226 0x6ac0fa81bb100a)))) (q (q (q (w 0x1cc4297869683fb 0x13a406482690006 0x18e43f5864b02ae 0x1df425c89210c82) (w 0x20140fb874703fa 0xbb417482e70356 0x1dc20d5c2ef05d6 0x81e22981fd8a72)) (q (w 0x2f1c37242178cc6 0x9160b78772845f 0x93e4ff81250291 0x1b92134c22f0edd) (w 0x1dba122c75b048a 0x1ddc12286e5141a 0x91638c875b042e 0x8be17382e5045d))) (q (q (w 0x180422386170d7d 0x18ec25184b70aca 0xb9c28d822f0c1a 0x1dd2117c76f05d2) (w 0x183431d892109be 0x85c3bb82e905ce 0x85e17382e504d2 0x1dec26f822f0ee9)) (q (w 0x1df403c85370a66 0x81c2b94217842e 0x1c641228217040f 0x119c4358774842f) (w 0x2f1c306863b0c6e 0x1d1c17482e705ca 0x1c6410b85370dca 0x25ca0fec76f03fa))))) (q (q (q (q (w 0x1b1c3e4838702ee 0xb9421a844b0ee6 0x1994088417785ce 0x138c103411188ce) (w 0x110c3f341fd83fa 0x12dc0bb85f2840f 0xba449084a30efa 0x7f439880010eb6)) (q (w 0x1dcc3e4860d0c76 0x1b7210bc2e505ce 0x119c340422f8752 0x1dec3b782170eea) (w 0x7f439887710a62 0x185c33442178eee 0x1b945fd861c848b 0x1df40bb881b001a))) (q (q (w 0x43ad87751242 0x187c306863b070e 0x1dcc3e489df110a 0xba43bb82e505ce) (w 0x8dc0fe873108a6 0xd0c1214177842e 0x119c315800d0ca6 0x7f439889df02ee)) (q (w 0x1dbc10b823708a6 0x85e5c4871882ef 0x5b4344866100f6 0xb9c1728113009e) (w 0x1d6c372816f02ee 0x1dcc0fe87310002 0x1a24255821682db 0x178c06480530742)))) (q (q (q (w 0x1b940b7816d0cbe 0x43ad82e705ca 0x5dc3b981fd0e62 0x1b20b6c76f0ca6) (w 0x10d440d8b090e52 0x8dc229800b02da 0x7f44ef873082db 0x2e8210bc453046e)) (q (w 0x1cc410b800d0492 0x5da0b6c16d03fa 0x34425541778cc6 0xb9438c80210d52) (w 0x5dc379876f05ce 0x1b940b7816d0ee2 0x7f439880010eb6 0xaa4198416d8ee6))) (q (q (w 0xcfc460842c82ef 0x8541288776842f 0x14d43098a9f0ee2 0xb9c1728bc700f6) (w 0x43ad86e502da 0x90e3b781fd0e62 0x5bc17382e50955 0x1cc4000875b0dca)) (q (w 0x3243b7877303fa 0x8540d542438486 0x43ad86e502de 0x6ae3b981fd0e62) (w 0x12dc0cc81c91369 0x18ec3bb83b5087a 0x18340d5877b1092 0x2f1c03d852f0c26)))))) (q (q (q (q (q (w 0x90c3ba84690ede 0x1b940b682e705ca 0x12a443484ee8357 0x1834442863b0c96) (w 0x1ddc3b787c9070e 0xb94297877b087a 0x68c3b982e905ce 0x11a412f849109c6)) (q (w 0x7f4398816d093e 0x1a220e4c1ab0e32 0x90e03587770c66 0x1dbc1bb87c900de) (w 0x1dcc17382e50c26 0x7f439881a30dca 0x9260d5871909c6 0xddc3e483890485))) (q (q (w 0x90e17382e506e2 0x10c128c38709dd 0xb5415382d70eee 0x1a243a382090c66) (w 0x1ac03787ed040a 0x1b940b782eb0e02 0x17bc0e487750eb6 0x14bc442864b0492)) (q (w 0x1c640d184e30486 0x1cc400087730356 0x55a0b6c16d03fa 0x1b940b7816d0a96) (w 0x1cc43b980010eb6 0x1fac0d5871903fa 0x2e020b6c76f0492 0x301a0d5c16d0196)))) (q (q (q (w 0x2b400d8315008e 0x221c25e80f9125e 0x6e0b6838700f6 0x11e2178a830261) (w 0x2ae2034c18900d1 0x4c622982fd0b22 0x164409883a707cd 0x21e4252413188a6)) (q (w 0x4c456186530cbe 0x4c623384df044a 0x24f20e4c40d0d65 0x7f625b8563118a) (w 0x8f40e0820902c1 0x7bc29c87370346 0x1bc22980150042 0x1a3c37586cd0e9a))) (q (q (w 0x29042a741618f02 0x184c44287eb0c3e 0x2b542f286948383 0x90e29a8014840b) (w 0x1742124c5310029 0x4641c485e50382 0x1bd436b8699098e 0x57c22980150eae)) (q (w 0x114c00a853102c2 0x1d720e0c4530b26 0x9cc000823302ee 0x115c4ae80c90e66) (w 0x2842134c7eb0b12 0x1e3421a8a1909ea 0xde45f28adb08b6 0x2fe3648571017e))))) (q (q (q (q (w 0x24fc135c5350cd1 0x12b422f845d07da 0x2b4c1348629017e 0x5437387490d92) (w 0x7040b0815f08a6 0x10fc4698a02817f 0xf441ba82698a9a 0x117c22e83ed04d6)) (q (w 0xa06309815f095a 0xa3e30985d108bd 0x284214ac269029e 0x14d428d86691412) (w 0xa040af8435052a 0x540b081c1017e 0x14d428c428188a6 0x1c6c04582af0abe))) (q (q (w 0x1a1434885f90cae 0xfbc5a7838906f6 0x116c22e83ed07e2 0x114c00a86750502) (w 0x70429e816102be 0x1612045c16d017e 0x8cc4ae80c904e6 0x4c08c845703be)) (q (w 0x1a1433e867f0d22 0x5b45a78389169a 0x4842c5845e8503 0x1b3c36186bd02aa) (w 0x130c21f8a030876 0x54140845d04d2 0x2fc0b0815f08a6 0x22e0b6808b0fd6)))) (q (q (q (w 0x5422f83ed04d5 0x7040b0815f08a6 0x1fa427a42698116 0x2a1438d84111422) (w 0x15c4045826906f2 0x5da045c1c102c2 0x413986870466 0x77c4ae80c90b0a)) (q (w 0x19f433d811908ae 0x2a9c39641778d0a 0x273451181df0192 0x8240b941c180de) (w 0x211c0f7823d0652 0x704370802108a6 0x5dc2f780bf0042 0x22c31487eb0b12))) (q (q (w 0x114c00a815f02c2 0x32455386c08383 0x1aec03789cd1446 0x1fac2c481770382) (w 0x58405f808b0c52 0x57c22980150042 0x2fe19586ba8117 0x1bc4e681df177d)) (q (w 0x8ac10481e282c3 0x4423417782e6 0x18a42f781770dc6 0x1a7c1c483f508be) (w 0x2fc0b086eb0dc2 0x57c2298015122e 0xfd422f41778116 0x1b9c43f869e8383))))))))) (q (q (q (q (q (q (q (q (w 0x4472422b8dd6 0x8840f187a084d3 0x9a43b085590412 0x9ae00a806f0382) (w 0x86410e8b5b0279 0x167c15481730112 0x5b43e785e70b4a 0x22413487608113)) (q (w 0x1c1c3ce874d0232 0x9ac1c4838506fe 0x4f63e7861f002a 0x4f43578389051d) (w 0x187c11587eb00de 0x57c04581770f9e 0x1d7209ec453002a 0xe4c3c680890b72))) (q (q (w 0x7045428adb071e 0x1e0c381874915a6 0x4f43c083f70d56 0x22c0af8453002a) (w 0x2260bb87cf0c3e 0x1b345a781c10d39 0x5dc3e7861f0112 0x22c0af8453002a)) (q (w 0x2240e088588113 0x4f6229801502be 0x4f442c83890b25 0x217209ec4530112) (w 0x1fac48b80bf02c2 0x2240af80150c52 0x1aaa05fc4530116 0x2fc09e86af15e2)))) (q (q (q (w 0x57c2298089075e 0x24c404a40898116 0x13ac2dc86870552 0x179c30f845b029e) (w 0x14ec49d87cf095a 0x19f433d811901a2 0x1a3c04786790d0a 0x540af808b0112)) (q (w 0x2d84527408988a6 0xa0c055408f892a 0x25607f846b05aa 0x1db2055c435011d) (w 0x2724104810305aa 0x15c4055888b051a 0xa427880948157 0x1eac5ee873d0002))) (q (q (w 0xde404480ab0e16 0x116c2f38381070e 0x14e43e7861f15b6 0x2560b68453002a) (w 0x2ae13f8b230ded 0x2543a9808f0eb1 0x116c56d84350156 0x23e1c387cf0c3e)) (q (w 0x1b8455780710365 0x26ec3714071802a 0x12dc26282090452 0xabc310866d14d2) (w 0x14ec055843f15b6 0x5404783f900e2 0xe1c1bc808908a6 0x1b440488102811f))))) (q (q (q (q (w 0x7fc0e2881f0a6a 0x89c36281b300f6 0x34414682090452 0x23c35d86c30da6) (w 0xde40448453002a 0x193c358408f870e 0x20540e286b9086a 0x6cc1548a31132a)) (q (w 0x82411482270d4e 0x1acc08c828d0123 0x23c352869d0d3e 0x23e0448379070e) (w 0x40dd88070d4d 0x77c04880d30406 0x1a7434f81191266 0x24604484530d4a))) (q (q (w 0x8a437182a905a9 0x17bc29d81e30412 0x25622f86290fd6 0x1254113830d084d) (w 0x1c40b883990366 0x22422980150dc2 0x18a43f585890122 0x16ba038c08f08be)) (q (w 0x6cc03586330346 0x1aec068817102ae 0x15c40488071012a 0x1fac0448453002a) (w 0x23c22f86290b12 0x1dc2bf8a6480e3 0x47c0908011054e 0x5c411e808502ae)))) (q (q (q (w 0x1af436080d11276 0x5435d86cf0d86 0x166c3f585ef08a6 0x2260b6845f0c52) (w 0x24600084a10051 0x4204ac53b108e 0x45408b80771592 0x55c0008029010a)) (q (w 0x1bf45df872d1276 0x22404a874f0dc2 0x5429c859b0bde 0x117c31487eb08a6) (w 0x244351402982da 0x14e401486a50d3a 0x17bc3f5807107f2 0x54047845f0c52))) (q (q (w 0x6141a9407188a6 0x23e0b683028113 0x38c206845310dd 0x5542d185608123) (w 0x1efc3788997175e 0x5041ab83d8812b 0x167c5d7870b012a 0x1efc48e81af0b4a)) (q (w 0x1f3c2f384730da6 0x7a416686f102aa 0x1f3c2f38473012a 0x25637882cd02aa) (w 0x1b4c37881630f41 0x2fe4c585668157 0x27a428b85010a25 0x10d43df8013055e)))))) (q (q (q (q (q (w 0x1be419f804710a2 0x2fc1f3890d07da 0x1eac385800b08a6 0x1d4c05c80b70162) (w 0x1b4c3d08163025a 0x4e0b686f1024a 0x4c3ca85350acd 0xa4c0d780d48027)) (q (w 0x17bc2c480ff05aa 0x213c07b40bf82da 0x116c2f88851066a 0x1d9c27880bf0c52) (w 0x33c066873d0002 0x44c3d5870b014e 0x1d4c05c80b70162 0x4943698163025a))) (q (q (w 0x26f411d40bf8de2 0x116c21a85f10872 0x1f3c1c0837b0c3e 0x1e1c05f81531276) (w 0xf9c48682ff07da 0x1c2c05387b307d6 0x2e405881130f56 0x494369816308a6)) (q (w 0x1e84009816d0de2 0x1d9c27882848027 0x2fe29b873c814f 0x177c429827103bd) (w 0x44c2b3856f0526 0x13c436987530de2 0x4943b38997025a 0x7241f340d58366)))) (q (q (q (w 0x262c3ca84530026 0x35405c80b10a6a 0x4c0e485d681ab 0x2c429c82530f2a) (w 0x1cf429b80010e7a 0x10342eb40138002 0x1acc29c82530f2a 0x213c05f873d014e)) (q (w 0x2c4089801301aa 0x494378812d016e 0x14e4139873c8027 0x2dc00984530f2a) (w 0xec42fa40138162 0x114c3ca84890a6a 0x2de2338344814f 0xec431589150866))) (q (q (w 0x2cba05fc0130016 0x14d43ca83ad1232 0x2c39e80a7017e 0x245405b40a78026) (w 0xec422986370bc6 0x29c29c85370f2a 0x19c2009c0130016 0x162416a82d3035e)) (q (w 0x114c38a40a78bde 0x2fe1a68766816f 0x1bc436980ab058d 0x3de56a809481ab) (w 0x3fe31e84770c8d 0x15fa08ac16d038d 0x5b42c0411782da 0x36e0b680da824b))))) (q (q (q (q (w 0x16aa096c16d0bf1 0x5b42da413d82da 0x53e0b685748283 0x11c20b0c16d0af1) (w 0x5b4537417382da 0x6be0b68be882ef 0x16da0e0c16d17d9 0x5b400b41c782da)) (q (w 0x7260b68364802f 0x4200cc16d0031 0x5b42d0401182da 0x80e0b6834883c7) (w 0xf7a10cc16d0721 0x5b418b421d82da 0xf60b6803c844f 0x26a115c16d0639))) (q (q (w 0xa9429f409b82da 0x8ee1a0897c82db 0x11fc30482fd046e 0x3418384530ae6) (w 0x4129824b0616 0x101c1ee823a8497 0x194c12582a28477 0x8ec11b813515da)) (q (w 0x4229800b01de 0x8ee009800c8017 0x2bb432f400b8016 0xd840be400b8016) (w 0x1a540c283bf0a22 0x161c20387a10bca 0x8c3c3819b07da 0x8e229823707d6)))) (q (q (q (w 0x185c2b4851f114d 0x116c3df8435057a 0xfb411b845315b6 0x187c3d0800b0336) (w 0x8c3598a150f9e 0x8e00580010e7a 0x2b6c3df86170379 0x54c3e7861f0f42)) (q (w 0x2ac1f680230192 0x439e86d30336 0x1bc409581130016 0x39c0d682528047) (w 0x8c11b865f122a 0x114c000800b0012 0x204c02081528013 0x17bc3f5859b0022))) (q (q (w 0x1acc22d88d10c52 0x39c21a81ad0e7a 0x10b448a80c901da 0x114c38587ab0cbe) (w 0x66c1f68013046e 0x4ec22d400b82de 0x1f3c2cc861f01fa 0x33c1428a150b4e)) (q (w 0x9e2011c16f04fa 0x264a020c24701da 0x1b4c01186b301ce 0x1d9c00581130256) (w 0x66c1f687a10012 0x8dc47a80410e7a 0x29da004c6f108a6 0x24576800d0ca6))))))) (q (q (q (q (q (q (w 0xafc00a40098026 0x8e22985d68017 0x5c2020c09f0575 0x9c586409f82d2) (w 0x2ae27081b0804f 0x4242bb88a30e79 0x4ee0178539108a 0x1b043a184030e6d)) (q (w 0x1b620b4c73b0e5a 0xe1c3df883d0a6a 0x4fa0b8c0150f1a 0xf415382d50a6a) (w 0x4403b8283050e 0x17bc3f5859b02ae 0x1f8449d86290242 0x1ae403a80d102e2))) (q (q (w 0x1e3438887b104b6 0x1db40b7828b002a 0x23411f40118002 0x284c55384d701c2) (w 0x114c2b88b450346 0x1ac4ea403d8042 0xf6010803d154e 0x22d424882511115)) (q (w 0x2eac10485a9113a 0x5bc1b78329007a 0x1e34000876d0fe6 0xf601087a70dee) (w 0x2d22046c4530aed 0x12f43df813f97ae 0x3443ac82610366 0x6a435c80750022)))) (q (q (q (w 0x1e6c0468001007a 0x1e9c3c686f708a6 0x10b2008c453107a 0xcc1df403d846e) (w 0xac2718a8080eb 0x26140038225004a 0x4a44d4400788a6 0x124c0968634804b)) (q (w 0x20d446782908057 0x290a046c1550b4a 0x114c58441718672 0x6a647d876482fb) (w 0x1b820a7c14f0af9 0x1db20d6c74502de 0x17720d8c6f702de 0x1f6414e41bd870e))) (q (q (w 0x2d0418d8042844b 0x10e2f3861f05ae 0x92e165844d099d 0x65c40f81e90ac1) (w 0x55c2d2866d0cce 0x946065811683d3 0x9860d3830b091d 0xb8a134c8cb03a9)) (q (w 0x2f340fa426b82b6 0x13a40e286551092 0x70c248879f1292 0x6cc3d086d5000a) (w 0x14dc489874d058a 0x9ac104822915ee 0x4043815b08a6 0x12bc02082691196))))) (q (q (q (q (w 0x9a607389428453 0x31411c8035049d 0x8e40ce800c8473 0x56c11480c504d2) (w 0xf043cf419d858a 0x10d419a85108473 0x8e44a485e111b2 0x8e626887a10d9a)) (q (w 0x25a127c83f0451 0x8a4000825510aa 0x56c16f819d02c6 0x136442a8912812f) (w 0x5161148453028a 0x14dc11c80051225 0x4640a284d1055e 0x114c04b86cd0e9a))) (q (q (w 0x6741278001010e 0x25e13582230366 0x217c20685370a41 0x25c1148001010e) (w 0x8a204bc15b15ee 0x25e04b815f143a 0x101a0a2c3411351 0x144404c89d700ea)) (q (w 0x161c0cd809702b6 0x27fc205809880eb 0x25c19d819b00ea 0x57e297810080eb) (w 0x25c04c8075081a 0x275c0738033021e 0x1d604b815b0132 0x20c2087c1ad0e99)))) (q (q (q (w 0x58e04b833b00ea 0x40404380e90395 0x4a42f1852f0a6e 0x1d4229800d13fe) (w 0x58c04b833b0132 0x27fc20383c6833b 0x11240ce80e30186 0x275c19d809902c6)) (q (w 0x6c43d34163812e 0x5d60628174833b 0xc840ba841d07c9 0x101c17e8035013a) (w 0x1840298341018e 0xcec04c815b08a6 0x98a029c09713ae 0xd622489ff006a))) (q (q (w 0x2f401a824d0291 0x14c00680c3075a 0xcec04c807502b6 0x58c419809713ae) (w 0xd603a80970676 0xd4029c0010211 0x1ec2ee4061920a 0x25e21a881a80eb)) (q (w 0x1bba04ec9db00a5 0x8dc3d9838700ea 0x14c22985370ba6 0x1e14000873b00c2) (w 0x1ab2029c09d0366 0x154a030c4530a6a 0xfb4290407597ae 0x184229809d875e)))))) (q (q (q (q (q (w 0x5403a802e80c3 0x4bc52c407588a6 0xfd41f68074817b 0x5ec22983af00c2) (w 0x186229809d08a6 0xb5203ac45304cd 0x2264267409d854e 0x66410482970fd2)) (q (w 0x84c39581ff0d32 0x1bcc0d981e700f6 0x1e2c33b80010ed6 0x114c3cc86f501a2) (w 0x31e22582dc8187 0x30c3de83870052 0xa63c5807500c2 0x83c30f85830439))) (q (q (w 0x2abc40f87cf0416 0x30e15580d100f6 0x4406186f30365 0x1d403087570052) (w 0x43b5870f0f5e 0x114c3cc86f50f16 0x52653a881e8053 0x4b40a482a50c4d)) (q (w 0xe0430f845b0872 0x2abc04f87cf06f6 0x1b5c1b481b300f6 0x1c3c3d7867709ce) (w 0x3443c580010ed6 0x91c22987990dea 0x4ac0b6814882c7 0x187c22d80af035e)))) (q (q (q (w 0x2abc04f87cf0702 0x441b481b300f6 0x1bd4068802902c6 0x1ebc387876b0f16) (w 0x1d403084530f32 0xa5c17e40298002 0x894346820906a2 0x1ff4229875f02d6)) (q (w 0x6cc03d85c10912 0x1d7c03084b516d6 0x91c3fc86e90002 0x14fa0a4c453002a) (w 0x654365812b0016 0xa1c03081490022 0x5401480010ebe 0xa4298807508a6))) (q (q (w 0x2e000809909aa 0x200a014c4bd0365 0x1ab2005c4530016 0x2e005845308b2) (w 0x14d400a813f005d 0xa43ca407588a6 0x1844a880750346 0x14d400a802f0016)) (q (w 0x14d43bf878f08a6 0x2e4c017402988a6 0x14d401480c9002a 0x114c2c7402988a6) (w 0x24dc0d940758016 0x3c40f081bb06d2 0x7b44a882730332 0x1dfc0178015048e))))) (q (q (q (q (w 0x32434b40f188a6 0x114c017801501e2 0x8fc4c740f18052 0x4fe00583ab0d02) (w 0x1d4c38587ab0185 0x4fa061c0d1097a 0x31c03840d18052 0x1d4005873300c2)) (q (w 0x3c429c80d10e6e 0x17c5a040718052 0x1845a4873d00bf 0x211439682ab0016) (w 0x1c400887330e6e 0x4241d580f10a72 0x114c0058029000a 0x12645b0407181a2))) (q (q (w 0x10941d482fd053e 0x148432482411686 0xa4229800b00e2 0xa4229810a8053) (w 0x114c09f884680e3 0xa604c80710052 0x156014800100a9 0x16e428d868b0ba9)) (q (w 0x14b2038c0290016 0x12444e880530972 0x14e400086d5000a 0x114c017800b00c2) (w 0x1c400880290002 0x114c01788e500aa 0x1e7a005c0290002 0x2a34020405380a6)))) (q (q (q (w 0x2e005815b0052 0x8422981a30a05 0xa6229811d0016 0x1060c7818d03f1) (w 0x1b6202ac0290de5 0x24c02d40618052 0xa416e82cb09b2 0x1c6256813a80b7)) (q (w 0x15422988010029 0x14b203ac00b0042 0x16ba049c4910a72 0x5a439e40c79462) (w 0x18c1b683790a72 0x105c21183b1001a 0x2c3401384770a1e 0x4448880c70412))) (q (q (w 0x154404984b70cba 0x1841f684111422 0x1d400285210756 0x54010857100aa) (w 0xcec005808b08a6 0x1cf2013c029053a 0x1cb4360873b02ba 0x154472408b8e66)) (q (w 0x9c22980150042 0x109417840278016 0x5fc032870d029a 0x16c4ff829900e2) (w 0x148403084111422 0x3142298075000a 0x2c0108055004e 0x8402a88e50052)))))))) (q (q (q (q (q (q (w 0x1622980150016 0x1f3c3f5861f051d 0x9e1c489cd00de 0x2b9400680e10d2d) (w 0x84014824703a2 0x1440180558016 0xcdc50c405b88a6 0x8401484530222)) (q (w 0x9c34140618016 0x15401780278a72 0x1482037c00508a6 0x2d6400840718052) (w 0x50c1208ba908c6 0x18e453b81bb0052 0x2d0449d861f0226 0x2844028873d070e))) (q (q (w 0x14e4084807107da 0x154017800b0042 0x14037806108a6 0xf544bc406f80b6) (w 0x16141c4807587a6 0x42049c0dd0d06 0x154424885470a16 0x188c45a80290756)) (q (w 0x2844028873d1682 0x24c03883ed081e 0x8403780dd0e76 0x114c02a802f0016) (w 0x258c02d800500c2 0x142298055005e 0x142298055108e 0x1402a802f11ca)))) (q (q (q (w 0x14e4043401188a6 0x114c02a802f0053 0x2dba002c0050022 0x9a008c0050002) (w 0x14e4399858500ea 0x12b40e981d5004f 0x840088089006e 0x14000802f0016)) (q (w 0x4017802908a6 0x131a002c453000a 0x32005c06b09ba 0x3b4075881f1022) (w 0x68c553800b0192 0x4c400a400b89b6 0x2d12008c0c901ba 0x13ba010caa712aa))) (q (q (w 0x117201bc3870086 0x872021c37b0876 0x14602185830392 0xa0c0cf8a751105) (w 0x10c115821c80ab 0x15450f85ed104e 0x6ac0b081170b7a 0x26a202ac2ab019a)) (q (w 0x1d5a02dc005042e 0x192c01b40618a5e 0x1be0028572806f 0x27401b407189be) (w 0x23541e640898bce 0x129413689810a4e 0x119c26f8131005a 0x5bc01a88588127))))) (q (q (q (q (w 0xd4298804c813b 0x31e3218266818b 0x15ea068c4690fd2 0x464280800b03ce) (w 0x99c3e286d7073a 0x344081800b8a5e 0x34621a807100c2 0x89c0ef81f30a89)) (q (w 0x1e9436b83070232 0x99c0e787af0e1e 0x4dc3e240ed8a5e 0x1edc36b83870fd2) (w 0x73c4c580ed0f4a 0x11a406880610a5e 0x34635a843500e2 0x31e0388469018d))) (q (q (w 0xc1c0e381f30365 0x1ebc3d287b70f8a 0x11a429782671316 0x27fc06386b500c2) (w 0x57c03880d10896 0x3461d28266818f 0x344305864305f9 0x1c423487ef11f2)) (q (w 0x2bc3d240d1800a 0x344081852f0016 0x2e063807100c2 0x92c17c86430c15) (w 0x18600284690fde 0x4a421681451181 0xf8c13b40af800a 0x277c38e842c81a3)))) (q (q (q (w 0x3b605789e3000a 0x3b2078c61f00a1 0x11a426d826704c2 0x2d1402c8a8081db) (w 0x31c076800a8223 0xac44fb40ed80e2 0x1840768643092e 0x31c03884690016)) (q (w 0x7d2005c6b509b6 0x1ec10a80890fbe 0x1d5c3d287bd03ce 0x1860d9870f0f16) (w 0x1c4234849d0a5e 0x11bc49e400b8016 0x2c35a40c788da 0x89c06489328017))) (q (q (w 0x3b608c843f154e 0x2e005803504cd 0x165a08bc4e30365 0x14331400b8016) (w 0x80c09681e88233 0x4761e983ef08aa 0x40408c8b3700c1 0x2a02030c00500e2)) (q (w 0x138c0d18b450ca6 0x177403588950366 0x216c0028749046e 0x1d3408c8753070e) (w 0x40600580710e92 0x18c4096c81b0019 0x2cda09dc0050263 0x10d4113413f800a)))))) (q (q (q (q (w 0x1b4c56a806d03be 0xe1c38587ab0026 0x1b6002807b0bba 0x1e1c0e282151029) (w 0x1b43c28ad308ca 0x8dc225813080db 0x8dc4ef806d000a 0x4fc0d98249000a)) (q (w 0xaac3c6413180e2 0x1fac3368a6d1162 0x3a40f886290c42 0x10d44ff890d0192) (w 0x8dc4ef806d0276 0x4fc0d98531002a 0x18400580710262 0x4c600281190202))) (q (q (w 0x216406481130cbd 0x71410a81ff021a 0x4fc0d9413b979a 0x1e7c3d0813b0287) (w 0x1c408081190262 0x15a04ec09d0016 0x27440141018a66 0x274030800b0202)) (q (w 0x276080880280c3 0x17dc2ee82370029 0x1d84005811906aa 0x18411e8add0eba) (w 0x1843b580c5000a 0xb4a005c06110e6 0x144d54061820e 0x4060668250818b)))) (q (q (q (w 0x4b2083ca8f1481 0x140de412d800a 0x4ee3de87a50263 0x5a0a4c22702a9) (w 0x2020a6c8490082 0x137c0d18aa70462 0x204234825e8103 0x56e1ca87488103)) (q (w 0x221431487eb043d 0x7aa0aec0050c3e 0x22e4277415f834e 0x5c31486550fc2) (w 0x2cdc0d98895042a 0x2c00286fd0e9e 0x58608c815b0ea6 0x18c1048189003d))) (q (q (w 0x32448c81ff015e 0x15bc037847b04ee 0x2ec1bc84ad070e 0x1f9c59b81b300f6) (w 0x1400584990fd2 0x9dc1ee8164803f 0x7c2ee806f08f6 0x1c459b81b300f6)) (w 0x7e002800b0232 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,36271648783038509220282407),(2,223),(3,968376186211197042),(4,1080982120619196528),(5,136352328269855),(8,8670807446850034196503),(9,16107331696),(10,14362820694),(11,8782530966035846037480816169443342),(12,1022662088029581465168818470943),(13,18777475333657287292751875249528897567),(14,396187664055295053276566831153),(15,42041561700507867514859705881302663199),(16,1058464122214408334),(17,118761685434482),(18,999910181373714571),(19,55011437891655853779714079),(20,12214525985),(21,36271648855100501573304360),(22,129207045775474),(23,14362787926),(24,13578425000094364835885),(26,1761313),(27,68457675951879373899496858172401139744),(30,999920077984972914),(31,119309226369078),(32,166029410197518),(33,12987070831176561827872),(34,6125535305539846938154099674529826),(35,8191345271708220358794),(36,36574175444396339576037408),(37,23878683261842879380979743),(38,14362001441),(40,58488567363354082089555957818285359129),(41,15705055338),(42,6277714806194261324969951188925883332096012128274449686446090),(43,118209714733110),(45,8670960624772433813658),(46,136904970092658),(47,5050629510475189724874186049421344),(48,37783211994006760236449824),(51,9187446938089654124658),(52,4219246335129771293613252360093832),(54,2676407963015242347944876995884242234836779039),(55,238),(56,235),(58,29319661219454985995214862),(60,139102583791803),(63,96768768483463),(64,72544109330919697228628083),(66,11806740428032691372064),(67,12214255649),(68,68457675951879373899496864219983527968),(69,4868357717036552389269347855941664),(70,3712091998898230544401024973750286),(71,2028456387322359838346022978994186),(72,136903627317395),(73,129207046168690),(74,41875550031800872488483635652976656398),(75,1053964372689379421),(76,12886147105),(77,560806112226162714636802317919660936527897),(78,136351656648818),(79,29319661219454987001913369),(81,534852967607865303783185719431),(83,71946777714161043026866710741162213408),(84,9335174019114646208626),(85,8855495606857878519947),(87,990910128944554123),(89,124259243548786),(90,1053964371145973907),(91,1053960520640577650),(93,1121518367435841689),(94,139100771770507),(95,131954281152545),(97,2676342614675819000975711635260710845877051417),(98,14765604891),(99,1657386792058101839),(104,968389931717550246),(105,117659959230487),(106,72541305124040277894774806),(108,1139547609687883890),(109,1012721393541430119660534218762),(111,12322785372643577421855),(118,249115771984083568073075330583295787524125),(120,68457777331740951136334510770387943449),(121,8377184876975509313405343580282897),(123,41875550106090573251046207192765300750),(124,34155733468823776454246414),(127,1139547606869139570),(128,14942015839136175546378),(129,1135012671697158205),(130,616559730283776518244101374091),(131,871582329921244422996807303200),(132,128657223237738),(133,14362239006),(134,14508844018487257410519054),(135,105565598990369),(136,589330188350504330732531662990),(138,32342455235198897004625926),(139,1957934),(140,241),(141,72539091244504667975401504),(142,93545240256118402016631196309026825131542653748633614),(145,42041784819369028507202486142413168672),(146,1841990940500246534),(147,842273747042017419),(150,1053963273177809030),(152,63472774930821286742712334),(153,12987503185538090393632),(154,118761685926086),(155,309519165923789306921090285597),(156,594269252609198019654694723610),(157,614090802782898480446601158670),(158,1747451636638908488),(159,175),(160,1769969634775760968),(161,46),(162,8191277716612352000139),(163,34156139369243294849949728),(164,136129065523966911064279942117222217105422),(165,911160140858078901958414270498),(166,1072086299564922611997035716622),(167,30224768984006893808730118),(172,96718677547955176427749399),(173,1080966171660525626),(174,874050957662197947152369704974),(175,1058473470210793607),(176,58035301967182522214514719),(179,2398324453952106733582),(184,13355924648407215857675),(185,4427745561524495286344),(187,15089702383366206349318),(188,7708226848519302078217482333413468),(190,1058466873140813963),(192,1121514514984001650),(193,5111761502068322764302068058947616),(195,240186967199498103152342990870),(197,475406757559489587491872391193),(200,118210050842771),(201,23757471843),(203,1819509227992186914),(205,118761685311602),(206,138551351017505),(207,1324087979945549830),(210,124259243778183),(212,8633941019883402027051),(215,14942425704640249831496),(217,1425454),(220,7708211985078360140937538699092066),(224,15053106169082507141192),(225,1139547607540146290),(227,2535581007247792759326507889188896),(228,15052993577442018426905),(229,1121518367435989142),(230,1121528814071455918),(231,16643940430),(236,14362787895),(237,124258908258418),(241,297135835857889432578000748568),(246,12550856839),(249,124258102993071),(253,1657386792527667271),(254,911200342659676513351532027983),(255,14508844018487257410486286),(256,1121515068900958361),(257,15052993577442018517068),(258,4868238865724435194929859432931359),(259,76473745650166570382098632),(268,279804675603033005059505266722),(269,118211594076295),(270,1010265462141132823407404638240),(279,136904366006386),(282,9335106449725260710062),(283,14430134386),(285,131950657454192),(286,12281446446),(287,12282388594),(289,14362820723),(290,139104932782194),(297,136355549462640),(299,9335137999114257268946),(300,136903627563161),(303,127558516924591),(304,1071980970558021767),(306,11584821020907001929754),(311,279803768244540444497489870862),(312,131948911910927),(317,1139547611298865340),(319,131947905556510),(322,2398346975798534291481),(324,34155991687204313848209440),(327,1069686582993754852333218693134),(331,132504641470609),(333,6936818045460558168178),(359,13577312604387052888081),(360,1053964373361074290),(364,15772074014),(366,139102986150002),(368,127556637737075),(378,118761685926038),(386,1468220762355195910),(392,911200040096166663786538475568),(396,122058341539954),(406,4427691495236538007586),(409,3894502447669697258207946639400982),(413,12886179873),(414,1486246156249423882),(426,1080969470195408960),(431,118761685827698),(437,131955757572208),(439,16711753881),(453,13577312604387119996975),(454,1053945129424240787),(472,14161174642),(476,279807093454649707523289243680),(482,1053964371146162323),(510,10588994101594923728925),(512,111225787599529898595065903),(514,968376736504135827),(525,279807093454708262015361998880),(536,1139542662825124019),(546,1121517817679814770),(560,2535581007247682056356713288040480),(562,864776895597092923),(563,15772442738),(564,15705333875),(572,118209782341767),(576,16644579424),(579,1080969468920078383),(585,1621361843598065704),(589,1080992561818869838),(594,124259243802738),(598,16107307089),(600,549708851730272677939047038990),(601,9150553451042148909206),(617,11142698173774585741350),(633,1080992561818869856),(635,15827815375332908326944),(637,129207784300683),(638,8117535768617138929778),(643,134705409843314),(644,134705409581170),(645,111225787599529900205940815),(646,124808731189362),(647,134155586912370),(648,120960709116018),(650,842271545871089778),(653,139104933027954),(654,136905641074802),(655,139104664330354),(657,117660630016064),(658,1071980970490773638),(661,120960708993171),(673,1022605575949762050458300932138),(676,1121528812796248178),(694,13024225536897521778720),(695,8855491099955487432747),(699,138552827887740),(705,1842027226129039394),(708,3547451),(715,136352327688256),(716,3449113),(726,1950141653927059470),(729,12282150958),(733,3186983),(735,3350823),(740,3481903),(742,34155991687194967395319822),(745,1974327),(746,1139544862251368641),(748,3383611),(749,102816619511965),(750,549708849627267291789582917646),(759,3547457),(760,9298239962829606887517),(761,1139547610761887858),(765,1139534964968824946),(767,3318087),(769,3187019),(770,1418702609883955260),(775,3481935),(779,1139547609486778482),(780,11585037196439035723823),(781,777500097337560581117741334587),(786,3023201),(789,124257096065138),(795,15168364658),(797,3416427),(802,1139547610761625714),(803,139104932921458),(804,136903292051570),(808,1053958323832209555),(809,118208976740466),(812,1837534626517499988),(813,34156139261156903793066016),(814,1139547610761724018),(815,118207835979890),(816,23879015370781403396653070),(819,123617277192009961460531234),(820,139104932790386),(822,3416445),(823,309519165813032273038830600224),(824,6368958896100940945218756199923752),(858,16644489331),(863,972895731240763506),(876,16712081522),(892,136903762043084),(898,136905238446247),(900,13614206068893428342816),(909,16980582616),(912,1121527164267323593),(913,819738705199775883),(914,8781442908838572474502),(999,3383583),(1000,55011437891655852034883615),(1004,19647110820264355939139598),(1007,3383599),(1008,12986944725439260139551),(1011,76473745650166570851860680),(1012,16980353224),(1013,3547423),(1018,309519165923712734181814820878),(1019,11806425149669892284448),(1023,16980345011),(1025,16644751542),(1028,9298023790046486437952),(1033,10551974489564368805902),(1035,138555109589116),(1037,1053964373361049739),(1038,136904768675993),(1039,19647258394216945615552526),(1043,3514721),(1045,29319661219454985995280398),(1046,999920077314154635),(1047,309519165923766780676683456544),(1049,10537361542),(1050,3416379),(1051,2580767),(1052,29319845722916825407553568),(1053,34154552733070276633559054),(1056,16644489294),(1058,117660630564928),(1059,14362787870),(1060,3547439),(1067,323987697730849815110430316208361703784590),(1070,16644751390),(1071,16643448862),(1072,16644489246),(1081,136352328237120),(1082,16644489312),(1089,19647258394225192422604814),(1090,3383631),(1092,1589814654229069838),(1093,1135044010932404336),(1099,1135039063197065294),(1102,127556637876399),(1111,1414215499172503602),(1112,114857251103395480815124540),(1114,3481969),(1119,37783211921949166198521888),(1124,11142315338119445266446),(1126,19647258394225192691040270),(1130,1071985919098314891),(1136,100059182391311),(1138,12214599767),(1141,109412398870107956040917039),(1142,14020088508102268911676),(1144,13577366650333239574576),(1146,999917328870465671),(1148,1053964373361049804),(1152,1925342),(1153,1134992873239355453),(1154,128655746220065),(1156,279803768724178321057532600345),(1160,1080992561818869790),(1162,122059885224090),(1164,118209782145162),(1167,9298280541963685699792),(1168,13356005721448725102666),(1181,29319698112917294823981078),(1183,1134992874514653262),(1186,46849454574777929994330134),(1187,109417084915129649931599914),(1188,1135039063197065312),(1190,86441110935733452277014553),(1191,34156139369260889183813712),(1192,12550856870),(1193,16712007769),(1195,111225344855148633803726895),(1196,1071953480082833547),(1197,1139516821147566234),(1202,1071984269831356616),(1203,136905574195416),(1205,118209782268039),(1213,136905573965977),(1214,999914579554689163),(1221,136355548913776),(1228,16980582632),(1231,8191327264458147061898),(1234,13577366650333239771216),(1237,122060556288027),(1238,2973983),(1239,12282151047),(1240,16711876725),(1248,14020088509751939129436),(1250,999917878961954951),(1252,8892402627796627103889),(1253,118761685827734),(1263,999917328870596743),(1264,999917878961684615),(1271,29319845686869884500394006),(1276,122060555894859),(1279,14832697501),(1280,76171182144862937690120394),(1285,15089945614032249954338),(1286,34155069282441135797829663),(1289,12282175623),(1292,16712081624),(1294,12953297049),(1304,4612122915974116933661),(1310,76171219038350535755956427),(1311,34156139369260888915304480),(1334,10551893420373096783894),(1336,14315123796898765725730),(1338,14905419607257471377442),(1340,12322934001327489499150),(1344,71939720181062681064751242),(1351,1080963972637270070),(1365,8781668101465398689926),(1368,118211728736455),(1377,1071985919098724522),(1378,9664061455),(1381,1139547611030438076),(1386,1080966175620202523),(1390,105557411618831),(1395,8634098665670831399066),(1398,12550627462),(1403,12953542816),(1407,67103352950441142543122578),(1410,23878683284360327426474001),(1413,12987016787981905813536),(1425,16980582641),(1430,13355929156955920621615),(1435,1818799),(1440,12987016787981637378080),(1442,100617059385486),(1452,13356005721448725102634),(1459,128658095661235),(1461,12282380463),(1470,309519165923789313519502458912),(1473,999920077112828061),(1484,118211594469526),(1491,7651278878),(1498,1121528813534494894),(1499,1139516821147631786),(1506,279803768724178316658479456278),(1507,12322780866295170981919),(1510,6442835983),(1511,11806425149670160719904),(1528,91284746309640615218200616),(1529,111234162421339913628229664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568945 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2b54031c1490da5 0x58e20485568293 0x7e005801f1331 0x3de21a89ff01ed) (w 0x25656a85f10129 0x16c48c81130119 0x127c07b8095015e 0x16e44582ab0932)) (q (w 0x1ac03d80210365 0x10ba02dc47700b6 0x341a188d51402 0x137c009805b04c2) (w 0x40c2b6405b800a 0x23621a89ff1616 0x13bc3d8814d0ca9 0x3de03d82150cde))) (q (q (w 0x124402d83870286 0x1f4010405b8016 0x26a03ec479001a 0x29b42aa87cf0a2e) (w 0x27fc20481cb0192 0x26e002849f086a 0x1ec359809502fa 0x3403e81b3103a)) (q (w 0xe0400987ab0f7e 0x57c24f84ad070e 0x1f603e80808207 0x5f4012830f0135) (w 0x207403d86b3012a 0x341a1807d0366 0x127c00987ab0f7e 0x1f6002800b02be)))) (q (q (q (w 0x84068806b0bb9 0x8600281a3113a 0xcf41db86030279 0x1f8422e83130696) (w 0x18a401d80df06e6 0xeb40a6800d0c26 0x85407b813108da 0x1f401081b300f6)) (q (w 0x2c02d815f0206 0x127c00f811902c2 0x10ac03581108043 0x82409489ff103e) (w 0x3b44ac80c90da6 0x222c00682770556 0x1264009870b0f56 0x16e00281a309c6))) (q (q (w 0xfb430985ad07cd 0x141c380f906ea 0x2d14088885680fb 0x16c046807d00d6) (w 0x11e40f982ff01a2 0x126423484e30346 0x52202dc0050016 0x1eac385843513fe)) (q (w 0x2b542f880628103 0x26ba031c7ab0e16 0x15204ac23b1232 0x2bc04a40558196) (w 0x2c24c808100c6 0x8402d81b300f6 0x26e0b08119003e 0x6cc04d838701ed))))) (q (q (q (q (w 0x4640b0849100b6 0x3c202dc021003e 0x83c1058a6d0f9e 0xaac01d88cd00aa) (w 0x15bc3df80950d66 0x1ec12d870b0f56 0x2564a98b4080ab 0x3dc236814d0c52)) (q (w 0x1ec02a8387042a 0x11a412f81b3103a 0x2c00f802100b6 0x7e121811902c2) (w 0x17642a185050c31 0x2b2c15280850bce 0x1e140e287870fd2 0x12640b14021800a))) (q (q (w 0x2cdc0d9802100ab 0x10dc10c4021800a 0x124445889a50622 0x17ac12f866d116a) (w 0x71c04281b30bd2 0x1e14010878d0556 0x1e1c3c1807108d2 0x46400f82430e06)) (q (w 0x6ca00fc1610016 0x1c2c3d587bf01da 0x111404686d300da 0x2c1228093046e) (w 0xbe420486be8043 0x68c088405b85ee 0x1ac03d81b309c6 0x144440d823b0262)))) (q (q (q (w 0x8dc4ef81190042 0x14005805b0126 0x9d402781048043 0x3fc2178047040a) (w 0x8b43ff835d05ba 0xb443f381230826 0x146c038865d0fd2 0x4fc0d9866907da)) (q (w 0x191a023c0050016 0x11e00580470932 0x512036c08d0101 0x20c040c0050252) (w 0x5fc05280a10066 0xe0408e80c30d66 0x29c314828f06f2 0x824107820b00ca))) (q (q (w 0xaac58288cd0d2a 0x1eac3df856f00c6 0xd1c0d9807b0e16 0x534314828e8067) (w 0xe1c10a80f708da 0xb4417e803300c7 0x4fc0d9807b00da 0x11c038801504b6)) (q (w 0x58400f80210232 0xf4c40f4033800a 0xaac4ac82091072 0x2c2a032c7bf0476) (w 0x19603283871112 0x2a040948ae716d5 0x1144032806b0222 0x68c2718015086a)))))) (q (q (q (q (q (w 0x14345b54065800a 0xbfc184806511f2 0xbe417b825f113a 0x116a032c0050932) (w 0x18a41478043023a 0x2334107820b014e 0x1eac3df856f0556 0x2f12036c07b0e16)) (q (w 0x1ec036838700ea 0x36c41b867080db 0x64c053864102e2 0x2334316820f0416) (w 0x15bc0e082ab035e 0x1c2c3d587b30f7e 0x1ec031806d00f6 0xcc18780650366))) (q (q (w 0x2c0388119008e 0x7c010801504b6 0x119441c402182c2 0x51a019c4350896) (w 0xa9425b89990922 0x85401980d90be6 0x19a409f83ed0366 0x10ec21b81728067)) (q (w 0x209c458855d17e6 0x17ac2f6866d116a 0xaac24d80850bd2 0x4643c380330f1a) (w 0x58400f80710042 0xa4200fc00b0a7a 0x8cc28b81130c0a 0x140ed850f085a)))) (q (q (q (w 0x23c10181868043 0x1dc08f815102ee 0x282c101403380e6 0x185c4b340479276) (w 0x3340a740638a36 0xa0c1538121023e 0x46c466810d03fe 0x1abc038879f038a)) (q (w 0x6cc05d8bcd042a 0x1e843ce8707166e 0x4643a6800b000a 0x9ea032c243003e) (w 0x7144668647054a 0x4fc0d98bcd042a 0x1b6038879f0a36 0xef41c1837d02e5))) (q (q (w 0x68c03f872480eb 0x10040d9407f89c6 0x1d4478820900fe 0x145c347861b0762) (w 0x23b42ae82cf086a 0x17ac2ec866d116a 0xaac04285e70bd2 0x1e8403687a71292)) (q (w 0x14f4038879f0db2 0x19400287810e9a 0x286200fc00b003e 0x7c0058537007e) (w 0x884079808880cb 0x2404234406d800a 0xfc38d4075800a 0x1fe00f85370016))))) (q (q (q (q (w 0x2c2c18d84370005 0x57400d8883097e 0x1ec07b82150772 0x1a2041c2ab079e) (w 0x245401c89ff0736 0x1ac05880e3085a 0x341d6813107ce 0x157201cc00509f6)) (q (w 0x142c326866d1362 0x12e415585570922 0x1c840d280390e76 0x20c0d984e300ea) (w 0x1cf4547806d0d06 0x1cb437d803f0e86 0x1fc032853d0e66 0x90c29b800b003e))) (q (q (w 0x27bc21a84fc8073 0x245408988330162 0x11d42aa851d0d7e 0x8c0cd835f0192) (w 0x1960028637046e 0x1a648a80cf1289 0xfb420686f90d4a 0x15c11b815b00ca)) (q (w 0x97406a4065800a 0x10d42228517117e 0x3423a881b0aaa 0x8c0cd835f0192) (w 0xaac0098467046e 0x4e00282450f7e 0x1ae48a81130509 0x4c20686f90d66)))) (q (q (q (w 0x91411b87bf0556 0x25c0064013800a 0x245408980b113de 0x11d42aa851d0d7e) (w 0x8dc011835f0192 0x1ae2036c00508ce 0xfb420686f900d2 0x91411b800700da)) (q (w 0x66c0364007800a 0x17bc0ac893a80d3 0x2d0448a86290226 0x1c03483ed0df2) (w 0x4c1c38a0d0366 0x22ba003c005046e 0x19d412e89150b12 0x14742ae80610d7e))) (q (q (w 0xd7c23a85550a2e 0x4e00282ab046e 0x103437c806b0d55 0x1e34155849b0026) (w 0x119c08c8065000e 0x8dc02b8637048a 0x140058039003e 0x18622380a8800f)) (q (w 0x18406c81fd0be5 0xfb45a08623116a 0x28c06940618cd2 0x44c4198359008e) (w 0x1ce4216842911f2 0x1ae00282090df6 0xf4c51f84910aa9 0xe8c2838033008e))))))) (q (q (q (q (q (q (w 0x10d421b843b00d6 0x22c25c8b7d0cb6 0x1bec39c84670212 0x1843a182ab0fa2) (w 0x54415872d0e7a 0x2592035c733151e 0x28fc0e08491061e 0x11c06b83d3024a)) (q (w 0x10ec01083a30066 0x2df432d8435086e 0x1ce402e81090972 0x1843a182ab0df6) (w 0x1cc03b872d0e7a 0x20ac47081b309c6 0x863998a8f002a 0x1ac08483ed00bd))) (q (q (w 0x1d0c155802108ce 0x1cb4399873d00c2 0x1c00a81190a72 0x1e0058039003e) (w 0x136c24a89c90d05 0x1ccc1bc8a8f0712 0x1fa44fc40218002 0x1417f8307178e)) (q (w 0xfa41d28ab08067 0x4ea023c00507ce 0x2742e98803046e 0x409f81b300f6) (w 0x17600088410a6e 0x734357807d0d65 0x8c1f5840d05fe 0x3740678015046e)))) (q (q (q (w 0x6cc03d80c90022 0x1429b805d166e 0x1e9c2798b2c8023 0x994464405f8e9a) (w 0x17c09880650ade 0x24540298113039a 0x16c033846308ce 0x172411b8637048a)) (q (w 0x16a400a88350c76 0x440ab85390b4a 0x2cdc0d9800100f6 0x46002853700ba) (w 0x54355840d0045 0x8e06480dd019e 0x7140a989ad128d 0x24540298113039a))) (q (q (w 0x16c033846308ce 0x6cc11b8637048a 0x17e0028749166e 0x17c030c5390029) (w 0x17429b80110046 0x8e00086b48023 0x1fac21a89ab02a9 0x37c0ae861308ba)) (q (w 0xd0409f81b311c2 0xf9c17f83ad001a 0x1ccc4f0804707d2 0x17600280210002) (w 0x8c01f80c90486 0x17e00880010e6e 0x3d4182800f01dd 0x5040f183ad0bfa))))) (q (q (q (q (w 0xbfc189834b026a 0x183c1db80df06e6 0x5742d4845d08be 0x4fc0d988e114da) (w 0x1ce439983cf00ba 0x8c010853d007e 0x17c00880010e6e 0x15c40140238486)) (q (w 0x17600080110046 0x2cdc0d988e11055 0x15c00a805d0042 0x4439b87330046) (w 0x25ea008c0050002 0x401440218a3a 0x44011c035009a 0xd429c804c8023))) (q (q (w 0xb8202ec0870053 0x734488405f85fe 0x416c40658dee 0x914030406b8022) (w 0x18fa030c01110be 0x2d641f6806d89ee 0xf40578463133e 0x16c31b8237088a)) (q (w 0x4dc35d885f108e 0x71400080610dee 0x1400886f10dc2 0x14c37386eb04fe) (w 0x1ac59b81b30022 0x1962030c0050a6e 0x11fc1af406b85e6 0x1d6002842e80e7)))) (q (q (q (w 0x245203bc00511e9 0x144f0407d800a 0x20e00289c480ff 0x2bfa045c00512f9) (w 0x14416408d800a 0x24e0028b82811f 0x2d204bc00504ad 0x141e2409b800a)) (q (w 0x28e00283188143 0x12c2052c005133d 0x142ee40a7800a 0x2c600281b88153) (w 0xf2012c0050049 0x174c0304005800a 0x1860d081b2807b 0x194205ac1a30365))) (q (q (w 0x7bc55540bb83de 0x32e0f78bb48187 0x6ca050c1ef0141 0x7bc1c640d196d6) (w 0x2ae05581b281ab 0x8d206bc1ef03b9 0x7bc03240db83de 0x13601a804c80cb)) (q (w 0x436f80290079 0xe437040118022 0xf600887450e9a 0x17a071c011021d) (w 0x1c3a6405f8332 0x1e02076c0110e8a 0x81a078c7a1141a 0xacc0a540f385f2)))))) (q (q (q (q (q (w 0x91401740f58972 0x3b607686e081ef 0x12dc41381330be5 0x3e65e783b90bda) (w 0x191421a84b70835 0x36607c82a501b2 0x217a071c0e301d9 0x1a076c0110016)) (q (w 0x14e407b40f98022 0x3de076853704b6 0x1bac37880d90dcd 0x33c49d40ff8dc6) (w 0xfb420681130d4e 0x18dc2228069000a 0x1b8c1aa81830022 0x3b429b825b108a))) (q (q (w 0x443b080f700e2 0x1a401a884480d3 0x1bda034c01104b6 0x1a2081c011000e) (w 0x1b449040f981f2 0x118c009833507da 0x2df421a86370a22 0x3e45d389110dce)) (q (w 0x14dc03881030556 0x38c03480ed01ee 0x1b612d8539005e 0x4403680070de1) (w 0x44c0c5406d80d2 0x103437c86af00fa 0x1bac31b82370026 0x25243d388e5005e)))) (q (q (q (w 0x14dc12d801100da 0x3b403880f701c6 0x4e2e9802900d2 0x6a2014c2fb01e5) (w 0xfb451840698022 0x1f616581c280db 0x1cbc36f80390e6d 0x1cda01cc0130022)) (q (w 0x4439786df000e 0x17c1ba40078026 0x8dc098405f83ee 0x2b74415801501c7) (w 0x563ae876106aa 0x43409c804f0039 0xd040c480c500ea 0xeb4034800d015e))) (q (q (w 0x1d8456e87670262 0xa417e87e90eba 0x44371800b00e2 0x740d3896a803b) (w 0x8f4291805504b2 0x44371800b0072 0x7240ae8042803b 0x6c51f402987da)) (q (w 0x1a9c2c180288037 0x83400d83ed0402 0x1db425c87f50422 0x2b744158523003a) (w 0x1d941aa800b047a 0x1d9c371875d0ec2 0xe400886ff0ec6 0x2fc200ec071007a))))) (q (q (q (q (w 0xc2df82890506 0x4c1fd83ff0392 0x14a40914003842a 0x1fa43f383470006) (w 0x1a7c26983870092 0x22412c80550fbe 0x71c37a86f70216 0x50c0e28049042a)) (q (w 0x1bc437586ef070e 0x7c36d86ed0dce 0x4401c803d003a 0x18413b400380e2) (w 0x7c00a8766803b 0x50c00180070022 0x1bdc07f86f4800f 0x1bbc1c381c70092))) (q (q (w 0x1b8c37386f10dd6 0x50c00386e10dda 0xe00880710006 0x2c001803510b9) (w 0x39400e40078022 0x340558b668017 0x344005852501c2 0xd408b80b50b66)) (q (w 0xc04380110132 0x14d4026400b8026 0xbf200ec003002b 0x341b780210102) (w 0x74509827701c2 0x4c04380990676 0x7e0018011000e 0x10d42aa85171381)))) (q (q (q (w 0x9403a84990822 0xcd4315800d0252 0x19b447584a708c6 0x66426985c70c76) (w 0x24140e284b9003e 0x2c0878a1300e2 0xcec00e807d033a 0x4c0438099017e)) (q (w 0x4640018011000e 0xa003c2c10007 0x75c001400b857e 0x4e28a80028023) (w 0xa00ec12f0005 0x2ec001401f8256 0x9604580028043 0xa014c95b0005))) (q (q (w 0x2edc00140398c92 0x1365768002807b 0xa027c1910005 0x24c0014061811e) (w 0x1f6202800280d3 0xa040c09b0005 0x28400140878bb6 0x22e09380028113)) (q (w 0xa047c52b0005 0x254400140938146 0x28614d80028137 0xa051c0d50005) (w 0x2c4001407980f2 0x2be57b80028157 0xa058c0db0005 0x2400140b583da)))))))) (q (q (q (q (q (q (q (w 0xe05e80028013 0x2ee19a843500d1 0x1cda05ec0c70f05 0x211c2568539004e) (w 0x10c40584027805e 0x18d401881968163 0x50c01989ca8063 0x11a406586b48067)) (q (w 0x1f9a062c143017f 0x2e420f800d00c2 0xfc03f82f50066 0xce30980550e66) (w 0x1f3c0df80370e6d 0xcc064815703fe 0x1ce437d8215002e 0x14d401781430a5e))) (q (q (w 0x1cec39e87330d6a 0x5c058872e802f 0x14dc36f80c50286 0x5e0a1853711c2) (w 0x12443ef888500bd 0x8543fb82890bce 0x5e03880168067 0x1b0201bc11503f1)) (q (w 0x10fc19a843500d2 0x18a43098a791616 0x117421a806080ab 0x1fc023815d001a) (w 0x32429a802f075a 0x4c402a87eb14da 0x50c399803f151e 0xad432d403f8e7a)))) (q (q (q (w 0xfc39b4047842a 0x238403880bf0e86 0x5c29b86df0286 0xfb4382809a802f) (w 0x1c565403f9682 0xc05a800c800f 0x1560a180a30007 0x8403e84851731)) (q (w 0x15400b402181d6 0x534314405580e2 0x1e3c3c8803f00bf 0xfe10a807b0a6a) (w 0xaa030c5350efd 0xedc25d81b70636 0x117c22e838b09de 0xe1c31486550066))) (q (q (w 0x1edc3d787a5029a 0x73c10a807b0a5e 0x21c02c800c8057 0x10d4404808f00d2) (w 0xfb4041815d1616 0x1d841aa84b90036 0x43b686ff0eca 0x25200dc3cf00f6)) (q (w 0x17342e58491104e 0xe1c04d819903ee 0x20ea019c21500f6 0x1a610a888301ea) (w 0x195403481990135 0x1e743cf87a7029a 0x6c10a80330e0e 0x1ba00dc07b0a7a))))) (q (q (q (q (w 0x400d8523007e 0x69c18582e08037 0x1d402c808a8067 0x13fc2ad8435127e) (w 0x224006804d0156 0x124401987850f1a 0x190432a86750622 0x42438781112e)) (q (w 0x1140dd80868067 0x2143fb89030566 0x96c01985ef1092 0x1d743c687030f06) (w 0x1840a18001090e 0x1c40a180170036 0xac2cb401b80aa 0x50c00b801b0002))) (q (q (w 0x11f404d401b80e2 0xfb435989cb103a 0x1e843d5821d0392 0xac07486b28057) (w 0x10c3d5821d0392 0x11f44e5402b8f42 0xce206881d01d2 0x18a43f5810102ad)) (q (w 0xcc359805114ea 0x13c0d3800d0076 0x50c105820f0136 0x1efc3c3870b0f56) (w 0xee3d080010ece 0xa0c04d80330d65 0x179c16a82d70cce 0x534314802b0032)))) (q (q (q (w 0x1c2c3d581430076 0x43b387bf0f0e 0x6c138836b1316 0x660a1801700aa) (w 0x50c03780210005 0x6ec0224003802e 0x17bc42480870fee 0x11c32a82b30d76)) (q (w 0x1bdc25c84010772 0x1bac13f810b0006 0x1b9c37686db04b6 0x1b8c10a80710dde) (w 0x6437880170002 0x142001c1190286 0x5e30f820b041e 0x29c42dd819f006d))) (q (q (w 0x29b405680cd041e 0x1ec00b87cf02aa 0xa00cc0170fbe 0xad44174003802a) (w 0xc1c0614015887e 0xc0a184df08ce 0x8600180928037 0x1d743538355013d)) (q (w 0xfb41af402b8ec2 0xce06f845f05fe 0xc439806306aa 0x1f3c30f85a90c1e) (w 0x1d7439786e3129a 0xaa01bc1430d4e 0x1d8401b802f0232 0xae04c81430dc6)))))) (q (q (q (q (q (w 0xce00180330285 0x125448f8a3d0a21 0xcc1bc835509b6 0xc0158873108a) (w 0x16a430780710ec2 0x1b8c4a687cf0c3e 0x50c353875d0e5e 0x59c39b402b8132)) (q (w 0x2410a80d90d5e 0x50c03d800300c6 0x1d0454780488067 0x50c0198a0d10ea) (w 0x912019c0030012 0xcc42080378006 0xa5c3f480968067 0xe2410484f90d32))) (q (q (w 0x1adc054816706f2 0x136c02b809d046e 0xc031884100f6 0xcc03188750286) (w 0x2c8c54740338006 0x238439987371056 0xcc01788030a72 0xce01580990286)) (q (w 0xc0048a0d00ad 0x12c02b403b8286 0x50c00185490412 0x5c3e78812807f) (w 0x12c3d786b70e1e 0x205c02b807b0a66 0xc01d803f10ea 0x20439140178286)))) (q (q (q (w 0xe201dc65f016e 0x5c4208039846e 0xcc001802b0132 0xa0c0df8050802f) (w 0x1f3c3ec81ff0c3e 0x1a8c39b81570032 0x1bec39c88e10e66 0x34c2bb81090a72)) (q (w 0x1c40198017005e 0x5e01580990286 0xc0a1806301fd 0x2438489568033) (w 0xce00181431222 0x7c052806d0d75 0x82411b803b003a 0x6437b80330a92))) (q (q (w 0x264038800310c2 0x1b7c13e86eb0dce 0x211c00b869f0056 0x1f8200bc021002e) (w 0x4c200cc4010c4a 0x142401e402b80f6 0x3bc03b80d70916 0x12cc20a83e1065e)) (q (w 0x22411b801d011a 0x147c0a180010076 0x136c03c80370baa 0x1c4001801700de) (w 0x144421a81788067 0x1ec0018661066a 0x6d401840378286 0x30447680fb01fa))))) (q (q (q (q (w 0x17f42ff81410882 0x3c01b81fb060a 0x1e743d3894907da 0x234366800d068e) (w 0x7c00e80670262 0x22402d82370226 0x19b429e80010076 0x22d42d385990b4a)) (q (w 0x29b42d485c90082 0x136c00483cf00a6 0x1c40a1807b00de 0x3e00180170066) (w 0x13b431a82110925 0xe1c2858bf3035e 0x16a445a8909017a 0x33c53687cf0c3e))) (q (q (w 0x33c00740318972 0x3e00b800103b2 0x54c36483ed07f9 0x8dc089801f011a) (w 0xc0a1803b0112 0x1e3403880170002 0x43c081d90066 0x3e00780cf002e)) (q (w 0x50c03d800301c5 0x5c00081d9006f 0x3c35586b30d5e 0x2702007c06f09b6) (w 0x19b4196858300d6 0x118431081e50422 0x10fc5a0894f16fa 0x7c04686bb07da)))) (q (q (q (w 0x4044803b046e 0xc29e8143002e 0x1bdc37786ed0db6 0x1b9c1c380710066) (w 0x1bac00b8001108e 0xcc0a180650de2 0x5c03784db00e2 0x27c02b802e8077)) (q (w 0x1cdc0018143070e 0xf639986a30e7a 0x426d803b001e 0xc2007c01700de) (w 0x424088170a66 0xc401b86ae8063 0x14c00181190012 0x44018143002e))) (q (q (w 0x5c00780710066 0x3c00b80011082 0x5c08c8001007a 0x3c00b800110c2) (w 0x2b0a007c0170046 0x6c00682fd0022 0x119c01680b30bf6 0xe2008c4df0006)) (q (w 0x1200bc8450006 0x1600f8003088a 0x1e3200dc02b0285 0x1e14481893f105e) (w 0xc11b80090036 0x3c40ec80070286 0x9ba004c1190286 0x7e03d8bc50176))))))) (q (q (q (q (w 0x26004800503b1 0x4b4012835b08a1 0x8dc04884a50026 0xc117800f0302) (w 0x1c400480168027 0x1b0400f87328013 0x6200bc143002a 0x1d0c00b83d3151e)) (q (w 0x50c39d873d000e 0x4640018057005e 0x1c400487370e5e 0xc07f8142800f) (w 0x1435d4009800e 0x2437b8015108e 0x1bac37181430de2 0x46403880070dde))) (q (q (w 0x8dc00d875c800b 0xfcc19940078006 0x50c003802f01ba 0x1e3b087670ed6) (w 0x1c1298a0d1081 0x41a003c0050286 0x85439c88e100be 0xc02b802f0e7a)) (q (w 0x1d0439b872f0286 0x218408c8007000a 0x174002c021000a 0x284c00580a0800f) (w 0x1419d800f04e6 0x160018007047e 0xc00e86530051 0x86a003c00500f2)))) (q (q (q (w 0x1c006800981ce 0x3c0a18089046e 0x1e400080030022 0x1cc0094007800a) (w 0xc50e806f081a 0x1e0038005001e 0x3c0028185015d 0x1400080268017)) (q (w 0x2c0388023000e 0x2102003c0050232 0x3400e8481014e 0x3c01a82370012) (w 0x2b1403880890002 0x46400584ad0286 0x200c0038003000a 0x28001000e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h79 h86 h90 h92 h95 h97 h103 h109 h112 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568945 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1178,Z2242,Z3651⟩,⟨(R (R Z348 u79 79) u103 103),Z1404,(R u115 Z2633 115),Z3900⟩,⟨Z596,Z1751,(R u59 Z2916 59),Z3989⟩,⟨Z815,Z2016,Z3327,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z117 65),Z1202,(R u109 Z2311 109),Z3759⟩,⟨Z403,(R (R Z1497 u95 95) u125 125),Z2710,Z3922⟩,⟨Z632,(R u98 Z1826 98),Z2997,Z4026⟩,⟨Z960,(R (R Z2062 u103 103) u112 112),Z3456,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R u90 Z1268 90),Z2348,Z3809⟩,⟨Z472,(R u90 Z1533 90),Z2768,Z3944⟩,⟨Z695,(R u109 Z1887 109),(R u59 Z3074 59),Z4048⟩,⟨Z1032,(R u34 Z2137 34),Z3517,Z4165⟩⟩,⟨⟨Z275,(R u59 Z1350 59),(R Z2461 u64 64),Z3856⟩,⟨Z541,(R (R Z1656 u95 95) u128 128),(R u127 Z2847 127),(R Z3965 u79 79)⟩,⟨Z780,(R u98 Z1942 98),(R (R Z3201 u61 61) u64 64),(R Z4070 u112 112)⟩,⟨(R u18 Z1077 18),Z2205,Z3596,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,Z2257,Z3670⟩,⟨Z369,(R Z1418 u26 26),(R (R u115 Z2642 115) u123 123),Z3904⟩,⟨Z613,(R u115 Z1782 115),Z2947,Z4007⟩,⟨(R (R Z826 u79 79) u112 112),Z2020,Z3339,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1228,(R (R u109 Z2323 109) u125 125),Z3764⟩,⟨(R u1 Z408 1),Z1503,(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨(R u109 Z653 109),(R u98 Z1836 98),(R u90 Z3004 90),Z4032⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2096 109),Z3464,Z4143⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R u109 Z2364 109),Z3823⟩,⟨Z512,Z1542,Z2781,(R Z3949 u103 103)⟩,⟨Z720,(R u34 Z1906 34),(R u59 Z3081 59),(R Z4053 u103 103)⟩,⟨Z1043,(R u98 Z2154 98),Z3540,Z1043⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u59 Z1361 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3868⟩,⟨Z548,(R u34 (R u1 Z1669 1) 34),(R (R Z2881 u55 55) u64 64),(R Z3970 u79 79)⟩,⟨Z784,(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z4076⟩,⟨(R u18 Z1089 18),(R Z2221 u123 123),Z3615,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1189,Z2269,Z3686⟩,⟨Z382,(R (R Z1470 u31 31) u61 61),Z2647,Z3910⟩,⟨(R Z617 u92 92),(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,Z3395,Z4116⟩⟩,⟨⟨Z158,(R (R Z1234 u84 84) u86 86),(R (R u109 Z2327 109) u125 125),Z3793⟩,⟨(R u65 Z443 65),Z1514,(R Z2748 u125 125),Z3935⟩,⟨(R Z665 u79 79),(R u98 Z1840 98),(R u63 (R u59 Z3024 59) 63),Z4036⟩,⟨(R u18 Z982 18),(R u109 Z2109 109),Z3489,Z4151⟩⟩,⟨⟨(R u65 Z232 65),(R u90 (R u82 Z1323 82) 90),(R Z2381 u112 112),Z3830⟩,⟨Z519,(R (R Z1628 u31 31) u64 64),(R (R Z2801 u86 86) u114 114),Z3956⟩,⟨Z735,(R u34 Z1918 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4060⟩,⟨Z1063,(R u59 Z2178 59),Z3560,Z1063⟩⟩,⟨⟨Z310,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3877⟩,⟨(R Z560 u79 79),(R u34 Z1719 34),Z2889,(R Z3977 u79 79)⟩,⟨Z790,(R (R Z1979 u47 47) u55 55),(R u127 Z3260 127),Z4081⟩,⟨(R Z1150 u31 31),Z2228,Z3620,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1196,(R u109 Z2304 109),Z3726⟩,⟨Z399,Z1490,(R u115 Z2681 115),Z3916⟩,⟨Z621,(R u34 Z1811 34),(R Z2989 u26 26),Z4020⟩,⟨Z917,Z2056,Z3434,Z4122⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1259 u26 26),Z2342,Z3801⟩,⟨(R u65 Z450 65),(R u90 Z1527 90),Z2755,Z3939⟩,⟨Z681,Z1868,(R u63 (R u59 Z3037 59) 63),Z4042⟩,⟨(R u18 Z986 18),(R u34 Z2131 34),Z3496,Z4161⟩⟩,⟨⟨(R u65 Z239 65),(R (R u90 Z1337 90) u92 92),(R (R Z2456 u47 47) u64 64),Z3849⟩,⟨Z529,Z1646,(R u127 Z2834 127),Z3960⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1932 98),Z3177,Z4064⟩,⟨(R (R Z1070 u81 81) u86 86),Z2197,Z3589,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z319,(R (R Z1393 u95 95) u123 123),(R u115 Z2626 115),Z3895⟩,⟨Z585,(R u98 Z1736 98),(R Z2909 u128 128),Z3981⟩,⟨Z795,Z2011,Z3319,Z4097⟩,⟨(R (R Z1155 u31 31) u55 55),Z2235,Z3639,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1179 u95 95),Z2247,Z3661⟩,⟨(R (R Z352 u79 79) u103 103),Z1411,(R u115 Z2636 115),Z3901⟩,⟨Z598,Z1764,Z2921,(R Z3993 u103 103)⟩,⟨Z817,Z2017,Z3328,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z118 65),Z1216,(R u109 Z2313 109),Z3761⟩,⟨Z404,(R (R Z1499 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨(R Z643 u45 45),(R u98 Z1827 98),(R u90 Z2998 90),Z4029⟩,⟨(R u115 Z961 115),Z2064,Z3460,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),(R u90 Z1271 90),(R u109 Z2361 109),Z3813⟩,⟨Z486,Z1536,Z2776,Z3945⟩,⟨Z702,(R u109 Z1898 109),(R u59 Z3075 59),Z4049⟩,⟨Z1037,(R u98 Z2145 98),Z3521,Z4166⟩⟩,⟨⟨Z277,(R u59 Z1351 59),Z2488,Z3857⟩,⟨Z542,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u127 (R u115 Z2850 115) 127),(R Z3966 u79 79)⟩,⟨Z781,(R u98 Z1943 98),Z3221,Z4071⟩,⟨(R u18 Z1081 18),Z2211,Z3602,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1184,Z2258,Z3680⟩,⟨Z375,Z1447,(R (R u115 Z2644 115) u123 123),(R Z3906 u103 103)⟩,⟨(R Z614 u92 92),(R u115 Z1792 115),Z2948,Z4009⟩,⟨(R (R Z827 u79 79) u112 112),Z2021,Z3341,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1229 u84 84) u86 86),(R u109 Z2324 109),Z3765⟩,⟨(R u1 Z411 1),Z1504,Z2733,(R Z3928 u103 103)⟩,⟨(R u109 Z654 109),(R u98 Z1837 98),(R u90 Z3007 90),Z4033⟩,⟨(R u18 Z972 18),(R u109 Z2102 109),Z3465,Z4145⟩⟩,⟨⟨(R u65 Z226 65),Z1280,(R u109 Z2365 109),Z3826⟩,⟨Z513,(R u90 Z1545 90),Z2782,Z3950⟩,⟨Z722,(R u34 Z1910 34),Z3091,Z4054⟩,⟨Z1044,(R u98 Z2157 98),Z3542,Z1044⟩⟩,⟨⟨Z300,(R Z1362 u31 31),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z554,(R u34 Z1714 34),(R Z2882 u55 55),(R (R Z3972 u79 79) u112 112)⟩,⟨Z785,(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),Z4077⟩,⟨(R u18 Z1093 18),(R Z2222 u123 123),Z3617,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1190,(R Z2271 u112 112),Z3688⟩,⟨Z391,(R (R Z1471 u31 31) u61 61),(R Z2671 u51 51),Z3913⟩,⟨Z618,(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,Z3397,Z4119⟩⟩,⟨⟨Z172,Z1235,(R (R u109 Z2328 109) u125 125),Z3794⟩,⟨(R u65 Z446 65),Z1515,(R Z2750 u125 125),Z3936⟩,⟨Z671,(R u98 Z1841 98),(R u63 (R u59 Z3025 59) 63),(R Z4038 u103 103)⟩,⟨(R u18 Z983 18),(R Z2114 u97 97),Z3491,Z4158⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1331 82) 90),(R u127 (R u109 Z2420 109) 127),Z3831⟩,⟨Z522,(R (R Z1629 u31 31) u64 64),(R (R Z2802 u86 86) u114 114),Z3957⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1922 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4061⟩,⟨Z1064,(R u59 Z2180 59),Z3561,Z1064⟩⟩,⟨⟨Z315,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u115 Z2621 115),Z3878⟩,⟨(R Z564 u79 79),(R u34 Z1720 34),Z2898,(R Z3978 u79 79)⟩,⟨Z791,(R (R Z1982 u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4085 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2229,Z3632,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1197,(R u109 Z2306 109),Z3729⟩,⟨Z400,(R Z1494 u95 95),Z2690,Z3917⟩,⟨Z624,(R u34 Z1813 34),Z2992,(R Z4022 u103 103)⟩,⟨Z922,(R (R Z2058 u103 103) u112 112),Z3439,Z4123⟩⟩,⟨⟨Z194,(R u90 Z1262 90),Z2343,Z3803⟩,⟨(R u65 Z452 65),Z1529,Z2756,(R Z3940 u79 79)⟩,⟨Z690,(R Z1874 u45 45),(R u59 (R Z3042 u51 51) 59),Z4045⟩,⟨Z1023,(R u34 Z2132 34),Z3498,Z4162⟩⟩,⟨⟨Z249,Z1341,(R (R Z2458 u47 47) u64 64),Z3850⟩,⟨Z530,(R (R Z1653 u92 92) u95 95),(R u127 (R u115 Z2837 115) 127),(R Z3961 u79 79)⟩,⟨Z777,(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z4065⟩,⟨(R (R Z1071 u81 81) u86 86),Z2198,Z3591,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨Z320,Z1399,(R u115 Z2627 115),Z3896⟩,⟨Z587,(R u98 Z1739 98),(R Z2910 u128 128),Z3983⟩,⟨Z796,Z2013,Z3321,Z4099⟩,⟨Z1158,Z2236,Z3641,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1180 u95 95),Z2252,Z3663⟩,⟨Z353,Z1412,(R u115 Z2639 115),Z3902⟩,⟨Z600,(R Z1770 u51 51),(R u59 Z2927 59),Z3995⟩,⟨Z820,Z2018,Z3335,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),Z1217,(R u109 Z2315 109),Z3762⟩,⟨Z405,Z1500,(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R u109 Z651 109),(R u98 Z1828 98),(R u90 Z3001 90),Z4030⟩,⟨(R u115 Z962 115),(R u109 Z2091 109),Z3462,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1273,(R u109 Z2362 109),Z3816⟩,⟨(R u90 Z497 90),(R u90 Z1538 90),Z2778,Z3946⟩,⟨Z718,(R (R Z1901 u97 97) u103 103),(R u59 Z3079 59),Z4050⟩,⟨Z1038,(R u98 Z2148 98),Z3536,Z4167⟩⟩,⟨⟨Z288,(R u59 Z1356 59),(R Z2512 u51 51),Z3861⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),Z2859,(R Z3967 u79 79)⟩,⟨Z782,(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),Z4074⟩,⟨(R u18 Z1087 18),(R Z2217 u123 123),Z3613,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1186,Z2259,Z3682⟩,⟨Z377,Z1455,(R (R u115 Z2645 115) u123 123),Z3907⟩,⟨(R Z615 u92 92),(R (R Z1794 u97 97) u103 103),Z2958,Z4011⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,Z3373,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1230 u84 84) u86 86),(R (R u109 Z2325 109) u125 125),Z3773⟩,⟨(R u1 Z417 1),Z1509,Z2736,Z3929⟩,⟨(R u109 Z663 109),(R u98 Z1838 98),(R u90 Z3010 90),Z4034⟩,⟨(R u18 Z974 18),(R u109 Z2103 109),Z3467,Z4147⟩⟩,⟨⟨(R u65 Z227 65),(R u90 (R u82 Z1319 82) 90),Z2374,Z3827⟩,⟨Z517,Z1606,Z2787,(R Z3952 u112 112)⟩,⟨Z723,(R u34 Z1911 34),Z3111,(R Z4056 u112 112)⟩,⟨Z1046,(R u98 Z2160 98),Z3543,Z1046⟩⟩,⟨⟨Z308,Z1381,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z558,(R u34 Z1715 34),(R (R Z2883 u55 55) u64 64),(R Z3973 u79 79)⟩,⟨Z786,Z1955,(R Z3228 u125 125),Z4078⟩,⟨(R u18 Z1094 18),Z2223,Z3618,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1191,(R Z2275 u112 112),Z3716⟩,⟨Z395,(R (R Z1473 u31 31) u61 61),(R u115 Z2678 115),Z3914⟩,⟨Z619,(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨(R u18 Z890 18),Z2031,Z3399,Z4120⟩⟩,⟨⟨Z185,Z1247,Z2329,Z3799⟩,⟨(R u65 Z447 65),Z1516,(R Z2752 u125 125),Z3937⟩,⟨Z677,Z1852,(R u63 (R u59 Z3030 59) 63),Z4039⟩,⟨(R u18 Z984 18),Z2117,Z3493,Z4159⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1332 82) 90),Z2446,Z3832⟩,⟨Z524,(R (R Z1630 u31 31) u64 64),(R (R Z2804 u86 86) u114 114),Z3958⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1923 34),(R (R Z3121 u92 92) u123 123),Z4062⟩,⟨Z1065,(R u59 Z2190 59),Z3572,Z1065⟩⟩,⟨⟨Z316,(R (R Z1391 u92 92) u123 123),(R u115 Z2623 115),Z3879⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R Z2906 u128 128),(R Z3979 u79 79)⟩,⟨Z792,(R (R Z1983 u47 47) u55 55),Z3317,Z4093⟩,⟨(R (R Z1153 u31 31) u55 55),Z2230,Z3633,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1199,(R u109 Z2307 109),Z3756⟩,⟨Z401,(R (R Z1495 u95 95) u125 125),(R (R Z2699 u84 84) u114 114),Z3918⟩,⟨Z626,(R u34 Z1814 34),Z2994,Z4023⟩,⟨Z934,(R (R Z2059 u103 103) u112 112),Z3446,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),(R u90 Z1264 90),Z2344,Z3806⟩,⟨Z455,Z1530,Z2757,Z3941⟩,⟨Z692,(R Z1877 u45 45),Z3071,Z4046⟩,⟨Z1025,(R u34 Z2134 34),Z3500,Z4163⟩⟩,⟨⟨Z261,(R u59 Z1345 59),(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨Z531,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u127 Z2841 127),(R Z3963 u79 79)⟩,⟨Z778,(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),(R Z4067 u103 103)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2200,Z3594,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z329,Z1400,(R u115 Z2630 115),(R Z3897 u79 79)⟩,⟨Z588,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2912,Z3985⟩,⟨Z797,Z2014,Z3323,Z4101⟩,⟨Z1161,Z2240,Z3644,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1181 u95 95),Z2253,Z3665⟩,⟨Z357,Z1413,(R (R u115 Z2641 115) u123 123),Z3903⟩,⟨(R Z612 u92 92),(R u115 Z1780 115),Z2946,(R Z3999 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),Z2019,Z3337,(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z1218,(R u109 Z2320 109),Z3763⟩,⟨Z406,Z1502,(R (R Z2724 u55 55) u61 61),Z3925⟩,⟨Z652,(R u98 Z1829 98),Z3003,Z4031⟩,⟨(R u115 Z963 115),Z2093,Z3463,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1274,(R u109 Z2363 109),Z3817⟩,⟨Z498,(R u90 Z1539 90),Z2779,Z3947⟩,⟨Z719,Z1905,(R u59 Z3080 59),Z4051⟩,⟨Z1039,(R u98 Z2151 98),Z3538,Z1039⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u59 Z1357 59),(R u115 Z2525 115),Z3866⟩,⟨Z547,(R u34 (R u1 Z1666 1) 34),(R (R Z2880 u55 55) u64 64),(R (R Z3969 u79 79) u103 103)⟩,⟨Z783,(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4075⟩,⟨(R u18 Z1088 18),(R Z2219 u123 123),Z3614,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨Z88,Z1187,Z2265,Z3684⟩,⟨Z378,(R (R Z1469 u31 31) u61 61),(R (R u115 Z2646 115) u123 123),(R Z3909 u112 112)⟩,⟨(R Z616 u92 92),Z1799,(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,Z3380,(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1231 u84 84) u86 86),(R (R u109 Z2326 109) u125 125),Z3774⟩,⟨(R u1 Z423 1),Z1510,(R Z2747 u125 125),(R Z3931 u112 112)⟩,⟨(R u109 Z664 109),(R u98 Z1839 98),(R u63 (R u59 Z3019 59) 63),Z4035⟩,⟨(R u18 Z981 18),Z2106,Z3488,Z4149⟩⟩,⟨⟨(R u65 Z231 65),(R u90 (R u82 Z1322 82) 90),Z2375,Z3829⟩,⟨Z518,Z1617,Z2793,Z3953⟩,⟨Z726,(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128),Z4057⟩,⟨Z1048,Z2170,Z3553,Z1048⟩⟩,⟨⟨Z309,(R (R Z1388 u92 92) u95 95),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R Z559 u79 79),(R u34 Z1716 34),(R (R Z2884 u55 55) u64 64),(R Z3976 u79 79)⟩,⟨Z787,Z1962,(R Z3229 u128 128),(R Z4079 u103 103)⟩,⟨Z1129,Z2224,Z3619,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1192,(R u109 Z2303 109),Z3725⟩,⟨Z396,Z1479,(R u115 Z2679 115),Z3915⟩,⟨Z620,(R u34 Z1810 34),Z2965,Z4019⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2053,Z3422,Z4121⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1248,Z2341,Z3800⟩,⟨(R u65 Z449 65),(R Z1525 u26 26),Z2753,Z3938⟩,⟨Z679,Z1855,(R u63 (R u59 Z3031 59) 63),(R Z4041 u112 112)⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3495,Z4160⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1334 82) 90),Z2450,Z3848⟩,⟨Z525,(R (R Z1631 u31 31) u64 64),(R (R Z2805 u86 86) u114 114),Z3959⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1924 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4063⟩,⟨Z1069,(R Z2192 u47 47),Z3582,Z1069⟩⟩,⟨⟨Z318,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u115 Z2624 115),Z3881⟩,⟨Z575,(R u98 Z1735 98),(R Z2907 u128 128),(R Z3980 u79 79)⟩,⟨Z793,(R (R Z1984 u47 47) u55 55),Z3318,Z4095⟩,⟨(R (R Z1154 u31 31) u55 55),Z2233,Z3637,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1200,(R u109 Z2309 109),Z3758⟩,⟨Z402,(R (R Z1496 u95 95) u125 125),Z2700,(R Z3919 u79 79)⟩,⟨Z630,(R u34 Z1815 34),(R u90 Z2995 90),(R Z4025 u112 112)⟩,⟨(R Z941 u51 51),(R (R Z2061 u103 103) u112 112),Z3452,(R Z4136 u112 112)⟩⟩,⟨⟨(R u1 Z201 1),(R u90 Z1265 90),Z2345,Z3808⟩,⟨Z459,(R u90 Z1532 90),Z2767,Z3943⟩,⟨Z694,(R u109 Z1886 109),(R u59 Z3073 59),Z4047⟩,⟨Z1027,(R u34 Z2135 34),Z3506,Z4164⟩⟩,⟨⟨(R Z272 u2 2),Z1349,(R (R Z2460 u47 47) u64 64),Z3855⟩,⟨Z536,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u127 (R u115 Z2843 115) 127),(R Z3964 u79 79)⟩,⟨Z779,(R u98 Z1938 98),(R (R Z3200 u61 61) u64 64),Z4068⟩,⟨(R (R Z1074 u81 81) u86 86),Z2203,Z3595,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z332,Z1401,(R u115 Z2632 115),Z3898⟩,⟨Z590,Z1746,(R u59 Z2914 59),Z3987⟩,⟨Z814,Z2015,Z3325,(R Z4103 u103 103)⟩,⟨(R Z1177 u95 95),Z2241,Z3649,(R Z1177 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
