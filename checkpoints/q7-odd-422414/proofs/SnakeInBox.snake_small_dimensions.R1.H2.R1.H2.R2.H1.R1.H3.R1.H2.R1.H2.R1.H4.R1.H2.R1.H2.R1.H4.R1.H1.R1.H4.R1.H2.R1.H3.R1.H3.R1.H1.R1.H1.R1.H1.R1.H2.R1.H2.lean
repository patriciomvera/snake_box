import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076050 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62125695688745) (lf 15705358563) (lf 3375485)) (node (lf 6493974569610265067656) (lf 31339772715033) (lf 1974385) (lf 6493974569610265067656)) (node (lf 32437539397643) (lf 7047028807) (lf 14020102025498287898684) (lf 32437539397643)) (node (lf 1035923583082487942) (lf 14832804051) (lf 3342661) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 102816619602099) (lf 66528037642343) (lf 131951059927056)) (node (lf 12013723795) (lf 33539064487979) (lf 1666395641519685682) (lf 12013723795)) (node (lf 121506572230805) (lf 7181262859) (lf 3187075) (lf 121506572230805)) (node (lf 8560118009301034123400) (lf 1777753) (lf 3490139) (lf 8560118009301034123400))) (node (node (lf 11476770955) (lf 7852204085) (lf 1080992019110232232) (lf 1425454)) (node (lf 1677910035) (lf 68723570860061) (lf 68727597867093) (lf 1677910035)) (node (lf 87971266216078) (lf 5436432455) (lf 3326241) (lf 87971266216078)) (node (lf 1053937981860438154) (lf 190221686292506) (lf 3506535) (lf 1053937981860438154))) (node (node (lf 918828892453707914) (lf 34638307581975) (lf 68726792478797) (lf 1884262)) (node (lf 84122774184073) (lf 4228309039) (lf 2039929) (lf 84122774184073)) (node (lf 12081004712) (lf 132505178579089) (lf 3473719) (lf 12081004712)) (node (lf 1433647) (lf 138553297830044) (lf 3506545) (lf 1433647)))) (node (node (node (lf 9799024774) (lf 132503030849709) (lf 1612345848116297798) (lf 3506557)) (node (lf 7674638256168252833928) (lf 66524279021593) (lf 13577380161131920359472) (lf 7674638256168252833928)) (node (lf 3959644171) (lf 13490512009) (lf 139104597409980) (lf 3959644171)) (node (lf 7046832169) (lf 16443449557) (lf 3457359) (lf 7046832169))) (node (node (lf 84122371432583) (lf 133603213615283) (lf 66528037642313) (lf 126454038577176)) (node (lf 14161436819) (lf 11584834534455803985946) (lf 133605898215603) (lf 14161436819)) (node (lf 8117288054694580748428) (lf 1679437) (lf 3326211) (lf 8117288054694580748428)) (node (lf 10994520702001000833034) (lf 729113) (lf 3440993) (lf 10994520702001000833034))) (node (node (lf 13624270987) (lf 12148170901) (lf 1630362445917470794) (lf 126456051843126)) (node (lf 3691175943) (lf 103916399665309) (lf 136905641320661) (lf 3691175943)) (node (lf 2214830097) (lf 183623811153934) (lf 3326247) (lf 2214830097)) (node (lf 7315267629) (lf 761941) (lf 3391851) (lf 7315267629))) (node (node (lf 3154255887) (lf 11437260579116744491030) (lf 132507057873101) (lf 2031736)) (node (lf 119307280507017) (lf 1745097) (lf 13872528070709319761976) (lf 119307280507017)) (node (lf 56628540137479) (lf 1728595) (lf 3391803) (lf 56628540137479)) (node (lf 11142112670088899641358) (lf 8657772625) (lf 3473779) (lf 11142112670088899641358)))) (node (node (node (lf 2617434119) (lf 132503030833297) (lf 128108608643239) (lf 3441023)) (node (lf 5570224147) (lf 136901614297257) (lf 132506990739632) (lf 5570224147)) (node (lf 12550643867) (lf 15638143177) (lf 1056831) (lf 12550643867)) (node (lf 11342766217) (lf 16443416725) (lf 3424599) (lf 11342766217))) (node (node (lf 110512261177481) (lf 133602945163411) (lf 136905372803303) (lf 100066027552796)) (node (lf 86321931657363) (lf 102816351084699) (lf 1099011914909499570) (lf 86321931657363)) (node (lf 8117414157133615890572) (lf 15906480331) (lf 3514795) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 136903762026649) (lf 3539297) (lf 102815948431499))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 130307900334251) (lf 138550679928886)) (node (lf 10268893319) (lf 139100906021021) (lf 134706483601589) (lf 10268893319)) (node (lf 10805813393) (lf 663629) (lf 3457327) (lf 10805813393)) (node (lf 11611234445) (lf 8389369885) (lf 3539307) (lf 11611234445))) (node (node (lf 96216999387275) (lf 100617327796375) (lf 130307900154029) (lf 136354877866086)) (node (lf 7969714099905612644488) (lf 598087) (lf 136905574121688) (lf 7969714099905612644488)) (node (lf 127005338443943) (lf 679955) (lf 3522875) (lf 127005338443943)) (node (lf 97318524477583) (lf 1585337443753263136) (lf 3252619) (lf 97318524477583)))) (node (node (node (lf 13355786375) (lf 1466419) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 10403094675) (lf 833265998702641304) (lf 1990771) (lf 10403094675)) (node (lf 12550627467) (lf 630859) (lf 1056893) (lf 12550627467)) (node (lf 15637815465) (lf 188022394601542) (lf 3359067) (lf 15637815465))) (node (node (lf 1812062219) (lf 1089973376486105234) (lf 136904835915945) (lf 128653330300956)) (node (lf 117110136316053) (lf 102816283967642) (lf 68727597867123) (lf 117110136316053)) (node (lf 1319055) (lf 14027432077) (lf 3162391) (lf 1319055)) (node (lf 129205167055019) (lf 136354006204568) (lf 3359079) (lf 129205167055019))) (node (node (lf 95118293049483) (lf 9002857885867424759956) (lf 129207784521898) (lf 131953878499386)) (node (lf 12282159239) (lf 1135011022429913260) (lf 139104664330421) (lf 12282159239)) (node (lf 160532187676712) (lf 7583965201) (lf 3309875) (lf 160532187676712)) (node (lf 15906250925) (lf 139103053652125) (lf 3408241) (lf 15906250925))) (node (node (lf 11745222795) (lf 101167352037526) (lf 139104127393965) (lf 138554169589866)) (node (lf 7969822190145161560200) (lf 6912794631) (lf 2072701) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 14228807826) (lf 3350935) (lf 127005875364007)) (node (lf 96768768655502) (lf 63229100089443) (lf 3449251) (lf 96768768655502))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 16242229475) (lf 3391869)) (node (lf 7674638247921714299016) (lf 66524279136297) (lf 62129722695729) (lf 7674638247921714299016)) (node (lf 1946378251) (lf 14027399367) (lf 139104664395965) (lf 1946378251)) (node (lf 1035927981128999046) (lf 16443416787) (lf 3359055) (lf 1035927981128999046))) (node (node (lf 13355901063) (lf 100617462112403) (lf 62129454243913) (lf 136349106503696)) (node (lf 14161207443) (lf 33539064422427) (lf 1666395090623021106) (lf 14161207443)) (node (lf 121508719763613) (lf 7181262859) (lf 3195139) (lf 121508719763613)) (node (lf 1400875) (lf 729173) (lf 3318163) (lf 1400875))) (node (node (lf 13624254603) (lf 7852171285) (lf 1117020816129196200) (lf 133052584837166)) (node (lf 1677910023) (lf 68723570810909) (lf 13724936101522781667380) (lf 1677910023)) (node (lf 1318945) (lf 5436432399) (lf 3260709) (lf 1318945)) (node (lf 1053944578930204810) (lf 190221686226970) (lf 3539303) (lf 1053944578930204810))) (node (node (lf 1171471) (lf 11437260579666835947558) (lf 68727060930637) (lf 1917034)) (node (lf 119307280507029) (lf 1432179320012849198) (lf 13872528070710125199448) (lf 119307280507029)) (node (lf 1368103) (lf 132505178546321) (lf 3506487) (lf 1368103)) (node (lf 26941189349391) (lf 6241853521) (lf 3359091) (lf 26941189349391)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 1612345848116297766) (lf 3359103)) (node (lf 1204243) (lf 101717107974297) (lf 132507057856689) (lf 1204243)) (node (lf 10404224881745549475850) (lf 14564335817) (lf 139104597278908) (lf 10404224881745549475850)) (node (lf 7046897705) (lf 14564368533) (lf 3490127) (lf 7046897705))) (node (node (lf 92919001325703) (lf 133602810945683) (lf 66528037642281) (lf 131951596797976)) (node (lf 7748434236364146507923) (lf 11584834533905444192282) (lf 134156727894226) (lf 7748434236364146507923)) (node (lf 8117414157133615939732) (lf 7315497035) (lf 3350935) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 8120901657) (lf 3473761) (lf 102816082665643))) (node (node (lf 11476885643) (lf 16443154611) (lf 1630362445917470762) (lf 128655075131446)) (node (lf 10256632912558071889926) (lf 139100906021045) (lf 136905641320629) (lf 10256632912558071889926)) (node (lf 2214797329) (lf 183623811121166) (lf 3162411) (lf 2214797329)) (node (lf 7315365933) (lf 761933) (lf 3441003) (lf 7315365933))) (node (node (lf 3154239499) (lf 101717107957927) (lf 132507057873069) (lf 2064508)) (node (lf 101715631349897) (lf 1745101) (lf 136905641238745) (lf 101715631349897)) (node (lf 10846928735012546469894) (lf 696403) (lf 3440955) (lf 10846928735012546469894)) (node (lf 11142112669538808283150) (lf 1585337443753328720) (lf 3506547) (lf 11142112669538808283150)))) (node (node (node (lf 4764917767) (lf 132503030800529) (lf 128108608413863) (lf 3473791)) (node (lf 3422773267) (lf 136901614297241) (lf 1085497268139327664) (lf 3422773267)) (node (lf 102814874558611) (lf 14564270217) (lf 25636634686) (lf 102814874558611)) (node (lf 15637749927) (lf 5973368903) (lf 3473751) (lf 15637749927))) (node (node (lf 900812294115631238) (lf 133603213598867) (lf 132506789404873) (lf 102265050841116)) (node (lf 99516071190675) (lf 103366643826858) (lf 1099011914909499570) (lf 99516071190675)) (node (lf 10805797007) (lf 13758980237) (lf 3547567) (lf 10805797007)) (node (lf 129205167038635) (lf 136903761928345) (lf 3162467) (lf 129205167038635))) (node (node (lf 15944059559947) (lf 12685058197) (lf 129758144512202) (lf 1523770)) (node (lf 12282175639) (lf 139100905971869) (lf 139104933028053) (lf 12282175639)) (node (lf 10805780625) (lf 663625) (lf 3506479) (lf 10805780625)) (node (lf 15906218155) (lf 8389369941) (lf 3342701) (lf 15906218155))) (node (node (lf 9731956871) (lf 828762948696850582) (lf 139104396091597) (lf 138553901154406)) (node (lf 7969822190145161576596) (lf 6912811079) (lf 136905574121656) (lf 7969822190145161576596)) (node (lf 100616656707719) (lf 7718199315) (lf 3277117) (lf 100616656707719)) (node (lf 96218744414351) (lf 1585337443484827680) (lf 3375481) (lf 96218744414351)))) (node (node (node (lf 10134610055) (lf 32439284441139) (lf 127558852591782) (lf 85771570872336)) (node (lf 12013707411) (lf 1116994424628740264) (lf 64329148555347) (lf 12013707411)) (node (lf 837755303000948874) (lf 7181279307) (lf 1056889) (lf 837755303000948874)) (node (lf 12416524425) (lf 188022394601494) (lf 3391835) (lf 12416524425))) (node (node (lf 5033287691) (lf 1482805) (lf 136905372803273) (lf 131951865233436)) (node (lf 954862087250813074) (lf 1548349) (lf 66528306159701) (lf 954862087250813074)) (node (lf 1269911) (lf 15906611405) (lf 3211543) (lf 1269911)) (node (lf 129204361715851) (lf 136354006106264) (lf 3408231) (lf 129204361715851))) (node (node (lf 95118293082253) (lf 1499191) (lf 1941613) (lf 133053390143546)) (node (lf 819738705199775878) (lf 1135011022027194524) (lf 1117027414004367540) (lf 819738705199775878)) (node (lf 1417385) (lf 7583965261) (lf 3359031) (lf 1417385)) (node (lf 12684992653) (lf 138553297895628) (lf 3441009) (lf 12684992653))) (node (node (lf 11745222791) (lf 100617260679318) (lf 1080994218401956012) (lf 136355548954736)) (node (lf 1269787) (lf 15436677319) (lf 14020102025498824900700) (lf 1269787)) (node (lf 127005338427527) (lf 1744981) (lf 3547567) (lf 127005338427527)) (node (lf 96218677297294) (lf 194621209362531) (lf 3506553) (lf 96218677297294))))) (node (node (node (node (lf 1204359) (lf 11216124826914660876304) (lf 16242262243) (lf 3416479)) (node (lf 7674638256168252850316) (lf 66524279136281) (lf 13577380161132188991568) (lf 7674638256168252850316)) (node (lf 3959660571) (lf 14564270279) (lf 139104127525053) (lf 3959660571)) (node (lf 1384489) (lf 14295916693) (lf 3408207) (lf 1384489))) (node (node (lf 13356032135) (lf 133602945179827) (lf 62129454243881) (lf 138548129792016)) (node (lf 12013756563) (lf 11584834534455804051498) (lf 134706483716275) (lf 12013756563)) (node (lf 103914386137229) (lf 15705145547) (lf 3227907) (lf 103914386137229)) (node (lf 58827831894059) (lf 729161) (lf 3375457) (lf 58827831894059))) (node (node (lf 10403045515) (lf 12416622771) (lf 1117024664621220008) (lf 136351119769646)) (node (lf 3691192343) (lf 68723570745373) (lf 13724936103172250435636) (lf 3691192343)) (node (lf 18143888220177) (lf 5033746447) (lf 3309861) (lf 18143888220177)) (node (lf 1417261) (lf 190221015138330) (lf 3309929) (lf 1417261))) (node (node (lf 1140973579) (lf 11437260579666835947542) (lf 13429788193594314162220) (lf 1966192)) (node (lf 101715631349911) (lf 178126521466952) (lf 13872528070710125199416) (lf 101715631349911)) (node (lf 30239724216359) (lf 131955422757064) (lf 3522871) (lf 30239724216359)) (node (lf 11142112670088899674150) (lf 6241853473) (lf 3391859) (lf 11142112670088899674150)))) (node (node (node (lf 1543626759) (lf 132503030849705) (lf 1612345848116068390) (lf 3383707)) (node (lf 1812127763) (lf 136901614297269) (lf 132506789224625) (lf 1812127763)) (node (lf 10537361555) (lf 15638077641) (lf 139104060407996) (lf 10537361555)) (node (lf 11879653543) (lf 16443482325) (lf 3359063) (lf 11879653543))) (node (node (lf 92919001391241) (lf 102816619585683) (lf 13282196222757367775272) (lf 136349643374616)) (node (lf 15944596496403) (lf 103916399648939) (lf 134156727894194) (lf 15944596496403)) (node (lf 8117414157133615939724) (lf 14027432139) (lf 3449251) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 8120901705) (lf 3490145) (lf 96218878664843))) (node (node (lf 13624369291) (lf 12685090997) (lf 1630362445917274154) (lf 133053121708086)) (node (lf 10268893331) (lf 103916399599773) (lf 139104664576213) (lf 10268893331)) (node (lf 1297054836503805968) (lf 183623408467982) (lf 3359023) (lf 1297054836503805968)) (node (lf 11879686315) (lf 1024093) (lf 3457387) (lf 11879686315))) (node (node (lf 3154239495) (lf 101717107957911) (lf 139104127639757) (lf 128658296356966)) (node (lf 119309428072601) (lf 14228750536) (lf 136905641238713) (lf 119309428072601)) (node (lf 100617059377319) (lf 7718215763) (lf 3473723) (lf 100617059377319)) (node (lf 97318524510375) (lf 1585317652275527712) (lf 3539315) (lf 97318524510375)))) (node (node (node (lf 9597689991) (lf 797232803100295312) (lf 127558852821190) (lf 3506559)) (node (lf 5570256915) (lf 136901614280857) (lf 132506990543024) (lf 5570256915)) (node (lf 102814874558603) (lf 15638012041) (lf 8658067577) (lf 102814874558603)) (node (lf 12416589993) (lf 5973368855) (lf 3490135) (lf 12416589993))) (node (node (lf 900812294652502150) (lf 837769598330101906) (lf 132506789404841) (lf 1277980)) (node (lf 117108257235091) (lf 103366643826842) (lf 133605831098546) (lf 117108257235091)) (node (lf 1319067) (lf 14832771277) (lf 3383707) (lf 1319067)) (node (lf 129204227498123) (lf 136354006204616) (lf 3309923) (lf 129204227498123))) (node (node (lf 86321394720907) (lf 16443220149) (lf 129758144512170) (lf 126456320278586)) (node (lf 100615582834823) (lf 139100905906333) (lf 139104933028021) (lf 100615582834823)) (node (lf 88521223381137) (lf 925777) (lf 3522863) (lf 88521223381137)) (node (lf 12685025453) (lf 8389369885) (lf 3285391) (lf 12685025453))) (node (node (lf 96216999387271) (lf 101167352135846) (lf 139104396091565) (lf 131957099724906)) (node (lf 7969822186296669536392) (lf 843847) (lf 136905573990584) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 133604958691475) (lf 3326269) (lf 127005875314855)) (node (lf 96768768688294) (lf 12987084339227268874272) (lf 3408249) (lf 96768768688294)))) (node (node (node (lf 11208351879) (lf 63225878470707) (lf 127008761233574) (lf 102264245534736)) (node (lf 14161191059) (lf 1116994424494424216) (lf 1666395641519816786) (lf 14161191059)) (node (lf 85837127663781805736280084) (lf 876619) (lf 1056881) (lf 85837127663781805736280084)) (node (lf 15637881001) (lf 188022394503190) (lf 3440987) (lf 15637881001))) (node (node (lf 2885902347) (lf 3825639475) (lf 136905372803241) (lf 136349911810076)) (node (lf 954862087519248530) (lf 68723570860085) (lf 66528306159669) (lf 954862087519248530)) (node (lf 1269903) (lf 14832738445) (lf 3244315) (lf 1269903)) (node (lf 129205167022219) (lf 6241804363) (lf 3424615) (lf 129205167022219))) (node (node (lf 112710479126669) (lf 31339772796951) (lf 68727060930667) (lf 136351925076026)) (node (lf 1253401) (lf 4228341815) (lf 1135041812513849524) (lf 1253401)) (node (lf 1482921) (lf 7583965257) (lf 3408183) (lf 1482921)) (node (lf 15906349229) (lf 121510263619740) (lf 3457393) (lf 15906349229))) (node (node (lf 114908697059465) (lf 1515577) (lf 1135037413930401964) (lf 138554572243056)) (node (lf 32437539397651) (lf 13423403142) (lf 14020102025498824900668) (lf 32437539397651)) (node (lf 127005875298439) (lf 7852433491) (lf 3178821) (lf 127005875298439)) (node (lf 1450033) (lf 194621209395299) (lf 3187075) (lf 1450033))))) (node (node (node (node (lf 1204363) (lf 97318524526737) (lf 1892455) (lf 3441021)) (node (lf 7674638256168252850312) (lf 66524279119897) (lf 13577380161132188794928) (lf 7674638256168252850312)) (node (lf 3959644179) (lf 15638012103) (lf 139104597410012) (lf 3959644179)) (node (lf 7046766631) (lf 14832836821) (lf 3440975) (lf 7046766631))) (node (node (lf 7305658333200028598407) (lf 102816485367955) (lf 66527500755017) (lf 1245208)) (node (lf 14161240211) (lf 11584834534455804051482) (lf 134706483585203) (lf 14161240211)) (node (lf 6936696433977169445004) (lf 13691871370) (lf 3293443) (lf 6936696433977169445004)) (node (lf 58827026554891) (lf 991321) (lf 3408225) (lf 58827026554891))) (node (node (lf 11476787339) (lf 12685058227) (lf 1925227) (lf 1490998)) (node (lf 3691175955) (lf 11658900734476825231388) (lf 139104933028083) (lf 3691175955)) (node (lf 2214830105) (lf 183623811153990) (lf 3326245) (lf 2214830105)) (node (lf 7315234859) (lf 1810525) (lf 3359083) (lf 7315234859))) (node (node (lf 1140973575) (lf 11437260579666835849238) (lf 139104396091627) (lf 1982578)) (node (lf 119307817394327) (lf 1679561) (lf 13872528070710125068344) (lf 119307817394327)) (node (lf 56628540203047) (lf 114912656949392) (lf 3359035) (lf 56628540203047)) (node (lf 11142112670088899674126) (lf 6241787937) (lf 3424627) (lf 11142112670088899674126)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 1612345298024710182) (lf 3408255)) (node (lf 3422740499) (lf 101717107875993) (lf 132506990739664) (lf 3422740499)) (node (lf 10537361547) (lf 14027399305) (lf 1139544861982818492) (lf 10537361547)) (node (lf 12416524455) (lf 14832803989) (lf 3408215) (lf 12416524455))) (node (node (lf 110511187435657) (lf 133603213631667) (lf 13282196226605859799080) (lf 138548666662936)) (node (lf 10182981059645284720658) (lf 103916399583387) (lf 134156727763122) (lf 10182981059645284720658)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 3482023) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 8120901657) (lf 3514795) (lf 129204361732267))) (node (node (lf 13624500363) (lf 12416622741) (lf 1630361895557480490) (lf 136351656640566)) (node (lf 100615582834835) (lf 139100906021037) (lf 139104664576181) (lf 100615582834835)) (node (lf 10805813401) (lf 1712209) (lf 3408175) (lf 10805813401)) (node (lf 12684992683) (lf 761885) (lf 3506539) (lf 12684992683))) (node (node (lf 9731956875) (lf 101717107859607) (lf 139104127639725) (lf 131956831289446)) (node (lf 6789122479188201341064) (lf 1630279) (lf 136905641107641) (lf 6789122479188201341064)) (node (lf 96218610196615) (lf 942163) (lf 3506491) (lf 96218610196615)) (node (lf 97318524510351) (lf 1585337443753328672) (lf 3309941) (lf 97318524510351)))) (node (node (node (lf 11208302727) (lf 1080961228892078224) (lf 127558852821158) (lf 3539327)) (node (lf 10134659219) (lf 136901614182553) (lf 132506722107568) (lf 10134659219)) (node (lf 12550627475) (lf 1663051) (lf 8658067569) (lf 12550627475)) (node (lf 11879653513) (lf 5973270551) (lf 3539287) (lf 11879653513))) (node (node (lf 1138699) (lf 1089971177462849682) (lf 136904835915977) (lf 126454307012636)) (node (lf 99516339658901) (lf 103366643761306) (lf 2007157) (lf 99516339658901)) (node (lf 1319063) (lf 15906513101) (lf 3178773) (lf 1319063)) (node (lf 102816082649227) (lf 119311240331416) (lf 3342691) (lf 102816082649227))) (node (node (lf 112709673787531) (lf 16443154581) (lf 129758144315562) (lf 128655343566906)) (node (lf 12282159251) (lf 851282596235411612) (lf 136905641074869) (lf 12282159251)) (node (lf 88521156264080) (lf 663569) (lf 3326257) (lf 88521156264080)) (node (lf 11879686285) (lf 139103053717661) (lf 3375473) (lf 11879686285))) (node (node (lf 11745239183) (lf 101167352135830) (lf 132507057627309) (lf 136355146301546)) (node (lf 7969822190145161576584) (lf 581639) (lf 136904768684216) (lf 7969822190145161576584)) (node (lf 100617059360903) (lf 16242082003) (lf 3309887) (lf 100617059360903)) (node (lf 96768768688270) (lf 1859683) (lf 3424633) (lf 96768768688270)))) (node (node (node (lf 13355835527) (lf 11289668611578937106450) (lf 1908841) (lf 1179664)) (node (lf 10403111059) (lf 1531963) (lf 1666395641519816754) (lf 10403111059)) (node (lf 85837127663781805736280076) (lf 614411) (lf 3162371) (lf 85837127663781805736280076)) (node (lf 15637749897) (lf 188021991850006) (lf 3473755) (lf 15637749897))) (node (node (lf 10403029131) (lf 4094074931) (lf 136904835670185) (lf 138548935098396)) (node (lf 1237015) (lf 68723570860077) (lf 68727329415253) (lf 1237015)) (node (lf 1237135) (lf 15906480269) (lf 3522845) (lf 1237135)) (node (lf 837765199746654346) (lf 190221686292554) (lf 3457383) (lf 837765199746654346))) (node (node (lf 918828891648401546) (lf 34638307680279) (lf 62129722712141) (lf 138550948364346)) (node (lf 31338296188951) (lf 4228341807) (lf 1135043461982617780) (lf 31338296188951)) (node (lf 1482925) (lf 7583965201) (lf 3424567) (lf 1482925)) (node (lf 15906218125) (lf 138553297895580) (lf 3482023) (lf 15906218125))) (node (node (lf 97316510998665) (lf 31339772813337) (lf 1135039063399170220) (lf 138555109113976)) (node (lf 1946378259) (lf 1646665) (lf 14020102025498824769596) (lf 1946378259)) (node (lf 819750800968704134) (lf 14564368595) (lf 3293509) (lf 819750800968704134)) (node (lf 62125695688749) (lf 133606435250403) (lf 3219847) (lf 62125695688749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187c101c2030c81 0x1a0e1aa83468d03 0x16e2342c30b05d9 0x27c15a46878c1a) (w 0x1a262fc85f6813f 0x1a2e2fb85f90bb5 0xffc20a468d8912 0x1536306854c8d1f)) (q (w 0x17dc348c5f90b51 0x139c34ac3f30d27 0x1a6621084e28d2f 0x14c434dc6150a25) (w 0x14d430585128d3b 0x1692350c5f30d3f 0x183430546a38c1a 0xfcc352c5130b4a))) (q (q (w 0x159e30685668d4f 0x5642bf85a30a89 0x1a8427346a985ca 0x16fe29785be8d57) (w 0x45c00446ad881e 0x9ec0c782768d5f 0x1ace0dc82b28d63 0x1a1235ac1930889)) (q (w 0x18342eb46b7865a 0x139a35dc60b0d73 0x14c42fd46bd8d26 0x1b060dc81fa8d7f) (w 0x9e2346c68d0d31 0x185a34cc0d502ee 0x9da361c5130a66 0x52c1f946c5817e)))) (q (q (q (w 0xb7c32046c786be 0x1b2e0d281e68d93 0x50c366c3a707e5 0x1b4611980088d9f) (w 0xd2369c25109bd 0x12422b46d5802e 0x6bc104846b03ee 0x1b6612282348daf)) (q (w 0x1b6e0e781d30a11 0x105a36ec467091d 0x131c25746df82f2 0x19ac16886528dc3) (w 0x180c30285a68dc7 0x1b9e16882b48dcb 0x1622374c5af0b59 0x16bc2c546eb8bbe))) (q (q (w 0x157e296855e8b17 0x16942ccc60d0b31 0x1bbe30285688ddb 0x22378c5990c01) (w 0x1bd608686f3821e 0x1592308c6110a25 0x5e40fa46c38d86 0x154629785508def)) (q (w 0x139a2adc60d0ab5 0x14c42b146bf8d7e 0x1be62fc85908a63 0x17cc37dc60d0b19) (w 0x155629985548dfb 0x161a35fc6bf0b29 0x5e413d46ff8df2 0x1c0e1d3864e8e03))))) (q (q (q (q (w 0x180a382c6fb0b49 0x64c0b047078c0a 0x1c2e0cc84f28e13 0x9da386c3690781) (w 0x15f4172470f8526 0x56429585468e23 0x151e2c6839c8a57 0x1c22389c4c709e9)) (q (w 0x1c2627a84f70996 0x1c5615a804b0565 0x222a6c54d0b49 0x4643574717836e) (w 0x1c6e0dc81f48e33 0x115a38ec2e10c81 0x1b941fa471f8372 0x1c8626384ac87eb))) (q (q (w 0x1152391c04b0011 0x18342c1472587fe 0xd2c394c5a50e4f 0x166e302859a8e57) (w 0x1cbe1e0872d8b1e 0x1cc633984310cf9 0x13c2399c5bd0819 0x14b43994735898e)) (q (w 0x1cde28d86688e67 0x1ce60b884350835 0xe7420685bf0b25 0x1cf62fc85868e77) (w 0x7ea39fc1790835 0xdbc333474182f2 0x1d16210840c8e87 0x2641c781210179)))) (q (q (q (w 0x1d1e12480bc8243 0x125a3a4c1b703ed 0xc34221474b8326 0x18523a6c4950922) (w 0x8b413b46158b5e 0x125a3a8c0cf0e9f 0x17723a9c30b0622 0x115c202452f8a5e)) (q (w 0x77422b45dd809a 0x18342e34755839e 0x1a2e34584e88eaf 0x2023acc5f90bcd) (w 0x178a3adc041008e 0xcdc23e45e38c1a 0x1d7e24b84910ebb 0x1d860ad815f0535))) (q (q (w 0x15723b1c1950429 0x181a3b2c5e50c0a 0x14b62fb84ff0a5a 0x17de122824d0569) (w 0x7022fac7070be9 0x181e15a82b9039e 0x139a3b3c5fd0a3d 0x18142f247698976)) (q (w 0x1db60d281ea8ed7 0x103c2f286050b75 0xe2c05e45e58946 0x1dc618980328edf) (w 0x1dce07780f3032e 0x147e290851f0001 0x364290c0d70011 0x171e2e3844c8eeb)))))) (q (q (q (q (q (w 0x171a2ecc7070bb1 0x12e425045358a6a 0x1dde0e681c28b8f 0x191632e81a50c89) (w 0x13fa299c5330ae1 0x59c20745718972 0x12c02684588ef3 0x11c02484588ef7)) (q (w 0x1dfe23384548efb 0x141a35cc6b90b05 0xaec2854781896e 0x1a2c2444783896e) (w 0x1e1623385068d17 0x142a3c3c45b0f01 0x17323c4c3c7096e 0x954283478b8bbe))) (q (q (w 0x7540fb478d8a1a 0x6340fb478f839e 0xa9a3c9c1830f23 0x6942264795843a) (w 0x172630285c88f2f 0x116c28647998aba 0x179c2fc85ca8f37 0x1e7629982a48bcf)) (q (w 0x13a23cfc4b709cd 0x125c33247a1883e 0x1e9622e85008f47 0x19a23d3c4df0959) (w 0x117424347a9850a 0x17e62fc85bc8f57 0xbb23d6c2c10c69 0x13c433447af870e)))) (q (q (q (w 0x85a3d8c4b70972 0x66422147b382be 0xb5a3dac48f092a 0x56c14e47b783aa) (w 0x1eee22b86628f73 0x19923dec2b50ca5 0x86415c47bf88ba 0x1f0e0dd81fa8f83)) (q (w 0x15f23e2c78b0899 0x15f617280010ece 0x140e281825509bd 0x13ca3b3c22f04f5) (w 0x8bc15c47c7883e 0x1f2e1c485068f93 0x19aa018c03105d9 0xc1417e47cd8a32))) (q (q (w 0xf7c17583e08f9f 0xf861af83f287bf 0x5823e8c5af0bc1 0xe3425547d3831e) (w 0x13c40ce84f48fab 0x1f6611784b48faf 0x1aaa3edc22304ed 0x1a941f747dd8972)) (q (w 0x1f862cd860e8fbf 0xf343f1c513077e 0xc7c2be47e58a32 0xc0c20d47e78632) (w 0xffc25547e9861a 0x1fb60ee85068fd7 0xfca3f7c431092d 0x15f23f8c39d0e0a))))) (q (q (q (q (w 0x167a3f9c37106d6 0x113c1df85cd0bbe 0x6b40b045cd863a 0x5c43fbc0090feb) (w 0x95415947f982f6 0x1a5427447fb8496 0xd21d7c421075e 0xd60448085002a)) (q (w 0x7ea34ac3cd0785 0x183c28947918f22 0xf0437683ee8c1f 0x12742d785ea8ffb) (w 0x1a742d047ff8b42 0x1f463e885ac8d3b 0x502361c6c304c9 0x200e037880182a6))) (q (q (w 0x20161f98729068d 0x144a298c5310b29 0x16242ef86138c26 0xfba2efc34d0b13) (w 0x12122c8c5910d22 0xf3c3ef469186aa 0x20260de87c8900f 0x202e2da83fd0811)) (q (w 0x185628986150b29 0x183a2a3c60d0a8d 0x180e30186058c0a 0xb92406c3cd0fbd) (w 0x9841ce45818b02 0x18342e0858d081e 0x9862d685a50b5e 0xfaa407c3f708b1)))) (q (q (q (w 0x1652305c60b0d46 0x6f436845958b5e 0xaac29986169023 0x15ec2b248138a26) (w 0x16bc30485008acb 0x602304c3ef0b5a 0x205613a82770042 0x130a40bc6ed07e1)) (q (w 0x1aec28942418482 0x1aee0ca82788987 0x20662d486f90735 0x13da40dc0a304ed) (w 0x10e420b881d831e 0x20860ba8416903f 0x208e26582250959 0x13ea412c29502c1))) (q (q (w 0xfaa2ecc4850bb2 0x9417e48278b4a 0x20ae20a8829882e 0x1ad620a86b50839) (w 0x15a615486050ad1 0x141a302c43109e1 0x168c405482d898e 0x43f985270846)) (q (w 0xe7418f8371001a 0x1634341834b0732 0x16bc30685c10b06 0xbd41f585ad0b4a) (w 0x64c220442386aa 0x132c11284ae8b07 0xe7438283ea8b1b 0xb962bf82e48b5b))))))) (q (q (q (q (q (q (w 0x137a2bfc3f70955 0x183625584b50496 0x10242078187085d 0x182e3058512830f) (w 0x1c161a4872907e1 0xdc4394c36b0fcd 0x1cae39583f29017 0xc9a2d0c5af0b41)) (q (w 0x16be22a8453009e 0x16e22dec73d0b79 0x1a941f845b98d46 0x144c3f083c08d47) (w 0x1cf617a83468d4b 0x20aa3f0c2f50d05 0x284004482f888a 0x20ce218848e9063))) (q (q (w 0xd2a41ac59b077d 0x8413a483785de 0x64436a483984ee 0x1d1e04d87468dab) (w 0x1f0a281c38d0a05 0x147436347c380f2 0xf8628e83e08d8f 0x21d7c51b075d)) (q (w 0x14a400045278a4e 0x148e29180008a53 0x562000c5250001 0x15140ac45258a86) (w 0xb8e2bb82e282b3 0x14fa289c6170a25 0x17f42d9453f8af6 0x14e62fe85388a87)))) (q (q (q (w 0x148a2a2c5fd0a95 0x17c400045238bfe 0x14962ea85248003 0xb92293c5a30a4d) (w 0x15e42a042e58b46 0x15262bc85488a83 0x15d22a5c5790aad 0x15e429445578af2)) (q (w 0x15d628d86ce8a53 0x20322bbc04b0bb9 0x3ec38645798a32 0x168e18e873c8af7) (w 0x125a2d9c59b0b09 0x11f40ec815b0886 0xcec24a45d58f6a 0xde405484ac8bbb))) (q (q (w 0x17f60e782da8be3 0x121a2ffc18f0539 0x149c2ac44c38986 0x1b3e37f834c8c2f) (w 0x12d2386c3810fa9 0xf121c1c4ad0706 0x76423e473d8e5a 0x11ea3dac48f092e)) (q (w 0xad23eac50b03ba 0x1bc41e1480d8222 0xb041e881050a02 0x20f626486049077) (w 0xde22bfc3690afd 0x1c540e0483f8146 0x210e1b484ae9083 0x1408d48458432))))) (q (q (q (q (w 0x212607d83c4908f 0x212e11880d704ed 0xe6a261c45d0985 0x12dc255484d86d2) (w 0x12743ac8586909f 0x19c17c834a90a3 0x214e1b987e685f3 0xe6a42ac5b3077d)) (q (w 0xf0242bc3c10e5a 0x13fa42cc5eb0b42 0x2fc1cf46038c06 0x16842f0485b85de) (w 0x217e22d845290bb 0x22430c0c50735 0x8643624863803a 0x14b629684e68d8b))) (q (q (w 0xbdc432c2f10fcd 0x21a617285c490cf 0x164a435c4670b5d 0xfe41cc84490f16) (w 0x21b61b7831d05ea 0x1212437c0c10fcd 0x9340b0487188ba 0x134c3ea850690e7)) (q (w 0x21d623584908fab 0x102243bc4b709e9 0x954286487985ea 0x21f63ac859c90f7) (w 0x1f8a3ffc7ff077d 0xcbc22947e3863a 0x22060ea816090ff 0x182a441c6e907d5)))) (q (q (q (w 0xf64176488586aa 0x14ac2e9488787ae 0x222618e88048ba7 0x5823e5c3870f95) (w 0x2236109888b8422 0x1242447c24b0569 0x1832448c495061a 0x341a6460d87fe)) (q (w 0x114a449c2f7073a 0x904274489587fe 0x225e0ba841a8483 0x12b2120c24109c5) (w 0x5d413c4899899e 0xec00685289137 0x1242006c34b068e 0x97410f403b83aa))) (q (q (w 0x213e1b4884e84bb 0x227627f86e507dd 0xc1e20e8307082d 0x142240cc81907dd) (w 0x91c11b489f894a 0x228e15c82b71143 0x229618583110db9 0xada453c2290959)) (q (w 0x22a60de8115822a 0x13fa455c2f50731 0x6cc15b48ad8576 0x118e2318484915f) (w 0x100a242c4b70d55 0x119c36e85af0866 0x22ce08187f29163 0x2f245ac22f04e9)))))) (q (q (q (q (q (w 0x22de07b80f9012e 0xa9245cc2cf02c1 0x21a421648bb8346 0x22f635c8486885b) (w 0x141a45fc02502fd 0x22fc20a48c188e6 0x91411c48bf882e 0x5f4461c27b04f2)) (q (w 0xe8427a48c581b2 0x10ec17648c784fa 0xf4c1d183ea9193 0x1054182882a87a7) (w 0xecc1d882ec9197 0xe1c19a8684919b 0x11bc3aa850c8d0b 0x234614b8160919f))) (q (q (w 0x234e26a828d09e5 0x235623782cf0a19 0x235e26a82cb0a15 0x236615b80a5046d) (w 0x1d6424e48db8566 0x107c20a48dd8c22 0x2386116827a91bf 0x13d2471c41f0819)) (q (w 0x88415a48e5851a 0xb5428648e78592 0x582475c46f11d3 0xa4427b48ed8522) (w 0xb4c16a816091df 0xdb61b6885291e3 0x214e1f786ed0785 0x502479c34f092d)))) (q (q (q (w 0x31c3f348f581f6 0x23e617b82f111ef 0x185447dc36f1155 0x239626588e491fb) (w 0x23fe11781b30565 0x142a480c81f117d 0x1ba42e7490383ba 0x241e14984f4920b)) (q (w 0x21c2484c22f0569 0x8a4257487186aa 0x16c040490b8996 0x243e23a8508921b) (w 0x12aa488c24d1171 0x66422045f18be2 0x245623482ec9227 0x245e21e84310301))) (q (q (w 0x246623582110929 0x2402430c3a910c1 0xbb2480c4f70526 0x65c01947d58faa) (w 0x24763e884869237 0x119c45287cb0769 0x1a4e34983ee923f 0x1eba490c2e907b9)) (q (w 0x2fc4264923865e 0x249626484aa909b 0x147a456c4b71159 0x1f2c17640938126) (w 0x125a452c467114a 0xed2493c4f3032a 0xae2494c2e705d6 0xbbc1ce492b8466))))) (q (q (q (q (w 0x1a8635084e8925b 0x12ba497c4311201 0x17ba456c2b5115a 0xe4049493185ca) (w 0x10e414b84f68127 0x24d6175847a9267 0xe6a3e8c7d10911 0xdbc1cc493786de)) (q (w 0x24ee36882b49273 0x142a49ec4d509e9 0x1a14278493f89aa 0x21542d149418a0e) (w 0x133c2844855863a 0x123c27585069287 0x149c2f744eb88e6 0x25160ec85088bdf))) (q (q (w 0x1372304c3d50c11 0x24741f049478712 0x52444e491d86be 0x1084346494987aa) (w 0x144425c852c8d1b 0xcce199805e8a5b 0x14441ae84290911 0x252e08283c086bb)) (q (w 0x10024a6c3ff0d69 0x253e0dc81f902f6 0xae24a8c1b7056d 0x14dc05749538372) (w 0xdac4a482430a3e 0x14c08e87fd06e2 0xfbc2d8853f023e 0x2be0de82b880a7)))) (q (q (q (w 0xb3408fc2c902c1 0xadc12382b88487 0x25561e787fc8a6f 0x255e1c4837f0955) (w 0x10524acc07503f1 0x6e415b495b87ee 0x257e1ff895692bb 0x1236208848d03f1)) (q (w 0xde24b0c20903ed 0x91c285496386fe 0x259e1e683ea92cb 0x1cbe49c836f0e5d) (w 0x1dde0fc877703f5 0x20124b4c171082d 0x1bb41df496b86ae 0x1b3c47d46ed87de))) (q (q (w 0x1cf447d46cf85ea 0x1cb41cc473d86de 0xcc4193496d878a 0xeea4b7c45908aa) (w 0x9021dcc3b905d2 0x8cc15a42419262 0xb44089812a8777 0x4b404c81309263)) (q (w 0x67c18a803492e3 0x64c0c149738112 0x232c18882ec92eb 0x12b24afc3ff12be) (w 0x12b24bbc2290996 0x7d23cfc6890f3e 0x294159497982e2 0x75424a497b856e)))))))) (q (q (q (q (q (q (q (w 0x1cb639683be92fb 0xfd61af83f50f49 0x25fe0ad82090e99 0xb6a4c0c32d06cd) (w 0x92c11a4983848e 0x1dda4c2c4b50956 0x228a4c3c1fb0096 0x5e413c4989836e)) (q (w 0x26360e984909317 0x105420e819302fd 0x26461c280f2931f 0xf724c9c3110835) (w 0x265628585090676 0x1f024cbc21d0941 0xe8427847c18346 0x1dac2504999896e))) (q (q (w 0x26762aa81e49337 0x16ea4cfc21d04c5 0x16ee207844f0b92 0x268600e801f0839) (w 0x9e413a80d91061 0x13f62fa84fc9347 0x105a2fac4010959 0xaf415249a58862)) (q (w 0x2210dc2dd0436 0xfe422549a781a2 0x1d4c48a49a9834a 0x7ec158827a922b) (w 0x3fc056811c9357 0x47621d848e815b 0x26b64ab84c70be1 0x58423782cf0a11)))) (q (q (q (w 0x13d43eb86d9048a 0x12b425580a9135a 0xcc422c49af898e 0x255c2f8433188aa) (w 0x26ce17a834a9363 0x191a4dac3590911 0x11ac22a471d8e3a 0xadc0268326936f)) (q (w 0xcc422a81dd08b2 0x1f5c12281610366 0x12b405484f50db2 0xd224d8c4ab1362) (w 0x147434849b986aa 0x1cce39985868d23 0x1a0a3cec79d0a25 0x115418b845b117a))) (q (q (w 0x22f61aa851d08b2 0x14441e788170785 0xda442482b4902f 0xd224ddc7d9045e) (w 0x1ba42f545b38b66 0x26fe1d387fc937b 0x7dc0fa804510c5 0x20de3938836808b)) (q (w 0xada431c36f0ff9 0x6b402249c18232 0xadc4bd80449387 0x136a4e3c1ab138b) (w 0x14344e4c509071a 0x144427e84e49397 0x27360d5816089fb 0x273e0bb80d504f5))))) (q (q (q (q (w 0x13f622e842109f9 0x1b4e25683830da5 0x1ec00449d18cce 0xb7c0fa864093a7) (w 0x275606987670ca6 0x13f44ebc74d0cc9 0x275433389d98972 0x73c33482bb0cc2)) (q (w 0x27560b081dd03aa 0x19a415d89d90cc1 0x199c0b081dd03aa 0xa3c4ea826b0da6) (w 0x111c20084f904fa 0xab425649d5849a 0x12dc25c866703ea 0xb643af866509fa))) (q (q (w 0x1d840ca819d031e 0x9f44ea871d0536 0x111c200866109f2 0x13f6334824d0576) (w 0x7d24eac07b0f1d 0x73c0ea89d50306 0xa4c14b871d02c2 0x2227ec24d09fa)) (q (w 0x7ec03c807b12f6 0xb74329871d139a 0x13042be49d58c8e 0x139418d832105e6) (w 0x1a244dc834b05f2 0x1a442eb85db0e4e 0xd5c288845d0842 0xbcc3af866485e7)))) (q (q (q (w 0x1dc004861f0116 0x7e40db806300f6 0x111c27c827d03ea 0x191c16e86530e3a) (w 0x19a40ce819502b6 0x3c2179c661052e 0xe9c39e431b8742 0x1984369831d0cce)) (q (w 0x19a412284470802 0xd5c40b4321852a 0x3ec190457d863a 0x13f417989d509f2) (w 0xbcc4ea8245056a 0x191c16e865309fa 0xc8603c89d285e7 0x178c2f983a709cd))) (q (q (w 0x199c25c83f9093e 0x144410c82310bb7 0xa4c334866104fa 0xbcc069827b05e6) (w 0x2756069827a902f 0x7d40fc81ad13a5 0x7340fc49d38412 0x15d24ecc32103f6)) (q (w 0x5040a9861f06ae 0x194c3b385da93b7 0x14444ec864105be 0xf4442c45db81a6) (w 0x44433386350942 0x1d9c3a180fb0ece 0x8642ed485981a6 0x584334881713aa)))))) (q (q (q (q (q (w 0xbcc1458293051e 0x1b4a179c66104fa 0x199c27084f904d6 0x91436945db8972) (w 0x12e433385db0536 0x63c223840109f2 0x1cf22edc4e105e6 0x1b4c07d8667063a)) (q (w 0x91432983a7056a 0x13e4323829b05ba 0x13f422384010cc2 0x205e27082f3031e) (w 0x139c33386fd11f5 0x9f428883a70da6 0x4142be46d389c2 0x53c0a986350c3e))) (q (q (w 0x1a4c27346fd8286 0x205c13586d28d27 0x100433084f90bb6 0x15f22edc2f3088e) (w 0x18d430f86d38292 0x11407d8111040e 0x1432989cd056e 0x191c0c1816105ba)) (q (w 0x19a414982950e3a 0x13f4179818f0bb6 0x5241ab870485e7 0x18c03b86350c3e) (w 0x1c6415b878f059a 0x5ec16e8653139a 0xa5438e864702c2 0x13f60c785110526)))) (q (q (q (w 0xb74122824d0f79 0xad22edc6470536 0x194c3dec2b9039e 0x5e40b0864105be) (w 0x63c2ed828b04d6 0x116c1fd8448902f 0x1994388848f0a86 0xd3c1aa835306a2)) (q (w 0xfac20f84c10972 0x1a242d284e909ce 0x167c2ce85990f16 0xe9c40b80fb0d2a) (w 0xf3418e84fd0cd2 0xbcc203827d0a22 0x914135829a8a87 0xb7c32949d5831e))) (q (q (w 0x5e40be86410e32 0xb7438c865293bb 0x277438e864702f6 0xd5c18e870493bb) (w 0x1b2432947058a22 0x278607d857c93bf 0x9c0db86d11159 0xdbc17781fb0cce)) (q (w 0xefc1a3864106d2 0x1bf418e80690ca6 0x166439389e10e0a 0xfc42d387070b4a) (w 0x50c0a9861f06ae 0x14440a7863507aa 0x9ec118840493c3 0x191c3208321083a))))) (q (q (q (q (w 0x27824f1c2dd05be 0x150c07280eb0272 0x3ae18382fc81cb 0x10144f0c41d003e) (w 0xbcc2a184470ece 0x2c418d83ea93cb 0x52439386350b4a 0xf3418e87050692)) (q (w 0xc8403b861f06ae 0x144432989e50e3a 0x3c218dc06301ca 0xc8413d809b0f9e) (w 0x278c3238641003e 0x111c18d82dd05be 0xc6e179854301ca 0x190418480770065))) (q (q (w 0x279e00a82df13c6 0xcc18a83090835 0x194c4f2871d00ee 0xc6c0cd801513ce) (w 0xc6e2a182f3088e 0x3344f2c3210e39 0x194a18dc31b01a6 0x240fd82dd036e)) (q (w 0x344066871d0c8e 0xe9c27449e781a6 0xc1c4158669083e 0x113c0b083f7052a) (w 0x7e40d18195039a 0xc7413e851103f6 0x216425c866693d3 0x194c3348219045e)))) (q (q (q (w 0x1c7416f829304f6 0x1e2c34489e90c82 0xc7434a859f0b3a 0xc6c4f3814101f6) (w 0x396179854301ca 0x14444ed83a70d79 0x9ec10c885885e7 0x1d9c33384b905e6)) (q (w 0x19a432082df0ca6 0xc6e13e871d0526 0x16fc205842113ad 0xc5c1fb83c30b3e) (w 0x754334875508aa 0x18d41e8866103ba 0xacc07d89dd0222 0xc6c0b1826b0572))) (q (q (w 0xa2c0b081b30526 0x190416f8653051e 0xc6e07286630e3a 0x9ac00e87190571) (w 0xf441d3852c8a87 0xb3431a82bb04fa 0x1d9c333813d056e 0xc6c2a182930cd2)) (q (w 0x58407286630366 0x194c38e828f0516 0x17ea18dc64105be 0x139c1ab83cd1106) (w 0x187c13e8511074e 0xd2a296c31b00ee 0x1c9c2a1c34910ce 0xd5c1e683eb0b4a))))))) (q (q (q (q (q (q (w 0x14b42608511074e 0x187c190808b00c6 0x1982296c31b00ee 0x13f40c145fb85ea) (w 0x18d40fa831707aa 0x25ec16681d50eaa 0x58416e81af0ca6 0xa4c14a82970c8e)) (q (w 0x1ec190852d0cd2 0x13f607286630636 0x6bc3c782b70ca5 0xa5c323816105ba) (w 0x105a296c293052a 0x205e40b86bd87fe 0xd1c1cc83710fcd 0x198417c82f5084e))) (q (q (w 0x13a4333841f102e 0xbcc1d384b90982 0x1bec344852d0cd2 0xfc42d285a90e4e) (w 0x18d430f835707a2 0x5040a1814f02a6 0xc6c13e851109fa 0x191a179c0e50cc6)) (q (w 0x194c0b082dd0516 0x6e40d7819505f3 0xf0a260c1fb03f2 0x4342d0863507aa) (w 0x13420580090b82 0x115c21083f7062e 0x8240ec866508aa 0x198c145817702c2)))) (q (q (q (w 0x63c0b180fb01ca 0x7b417989dd0cc2 0xacc32944fd8636 0x191c14d82dd049a) (w 0x63c18d81ed09fa 0xbe227ec9d50cd2 0x103a17cc1b9035e 0xf0c2cf85bf05ea)) (q (w 0xfdc18b863507a2 0x194c22a84570222 0x191c0b082dd03b2 0x3ec27e8293052a) (w 0xbcc4ee866102c6 0x13040c782f903ee 0xc6e18d80e50cc6 0xc6a27ec9dd0cc1))) (q (q (w 0x176a179c2f3027a 0x63c38c831b8a5a 0xc8416e84c10ca6 0x344066871d0c8e) (w 0x39433182f301a6 0x60c4ee831a81cb 0x13040c780d301a2 0x13040c7831a85e7)) (q (w 0x142426382368637 0x58416781d90566 0x934159452d852a 0x14b44ea829b102f) (w 0xb74329831b022e 0x7dc072866b0c8e 0xc6e260818f05f2 0x24296c0a7095d))))) (q (q (q (q (w 0x276c272804d096e 0x170434386e90be6 0x10841fb84030816 0x764332845508ae) (w 0x58433486610412 0xa4c0bb826b02f2 0x7dc179831b0516 0x13040b1818f05f2)) (q (w 0x1e02179c27d0a22 0xe9c19384e7065e 0xd641a485870d12 0x25fa18dc3170a22) (w 0xc6c33282090dee 0x19a417c846f08ae 0xa2c149828f02c2 0x18c072866b04fa))) (q (q (w 0xbcc03b861f00f2 0x6540c781f485f3 0xb3c260c1610637 0x194c0dc897b049a) (w 0xc8417c864705ba 0xbce072866b05e6 0xb3c23789c911a9 0x6cc16782b3045e)) (q (w 0xa4c147865302c2 0x190438e82df0516 0xbce072866b05e6 0x17cc20085991375) (w 0xad427389dd063a 0x136c3b3822f074e 0x143428484b7071a 0xbcc331827d0a22)))) (q (q (q (w 0xb3c149866901a6 0xa3c0b080e50cd6 0xbbc20e42f98516 0xc744b6866109cb) (w 0x1e061d3836f10da 0x8bc1358667080a 0x74c15b82b301f6 0x19ac16782f908b6)) (q (w 0x19a4179866301ca 0xa2c14781610526 0x198407589e285f3 0x10141d3831d0d9e) (w 0x19a433182310cce 0x1ddc03180050526 0xa3c0b089d9000e 0x190417980d30516))) (q (q (w 0x9ec17c865305be 0x1e7c2c3485981a6 0x1444367834d0cce 0x219e25a86668f3f) (w 0x3ec4b6873d06d2 0xc743cf80630282 0x10041d382f50dfa 0x216413581790cc2)) (q (w 0xbe432982df0c82 0x34c179866304fa 0x26fa16fc2930cd2 0x1c1217cc51106de) (w 0x4d415a46fd80c6 0xb743298245049a 0x27323cfc2df0c8e 0x21660fd81f9032a)))))) (q (q (q (q (q (w 0x2734441c2cf11b5 0x235642c818f02c2 0x187c1e786fd0f3e 0x50c0a781530c6a) (w 0x194c38e82f30cc6 0x19ac16f864705ba 0x2dc11b479f81ca 0x44409582b50162)) (q (w 0xf1c1e7863505a2 0x16141b788349377 0x187c18e83570692 0x20d638e806300ee) (w 0x116c39e84fd0f01 0x3ec1d38509063a 0xa5412686690bb6 0xb7c331815d04a2))) (q (q (w 0x101433380e50cd6 0x26ec41a44fd85e6 0x199c3cf84fd11aa 0xbcc33180e50cd6) (w 0x191c16e86530e3a 0xf3c37e44fd85be 0x1b8c3c0c6350292 0x1c64368861f056a)) (q (w 0x1c7403d807900ee 0x1e7e32382dd0ca6 0xb3c263894503ed 0x63c0b0829b139a) (w 0xe041bc483590b2 0x142c4a2c4af11ab 0x9342ed81171377 0x5741228251052a)))) (q (q (q (w 0x198c27e879f106a 0xb74329871d05e6 0x39433582df0c8e 0xb7e481850681cb) (w 0xbce0fd81af0eed 0x25fa27ec3cf0e09 0x11bc22a45db88ea 0xada481c1af106b)) (q (w 0x205a4dfc1ab0f1e 0xf3c31f4817848a 0xd541f949c9879a 0x20ea4ebc51113ab) (w 0x14444aa483b863a 0x276e146816093b3 0x1cae28883570e55 0xa740bb824504f5))) (q (q (w 0x191a4f3c0e513be 0x27a632982dd85ba 0x1caa4f5c3cf0c65 0x119c24849ed85de) (w 0x1ec0c7818293df 0xfea4f8c1f703ea 0xc741a349f38b6e 0x27de103816093eb)) (q (w 0x113a4fcc2cd02c1 0xf3c18e83ef120a 0x1a1c20749058a22 0xfe42dd49fb8b4a) (w 0x19ac1e6870493fb 0x2806039800893ff 0x582501c9bd0941 0x14443494a058bee))))) (q (q (q (q (w 0x98613083ee940f 0x24da504c4c70a11 0xce403045918b22 0x2062505c081010e) (w 0x1dbc07748198a22 0x344015876f81ee 0x198c11486b2941b 0x14c2be86670576)) (q (w 0x5040a480fb05f2 0x83c06881610c3e 0x1994313820d0412 0x1c7403d800b0a22) (w 0xf041ae880a80a7 0x3ec2cc852f0786 0xfac0a085a50b56 0x1444313835501a2))) (q (q (w 0x1c7403d80530016 0x219a029c63503fa 0x3dc18e89630e7a 0x189c331866101ca) (w 0x5ec0a080fb0562 0x6e44a780170042 0x1ec00281f703f2 0xd74029866886bb)) (q (w 0x28340b040538e3a 0xfdc20e435d800a 0x19843ac84a302f6 0xbbc17a859d04be) (w 0xdbc39783c110ae 0x13d44b184ae84bf 0x2f22bec4cb0452 0x5c07b80ef0762)))) (q (q (q (w 0x15f450689cd03f6 0x50407d825f0cce 0x14c31380d101ca 0x1c7403d80051392) (w 0x13d412b89cc80a7 0x5c015866903f6 0x39407980f7074e 0x14c1d0862701a2)) (q (w 0x14e38e866b00f6 0x3ca12fc33b08f5 0x95c1ee847b9252 0x142428684d509b2) (w 0x167c3c5844d08b6 0x39418e835d0786 0x189c31a8663079e 0x68c0dc81ab055e))) (q (q (w 0xaca1aec13b01f6 0xe2c05e87470596 0x189c07280f701de 0x4ec1ae81fb002e) (w 0x1c74029807b000a 0x504068862680a7 0x191c38e807b00a6 0xd760cb80ee80a7)) (q (w 0x15f60c6824702c1 0x15f40fd46b38572 0xae44df857d83ee 0x1c7408c81b7056e) (w 0x50242bc0090e7b 0x215c494c117019a 0xae404d877290af 0xdb4251477383de))))))))) (q (q (q (q (q (q (q (q (w 0xbc417b86670432 0xd2c49582b907ee 0x178c0dc896f0692 0x1c142d286630e4e) (w 0x5241ab83cf07e2 0x279408b86350c3e 0x215c031807900ee 0x1c121b6c71d0a22)) (q (w 0x52427e48578292 0x14c1b6862689fb 0x16944b3879e80a7 0x168c36787270cce) (w 0x187c330831d06ae 0x6e433180630a22 0x6440cf81f50836 0xc4c1d087cf0066))) (q (q (w 0x2c407780f30ee6 0x44431380e5019a 0x1c7403b807b00a6 0x269a1b6c71d0642) (w 0x44449481410e7a 0x14e029862706da 0x187c332814b07e9 0xf340b0820b041a)) (q (w 0xa7c15d86e30592 0x198417a87f086db 0x187c1ab841b0296 0xfd61d4820b0332) (w 0xf1c49b836f0e59 0x924114812b0cce 0xdb415a83f502c2 0x198c08883a9063a)))) (q (q (q (w 0x840fc81fb0372 0x2fc06d89bf0046 0x1c7428883210282 0xdb6088805301ba) (w 0x219a396c1b912dd 0x24141b4836f07ee 0x206239ec3a91032 0x1dce33383a906de)) (q (w 0x5843b982290e79 0x51c28883f5079e 0x68c0dc86630c6a 0x8c01081f903f6) (w 0x50405f80db137e 0x14c06e871d0642 0xc7442940db86da 0x14440a383a9079e))) (q (q (w 0x9821fac0fb00a6 0xfdc0a383a9079e 0x5ec330896f05ea 0xfd433181b90d82) (w 0xc8431a86470012 0xdb4029871d0a22 0x210a06dc0db0232 0xf3c39e4261896e)) (q (w 0x14c31a8663028e 0xae40dc81a3017e 0x36c08b81410142 0x1b94456436d8e3a) (w 0xd5c0a5877307e2 0xea42d643f58a22 0x21c330834f05ea 0x82c0fc819102e2))))) (q (q (q (q (w 0x19ac1e683f50c3e 0xdb416882c902c2 0x28c05089bf056a 0x1c742888141017e) (w 0xdb606d811700a6 0x187c1fac14b13fd 0x12bc33346e58cc6 0xae40dc86e48e7b)) (q (w 0x18c06d811700a6 0x13e438e836d00ee 0xfd603183f48dcb 0x45c37286e70cd5) (w 0xf3c31a46e581b6 0x6e433188570dcf 0x18c06d81170572 0x1c741b680770c3e))) (q (q (w 0x199a372c6e50c6a 0x126e1fb849b0966 0xc5c280845b0e3d 0x1c1c15b83490576) (w 0x16942d381b90e4e 0xf341fa83f10cc6 0xd5c03185110cd6 0xfd603b861f0296)) (q (w 0xfc420d88370b49 0x5c44bc83cf0332 0xb3c16881610c6a 0x6e44b782b70806) (w 0x18d2259c0070a22 0x1bf41e383cf1262 0x52c1fa84b30cc6 0x89c04d823306ae)))) (q (q (q (w 0x45c029861f0dca 0xdb403b806301b6 0x14b41dd40538e3a 0x142412f850a81b7) (w 0x26840bd81f884bf 0xfd60b7895886db 0x6e00d802103f1 0x9e413a84b39062)) (q (w 0x221c19a83dc8a5b 0x6bc4db46e5871a 0x88c0b084030dfb 0xc442c147738462) (w 0x13da3cfc4f309ea 0x13741c482e90b06 0xbac1b345838f3e 0x210e177895a906f))) (q (q (w 0x9543fd804b0569 0x7640fa48578496 0xd541f848ad83a6 0x7e402381c29263) (w 0x63c0ad831b129f 0x1bfc1a3495b832a 0x23c12e46ff8732 0x21ec3c2408f847a)) (q (w 0x1b94286423d88ce 0x10c4248425d8a12 0x135416585088dcb 0x259e233850890f7) (w 0xbb2507c31d0785 0xb4c2854a1186c6 0x112e0d2844a9427 0x7e250ac439082d)))))) (q (q (q (q (q (w 0xbb250bc4170332 0x143a50cc4690866 0x184a287c88705aa 0x3ca356c3f90d5a) (w 0xea43164a1b81ca 0xea4313462d874e 0xdbc42885a2943b 0xc7433c485187f2)) (q (w 0x28861258274943f 0x8e2511c04703e9 0x289613c82750142 0x13dc513c3a70cd1) (w 0x5b40bb8033062a 0x28a606983a104f2 0x1d1c1c884f5144d 0x54c0a78a2901ea))) (q (q (w 0x28ae06982770742 0x2440182071385 0x92404d8a2902c2 0x5dc5158a1b01ee) (w 0x34c13c827702da 0x277c07283a113d2 0x7e24e1ca1d053e 0xe2448a4a1b9446)) (q (w 0x245627b875f09e6 0x288e0cc819303f1 0x1d3a514c43d0ebd 0x1e43a4474f81ae) (w 0x28ae11382b48e93 0x18b24a8c11912a1 0x582516c3a109ee 0x28c62008a2f82e2)))) (q (q (q (w 0x27f2519c7190281 0x198c17a8667063a 0x7dc33081a30372 0x89c0b0818d02e2) (w 0x27f600481630da2 0xe6451ac3e3077d 0x162c2ca85a10b46 0xf1c4164a37863a)) (q (w 0x108442a866b0cd2 0x1244332835508ba 0x1704226840d08b6 0x12d41b48a370b9e) (w 0xbd42dd83f90cce 0xc740b1866112ea 0x18042b886688b77 0xefc1bf859909ea))) (q (q (w 0x2724333836906ee 0xb2433584ad0156 0x28bc165825504a6 0xaec288831d0b76) (w 0x198c0f681a3056a 0x16ee3a782b90372 0x12bc4e483690b99 0x28c416582550592)) (q (w 0x198c2dd83f7080a 0xad415c81a30372 0x4d44df800913fa 0x1acc3a445bb9466) (w 0x26fc2dd81b712a2 0x28122ddca33026a 0x1c642dd89bf031e 0xadc0db88308b77))))) (q (q (q (q (w 0xbc421645cd856a 0x1ace0dc87fa885b 0xeda4fec0b701f1 0x28be1738a0585d6) (w 0x1eaa021c0430665 0x14542b843338a2e 0x1e9628b87a48ae3 0x23123d5c51d1261)) (q (w 0x147443848c5800a 0x24c60ae8a0c90e3 0x10b2506c15b1451 0x14543ee442d85ea) (w 0x176628b85d88a2b 0x24723eec51d1109 0x14644a448858a3a 0xf4e28c83d2923b))) (q (q (w 0x262206dc23301b5 0x144984949800e 0x22c617388b09263 0xd2a211c51d0845) (w 0x262617a835700d2 0x230a3d3c3830f4d 0x12e435f4a2982ee 0xdbc4ec46bf9272)) (q (w 0x19c17b834a9467 0x1a3c1ff8828946f 0x144408288629053 0xc42348639386) (w 0x942098974908f 0x104e2888608804b 0x186a304c3570c49 0xb04209461b86ae)))) (q (q (q (w 0x28ee0e981c29473 0x28ea51cc9c31471 0x11f251dc1f51436 0x54c36a4a3d85ce) (w 0x20c04283150dab 0x1dc0fb81c30082 0x28ec23a83570c3e 0x277c1a78495092e)) (q (w 0xb9c36a4a3f853e 0x10423e8083010a 0x1dc0fb81d30386 0xd5c30f447d9476) (w 0xd3c24a847d0dab 0x11f651f829f13be 0x18251dc2f50819 0xc54043808302a2))) (q (q (w 0x288c0bc81bb0886 0x187c03b81f903ee 0x1254235846906ae 0xa7c4ef834f05ba) (w 0x35c3ed406188fa 0x5dc0dd80088107 0x28fe19081f903ee 0x9dc0bc816d0ee5)) (q (w 0x290606b80071346 0x1254520846b13b5 0x28fc4798061087a 0xa7c1a789df08fa) (w 0xbd435f406185ba 0x19ac22884170cc2 0xa444f784910cd2 0x8c40b08667033a))))))) (q (q (q (q (q (q (w 0x9ec0d7827d048a 0x270c28881f51346 0x35c003829f13be 0x16dc1fe447d85ba) (w 0x1a1c00688fb081e 0x16b42d287270df6 0x1d32006c51107d6 0x119c3c289ef09da)) (q (w 0x341e383cd0cd6 0x111c03089c305ea 0x5e4330816d02c6 0x3614f89df05ba) (w 0x9da2d6c32d064d 0x5e40b6800d0ee6 0x22c14f89df08fa 0x1b3a006c2dd01ae))) (q (q (w 0x1afe031847d863a 0x102c2e0858b0b45 0x12443308663083e 0x7e40b1866307f2) (w 0x13b425646cf8cc2 0x8c4072829d0922 0x1b3c33347739096 0x10040af81d30ee6)) (q (w 0x7dc0bc816d0386 0xa7c4ef806103f2 0x1b3e00682dd000e 0x1b3c00686bf0cc5) (w 0x8c425a46bf9386 0xe641b486bf0cce 0xbd41a585870df2 0xb744e186610802)))) (q (q (q (w 0x1b3c031800d00c2 0x8c420283068d7f 0x5e44f1827b05fa 0xa7c4ef86cf0d7e) (w 0x3416e80d7000a 0x5040a18888801b 0x168a35fc9c30a22 0x2fc1ce85930dd6)) (q (w 0x1844e182f50d7e 0x5e43308a3f0cc6 0x7e40bb80090096 0x3419082dd03ee) (w 0xd9a006c29f13be 0x140c04061940a 0x28f422141818472 0x108e19584228887))) (q (q (w 0x1fd2367c1790f3d 0x5dc36780090996 0xc840fc81f702da 0xd7c35f47739096) (w 0x4340a8861f05ea 0x50c22e8a390c6a 0x12d21afc6610cd6 0xd7c0a087f5814e)) (q (w 0x6b433184010012 0x58433281f7035e 0x5e42638291051a 0x1dcc137826b02ee) (w 0xb74006829f13be 0x22262d286c686bf 0xbd41ac834b0e4e 0xd7c03180770c3e))))) (q (q (q (q (w 0x19944e181790cc2 0x277c3b980e50c4e 0xd7e16e800d053e 0x276e06b823104f5) (w 0x28e60fc89e38642 0x103c1b483f70961 0x161c37c85f90732 0x187c17a83590696)) (q (w 0x277c4e1806300ee 0x6bc2fa4a3d853e 0x9ac1af8a3d03ee 0x1dcc146829102c2) (w 0x19840b1800d0cca 0xa7c4ef8a3902f2 0x8c43fb435f85ba 0x1be447d45f5844a))) (q (q (w 0x1dce17a834b0b0e 0x270c13d81790cc2 0xb7419080d700c6 0x277c03b861f06b2) (w 0x27fc33147f7853e 0x5840a581af0db6 0x289407282910c4e 0x1dc30f806303ea)) (q (w 0xd7c33387f70446 0x277c190800d0cca 0x1b3a4ffc2dd053e 0x277c16e89ff04d6) (w 0xd7c33387f7053e 0x1dca4ffc00d0cca 0x214433147739386 0x28f63b9866090a3)))) (q (q (q (w 0x187c1ac806302f2 0x199433382dd00ee 0x28f251fc29f13be 0x5840d78405082e) (w 0x7d4512829109da 0x1dc30f835900c6 0x199c3fb82dd0446 0xc84006866506be)) (q (w 0x28fc4ff829f13be 0x5823fbc35f001a 0x234c0b049ff835e 0x107c1e681af0cd6) (w 0xc7420683eb0cc6 0x1bec37f85bf0b4a 0x24e41aa836f0b26 0x5e40b6866105ea))) (q (q (w 0x1fdc0fc81f702c6 0x144433289df0cce 0x3416e89c3053e 0xf3c431435f86be) (w 0x275c1ab86208fef 0x9e2431c51107e6 0x1c8c02249d78d9e 0x7dc0bb8722947b)) (q (w 0x1c8e052832103f2 0x43451fc1470c69 0x19843138009075e 0x9f4072804b06aa) (w 0x9dc0fb89dd02ee 0x1c8c334813d04f6 0x277c1af800d0cca 0x112391c2dd053e)))))) (q (q (q (q (q (w 0x35c51e40458096 0x277c16e872301b2 0xbd439d4723853e 0x58c0bc86610842) (w 0x2fc06b832103f2 0xa7c4ef82dd1386 0xd7c00686650cd2 0xfcc2dc840c947b)) (q (w 0x19841aa842105ea 0x7e40a1816302f2 0xb744e185110282 0xd7c00686650cd2) (w 0xa7c4ef8723147a 0x10342de834a8b73 0x5e4330842105ea 0xa7c4ef82dd02c6))) (q (q (w 0x6744f6873e8b7b 0x189c14e86610296 0x199c07282450ee6 0x16f451c852d04f6) (w 0xd7c33482dd1386 0x187c1ac807900c6 0x277c51e85b900ee 0x360068665053e)) (q (w 0xd7e20b83070889 0x111620f82ef0e7d 0x502041c08302c1 0x16e603c81f70096) (w 0x6fa2dec70d0be1 0x13e22a8453009e 0x9ca386c3910175 0x5dc00442738446)))) (q (q (q (w 0x214a3b9c9a30e47 0x3644f34853879e 0x13ca4f3c2dd053e 0xdbc4b649ed84aa) (w 0x28f612582769473 0x1b3c13a4a4189e6 0x11fa367c2250996 0x1a32521c4550662)) (q (w 0x340fe89c30a22 0x1444345468d86aa 0xd5400681fd1386 0x240bb82f28d17) (w 0x1b2419082dd053e 0x178437486c6948b 0x187c07286271386 0xa340b086c9040e))) (q (q (w 0x1786006819505ba 0x142422a84b710a1 0xd5450486670806 0x1d0433081d903aa) (w 0xa340b081cd0642 0xb7400686c9032a 0xbd40a188048d8f 0x115c18b804d0282)) (q (w 0x1b1c33583330cc6 0xd540fe89c30a22 0x1d043308a4503b2 0x58436481cd0642) (w 0x340ca82dd051a 0x9bc0fd404d8bc2 0x7343648321009a 0x65416e828d02c2))))) (q (q (q (q (w 0x3ac20e404d801a 0x52c3fb863481d7 0x26c3338139024e 0xbcc13d8231014a) (w 0x7540728627053e 0x584103861f03ae 0x35c0038195051a 0xb7400686c9009a)) (q (w 0xc5c18e87ba809b 0x144417a814b100a 0x5e433083551386 0x81c0ec861f009a) (w 0x189c1468161039a 0xb7407281950cd2 0x275a026c6c9001a 0xccc05f866b098e))) (q (q (w 0x1be42eb8667073a 0x1bfc2c3872706de 0xb744e182f50b46 0x1204364800d03fa) (w 0x121a0ebc31d06aa 0x14bc3f089390846 0x16942d587270df6 0x7f44e1851107d6)) (q (w 0xcce17a8355001a 0x1b3c263870b02c1 0x7b40dd89a28847 0x22f421184028a5f) (w 0xf3431a866b11d6 0x7f419983c7079e 0x198c29782f50902 0x34364840703ae)))) (q (q (q (w 0x24b439f41d785ba 0x17d42e581990df2 0x3ac1fb8405089e 0x5e400689c3063a) (w 0x68c33186c905ba 0x36403c87c30e82 0x262c13a89a3017e 0xb740eb866102f2)) (q (w 0x13602686690d92 0x1d120ebc31d0789 0x12242eb868705ea 0x9e433081630842) (w 0x7f416e85111316 0x1341aa86c9001a 0x9ec0bc86608667 0xa7434582450842))) (q (q (w 0xccc13e80e5032a 0x1384364800d05ba 0x49c31a4333809a 0xbbc3f88143028e) (w 0x12c02086610e7e 0x93c0fd841f0842 0xa74137868b049a 0x270c288827d032a)) (q (w 0x138405f8355001a 0xc840698627009a 0x35c06c80090d92 0xd7a211c2dd0666) (w 0x2222297c5f5080a 0x1cfc177839d0df6 0x14bc10581990c3e 0x2fc240800d1386)))))))) (q (q (q (q (q (q (q (w 0x108c13a80d30c4e 0xc8402684e103f6 0x35c06c80090f86 0x108e36482dd0666) (w 0x122417a85470bad 0x144421186610842 0xd5400681fd1386 0x108e199804d017e)) (q (w 0xe6c20583690935 0x12242eb86fb0d0e 0x19843468421096e 0x108c0b1817904e2) (w 0x340fe89c30a22 0x2fc02683550d92 0x1482026c2dd0666 0x914146827b13ce))) (q (q (w 0x8240b082dd1346 0x1b240268665041a 0xc742274333801a 0xe742c9878b0847) (w 0x108a240c9c305de 0x107c27485f30eae 0x270c28884810e7e 0xfdc0d187c30cc6)) (q (w 0xa34334827d01d6 0x584122827b017e 0x1e40fd820d0412 0x19940bc83330006) (w 0xb7400686c9009a 0x3ac202822504ea 0x58419980030f86 0x5e43328209041a)))) (q (q (q (w 0x134364800d05ba 0x123c19f87b48903 0x126c1a785a28937 0xfdc44c84590cc6) (w 0x164c37585bf081e 0x1cec028839d083e 0x9dc0b181ed017e 0x212c112800904ea)) (q (w 0x83410481611386 0x199436482f5001a 0xb742408661009a 0x243ba82728937) (w 0x58422c81ed0376 0xb74006820d0412 0x100c02686650d92 0x108a139c4810936))) (q (q (w 0x103c0b181fb0346 0xe742c985bf0f16 0xfe417a86c91386 0x1afa297c4810cc2) (w 0x14bc05f854786ae 0x126c33382730cc6 0xbd4006820f0c3e 0x198402686650d92)) (q (w 0x151c30f42738902 0x1b240268665041e 0xd3c2ea449b801a 0xde417482eb0b46) (w 0x199c37584b11132 0x35c1ce852f0b26 0x198c200849b017e 0x120433082f51386))))) (q (q (q (q (w 0x9cc1468251048a 0x834104816105ba 0x34364804d0cca 0x1dd413787c28937) (w 0x15d41fb89fa84df 0x58c0f6835708b2 0x126c137814104f6 0x9cc122828d0cd2)) (q (w 0x187c240866105ea 0x8341048161041e 0x34364804d0cca 0x50c4b5426f85ba) (w 0x270c288814105ea 0x134332820f0c3e 0xd1a139c00d0d92 0xe742c986eb06ae))) (q (q (w 0x83c30f89c305ea 0x34364804d0cca 0x198418b8273017e 0x214a137c26f0902) (w 0x8f433542738a22 0xc741e383d10cc6 0x5844e18a390e5e 0x134332820d0412)) (q (w 0x12ba24dc00d0d92 0x126c333884b04a2 0x29c086863505ea 0x198416e80090446) (w 0x83410481610902 0x34364804d0cca 0x2762297c26f01f6 0x8944e184af06d2)))) (q (q (q (w 0x834104816105ba 0x34364804d0cca 0x3941288627028a 0x187c16e822504ee) (w 0x8341048161041e 0x34364804d0cca 0xbd424d41458c6a 0x43c31a81450cce)) (q (w 0x3ec24086610a5e 0x12dc258414584de 0xb041e884ff0af6 0x103c1fb88990cd6) (w 0x199c2df859b0e0e 0x164c2c7816304e2 0xe740fd86350936 0x1dd4025810f05ea))) (q (q (w 0x9bc07d8145017e 0x198416e89c30a22 0x83410481610902 0x34364804d0cca) (w 0x35c111827a828b 0xb740a2832103e2 0x1994106820902c2 0x3600686c9009a)) (q (w 0xcca026c3cd0cd5 0xb74006800302ee 0xdfc07a400d8d92 0x124205ac0b50156) (w 0x8840b0414588a2 0x193425c864e84df 0xb760dc89c48583 0xcce291853b0195)))))) (q (q (q (q (q (w 0xf4613782cd056d 0xae2240c20f03ed 0x8413b43d187a2 0x9da24dc22f116a) (w 0x5ce010817304de 0x97c4e5893509b5 0xc3418584f68963 0x290c0ec845489b7)) (q (w 0x110e221875e8a47 0x9ba297c17904e9 0x14ee13b827902ea 0x13fa2a3c17501d5) (w 0x1302130c3c104c2 0xa3447644c1902e 0x161e16582b48af7 0xa3c2d5c16d04f1))) (q (q (w 0x125c23983668b97 0x179c24f45d58922 0x178610e83f90896 0x13ca2f3c431117d) (w 0x11f432a464d898e 0x98a23ec6570cb6 0xfe40b3844b0f32 0x21a2225c21d05c2)) (q (w 0x624217832b06fa 0x113c251849f0602 0x112c0f2840b081e 0x16fc2a883f9034a) (w 0x15743b585610f16 0xb840b3821d04c6 0x240c18a1a85c3 0x58c0d181f48603)))) (q (q (q (w 0x10be28d86a68657 0x144a225c00d133d 0x145c309455d933a 0x1ec0fd4561801a) (w 0x196e11488988c9f 0x9e2345c1b31069 0x135439b468d82e6 0x27c00446bf8f9a)) (q (w 0x9dc010825510ae 0x27e125825104ea 0x4ac093805d07b5 0x1b1e1b7899680bb) (w 0x1f6187807d0065 0xd2417a831d0cd9 0x1a0433246c98696 0x1b3e00382348d03))) (q (q (w 0x12ba385c29511a1 0x1d3c3b9473b845e 0x1dc24047458e92 0x1d3e0af87b88e93) (w 0x7e23ccc1791159 0x3440a047b582de 0xd6c23147b980f6 0x81c105816086b7)) (q (w 0x5f406a827888c7 0x1fde24c8a248f77 0xd7a402c1131455 0x86a41ac4171446) (w 0x2210dc4550346 0x59c20541138226 0x214e069898a90a3 0x7da42bc07703f1))))) (q (q (q (q (w 0x22263be88698376 0x1a7a209c1470825 0x10c427948bd801a 0x23b60b88a1491d7) (w 0x8240b0492d87fe 0x5024b5c20d126b 0xde24cbc0cd021a 0x9824cfc4b50706)) (q (w 0x25e2130c7070b36 0xc0c17e49c3929e 0xc541878496938b 0x3bc00b8770861f) (w 0x279e126825301e6 0x10024fdc01d12e9 0x252a50ac8cd08da 0xdf42624a2b879e))) (q (q (w 0x10f446684f686fb 0x502262c29708e6 0x343ca4a45817e 0x291e263850a8f2b) (w 0x29260ce89ef12b5 0x34525c3cf0d45 0xa0c0b28262949b 0xa0e1d683ea82cb)) (q (w 0x1e721d6c0630281 0x29123cec00d034a 0x293e0f4826900c6 0xdf624f837d0945) (w 0x8d2528c3ff135d 0x3f42934a538152 0x14942b982c70202 0x119c24a40fd82b2)))) (q (q (q (w 0x14961ff80ea8203 0x15ce0e681d908ad 0x125424b84771191 0x23261b08a1088ef) (w 0x43c3b94a1188ee 0x9d450d84b294ab 0x502259c1791316 0x34c03b899714aa)) (q (w 0x295e03188f494ab 0x292252cc24d0a11 0x94452c4a49841a 0x9dc1c0883e94b3) (w 0x20fe11284cf095e 0x128a296ca1b0a59 0x224412e4a5b87f2 0x1934188891294bb))) (q (q (w 0x67441049138e26 0xffc11288989043 0x11962e9846494bf 0x10ce2198363092d) (w 0x13da2e9c4d504bd 0x298614984370766 0x1e5a531c41f0c99 0x5b45124797863a)) (q (w 0x245648a849094cb 0x1c74533c5790cd5 0x12b41fb890494d3 0x15e431a86630cce) (w 0x6e4334866b0ae2 0x95412382b90346 0x169c38382bb05b6 0x11843f9457187de))))))) (q (q (q (q (q (w 0x19422683bf05e2 0x13f418e89f5146e 0x15e431a866306ae 0x16943ab85990e4e) (w 0x68c0dc866b07de 0x1964df8571056e 0x29a22b8c1d505b5 0x27243e68a2700ca)) (q (w 0x199c1b785c680cb 0x19ac1f785a50bc6 0x1f3451386690286 0x9dc10c822f1392) (w 0x4e409a813700ca 0xd5c35340658286 0x29ae1b784a08b8f 0x29b61e881ab04dd))) (q (q (w 0x106a08ac1b70229 0x53c0324a6f85de 0xd5c1f840658c3e 0x19a41d3857894e3) (w 0x19407281430cd6 0xad42fe82b880cb 0xe6c1b4873a8bfb 0x9dc2fe80bf013e)) (q (w 0x74c15b4a73845e 0x19253bc1dd14eb 0x104097406582a6 0x11c422b4a79856e) (w 0x1de617a877888e3 0x26c253dc0a712c5 0x2472253c4a70952 0x13cc27b84b70742)))) (q (q (q (w 0x247646684f48953 0x29f60ee81d50dc9 0xbc41d283530fe1 0x9dc07388e48fe3) (w 0x29fe149822f0bfa 0x9dc12a80e709e9 0x39e14985fd056a 0x2a064df85cb04dd)) (q (w 0x126429585a313e5 0xb141618663120a 0x68c0dc83a1128e 0xadc27984f70952) (w 0x58416d81851446 0x26fc33583570c6a 0xc7433142c38e3a 0xadc1b781b9077e))) (q (q (w 0xb0c11482470cce 0x1c9c34f80e50e3a 0xd5c1f885a50b32 0xb0e335863507aa) (w 0xefc44982f11165 0x27d4230869f04e6 0x29a40dc8663063a 0xaec27a85010742)) (q (w 0xae415a85f704aa 0x166438382c30bfa 0x16942d387270df6 0x4e409a835707e2) (w 0xf543e681430c3e 0x54c335814f0c6a 0x12fc3f342c380ca 0x128417880ff058b))))) (q (q (q (q (w 0xd2c1a48a370782 0x169439385990bc6 0x19041f8836f00d2 0x2a041ab86670432) (w 0x272431a8a7f01ce 0x4e40a78135026e 0x1943e681430c3e 0x1960a982c30cd6)) (q (w 0x29c41f783a70c45 0x18f430d86cc81cf 0x19fc30486cc8587 0x39e07382c307aa) (w 0x1882161c3150065 0x203a230c35706aa 0x12a620783170346 0x13d2280c4390835))) (q (q (w 0x2ec11b84c90716 0x57c0e8812f0136 0x17c19f84528c43 0x29e409781c10086) (w 0xadc26484a50176 0x17a021c2330452 0x2ec1db812f05ce 0x288c27b84f30712)) (q (w 0x9c408433f836e 0x10e425582fb0802 0xc444b1819f0326 0xcfc02184f509e6) (w 0xadc114823302c2 0x13741db84f48087 0x4bc02f82e705d6 0xcfe11b80070136)))) (q (q (q (w 0x13cc02f83111409 0x92c53c812f09ea 0x1884021833f0492 0x28743534043856e) (w 0x9261e683ee825f 0xcfe1ab83cd0d45 0xeda310c66b0c3e 0x13d427983870622)) (q (w 0x6ac51181608d9b 0x1f340a186208e0f 0x203e3c881608c43 0x22ce38e82c9055a) (w 0x1c1c17383b709ed 0x1b341c6824b07b6 0x7e2021c2b70086 0x91414c818f032a))) (q (q (w 0x1c744df88b30086 0x4e409a81370c42 0xf342c8404380ca 0x180e1e686028c43) (w 0x27ce0d5820703ed 0x13dc27986d1128d 0x5841058a230f6a 0x5440214a0593e6)) (q (w 0x28de0a18a688087 0x189a3d4c7a90c4d 0x1822534c265018a 0x158c37483f30492) (w 0x1ea431380c504ca 0x158c2bc86508ac7 0x5638432 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,516155),(13,96768768532615),(18,128106460790951),(24,954875282531164297),(26,515043509127709532471063355532),(29,1085497268139172013),(33,76171513956543543253409949),(34,792729752087707787),(38,2064477),(39,8707921672960638042284),(41,102816552321087),(46,623985859804967667872587481233),(48,977396031527518352),(50,138551015776409),(62,941344690694856838),(65,828762948294213779),(71,1378133375638200343),(73,1751928294405693446),(79,134702725259445),(86,85837127663781805736271891),(87,1058448728715903115),(90,527418073891008798754985894024),(109,1099011912359174291),(114,12416393279),(115,106394770402078996147732512),(117,127008760971398),(126,307027568038473443340187820038),(128,1139543212648169648),(137,842259452384067718),(138,846779546028187787),(142,1121528814205796553),(143,851283145454321821),(144,121508115734677),(151,684617517473710112),(162,8892389116999019921579),(172,222104838832168),(178,93696215411453015573782569),(185,6899911046515666509959),(192,599232499111751435999570624679),(195,891425031574052344718489616454),(235,190222692925466),(257,95665095319569),(269,777497679965563672640669278261),(286,1139543212648267957),(288,62476312257366017395436919340032163912),(289,103916399558813),(292,1585337445967921184),(302,1139540462124204220),(303,9335151511563211866284),(304,1032515441575166157706788044826),(311,842273747646120104),(313,3246960257982070497306),(321,12987084355170455912521),(352,9150675031733708955702),(353,1049431081818857606),(354,37783248919025603410280454),(366,1058449279075877039),(367,139104597278893),(368,2434173912501107104681488659439663),(369,1819488887966711854),(370,222656742391880),(377,6862977020473640075402),(380,4464630030376622096410),(384,69519950035413760782516358),(387,127008761258150),(391,132504641470601),(397,101716571013289),(400,11745247375),(405,96768767647783),(408,129207784546474),(409,1992356458997280227334),(415,576529475941171217),(429,13577380167729594302541),(430,55617118610871343442477204),(431,9150666051479267508390),(438,1040455770549117063),(446,921139219441970303187357696050),(449,133605831123122),(470,87971266215951),(471,36574175471417936736157721),(476,16644776088),(477,1094478076094660755),(488,6899906535768945041562),(489,193522435792976),(495,16913244316),(496,1585329197147226129),(506,792729753027223687),(521,37782916756028488824365081),(529,199018786078762),(534,4427691501835755511848),(535,544983938792669216),(537,1085494517279621265),(545,5111781311226231937892171847663784),(546,1040432130981437511),(549,11437499272096421175334),(560,16107307089),(561,98967926202513),(562,37480832969660159670714408),(568,1058458625931321514),(571,9187564032779745624237),(573,74960964809927532383223956),(574,73148646198841735922532366),(576,1085463728873414798),(578,9039481123396343283768),(582,72846377854976078946623630),(589,1094477526137757831),(595,9187573052623585460403),(596,108207531289135952628637734),(600,626472622208523650349258932396),(601,1040432681274704047),(608,842274846889312426),(609,38690238422652148112670768),(610,9335174030111305703577),(621,136903225057464),(626,127008760971335),(629,76473745654662473696542925),(638,481919796691214350),(640,1121523314097201318),(641,136355885326525),(647,9335151509361906786461),(649,28992077886),(650,4612231017210124419128),(655,213856219643910),(656,100615448510598),(657,9298240006267967250602),(658,1094503917570801798),(659,222652312666118),(660,224851335921670),(661,224853617901608),(662,828762948562706598),(663,1040432681274720431),(664,2810167),(665,3547451),(666,1860046026913169450),(667,102816485294234),(668,3186967),(669,8523238036351483216022),(671,3547421),(672,3350817),(673,1504248460398968846),(674,3186987),(675,1040455771018829958),(676,3350823),(677,3350833),(678,2892079),(680,3481903),(682,3547439),(683,3350845),(685,3383607),(686,4722645732437975711782),(687,3449143),(688,233104854622267),(689,41875712355470834949500023164694413344),(690,3547447),(691,3383611),(692,4722645739035850784794),(696,1135011022027235484),(697,129206173704365),(698,193524852006992),(699,1090000867430719627),(700,68725382823968),(701,136901614297260),(702,6973675500414321377422),(703,134156726853715),(704,224306009833544),(705,623997044361407791257462669479),(707,1139513522210095258),(708,22482518078),(709,3514703),(710,1121529911972389045),(712,4722884447410233540630),(714,3514711),(716,3383643),(717,3416411),(720,3514715),(721,183625623330896),(725,828762948495548566),(726,14027415690),(727,129758144512204),(729,190770636734478),(732,792729752423284875),(733,56523739179593322934091839),(734,134156727894237),(735,3481959),(739,576509134976057361),(740,3416427),(741,824254950418882710),(742,6936818041062713122950),(745,76473745650166568704188588),(746,9335137996364001443984),(748,37783212016548400826384464),(749,9335169526511208620205),(750,1085489020191482032),(751,576501438931779598),(752,287236849716500806075570118703),(753,3383667),(754,34760417784597621097512998),(755,75264524642109965081100456),(759,205060126621702),(760,134156727894228),(762,73448995856160252103032966),(763,102816753819802),(764,3449191),(765,1884231),(766,9298001285247925452954),(767,1116994424494416024),(769,576529479565295676),(770,1121530463808970968),(771,8633918497494601515146),(772,138548129792081),(773,576511335744536638),(774,76171477315286115515269330),(775,27918336062),(776,28186771518),(777,28455206974),(778,23019388990),(779,168776242905094),(781,85771571306524),(784,4722929496050890965014),(790,16644243545),(802,9150422825756194070571),(806,1139547611231748280),(807,96218677297287),(813,1139544311555645621),(832,131953073455153),(833,183626025746502),(834,14832836817),(835,3383655),(836,3449209),(837,1139539913509134509),(838,6899911046515666370695),(839,1094503917638443206),(840,202317723697256),(841,38690090862202111517982752),(842,190223900819482),(843,38690090862199911957856288),(844,828762948495417479),(845,28723642430),(846,23287824446),(847,27717009470),(848,4722911475605067776056),(849,576511335207518240),(850,576511335341735962),(851,576509136184262688),(852,3099395317540793450536),(853,4722911482202137542712),(854,38689869460746876463071270),(855,102814740201606),(856,100617260703894),(857,1103511113872875695),(858,9150666051479267770566),(859,119311240405195),(860,3023183),(861,824256049930616982),(862,1094503917638443174),(863,16443154561),(864,1058448728514674830),(865,4722645736836559159318),(866,101167351095319),(867,1666395641519497271),(868,1504330933837889550),(869,91277847263391892245962766),(870,1121530462466408600),(871,837769598330101899),(872,1094477525801844870),(873,481919796691288081),(874,1179729),(875,1085496714558021771),(876,837771247731761298),(877,139104596893867),(878,1139543212648366288),(879,1044962122311065775),(880,1139547611231568050),(881,103914385932346),(882,1121528814205984944),(883,1278045),(884,3514721),(885,3481935),(886,4722780862419378454560),(887,3416379),(888,3121499),(889,86322065850502),(890,10537361542),(891,1040432131049119914),(892,3449175),(893,3383639),(894,1085496717980590253),(895,396361852554657862),(896,1040432131183337622),(897,136351656386614),(898,3948017597576326029326),(899,8597025010446761287822),(900,9187573042176412975271),(901,136901614207129),(902,1103480874954039442),(903,1121496924475826326),(904,213310893555784),(905,1139547611231617208),(906,103366643826827),(907,842269349062525062),(908,12550627462),(909,1058448728581857446),(910,12215238719),(911,1062978718233223343),(912,1139547611231699122),(913,824254950284607626),(914,1094504467595583658),(915,3383631),(916,373840005589778438),(917,3246942243583560917006),(918,1058470169796796554),(919,517964540588638234),(920,9298280537558256320614),(921,1508763056686546982),(922,1139547611231748312),(923,2031745),(924,1085494517078286505),(925,1099011913835569335),(926,134154512908402),(927,1044962120432017583),(928,1040432130981970062),(929,1982547),(930,842274297670402223),(931,116560246309013),(932,132502896590993),(933,1085481871218122919),(934,9150670557827942449320),(935,136351858401432),(936,842274297670213779),(937,132505715417264),(938,129206173802669),(939,3383659),(940,3449203),(941,6494024117452704669832),(942,1135037413930442924),(943,9298244509318241452204),(944,136351858475181),(945,833263249520951440),(946,3039543),(947,1094477526070509718),(948,113643749955256794804297784),(949,3416435),(950,91277847263391892178780174),(951,455616342022563348727372857480),(952,977373487780929670),(953,828762948495360138),(954,12282159242),(955,8633913992245169733770),(956,1612345298024587311),(957,129207784136843),(958,129207784038539),(959,1139543212648317098),(960,702640164132347921),(961,139102985822269),(962,1139544862318485724),(963,139102985822317),(964,139100838338653),(965,3481963),(966,139104060407989),(967,103915594293390),(968,96218677321870),(969,69519950030907412308934790),(970,11585073225236054728730),(971,1630362445917151279),(972,1067480117562171565),(973,139102986403949),(974,4722848401019082522671),(975,9187577558973266985127),(976,13873000952519625211960),(977,127557308907632),(978,14020088508102268911676),(979,9298276039463032750258),(980,136349642858551),(981,193521630543904),(982,85770296074299),(983,121510599164104),(984,1044953869195321459),(985,1080963428250878096),(986,792729753027199111),(987,851282596235452572),(988,788217906056077447),(989,1040432681274515591),(990,102816283992218),(991,131949784834155),(992,102814672379947),(993,129204361674891),(994,1914089222441615402),(995,136905573728361),(996,1094477526070542490),(997,139104060383445),(998,2064513),(999,14564253830),(1000,13023977838920633810992),(1001,101716906573991),(1002,76473745650166570851860680),(1003,136905573990569),(1004,1094498968359362743),(1005,828762948898046099),(1006,62128581705790),(1007,576511335744389152),(1008,183626025984074),(1009,576519582350196798),(1010,68724980269118),(1011,378343605217148934),(1012,127007620407462),(1013,1099011915513651410),(1014,1139544860908822701),(1015,1121528813870252208),(1016,70373643386902),(1017,373840555345526790),(1018,1094498966211616915),(1019,6863017558368784269427),(1020,8523206506205483950226),(1021,134702725243050),(1022,4722780862419378110490),(1023,4280162592940008030282),(1024,693638465322098830),(1025,693638465322098827),(1026,846779546430840979),(1027,576509134976057373),(1028,8966176068551893532811),(1029,45634766307334),(1030,103366643826845),(1031,810744151738237070),(1032,8966176068551625236614),(1033,4722645738485490991130),(1034,8486331036855090659496),(1035,102816753819818),(1036,3394597271413970960406),(1037,950360688727310483),(1038,1121523865060974759),(1039,1121523315976634537),(1040,1040455771153162409),(1041,1121529913046130869),(1042,1121498023584923801),(1043,1855553421395558480),(1044,1094503917638443208),(1045,127558852821192),(1046,1139547611231781084),(1047,9150666051479267770536),(1048,98416425255046),(1049,1121528814205984976),(1050,74962256293718159898493070),(1051,117112015749264),(1052,101167352135815),(1053,4722929492203875557405),(1054,9187573055923462799573),(1055,9335146997514868547765),(1056,70729097265498520043225259),(1057,127558851780679),(1058,134156726722611),(1059,102265051635847),(1060,190225914150986),(1061,133603012305043),(1062,188030649557080),(1063,133605830336595),(1064,13208337187768711438383),(1065,1040432681274695833),(1066,481941791152160848),(1067,96768768655505),(1068,6899915548466227757198),(1069,188029844250706),(1070,3023195),(1071,129207784521837),(1072,188021991727129),(1073,12987588770972836552736),(1074,378343605150040070),(1075,124258908258418),(1076,1058442681200525451),(1077,1139543212648317132),(1078,517973337956999256),(1079,3099390813939353968646),(1080,1657393389933256808),(1081,103916265373864),(1082,1085496718383251629),(1083,136903694680181),(1084,196819561537634),(1085,1139547610761617589),(1086,3039579),(1087,1062978719844114637),(1088,103915929870504),(1089,76473487157030168680571050),(1090,4169450597799847788561),(1091,139103053611165),(1092,1058470169058599051),(1093,1085466478122434705),(1094,132503232192657),(1095,1103485275349622938),(1096,132506990485680),(1097,1540414696908734471),(1098,1094504467595583690),(1099,1044962120432017577),(1100,1139544311555596466),(1101,1040432681274646678),(1102,38690238436154701194428448),(1103,9335147005764091478195),(1104,1089975025887764626),(1105,8929066404872709161106),(1106,1139543212648243404),(1107,1099011914909311157),(1108,1058449279075721355),(1109,188023401283666),(1110,130303873360038),(1111,1058449279075852442),(1112,9335142504913780211913),(1113,467997858847361809557899821119),(1114,1094477526137757862),(1115,534854176828936409132123234440),(1116,1139514622124392616),(1117,11585325427914766245938),(1118,27717009467),(1119,8560329705972183711912),(1120,1139544862318362829),(1121,8929061901822569136274),(1122,1089998115900416135),(1123,136905572950073),(1124,132505379938449),(1125,127558852821209),(1126,136903761952921),(1127,1139539913106604205),(1128,1121498024121827481),(1129,1139547610493149365),(1130,14832787602),(1131,1139547609687875765),(1132,73146948904729977818603690),(1133,8929070911221921120426),(1134,4722888963654916128830),(1135,127008761233513),(1136,842273746773524627),(1137,1612416766616059942),(1138,1121529912375042229),(1139,842273747780214938),(1140,1139540462862180509),(1141,1121530463808970936),(1142,1121523315976298665),(1143,1121523865061089449),(1144,139100905865373),(1145,132506721845329),(1146,87970997714971),(1147,3099390813941367234566),(1148,378343605150343191),(1149,188024206712920),(1150,576523981134954558),(1151,8966176069101918019757),(1152,75264192600716640590872729),(1153,1139539913509036205),(1154,32342381632881182139219997),(1155,1121530462130856089),(1156,1094478076094898330),(1157,1121529911972421813),(1158,53199119357155448965939336),(1159,1139544862318100653),(1160,1139514622124433576),(1161,76473745663680668939780273),(1162,76171514199765411257778348),(1163,9187564044322335940742),(1164,1085496716772614289),(1165,900817241917956230),(1166,1121530461325557913),(1167,1139547061341741273),(1168,121509726724252),(1169,121510599155912),(1170,1121529913046376658),(1171,9187577559523157213353),(1172,842261101517365390),(1173,1094477525197996179),(1174,9187573052624927580329),(1175,75264524642109967362801817),(1176,6789163015433541066887),(1177,1121523315305160857),(1178,1085466478122492072),(1179,188024206589974),(1180,188024206590022),(1181,8965964399367460831366),(1182,1139547609419415733),(1183,1139547609687883957),(1184,9335174031760506552529),(1185,1139544312226742453),(1186,1099011914573693074),(1187,1135041812513890484),(1188,8929066404873044705419),(1189,1558296054108479517),(1190,74962367014719950362837190),(1191,70729023428980979902275750),(1192,103366643802251),(1193,1058448728716075162),(1194,4722762844718978277402),(1195,133605831155925),(1196,792729752825897095),(1197,1053944579802652841),(1198,1058449279075868826),(1199,1094503917571219660),(1200,1085463729074946190),(1201,14564352146),(1202,1139544860908757171),(1203,1139544862318485692),(1204,1044962122311000233),(1205,132503232192687),(1206,396361852151971866),(1207,129207784259722),(1208,8117414157133615882380),(1209,70427603630808318149271692),(1210,1049465169229701254),(1211,1121529913046163637),(1212,1040428282691272873),(1213,103366643761299),(1214,1085497266528559277),(1215,9150670557827942441133),(1216,114912589840528),(1217,1135011021960085660),(1218,8966135548799832473746),(1219,8633913992245169840270),(1220,183625354436625),(1221,1040432681274695830),(1222,1085495065357689003),(1223,8523413684433464967302),(1224,65289853522526062886723734),(1225,1040450824424702118),(1226,1139544860371943580),(1227,720662262310920334),(1228,136904767873113),(1229,1878064824006098994),(1230,15975159617400802197542),(1231,133605830836370),(1232,127008760782983),(1233,101167352037514),(1234,1121528813870399654),(1235,84122774159498),(1236,109412029912708484048576559),(1237,56524034363536096271450254),(1238,1139547611231699161),(1239,9335174031210683580598),(1240,9187577560622870315190),(1241,183625354706958),(1242,13577380161131920097297),(1243,1085496717980573866),(1244,183626025746446),(1245,9335151513209392218258),(1246,3039585),(1247,842269349196808334),(1248,103366643761291),(1249,579425760714622238660811366566),(1250,14027382918),(1251,846779546095444141),(1252,16912711773),(1253,9335169527061367193780),(1254,842272098110234792),(1255,824256600088977543),(1256,9298276030114432434290),(1257,1085463729074913426),(1258,1585337445162614816),(1259,75264635363083714307678358),(1260,3246996286779089461274),(1261,133602945056915),(1262,127004801458239),(1263,12483674175),(1264,127008760971407),(1265,1094475326510383247),(1266,100065357193279),(1267,467996044942069503757403734160),(1268,12483739711),(1269,102265051127866),(1270,1121523863249158325),(1271,1139543212648366256),(1272,8486335539904828006570),(1273,842269349196734606),(1274,183625623142470),(1275,810745251451175057),(1276,851283145991192733),(1277,1049465169229701263),(1278,65288783476248604570755208),(1279,1058444880224018600),(1280,80274080784522),(1281,1589834447854387250),(1282,41875732650261351184474088104447295626),(1283,36574286102347181608861728),(1284,1139547611231781052),(1285,435806883542358030672054009992),(1286,9298280541963685331113),(1287,190222693007386),(1288,9187564032777598115985),(1289,1139544860908757149),(1290,76473745636653573416362137),(1291,8523413671788208767118),(1292,8892398125847945208020),(1293,96768768655499),(1294,1245273),(1295,138554169589835),(1296,1103483076057931942),(1297,128104850071694),(1298,8929061902373466046630),(1299,2031705),(1300,73146875099735434166681735),(1301,190221015015453),(1302,127555698098265),(1303,14564303000),(1304,8634098642579275219111),(1305,4243147488357169471514),(1306,1558294404841218122),(1307,1135007173333753944),(1308,517962340625858586),(1309,196819561537574),(1310,1103483076057931926),(1311,10469253145),(1312,9187523484988258820246),(1313,9298240006267967209642),(1314,87971266150423),(1315,1139547611231649980),(1316,9335137971074227364009),(1317,576504736929546269),(1318,576504736728219677),(1319,51513710520553151382511397457199751206),(1320,9335174031210683621558),(1321,950361788171845811),(1322,55617339998821825989779601),(1323,87970996772879),(1324,139104060121269),(1325,13651108587333000773682),(1326,9335137998563628777648),(1327,9335147005214604058805),(1328,1121523314298642585),(1329,1139547611231354985),(1330,73146875104243433854066857),(1331,138544371187744),(1332,11437665906931901325362),(1333,203417436708914),(1334,56524034381555443455729818),(1335,127558852329543),(1336,1585337443752869905),(1337,6937208079677814569283746054488152),(1338,1067456478330593434),(1339,130304678666394),(1341,14564352155),(1342,1121528813870096557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076050,get4 s2076050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c11487a90581 0xb0620f870709d2 0x27d43308843089d 0xb041ab85a3063a) (w 0x1d5c33486890cc6 0x16a40d181b90e4e 0x22cc12482b70b4a 0x26fc2b1866b0c3e)) (q (w 0x50c09c8135146e 0x10c032862d0f9a 0x50c533404382a2 0x1ed2160c065143a) (w 0x5845028009032a 0x164433382290466 0x260c1d480c512a2 0xb0438e89f30c4e))) (q (q (w 0x4e40ab87cd0286 0x191c02180651392 0x191c3d48a688583 0x24142bf86668ac7) (w 0x189c25b84b910c2 0x19a432387a9140e 0xadc0d181b90cc6 0x19ac31a89f31306)) (q (w 0x159437d85630e3a 0x18b41f785b10b4a 0x4e409a89c90582 0x1940a1804302ae) (w 0x1862021c2190f9a 0xea43178151067e 0xb063e680650286 0xcfe53682910b55)))) (q (q (q (w 0x158e16081430af1 0x5442bfc6090d4d 0x1f340a182c10ac6 0x128417882c48583) (w 0x16642f18939077e 0x169406180c10df6 0xf341b782490b22 0x12822b1c3a90c86)) (q (w 0xbc40608349058a 0x164439385e30026 0xf341b785a50e56 0x199c124835700d2) (w 0x19ac1d485630c3e 0x54419f80138c4e 0x50c1608135026e 0x10c11782190f9a))) (q (q (w 0x30c43240c180ca 0xefc07f84bf0493 0x28cc2c889390942 0x1bec31a866706de) (w 0xfbc2d285e30b32 0x189c33582c18fbe 0x3044e48a1d058b 0x8643e680650286)) (q (w 0x15fa060c043045e 0x1f340a880130af2 0xb12009c1430c5a 0x1f340a180131392) (w 0x5b40fc40138c5a 0x1aec0fc42c58416 0x26fc0b0833f82da 0x4c09c8135026e))))) (q (q (q (q (w 0x10c11782210182 0x199a009c0650432 0x1a3c33340438c42 0x13d225fc6630183) (w 0x5822b1c4d5052a 0x16ae263857f8fae 0x233230cc0bd01e9 0xb2c0b0462188da)) (q (w 0xbbc49c462d859e 0x1a3e14581608c87 0x1a4a383c277051e 0x142428684b7078e) (w 0x57c0e988d88d27 0x1c0e0897a8e57 0x1cac12f84d5046e 0x1ea642082b28e57))) (q (q (w 0x1ed621e82130921 0x1a9a420c2cf115d 0xb3c53a484386aa 0x10e450a85f0915f) (w 0xa5c3eb864d0762 0x22ce263822902c2 0x1c4668563046d 0xadc39581c108e6)) (q (w 0xd5c5254237915e 0x16c2395c61f0c6a 0x50c39548d9933a 0x11da395c153029e) (w 0x243c0e684d314ba 0x241616788af056e 0x119c0b082cb046d 0x8de48288b3098a)))) (q (q (q (w 0xe841b78a0307d9 0x13cc27b8667096e 0x58414b843d0c9a 0x241410c823710f6) (w 0x79c2a683ec846f 0x124427b81fd0742 0x68c14b84c5087a 0x8dc2c382b902c2)) (q (w 0xd5c03483cf120a 0x147430f86350cca 0x53c09a81530c82 0x79e39580650286) (w 0x171a11bc4c50f69 0x1cdc334861f074e 0x79c2a6c14302a6 0x1aac3c487de83cf))) (q (q (w 0x1e2620f88f28b8f 0x1a3614980d50d19 0x118434088d907e5 0x13dc1d083b30baa) (w 0xa4c320818d0326 0x23641f847b582c6 0xf1c48284610d02 0x1ed413788af0a1a)) (q (w 0x58c32082b70346 0x2366034861e8f6b 0xfcc2d8855503d2 0xecc2ea84610d02) (w 0x6340c984f70742 0x19043da82cf02c2 0x1a060b182210526 0x245c0c684c50921)))))) (q (q (q (q (q (w 0x1994482868d02c2 0x9e434082210a3a 0x4d409b815304ee 0x79c03281430526) (w 0xba43a9861883cf 0x22bc4e546198baa 0x1a0615a8161045e 0x23ce0b087b5859e)) (q (w 0x19820f3c1e70a99 0x169439386630b46 0xe842a6c46110c6 0x2400b817d01ea) (w 0x6c41c680bd120a 0x210415b850d0a12 0x9e43a882cf115e 0x1c7407282770442))) (q (q (w 0x6f419888cc915f 0xecc2ea854d0012 0x64c20184f70742 0x584346853b031a) (w 0x8bc13c8751115e 0x1c7407282770442 0x1a360ad87b48bab 0x12c615b81bd0961)) (q (w 0x1c9c33287e10cc1 0x218c22c85a5062e 0x12c41568a270a9a 0x64c20180090c32) (w 0x14ec0b98191031a 0x8842ea868d02c2 0x54c13b8279045e 0x1d440a78135026e)))) (q (q (q (w 0x1940f380e50e3a 0xe4405e40658286 0x1f443d541738132 0xf3431241e786aa) (w 0x12c61c8874688b3 0x9e22a6c2c9111d 0x175614782130e96 0x233230cc26f0e0d)) (q (w 0x293431a436186c2 0x194c0a18357029e 0x1b1c43e8a2a8d1b 0x12dc263866706de) (w 0x23342b181608e0f 0x1424487833b098a 0x1ccc4c444c58a16 0x19842fd841f02ce))) (q (q (w 0x2622399c60509e2 0x23ac2d286610e4e 0x1ccc1d080ed07da 0x53c31a83cf0e0e) (w 0x1cdc28e866506ae 0x50c30f868d0f9a 0x19432986470c82 0x69440940ed82a6)) (q (w 0x1aa61e486a88d1b 0x1c1e03289df0e55 0x28ac1a5839307d9 0x154c2cd858b0dd2) (w 0x26022a7c3cf0a9e 0x119c22b81011122 0x154c0d286628aa7 0x7ac0f481a303fa))))) (q (q (q (q (w 0x58c1ab80690a9e 0x54c31a82790c3e 0xa4c332814f026e 0x1c1c3e687370a3a) (w 0x19040a180ed0ca6 0xb92032c06513be 0x13da076c3cb0792 0x1c54004454f8862)) (q (w 0x402383c22f0936 0x6cc46d47159116 0x158c395ca5102c2 0x20a44a347339266) (w 0x10c447584f70766 0x1eae24d80088e97 0xb3c3dac1b1056d 0x29dc0d984548fa3))) (q (q (w 0x3bc1c5874690fb 0x5d40b0474781ee 0x267c40485870802 0x222e3e8822f116a) (w 0xb3415b81d1024d 0x1ed616687b4911f 0x1b42457c0b10011 0x582454c2b51152)) (q (w 0x5c3a349518496 0x1d1e06a883904f2 0x13da41cc21110e9 0x21d646682ed0876) (w 0x3ba4c1c43d09ed 0x9c407b499d816e 0xbb45308315102a 0x233427b84f509a6)))) (q (q (q (w 0x11e428642718526 0x202501c2d507b2 0x191433b4a0580aa 0x226e147889a8c8b) (w 0x884503c28b1029 0x33c4cf4a1582ba 0xffc2a34a3784ee 0x13961fb84e49497)) (q (w 0x29760ce818f082d 0x42a497c8cb125d 0xfaa000c0010a7a 0xdc41a18729074a) (w 0x42e1e683c10d2a 0x22a2000c0950001 0x256088814101a2 0xd0e1ff89a11021))) (q (q (w 0x11bc22888b30565 0x158a29eca09135e 0x106a310c87b0c42 0x3c2408c3a10c86) (w 0x5841ee802b070e 0x142c237833b0242 0x25bc00484a50a12 0x8a409d81110232)) (q (w 0x48615982b712f6 0x142428584510b79 0x23342b1857e9153 0x131c504846f08da) (w 0x22ce1fb840e8aff 0x44408c87470011 0x3ec0854a698ea2 0x7a4031806d0282))))))) (q (q (q (q (q (q (w 0x144c2d086e90aaa 0xd542ec410b8d36 0x121428541e988ba 0xa0a242c3c707ca) (w 0xa5c4c1428386a6 0xa5426584f48bb3 0x28ee0b38a3a9307 0x29b651d87890b45)) (q (w 0x21d427a839101e5 0x293a43ac293119a 0x15942aa855d0f82 0x10e427947c18a26) (w 0x29d62638297149f 0x1aa253cc10f1005 0x1f7421584290796 0x8741b784a28857))) (q (q (w 0x157415082628d53 0x290253fc5130aca 0x9723a5c74b0862 0x19e2540c83314c2) (w 0x76c0944a83879a 0x73c02741db85b2 0x2a436c4a8588aa 0x12b236cc4ab095a)) (q (w 0xf72529c4ab14a6 0x1434448838d110e 0x15c0404a878a12 0x17c202bc0e9119a) (w 0x13d427983b10822 0x2a2619882ec81d3 0x149a545c0b1024d 0xcbc2864a8d8212)))) (q (q (q (w 0x10c44974a8f88a6 0x115c15d88ba925f 0x13dc26d86b704ba 0x2a3a35bc94109a6) (w 0x29f40b048bb950a 0x2a040ba88d3150b 0x34c14982790862 0x245c44387469503)) (q (w 0x25ba3a3c64d105a 0x15743e081a30232 0x1fcc42487c0922f 0x1de41fb89168f83) (w 0x212630985bf02ce 0x68c22d889f0565 0xfdc202844f0892 0xcb421a86dc913f))) (q (q (w 0x22542d781b302c2 0xffc32d84670efe 0xbd41fc85e4912b 0x1a0c53686648bcb) (w 0x15742c585bf03fa 0x59c18e869b0c26 0xdbc10e85e48abb 0x13141238a52922f)) (q (w 0x199c39b84c70e42 0x1f3428e8665122e 0x59c32981a50aba 0x78c3e047218c8e) (w 0xd341a8835300da 0x162c2d081a70b46 0x59c18e869b0aba 0x168c1f488fa8abb))))) (q (q (q (q (w 0x1de42e0858b0b2a 0xa5c48e43e987f2 0x13142f8862d05d6 0x19941f48667098e) (w 0x15743e687370a3a 0x19842fd84010e42 0xf121f4c6630c8e 0x263c3f980d111ea)) (q (w 0xbdc178806300d6 0x1a0c4dc845f05de 0x72c07e445f863a 0xf143ce8165097a) (w 0xdbc10e86c70fca 0x144c2b2869b0b42 0x263a07ec6110eb2 0x2fc068839d05de))) (q (q (w 0x15760838a8c82cb 0x72c1e78695058d 0x15a41e182ab047e 0x16d42db85570aba) (w 0xe9c44980fd07f6 0x117c332892f0cd2 0x1e2c3cb844f07ee 0x162c2ca85a10a66)) (q (w 0x1c7434d85130c26 0x694203831d0c8e 0x2a1426240fd8c82 0x19342638295052e) (w 0x19944978431080a 0x1f3439b823f8a3a 0xbbc46f8690858f 0x199422fc68308be)))) (q (q (q (w 0x131618e8641125e 0x227c1678a7502c1 0x112422d840510f6 0x2344279455787ee) (w 0xadc21884a514fa 0x3ec332890b0572 0x1f9434a845d06d2 0x11240d185570cd6)) (q (w 0x13141fb8405089e 0x1316331831d0e3a 0x3ec4c789a10281 0xdbc49c83c505de) (w 0x232c0c880f68aaf 0x157652e8435082e 0x264222fc31d08bd 0x12dc2f884ab12ae))) (q (q (w 0x107c27484e304fa 0x117c332855d117e 0x19040b285570cce 0x16842ca858b063a) (w 0x1a7c2f985d70d36 0x1fca22fc3a70e3a 0xa0c3f183eb06a2 0x18d4168889e8e43)) (q (w 0x1c841e683cf0cd6 0x117c1fb844f034e 0x131433483a71126 0x1ba42eb878b0ca6) (w 0x3f42c585950b42 0xb1c34d869f0c26 0x194331831d07d2 0x1b1a07ec71d0c82)))))) (q (q (q (q (q (w 0x29fa163c8fd1332 0xaf4295818b0312 0x19ac25b8603057e 0xff44d789b10b6e) (w 0x59c22382c70cce 0x1de41fb86110eb2 0x184c2df8a3b083e 0x1ac1a6418b8c8e)) (q (w 0x3242db85290fce 0xe741fe836b06e2 0xe9c21388fb0732 0x1de451d818b0cd2) (w 0x184c2c585950b7e 0x198422386470d36 0x22ec2d7418b8bf6 0xd441a987f2857b))) (q (q (w 0xd1c1df806b00da 0x7f402b42bf869a 0x79402381410ac6 0x68c0df804b02c2) (w 0xafc18b84570eaa 0x16844c4861f046e 0x17041e385550b16 0x1de42bf882d0b86)) (q (w 0x119c15e83f70806 0x1f3439b851d0cca 0x1c7403286530316 0x19840b385fb01fa) (w 0xd1a02bc6410c8e 0x62e3f38167946a 0xe941d180c9018e 0x162c1b788fd073e)))) (q (q (q (w 0x79634d85a10b2a 0x13ec0e584830409 0x12dc2a583cd0c06 0x26bc4d885b70cd6) (w 0x6240f2866707fa 0x26243bc8a3b07ee 0x184c2c586010b7e 0x191c424869b0d3e)) (q (w 0x1ac2934189888e 0x109c39485b5069a 0x28ec1b880c907fa 0x16fc1cc839d0ef2) (w 0x1a6c309858b0b2a 0x62433483a711fa 0x17ec33084470c8e 0x58427585d88313))) (q (q (w 0x16bc0d9832d065e 0x72e233877f08a6 0x5844c482370c3d 0x14f42e082cf0b16) (w 0x72c1fb84030ef2 0x1cdc28e86210cca 0x198402b81890f9a 0x191c38e864100ca)) (q (w 0x107c480405781fa 0x116c2368691119a 0x86c0ac4189857a 0xb9422d81c90402) (w 0x107c1ad86910912 0x1f741d083a51202 0x62433583cd07a6 0x1904497866506aa))))) (q (q (q (q (w 0x62632986470e3a 0xfdc1ff86a90ccd 0x5342a0858083cb 0xf241e584290406) (w 0x1a442178487079e 0x119c33283550fba 0x1a7c2eb82bd08b6 0x199c4af80f2829b)) (q (w 0x286413e84b90172 0x58427484e308d2 0x22fc48c841f009e 0xd3c1ab855d0c3e) (w 0xf343ee83eb0cca 0xe9c0b2814d0cd6 0x1d640f281890cd2 0x1ba429985d70be6))) (q (q (w 0x144c34f86110b2a 0x1c7406e86530d36 0xf2447c404f8c8e 0x1f7449c89370aae) (w 0x207c45c418982ca 0x199c0c483a10e66 0x191c38e862114a2 0x5820f2c92f0cca)) (q (w 0x115429581b30476 0x160422d81c90402 0x107c1ad86910912 0xe841d28901103e) (w 0x19ac1e683d30fba 0x24bc332835503ca 0x16842ca804f0c82 0x1a7c2eb869b0dd2)))) (q (q (q (w 0x250436e41c98e3a 0x18d20f2c43108ce 0xf3c28582018dc6 0x18b2101c4f9078e) (w 0x1f741d087331266 0xa7c0f286650406 0x20cc1b08762840b 0x86e47586050dca)) (q (w 0xe84499882509e9 0x114410d86650fba 0x3ec15a82b90eaa 0xf343f283c1062e) (w 0x86425b82050cd6 0x199c1b784a311ba 0x1d640e483f707fe 0x1c7434d86110b42))) (q (q (w 0xc5c2ab41c9809e 0x2254233866708a6 0x4841a182b4840b 0x18d408882d1012a) (w 0x6243ee8667079e 0x191c0b282050cca 0x72433483a7009e 0x165403280fd00ae)) (q (w 0x25638e869b0b42 0x12ec3f38203077d 0xbdc17880c7096e 0xdbc49c893711ba) (w 0x2541fb83ff0cce 0xe9c027829f0c8e 0x3f402b81c90cd2 0x1a6c2d0859500ca)))))))) (q (q (q (q (q (q (q (w 0x229c33340958e3a 0x107c27184b70972 0x5942ae88bf02c2 0x12e446e4121874e) (w 0xfdc1ff866706de 0xd5c30f89190242 0x1f741f58665069e 0x17cc04a866b079a)) (q (w 0x1a6c34f85950dd2 0x19a41d3804f0e3a 0x19407e80570392 0x15cc3f48980809f) (w 0x112c0b081631072 0x87435b827d052e 0x119c41986e50862 0x584167872a812b))) (q (q (w 0x17640c688108243 0x165404a86530242 0x17b42f585650a66 0xfdc25b86bf093a) (w 0x119c0f286e506de 0x1994333892f0862 0x1f3439b851d14a2 0x1c7407e8057009e)) (q (w 0x84430f404f8c8e 0x15e1a78357092a 0x240204ac68b0579 0x1a2c0b040fd9196) (w 0x596173894c8243 0xdbc10c81630bc9 0x626069827704f2 0x194a0e4c04f0526)))) (q (q (q (w 0x8bc07d89df0d1a 0x34c51b81410432 0x177a0f2c64100c6 0x28dc117831d13be) (w 0x199c0f2820585ea 0x13c03282930392 0x72620086630cc2 0x6241d380e511f9)) (q (w 0x1aac427896c8437 0x3940a0831d01f6 0x34c17a83a704fa 0x177a0f2c06303ca) (w 0x199c0f282f5063a 0x19402784010436 0x198433181c90cd2 0x8dc0728204846f))) (q (q (w 0x19a410d866703ca 0x198402780650392 0x13da0e4c4010cc6 0x184c1d085bf11c6) (w 0xbd413c88fd02c6 0x1984027829301a6 0xe9c47e41e58cce 0x79433486670cc2)) (q (w 0x1034531866a83cb 0x184c0f185bf0216 0x58c07d86531026 0x9e40a08219045e) (w 0x18c06982f504ee 0x12a41a6410b8526 0x154437585bf03d6 0xbd413c81630c26))))) (q (q (q (q (w 0x129427941e381a6 0x42c14981e2840b 0x42e027864100ca 0xe741cc80910665) (w 0x1b417a83a70c2a 0x19a412d80dd00d6 0x5841128a0680d7 0x2fc33289190baa)) (q (w 0xe7430f834f06aa 0x1bac37c89891366 0xbd432086130c22 0x1ac33483a70cc2) (w 0x19840e481e50216 0x1df2035c641009e 0x7411780090806 0x34c0a0827704f2))) (q (q (w 0x277c0728a690ea2 0x19402781c900d6 0x19840c4866680d7 0x1ac02787370526) (w 0x131c1d885f080db 0xa4c3e6806d0e26 0x198c035804f0e6e 0x28540e5406d8802)) (q (w 0x100a048c4671176 0x21d417380910e8e 0x119c14980d304f2 0x147433287cd00da) (w 0x194027806b0e6e 0x1a443c384a080d7 0x1f8c2eb8759078e 0x22036c69f0c22)))) (q (q (q (w 0x277429d87510fa2 0x9dc10c806d13be 0x3ac1b7841f01a6 0x13c14987bb01fa) (w 0x1ac49786650cce 0x3a2036c663080a 0x34c13c806d098e 0x1b6027829300d6)) (q (w 0x107c1df885d10e1 0x24bc33280fd06de 0xc740358667080a 0x7a2048c3cd0cc6) (w 0x24bc07e8665083e 0x9e407484b7094a 0xf3414980d304ee 0x13c036866b0122))) (q (q (w 0x1f32036c66300d6 0x1b6035806d047e 0x24615e809504dd 0x1ba41f58a030dcd) (w 0x234c2f583a102c2 0xfdc20884a309ee 0x2a0433283550122 0x9dc10c827108da)) (q (w 0xa4c069827902ea 0x256149874a8123 0x175c18b885f0d21 0x9ba085c69f0fca) (w 0x42c4ef89dd10fa 0x5d413b80fd083e 0x3f614980d304f2 0x13dc2798a41128d)))))) (q (q (q (q (q (w 0x25433280fd0822 0x34c13c80910cd6 0xa4c035806506de 0x246333806d009e) (w 0x3a40da84c91511 0x208c075800902c2 0x2441ff8a4b1096 0x1ac14987bb14c2)) (q (w 0x2a02048c06d009e 0x1f3428e866508ce 0x13c035806d0122 0x107442d827880db) (w 0x25623988328123 0x23406585390e21 0x24e41e2889305e2 0x1bac1e483cb126e))) (q (q (w 0x184c3f186f90b36 0xdbc18e86110c1e 0x277411088f28197 0x34c13b80cb13be) (w 0x1ac027825b01ba 0x1b433483a70e6e 0x199c202854701d6 0x13c03587bb0cc6)) (q (w 0x204c52b81ea8197 0x194c28981a50aaa 0x864117816313be 0x194069827704f2) (w 0x1b43208737009e 0x32e33180cb01d3 0x13a420f86430829 0x1a7c30885f30df2)))) (q (q (q (w 0x105a07ec667080a 0x13a4256841f04d6 0x1a7c35585f3096e 0xec487410b84fa) (w 0x1fb4242403b88ea 0xd543ee842f078e 0x13a420f803b0cca 0x1a7c35585f3096e)) (q (w 0xa3c14581610077 0xe9c065827d01ca 0x1b43348737009e 0x199423a80568197) (w 0x1d0c3f2405786aa 0x32c33580e9063a 0x69c39040e98cc6 0xc741e68893089e))) (q (q (w 0x1be434f85a5074e 0x1bac30785c90c22 0x42c1fb81898c26 0xe9c074827d01fa) (w 0x19a439b806b009e 0x32c335864100da 0x1e0430f40cb8cc6 0x14ec40181410f6a)) (q (w 0x1eec06980090e32 0x32c4ef80e50ea2 0x198c035804f00ca 0x534345853a8197) (w 0x12841fb84b90cd6 0x1d6413b82190946 0xec33540e98c22 0xa3c145851502c2))))) (q (q (q (q (w 0xdbc06980e904fa 0x1cdc035804f01ba 0x19a41d386670196 0x1a2c0a640e980da) (w 0xe9c1ff8a5f02c2 0x19940da89b681fb 0x8943ee800902c2 0x19ac51b83cd1096)) (q (w 0xe9c39b80dd01fa 0x1eec2a3806d0cd2 0x32c07483ff009e 0x13c1d3810b00d6) (w 0xffc03686690e6e 0x1b6065806b01d2 0x1240238a7708ad 0x34c0a080090a76))) (q (q (w 0x39453487510f76 0x1b14251404793be 0xdbc37c8759126e 0x3a637884fa8093) (w 0x1ac065804700d9 0x582023c065009e 0x1960cc804f839a 0x12b2010c02101e1)) (q (w 0x9e2035c24704aa 0x20fc285406d81a6 0x133c12f40cb899e 0x1b3428540fd82be) (w 0x53616984d50217 0x13da0d3c4db06c9 0xd404489730626 0x85201ac15100b6)))) (q (q (q (w 0x133c54388b106c6 0x8f428483d9110e 0x17da0dac15f08ce 0x1b3452341c98222) (w 0x193451241cb898e 0x1e8a0f1c1750872 0x24f20f2c34f06aa 0x44434041e9851a)) (q (w 0x58402b86a683d7 0x78402386270752 0xa342e38668842b 0x11c31383a9042a) (w 0x856478827d03c2 0x86e263822f1375 0x854110c8070c69 0x78402386270752))) (q (q (w 0x8de26980ba842b 0x8fe285813112e2 0x8fe11f83c70c15 0x58414e805700b6) (w 0x51c31a81430752 0x189c10a814b0c3e 0x198a138c1e1008e 0x1e2c3328797036a)) (q (w 0x116c1e386130fba 0x94452c86530a16 0x18d41d482710392 0x11c3138215028e) (w 0x51c31a88f103c2 0x7840238627042a 0x142c05f8a3c836b 0x1f7c37c83c7126e))))))) (q (q (q (q (q (q (w 0x58406586670c22 0x189c1d4812f00ae 0xfac17880ec825f 0x16942ca839d02b2) (w 0x1a6c06f8289050e 0xea4334803b0d3e 0x8fc0b08057038a 0xea40b0805700b6)) (q (w 0x187c0a386350286 0xee313812f0296 0xbbc06f87a10829 0x12449c893707ee) (w 0x17cc33086110b2a 0x1a7c33488fd0d36 0xec065814d0cce 0xea409781470c6a))) (q (q (w 0x2934329403b8c4e 0x15c16a82cf0c6a 0x58416982208197 0x23c431a40cb8196) (w 0x6d401d80cb028e 0x78402386270752 0x1a7c24288268077 0x1cea065c3a90d4e)) (q (w 0x199a076c767109a 0x208425e812f87fe 0x10840ff86610856 0x198c4f78665090e) (w 0xf1c283845b0f2e 0x1e2c25b83eb09d2 0x1aac2d285d70be6 0x18d4371869f0c26)))) (q (q (q (w 0x79406586a7028e 0xa440ca819d0cd2 0x189c1d484f904fa 0x32e01d81e1008e) (w 0x9e409b813f010d 0x84c0f28193033e 0xd541ab86650c3e 0x12fc2fd414d869e)) (q (w 0xe7449b879705de 0x1a6c30985950f16 0x4ac116870c82b3 0x199a0dac111056a) (w 0x19a421681cb1272 0x107c0ac80df09ce 0x198c23386650d22 0x184c2ca878b0f2e))) (q (q (w 0x116c0da86530d36 0x574285850d096e 0x50c2f985d7030a 0xfac1e483cb078e) (w 0x16941f981470c6a 0x32c0a683a90d3e 0x78402386270076 0x5d42108660830b)) (q (w 0x2fc3c282790cca 0x116c3cb81590cc6 0x13a427384b70a0e 0x17ea0acc6130f16) (w 0x37c1ce82ef112e 0x37e34d859502b2 0x9e44d1813f1409 0x5660cc8193033e))))) (q (q (q (q (w 0x78c33388fd0cc1 0x56406f86690c9a 0x187c0c282d10dc6 0x51c0a583c70c6a) (w 0x17cc1f983eb0286 0x32c0a6869f0b4a 0xea427c803b02ba 0xee0f080470c4e)) (q (w 0x22a4065ca330ccd 0x205c3d4863501f6 0x9bc12881c90bee 0x189c1d4874f053a) (w 0x12dc53540df93be 0x86411786db0cce 0x18d20acc2b5056e 0x45c088821b0196))) (q (q (w 0x16942f1815901f6 0xa340b0805707e6 0x11c31383a901be 0x8dc44740cb93be) (w 0xadc0b0822d0db6 0x4440e481eb056a 0x32c0a181470c6a 0x24444ef80470c4e)) (q (w 0x30c43740cb93be 0xdbc2c88769077e 0xad417f822f0cce 0x37e1d48111110e) (w 0x3fc0c2c249077d 0xbe41b785911272 0xdec1c0873b0cce 0xcec06f863507ba)))) (q (q (q (w 0x80c37d85990d12 0x12dc2d285a90a16 0xea4349869707e6 0x28040a040df801a) (w 0xadc136822d0eb6 0x18d430f8111056a 0x37c0a181470296 0x9f44ef80470c4e)) (q (w 0x79414886690336 0x37e0658195033a 0x1d9c1b480bf1031 0x61449c41c98e76) (w 0x199c1b785910ed2 0x166434480ad0392 0x16942d4853f0df6 0x1a5c1f984b70b62))) (q (q (w 0xb4431a8147079e 0x19a40f280df0576 0xa440ca818f033a 0x189c1d4827d0196) (w 0xfca056c9df008e 0x58402b8159137a 0x189c1d4811111ce 0x1c1a02bc9df008e)) (q (w 0x56429d40cb9096 0x164433080fb017e 0x1bec2f188fb1466 0x18d41e783ef0b4a) (w 0x11c31383a900ae 0x277c05680cb0cce 0x24140d3803480af 0x5840f581cd1406)))))) (q (q (q (q (q (w 0x187c08888e7056e 0x15c0a3814b0c6a 0x2b44ef80470c4e 0x24201ac9df0c5a) (w 0x23ec1fb866102ea 0x16942d486fb0092 0x6d431a404986de 0x50c0a383c70406)) (q (w 0x199c02483f307d6 0x57431383a90196 0x1c644454057829a 0x199c425849b0f56) (w 0x18d40a383f30092 0xd40a6805705a2 0xec00689df015a 0x78402386270752))) (q (q (w 0xee1d4862e806b 0x163202bc3a90c51 0x1f92048c8e512c6 0x2b61b789390682) (w 0xfdc1ff81890cc5 0x2054048899f0cd2 0x2b433382250106 0xf3434f85a507d6)) (q (w 0x189c1d486110df2 0x19ac0f089df008e 0xe62048c03502c2 0x12bc1b487e50682) (w 0x199c112809104a2 0x1be42d283eb015a 0x277c0b086110d3e 0x189c1d4866b079a)))) (q (q (q (w 0x2460f08047006a 0x8441a7897303c9 0x1f742d2866507d6 0x18d430f805b0d3e) (w 0x15e40a181470296 0x277c1e683a90122 0x11c01a86270cd6 0x444473405b83c2)) (q (w 0x3ec2fb8a728123 0x2b639d836913b2 0x30c10f81030c2d 0x10c1608a33011a) (w 0x169437d80ad0cce 0x18d40a3857907de 0x58411d809f0122 0x19ac1e6829f04b6))) (q (q (w 0x10e02386270752 0x49c096838f0175 0xad40e8822d0026 0x57c08882cd056e) (w 0xaec47f86628027 0x17f407d8261141e 0x169c0af866b045e 0x17f204fc5a50b32)) (q (w 0xb04519821901f6 0xfbc2bc809f0cce 0x189c1d4866b079a 0x10c009863502be) (w 0xd40f0804700b6 0x10c0098635028e 0x11c01a862700b6 0x6740f2401383c2))))) (q (q (q (q (w 0xfac109814d0087 0x52c2d286650c3e 0xea42bc869f0fba 0x189c33589df079a) (w 0x4c0f08047006a 0x1c64404840080b7 0x126c4cf87ab02ea 0x27e117884b116a)) (q (w 0x10e0a681950085 0x126024809f0ccd 0x12dc3d880ed0ccd 0x67433483b909ce) (w 0x12413e8291031e 0x16942d486fb0d12 0xf341d4804307d6 0x19ac313801300b6))) (q (q (w 0x4e0f08047006a 0x1c4c4ab843f076d 0x131c3cf40358c9a 0x12606787da8087) (w 0x289202dc5831449 0x3ba04fc8150302 0x66420b40ad8162 0xf5430d40cb82ea)) (q (w 0xea431540cf8c12 0x240be89a281bf 0x1f600a807c81db 0x2012081c25702e5) (w 0x34153414d8592 0x5ce00682a882b3 0xa920bac00d0555 0x34171417d801a)))) (q (q (q (w 0x61600686ca8303 0x27220c4c14f132d 0x5744f341a789f2 0x72628d8282836b) (w 0x29520e5c00d1025 0x342b441e382a6 0x7ae0ad830083cb 0x130a0f3c51d03cd)) (q (w 0x84450841ff8a2e 0x84e1ab83488407 0x58210ac2e9106d 0x4144aa421b83a6) (w 0x886082863e843f 0x2211bc16d0e35 0x5e41af423f845a 0x986221874c8493))) (q (q (w 0x252a138c30f0065 0x159c2cc8159108a 0xa0e0ae8a6482b3 0x19ea143c94f03e9) (w 0xe9c32e4289874e 0xa9e0b68a1a854b 0x1642154c14b0c3d 0x161c4e642ab879e)) (q (w 0xaa431342bd8572 0x5560aa81268553 0xafe0dc822d0571 0x3ba0ebc1d70cc5) (w 0x296a160c0f30ee2 0x83415342c786de 0xb8e1458276854f 0xbe62fb80e50bfd))))))))) (q (q (q (q (q (q (q (q (w 0x2592054c0a91035 0x26a433342ff8496 0xc0633186610ca6 0x108a187c0a50fe9) (w 0xcce333866307f2 0x187a1a1c37f05d9 0x14d21adc6350292 0x10c446543618346)) (q (w 0x105c0c68a0c86c7 0x19e21b5c5e70862 0xcbc192437b941e 0x117428b883a864b) (w 0x199431a86630cd6 0x283c15187a48773 0x1e2c2d08601089a 0x342b0869b0d3e))) (q (q (w 0x1812151c45d0a2e 0xcd42ee43d38996 0x23ba1eec32f0ae6 0xc7415143e9887a) (w 0x11740748a0e8547 0x10863ee866481d3 0xda42b785a11455 0x83c0fc417382e6)) (q (w 0x10a62338890884f 0x1992215c2e71241 0xd54332442d8a3a 0x5660828158885f) (w 0x24ea21fc2291399 0x19c0004443822a 0xd241df8a0f0072 0xfc42d287270b32)))) (q (q (q (w 0xad2226c31d06ae 0x256221fc2b7087e 0x44c221445f82f6 0xd5433a4113822a) (w 0x110e0b88500822b 0xd341a5831d0229 0x18041b082b6822b 0xc7407484fb01f6)) (q (w 0xcbc38f40e988ba 0x654489432f8676 0x117621e848e86c3 0x120e18e85b3077d) (w 0x584137881704ed 0x5b418d8278890b 0x7dc3204485890a 0xe72034c06300d2))) (q (q (w 0x740c144878b2a 0x126e0ca8282803b 0x12a61468a2111d5 0x1fba256c47512f9) (w 0x3c225cc83303b2 0xe9c30544bd8ea6 0x1e44b044bf8a36 0x2be08c80ae8987)) (q (w 0x4a2022c0070089 0x6a2262c055021e 0xccc436803d038e 0xdbc006866303ae) (w 0x163c2cd85930f16 0x14a0d4c66711f6 0x11c072815303c6 0xea41e786270c6a))))) (q (q (q (q (w 0x3432986ff10aa 0x6a20e3c31d05ea 0xad4029822f0026 0x3ec2a282d102a2) (w 0x25b4388866b0c6a 0xf8c1e483cd079e 0xbd400686530a22 0xd4c1a8831d088e)) (q (w 0x1d1402941a9838e 0x11c0728153041e 0x1be41cc83a90c4e 0x19940d483bf0b3a) (w 0xbd4006865306aa 0x1b540d4c1c7063a 0x68c5238332838f 0x161415b86690b92))) (q (q (w 0x168c1688111074e 0xd5c33586350dfe 0x3432983cd079e 0xf1c17a8447063a) (w 0x78c0d4861e83c7 0x6a40e388548353 0x71e00986408353 0xafc2428321137d)) (q (w 0x78e00986410372 0x4f432081770d81 0x111e38c85110026 0x1694288814314e1) (w 0x199c1b783c10b32 0xea4519448581f6 0x121430f81530c4e 0x121607d81430cce)))) (q (q (q (w 0x198c06284470c8d 0x9cc405831d0fe2 0x14440a183a90ffa 0x2c07d800d0ca6) (w 0x2c0a986268017 0x138e1fc86608017 0x8fa273c36f0351 0x8fe13c827702ee)) (q (w 0xdbc0d4872d0cc5 0x1efa274c00d0ca6 0x55c1d48413041e 0x14a0abc6350c4e) (w 0x194c06b8137826e 0x83c3324413801a 0x26fc40744eb8c3e 0x4dc32944fb836e))) (q (q (w 0x9bc15c4137801a 0x19040db89bf0f22 0x1c64288813f0026 0x24006865301b2) (w 0x36609b841301b2 0xb9412d80130301 0x15d41e483cb00a6 0xbc42cd85a5077e)) (q (w 0x84c37f85850e4e 0xc5c09bc3a706ae 0xdbc00686530a22 0x194c28881368303) (w 0x128209bc36f001a 0x1da425d8559011e 0x144400687e70a4e 0x111c0f1408f863e)))))) (q (q (q (q (q (w 0x6de00686530a22 0xae415b8a770af9 0x6e438f8139026a 0x3640db871d00a6) (w 0x4dc18e86630302 0x107209bc00d0ca6 0xbbc2fd818182f2 0x28e403b88f483c7)) (q (w 0x4c18e864103c6 0xe9c0db8663080a 0x6de24c80d90a22 0x1a2449c82f1011d) (w 0x16942d486fb0bc6 0x3fc06186ed07de 0x18d41558a33079e 0x54c0a88627074e))) (q (q (w 0x23e1b785110286 0x194c04781b700a5 0x16ec3e1408f801a 0x139c27480030cc6) (w 0x3432986610806 0x16ea061c49901b2 0xd5c37f40ff82f6 0xc7420e82ef074e)) (q (w 0x3fc3608663080a 0x18c46c86410186 0x194c047861f026e 0xdbc24c80d9001a) (w 0x1904009871c826f 0x26ac02941b78a22 0x364061848501fe 0xc8408886350932)))) (q (q (q (w 0xf3c0068653022e 0x3432981110c6a 0x1e427441e3836e 0x126433084030186) (w 0xf34371897a8187 0x198c27e84830c6a 0x194c075872d03e6 0x1ec1908063001a)) (q (w 0x1dc30f835700f2 0xc7e09c80528557 0xc841558405057e 0xdbc24c800d0ca6) (w 0xaae0db81e30186 0x19ac0f38151034d 0x10c446b8665042e 0x23b420b8161083e))) (q (q (w 0x7e44df840503fa 0x50407f81430d82 0x6dc0f180c30556 0x126406c800d0ca6) (w 0x16ea09bc1370cd2 0x22ca0d3c76702ee 0x198c2d2872d0d0e 0x187c1ab86d307e2)) (q (w 0x44431a83cf0016 0x34329851101f6 0x10020f3c0030286 0x584114806b12a6) (w 0x5bc0f3843f0f1e 0x3fc2dd86610bf6 0x3640d3805302c6 0x3a207fc00d0ca6))))) (q (q (q (q (w 0x12dc3358665079a 0x5842558a47041a 0x267c4bb8369055a 0x144433084010352) (w 0x26fc0fc86c10cc6 0x3fc0fd800d0ca6 0x3a609b8667036e 0x267c47682ad087d)) (q (w 0x13dc1d088628353 0x288c106820b032a 0x17dc4b184f483cf 0x79c0b0890b0996) (w 0xfdc21185cf0dd2 0x7ec0d180e90352 0x14c0a181f9137e 0x1b0433180d9034e))) (q (q (w 0x4dc33381b701fe 0x187a074c00d0ca6 0x18d41e786d30016 0x1407480fb0222) (w 0x198c06c81a700a6 0x199c0db80ff0d82 0x2e0068653026e 0x16d42d183fb0845)) (q (w 0x169429387270eae 0xfc436980670072 0x1444006844d0e0a 0xf3c100406786ae) (w 0x19aa0d4c00d079a 0x5441058157057a 0x6a4033861f02a6 0xeec0fc81a30576)))) (q (q (q (w 0x3a404582331256 0x1b04331800b0e32 0x69c029814301fe 0x6dc06c800d0ca6) (w 0x19a005c1370cce 0x1d9c02981430352 0x254c0d181f30cc6 0x45c119892b0776)) (q (w 0x1dc190861f0116 0x36400686530016 0x2e09b8667036e 0x46438c81770381) (w 0x63c14e85f7102e 0x8bc3b382770e9e 0x1b02045c00d0ca6 0x3a6006865301fe))) (q (q (w 0x3a44f281331255 0x34329871d0372 0x9dc22382f881d3 0x34329822f0ece) (w 0x55e07480528267 0x36400686530266 0x27940f9892a8267 0x1c74006865301fe)) (q (w 0xeec0d4870481ff 0x18c03b89e50c3e 0x1c740a1800d0ca6 0x12d44a884aa836f) (w 0x108c30f83f70416 0xda41b8875700ce 0x14441f786ed0b4a 0x1992033c31d0cce))))))) (q (q (q (q (q (q (w 0x83422d861f110a 0x18d421f850d02a2 0xf341e781a90cd6 0x7e40d181fd00ce) (w 0x3fc0db81fb137e 0x19a41d3800d0ca6 0x199c00581330cc6 0x6a638e8143026e)) (q (w 0x3ec08882730c69 0x22a0e0c00d0ca6 0x194c117827701ca 0x50c0e0408b801a) (w 0xc7404580530352 0x19a41d381330cc6 0x36400686530016 0x1f4a005c1370cce))) (q (q (w 0x22e13b81cf049a 0x8bc3b387c91212 0x4de00686530267 0x194c15c808b0569) (w 0x139c330408b801a 0x6cc0d8866301da 0x4dc333800d0ca6 0x5b40e340ed81b2)) (q (w 0x8b428880ed04de 0x22c135800d0ca6 0x144400940ed81b2 0x6a60b68641026f) (w 0x9bc1e882cf07bd 0x22c07682b70352 0x364005800d0ca6 0x190419088588117)))) (q (q (q (w 0x9e413d8245026e 0x34329808b11c2 0xc74376408b81b2 0x5ec36083a70cc6) (w 0x2c1e3851100f6 0x3432980530286 0x22c38e80c306de 0x1b0420280ea81db)) (q (w 0x30c00686530b76 0x22c38e80d90cce 0x2c1e38704826f 0x3432980530286) (w 0x23e045808f0c3e 0x1c7c3aa850505b5 0x25741138123064e 0x48e19789490012))) (q (q (w 0x18c047866312a6 0x14c00580ed026e 0x1c74333800d0ca6 0x14450408f8116) (w 0x2c4a9895d0246 0x1c74006865300a6 0x1a0c33240ed8116 0x107420b82ef0862)) (q (w 0x4e409b412382f6 0xefc2cf86eb0246 0x3b43318405063a 0xdbc061808f0cd2) (w 0x14c00583c70cce 0x22c38e800d0ca6 0x194c045831e811f 0x68c03340c3801a))))) (q (q (q (q (w 0x6dc0fc89bf03f6 0xf1c33483a701fe 0x1c7402981430016 0x194c04784990116) (w 0x1c4c1ef40ed801a 0xea431380e5029e 0x7ec0d180670742 0x30c4df80ff03f2)) (q (w 0x50c00583c701da 0x1264045871d00a6 0x2e0068653011e 0x23c00580e90cc5) (w 0x34329808b00a6 0xc840d381568017 0x194c005811701b2 0x111c38e4067801a))) (q (q (w 0x2c006865300ce 0x267c4ee840080cf 0x45c06c822f0ece 0x19c00686530016) (w 0x19c09a805280cf 0x19e00686530016 0x19c33381e30015 0x19e1b786a48017)) (q (w 0x22e21688eb0e6d 0x13b40b08209013d 0x1254419848f087a 0x23640c2408f89aa) (w 0x7f40b082090c82 0x974342889107d2 0x1434216808f1192 0x1f3428484d309aa)))) (q (q (q (w 0x11a04fc6530e6e 0x6540b082990412 0x135412e889109b6 0xa0423240c38a12) (w 0xc0406cc62704fe 0x198c320804705c2 0xca41ee81c50412 0x198421e82ed02c2)) (q (w 0x1254419848f023a 0x13e427086470186 0x1434216851d0cce 0x1f3428484d309aa) (w 0x1982074c6530e6e 0x198c20a81a50666 0xc341818653080a 0xfa40b082090c82))) (q (q (w 0x224426a850d0d0a 0x1424074808f04ba 0x3b621687cd0e6e 0xfdc18b836f0ffd) (w 0x734076877f0ae6 0x1a1444883e902c2 0x199c074808f04ba 0x142426a84b7085a)) (q (w 0x1f3428683c70e6e 0xc5c46c834881d3 0x198c10485730c82 0x22441f4809f02c2) (w 0x97434285550b16 0x17442e7834f1192 0x282421680e9011e 0x142426984d50a1a)))))) (q (q (q (q (q (w 0xc9a047c7370f9a 0x210434585730aee 0x1a1444883e902c2 0x1434504825d066a) (w 0x48204fc50909aa 0x27c419845d0806 0x27e28484d51412 0x127c2f585a1141d)) (q (w 0x241415980fb0432 0x10f41fc8161039a 0x1254419848f0cc2 0x135425b8a090cce) (w 0x198c28683c70a12 0x1f34216808f013e 0x444215409f8e6e 0x1a141f48161120a))) (q (q (w 0x10b4047809f04ba 0x1f3428484d50a1a 0x3642f0408f8e6e 0x11c331865305c2) (w 0x8241ee88db0c82 0x58419481c5039a 0x474330843d05da 0x30c24a8833091e)) (q (w 0x1354269808f0c8e 0x14242868667096e 0x13e439b84e11412 0x23e216851d0f9a) (w 0x5a41b983230bdd 0x102c51583c306fa 0x15ac2df85a10eb2 0x1e541fc856d0ade)))) (q (q (q (w 0x10040358667043a 0x13e439b84e10cc6 0x41411d86610576 0x27e3e682d30c6a) (w 0x100c0d18173095d 0x41404f845308ae 0x13d431a83c71246 0x93416982470f1a)) (q (w 0x107c21e816104aa 0x20cc247811d095a 0xaec21687cd0e6e 0x1a1427a409f811e) (w 0x30e12a824d0f1a 0x11c27b84db076d 0x2504106819509a6 0x1f3439b843d0922))) (q (q (w 0x1bac4d940d9885a 0x198c1fc849f0bd2 0x187c2a9821d00d2 0x134c26388c90cce) (w 0x10b43e68737096e 0x27ec0fa40e9869e 0x13d414c804712c2 0x96c07485070d0a)) (q (w 0x12440e7815b0186 0x1984167865303aa 0x23c39b842d14fa 0x5642d240e98f9a) (w 0xea439783ed0cce 0x189c0a3810505ea 0xf1c34284f50526 0x194c1a782bb0a0e))))) (q (q (q (q (w 0x10b453e8661059e 0x23c16a86350e6e 0x3b607486470f9a 0x102c2e0858b1365) (w 0x58c034866307f2 0x199c512861f0aa6 0x134c26384ed1192 0x107c074864701da)) (q (w 0xb3c53e84910cc2 0xd3c21681cf03aa 0x1cdc3e6808f0186 0x1a406c816080d3) (w 0x23c3e687370186 0x9dc06986cc80d3 0x1e34329809f0c8e 0xb2c12a824d048e))) (q (q (w 0x123c256843d02c2 0x1cdc216808f00d2 0x10f449340698f9a 0xfdc44c8666811f) (w 0x1e2c37c8449126e 0x1cf204fc59f0b3a 0x27c1df836906de 0xf1c1d480c5063a)) (q (w 0xa34313850b0c8e 0x1cdc14a824d048a 0x10b4233866308b6 0x27e35f87cd00d2) (w 0xbb44ab886d0ccd 0xe8421d86610802 0x27c27a84f30116 0x11cc22d87370d7e)))) (q (q (q (w 0x1a421684670cc6 0x10542fd408b8f9a 0x14c41ce409f85de 0x106c10c82ef04ca) (w 0x255c1bf8401095e 0x191c3a980c505da 0x6540c782910fae 0x144432684c704fa)) (q (w 0x58421e846708e6 0x1a43e684750116 0x30e1d48737085a 0x119c331834f13e9) (w 0x1bac03487cd085a 0x30c33389390b26 0x105c27140d98752 0x125c25b818d093a))) (q (q (w 0x163c3b580d9011e 0x58421e86631272 0xea439b84750116 0x1a42168467080a) (w 0x30c333836f0f9a 0x119c0618405013e 0x11d40458161087a 0x1cdc21680690f9a)) (q (w 0x30e46685d8813f 0x584061809f0c4d 0x10b423a84730116 0x1a639b87cd00d2) (w 0x142a045c36f0789 0x12c4079409f849a 0x8244c689608187 0x3a62f8866681b3)))))))) (q (q (q (q (q (w 0x13da076c81711b5 0x26b433340ff8916 0x189c0628646823b 0x48e23a88e88243) (w 0x97209bc0690d45 0xcb42d7415788ce 0x8244e3415988a6 0x5ce40b84f482d3)) (q (w 0xa440c2c16d0a59 0x20ac1818414834f 0xd7c4f08a168353 0x6de034860e8363) (w 0x1a434d41c18b36 0x71e03486c2838b 0x7120e7c595073d 0x266c30741e38b2a))) (q (q (w 0x95412384ae83cf 0x1d401480868403 0x91e3e286128477 0x27b212dc435092d) (w 0x7c17e4273849a 0x9fe02383b6803f 0x184a0b4ca7d02d1 0x29c1bc42818f16)) (q (w 0x1ac15a84b50706 0x76416e42ab8452 0x740fa42bd83ba 0x2334389401d83ee) (w 0xb76034869e857f 0x7a170c15f0ba5 0x96c0fc84190606 0x251200fc43502e2)))) (q (q (q (w 0x91a17cc0db0452 0x6e42004247863a 0x1a428943018566 0x75e3a181d6861b) (w 0x1a8a18fc5890b45 0x1a9a191c51907aa 0x1e4c0fd432980d2 0xcbe243869a865b)) (q (w 0x1a4308433385ea 0xd7e1ff896e866b 0x85a1b9c9a10e81 0x1c650d81fb00e2) (w 0x1a4140c281089d 0x72e10e81ca86fb 0x1b721c1c20d12f1 0x1b021cfc1010332))) (q (q (w 0xf460dc81f7031a 0x3bc07983130f5d 0xf76168880c87ab 0xeba0dec1bd1381) (w 0xd540ff43af86aa 0xf7e034833283ff 0x1a6a1f4c9370ccd 0x16541f6c0690016)) (q (w 0xfee24383ec87f3 0xfa425083a110ed 0xfb430885950eb2 0x1a4333800b06de) (w 0x9b405f822f0432 0x4e034801284db 0xb8a1f4c1b908a9 0xec414c440b844a))))) (q (q (q (q (w 0x80c264883d11d6 0xd2a209c15b02be 0x132c475441986b2 0x1d4c1db4423851a) (w 0x10b6475854f0712 0x111e0b0816d050d 0x9e221ec43d1229 0x57c441426d84da)) (q (w 0xc1e0bd8306889b 0x9d2227c20f092d 0x131c255426d84da 0x126145804888a7) (w 0x131222ec1ad0985 0x14744ea415182a2 0xaf615e83e888cb 0x22721cfc39f0e29))) (q (q (w 0x46427d43e98a32 0x7e106801e88e7 0x210a241c1b903ed 0x1e423944858a3a) (w 0x1fbc209875c88e7 0x10e420044138dca 0x142c19d8a08890f 0x10e421b862d05da)) (q (w 0x18b4285433b898e 0x127e242863a893b 0x33e35380cf0fbd 0xea250c76b14d5) (w 0xee1f983f1079a 0xfc637e801f02c1 0x240c1af86cf0f4d 0x58412481af057a)))) (q (w 0x115a124c3ff07e2 0x1b5c10484950b5a 0x16ba1afc46b035e 0x148c0fb44ad88fe) (w 0x19424744b58efa 0xcc42348159092a 0xcb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3062420740409147867142),(5,63),(6,516155),(9,1499183),(13,96768768532615),(14,8486322025807343861928),(15,1085494518957334697),(16,65288156192370657376403591),(18,128106460790951),(24,954875282531164297),(26,76473745663672969271255192),(29,12987642818569096003616),(33,76473745663680668939780263),(34,96768768565387),(35,1425561),(36,100617461899411),(38,2064477),(39,98967926169768),(41,102816552321087),(43,126454038577241),(45,5111783787408652625982233968566452),(46,623985859804967667872587481233),(48,977396031527518352),(50,1085496717980836020),(51,576523980396544026),(52,129),(53,133605830926517),(54,101167352037529),(56,72542006312016154497171595),(62,114910240563337),(65,828762948294213779),(69,190223229730842),(71,1121530463808782505),(72,102816619602077),(73,1751928294405693446),(74,9335174030110903369933),(79,1139544860908789941),(84,116010826260627),(86,55616491367525793297227912),(87,129205167079563),(90,527418073891008798754985894024),(96,1058473471284658290),(97,606655908033303576105819775126),(101,1040455771018895529),(103,76168082668461356378210336),(108,1085495065290580110),(109,1099011912359174291),(111,131951596798041),(114,12416393279),(115,106394770402078996147732512),(116,134155586928754),(117,127008760971398),(118,8929070911222122463402),(126,9335147007963584495797),(127,9187564046524177907889),(128,1139543212648169648),(129,134700644655253),(133,9335174031757284933784),(137,8965964399368870273158),(138,1504334232641126414),(142,1139547610090774642),(143,851283145454321821),(144,12215058455),(145,1139543211641249949),(151,129208120270962),(153,1094477526070411414),(155,50582904094752),(162,8892389116999019921579),(166,102816485187731),(168,990878239617589387),(170,56825306493165181198278796),(171,9335137998013873062076),(178,74962367014719950362878150),(179,12766651150216322433094),(180,9187564043223696793773),(185,9187577545776241746090),(186,1414162721943142426),(190,1414163272303001642),(192,1040455772025577647),(194,828762948562706601),(195,891425031574052344718489616454),(196,86321931640974),(197,7018540693711419509474020462575622),(211,1121496924341788841),(212,127558852821201),(216,9150666051479267565734),(218,57128423450335020332531856),(219,3407934),(222,129205234262155),(224,2842686),(226,3506238),(227,279253966913945622),(228,193522167414857),(229,4722884429266077171738),(231,235850747658262),(235,190231753867290),(237,5111711970866114490478215791067284),(241,2809918),(242,576493741612023834),(243,4722888963653842223154),(244,1139547609419407541),(245,69519950035413761118060678),(255,563012083009437744),(256,133604757184693),(257,1121528812594897041),(258,9187573050975391776947),(265,183623408033806),(266,14295900304),(269,130304208887976),(271,4722762844720790241309),(272,1134992876326314011),(283,8670811988390934077609),(285,62870636662092568835793031),(286,1139543212648267957),(287,6899911046515867697290),(288,62476312257366017395436919340032163912),(289,103916399558813),(291,576520133112479786),(292,74962366992199749779972264),(301,1085494517749383337),(302,1139540462124204220),(303,9335151511563211866284),(304,623996742093032377854448730280),(310,1121499123901980838),(311,842273747646120104),(312,8892123369431062618246),(313,136904768463029),(319,119311240331438),(320,4722848421910810181674),(321,8929061902373466005673),(323,8633913992795529773222),(324,136355548889177),(337,563012083009683515),(338,136351924822074),(339,1085468127255666827),(340,10201727009),(341,133605830910133),(350,1058470169796796589),(351,9335174031208602861721),(352,455612715245090992391564951686),(353,1049431081818857606),(354,824254950418817166),(355,1666395091227172914),(366,3383358),(367,139104597278893),(368,9335174029561348718773),(369,824258249557745814),(370,222656742391880),(377,6862977020473640075402),(380,9003105604188365086901),(383,139102986346675),(384,8486524694388450672815),(387,1040455772226838663),(390,3539006),(391,133605830647955),(397,101716571013289),(399,576519583088377918),(400,11745247375),(401,562993938047434781),(402,15705284811),(404,48383880839200),(405,96768767647783),(406,8486322025257252274310),(407,576509135513174038),(409,576517383058341910),(410,3440702),(413,76473745663676820716421307),(415,824254950418858126),(417,119311173255368),(429,10470162465),(430,55617118610871343442477204),(431,132506923163821),(432,76473745663680668939722921),(433,1121528813870399705),(437,623997044324487282064853745838),(438,1040455770549117063),(441,8523413676186657964167),(445,12766281934764289785882),(446,481939041164967978),(449,1085494515534741673),(463,9335137998013805789329),(470,87971266215951),(471,4464621029224211546137),(476,1135039063197450299),(477,1094478076094660755),(488,1058448728514699406),(489,9187573055923462799541),(490,66800678634040638034854036),(494,139100771729565),(495,56630754918422),(496,1585329197147226129),(500,4612208486567603830816),(502,428),(504,8892389116449197031599),(506,792729753027223687),(508,343),(509,5906153494),(517,1094475326912929942),(521,5111783787710920992413176068178065),(524,1504264402646474766),(528,131947570069566),(529,9187573055923462529205),(531,1085463728604979342),(532,1139543212648112304),(533,14832705692),(534,9187564043223495475352),(535,1966161),(537,1085494517279621265),(542,76171514199739022441808041),(543,8965964399368870363290),(545,1121523314097250473),(546,1040432130981437511),(547,70729023460508926341406892),(549,11437499272096421175334),(550,9335142475223409205418),(551,1085495067505189009),(553,1139547611231699154),(556,138548129538064),(558,132502896615563),(559,1040428282691068039),(560,16107307089),(561,98967926202513),(562,193521630511136),(568,1058458625931321514),(569,102816418226315),(571,9187564032779745624237),(573,74960964809927532383223956),(574,73148646198841735922532366),(576,1085463728873414798),(577,1058448728581857422),(578,62128313057312),(579,1121524965713928361),(582,72846377854976078946623630),(589,8929061901823307538601),(590,1139544860908806312),(591,8855139765305127206940),(592,229255959961650),(595,9187573052623585460403),(596,9187564043223428407462),(598,9298240006267967471788),(600,134702188167317),(601,1040432681274704047),(602,76171182131347187582713995),(604,1121528813870252205),(606,596747853951963501626255376520),(607,66526628151358),(608,842274846889312426),(621,136903225057464),(626,127004733890631),(629,97318524026896),(641,136355885326525),(647,9335151509361906786461),(650,4612231017210124419128),(655,213856219643910),(656,100615448510598),(658,1094503917570801798),(663,1040432681274720431),(665,3547451),(667,102816485294234),(673,1504248460398968846),(676,3350823),(678,1103484725190959258),(679,1121528813870317752),(680,3481903),(685,3383607),(687,3449143),(689,1139547609419391129),(690,3547447),(696,1135011022027235484),(700,68725382823968),(701,136901614297260),(704,224306009833544),(707,1139513522210095258),(708,22482518078),(709,3514703),(710,1121529911972389045),(714,3514711),(717,3416411),(720,3514715),(725,9335174031209408135340),(726,14027415690),(727,129758144512204),(732,792729752423284875),(733,56523739179593322934091839),(734,134156727894237),(740,3416427),(741,824254950418882710),(742,6936818041062713122950),(749,9335169526511208620205),(755,75264524642109965081100456),(760,134156727894228),(762,73448995856160252103032966),(763,102816753819802),(764,3449191),(765,1884231),(766,9298001285247925452954),(770,1121530463808970968),(771,8633918497494601515146),(772,138548129792081),(774,76171477315286115515269330),(775,27918336062),(776,28186771518),(777,28455206974),(780,6899906536868456636566),(781,85771571306524),(790,139100906021032),(802,9150639005139001606187),(806,1139547611231748280),(807,96218677297287),(813,1139544311555645621),(833,183626025746502),(837,1139539913509134509),(839,833266547921584281),(842,190223900819482),(844,828762948495417479),(845,28723642430),(846,23287824446),(847,27717009470),(848,4722911475605067776056),(850,576511335341735962),(851,576509136184262688),(852,1666395090622832695),(853,4722911482202137542712),(854,38689869460746876463071270),(855,102814740201606),(856,100617260703894),(857,1103511113872875695),(858,9150666051479267770566),(860,3023183),(861,824256049930616982),(862,1094503917638443174),(864,1058448728514674830),(865,4722645736836559159318),(867,1666395641519497271),(868,1504330933837889550),(870,1121530462466408600),(872,1094477525801844870),(876,9003105606937009922230),(877,139104596893867),(879,1044962122311065775),(880,1139547611231568050),(882,1121528814205984944),(883,1278045),(884,3514721),(885,3481935),(886,4722780862419378454560),(887,3416379),(889,86322065850502),(890,10537361542),(891,1040432131049119914),(892,3449175),(893,3383639),(894,1085496717980590253),(896,1040432131183337622),(897,136351656386614),(900,9187573042176412975271),(901,136901614207129),(903,1121496924475826326),(904,213310893555784),(905,1139547611231617208),(907,842269349062525062),(909,1058448728581857446),(910,12215238719),(913,824254950284607626),(914,1094504467595583658),(915,3383631),(918,1058470169796796554),(920,9298280537558256320614),(922,1139547611231748312),(924,1085494517078286505),(926,134154512908402),(927,1044962120432017583),(928,1040432130981970062),(932,132502896590993),(934,9150670557827942449320),(937,132505715417264),(938,129206173802669),(940,3449203),(943,9298244509318241452204),(944,136351858475181),(946,3039543),(947,1094477526070509718),(949,3416435),(950,91277847263391892178780174),(951,455616342022563348727372857480),(953,828762948495360138),(954,12282159242),(955,8633913992245169733770),(957,129207784136843),(958,129207784038539),(961,139102985822269),(964,132502963167313),(966,139104060407989),(967,103915594293390),(968,96218677321870),(970,11585073225236054728730),(972,1067480117562171565),(973,139102986403949),(979,9298276039463032750258),(981,8965959894120512241802),(982,85770296074299),(985,1080963428250878096),(987,851282596235452572),(988,788217906056077447),(990,102816283992218),(993,129204361674891),(995,136905573728361),(996,1094477526070542490),(997,139104060383445),(999,14564253830),(1002,76473745650166570851860680),(1003,136905573990569),(1004,1094498968359362743),(1006,62128581705790),(1007,576511335744389152),(1008,183626025984074),(1009,576519582350196798),(1010,68724980269118),(1011,378343605217148934),(1013,1099011915513651410),(1015,1121528813870252208),(1017,373840555345526790),(1019,6863017558368784269427),(1020,8523206506205483950226),(1021,134702725243050),(1024,693638465322098830),(1025,693638465322098827),(1029,45634766307334),(1035,102816753819818),(1038,1121523865060974759),(1040,1040455771153162409),(1041,1121529913046130869),(1044,1094503917638443208),(1045,127558852821192),(1046,1139547611231781084),(1047,9150666051479267770536),(1048,98416425255046),(1050,74962256293718159898493070),(1059,102265051635847),(1061,133603012305043),(1064,13208337187768711438383),(1065,1040432681274695833),(1067,96768768655505),(1068,6899915548466227757198),(1072,188021991727129),(1074,378343605150040070),(1075,124258908258418),(1076,1058442681200525451),(1077,1139543212648317132),(1081,103916265373864),(1084,196819561537634),(1087,1062978719844114637),(1088,103915929870504),(1091,139103053611165),(1092,1058470169058599051),(1094,132503232192657),(1097,1540414696908734471),(1101,1040432130579177622),(1105,8929066404872709161106),(1106,1139543212648243404),(1108,9335151513212546416811),(1109,188023401283666),(1110,130303873360038),(1111,707149264137044102),(1114,1094477526137757862),(1115,534854176828936409132123234440),(1118,27717009467),(1120,1139544862318362829),(1121,8929061901822569136274),(1122,1089998115900416135),(1123,136905572950073),(1124,132505379938449),(1125,127558852821209),(1126,136903761952921),(1127,1139539913106604205),(1130,14832787602),(1131,1139547609687875765),(1138,1121529912375042229),(1141,1121530463808970936),(1142,1121523315976298665),(1147,3099390813941367234566),(1150,576523981134954558),(1153,1139539913509036205),(1155,1121530462130856089),(1157,1121529911972421813),(1158,53199119357155448965939336),(1165,900817241917956230),(1167,1139547061341741273),(1169,121510599155912),(1170,1121529913046376658),(1172,842261101517365390),(1173,1094477525197996179),(1174,9187573052624927580329),(1176,6789163015433541066887),(1177,1121523315305160857),(1178,1085466478122492072),(1179,188024206589974),(1180,188024206590022),(1182,1139547609419415733),(1183,1139547609687883957),(1185,1139544312226742453),(1187,1135041812513890484),(1188,8929066404873044705419),(1192,134702188298408),(1193,1058448728716075162),(1195,133605831155925),(1197,1053944579802652841),(1198,1058449279075868826),(1199,1094503917571219660),(1200,1085463729074946190),(1201,14564352146),(1203,1139544862318485692),(1204,1044962122311000233),(1205,132503232192687),(1207,129207784259722),(1210,1049465169229701254),(1211,1121529913046163637),(1212,1040428282691272873),(1213,103366643761299),(1215,9150670557827942441133),(1217,1121529912375025817),(1218,8966135548799832473746),(1219,8633913992245169840270),(1221,1040432681274695830),(1225,1040450824424702118),(1226,1139544860371943580),(1230,55617266144289887205113992),(1231,133605830836370),(1232,127008760782983),(1233,101167352037514),(1234,1121528813870399654),(1235,84122774159498),(1240,9187577560622870315190),(1241,183625354706958),(1242,13577380161131920097297),(1247,842269349196808334),(1249,579425760714622238660811366566),(1250,14027382918),(1251,846779546095444141),(1252,16912711773),(1253,9335169527061367193780),(1254,842272098110234792),(1255,824256600088977543),(1256,9298276030114432434290),(1257,1085463729074913426),(1259,75264635363083714307678358),(1261,133602945056915),(1263,12483674175),(1264,127008760971407),(1265,1094475326510383247),(1268,12483739711),(1269,102265051127866),(1272,8486335539904828006570),(1273,842269349196734606),(1274,183625623142470),(1275,810745251451175057),(1276,851283145991192733),(1278,65288783476248604570755208),(1279,1058444880224018600),(1281,139101979648157),(1285,435806883542358030672054009992),(1286,9298280541963685331113),(1287,190222693007386),(1289,1139544860908757149),(1293,96768768655499),(1294,1245273),(1295,138554169589835),(1297,128104850071694),(1298,8929061902373466046630),(1299,2031705),(1300,73146875099735434166681735),(1302,127555698098265),(1303,14564303000),(1304,8634098642579275219111),(1311,10469253145),(1313,9298240006267967209642),(1314,87971266150423),(1315,1139547611231649980),(1316,9335137971074227364009),(1319,1121530463137497257),(1320,9335174031210683621558),(1321,9003105606937009897652),(1324,139104060121269),(1326,127008761127081),(1331,138544371187744),(1335,127558852329543),(1336,1585337443752869905),(1340,707149264204210315),(1341,14564352155),(1342,1121528813870096557),(1345,138554169442397),(1346,9187564043223831052456),(1349,56825417187140972429074572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44a0acc1db0255 0x6644bc411385a2 0x6bc00e41db92d2 0x12d44b7433182c2) (w 0x12d60c686ba88d3 0x1992032c06510d5 0x19843348627075e 0x130e242867a875f)) (q (w 0x131652381dd1059 0xfd2224c31d0891 0x65445a43f58416 0x81211bc16d046e) (w 0x15ec0d382750332 0x123a102c16d02b6 0x270a247c4950332 0x134e0ad84011462))) (q (q (w 0x5600b801503f1 0x122226ac4cf1425 0x52c35344e386aa 0x13a603481ca89cf) (w 0x26c2276c42f07d5 0x3d227dc4cb1046 0x1ec0134315862a 0x54c078402781a2)) (q (w 0xd0c25744fd8052 0xbfe0b084cf05fe 0x1982038c1bb00e1 0x6121a1c0690666) (w 0xa44864185841a 0x78c49b407580ea 0x12be03487e283c7 0x184a033c06900cd)))) (q (q (q (w 0xc741a4450180d2 0x3f445482b28693 0x3c2282c2cb0452 0x1f5a283c0f7049e) (w 0x1a740eb4511898e 0x1e0c36341d780d2 0x144e3b586ef0f2a 0x27a28bc5890d91)) (q (w 0xf3c30d409f84a2 0x186228cc7df0d4e 0xcdc3f7451b8b96 0x144443943378dca) (w 0xc3a28eca470e26 0x1b6427a452387fe 0x14a651f86268a4f 0x1622295c3a70d4d))) (q (q (w 0x14c6005852d80d2 0x21aa28ec4c50a39 0x179a233c46710fe 0x14d64d286e5031a) (w 0xafe26382bf0d99 0x3c2161c19f0585 0xf3425f45398162 0x860148020897f)) (q (w 0x4b229dc0690a55 0x1c02a80bb04a6 0x139e1ab84e68177 0x183a078c37f01e1) (w 0x67413744a18942 0xe6a13cc27904f6 0x14514453d8b2a 0x187c1f086648a7f))))) (q (q (q (q (w 0x3c61c280f087c3 0x267c05380a30265 0x7d2051c22f0fb2 0xe160bb81ab0412) (w 0x115a2a0c15d0f65 0x5ec41a446b88d6 0x35429f45459342 0x151e15e8a4281ab)) (q (w 0xf3434a8001077d 0x8e01180ea8003 0x1f1c206454b883a 0x54c538861c881b) (w 0x211c0a045538286 0xd2a2aac07b01a2 0xd2e03181f114de 0x151a2abc6b91369))) (q (q (w 0x5ec32745478372 0xbd41d3839c8ab3 0x205c3fd84f28abb 0xd5419145618372) (w 0x55e21481568647 0xd560ad8193050d 0xd1a0f2c06903c9 0x10d40a243bd877a)) (q (w 0x6a20a2c01f0706 0x5121c1c4b90862 0x55c0804145841a 0xb24088895c8203) (w 0x10a629689f482af 0x14bc15981d50981 0xc8221ac17903ea 0x8b60bc86c1045a)))) (q (q (q (w 0x10d2260c77b0011 0xd2a116c1b9045a 0xc843a0434b883e 0x1dd206bc70101ae) (w 0x35e38080d70376 0x106221ac0690d41 0x124c332852d8b12 0xbbc17e861f0606)) (q (w 0x7e439f806300ee 0x12d40ce831b08a2 0x268c122829d1042 0x138446287c31062) (w 0x35c0bc800b00d2 0x1222181c0dd045a 0x184c2eb86eb0696 0x187c0fe8359117a))) (q (q (w 0x25ac10386650697 0x5840d782f303ea 0x1c1118a250522 0x194c0bc800b00d2) (w 0xc0c334822d01ae 0x12a4038877286b3 0x8e40ae815f051a 0x5e4181866906b2)) (q (w 0xd2a038c22d01ae 0x5843328741040e 0x1a4111896b009e 0x126c06b86530016) (w 0x230a111c641045a 0x189c0bc822301a6 0x88e320822d00e2 0x7d4122828f13fd)))))) (q (q (q (q (q (w 0x1c431382230966 0x1c632080d702f2 0x7d41b6819d0be9 0x1c92111c1790966) (w 0x664027816103b2 0x1af41ff82250446 0x190403880d702f2 0x35e0bc80ea80e3)) (q (w 0x190403884051342 0x1c420280d68447 0x3aa06bc0030c82 0x5e411187770006) (w 0x88e3208071080a 0x9e42e680cb0035 0x6ac15682b104de 0x101436f81790446))) (q (q (w 0x1c0200dc64100e2 0x10140c0801b0046 0x6e320817900e2 0x10141b980d70a41) (w 0x8e320801b00e2 0x199430f85570831 0x9140b0896b040e 0x7f4011898b0e02)) (q (w 0x1d040fa81db00c6 0x60420f82ef0036 0x5e403484050dbe 0xe7200dc0710c82) (w 0x8944b54023888a 0x278a06bc52f0966 0x60600d864102f2 0xbbc00580690a59)))) (q (q (q (w 0x199410b81990e7e 0x7e43a081cd0c3e 0x88e32081790302 0x1a41ab814b0a55) (w 0x108c334861f0016 0x58406b828b0c4e 0x1d040e68223041a 0x6c0bc818103f2)) (q (w 0x1dd43b340d78c82 0x1a3a0c0c0630eee 0xd141ce4223832a 0x1a6c1fb85950502) (w 0x34c31383ab01d6 0x198c0058069017e 0x6c0c080030346 0x35c031874102f2))) (q (q (w 0x17d2116c0710c82 0x1d0400d8701096a 0x9be320817903f2 0x9e60b08423042d) (w 0x19a413c82050195 0x604001826f045a 0x1d040e6801b00e2 0x5e406b806303f2)) (q (w 0x165401140cb8c82 0x19a41d5869b0d42 0x9f4111828d0c4e 0x894380852f017e) (w 0x1a4103820b02c2 0x32c00d86410016 0x7e44f1801a8047 0x6e320802302f2))))) (q (q (q (q (w 0x6a011c1050c69 0xd5424b401b8026 0x35e2c489f48197 0x9b20c0c2d10f35) (w 0x1f9c1df420582f2 0xf941ca83c08447 0xf241e58710845b 0x9be1de83ea84db)) (q (w 0x43c0a8838b0175 0xf2c1a883ea8177 0x23ac252840484f3 0xda429e42ad86d6) (w 0xd1637086668607 0x9a613485650619 0x582186c92b0ccd 0x16ba1a5c4b907a6))) (q (q (w 0xde42a282eb0916 0x267c4c286bd094e 0xffc002836d02f6 0x16bc24581f686b3) (w 0xbac0dd877d0d6a 0x8ac2f8800905d2 0x5c41ff82490496 0x11a2012c525004a)) (q (w 0x594256422b835e 0x11c14c416587fe 0x76423c89c7057e 0x584316849d0a12) (w 0x199413e82ac85d3 0xccc3ee86c30cc2 0x19ac1e686470242 0x86402386270752)))) (q (q (q (w 0x1a40a1822f00a6 0xfd44f98160855b 0xc840a580090c3e 0xd6a199c62708e6) (w 0x4440fb879113ee 0x50c06881410562 0xdac239800886d7 0xab411983330642)) (q (w 0x106c28b42ad8452 0x3cc230819f0f9e 0x14c0588a0d01de 0x1c2c031807703e6) (w 0x1ef42fe816103de 0x24ac49480cd0266 0x1a40a18005022e 0x13c08889308667))) (q (q (w 0x7e40fd88590282 0x1004004817b01a2 0x11cc199899f0642 0xd6a199c2ad0286) (w 0x24a406d80770592 0x242c4c1814312c6 0x58206dc3330996 0xad410782c9141a)) (q (w 0x44403b89f30cca 0x18d430f83cd0fba 0x51c0a5800b0cd6 0xab406d86270752) (w 0x224c01b800081b7 0x1be42c585a10c0e 0xc74308869b0222 0x51c005866b0c6a))))))) (q (q (q (q (q (q (w 0xa7c33186270752 0xab406d8069008e 0xd0c1fb85348003 0x48422d82810cca) (w 0x91c1e6831d0546 0xea40d2866b0026 0x198c31389df0ca6 0x1a40008641008e)) (q (w 0xd4c08487f2806f 0xfac13c8893141e 0x169437c858b0b42 0xc7434f86110d36) (w 0x3433583cd0fc6 0x198c31386530752 0x7da06dc00100d2 0x172c0b082070bea))) (q (q (w 0x34c03b840b0e1e 0x36c01b82930d32 0xc843798140828f 0x51c1ad80d31096) (w 0xdc0a182930d32 0xe4c1f5414781b6 0x1a7c3f280d70b4a 0x187c18e83cd06ae)) (q (w 0x2c03486630cd6 0x1324101816081af 0xe841cd414b8996 0x52c255852706d2) (w 0x283420086110df2 0x19920a5c0690826 0x194c0a583cd0546 0x52e4f486630cd6)))) (q (q (q (w 0x7f410781ff0cc9 0x51c01b80d713d2 0x1f1c27141a58002 0x58433e82950996) (w 0xe844c141ff80d2 0x2a0c0b086750fba 0x1a7c2eb81ff034a 0x7f4107820b040e)) (q (w 0xdc06d80d713d2 0x36e03481470002 0x51c00080d70296 0x272411683ea8297) (w 0x21400a834f0dea 0x1140e181d10102 0x52c05f814101f6 0x1a7c34d85a50b42))) (q (q (w 0x27a403b80db03ee 0x401b814701ae 0x194a01bc0690286 0x13443f540458772) (w 0xa3c0c240d78c1a 0x3ec52286c281b7 0x1a400681cb043a 0x52e1ff84fa828f)) (q (w 0x199a0d2c4990471 0x8a433341cb844a 0x7fe265866683fb 0x199a101c4cf0ccd) (w 0x126426e42258956 0x8b636886668453 0x199a11cc4990809 0x1a41f94281894a))))) (q (q (q (q (w 0xa8e03483ee853f 0x199a156c4c70ccd 0xdd43334333899a 0xdae24c83768687) (w 0x13fa1b9c06907d5 0x8bc333437580d2 0xdde2648666845f 0x199a119c2330ccd)) (q (w 0x1c2433342318462 0xee624c84028757 0x1aaa1dec58d0ccd 0x212c33343c180d2) (w 0xf4e24c88c48797 0x23f21f5c8e50ccd 0x255c33343ef80d2 0xfd64d8866687e7))) (q (q (w 0x25221ffc9770ccd 0x1a412044038932 0x101603486ac8483 0x199a1ddc3bb0ccd) (w 0x20a433344138f4e 0x108e24c89ca8833 0x199a222c64d0ccd 0x261433344799216)) (q (w 0x11f624c847c8913 0x251a249c65b0ccd 0x1c4c33344978932 0x12964cf86668937) (w 0x199a255ca510ccd 0x1eac33344b3925a 0x39e03480e6898f 0x199a264ca530ccd)))) (q (q (q (w 0x3f4333406b80d6 0x16e24c805a81fb 0x87a265c7eb0ccd 0xd4333421f80d2) (w 0x10e0218666806b 0x1bb2141c4990505 0xc3c33344cd80d2 0x10fe21f8666861f)) (q (w 0x199a267c0690d49 0xd8433344a7894e 0x13463e4866686c3 0x199a076c49901d9) (w 0x1cd4333445388a6 0xaae155866689bb 0x91a17cc2f90ccd 0x804333424780d2))) (q (q (w 0xc7e034831e8403 0xea197c069065d 0x16f4333403b80d2 0xcee19d866689c3) (w 0x228a099c1330ccd 0x1a406744e38932 0x79e03481e6819f 0x199a226c4990899)) (q (w 0x131433344fb924a 0x13fe2828666898b 0x75a282c0690a31 0x44c33341d78932) (w 0x13b603484ec8227 0x199a28bc5ab0ccd 0x92433344d589aa 0x144628886668493)))))) (q (q (q (q (q (w 0x199a17fc2ff0ccd 0x1a42a94237846e 0xafe15f86668a33 0x199a290c5230ccd) (w 0x1a4250452392be 0x149e24c853e8943 0x199a06ac49901a9 0x1a427344998a3a)) (q (w 0x28e051866689cf 0x199a28ec9db0ccd 0x1a413745258a4a 0x1a6034827884df) (w 0x199a13cc9430ccd 0x260c333434b8696 0x102e20586668a57 0x199a1acc3590ccd))) (q (q (w 0x5943334025804a 0xba6174866682cb 0x199a000c0010ccd 0x35c3334037806e) (w 0x52e0a5866681af 0x2542038c1e100e1 0x54c019452d835e 0x1407980f50322)) (q (w 0x28613580a10136 0x694050809b0629 0x28614981e909ee 0x3d650f82130c49) (w 0x69616e85a507c1 0x6ec19641e98742 0x9a2109c00300f2 0x28c4252426b843a)))) (q (q (q (w 0x89c2c34315846a 0x122c20b43e1822e 0x14d6123864a8a5f 0x1132082c10500cd) (w 0x215a29ec1610356 0x7aa29fc1710416 0x7e42a9c1f70ff2 0x155e0b0846300ea)) (q (w 0x13822b2c2190e79 0x6240044567825e 0x151e09785468ad3 0x71a2b5c3cd026d) (w 0xf3c31e456d8016 0x722b7c1370a76 0x15ba2b9c15b0356 0xb4c49f456f8016))) (q (q (w 0x137621b84dc8aeb 0x1872182c3051325 0x21a20a4c6330292 0x240ae817f0642) (w 0x15de08180f282ff 0x12c405e809d10cd 0x159205ec39104ae 0x15400444b1896e)) (q (w 0x8ee107823b010a 0x1722b2c6c70ca5 0x135c12a80f30276 0x155c27a80b7127a) (w 0x13dc03b8a230312 0x2f407944d7808e 0x1fe412e80cd0452 0x153c208836505d6))))) (q (q (q (q (w 0x2f627a84f7008e 0x30e06980c30e1d 0x8a60a985771001 0xe440708257116d) (w 0x25d405e808481c3 0x7dc0fc81d10436 0x288c0b084630f1e 0xbc06880c309ee)) (q (w 0x1dc11480e101f2 0xbe0a984f5008e 0xcd432387590ac9 0xad427a84b70016) (w 0xbc0ff824b04aa 0x13d406182290276 0xbe0a9804700ee 0x2f600589c90841))) (q (q (w 0xb7c061c43902c1 0x12ba070c6cd09e6 0x52419141d186de 0x52632f86330cb2) (w 0x1452114c3cf0209 0x9560068669074e 0x8e212ec27d052a 0xf4c0bc80eb00e2)) (q (w 0xc5c3f24071808e 0xdbc00688ad08ae 0x1d9435442b5835e 0xad40b186470896) (w 0x6bc1af846907ee 0x34257866302c2 0x1c412a829706de 0x956023827d04ba)))) (q (q (q (w 0x166c08380c90445 0x19c0e383a50746 0xdbc00687dd036e 0x21941df4223843a) (w 0x41c06484bb1272 0x71c0f386f90b36 0x3419a81b700ce 0x19fc1d3821d06de)) (q (w 0xd7c0a28161052a 0x19e413e82230cfa 0x9761b7800d095e 0x194412ac3cd04a9) (w 0x68c0a3407180e2 0x4f4004817b03f6 0x4c4095803f021a 0xf1c13e824d049e))) (q (q (w 0x11c12e89c9029e 0x297402781fa807f 0x58c1fb89e103f2 0x157c3ac82630d52) (w 0x87412a803f066a 0x11c006827d00e2 0x6a201fc6530c4e 0x10c408087ef0472)) (q (w 0x1b1c150853480e3 0x12dc22d846f03ce 0x1d6415d850b0a1a 0x4ae1b7800d066a) (w 0x4ac1e382230c8d 0x6bc11c412b8cca 0x4c60fc81f513c2 0x9f4149812b02c1)))))))) (q (q (q (q (q (q (q (w 0x1992095c297052a 0x51e1e386470446 0x5840ec81d50a1a 0x112c195817c8353) (w 0x157c3778647043a 0x4ac0d48335036e 0xa4c023800d04fa 0x1c2095c297052a)) (q (w 0xa5c0958935150a 0x194c3138047052a 0x112c3814071807e 0x3419a832f0abe) (w 0xc240a78507017e 0x232c0b182ef0856 0x8e420b84151056 0x94452c89670916))) (q (q (w 0x584145824d013e 0x654023827d0412 0xa2c0a3809e8257 0x754211414784fa) (w 0x51c14d81610f32 0x4ae02381950256 0xa3c0bc813102c1 0x256c22884228263)) (q (w 0x4c414d8a5d12f2 0x243e78538828f 0x286c20d807b027e 0x6740cd814f03f2) (w 0x1d8414d82d7031e 0x11c0a38131008e 0x7d422881b08263 0x5f61c0836a828f)))) (q (q (q (w 0x7dc2158451105d 0x334055813d021a 0x97c0a3817b02fe 0x4360af815d008e) (w 0x340a3c1d10cc5 0x5f40868101078e 0x9441228a59049e 0x4c4145824d013e)) (q (w 0x194c03886270256 0x6e411c400d807e 0xfe0ca8a5d12f2 0x205c07d81b903ad) (w 0x1c607280470bee 0x43638082b10e81 0x27340fb857101d9 0x4f4086853d01db))) (q (q (w 0x11c01f81110276 0x118409b410d80e2 0x1dc0b4835b0257 0x18b44e480ed05b6) (w 0xfc14d82b701ca 0x27e4086804700e2 0xadc0388047007e 0x220437b40e5821a)) (q (w 0x11c01f82b701ca 0x1c44e6810d00e2 0x11aa01fc047007e 0x8e40de81b30b5a) (w 0x1c625c838314fa 0x36006803f0c4d 0x169401fc00b05b9 0x19f2076c2a301cb))))) (q (q (q (q (w 0xd3c3048731089e 0x58429f8460821b 0x11c27b88cd012a 0x43446b80c3069e) (w 0xfc2d28465053e 0x101c07683c7079a 0x15e433e4095808e 0x113400580c3890a)) (q (w 0x214c04a81ab00e2 0x5140b04095808e 0xd8c11c8561021b 0x1c6038854f0862) (w 0xbe0a984d7005d 0x86437383dd0cd5 0x12dc2b5813703ce 0xbc005846106de))) (q (q (w 0x214c04a83a109ea 0xf42038c04700e2 0x23b43e7823900f6 0x25602389330886) (w 0x4c60a28239003d 0x3bc07983130769 0x13642c381350276 0x4de0af895104ae)) (q (w 0xf7412c838f1329 0x100a0a2c2cb0a16 0x2e41da41198232 0x51a0bec0ef01ee) (w 0x640be814f1392 0x3440bd8307083a 0x51e023800b0472 0xdac40082710169)))) (q (q (q (w 0x14dc05581ed03e6 0x45c06680b3044e 0x4640a380eb0012 0x11c098885300e2) (w 0x14bc1b640b58472 0x514113800902f6 0x2d416581370a12 0x4c403888530232)) (q (w 0x274a05ac239008e 0x4de002816102f6 0x1ef4271809b01dd 0x9c409e8139027e) (w 0x6ac104874912c2 0x214c05a813702c2 0x1b0205ac0470262 0x4f408b800902f6))) (q (q (w 0xd7c0dc81610a6e 0x214c08c8131016a 0x1b0411c40b5808e 0x51603d854502f6) (w 0x4e40ea835d042d 0x6e436081f500ee 0x4e423d4147808e 0x5843aa89bf064e)) (q (w 0xae404d814702e2 0x45c066897b0a6e 0x51e02381b90012 0x19a423080530a75) (w 0x14e02380770272 0x4ac0b083e11391 0x6244df88010b76 0x2408b80cd00a6)))))) (q (q (q (q (q (w 0x51c11c81b102e2 0x46403880b5028a 0x22029c04710a6 0x50c02381191252) (w 0xd6c121897a80e3 0x1c403b81f30642 0x1c6023817102f6 0x2e41d089950179)) (q (w 0x3dc08882af0206 0x640a0804f01de 0x3ac0fc81fb012a 0x27840d8841d0a96) (w 0x11c429823900e2 0x27e200cc0530286 0xd6c2a0895d012a 0x1ec03b813d028e))) (q (q (w 0x6e402986c103ea 0x11c42981190032 0x1584316849680e3 0x51c4bd84f309ee) (w 0x5c4208817b0012 0x640dc872d00e2 0x6602388530232 0x5843a4815706b5)) (q (w 0xada038c35f0372 0xd6c088853713f2 0x269c0a040958e92 0xb2412c82270642) (w 0x11c088854d016e 0xdb400440b58286 0xd6c03b820f1252 0x2540d58161016a)))) (q (q (q (w 0x6409880710472 0x214c08c80530286 0x660068627008e 0xb7408285a50a31) (w 0x214c4f48635079e 0x53c06e8019001a 0x2fc1344053808e 0x8a431a40718282)) (q (w 0x34023885313d2 0x246a04ac0dd0032 0x2c407980ef060a 0x1ec09f81f10642) (w 0x1bd403840b5808e 0x2d40fd816302f6 0x214c4f4821d012a 0x37400c800d008e))) (q (q (w 0x11c429864700a6 0x6432980dd001a 0x6ec11c407181ba 0x194a04ac00901d6) (w 0x13a05ac0dd0032 0x3cc07b80b70056 0x24e427284a28057 0x5d429985970bda)) (q (w 0xdbc1d08647043a 0x46c01580948173 0x12c05c80f30132 0x34429814101f6) (w 0x7b40d180dd0032 0x252015c04703de 0x2d401580cd01a2 0x14c023807103da))))) (q (q (q (q (w 0x27a413586468057 0x344298019017e 0x34404a816301ba 0x197a038c047019a) (w 0xe8415287e50ac6 0x6ec32b81e3063a 0x25403880090ff2 0x27a405f80cd01a2)) (q (w 0xdbc006804710a6 0xb0a038c0dd0032 0x14c01580f7002a 0x11c429802f09ee) (w 0x289c00ac0dd001a 0xa407b409580e2 0x5ec0fc802b02a6 0x374006804700f6))) (q (q (w 0x2e61ad8504816b 0x3cc2dc80090162 0x27a4029802b012a 0x64006804710a6) (w 0x25603880b501ba 0x3cc02580990011 0x2540a980771002 0x3740068047016a)) (q (w 0x13a4329409580e2 0x106a04cc1a301f6 0x1dc0f980ef0586 0x11c0a781890162) (w 0x3ae03b8800816b 0x26407589e90171 0x214c04a83a10c8e 0x1c406e8019001a)))) (q (q (q (w 0x2d400440b9808e 0x14c01580b90b72 0x643e7809901d6 0x214c04a864700e2) (w 0x14e06e800d008e 0x54c014899d0aa9 0x5ec0fc802b08c6 0x11c038805300f6)) (q (w 0x14e06e8019001a 0x18c2038c1890de5 0x27ac1e789c90a26 0x19e0db8067078e) (w 0x27a440080fb00e2 0x19e4f4806680e3 0x19e03380230ca5 0xefa04ac3a103c5))) (q (q (w 0x4a418b83c70382 0x27f403f800900a2 0x7dc0a9836f012a 0x4ec03380b7008e) (w 0x118c03880bf019a 0x214c4f481f70056 0x156406e8019001a 0x22ba033c04700a6)) (q (w 0x4e409f82c100f2 0x127a038c04700ee 0xbb203fc9e9043e 0x1d4c04ac3b5066e) (w 0xe841c5865300fe 0xe9c03f409986de 0x58411c88cf0292 0x19a419384150166))))))) (q (q (q (q (q (q (w 0xb9c21583090012 0x3dc16182710066 0x1c41ad8099002a 0x4fc01589790582) (w 0x19c03c80770272 0x27a41b780530ab2 0x11c006801910a6 0x2c194400d81ba)) (q (w 0x6609081c6802b 0x191c313836f10c1 0xae00683ed0b2a 0xaa019c2110859) (w 0x73c0e2402b8036 0x194c3d6866a80a7 0x1c619d840080cf 0x8641cd83690689))) (q (q (w 0x3140e281c70b2a 0xd04064839c80ff 0xd4c26783c31016 0x7142d0859507ce) (w 0x1a2c0ed81608133 0x4bc2a381b90926 0x2d610681f88167 0x1c3a05cc3f301d1)) (q (w 0x129c01240dd92a2 0x40e0978489094a 0x12e025804102a9 0x71c0f184b7118d) (w 0x5c405a410583ce 0x46608f843e816b 0x10ec4b1834305d9 0x934139820109ea)))) (q (q (q (w 0xfe41cd411b83fe 0x191c05580c506d2 0x50c0ac8133045a 0x15443b686628157) (w 0x684280845702c6 0xeec2778653037e 0x27404d81250e7a 0x57423f83db0156)) (q (w 0xe84313852902b6 0x4fc03180890622 0x1bc0048327027a 0x28bc018808700e6) (w 0x2c154830b0286 0x191a018c27f0ea6 0x111413e829100fe 0xe84313800b0062))) (q (q (w 0xc6320827f0622 0x71c330827d149d 0x4c090864707be 0xdfc1c4873d0432) (w 0x190400583a10062 0x10e421984188063 0xf34374866109da 0xea401b83ed07be)) (q (w 0xaa400981210cd6 0x57428b800b0c4e 0xc6320803102b6 0xfb42ca85fb0739) (w 0x268c32380c500df 0xf6c13f80bb060a 0x13cc2228a2f06ee 0x6540cc84f7145a))))) (q (q (q (q (w 0xaa43138031031a 0xeda018c1430a52 0x21c27984db06ee 0x288c0fc8191031e) (w 0x50c154820b00ee 0x20740fc40738062 0xaa410580771446 0x7e2018c03100e6)) (q (w 0x3dc04b80470642 0x13dc0cf819901f2 0xa5c0a1815b0756 0xce446640738062) (w 0xb403b80870102 0xc40398143008e 0xc8409f80ac8103 0xc52043c0470286))) (q (q (w 0x5bc38b80090376 0x5740fc87910312 0xcf4093408982b6 0x56c0ae82d902b2) (w 0x25c38d8036812f 0x2c41618191088a 0xc8403d813d010e 0xd6c17681a70112)) (q (w 0x11c1d982970102 0xc403983b10286 0x27606984b48103 0x84c17d80270011) (w 0x62404e80370966 0x6641ad8087088a 0x2040c6820b032e 0xa5c03983b3008e)))) (q (q (q (w 0x2c0f440318062 0x834105819909ee 0x11c14b803100e7 0x4f418680088103) (w 0x120c043c1b900f6 0x54c0448a0a813b 0xb60ad802d00ee 0x67c09f813901ed)) (q (w 0x56c1d584f703f2 0x10f40d240ab852e 0x56c0058213005a 0xe8425982970062) (w 0x20602380810156 0xb5a036c16d00d9 0x2407785090162 0x9c09f813908da))) (q (q (w 0x288c17d88cd013a 0xecc0cf81990326 0x20428882ad088a 0x56c0ae84b30426) (w 0x9e14b804700da 0x3a40cc807106a9 0x144415684450762 0xc4061406d852e)) (q (w 0x2ac1d08a0d0016 0x1cc023802700da 0x9e02382970062 0xd601a84870889) (w 0xd9c29f871d0651 0xe1c3ea808f069e 0xe840188305076e 0xa441568511145e)))))) (q (q (q (q (q (w 0x10040138035031e 0x191a01ac511023a 0xa4418d871d0032 0x1f2c228802704fa) (w 0xd1410c811d006a 0x191a00cc51106fe 0xcd42fc866110a2 0x1904009800b083e)) (q (w 0x64222804303ea 0x4741fb87cb08a2 0xd4452852306c2 0x662888027145e) (w 0x9941b482190689 0x10e37d855b0736 0x10c2d2842f053d 0xa4400581210c8e))) (q (q (w 0xedc188844504fa 0x28bc01a88a50032 0x9c01885110742 0x131c05784008033) (w 0xd61e580a3045e 0x10e0058a1d14cd 0x6601880270032 0x9e01583ef0cdd)) (q (w 0x1004188892308e1 0x111424d86db057e 0xc615684c509c2 0x1cf404f80a711a9) (w 0x1b610181cb04ee 0xfea038c4670479 0x24c136407385ea 0x19c41e28349020a)))) (q (q (q (w 0x1bac17b83970c92 0x1404214831f0b36 0x12bc18e83e3036e 0x2c1b783a5074e) (w 0x13d425b84a08103 0x6bc32a870b043a 0x19c4109896f0e5a 0xac1dc86290cda)) (q (w 0x1bac0c5408f8016 0x140406380c90b36 0x23c17a8053036e 0xea41d283a70742) (w 0xac040836f0746 0x5aa047c6470016 0x61c212801111ee 0x17141fe8409081e))) (q (q (w 0x160417285490b6a 0x59c18c831d05ea 0x14c2cd85f90dd6 0xe9c0db83350a02) (w 0x2c17a83a3074a 0x150a008c08f03c2 0x81c0fd846100c6 0x584198804f0412)) (q (w 0x58c27884f704a2 0xfdc204840f083e 0x25ba029c2f5080e 0x14c1fa88670a5a) (w 0x14e00c84070426 0x454049c34f08ed 0x60c3bb80631366 0x6b40278489000a))))) (q (q (q (q (w 0x92c27d82f50356 0x1004112886712a2 0x15ac33c4005880e 0x25ac10384610852) (w 0x92c4a88005003a 0x114c4338225006e 0x101c00c80530802 0x1bac19a85f905ea)) (q (w 0xdc4334800b0a02 0xe9c1d0801106d2 0x132a002c08f0746 0x99a008c0d70406) (w 0xbc3f9827d001e 0xf0c23080df0072 0xd3c1a883e30696 0xe843418347069a))) (q (q (w 0xe4c1ca8019074a 0xcd42af81b70b36 0x41c32f400f8016 0x9b40b089bf0a3e) (w 0xd2429580630072 0xbdc07d84990076 0xf141e383e507c6 0xc7425787e502ce)) (q (w 0x166c00c83a50742 0x2c16e85a5036e 0x14c418e800f005f 0x23c51386630c8e) (w 0x19bc1048476801f 0x13ec2148683069e 0x58401783690726 0x10042958531063a)))) (q (q (q (w 0xe8400786290cda 0x289c00c80050752 0x582007c00b011e 0x4bc0a583f10456) (w 0x1984017c0190956 0x23c0028a27001e 0x258410d8494800b 0x11c50e400f8412)) (q (w 0x44421f4005800a 0x144192812c8077 0x1e40a7810f0f1e 0x14602381ad00b2) (w 0x14e396877b0805 0xf423e8181048d 0x18dc28f80390212 0x1f941e7826d0ce6))) (q (q (w 0x22c1b784af078e 0xc742c588930b42 0x7142ca893905e2 0x59a01cc00b0cda) (w 0xdbc0468039072e 0x7142d0808b0b16 0xe6005866d063a 0x34c0a783ad0691)) (q (w 0x24dc040805707c6 0x3ec1e786370072 0x162c2ca85a10116 0xc741b781c5095e) (w 0x19201cc00b0cda 0x2c0db403d80e2 0x1660bc851c80af 0x15e2032c00b0781))))))))) (q (q (q (q (q (q (q (q (w 0x2c3ee40718016 0x22e00583348103 0xfba046c00b095d 0x2c202408f8016) (w 0x29e0058434813b 0x299a055c00b0909 0x2c21040ad8016 0x30e005837c8177)) (q (w 0x33a063c00b048d 0x2c28240cf8016 0x37e00584c281af 0x12fa074c00b0941) (w 0x2c27340f98016 0x416005842881f7 0x26203fc00b00fd 0x2c01340998016))) (q (q (w 0x9e1e380ec8017 0x19603284b10ad9 0xba083c15d09a5 0x80c27f402f8056) (w 0xa340548962821f 0x584054c3eb077a 0x12a208ac35f0032 0x3fc0fb411d82f2)) (q (w 0x23c3be84550742 0x4741dc86730376 0x4540c2835f02c2 0x6141af80830ee6) (w 0x2aa041c35f0af6 0x72c0b040ff800a 0xbcc19f852704f6 0x2742001c00302ee)))) (q (q (q (w 0x342904115825e 0xbb2006c0cd01d6 0x47606680b1097a 0x6240dd816f0011) (w 0x47e106879103f2 0x4960e681d5056d 0x142437b82cf0f6d 0x5e445686db0a1e)) (q (w 0x4ae481822a8253 0x1cf2096c25b02c1 0x13a098c251048a 0x13e0fc81fb032a) (w 0x11a0a2c04d06e5 0x2354100414781d6 0x50c07883788293 0x543c480a681e3))) (q (q (w 0x6e43598172814f 0x16542fd893882ab 0x2874015815787da 0x1b6036829c82cf) (w 0x19dc22d8645018d 0x22341cf848f088e 0x18f426a812302c2 0xf1c1e7834f0c46)) (q (w 0x3b400a80fb0cfe 0x58206fc0df00e2 0x1b9c15385db09aa 0x3b43b98665078e) (w 0x4c00d86410156 0x29a091c27d0796 0xebc05580fb09d6 0x48c009801b0c82))))) (q (q (q (q (w 0x2b450e816701be 0x1ac403640a7943a 0x4bc3ba80350266 0xd6051822f015e) (w 0x28c01a801b0801 0x59c50e80a7015a 0x50400186f4806b 0x50c50e8073017e)) (q (w 0x1dc00d86610a52 0xe15480130c82 0xc4f9809102c1 0x4c3208077058a) (w 0xd4001c5290552 0xd6097803c8027 0xa141f6830300c9 0x1b6166843e80cb))) (q (q (w 0x19433440918232 0x191c0628167143a 0x182009c6270026 0x12e4019854f09b6) (w 0x29ec0aa40338026 0x11e41ff840112a6 0xf1c266406183fa 0x196098809f06d2)) (q (w 0x1b3421b8a2f05fd 0x287403284450936 0x19600981ff02be 0xf3c18e84d50c71) (w 0x28740768065078e 0x10c0b380130296 0x10e0b380130032 0x19600982ad01c1)))) (q (q (q (w 0x19403880ff0cf9 0x287400d82990066 0x59c00c804302c2 0x9c26240438026) (w 0x2b4013c013143a 0x640548161143a 0x46a032c1670026 0x10bc49f81ff1182)) (q (w 0x28740768015078e 0x314039409f8026 0x1ce03886730ca2 0x10c0328a1d013e) (w 0x9c039409f82ce 0x5840218065143a 0x59c0098019013e 0x1fc13e86cc804f))) (q (q (w 0x7fc0a5803709aa 0x191c2948013143a 0x10e013802b0036 0x4c15682d50215) (w 0x19ac1e6808080cb 0xa6401980650cca 0x14a400d804302c2 0x4c50e802b0032)) (q (w 0xc0134013804e 0xc090806e8007 0xe3138013143a 0x15d2009c46d0f19) (w 0xa4c102401b910e 0x53c07280e6804f 0x1e43bd88030282 0x1240048003008e)))))) (q (q (q (q (q (w 0xf406985cb02c2 0x35401583b90dfa 0x2b2019c003008e 0xcc0028043807a) (w 0x1c2019c02b0772 0x58412589070742 0x34c041828304ee 0xc02386fd0526)) (q (w 0x10a01ec3b9007a 0xac01e80050772 0x34c28d40338066 0xc0238053007b) (w 0x11c37e80330087 0xce01583b90006 0x22243bd8803042d 0x2400180d30b96))) (q (q (w 0x34c2e581610092 0xee409580d50006 0x14e00180470056 0x14005c0ab0015) (w 0x10a019c03300a6 0x11c0198043857a 0xce01583b90006 0x196001828f0505)) (q (w 0xb8c037c219058d 0x1941d381610cee 0x241a038c003008e 0x23c1d0807101ba) (w 0x15c3b5804700ca 0x39a032c00301a6 0x1d2409c813d1516 0x77c0ee800912c2)))) (q (q (q (w 0x11742ed897f03a6 0x1032038c003008e 0x58c07482f5096e 0xa4c38787f70432) (w 0x34c032815f00e2 0xc02380d50072 0x22c2fc803f0b4a 0x11a039c02b0066)) (q (w 0x8fa01ec003007a 0x34c03c807f8526 0xe1401f85a500e2 0xf40d5820903ee) (w 0xac0398003008e 0x10602081c2807b 0xac01c8005011d 0xf601e80718066))) (q (q (w 0x15ca039c20d0195 0xc743f040818412 0x20e1d382890cee 0x1c3c3fb80a100b5) (w 0xc1d080830526 0x2c01c83ed0b16 0xc069806502be 0x1fc041400b8072)) (q (w 0x11cc0558003008e 0x2c332851b02be 0xc02380d30072 0xac01e83ed0b16) (w 0x502005c0710066 0x58402483210982 0xee402980d50dfa 0x172c00581430056))))) (q (q (q (q (w 0x10c001804701a6 0xac1dc8003008e 0x58c037827a8017 0xe400180d3013a) (w 0xe417a86630056 0x15c3b5800b0056 0xac00281568017 0x72c13a400b8016)) (q (w 0x2c00181790516 0xa540ff88ea8057 0xa019c00b0006 0x159c07e403981b6) (w 0x2c26a82d30406 0x221c46684dc807b 0x2c00184c51406 0x1644e981608087))) (q (q (w 0x2c0bc802b0072 0x21411e80408093 0x54c03b8481041e 0x3b406b834f078e) (w 0x57c00180470ade 0xd600580348083 0x11c02480050081 0x272407640538006)) (q (w 0x124002805300b7 0x9e2029c003008e 0x30c22d83f700d6 0xd4331831d018e) (w 0x8c0f240658016 0x12040d1806500ce 0x14c1ad865300ee 0x4b2011c003008e)))) (q (q (q (w 0x14fc03b8463001e 0x11c2b780d7069e 0xd7c08640538006 0x124002805280cb) (w 0x14e00180470046 0x1234066830f01d5 0x109c00780d90ff2 0x14fc03b848102c2)) (q (w 0x11c011805306b6 0x8ea007c00b0006 0xd5c22c80770312 0x541e3834f09aa) (w 0xc0a7800b01da 0x341604023800a 0x3040128103022a 0xe641cd82ef017e))) (q (q (w 0x441ac803506d2 0x574024800b0006 0x116c1fb8448801b 0xb4c13c84e10023) (w 0x96005820309aa 0xd5c3f981090c39 0x3e40e48893006b 0xc740468a0f00d2)) (q (w 0x198c3358669009a 0x104428184e080a7 0x70c3af81510096 0x1dc240820f084e) (w 0x34331802500a6 0x162c2ca85a10b92 0xfc1f680570b4a 0x11c02480050016))))))) (q (q (q (q (q (q (w 0xc05b815f029e 0x41c00f400d801e 0x1dc160401f841a 0x2406681890162) (w 0x58414d813708ba 0x53c0068065003e 0xc0238049001e 0x80c270850a801b)) (q (w 0xbf2007c00b00d6 0x3c0b284ad05ce 0x57c005812f06b2 0x44007401f8056) (w 0xf1c4e486630f1a 0x15c2e480050176 0x261c0bd80088023 0x1dc0c4814714f2))) (q (q (w 0x80409340258006 0xe6c004836900aa 0x9405f80d10276 0x53c00580770312) (w 0x14a012c003016e 0x16542c5803f0b4a 0x94029c3ed0b42 0xfb42ca8011007a)) (q (w 0x11c0158005003e 0x13a008c00d0006 0x5e442980590642 0x149200fc00b0006) (w 0x2c124835902e2 0xf637380ba804b 0x34008801f000a 0x22027c003008e)))) (q (q (q (w 0x62422f805580a2 0x14fc03b846302c2 0x58202bc003008e 0x106c0b8817b00aa) (w 0xf240c48241083e 0x1a417782f100c6 0x4141a4837309f2 0x1433180530cd2)) (q (w 0x162c01f85f30b4a 0x13c02b846107da 0xc023801f004a 0x3600680110016) (w 0x2c00180d30815 0x14020805a8023 0x60c213401f8022 0x50c1ad855500ee))) (q (q (w 0x440ae8003008e 0x7e006801f004b 0x10610182d312cd 0x262011c0110045) (w 0x72445580c9006a 0x1342ae806901f2 0x16542d286610cd6 0x232201ac03f07da)) (q (w 0x114406884fd07e6 0x6243a680090476 0x2c03b8481041e 0x19a2026c003029e) (w 0x8c3238035806a 0x140068003008e 0x10402680238022 0x2c0ae801f016e))))) (q (q (q (q (w 0xc023800d0426 0x8c00f40418022 0x10040078261041e 0x11c0ae815f0082) (w 0x33a00fc00d0006 0x84c080802d06b6 0xb5c01c820d000a 0x11c005835f02c2)) (q (w 0x8e00f800d0006 0x104c45682310e45 0x58422e85db12fe 0x15ba020c00b0072) (w 0x1cc1a788c906b6 0x13242ed833302c2 0x100400180470082 0x7c005800d0046))) (q (q (w 0x194c110837a809b 0x1344e4806706ea 0x168402084c9096e 0x100401f83ed0c02) (w 0xc023800b0046 0xa1a011c01f001a 0x3bc0798191123e 0x1e409f80090162)) (q (w 0x834524808900f6 0x2c2ed81610072 0xe6001814f008e 0x2c4093809700bd) (w 0x1e409e80770012 0x58408f82d900f6 0x136001814f06be 0x29404d838d02b1)))) (q (q (q (w 0x132420984df046a 0xe402684010082 0x2c00f8023029e 0x7e0068003008e) (w 0x8e0088005007a 0xde4068813107a9 0x150403b8189065a 0xf5c07e8451003a)) (q (w 0xb4c007850907b2 0x574005820309aa 0xc05b814f0022 0x3c409880ee8073) (w 0x2c00180d10052 0x5440a4804a8053 0x624014832d0012 0x53c056803500ee))) (q (q (w 0x8c01c8647016e 0x3400180470016 0x460088005003e 0x8e00f8a270079) (w 0x22014c4630059 0x9ba016c6990796 0xa01ac8ab05ea 0x1982014c00b0052)) (q (w 0xfc2d28461006a 0xd61f685950b16 0x2240b0807503d5 0xd403b84630312) (w 0x1d42b44039800a 0xd403b846314f2 0x34c2e58161144e 0x4400f800d008e)))))) (q (q (q (q (q (w 0xe40018023029e 0x7c00680470016 0xc011814f0022 0xb8402e8044801b) (w 0x200c1bc80e30402 0x1dc3bb8987000e 0x1044143854102a6 0xcc1d884f30172)) (q (w 0x14ac0ff82950296 0xc023800b02be 0x1c9c07a4007801a 0x19c15183e90b4a) (w 0x47425b835b1392 0x11d446682150c0a 0xcdc031813900ee 0x1244002800900fa))) (q (q (w 0x4dc25c820901b2 0x10c4024806508ba 0x1c0b08003008e 0x46005800d0032) (w 0x4a400fc0050175 0x13141e380430856 0x5840018047055a 0x2c0068019000e)) (q (w 0xa4c42940238022 0xf600280bc8073 0x3400180470072 0x52020c0230022) (w 0xdc020805708c2 0x1400580070046 0xc0238039005e 0x3b2003c011001a)))) (q (q (q (w 0x4c22083c7004a 0x233422284010036 0xa5400780050766 0x6400180a90a56) (w 0x3e005800d000e 0x1410482070069 0x1b6c018829313e2 0x11c156800f02c2)) (q (w 0x2c00680190006 0x21e4330400f800e 0x107c1fb808b0bf2 0x7fc14a84f30172) (w 0x2c006852b000e 0xa4c01640118006 0x24a009c00b0006 0x14264801506ee))) (q (q (w 0x82420080370026 0xc023845d06be 0x440b0800f000e 0x56005800d0032) (w 0x6b414084690089 0x34c009870f13ae 0x58400180470526 0x2c00680190022)) (q (w 0x272400f800f002a 0x4a007c015001e 0x275c140812b00a2 0x11c14980d30e1e) (w 0x6400881610006 0x3c00a800b001a 0x7e40c485528027 0xd403b846300ea))))) (q (q (q (q (w 0x3c0a78013000a 0x11c0088161002a 0x2c00680190006 0xbe424e4007800e) (w 0x3600582cb0406 0x83c22f89290e2d 0x50c1ad80770e92 0x3e0038003008e)) (q (w 0x1c0ae800d00b5 0xc0238049000a 0xe2c04a400f801e 0x4fc07b80ef0ea6) (w 0x1d244b082710272 0x58409b81ab0412 0x11c02480070536 0x1ec4e240118006))) (q (q (w 0x2d4106873904b6 0x11c00780118022 0x3401e400f8006 0xc023815d0056) (w 0xc32006c00f000e 0x6ac2ac8009022e 0x4e239800b02c2 0x5600180d31135)) (q (w 0x14fc1ad84610add 0x11c007800d0026 0x242006c0070006 0x11a007c00b02ba) (w 0x97a008c0030022 0x2c1ee82d10502 0xfc2d281448037 0x6c400280b30036)))) (q (q (q (w 0x14fc0b8801508c2 0x3c008801302b6 0x11c005800d0222 0xba2006c0070006) (w 0x3e0058019055a 0x43c4e4800101d9 0x9c017800b0066 0x60018047000e)) (q (w 0x58400781690179 0x2c00c80050002 0x1c023800d004e 0x258c29540018006) (w 0x2c0018479029a 0x584166803a8023 0x3400c80010022 0x1c00180470016))) (q (q (w 0x28c11b84008003 0x258c010400d8016 0x1cf400481b504a6 0x4ec09a81fb0566) (w 0x6e43598117027a 0x7f420080af12a6 0x4600580030556 0x8bc4e786af09a1)) (q (w 0x1dba009c00b0006 0x4d419681fb002e 0x49408b813d0276 0x6ac009829b003a) (w 0x44239800302c2 0x100404383d0802b 0xd6c06b40178016 0x11cc00680050052)))))))) (q (q (w 0x1c0008011002a 0xf2002c003008e 0x11cc009800f0102 0x6403081610356) (w 0xc023800b000a 0xc02002c001000e 0x2c15581fd0592 0x8cc0898412801b)) (q (w 0x2c0368160801f 0x4e3dc80028023 0x5c009800f0011 0x44423980110032) (w 0x4002800d029e 0x1c00180470016 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h79 h95 h96 h97 h111 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have good : Claims4 f s2076050 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1189,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3873⟩,⟨Z400,Z1402,Z2859,Z400⟩,⟨Z626,(R u34 Z1802 34),(R Z3201 u61 61),Z626⟩,⟨(R Z966 u81 81),(R u98 Z2148 98),Z3641,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1262,Z2652,Z3914⟩,⟨(R u65 Z446 65),Z1452,(R (R Z2935 u59 59) u61 61),(R u65 Z446 65)⟩,⟨Z704,(R u39 Z1868 39),Z3318,Z704⟩,⟨Z1021,Z2223,Z3739,Z1021⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1303 18),(R Z2696 u114 114),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u43 Z516 43),Z1510,Z2977,(R u43 Z516 43)⟩,⟨(R (R u79 Z771 79) u95 95),(R u39 Z1959 39),Z3475,(R (R u79 Z771 79) u95 95)⟩,⟨(R Z1072 u81 81),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3791,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1358,Z2761,(R (R Z4073 u32 32) u96 96)⟩,⟨Z593,(R u63 Z1571 63),Z3071,Z593⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2053,Z3577,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1129,(R (R Z2379 u109 109) u112 112),Z3831,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1212,(R (R Z2615 u55 55) u59 59),Z3878⟩,⟨Z405,Z1414,(R Z2884 u55 55),Z405⟩,⟨(R u45 Z638 45),(R u98 Z1829 98),(R (R Z3225 u125 125) u128 128),(R u45 Z638 45)⟩,⟨(R u18 Z983 18),(R u98 Z2157 98),Z3684,(R u18 Z983 18)⟩⟩,⟨⟨Z172,Z1268,Z2664,Z3934⟩,⟨(R u65 Z452 65),(R Z1471 u61 61),Z2958,(R u65 Z452 65)⟩,⟨Z719,Z1905,Z3327,Z719⟩,⟨(R Z1044 u17 17),(R u48 (R u43 Z2230 43) 48),Z3760,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),(R (R Z2721 u55 55) u61 61),Z4044⟩,⟨(R u43 Z532 43),Z1532,Z2994,(R u43 Z532 43)⟩,⟨(R u48 Z792 48),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3506,(R u48 Z792 48)⟩,⟨(R u18 Z1089 18),(R u48 (R u45 Z2330 45) 48),Z3803,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z310 39),(R Z1367 u59 59),Z2782,(R (R Z4077 u32 32) u96 96)⟩,⟨Z600,(R u98 Z1736 98),(R Z3096 u59 59),Z600⟩,⟨Z937,Z2064,Z3591,Z937⟩,⟨(R Z1154 u55 55),(R u48 Z2452 48),Z3839,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1224,Z2624,Z3883⟩,⟨(R u1 Z421 1),Z1429,(R (R Z2907 u119 119) u128 128),(R u1 Z421 1)⟩,⟨(R u79 Z647 79),(R u98 Z1839 98),(R u63 Z3236 63),(R u79 Z647 79)⟩,⟨(R u82 Z999 82),(R u98 Z2163 98),Z3719,(R u82 Z999 82)⟩⟩,⟨⟨Z186,Z1277,Z2678,Z3944⟩,⟨Z486,Z1490,(R Z2962 u123 123),Z486⟩,⟨Z723,(R u98 Z1937 98),Z3337,Z723⟩,⟨Z1057,Z2265,Z3764,Z1057⟩⟩,⟨⟨Z244,(R u82 Z1329 82),Z2733,Z4049⟩,⟨(R u79 Z543 79),Z1536,Z3001,(R u79 Z543 79)⟩,⟨(R u79 Z805 79),(R u48 (R u39 Z2013 39) 48),Z3540,(R u79 Z805 79)⟩,⟨(R u82 Z1108 82),(R u45 Z2339 45),Z3809,(R u82 Z1108 82)⟩⟩,⟨⟨Z329,Z1381,Z2789,Z4156⟩,⟨Z613,(R u43 (R u39 Z1751 39) 43),(R (R Z3118 u123 123) u128 128),Z613⟩,⟨Z950,(R u45 (R u43 Z2077 43) 45),Z3596,Z950⟩,⟨Z1161,(R u48 (R Z2459 u47 47) 48),Z3854,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1235,(R Z2643 u119 119),Z3895⟩,⟨(R u65 Z437 65),(R Z1441 u96 96),Z2912,(R u65 Z437 65)⟩,⟨(R u79 Z658 79),(R u45 (R u39 Z1854 39) 45),(R u63 (R u48 Z3267 48) 63),(R u79 Z658 79)⟩,⟨(R u82 Z1009 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3733,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1286 u81 81),Z2682,Z3956⟩,⟨Z501,(R (R Z1499 u95 95) u125 125),Z2966,Z501⟩,⟨(R u111 (R u79 Z759 79) 111),(R u98 Z1944 98),Z3422,(R u111 (R u79 Z759 79) 111)⟩,⟨Z1064,(R (R Z2272 u107 107) u112 112),Z3784,Z1064⟩⟩,⟨⟨Z281,Z1337,(R (R Z2752 u119 119) u125 125),Z4061⟩,⟨(R u79 Z555 79),(R Z1548 u96 96),Z3010,(R u79 Z555 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z2021 39),Z3560,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),Z2375,Z3827,(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1392 u95 95) u123 123),Z2799,Z4161⟩,⟨Z617,(R u39 Z1765 39),Z3177,Z617⟩,⟨Z961,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3613,Z961⟩,⟨(R (R Z1180 u95 95) u119 119),Z2499,Z3861,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3874⟩,⟨Z402,Z1403,Z2872,Z402⟩,⟨(R u45 Z627 45),(R u98 Z1826 98),Z3222,(R u45 Z627 45)⟩,⟨(R Z967 u81 81),(R u98 Z2151 98),Z3680,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1264,Z2653,Z3916⟩,⟨(R u65 Z447 65),Z1455,(R (R Z2938 u59 59) u61 61),(R u65 Z447 65)⟩,⟨Z713,(R u45 Z1872 45),Z3319,Z713⟩,⟨Z1023,(R u48 (R u43 Z2224 43) 48),Z3756,Z1023⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1308 18),(R Z2697 u114 114),Z4031⟩,⟨(R u43 Z521 43),Z1519,(R Z2990 u50 50),(R u43 Z521 43)⟩,⟨Z777,(R u39 Z1962 39),Z3493,Z777⟩,⟨(R Z1074 u81 81),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3792,(R Z1074 u81 81)⟩⟩,⟨⟨Z300,(R Z1363 u59 59),Z2767,(R (R Z4074 u32 32) u96 96)⟩,⟨Z595,(R (R Z1574 u15 15) u32 32),(R Z3092 u59 59),Z595⟩,⟨Z917,Z2056,Z3578,Z917⟩,⟨Z1132,(R u48 Z2446 48),Z3833,Z1132⟩⟩⟩,⟨⟨⟨Z88,Z1214,(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z406,Z1423,Z2898,Z406⟩,⟨(R Z639 u15 15),(R u98 Z1836 98),(R (R Z3226 u125 125) u128 128),(R Z639 u15 15)⟩,⟨(R u18 Z985 18),(R u98 Z2158 98),Z3686,(R u18 Z985 18)⟩⟩,⟨⟨Z175,Z1271,Z2665,Z3936⟩,⟨Z455,(R Z1473 u61 61),(R (R Z2959 u123 123) u125 125),Z455⟩,⟨Z720,(R u34 Z1911 34),Z3328,Z720⟩,⟨Z1051,(R u43 Z2233 43),Z3761,Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),(R (R Z2722 u55 55) u61 61),Z4045⟩,⟨(R Z533 u15 15),Z1533,Z2995,(R Z533 u15 15)⟩,⟨(R u48 Z795 48),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3517,(R u48 Z795 48)⟩,⟨(R u18 Z1094 18),(R u48 (R u45 Z2331 45) 48),Z3805,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z316 39),Z1369,Z2783,(R (R Z4078 u32 32) u96 96)⟩,⟨Z608,(R u98 Z1739 98),Z3111,Z608⟩,⟨(R Z938 u17 17),(R u45 (R u43 Z2065 43) 45),Z3593,(R Z938 u17 17)⟩,⟨(R Z1155 u55 55),(R u48 (R Z2456 u47 47) 48),Z3840,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1227,Z2630,Z3884⟩,⟨(R u1 Z423 1),Z1430,(R Z2908 u119 119),(R u1 Z423 1)⟩,⟨Z650,(R u98 Z1840 98),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z650⟩,⟨(R u82 Z1000 82),(R u43 Z2172 43),Z3721,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1280,Z2679,Z3945⟩,⟨Z488,(R (R Z1495 u95 95) u125 125),(R Z2963 u125 125),Z488⟩,⟨(R u79 Z752 79),(R u98 Z1938 98),Z3339,(R u79 Z752 79)⟩,⟨Z1058,Z2269,Z3765,Z1058⟩⟩,⟨⟨Z249,(R u82 Z1331 82),(R (R Z2747 u119 119) u125 125),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u79 Z544 79),Z1545,Z3003,(R u79 Z544 79)⟩,⟨(R u79 Z808 79),(R u48 (R u39 Z2016 39) 48),Z3542,(R u79 Z808 79)⟩,⟨(R u82 Z1109 82),(R u48 Z2341 48),Z3817,(R u82 Z1109 82)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1388 u95 95),Z2793,Z4157⟩,⟨Z614,(R u39 Z1752 39),(R (R Z3119 u123 123) u128 128),Z614⟩,⟨Z951,(R u45 Z2083 45),Z3602,Z951⟩,⟨Z1167,(R u48 (R Z2460 u47 47) 48),Z3858,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1236,(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨(R u65 Z440 65),(R Z1442 u96 96),Z2920,(R u65 Z440 65)⟩,⟨(R Z669 u109 109),(R u39 Z1855 39),(R u63 (R u48 Z3270 48) 63),(R Z669 u109 109)⟩,⟨(R u82 Z1010 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3735,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1288,Z2690,Z3957⟩,⟨(R Z509 u66 66),Z1500,Z2968,(R Z509 u66 66)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u98 Z1948 98),Z3424,(R u111 (R u79 Z763 79) 111)⟩,⟨Z1065,(R (R Z2274 u107 107) u112 112),Z3786,Z1065⟩⟩,⟨⟨Z287,Z1341,Z2753,Z4062⟩,⟨(R Z562 u107 107),(R Z1552 u96 96),(R Z3015 u114 114),(R Z562 u107 107)⟩,⟨(R u82 Z906 82),(R u48 Z2025 48),Z3572,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R (R Z2376 u109 109) u112 112),Z3828,(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1393 u95 95) u123 123),(R Z2802 u114 114),Z4163⟩,⟨Z618,(R (R (R Z1793 u97 97) u103 103) u107 107),(R Z3198 u61 61),Z618⟩,⟨Z962,Z2117,Z3620,Z962⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3863,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1208 u32 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3875⟩,⟨Z403,Z1404,(R Z2880 u55 55),Z403⟩,⟨(R u45 Z628 45),(R u98 Z1827 98),Z3223,(R u45 Z628 45)⟩,⟨Z970,(R u98 Z2152 98),Z3682,Z970⟩⟩,⟨⟨(R u65 Z130 65),Z1265,Z2654,Z3917⟩,⟨(R u65 Z449 65),(R Z1469 u61 61),Z2947,(R u65 Z449 65)⟩,⟨Z714,(R (R (R Z1899 u97 97) u103 103) u109 109),Z3321,Z714⟩,⟨Z1038,(R u48 (R u43 Z2228 43) 48),Z3758,Z1038⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),(R Z2699 u114 114),Z4032⟩,⟨(R u43 Z522 43),Z1520,(R Z2991 u50 50),(R u43 Z522 43)⟩,⟨Z788,(R u39 Z1971 39),Z3495,Z788⟩,⟨Z1076,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3799,Z1076⟩⟩,⟨⟨(R u39 Z304 39),(R Z1364 u59 59),(R Z2779 u50 50),(R (R Z4075 u32 32) u96 96)⟩,⟨Z597,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3093 u59 59),Z597⟩,⟨Z922,(R (R Z2058 u103 103) u112 112),Z3579,Z922⟩,⟨(R Z1151 u55 55),(R u48 Z2448 48),Z3835,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1215,(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R u1 Z417 1),Z1424,Z2904,(R u1 Z417 1)⟩,⟨(R u79 Z645 79),(R u98 Z1837 98),(R (R Z3227 u125 125) u128 128),(R u79 Z645 79)⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z3716,(R u82 Z997 82)⟩⟩,⟨⟨Z184,Z1273,(R Z2671 u50 50),Z3938⟩,⟨Z460,Z1478,(R (R Z2960 u123 123) u125 125),Z460⟩,⟨Z721,(R u98 Z1932 98),Z3333,Z721⟩,⟨Z1052,(R u48 Z2240 48),Z3762,Z1052⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),(R (R Z2724 u55 55) u61 61),Z4047⟩,⟨(R u79 Z539 79),Z1534,Z2997,(R u79 Z539 79)⟩,⟨(R (R Z798 u15 15) u32 32),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3536,(R (R Z798 u15 15) u32 32)⟩,⟨(R u82 Z1103 82),(R u48 (R u45 Z2332 45) 48),Z3806,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1370,Z2787,Z4153⟩,⟨Z610,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3112,Z610⟩,⟨Z948,(R u45 Z2070 45),Z3594,Z948⟩,⟨Z1156,(R u48 (R Z2457 u47 47) 48),Z3841,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1229 u96 96),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨(R u1 Z424 1),Z1436,(R (R Z2909 u119 119) u128 128),(R u1 Z424 1)⟩,⟨Z652,(R u98 Z1841 98),(R u63 Z3265 63),Z652⟩,⟨(R u82 Z1007 82),(R u43 Z2174 43),Z3722,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1282 u81 81),Z2680,(R (R Z3946 u32 32) u96 96)⟩,⟨Z489,(R (R Z1496 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z489⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1942 98),Z3341,(R u111 (R u79 Z754 79) 111)⟩,⟨Z1059,(R (R Z2270 u107 107) u112 112),Z3773,Z1059⟩⟩,⟨⟨Z275,(R u82 Z1332 82),(R (R Z2748 u119 119) u125 125),Z4059⟩,⟨Z546,Z1546,Z3004,Z546⟩,⟨Z814,(R u48 (R u39 Z2019 39) 48),Z3543,Z814⟩,⟨(R u82 Z1113 82),(R u48 Z2345 48),Z3823,(R u82 Z1113 82)⟩⟩,⟨⟨Z332,(R (R Z1389 u95 95) u123 123),Z2794,Z4158⟩,⟨Z615,(R u43 (R u39 Z1763 39) 43),(R (R Z3120 u123 123) u128 128),Z615⟩,⟨Z952,Z2100,Z3604,Z952⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2461 48),Z3859,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1248,(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨(R u65 Z441 65),(R Z1446 u96 96),(R (R Z2933 u59 59) u61 61),(R u65 Z441 65)⟩,⟨Z694,(R u45 (R u39 Z1866 39) 45),(R u63 (R u48 Z3272 48) 63),Z694⟩,⟨(R u82 Z1011 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3737,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1290 18),Z2691,Z3959⟩,⟨(R Z510 u66 66),Z1507,Z2969,(R Z510 u66 66)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u98 Z1949 98),Z3445,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1069,(R u45 Z2281 45),Z3787,Z1069⟩⟩,⟨⟨Z288,Z1344,Z2755,Z4063⟩,⟨Z565,(R u63 Z1566 63),(R Z3016 u114 114),Z565⟩,⟨(R u82 Z907 82),(R u48 Z2028 48),Z3574,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R (R Z2377 u109 109) u112 112),Z3829,(R u82 Z1120 82)⟩⟩,⟨⟨Z386,Z1394,(R Z2804 u114 114),Z4164⟩,⟨Z624,(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z3199 u61 61),Z624⟩,⟨Z963,(R u34 Z2125 34),Z3632,Z963⟩,⟨Z1182,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3866,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1211,Z2594,Z3876⟩,⟨Z404,Z1410,(R Z2883 u55 55),Z404⟩,⟨(R u45 Z637 45),(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),(R u45 Z637 45)⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),Z3683,(R u18 Z974 18)⟩⟩,⟨⟨Z139,Z1267,Z2655,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u65 Z450 65),(R Z1470 u61 61),Z2948,(R u65 Z450 65)⟩,⟨Z718,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3325,Z718⟩,⟨Z1039,(R u48 (R u43 Z2229 43) 48),Z3759,Z1039⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),Z2700,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u43 Z528 43),(R Z1526 u32 32),Z2992,(R u43 Z528 43)⟩,⟨(R u48 Z790 48),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3496,(R u48 Z790 48)⟩,⟨(R u18 Z1083 18),Z2329,Z3801,(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1366 u59 59),Z2781,(R (R Z4076 u32 32) u96 96)⟩,⟨Z598,(R u98 Z1735 98),(R Z3094 u59 59),Z598⟩,⟨Z935,(R (R Z2059 u103 103) u112 112),Z3589,Z935⟩,⟨(R Z1153 u55 55),(R u48 Z2450 48),Z3837,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨(R u1 Z420 1),Z1428,(R (R Z2906 u119 119) u128 128),(R u1 Z420 1)⟩,⟨(R u79 Z646 79),(R u98 Z1838 98),(R Z3229 u128 128),(R u79 Z646 79)⟩,⟨(R u82 Z998 82),(R u98 Z2161 98),Z3718,(R u82 Z998 82)⟩⟩,⟨⟨Z185,Z1274,(R Z2673 u50 50),Z3939⟩,⟨(R Z483 u2 2),Z1481,(R (R Z2961 u123 123) u125 125),(R Z483 u2 2)⟩,⟨Z722,(R u98 Z1936 98),Z3335,Z722⟩,⟨Z1053,(R u48 Z2242 48),Z3763,Z1053⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),(R (R Z2726 u55 55) u61 61),Z4048⟩,⟨Z541,Z1535,Z2998,Z541⟩,⟨(R u79 Z804 79),Z2011,Z3538,(R u79 Z804 79)⟩,⟨(R u82 Z1107 82),(R u48 (R u45 Z2333 45) 48),Z3808,(R u82 Z1107 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1375,Z2788,Z4154⟩,⟨Z612,Z1746,Z3113,Z612⟩,⟨Z949,(R u45 (R u43 Z2076 43) 45),Z3595,Z949⟩,⟨Z1158,(R u48 (R Z2458 u47 47) 48),Z3848,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1234 u96 96),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R u65 Z434 65),Z1440,(R (R Z2910 u119 119) u128 128),(R u65 Z434 65)⟩,⟨(R u79 Z656 79),Z1852,(R u63 Z3266 63),(R u79 Z656 79)⟩,⟨(R u82 Z1008 82),(R u43 Z2179 43),Z3724,(R u82 Z1008 82)⟩⟩,⟨⟨Z194,(R Z1285 u81 81),Z2681,Z3955⟩,⟨Z497,(R (R Z1497 u95 95) u125 125),Z2965,Z497⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z1943 98),Z3412,(R u111 (R u79 Z757 79) 111)⟩,⟨Z1063,(R (R Z2271 u107 107) u112 112),Z3774,Z1063⟩⟩,⟨⟨Z277,(R u82 Z1334 82),(R (R Z2750 u119 119) u125 125),Z4060⟩,⟨(R u79 Z550 79),(R Z1547 u96 96),Z3007,(R u79 Z550 79)⟩,⟨(R (R Z829 u96 96) u112 112),(R u48 (R u39 Z2020 39) 48),Z3551,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1114 82),Z2374,Z3826,(R u82 Z1114 82)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1390 u95 95) u123 123),Z2795,Z4160⟩,⟨Z616,(R u43 (R u39 Z1764 39) 43),(R (R Z3122 u123 123) u128 128),Z616⟩,⟨Z960,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3611,Z960⟩,⟨(R (R Z1179 u95 95) u119 119),Z2488,Z3860,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1256 u17 17),Z2647,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u65 Z443 65),Z1447,(R (R Z2934 u59 59) u61 61),(R u65 Z443 65)⟩,⟨Z695,(R u45 (R u39 Z1867 39) 45),Z3317,Z695⟩,⟨(R u82 Z1012 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3738,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),Z2693,Z3960⟩,⟨Z512,Z1509,Z2971,Z512⟩,⟨(R u111 (R u79 Z768 79) 111),(R u98 Z1950 98),Z3458,(R u111 (R u79 Z768 79) 111)⟩,⟨(R Z1070 u81 81),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3789,(R Z1070 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1353,Z2756,Z4064⟩,⟨Z571,(R u63 Z1568 63),(R Z3017 u114 114),Z571⟩,⟨(R u82 Z910 82),(R u48 Z2031 48),Z3575,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R (R Z2378 u109 109) u112 112),Z3830,(R u82 Z1121 82)⟩⟩,⟨⟨Z391,Z1397,(R Z2805 u114 114),Z4167⟩,⟨(R u45 Z625 45),Z1799,(R Z3200 u61 61),(R u45 Z625 45)⟩,⟨(R Z964 u81 81),(R u98 Z2145 98),Z3639,(R Z964 u81 81)⟩,⟨Z1186,Z2525,Z3868,Z1186⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
