import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (lf 123705863938193) (lf 1876173) (lf 1630362445917274154)) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 90067113590792198824411146) (lf 43435743043599) (lf 112434528969722038816768052)) (node (node (lf 29138736029715) (lf 131953073193006) (lf 29138736029715) (lf 29138736029715)) (lf 132503030800529) (lf 16443416787) (lf 3547567)) (node (node (lf 8043618172539944263818) (lf 15369715802) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 101717107875993) (lf 139103053766861) (lf 3522881))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 368681) (lf 7047028807) (lf 68726792233005)) (node (node (lf 113809185431687) (lf 119857371365406) (lf 113809185431687) (lf 113809185431687)) (lf 4094009387) (lf 62128917192777) (lf 991335)) (node (node (lf 47832447049751) (lf 136351656640566) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 14430126278) (lf 3277083)) (node (node (lf 121506572181645) (lf 1876070) (lf 121506572181645) (lf 121506572181645)) (lf 103916399583387) (lf 1843297) (lf 3539279))) (node (node (node (lf 900812294115631238) (lf 133050571571216) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628540203047) (lf 50033081278475) (lf 1925327)) (node (node (lf 44533509398541) (lf 13825064995) (lf 44533509398541) (lf 44533509398541)) (lf 15906218125) (lf 132505178546321) (lf 66527500640313)) (node (node (lf 17044376608787) (lf 14362001475) (lf 17044376608787) (lf 17044376608787)) (lf 12416622771) (lf 1558295504352788506) (lf 3326245)) (node (node (lf 10738720922) (lf 131957099724906) (lf 10738720922) (lf 10738720922)) (lf 8389107765) (lf 128658163130530) (lf 3490139))) (node (node (node (lf 13624270987) (lf 15369175064) (lf 13624270987) (lf 13624270987)) (lf 11879653543) (lf 6241755211) (lf 64329148424243)) (node (node (lf 5570207763) (lf 16241680498) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 133605361377491) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 131955220676686) (lf 120407194837147) (lf 120407194837147)) (lf 101167352135846) (lf 68725718605901) (lf 3326259)) (node (lf 53328528777241) (lf 1135011022027194524) (lf 13208337187768711561254) (lf 3342697)))) (node (node (node (node (lf 9518817198302440800262) (lf 3424633) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1008894837821472912) (lf 47834058006599) (lf 15906726059)) (node (node (lf 43433863553039) (lf 131951865233436) (lf 43433863553039) (lf 43433863553039)) (lf 96218878664843) (lf 1504245711217672206) (lf 136905641320629)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 1098999269653364884) (lf 3326221)) (node (node (lf 51129237069837) (lf 133055537627226) (lf 51129237069837) (lf 51129237069837)) (lf 136901614182553) (lf 123709890928797) (lf 3227973))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 1384611) (lf 7047159881) (lf 139104396091627)) (node (node (lf 96217938911371) (lf 10604036126) (lf 96217938911371) (lf 96217938911371)) (lf 3288702989) (lf 123709085573325) (lf 942167)) (node (node (lf 48929945346069) (lf 117660227125306) (lf 48929945346069) (lf 48929945346069)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 16108003440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103366643826842) (lf 1585320401323098144) (lf 3277139))) (node (node (node (lf 1812062219) (lf 86871619387416) (lf 1812062219) (lf 1812062219)) (lf 100617059377319) (lf 120410416455883) (lf 1974385)) (node (node (lf 114908697059465) (lf 14630469667) (lf 114908697059465) (lf 114908697059465)) (lf 1360113478899417126) (lf 8855378520966094717072) (lf 136905574121656)) (node (node (lf 50029725442067) (lf 15704342595) (lf 50029725442067) (lf 50029725442067)) (lf 12685090997) (lf 120410684874907) (lf 3326247)) (node (node (lf 1318945) (lf 133057014022256) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 893029) (lf 3375457))) (node (node (node (lf 7453250302387237781643) (lf 133051108442136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416589993) (lf 7315628109) (lf 134706483716307)) (node (node (lf 3422773267) (lf 16912769148) (lf 3422773267) (lf 3422773267)) (lf 3288719377) (lf 1089990970954121427) (lf 139104060407996)) (node (node (lf 120407060603019) (lf 119861129461846) (lf 120407060603019) (lf 120407060603019)) (lf 12282380454) (lf 68725987057741) (lf 3359035)) (node (lf 2214797329) (lf 175925887434784) (lf 62129454243881) (lf 3506539)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (lf 417827) (lf 56630151012359) (lf 1062978719843958954)) (node (node (lf 43432789794823) (lf 10603487262) (lf 43432789794823) (lf 43432789794823)) (lf 129205167055019) (lf 1712209) (lf 139104933028021)) (node (node (lf 954862087519248530) (lf 119858981978166) (lf 954862087519248530) (lf 954862087519248530)) (lf 92487031319405306755432466) (lf 5973401623) (lf 3522833)) (node (node (lf 85837127663781805736230924) (lf 15369764960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1531963) (lf 139103053717661) (lf 3162439))) (node (node (node (lf 891803995215036551) (lf 117657408552976) (lf 891803995215036551) (lf 891803995215036551)) (lf 1482921) (lf 13490512009) (lf 139104396091565)) (node (node (lf 113810124955783) (lf 136350046027806) (lf 113810124955783) (lf 113810124955783)) (lf 11879686315) (lf 132506252353743) (lf 712759)) (node (node (lf 84628054252200188107194376) (lf 15369453626) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3557187605) (lf 53332287234073) (lf 3473695)) (node (node (lf 17044242358287) (lf 16644874360) (lf 17044242358287) (lf 17044242358287)) (lf 1548349) (lf 15101296848) (lf 3424599))) (node (node (node (lf 5033385995) (lf 100065759117336) (lf 5033385995) (lf 5033385995)) (lf 819750800968704162) (lf 120410416439435) (lf 1657386792259289136)) (node (node (lf 7674566190327676371080) (lf 1335397) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702699) (lf 63228026216531) (lf 2072701)) (node (node (lf 32437673615371) (lf 16912449603) (lf 32437673615371) (lf 32437673615371)) (lf 1499191) (lf 120960977551514) (lf 3408175)) (node (node (lf 53328528793629) (lf 138554706460786) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021037) (lf 1941733) (lf 3490145))) (node (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 13758980237) (lf 134156727894194)) (node (node (lf 10403094675) (lf 113261375242286) (lf 10403094675) (lf 10403094675)) (lf 7583703085) (lf 5973385299) (lf 3195139)) (node (node (lf 102815008776331) (lf 14362132566) (lf 102815008776331) (lf 102815008776331)) (lf 3825639449) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 88521357631641) (lf 614467) (lf 136905372803241) (lf 3342701)))) (node (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (lf 1466531) (lf 118211393151111) (lf 68726792478797)) (node (node (lf 96216999387275) (lf 102265185058846) (lf 96216999387275) (lf 96216999387275)) (lf 8633913990596238000266) (lf 62128917192783) (lf 9150688575524852891828)) (node (node (lf 47830836387863) (lf 12214648886) (lf 47830836387863) (lf 47830836387863)) (lf 102816485367955) (lf 14430126278) (lf 3211543)) (node (node (lf 121506572230805) (lf 133055940280416) (lf 121506572230805) (lf 121506572230805)) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3359055))) (node (node (node (lf 110510650499207) (lf 15369109520) (lf 110510650499207) (lf 110510650499207)) (lf 1876149) (lf 1044949476249747592) (lf 9298240007367613317292)) (node (node (lf 7600842263877932630150) (lf 12215148598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685025453) (lf 123709085556881) (lf 8121131065)) (node (node (lf 101165338624136) (lf 133053390143546) (lf 101165338624136) (lf 101165338624136)) (lf 7852204085) (lf 51133398212635) (lf 3195173)) (node (node (lf 1288046537603203086) (lf 16107044966) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 8389107771) (lf 123709823778976) (lf 3277145))) (node (node (node (lf 11476770955) (lf 117657945423896) (lf 11476770955) (lf 11476770955)) (lf 3825541159) (lf 1053955576194228362) (lf 1085497268139327664)) (node (node (lf 7674638256168252833928) (lf 15704809578) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 120410953392339) (lf 1711436585126035516)) (node (node (lf 85232590957988797898440714) (lf 13825253454) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 3691405351) (lf 53332555817037) (lf 3162419)) (node (lf 2214846481) (lf 851282596235411612) (lf 7047274535) (lf 3359079))) (node (node (node (lf 112710479093899) (lf 10469531676) (lf 112710479093899) (lf 112710479093899)) (lf 58827831877675) (lf 14832738445) (lf 68727597867123)) (node (node (lf 14161240211) (lf 11677769774) (lf 14161240211) (lf 14161240211)) (lf 97318524526737) (lf 5973385237) (lf 3326211)) (node (node (lf 120409073868939) (lf 136353804124246) (lf 120409073868939) (lf 120409073868939)) (lf 8120639513) (lf 139103322218715) (lf 3375425)) (node (lf 123705863954585) (lf 1679561) (lf 59930564976683) (lf 3457393))))) (node (node (node (node (node (lf 286727) (lf 3309941) (lf 286727) (lf 286727)) (lf 123705863905425) (lf 1876181) (lf 1630361895557480490)) (node (node (lf 43431850270727) (lf 15369207836) (lf 43431850270727) (lf 43431850270727)) (lf 90068884478223274941366282) (lf 1504246261309063238) (lf 112434676543674628493180980)) (node (node (lf 29139004497941) (lf 133052584837166) (lf 29139004497941) (lf 29139004497941)) (lf 1080961229026328744) (lf 14295916693) (lf 3383707)) (node (node (lf 8043618171440365453450) (lf 14630568026) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 136901614297257) (lf 121510733389981) (lf 3547567))) (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (lf 434217) (lf 4899528713) (lf 110016382146554406048989228)) (node (node (lf 96217938927759) (lf 123155906297886) (lf 96217938927759) (lf 96217938927759)) (lf 3020251149) (lf 62128917192721) (lf 991319)) (node (node (lf 84023517546404981246148614) (lf 138550679928886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213598867) (lf 53332287348821) (lf 3375389)) (node (node (lf 6936696433977169445004) (lf 15704342629) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 102816351084699) (lf 53332555800657) (lf 3211601))) (node (node (node (lf 900812294652502150) (lf 136349106503696) (lf 900812294652502150) (lf 900812294652502150)) (lf 56628003266567) (lf 99739700883462732043010058) (lf 1925295)) (node (node (lf 82209907429036952849072140) (lf 13825761358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8707709976289488486540) (lf 132506252353681) (lf 13872496542763149099064)) (node (node (lf 17044376608779) (lf 14630469699) (lf 17044376608779) (lf 17044376608779)) (lf 12685058227) (lf 121510733439179) (lf 3162407)) (node (node (lf 87971601793166) (lf 133056611369066) (lf 87971601793166) (lf 87971601793166)) (lf 4094009373) (lf 133056209641634) (lf 3539291))) (node (node (node (lf 11476885643) (lf 10201382936) (lf 11476885643) (lf 11476885643)) (lf 12416524455) (lf 6241787981) (lf 7718330451)) (node (node (lf 1812127763) (lf 16643981347) (lf 1812127763) (lf 1812127763)) (lf 3288719405) (lf 120410953375891) (lf 139104597410012)) (node (node (lf 102814874558611) (lf 133054732320846) (lf 102814874558611) (lf 102814874558611)) (lf 12349530290) (lf 68725718605853) (lf 3473717)) (node (lf 2214830097) (lf 4094107697) (lf 1908841) (lf 3359083)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (lf 1008894837687255184) (lf 56630151028807) (lf 130307900334251)) (node (node (lf 25840603750411) (lf 133051376877596) (lf 25840603750411) (lf 25840603750411)) (lf 102815948431499) (lf 13893198023) (lf 139104664576213)) (node (node (lf 99516339658901) (lf 12214362166) (lf 99516339658901) (lf 99516339658901)) (lf 63225878454323) (lf 1761367) (lf 3162383)) (node (node (lf 51131384569883) (lf 136354072559706) (lf 51131384569883) (lf 51131384569883)) (lf 833265998702641304) (lf 139103322218701) (lf 3260741))) (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 99135754527527676485877768) (lf 139104127639757)) (node (node (lf 113810124955787) (lf 128653464518686) (lf 113810124955787) (lf 113810124955787)) (lf 7315267629) (lf 114912858316945) (lf 942135)) (node (node (lf 48929945346057) (lf 119859250413626) (lf 48929945346057) (lf 48929945346057)) (lf 1482805) (lf 48934106505241) (lf 3359007)) (node (node (lf 8117414155484147122316) (lf 16241279077) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103366643761306) (lf 1585320401323032608) (lf 3293523))) (node (node (node (lf 2885804043) (lf 10200834072) (lf 2885804043) (lf 2885804043)) (lf 96218610196615) (lf 129207314784459) (lf 1657386792527921232)) (node (node (lf 97316510998665) (lf 14631067738) (lf 97316510998665) (lf 97316510998665)) (lf 1360113478899417102) (lf 1728595) (lf 16712106168)) (node (node (lf 50031738724379) (lf 16107044931) (lf 50031738724379) (lf 50031738724379)) (lf 12416622741) (lf 120960977617098) (lf 3244331)) (node (node (lf 18144022470681) (lf 136355548954736) (lf 18144022470681) (lf 18144022470681)) (lf 103916399665309) (lf 958565) (lf 3408225))) (node (node (node (lf 42333143965709) (lf 136349643374616) (lf 42333143965709) (lf 42333143965709)) (lf 11879653513) (lf 14027432139) (lf 134706483585203)) (node (node (lf 5570256915) (lf 100067235512366) (lf 5570256915) (lf 5570256915)) (lf 7583703087) (lf 981902380739747986) (lf 1139544861982818492)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 53332555702301) (lf 3391803)) (node (lf 53328528744465) (lf 175925887369248) (lf 66528037642313) (lf 3539307)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (lf 811043) (lf 98531217821732469624815622) (lf 1941613)) (node (node (lf 43433863667727) (lf 10940039198) (lf 43433863667727) (lf 43433863667727)) (lf 129204361715851) (lf 53331750412365) (lf 136905641074869)) (node (node (lf 17044108140563) (lf 123157516910646) (lf 17044108140563) (lf 17044108140563)) (lf 102816619602099) (lf 5839151127) (lf 3424531)) (node (node (lf 88521223397525) (lf 15033221216) (lf 88521223397525) (lf 88521223397525)) (lf 33539064422427) (lf 139103053652125) (lf 3408201))) (node (node (node (lf 1122313) (lf 119856431841296) (lf 1122313) (lf 1122313)) (lf 1876137) (lf 15638077641) (lf 132507057627309)) (node (node (lf 113811198697607) (lf 138549069316126) (lf 113811198697607) (lf 113811198697607)) (lf 12684992683) (lf 123709085573265) (lf 2039929)) (node (node (lf 828750302635262088) (lf 12483084346) (lf 828750302635262088) (lf 828750302635262088)) (lf 7852171315) (lf 66526963769369) (lf 3490079)) (node (node (lf 1288047087694594070) (lf 16912449637) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 4094124085) (lf 15101296800) (lf 3539287))) (node (node (node (lf 5033517067) (lf 102264782405656) (lf 5033517067) (lf 5033517067)) (lf 783718705347707014) (lf 129207314768011) (lf 16175177961)) (node (node (lf 7674638247921714299016) (lf 835619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 50033618214931) (lf 1711436585663037532)) (node (node (lf 50029859659787) (lf 117661569302606) (lf 50029859659787) (lf 50029859659787)) (lf 3825655859) (lf 120410617757850) (lf 3457327)) (node (node (lf 18144022437905) (lf 138555109113976) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021021) (lf 2007269) (lf 3514795))) (node (node (node (lf 95117487743115) (lf 95667980976156) (lf 95117487743115) (lf 95117487743115)) (lf 1400875) (lf 14832771277) (lf 134156727763122)) (node (node (lf 12013707411) (lf 117659421818926) (lf 12013707411) (lf 12013707411)) (lf 3288670225) (lf 7852433491) (lf 3227907)) (node (node (lf 120407194820747) (lf 128657222615126) (lf 120407194820747) (lf 120407194820747)) (lf 8120639541) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 88521357631633) (lf 680003) (lf 136904835670185) (lf 3285391)))) (node (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (lf 1859747) (lf 113263121064070) (lf 68726792478765)) (node (node (lf 113809185431691) (lf 10603749406) (lf 113809185431691) (lf 113809185431691)) (lf 8633913991695749628042) (lf 53331750412305) (lf 9298262528114529304756)) (node (node (lf 47832447000599) (lf 128655075131446) (lf 47832447000599) (lf 47832447000599)) (lf 133603213615283) (lf 14430126278) (lf 3277079)) (node (node (lf 121508719730843) (lf 136354475212896) (lf 121508719730843) (lf 121508719730843)) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3408207))) (node (node (node (lf 110511187370119) (lf 9664512016) (lf 110511187370119) (lf 110511187370119)) (lf 1026919682631073954) (lf 1663051) (lf 1974507)) (node (node (lf 7600842271574514024582) (lf 12482723875) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906250925) (lf 132505178579089) (lf 8121032793)) (node (node (lf 101165808427144) (lf 136351925076026) (lf 101165808427144) (lf 101165808427144)) (lf 4094074901) (lf 1558296054712647754) (lf 3227941)) (node (node (lf 88521357615247) (lf 16241279078) (lf 88521357615247) (lf 88521357615247)) (lf 33539064504349) (lf 1859683) (lf 3359067))) (node (node (node (lf 13624254603) (lf 119856968712216) (lf 13624254603) (lf 13624254603)) (lf 7046766631) (lf 1053962173263995018) (lf 1990771)) (node (node (lf 1204243) (lf 16107044899) (lf 1204243) (lf 1204243)) (lf 11745452175) (lf 133605092925651) (lf 139104664527069)) (node (node (lf 87421711769747) (lf 15369617486) (lf 87421711769747) (lf 87421711769747)) (lf 3691307031) (lf 68725987057755) (lf 3195187)) (node (lf 53328528793617) (lf 1135011022429913260) (lf 6913024071) (lf 3178857))) (node (node (node (lf 95118293082253) (lf 113260167282716) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488267) (lf 8707854109071898132620) (lf 68727329415221)) (node (node (lf 14161436819) (lf 15369355310) (lf 14161436819) (lf 14161436819)) (lf 132503030849709) (lf 7852499029) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 138552827412566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 94300641405253634983526424) (lf 123709890977949) (lf 3408193)) (node (lf 123705863954577) (lf 1745097) (lf 58830516477995) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3342709) (lf 548871) (lf 548871)) (lf 725166411895472272) (lf 125358554317000) (lf 15906726115)) (node (node (lf 25840603766799) (lf 10469818396) (lf 25840603766799) (lf 25840603766799)) (lf 90068884532266470469812234) (lf 1504246261309063182) (lf 139104933028083)) (node (node (lf 10182981059645284720658) (lf 136351119769646) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1080961229026328720) (lf 16443482325) (lf 3178761)) (node (node (lf 8043618172539877081226) (lf 128657491050586) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136901614297241) (lf 139103053766813) (lf 3178821))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (lf 434221) (lf 5973352521) (lf 110016824868412175078228012)) (node (node (lf 113810124972175) (lf 10604027934) (lf 113810124972175) (lf 113810124972175)) (lf 7315234859) (lf 101553310987325458780586000) (lf 991287)) (node (node (lf 1253401) (lf 12482797626) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 53332287348809) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 15705350250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 846779546229620890) (lf 53332287299617) (lf 3342673))) (node (node (node (lf 1138699) (lf 138548129792016) (lf 1138699) (lf 1138699)) (lf 88858040197222780681601030) (lf 99740291179273090748661770) (lf 1695919)) (node (node (lf 82209907429036952849072136) (lf 14362001443) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433647) (lf 8855446076609906966728) (lf 136905641238713)) (node (node (lf 32437673631771) (lf 15033172035) (lf 32437673631771) (lf 32437673631771)) (lf 12148170901) (lf 121510733439131) (lf 3211559)) (node (node (lf 10738720910) (lf 136355146301546) (lf 10738720910) (lf 10738720910)) (lf 8389107757) (lf 827491) (lf 3244381))) (node (node (node (lf 13624369291) (lf 128653061865496) (lf 13624369291) (lf 13624369291)) (lf 11342766217) (lf 7315529805) (lf 7718330419)) (node (node (lf 3422740499) (lf 16644333688) (lf 3422740499) (lf 3422740499)) (lf 3288719401) (lf 133605092909203) (lf 139104597409980)) (node (node (lf 120407060603027) (lf 136353267253326) (lf 120407060603027) (lf 120407060603027)) (lf 101167352135846) (lf 68725987057749) (lf 3359031)) (node (lf 53328528777233) (lf 4094042145) (lf 66528037642343) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 319523) (lf 56630687948871) (lf 130307900137643)) (node (node (lf 43432789794827) (lf 136349911810076) (lf 43432789794827) (lf 43432789794827)) (lf 129205167038635) (lf 13893165199) (lf 139104664576181)) (node (node (lf 117108525703317) (lf 113261912113206) (lf 117108525703317) (lf 117108525703317)) (lf 63225878437907) (lf 5973401683) (lf 3457297)) (node (node (lf 85837127663781805736280084) (lf 138553095848026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116994424628740264) (lf 123709890863261) (lf 3293509))) (node (node (node (lf 13355835527) (lf 9664225296) (lf 13355835527) (lf 13355835527)) (lf 1482915) (lf 14027399367) (lf 139104127639725)) (node (node (lf 113811198697611) (lf 131951999451166) (lf 113811198697611) (lf 113811198697611)) (lf 7315365933) (lf 123709085573321) (lf 843863)) (node (node (lf 48932092846103) (lf 123157785346106) (lf 48932092846103) (lf 48932092846103)) (lf 3825639475) (lf 53332287332377) (lf 3408159)) (node (node (lf 8117414157133615890572) (lf 16242221170) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 846779546229620890) (lf 1585320401054597152) (lf 3342675))) (node (node (node (lf 5033287691) (lf 10939990040) (lf 5033287691) (lf 5033287691)) (lf 100616656707719) (lf 120410282221707) (lf 1657386792527921200)) (node (node (lf 114910844559497) (lf 15033172003) (lf 114910844559497) (lf 114910844559497)) (lf 1360113478899384334) (lf 63228026200147) (lf 136905574121656)) (node (node (lf 32437673615379) (lf 16241279043) (lf 32437673615379) (lf 32437673615379)) (lf 16443187381) (lf 990912328639266970) (lf 3309867)) (node (node (lf 18144022470673) (lf 138554572243056) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021045) (lf 1876195) (lf 3440993))) (node (node (node (lf 9887797121270329483274) (lf 138548666662936) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12416524425) (lf 14832738507) (lf 133605898215603)) (node (node (lf 5570453523) (lf 102266258800686) (lf 5570453523) (lf 5570453523)) (lf 62125695688721) (lf 1089988771796639890) (lf 3162371)) (node (node (lf 102815008776339) (lf 14362124374) (lf 102815008776339) (lf 102815008776339)) (lf 3825655833) (lf 68725987057693) (lf 3473723)) (node (lf 6509830169) (lf 175925618933792) (lf 108807751456828358694338600) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 118211393167559) (lf 68727060930667)) (node (node (lf 81605370723237347941498886) (lf 95668115193886) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 129205167022219) (lf 62127843434573) (lf 139104664330421)) (node (node (lf 17044108140551) (lf 12214640694) (lf 17044108140551) (lf 17044108140551)) (lf 100617462112403) (lf 5839052823) (lf 3277077)) (node (node (lf 121506840682651) (lf 128657893703776) (lf 121506840682651) (lf 121506840682651)) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3162443))) (node (node (node (lf 9740205152083120300038) (lf 123154966773776) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1482925) (lf 14027399305) (lf 139104127393965)) (node (node (lf 113811198828687) (lf 11678277678) (lf 113811198828687) (lf 113811198828687)) (lf 11611234445) (lf 132505178595473) (lf 8121131113)) (node (node (lf 87971199090824) (lf 128655343566906) (lf 87971199090824) (lf 87971199090824)) (lf 4094107701) (lf 103972048106303450790821912) (lf 3522847)) (node (node (lf 1288047087694594062) (lf 16913309820) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 4094124077) (lf 123709823778976) (lf 3178841))) (node (node (node (lf 9597722763) (lf 10201096216) (lf 9597722763) (lf 9597722763)) (lf 1384489) (lf 1053962173398221003) (lf 16175145169)) (node (node (lf 7674638256168252850316) (lf 1335398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702671) (lf 63228026183699) (lf 1711436585663037500)) (node (node (lf 50031738740763) (lf 119860592590926) (lf 50031738740763) (lf 50031738740763)) (lf 3825655847) (lf 1810525) (lf 3506479)) (node (lf 2214846489) (lf 139100905971869) (lf 7047274595) (lf 3539297))) (node (node (node (lf 112709673787531) (lf 100066027552796) (lf 112709673787531) (lf 112709673787531)) (lf 32438747504683) (lf 15906513101) (lf 133605831098546)) (node (node (lf 14161191059) (lf 119858445107246) (lf 14161191059) (lf 14161191059)) (lf 7583703081) (lf 6241853525) (lf 3260675)) (node (node (lf 120409073901723) (lf 131955757547606) (lf 120409073901723) (lf 120409073901723)) (lf 3825541145) (lf 123709890978005) (lf 3326269)) (node (lf 123705863954589) (lf 811075) (lf 1080992018976014504) (lf 3375473)))) (node (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (lf 368675) (lf 117661167575174) (lf 68727060930637)) (node (node (lf 87420906365063) (lf 113260301500446) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 62127843434513) (lf 9298276040562678857908)) (node (node (lf 47830836371475) (lf 131953610063926) (lf 47830836371475) (lf 47830836371475)) (lf 102816619585683) (lf 1761490) (lf 3522841)) (node (node (lf 121506840682645) (lf 138553498501216) (lf 121506840682645) (lf 121506840682645)) (lf 103916399648939) (lf 9298154428528259072156) (lf 3457359))) (node (node (node (lf 92919001391241) (lf 128652524994576) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 50033081294923) (lf 1974479)) (node (node (lf 1187857) (lf 12483584058) (lf 1187857) (lf 1187857)) (lf 12684992653) (lf 132506252353737) (lf 8121032761)) (node (node (lf 828750302635262088) (lf 138550948364346) (lf 828750302635262088) (lf 828750302635262088)) (lf 7852236853) (lf 1558296054712647706) (lf 3260709)) (node (node (lf 87971601793166) (lf 16643981414) (lf 87971601793166) (lf 87971601793166)) (lf 68723570860061) (lf 63229100089443) (lf 3391835))) (node (node (node (lf 10403045515) (lf 123155503644696) (lf 10403045515) (lf 10403045515)) (lf 3825606697) (lf 1679437) (lf 7852679251)) (node (node (lf 1543675923) (lf 16107462768) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 118211795902611) (lf 139104664527037)) (node (node (lf 87421711769739) (lf 13825261646) (lf 87421711769739) (lf 87421711769739)) (lf 11437233557518980268054) (lf 53332555816989) (lf 3277107)) (node (lf 6509830175) (lf 1135011022429913244) (lf 6913024039) (lf 3211625))) (node (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 58827831894059) (lf 1695823) (lf 68727597867093)) (node (node (lf 945853788618653843) (lf 11677777966) (lf 945853788618653843) (lf 945853788618653843)) (lf 97318524493969) (lf 7852433429) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 123159932829786) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 101717107974297) (lf 139103053766869) (lf 3473729)) (node (lf 88521223381137) (lf 1876169) (lf 1630362445917470794) (lf 3506545))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (lf 1008894837821505688) (lf 1630279) (lf 15906726091)) (node (node (lf 43432789811215) (lf 128653330300956) (lf 43432789811215) (lf 43432789811215)) (lf 102816082665643) (lf 1504246261309030414) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 138550143057966) (lf 86321931657363) (lf 86321931657363)) (lf 1080961229026295952) (lf 14832803989) (lf 3195149)) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 139103322218709) (lf 3195205))) (node (node (node (lf 11208302727) (lf 95667175669776) (lf 11208302727) (lf 11208302727)) (lf 10773348927599370633250) (lf 7047094345) (lf 110016824881924623227781164)) (node (node (lf 113811198713999) (lf 15369224222) (lf 113811198713999) (lf 113811198713999)) (lf 4094042157) (lf 101553901283135817486237712) (lf 942183)) (node (node (lf 31337759301653) (lf 113262180548666) (lf 31337759301653) (lf 31337759301653)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3490077)) (node (node (lf 8117414157133615939732) (lf 16107044965) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643826858) (lf 1585320401323098192) (lf 3162451))) (node (node (node (lf 1006739467) (lf 85772107743256) (lf 1006739467) (lf 1006739467)) (lf 88859811120682653817520134) (lf 99740291233316286277107722) (lf 131957100495022)) (node (node (lf 114908697059469) (lf 14362632278) (lf 114908697059469) (lf 114908697059469)) (lf 26941189349391) (lf 8265082710607389065360) (lf 16712106216)) (node (node (lf 50029859676187) (lf 835651) (lf 50029859676187) (lf 50029859676187)) (lf 16443154611) (lf 121510733373595) (lf 3309863)) (node (node (lf 10671571086) (lf 138554169589866) (lf 10671571086) (lf 10671571086)) (lf 8389107741) (lf 860261) (lf 3318163))) (node (node (node (lf 13624500363) (lf 131951596797976) (lf 13624500363) (lf 13624500363)) (lf 15637749927) (lf 5436448781) (lf 7718199347)) (node (node (lf 5570224147) (lf 16912449571) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 133605361344659) (lf 139104597278908)) (node (node (lf 102814874558603) (lf 138552290541646) (lf 102814874558603) (lf 102814874558603)) (lf 12349530278) (lf 53332555767837) (lf 3211577)) (node (lf 6509830173) (lf 175925887434800) (lf 62129454243913) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 352291) (lf 47834057990151) (lf 15772442795)) (node (node (lf 25840603750407) (lf 138548935098396) (lf 25840603750407) (lf 25840603750407)) (lf 102816082649227) (lf 936862535504150670) (lf 139104933028053)) (node (node (lf 954862087250813074) (lf 117659958689846) (lf 954862087250813074) (lf 954862087250813074)) (lf 92487031301390908245950482) (lf 5973401671) (lf 3490065)) (node (node (lf 85837127663781805736280076) (lf 15033213024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1116994424494424216) (lf 139103322218653) (lf 3342661))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (lf 1417385) (lf 15638012103) (lf 139104396091597)) (node (node (lf 96217938911367) (lf 133051511095326) (lf 96217938911367) (lf 96217938911367)) (lf 7315234829) (lf 114912858284177) (lf 843831)) (node (node (lf 48932092846101) (lf 12483076154) (lf 48932092846101) (lf 48932092846101)) (lf 4094074931) (lf 66526963769417) (lf 3440927)) (node (node (lf 1302559) (lf 16643981413) (lf 1302559) (lf 1302559)) (lf 102816283967642) (lf 123709890896033) (lf 3359063))) (node (node (node (lf 2885902347) (lf 95667712540696) (lf 2885902347) (lf 2885902347)) (lf 100617059360903) (lf 129207314800843) (lf 1657386792527724592)) (node (node (lf 6493974569610265067656) (lf 15033720928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360112928808026126) (lf 50033483997203) (lf 16712007864)) (node (node (lf 50029859659795) (lf 16643981379) (lf 50029859659795) (lf 50029859659795)) (lf 16443220149) (lf 120960977617050) (lf 3359023)) (node (node (lf 2214846493) (lf 136355683172466) (lf 2214846493) (lf 2214846493)) (lf 103916399599773) (lf 1908965) (lf 3473761))) (node (node (node (lf 9887797121271134789642) (lf 86871887822876) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15637881001) (lf 15906480331) (lf 134156727894226)) (node (node (lf 82814444134824463330082835) (lf 11677491246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288702993) (lf 1089990970819895442) (lf 3187075)) (node (node (lf 120407194820755) (lf 15369683030) (lf 120407194820755) (lf 120407194820755)) (lf 8120639543) (lf 68725718556701) (lf 3506491)) (node (lf 6509830161) (lf 581699) (lf 136905372803273) (lf 3309933)))) (node (node (node (node (lf 89070240874630) (lf 3473789) (lf 89070240874630) (lf 89070240874630)) (lf 1400995) (lf 118210990497927) (lf 62129722712141)) (node (node (lf 87420906365067) (lf 100066161770526) (lf 87420906365067) (lf 87420906365067)) (lf 8633859947400709554314) (lf 53331750412361) (lf 9298276040563618513076)) (node (node (lf 30238650343447) (lf 15369420854) (lf 30238650343447) (lf 30238650343447)) (lf 133602945179827) (lf 12617969311018801217558) (lf 3162391)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 9664503824) (lf 84122371432583) (lf 84122371432583)) (lf 1876141) (lf 15638012041) (lf 8855504637150434525356)) (node (node (lf 7600770206283894702214) (lf 12214255651) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906218155) (lf 132506252353741) (lf 8121131097)) (node (node (lf 101165808427156) (lf 131953878499386) (lf 101165808427156) (lf 101165808427156)) (lf 3825639445) (lf 1794139) (lf 3178789)) (node (node (lf 1288047087694561294) (lf 15704342630) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 4094124061) (lf 15101198496) (lf 3211609))) (node (node (node (lf 10403029131) (lf 113259898847256) (lf 10403029131) (lf 10403029131)) (lf 3288670247) (lf 981897982156300426) (lf 132507057856721)) (node (node (lf 7674638256168252850312) (lf 15704342563) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 96218744414351) (lf 102158438002440724053245970) (lf 1711436585662906428)) (node (node (lf 85231410240267290920763402) (lf 123159127523406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 3825655831) (lf 53332555817045) (lf 3522863)) (node (lf 53328528793625) (lf 139100905906333) (lf 7047274567) (lf 3309923))) (node (node (node (lf 95118293049483) (lf 102265050841116) (lf 95118293049483) (lf 95118293049483)) (lf 58827026571307) (lf 15906611405) (lf 2007157)) (node (node (lf 12013756563) (lf 123156980039726) (lf 12013756563) (lf 12013756563)) (lf 7583703057) (lf 7852466261) (lf 3293443)) (node (node (lf 120409073868947) (lf 133055269191766) (lf 120409073868947) (lf 120409073868947)) (lf 8120639529) (lf 123709890977997) (lf 3350935)) (node (lf 88521357598865) (lf 11953940565911115726914) (lf 1925227) (lf 3408241)))) (node (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 434211) (lf 1646665) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 117658348077086) (lf 96216999387271) (lf 96216999387271)) (lf 3288703019) (lf 62128917192781) (lf 991347)) (node (node (lf 47830836371463) (lf 133053121708086) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 1761478) (lf 3244315)) (node (node (lf 121508719763613) (lf 835685) (lf 121508719763613) (lf 121508719763613)) (lf 103916399648923) (lf 9298167940976408625308) (lf 3490127))) (node (node (node (lf 110511187435657) (lf 131951059927056) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 58829979639883) (lf 1974447)) (node (node (lf 44531361898509) (lf 1335363) (lf 44531361898509) (lf 44531361898509)) (lf 15906349229) (lf 123709085524113) (lf 8120901689)) (node (node (lf 1269787) (lf 13825065027) (lf 1269787) (lf 1269787)) (lf 93091568025198314593337364) (lf 1558296054712582170) (lf 3309861)) (node (node (lf 87971601793166) (lf 16912449638) (lf 87971601793166) (lf 87971601793166)) (lf 4094074909) (lf 106994141352965631956762658) (lf 3473755))) (node (node (node (lf 11476787339) (lf 10201374744) (lf 11476787339) (lf 11476787339)) (lf 7046897705) (lf 5436448843) (lf 7852679219)) (node (node (lf 3422724115) (lf 16241279011) (lf 3422724115) (lf 3422724115)) (lf 792729753094504590) (lf 133605361361107) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 128656685744206) (lf 102815008792731) (lf 102815008792731)) (lf 101717107957927) (lf 68725718605909) (lf 3309875)) (node (lf 2214830105) (lf 1135011022429847708) (lf 6912794663) (lf 3309929))) (node (node (node (lf 918820095555379338) (lf 119857237147676) (lf 918820095555379338) (lf 918820095555379338)) (lf 58827026554891) (lf 44535523139599) (lf 68727597867061)) (node (node (lf 15944596496403) (lf 128654538260526) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 14832804051) (lf 3514795)) (node (node (lf 8043618172539944263826) (lf 14630559834) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 136901614297269) (lf 121510733455517) (lf 3506497)) (node (lf 123705863938201) (lf 1745101) (lf 1630362445917470762) (lf 3539313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209a4eac4e10a31 0x120a4ebc2f705d6 0x266c4b289d98932 0x1a844dc49db9396) (w 0x25e24efc9cb13bb 0x275c32849e18d5a 0x2796357892093c7 0x1caa3ecc81d0fb1)) (q (w 0x27a63bc89e7903a 0x14cc43149eb8366 0x27be40e877893db 0x6ca4f8c9e907d5) (w 0x24ec0ee89f382aa 0x218a4fac98b1162 0x1a844cd49f78d42 0x1c043c049f99326))) (q (q (w 0x264a4fec3ed13f7 0x1dfa4f6c9bd13da 0x27fe39983ed0dfe 0x2022500c13f0751) (w 0x55449648099016 0x281640e874e9407 0x24ca503c1dd0b59 0x1f22504c98302aa)) (q (w 0x1a844f24a0b93ce 0x283635089ca93cb 0x27944de86a51231 0x1da640e876893cb) (w 0x283e4dc84a31075 0x89c3c687c70e7d 0xd8a509c3f71423 0x1a844c94a1584c6)))) (q (q (q (w 0x28664f7874e942f 0x26da50dc36b06c5 0x20743fa4a1d8d42 0x12ac2578404943f) (w 0x1cd638087349443 0x1cec511c8070fd9 0x1e22512c2270c4a 0x18961fb86251446)) (q (w 0x1fd2387c7d30e1d 0xbac1f64a23940a 0x261c2ae8888944f 0x1d4c3fd87309453) (w 0x24cc350893a9457 0x28be35189ca945b 0x24ca518c23d06d1 0x1a8c4b84a338d5a))) (q (q (w 0x27844de4a358d42 0x5540da49e1946a 0x248251cc1dd146f 0x243a51dc6a30d62) (w 0x28ee51d89790d4a 0xb2a4f1c5e513c5 0x225444c8a3d84fa 0x7740ec8834947f)) (q (w 0x16b436086509483 0x1de43e487f507da 0x86419180168d83 0x29160fd81c49487) (w 0x1d62523c6a11305 0xc3c39b8759901a 0xee41f34a49844e 0x29361a6869c9497))))) (q (q (q (q (w 0x147a527c0270085 0xbc1294a51885a 0x295651581b494a7 0x6d4500c3b11401) (w 0x1bf43bc873107d2 0x295e3a787530e06 0x1b9252cc3410649 0x1de252dc2b3056e)) (q (w 0xfa41ca8a5d8ed2 0xb3252fc1dd0772 0x6dc39886fd0ea6 0x1f14403878894c3) (w 0x19ca2b8c57107ee 0x27a40db4a638d0a 0x20543e54a6587d6 0x12c42db4a679026))) (q (q (w 0x29ae0e0889494d3 0x2042536c8c7002d 0x1ac44bd4a6f8e06 0x1f4c3e84a719246) (w 0x16ac53ac77f14e7 0x1e7253cc3eb14ef 0x1d3c166479d8ff6 0xfac3a7c7790e06)) (q (w 0x1c0c3cc848694f7 0x16da53fc7c914fb 0x1f4c3cf4a81897a 0x121c541c7550f3f) (w 0x282c2d54a85859a 0x204c40a877a950f 0x1bfc3bf83ea9513 0x5a400b4a8b8fa2)))) (q (q (q (w 0x20743dd4a8d82ca 0x1dba548c7c9151f 0x20543b54a938dfe 0x1f0254bc72d152b) (w 0x2a344954a939526 0x232c00b4a99917a 0x5ac0b181671197 0x2a3c4084a999532)) (q (w 0x25a435889109537 0x2a7e4748016953b 0x5a467c8cf002d 0x1fcc39e48bd917a) (w 0x41608282270e2a 0x162c2c384ad0809 0x101238ac5b30b6e 0x1542550c58b0b0e))) (q (q (w 0x16ca551c5810892 0x1bf43a94aa58af2 0x174c1ec86e48ea7 0x2a9e11b82390ba2) (w 0x5fe0c0801102fd 0x1d920c0c4a90809 0xc241cb4765903a 0x17442e986e29553)) (q (w 0x1ec640587b09557 0x1caa3d7c81d0f5d 0x1c043ff472b943e 0x5a3c0c7810ca2) (w 0x1c043ab4aad9172 0x2abe2c084048eaf 0x204a3d7c7af0f91 0x1bfc3994813902a)))))) (q (q (q (q (q (w 0x1d9c40787388dff 0xe141b14733844e 0x2ace05581c29563 0x231c11d4ab582e2) (w 0x1e141fb48c792de 0x17442e986e4956f 0x26d4474823a9573 0x227c35188b091d3)) (q (w 0x89c37d87409577 0xfdc19b8a108df7 0x284605481c28e83 0x1b2a55ec16d0381) (w 0x174c3384abf8d0a 0xea403183a69583 0x2b1602f83ae9587 0x5a563ca050f91))) (q (q (w 0x22e648488b9157a 0x1472564c175038d 0x8641b44acb89c6 0x2a40e34acd842a) (w 0x71a568c171159f 0x1a944cd4ad3816a 0x1a143384ad59226 0x29be537879895af)) (q (w 0x1e6256cc16f0381 0x2b763e48adb903a 0x16c256fc8150f79 0x17bc5508405096e) (w 0x2b8636586cf0d1e 0x1cc2571c6850d8d 0x2b9e2438ae58f3a 0x11442a54ae9836e)))) (q (q (q (w 0xee41db888e95d7 0x24cc1db888495db 0x222c1db893895df 0x21cc1e3890695e3) (w 0x2bd64ff81b695e7 0x1cce4d7873306f5 0x5a57bc8b5002d 0x6640884acd959a)) (q (w 0x5a078c0f10a0e 0xd1408848c39186 0x17342e9866e868b 0x2bee26e851c95f3) (w 0x25da57ec21504a5 0x221257fc6ad0d4e 0x2c0649988a9028a 0x2c0e2e785d30d91))) (q (q (w 0x1fe2582c31d06c5 0x2c263288b078dfa 0x22044ce856312f9 0x207640e87e29617) (w 0x2c361de827d0731 0xfb2587c2e907d9 0x17c0674b118e9e 0x287c3f1405980b2)) (q (w 0x7023f1c5ff0c9a 0x11b422c4b1383e2 0x94258ac54f0aa6 0x2a241f4425184c6) (w 0x2c661378438962f 0x2c6e1a083490751 0xfa458eca5d072d 0x2c8640686ec963f))))) (q (q (q (q (w 0x2c8e11380090e6e 0xb3a592c27704fe 0x28641f54b2784fa 0xba41dc8b298596) (w 0x1bbc37680089657 0x1bbe40987f68ddb 0xfaa596c6770da9 0xac414c4b2f94ba)) (q (w 0x2cce40a87509663 0x13fc2cf476b8ed6 0xdb41b7886a966b 0x297652e839886df) (w 0x2cde49d827d1209 0x170a380c7010ee1 0x20422e1c21b0b9a 0x2c40e247718ed2))) (q (q (w 0x1e6650f87989673 0x1bf63fc86fd0ef9 0x15f455747f987da 0x1f9a557c54b143f) (w 0x20543f24b3b8ff6 0x288e51182ca967b 0x1ba23f2cb330fc9 0x20343d34b338a0a)) (q (w 0x20343ca47a78f0a 0xfdc22187850f2b 0x2c405a8af68887 0x2404174883e967f) (w 0x2d0e16282eb1683 0x1b625a0c9d71681 0x105428f4b458c2a 0x2d262708552968f)))) (q (q (q (w 0x2bf25a5c6150c9d 0x15dc2024a15942a 0x2d3e2ba85b0969b 0x123a5a8c02f0a41) (w 0x14825a9c02b005e 0x3e40c14b558832 0x2d66184836896af 0x18425adc22f071d)) (q (w 0x13fc2024b5d8b86 0x1b3c1a6869a96bf 0xd0c1ec4b618d8e 0x2d362ba8b4c96c7) (w 0xc16183822f0609 0xc1e2f186770d8d 0xdac5b2c5e30d9d 0x2da61a0838a96cf))) (q (q (w 0x1b1c365826f0be9 0x606256818096d7 0xda25b6c26315f9 0x213400b4b6f942a) (w 0x1c0c40886d8909b 0x2459087848e07 0x190c2e0478587ee 0x1b7c1a7869c9643)) (q (w 0x147427f85b296e3 0x8a6114801696e7 0x2d825bac4bd0809 0x70a5bbc6c70ba6) (w 0xc7c1b44b79812e 0x16dc23985b296f7 0x2dfe18f83ae96fb 0x2e064b4814b10f9))))))) (q (q (q (q (q (q (w 0x18f441782e911e1 0x7ec0e14b839682 0x17342e04b85812e 0x2a2e54585a88b83) (w 0x16662cc83ff0b35 0x1ff22cdc4a30b59 0x138428e4b878fa6 0x160422585509713)) (q (w 0x2e36282866e9717 0x2af25c7c4df0a9e 0x15e43734b9183f2 0x2e562f986c69727) (w 0x2e5e363826f0d95 0x34a5ccc6e7120d 0x153a5cdc47308f2 0x6ca5cec55308da))) (q (q (w 0xc7c33a4b9f8232 0x2e8e40a872c9743 0x1e125d2ca970369 0xe62220c43d0882) (w 0x5145cf8ba7952e 0x2eae15f86e29753 0x153c2a5806508b1 0x2ebe1e383e8975b)) (q (w 0x2ec61a3866b0d31 0x16c42d982010991 0x1eea5d9c3ff07f6 0x17f2381c53b0e06) (w 0x10c40214bb58c2a 0x9b61368bb78052 0x2dd23decba30f79 0x51c29f4b75896e)))) (q (q (q (w 0x1fec3df4ba3887e 0x180c29d87e78fce 0xd3c1d34bb9887e 0x282c2d64bbb868e) (w 0x126c5dfc1b5177b 0x5140d94bc1810e 0x35401280429787 0x156c29f4bc581b2)) (q (w 0x14f454885a8978f 0x2f2e0fb81c49793 0x19c23e8cb870fa1 0x12843254b87863e) (w 0x5840e14bcd8bce 0x25c0fb81bc979f 0x16b456e848297a3 0x2f5635788ea97a7))) (q (q (w 0x2ef40d94bd791fa 0x2f6624c864a977b 0x2dfa5edc1e710e5 0x1a8447e4bdd852a) (w 0x23ca5f0c90517bf 0x1a844824be38d5a 0x21ca5f3c68717cb 0x156c2ae890707a6)) (q (w 0x23f25ccc55b1732 0xe041b34be98d5a 0x15545cc4beb849a 0x1e3e3c783f69733) (w 0x1b1a5f6ca890db1 0x124424146578cae 0xe5c3b886d897df 0x5c0bc88ed077a))))) (q (q (q (q (w 0x21cc09f830901ee 0x6ca546c8b5151a 0x27ec5d74a0b9416 0x21ca5f9c7d517e3) (w 0x2fcc2d44bf5877a 0x2fde1de839697e7 0x23b25f4cbe911e5 0xec41de8bf9874e)) (q (w 0x23f428e8be297f7 0x2ffe1c186ce97fb 0x2f92600c4990c9d 0x11dc2d84c0396d6) (w 0x2a442d54c0588ea 0x5540ee853d180f 0xec41dc8bf89813 0x302e1c2884e97f3))) (q (q (w 0x2f8a606c4db17c5 0x9a41b34c0f89c2 0x1a2418b86709823 0x14a460588ea9827) (w 0x1e241fb4c0b8d62 0x192c37786d28f13 0x305e28086c6982b 0x1b8a60cc0ed0a79)) (q (w 0x1f242d54c1b8d0a 0x307e1b58bae983b 0xd9a610c1550735 0xdc0684c23870a) (w 0x16c42c68af2984b 0x16cc0fa8af2984f 0x17d2613cc2708e6 0x19dc36b4c2984ce)))) (q (q (q (w 0x30b610088269857 0x14fa617cc2906cd 0x30b42dc4c3182aa 0xfda616c491093a) (w 0xd1c34e478d8f1a 0x5a619c66f0cea 0x5740e2815b013a 0x29ac44a8873104e)) (q (w 0x7240ee81e703de 0x2b742d54c35916a 0x76c0438c37890a 0x1e9c1fb4c398936) (w 0x29fe53f85ac8f4f 0x154a3e0c7d30f81 0x27bc3dd4c3b82f2 0x14224f7c3e90f77))) (q (q (w 0x161c3714509821a 0x30fe1848394987b 0x1b5a620c13f0a79 0x1740e24c438ee2) (w 0x98c1294c458382 0x300a129c36306d2 0x300e47d88fd0cd6 0x147c1b4802f04a5)) (q (w 0x311e04381b484a7 0x23aa624c407090d 0x23f445a86af04a6 0x22d61b683ec84a7) (w 0x2ff45f48c0304a5 0x2b9c0da4c038c76 0x9945274ae7810e 0x3ce0798344949f)))))) (q (q (q (q (q (w 0xca21a2c21b0b81 0x174c34c43298432 0x1a662e9869a8b83 0xa62193c219064d) (w 0x85c14b4299842e 0x1a5e2e98696852f 0x2932192c2190649 0x174c34e469b8ba6)) (q (w 0xa6e10b829a8d3b 0x17d231bc5d10c6d 0x174431c45f58b9e 0x18e610c8a588ba3) (w 0x942526c0ab167d 0x85c5984251842a 0x2c8610d8b2094b3 0x2dc2598c5d31761))) (q (q (w 0x83c1414b3f8a0a 0x294e10a8a528507 0x104a341c5cb0d05 0xfc4223441387de) (w 0x11161f88444888f 0x17b2142c20f0509 0x172c34045ed8b8e 0xc4610883108d03)) (q (w 0x912187c211061d 0x17243134245841a 0x188e2e486228c4f 0xa0226bc3f309ad) (w 0x8341234281841e 0x16fe10985be848f 0x1cca524c2111491 0x16245d9473391c6)))) (q (q (q (w 0x2c961078b2496e3 0x2b82220c3f10881 0x1bdc0044ae19606 0x1be637c80088def) (w 0x22378c6f10011 0x1bd400446f38de6 0x3be38980ee8013 0x89a37ac737044d)) (q (w 0x1cec11347138e72 0x1ce639e82268e6f 0xcfa113c73f044d 0x1e1c1fb433f8ec6) (w 0xfde3c583f68e77 0x1c92215c7930855 0x202c0774725902a 0x1c363fd870c81df))) (q (q (w 0x1c42393c7d30e4d 0x1e0c38e47118f06 0x1ca63c187288e3b 0x1c2a39ec80d0f21) (w 0x203438b470b901a 0x1cfe40687428e2f 0x1c1a3a1c80f0eb5 0x203c3784707901e)) (q (w 0x1c4e40787128de3 0x1bca39dc80f0e75 0x201c39b46f3900e 0x1d6e40387888e6f) (w 0x1ce2004c7f30011 0x1fcc1fb47398fe6 0x1d8e3e387aa87ef 0x1e3237bc7c70ded))))) (q (q (q (q (w 0x1ddc38447838f8e 0x1d263bb87488e13 0x1dd23b0c7770ec1 0x1ddc37c47758eee) (w 0x85610a80168df3 0x5a116c22d002d 0x85c00b421b8436 0x86610c8016842f)) (q (w 0x5a115c22b002d 0x234400b4777917e 0x1e2644980168f0f 0x5a3c5c8d5002d) (w 0x237400b478d91c2 0x1e4e43880168f23 0x5a3d5c8e5002d 0x209400b47c791b2))) (q (q (w 0x3e007823a802f 0x8ea009c0130475 0xfd42df4015802a 0x1734590423b8b8a) (w 0x1f4e2808b308b7f 0x2ea23f9c5d3167d 0x76c5e047fb8396 0x202e56f879a900f)) (q (w 0x19ba406c14b17ed 0x2056601880f868a 0x23ec20288fd17ce 0x23ec20288fd181a) (w 0xe5c3b886d4904b 0x224e0138afc90e3 0x86245fc02b06d1 0xfa2468c013001e)))) (q (q (q (w 0x52c43948d5876e 0x23662aa858d0a7a 0x10fc29d8bf10f85 0x2df40e4863d11e2) (w 0x21cc2aa86cb06d6 0x132c25b85b10b1a 0x12dc2d88aa1120e 0x23fc41288fb16d6)) (q (w 0x23d45f088151806 0x12dc2548646902b 0x237618f8bd4896f 0x15542c68bf50dad) (w 0x23965b6836891c3 0xf82590c00d16dd 0x2dfc1d48b318566 0x18c0be4b3f827e))) (q (q (w 0xec46138bfb0752 0x14f454788110dae 0xacc14b4b3f967e 0x3e45d4c3af0752) (w 0x280429e4bb18022 0x2cfc4754a018dae 0x132c47a8bb10d5e 0x16344398555120e)) (q (w 0x204454788d8967f 0x23d459f88ed11c2 0x193a46cc9070996 0x16c2470c3eb0dfa) (w 0x1a2434288d9096e 0x300c41288fd17c2 0x20545fe866b0cee 0x205611e8366896f)))))))) (q (q (q (q (q (q (q (w 0x15dc2a5846b0b61 0x236622685508aef 0x12dc47e8c0f0aed 0x13fc5c644b7904a) (w 0x19c428086748aef 0x2cfe57281b4904b 0x1ef42a04b8d8912 0x1b9c15f86369767)) (q (w 0x1bea5f3cc3d1783 0x2a6c29f4bf5878a 0xef42b1814b0db2 0x103c204878497ef) (w 0xee437e83ea97f7 0x30362b18ba29807 0x13aa607cc2d10e5 0x16ec33a4c2781f6))) (q (q (w 0x312e02f8296985b 0x2922626c6ef0da9 0x2e941cc4c4f84ba 0x540078af6974b) (w 0x132c3394c518026 0x121262ac30918a7 0x315e0438b3f967e 0x2cfa62cc00d0305)) (q (w 0x30b262dc087093a 0xd8a616c3090996 0xc2450d4c5d8642 0x318640986d698bf) (w 0xfa2220c4d50881 0x2a6c29e4c6393f6 0x1b4c537848298cb 0x1b5a537c615087e)))) (q (q (q (w 0xdb45d74c679512 0x185421f870298d3 0x31ae3dd853c8e07 0x1ef429e4c6d975e) (w 0x240c35388fc98df 0x1b5a639c4b718e3 0x31d60a58c6598ca 0x1e742444c77877a)) (q (w 0x6cc4f483e898f3 0x192c3cc848298f7 0x31fe1e986e698fb 0xd8a640c20113ad) (w 0x1e0c3f74c838612 0x2740e24c858c46 0x32260fc81c4990f 0x284a63bc56318ed))) (q (q (w 0x1b52645c61f0c3a 0x195460b4c8d9026 0x2032647cbad182f 0x158c333865d1886) (w 0x2f065e086e28cbb 0x1a3c3714c438d1e 0x324e265851c9923 0x32561b586770d95)) (q (w 0x14f264bc78107d9 0x2c8264cc1470ac6 0xb42904b2181f6 0x17f415286269937) (w 0x314647d8c50854b 0x135a64ec1e71515 0x164c20247a78f4e 0x132c29d4c9f8b22))))) (q (q (q (q (w 0xfa44fd87a09943 0x1a2c26d85089947 0x32960f683e88a13 0x1462653c6150da5) (w 0x276429d84070996 0x32ae265853c9953 0x29ac28e8cad827e 0x135c3b187d6995f)) (q (w 0x14ec2fe80eb0476 0x2044547881d178e 0x136c337423b8da6 0x1a3433847638d16) (w 0x1162658c3170faf 0x1f142b94cb388de 0x13422345738eb6 0x147a3e2c4870906))) (q (q (w 0x1bec3f04cb5880e 0x32de53385a88fc3 0x29d42d44cb98dae 0x318c3ea4cbb87d2) (w 0x114c2a84cbd8772 0x7b44274cbf82f2 0x330e33b86709983 0x33161d783d1052d)) (q (w 0x3272663c69b06c5 0xd3c34e4cc9876e 0x333654381b29997 0xa54667c1670755) (w 0x154407c84ec99a3 0x335607b836299a7 0x2ec266bcb750b69 0xbd41f34bb181f6)))) (q (q (q (w 0x19fc33e8c8b06ee 0x192a33ec6d90dae 0x31ca24ac4950c3a 0x154225ec5b1097a) (w 0x4407c845988b2 0xd8233fcbad09da 0x16ec6614c8b863e 0x31be63781b28b77)) (q (w 0x1012661c6fb1009 0xa0a2c1c5830afe 0x2d82141c7370e96 0x7245354cd9885e) (w 0x1f143ca8ab694d7 0x336e20b851e8f8b 0x337624287990c9d 0xef42d58a670db1))) (q (q (w 0xd041944cdf8ada 0xfb2670c36906ce 0x2046244ce386d6 0x169a624c1c70a3e) (w 0x111a672c5650a46 0x14145b04ce78f2e 0xfec2f78b6099d3 0x1b5c64a83e899d7)) (q (w 0x334c2a54c958772 0x33b61dc83e899a7 0x1ba2677c3b907d5 0x1842678c62d07a2) (w 0x2e2c31586e90742 0x10cc5b0462b8896 0x32b46244b8b87f6 0x101c4ec4cad8a3a)))))) (q (q (q (q (q (w 0xc741b44cf38a32 0x1b4c183864a99eb 0x1f2c40987cf160e 0x33e61bf86ca99ef) (w 0xd3c34c46938d26 0x2b6c5478cac99f7 0x33f601e813a995b 0x14f2639c3fb18e5)) (q (w 0x300c3284cff9526 0x17d411886989807 0xf541eb8c509a03 0x341631a86e89a07) (w 0x303e2aa8563181d 0x11024fec9fd0f41 0xee45454441899a 0x21cc68186e6899b))) (q (q (w 0x1502683c5550aba 0x1a2467c4d098996 0x1f2c61a85aa99f3 0xc7c1294d0b95be) (w 0x94e47e86af11d6 0x22545358cad1839 0x4fc12988ed02aa 0x2ff42658d0b0a7a)) (q (w 0x156c31d89010932 0x23f45f18c71120e 0x29ae58b86d684a7 0x2c5e18f828d074d) (w 0x30765f484e117f9 0x23d2656c4e70ce9 0x23dc1298d0b983a 0xfe42cb425398e2)))) (q (q (q (w 0xf5c5fe8b6b09b6 0x18b460d86e50c76 0x14dc47d8cf918a2 0x23cc4758685172e) (w 0x342c47e86ad0d5e 0x94e5f08c7104a6 0x23b40f683b913dd 0xbfc32c49ef8a76)) (q (w 0xd8a319c63317fb 0x29d42d64d0b863e 0xc7c4f7884e9a1b 0x19c41b583850996) (w 0x2f8463886cb0cde 0x2a3c65449ef8ab6 0x192c654c7f515b6 0x156c21f84990c2a))) (q (q (w 0x147433583629a1f 0x1abc47589ef0d8a 0x2f8463888fd068a 0x14ea4f7c8ff087e) (w 0x204411d8a8f09e2 0x33dc36985d70b4e 0x126430a8d0f14de 0x8ee285855b087e)) (q (w 0x19643ce85db17dd 0xadc15887bf1772 0x132c5fc853b04e6 0xee44768ba1063e) (w 0x314442781ed14d6 0xd144758383070a 0x8ec48088fd0d5e 0x1b3c33b868906d6))))) (q (q (q (q (w 0x2f84638865b0d8e 0x27bc2ad88ff087e 0x1b9211dcbe9120e 0xfa432583b10c26) (w 0x1f543e789fb160e 0xe1442781ed0b56 0x340c5ed49ef86d6 0x12644f78bd694df)) (q (w 0x1a1436385e30d96 0x318a4f7cbe118e2 0x1b943e181ed0762 0xe14317853b109e) (w 0x19bc47584050996 0x23f41a286af0ec6 0x23ec4f789010bde 0xdac36388ff087e))) (q (q (w 0x31c411d86850d96 0x2e5c6838be917c2 0x2f84638823b0d0a 0x1fa211dc25311ee) (w 0x11cc202425394e6 0x2f5e18f83a893df 0x23d45edcc1d18e1 0xc6c339423b8476)) (q (w 0xe1c6604bef8d12 0x18c43724bf998a2 0x10143178c1a98a3 0x340e26f8a1f1983) (w 0x343e356851f11e5 0x16c42db8c810b39 0x19bc61386709903 0x23f42178d0e984f)))) (q (q (q (w 0x343e638823b096e 0x16c42db82010b39 0x21c3d084869a23 0x7d41f6889513f6) (w 0x16dc2ce88270392 0x10b42d88c811a22 0xfe4639851f080e 0xdac11d8c71096e)) (q (w 0x32065f086cf17d2 0x2bcc5354d119a1e 0x344e0e48a6a95e7 0x2bca5edcbdb1a21) (w 0x209c2db81c90402 0x241c5ed8491093a 0x1b3c1b586c70cee 0x2bce5f0823b1a1e))) (q (q (w 0xee447688dd0751 0x31c40ca819f14d6 0x2e2463848dd8392 0x23742ce8be317b7) (w 0xdac47e84bd1502 0x17bc36386cf0cee 0xfe46398af31202 0x2f8411d8c71096e)) (q (w 0x10cc2d848dd920e 0x2bce11d8c71096e 0x23d45798c0f1901 0x8ec46e8555120e) (w 0x155425e8901183a 0x12f611d8c7111ba 0x1b1c46ec42f0a3d 0x12f4607c68515e7))))))) (q (q (q (q (q (q (w 0x2f84638823b096e 0x70a11dc8fd17c6 0x21cc25ec0a503e6 0x4fc0aa814b112a) (w 0xfec3478b6a97c7 0x31ce2808404983b 0x286050809b15ed 0x1e5655b87950889)) (q (w 0x1b1a621cc430809 0x32442024c818866 0xd3c1d44c91943e 0x34462c185509a1f) (w 0x165a084c10901f9 0xbd437d4d1587f6 0x34661f68d1785e2 0x292268dc121036d))) (q (q (w 0x19044784d1d865a 0x29340e34d1f8476 0x4fc44ac155112a 0xc7c47a88ed1792) (w 0x23ac26584e109ca 0xd14357866f0ce2 0x204c369867711fa 0x2fa447f86150f96)) (q (w 0x2936483823b11e2 0x23b429e8155195d 0x132c270831f11ea 0x19bc33888f311d6) (w 0x23f41a286ad0d5e 0x1b4c33b8a4d0392 0x1f243e58a8f1026 0x293648388ff0c2a)))) (q (q (q (w 0x200e3c188030d01 0x4ec20c803d15f9 0x7241c2851f06ce 0x23f45ea81ed109e) (w 0x209c5f4823b11e2 0x29342d485a70946 0x240463888f71a3e 0x22544764a4d920a)) (q (w 0x1abc09f88eb063e 0x138427288f50a7a 0xd1433786710996 0x23c43e48a8f11fa) (w 0x293468f86850476 0x34244acc71120a 0x139437280a10582 0x19bc5fc8a6f086e))) (q (q (w 0x1b2c3638b9716d6 0x12442518827068a 0x22542d485a70392 0x240411d88f111f6) (w 0x24145268d1f0d0a 0x2f7c5f488f718e2 0x29366618680912b 0xcf619e84f71005)) (q (w 0x2f3436c86d3093e 0x190447f861519ee 0x2c1c48288ef11f2 0x23c43e588130f9e) (w 0x241c480865b0476 0x23dc638889511fa 0x2f560bc8bdc94df 0x19ba5fcc4e50a39))))) (q (q (q (q (w 0x330e26d8caf8d0e 0xcf636c833d0da5 0x285618f8a1516f5 0x2f8c24788ed0832) (w 0x132c29d853d0876 0x2865fc80a10a3a 0x122c33a8a8d1691 0x23d44ea84e10832)) (q (w 0xcf44088a8f0142 0x1094251849f104e 0x185461a85ab0922 0x23cc32088ff068a) (w 0x23e435786ad11d6 0x23f4480865b11de 0x8ec478890714de 0x28644a8c7111ee))) (q (q (w 0x23cc245c8dd16d5 0x1b2c47b88fb1816 0x31c405086850d8e 0x2865ef8905112a) (w 0x28411d863d11e1 0x209e1a183248143 0xbbe17782f31491 0x2d7a179c323075d)) (q (w 0xc24338489588da 0x5945aa8af691d7 0x15542708aeb0a9e 0x8ec478856d10e6) (w 0x241c2ad88f518e2 0x23b65f488f70142 0x1b2247cc68517c1 0xfe45f28383185e)))) (q (q (q (w 0xf5c27283250c6e 0x2e64337867107aa 0x23ec37186e71a0e 0x21cc4768c710aaa) (w 0xd1447b80a10aba 0x23e447648fb91fa 0xffc31b48f998e2 0x23ec1eb8c2711ff)) (q (w 0xd1447c86e30dce 0x8ec47886410c7a 0x21cc4768c710aaa 0x23dc05088f50aba) (w 0x1f4432840a197b6 0x23b6251859b10e7 0xea2050c0a117d1 0x2a4c1cc48f79486))) (q (q (w 0x23ee2a1851891f3 0x12dc3568b4711e5 0x23c447e80a118e2 0x105428c40a18476) (w 0x1a44365423b89c2 0x23f6282840491e3 0x16b2480c79f0fd1 0x52c29e490790e6)) (q (w 0x2a3634f892094df 0x243a57bc4190a3d 0x13325afc9190d5a 0x38408244cd8ab6) (w 0xaa409784f9066e 0x63c0c6853d04ba 0x1ca454783e907d6 0xedc3ea87c913f6)))))) (q (q (q (q (q (w 0x119c27c8740820b 0x63c0c6825d0552 0xaa60ad8aac825f 0x2fca19bc2730595) (w 0x15b454544f98ada 0xf1c43a4741878e 0x2f6e1bc89209733 0x33ba5efc6a71231)) (q (w 0x1b625f0c55b14ee 0x5741544be3877a 0x2f965f68cee8553 0x24625f4c1e310e9) (w 0xa541d74bed8d5a 0x302e37e8b4a97e7 0x32ea155c2ab0db1 0xb2a617c53306f2))) (q (q (w 0x54437c4c359432 0xf041f44c71829a 0xfa419c86d69a0f 0xb9437a4d1f8782) (w 0x29746774d2185c6 0x54c37b4d238772 0x16242024d25829e 0x11943134d278b1a)) (q (w 0x33262ae8cc88c4f 0x34a61d9837107d1 0x34ae17182e5044d 0x2edc13682710d9d) (w 0x540098aac84e3 0x5ac1d54d2d922e 0x34c62ae8bc89a5f 0x2f82696c00f1a59)))) (q (q (q (w 0x2922699c1ef05d2 0x7d40e14d3581da 0x34e6548853a9a6f 0x5b45564d3b8b52) (w 0x2b742424d3d82e2 0x34b648b8d2c9a7f 0xea26a0c4b30b69 0x9ac5db4d438646)) (q (w 0x1ba25dbc0d101aa 0x32b26a2c2b90576 0x19c26a3caad1486 0x147a6a4c31b0d12) (w 0x35360e28d4b805a 0x353e1d580f7074d 0x6d26a8c14b1619 0x1dc45a24d53828e))) (q (q (w 0x153a3b8c3bd161a 0x33a43634d55943e 0x2d846808b6a99d3 0x2d2c13e8a2296c3) (w 0x340623584c69447 0x27ba6abca5d07d5 0x27be2a9855109fe 0x2c8a6acc4e10ce9)) (q (w 0x302c6774d5b8542 0x7b442d4d5d85ee 0xedc0f183ea9abf 0x358e23b85d09ac3) (w 0x18026b2c76b0729 0xca41b147e58fca 0x338457e823104c6 0x90c11f8b229acf))))) (q (q (q (q (w 0x1b9423b85969ad3 0x15b43b84d6b8dce 0x19dc626864c9adb 0x313636786cb0bc6) (w 0x22d26b7c7570591 0x286416448b585d6 0xfd42e28b229433 0x2e5c1a4838a9647)) (q (w 0x1b7c67d4d718d96 0xadc160806899f7 0x154423b86109ae7 0xafc2e8444b8896) (w 0x359c0158ce08ba3 0x35de6b282ce9aeb 0x33ba6bcc3b11651 0x16142a84d7b85d2))) (q (q (w 0x33141d44d7d82c2 0x13b427f8550998b 0x13fc2764d7f9876 0x101426f8d549b03) (w 0x16dc2c481809b07 0x2d6611e8b589b0b 0x30f63428c3d184d 0x1b526c3c42f0839)) (q (w 0x3fc0c64d898c2a 0x1a145c340ff8292 0x18b41e886e48293 0x18e41a085cf11a2) (w 0x3ec3658b970d8e 0x362e34286710cde 0x25d46c6c6ad1371 0x22404988229b1f)))) (q (q (q (w 0x2274042882e9b23 0x1abc4ae4d939b22 0x1abc4c94d95921a 0x10342434d979226) (w 0x128c24c882e9b33 0x12743284d9b8ca2 0x247435789b89b3b 0x126469f85ac9b3f)) (q (w 0xbac0908a649a7f 0x2674440896b078e 0x36864cb88a31226 0x227c6d1c6ad1151) (w 0x1ab4357890e9b4b 0x25c435889189b4f 0x57c0e04da79b4e 0x36ae583864c9b53))) (q (q (w 0x1fe26d6c56d0b51 0x36452047f985d6 0x346c4ba4daf8392 0x279c583864d123a) (w 0x346e1f687790efa 0x36c644b86af1151 0x36ce4df86af1245 0x16c42db81950b39)) (q (w 0x173c31d848a9b6b 0x15241d5448b8d8e 0xa3416082bd0c22 0x36e624c84849b6f) (w 0x254c6ddc6ad12b9 0x36f663187a11b72 0x25844dc840d0911 0x1e846de89751b7f))))))))) (q (q (q (q (q (q (q (q (w 0x2040e48da118c6 0x1ffa631c031026a 0x366c4b3887b17e2 0x2fc66df89d71b72) (w 0x25d46cdcdb912a5 0x12225f8cca317e2 0x255c4b5840d1946 0x2740e48bf11326)) (q (w 0x318c01881350102 0xec41e780a101e6 0xeac2d882190716 0x10ec2a4854308a6) (w 0x234414685e306d6 0x3ec31c85cf0682 0xbac326403184a2 0x22cc5d7886e81e7))) (q (q (w 0x1ffc4fd8735036a 0x21ba128cd8d01e6 0x346a206cdaf03ce 0x9444ba889f05d6) (w 0x36bc6d04251881a 0x2841b582511146 0x2040698d9284a3 0x5ac2d880a104a2)) (q (w 0xeac09f854502ea 0x184430982bf0576 0x122c6138db70062 0xfec21784370866) (w 0x18ec321864116d6 0x178c2e788d1051a 0x2e5c36386390682 0x19bc07d8d8b0d96)))) (q (q (q (w 0x1bdc3a640318ce2 0x3c3c642518502 0x22f2140c9ad0026 0x10364988013001e) (w 0x712245c175075d 0x202c2424543815e 0x103600a840c8e9b 0x13ba5f8c1710755)) (q (w 0x1e22631c54509fe 0x328e453800f0026 0x328a3ccc7990909 0xda2651c8a7002a) (w 0x209434d4d1b849e 0xd241d34d8d8ce2 0x36be0fb8c869b43 0x17026dbc4ff09d5))) (q (q (w 0xec09a4b339666 0x36fe07b83689b7b 0xb7a6d0c3411b41 0x1a5a6e0c26904c6) (w 0x128c4b046979666 0x15744474b338936 0x5b44674dc38ab6 0x147a6e2c92d02e2)) (q (w 0x37261b48dc7805e 0x18c0b683a3042e 0x147427081829b97 0x346c2a1832903e2) (w 0x19c26e6c37d001a 0x2b6c2424dcf8b7e 0x374e21f84829ba3 0x7026eac43f0909))))) (q (q (q (q (w 0x2a400b4dd782b6 0x71a6ecc0af0146 0x31e43df4ddb815e 0x2b3263cc53b080e) (w 0xeaa6eec097013a 0xb40e34ddf82ea 0x378e05c81c69bc3 0x370c43f856d1319)) (q (w 0x379631d83449b87 0x379e2d98b7d0b39 0x1f6a6f4c6850dc9 0x37b61238deb8e7e) (w 0x18da168c2d11b41 0xf341d34def88ee 0x314e33b8c529be3 0x37ce1fc83fb0b39))) (q (q (w 0x16ca585cdc31615 0x3e43394dc39be6 0x18544554d439a86 0x1b946f786e69beb) (w 0x37de04f82de9bdf 0x1012125c2fd0496 0x165a25cc4b9097e 0x327c2398aa1143e)) (q (w 0x30a43674df98a0a 0x37ee365869907f6 0x114c6fec1690aa1 0x1ac41c288969bff) (w 0x16aa700c89f1576 0x17943264e038932 0x381e01f81349c0b 0x1962697c3d31a5d)))) (q (q (q (w 0x37e43744e098bde 0x1a9c4544df98dca 0x38360a58cfe9c17 0x19620bdc06502f5) (w 0x2dd42d84e0f84d2 0x384e70588ae9c23 0x228270ac6af112d 0x10fc29f4e17887e)) (q (w 0x386e26084049c33 0x106a70ec16b0a9d 0x387e277851f001a 0xc3a710c3d50dcd) (w 0x1d1c3af82470446 0xe6400e80e90dee 0x1da416482cb072a 0x9f41f38779140a))) (q (q (w 0xb2c02483989c47 0x1de4712ca050ed2 0x388e13e83e71c46 0x17fa712c27d1c49) (w 0x156c4504e2784fa 0x38ae54182cc9c53 0x612716c5550dd1 0x8d41ef4e2f80ca)) (q (w 0xf5c37543dd87ba 0x18f42fa43df993e 0x38ce29988489c63 0x23f271acdbf0381) (w 0x16dc5be85b30866 0x19ac07d832891fb 0xffc2644e37868e 0x10fc4e34e3987f6)))))) (q (q (q (q (q (w 0x21a429489989c77 0x38fe1a286749c7b 0x22a2720c4910b61 0x7bc5954e438d42) (w 0x5c40b68acc9657 0x10bc3674e45838e 0x155460d4e478a32 0x1cec00282469c93)) (q (w 0x17b43ed87dd0e7e 0x228a002c5c704b6 0x2906520882303de 0x392e48e84991219) (w 0x2432726c57b0b65 0x12642d64e4f8126 0x1a5634a84049ca3 0x29e61db81e714f1))) (q (q (w 0x318a67dc50519f5 0x173c6144c6381f2 0x18ce25d86329853 0x33aa468c01511a1) (w 0x84c5914ceb87fa 0x2c8e57c8c328427 0x30723d3c3f30f4d 0x172c4014c1d8806)) (q (w 0x1e561f887949007 0x23f2128c20f04a1 0x79c3a048fd8b9e 0xf7e11b83de8e83) (w 0x1422619c20d1ad1 0xc8c6a145098b22 0x16062c0862a9a87 0x30ba315c3bd0cb9)))) (q (q (q (w 0x2c6e6465d83da 0x4160a58104985f 0x10326b4c2b70c6d 0x1a74338440d9262) (w 0x93c670469d904a 0x394e51989289b9b 0x284a72ac3c714d5 0x2c62c4e57855a)) (q (w 0x396653985a898b3 0x396e4b3849b1089 0x25ea235c46b08ad 0x397643e896b19be) (w 0x397e194800d15f9 0x2d12730c41b0a3d 0x19d2731c7cb1026 0x33540e04e658996))) (q (q (w 0x360c50f88d89ccf 0x13fc26485b091b3 0x17b26c1c3fb07fe 0x93c10a47e18fc2) (w 0xd3c3644e6986ce 0x20d424e89569cd7 0x39be0518a449cdb 0x39c6364834706c5)) (q (w 0xb541698dbf038d 0xb5621f854085a7 0x14726dfc43f0c05 0x2a6c36b4e738a02) (w 0xc7c6c64e759932 0x1f9e3f386029cef 0x314273cc6310dd1 0xe9a73dc6310d2e))))) (q (q (q (q (w 0x86a73ec2df06be 0x17340078013002a 0x3a0618988d09cff 0x4c741c0150429) (w 0x3a1e28086989d0b 0x3a26420849d12c5 0x19e64e686791391 0x5f23b9c7390ee5)) (q (w 0x3a2e6a783ab00ca 0x1472746c50516c1 0x13843374e8f8cd6 0x50c0a086f89d23) (w 0x398e7318e028283 0x45437c4e938ada 0x3a5e0b585509d2b 0x1bbe5a286ef1695))) (q (q (w 0xebc1d583cf1d01 0x3a6e18f83a69d33 0xd8a1d2c1630749 0x1e3a74ec24d1d02) (w 0x1a5c3724e9f9a2e 0x1f4c63186e68d2f 0x3a8e2a284ea9d43 0x37bc34b88ff0b81)) (q (w 0x151e2a38e8a8b83 0x1b3a47fc02b06cd 0xbb44114e8b8866 0x14f462986d69d4b) (w 0xdfc1c18e7e98a7 0x1a6673986989d4f 0x2e1a754c3cd0751 0xe2c3654d0f9a1e)))) (q (q (q (w 0x3ab63a783e69d57 0x218400980151099 0x6da757c861001e 0x2ec43394eb18a2a) (w 0x2eae5d586e69d67 0x2b9c58385d71b39 0x127451b81550e62 0xa1c6a74ae7810e)) (q (w 0x5400782169d6b 0x4c00788c29d6f 0x243275cc95b002a 0x21fa75dc95d0482) (w 0x6d451b8ebd828a 0x9f43f28a3c9d7f 0x9f40a288868fcb 0x1cb454a8395072e))) (q (q (w 0x1a143644ec19d7e 0x255c21f897c9d87 0x3af60aa8ebc9d8b 0x1b1c2e9868f16e9) (w 0x2244b14ec78cb2 0x3b2e35789ba9d93 0x486090811710b1 0x3b36484827d1235)) (q (w 0x4c00a800f119d 0x52c0aa886e9d9f 0x214408c890e9da3 0x75c41a4ed38242) (w 0x28ac51b41d383a6 0x26447674ed58596 0x54007878a9323 0xa02767c9a10026))))))) (q (q (q (q (q (q (w 0x2a0c2424281802a 0x21476a4a838596 0x3b6621789d49daf 0xfaa76dc42d13a9) (w 0x7541f44edd85d6 0x96c2f64edf86da 0x24c4ab4ee18bb2 0x3b960498a609dc7)) (q (w 0x3b9e174808515e9 0xc3c34087611009 0x23f436747618666 0x32402048fd8d96) (w 0x173c3634041886a 0x9a418140c98ba6 0x3ba630a8e268b9f 0x354068826b0605))) (q (q (w 0xf1c2b18e7484d7 0x39d618f86728607 0x2d6a775c1f90b6d 0x23e429f4b5b846a) (w 0x55404281b49ddb 0x3bc613e8ed69ddf 0x3292779c085113d 0xf045fa4ef586f2)) (q (w 0x3bde68b880497eb 0x1e3a142c04b0509 0x200a77cc5690aca 0x3bdc3404efb89ee) (w 0x1b542b28ef78672 0x1fdc53988130b56 0x23aa77ec64b0ffa 0xa1416648eb8cee)))) (q (q (q (w 0x359416442858592 0xb2c00e82469acb 0x10a42d64eff8592 0x227a780c4a10c96) (w 0x57c25e4f038126 0x3c1612488c6897b 0x15a42b284990885 0x2d145a58f010ab6)) (q (w 0x1dfc4098b0714e6 0x18541f5877b0efa 0x3c1e35789708887 0x3bfe37a873f1dfd) (w 0x1892784c0a30385 0x156c2d5462588d2 0x3c3637c8ef89e17 0x1dea787c155113d))) (q (q (w 0x5745bc4c8d991a 0x206435f8e589e23 0x32ea789c6d714d6 0x32ee78986b90d6e) (w 0x243a789c02b16f5 0x544376490f9e0e 0x3c5625985b69e0f 0x16dc2d985890971)) (q (w 0x3c66418887d1e2f 0x25aa78dc8050d01 0x7740ec81cf1e32 0x2e0278cc96f0392) (w 0x367269bc13f1a6e 0x375c43e4f1d85ee 0x2a44188a6d03c6 0x3c7e0e480a3015e))))) (q (q (q (q (w 0x13aa6c4c6771b11 0x14fa790c675104a 0x712791c6d90bf2 0x19dc6324f258392) (w 0x2b7c6294c658996 0x36244b94c539026 0x18fc3218dcf12ea 0xe6454b81b89b13)) (q (w 0x3c9e2518f0a8373 0x25ca794c4b90b6d 0x190c4ba8b331aba 0x1e12795c63f0c8a) (w 0x13f406e801b084a 0x16ac36b8467008e 0x6340da81b30b52 0x1bfc5398811031e))) (q (q (w 0xe5c3b787690e4e 0x11e1de81450ada 0x119e1ea83d7118d 0x193c2d586131c59) (w 0x1df43bf8b0714e6 0x279c3bc8ede8f0b 0x5542a889689c5b 0x6042d84f2d827e)) (q (w 0x3cc62ae8a6e9e5f 0x2d8a799c145072d 0x1a146e74b63857e 0x3cde2ae8a789e6b) (w 0x2d8e79a8b631835 0xe5a79ac6850dcd 0x1b1a79cc3e906a6 0xd641ca46db8db6)))) (q (q (q (w 0x184c59643598592 0x28143b483589e77 0xd4c1aa8d6486b3 0xee41ac87791496) (w 0x7ec26185b686b3 0xbac17489751062 0x389c2dd86d49acb 0x3c1e0a68f068b77)) (q (w 0x3cf62f1836b1d85 0x366a72cce590fd1 0x310a227c43b089e 0x366e1fd83ff0aee) (w 0x3cfe047808b0ded 0x1b9a192c0fb0649 0x109c2f64f418d16 0xa9c156864f0c9a))) (q (q (w 0xbac31d89749e87 0x20c41008cd69e8b 0x25bc17582e912ea 0x7ec26185b499af) (w 0x3d26769889e9e8f 0xedc79a858f10f9 0x7d42d94f4b8762 0x21f47a7c58f1e9b)) (q (w 0x28ac1654f51876e 0x156c0aa8c529457 0x2f4404e8a6c9ea7 0x58458941bd837a) (w 0x156c2b6896910fa 0x25dc34f89789eab 0x5545548f5292f3 0x204c79183989ea7)))))) (q (q (q (q (q (w 0x1de43bd8769151e 0x3d6621f8c309eaf 0x2c1c36a830717b1 0xc1e3bd877d1026) (w 0x33bc1b58b651df9 0x126430a830707d2 0x18fc321897512e6 0x25ec1dc88c512da)) (q (w 0x196c4f086b31252 0x19144a9896b03ba 0xdfc1c188c69dfb 0x179c2eb87c49eb7) (w 0x1cec3db85349ebb 0x3bf677e889e9ebf 0x292461982e50591 0xe641968151029a))) (q (q (w 0xee45028769072a 0x110c3004f6184fa 0x207413e86151c4a 0xee417583eb0ef2) (w 0x110c32089728887 0x25b44a0863d12ea 0x227c0ee892912f6 0x389677e88f312d6)) (q (w 0x1b5c27980ed0ec1 0x2b7c40983970a7a 0x55451b872d152a 0x12ec70d4f638ab6) (w 0x281451882ce9ecb 0xfa452f87790612 0x1962518c1dd0772 0x1b2a79dc6c91e76)))) (q (q (q (w 0x10145ce8f679c6e 0x25bc79d85ef06c6 0x4fc5c78f65121e 0x3d844088ba512de) (w 0x37944b88a3106d6 0x2cac17082e31062 0x18ec4b9827d1652 0x3d8c4b4896d1282)) (q (w 0x23cc71289530126 0x196c44f81dd1dfa 0x25ec1dc89e10d66 0x24a4487835112d6) (w 0x380c2aa8f2c9463 0x2b6c53981b5089e 0x1de43bf897313ce 0xbac24c83eb1446))) (q (q (w 0x3d8c4b48a3112ea 0x23cc71289530126 0x196c44f81dd1dfa 0x25ec1dc89e10d66) (w 0x24a4487835112d6 0x288e13e8394889f 0x200c1128333190a 0x1b6436b846509ee)) (q (w 0x1dec21287691026 0xfac5f084cd0ef2 0x231a112c55b0772 0x224418830105fe) (w 0x29e2463c2e11652 0x21f4301856d08fe 0x70c16481f30bba 0x4fc502881d1062))))) (q (q (q (q (w 0x348c3bc80810112 0xee44b583eb1652 0x386c32c447f84fa 0x16ec36286130c66) (w 0xe5418488250ce2 0x1dec3b4881d1026 0xdac7ad83e90ef2 0x9f448783b912de)) (q (w 0x320c1ca45bb9252 0x702319c7790ed2 0x4fc5c08a3183e6 0x25a42ad843f1dda) (w 0x3472595c96b1252 0x2e061cc839501d2 0x1b5c24b84931df5 0x32162d585a91a3e))) (q (q (w 0x15b443e81611461 0x1da45398811190a 0xfa45958b810ede 0xb8c41885bb0c66) (w 0x231c23f82e905ca 0x254c4b8897304fa 0x379431d8c1311e6 0x25b44a0863f0c7a)) (q (w 0x25ec1dc896b06a2 0x196c4f086b31252 0x29b223fc90f089e 0x31740de815d1b5e) (w 0x21f442c8831070a 0x7240f381ed03de 0x113c4f0896b08fe 0x574734447f921e)))) (q (q (q (w 0x7cc6eb836b0386 0x28c1838e5d07d2 0x25cc41884990c2a 0x19143218f2b12a6) (w 0x24a44bd83b912d6 0x25d4487844f13c2 0x15947ae45bb88fe 0x380c5f08c030c3a)) (q (w 0x254c4b88499060e 0x25cc56d8a730c82 0xfac22187790efe 0x25042dd88f305d6) (w 0x25ec1dc896b12da 0x11fc4ba89e11252 0x204461586ca860f 0xc2409f83970ed2))) (q (q (w 0x3d5462e8363037a 0x7bc42c8831070a 0x113c18381c903da 0x24a44bd83b912d6) (w 0x25c20dec90f13c2 0x6f4183c9770d4e 0x113e03d80d4837b 0x11fe36583471bf5)) (q (w 0x1de43b48c83072d 0x1b922ddc15507d6 0xd9a319c34d0692 0xd0c6f748c79e0a) (w 0x2a0a595c2350d22 0x1af43264c2b887e 0x1da461f8ad69907 0x30fe1f5877915fe)))))))) (q (q (q (q (q (q (q (w 0x32163538abf12ed 0x30fa70dcabf15fd 0xec461fc971068a 0x3cd42c28c269c4b) (w 0x2bfc72ec6851b36 0xd1461f83b710fa 0x25d4175896f12e2 0x37ba61fc97304fa)) (q (w 0x1745364efb8d22 0x375c0e081c51b5e 0x3c1659e86029dfb 0x18b44bb8e491c05) (w 0x1dfc7ad86a714e6 0x321648783eb190a 0x1e141f6836b1c35 0x12644f08c850762))) (q (q (w 0x25d44a9897105d6 0x190c31d864111e6 0x386e1248366990b 0x243c2338e498706) (w 0xfa41b586ca88cf 0x155470187d513f6 0x119c57f868516c6 0x19144a989710762)) (q (w 0x25d44b581bd13c2 0x25bc72e44678c7e 0x3cae2f18ec29cbb 0x2c1c1f48f3d17b1) (w 0xedc3ea87cf13f6 0x184c2aa887d1c06 0xc1c6f48f351cba 0x19144ba895308ce)))) (q (q (q (w 0x3214494863f0b7e 0x119e0de89e112d6 0x39761f4836b157d 0xc241ca87690ef2) (w 0xd1457f83b115ae 0x23cc13e89e112e2 0x32144b9892908ce 0x3b0a796c96b037a)) (q (w 0x37a462886531eb6 0x25c461f8aff0d0a 0x23cc7968929121e 0x25ac64289e108ce) (w 0x3bf441841bd837a 0x7bc44f887d10b2 0x7240ee81e703da 0x33ba0dec96b037a))) (q (q (w 0x24c51b44679432 0x12cc10085b6990b 0x24c41889531dfb 0x3cb60aa81b51dde) (w 0xc2479dc56318a5 0x554796839710fa 0x199c2b18a6e9e7b 0x3cf41cb887d12ee)) (q (w 0x34d2796c1551e5a 0x3d3443e4f3d865a 0xee47ab85550ac6 0x335c0428a3c9e9b) (w 0x153c10084df1062 0x51443e857b0b66 0x28143b48399027e 0xc846564cd784fa))))) (q (q (q (q (w 0x18c47ad8ae0995b 0x18ec1a28c3c9eab 0x25bc6cd8c26987b 0x3d6c4634d9b8d0a) (w 0x7ec41848c7921e 0x4fc04080890386 0x3d5e1dc8d231652 0x3c3e7ab8f0f1a45)) (q (w 0x24c1cc8a97146d 0x3c3c6b2889f02aa 0x23cc4a9897304fa 0xee431f863d0c76) (w 0x2ed42ea864c9e1f 0x1de43be881d160e 0x12e27aec61519de 0x20c410085b716e2))) (q (q (w 0x2fdc43e8f5d05ee 0x254c4b9843f0c2a 0x25bc322864312e2 0x3d325b8cf0f12ea) (w 0x25cc7ae8b450a72 0x227c409864112e2 0x1dec1dc8a8f1e5a 0x33bc3bc876913ce)) (q (w 0x25d45b888f305d6 0x7ec2d94f4d9e1e 0x176416680891062 0x28142d884911806) (w 0xbac4b88cef0ef2 0x25ec4b48f0f12ea 0x37ca7aec929037a 0x10cc2db8b6b03ea)))) (q (q (q (w 0x1b5c33b86c716d6 0x3d344a98f5d0aaa 0x2a3c4098f2d113e 0x1de43bd89e70ed2) (w 0x2dc447982eb19de 0x25bc4b48f0f12ea 0x24a44bd83b9037a 0x20747744b7193c2)) (q (w 0x33bc23387790bba 0x25c44b982eb04fa 0x18f432088f312ea 0x3c0c59444678c8a) (w 0x2bfa774c3b91eae 0xb3a66bc3b919ae 0x1db43a98815902a 0xdac1b18309072a))) (q (q (w 0x24c66b877907d2 0x9f47748d65113e 0x18ec479897112e6 0xee40de890f0c7e) (w 0x25ec233895316e2 0x339c2444cd79252 0x17642ef86f9092a 0x6d416680e30486)) (q (w 0x1256175809314ca 0x3c74673c5d90599 0x16ca781c2eb0112 0x3c3e2db84b90aea) (w 0x227c781883103f6 0x281456d8b07092a 0x1de43be827b13ce 0x25c41758cef1dd2)))))) (q (q (q (q (q (w 0x25042fb864311e6 0x14dc1dc88c512de 0x1d8224ac46712a6 0x2f0c1cb80e50cbe) (w 0x20c40fd889f028a 0x109c24e85b50ae2 0x155427d84630922 0x2d1436a8b4b0c9a)) (q (w 0x279c3b48813160e 0x33bc3bc877b0efa 0x243c1a8896d1282 0x14dc35983b90b42) (w 0x25cc30a846712a6 0x6f44f08b71092a 0x335c4ba897b1252 0x16cc100887c88cf))) (q (q (w 0xc242aa8397028a 0x2bfc4098d89168a 0x25c43bc877b0ed2 0x3943ac830e8ae3) (w 0x5145e186f5072e 0x80442c887d1a52 0xd44462896d0406 0x24a41dc81bd121e)) (q (w 0x3c6a3acc76913ce 0x2d1436a8d1709f6 0x1a9c3ac88111a52 0xee4462896d0ae2) (w 0x12544b986150d66 0xbc417a897b1252 0x216417588f312e2 0x27845b88f0f0406)))) (q (q (q (w 0x119c17b883112de 0x12560de8cd712ea 0x3c3c24a81fb113d 0x25d423382f71062) (w 0x6f44b78b7119ae 0x190c6cd830688cf 0xe62183c63f0b7e 0x24c44f8f511a6e)) (q (w 0x1d5c3808a3d0102 0x25dc2de86030fd6 0x25cc61e843f04fa 0x18ec7aa895312e2) (w 0x119c0de890f0c7a 0x2a8224ac92912d2 0x7ec2db85b3097e 0x20c4642889f09f7))) (q (q (w 0x279c5028b071e06 0x25bc1f587790efa 0x15c47a58afe8ae3 0x15c6320895312e2) (w 0x25cc13e8e25187d 0x12544ba85710eb3 0x24a44f0830711e6 0x12564b48467037a)) (q (w 0x25dc39685bd1e09 0x25c461e843f190a 0x18f47aa827d12a6 0x35944ba8973113e) (w 0xc1c47982eb1e8a 0x24a44b4849513c2 0xc1e23381bd121e 0x384224ac2030b65))))) (q (q (q (q (w 0x25bc7aa86e30d1e 0x19322b8c579121e 0x2eac3098f5b1e56 0x1df43428c1b160e) (w 0x16f648783eb15fe 0x1a4433f8635118d 0x3d2c5c986e90d1e 0x190c4b885bd0762)) (q (w 0x25d42bc89290c8a 0x119c18389e10ae2 0x181c66948c5837a 0x3d2c5c986e90d1e) (w 0x25c42de85790762 0x15c44ba85791252 0x6f4233830713c2 0x15c446288f30eb2))) (q (q (w 0xc1c23381bd1252 0x19542d8457193c2 0x3cd22decf551d8e 0x8044b88aff16c6) (w 0xbac41888f31e1e 0xb842de897505ee 0xc1c2bc89e10ae2 0x119c0de890f12de)) (q (w 0x16245ba85b6860f 0x28f43b5839888cf 0x7242d9457184fa 0x20c425c8eea8b7b) (w 0x21f40ef81e310b2 0x227c4b7857b0aea 0x16f418346079e32 0x10d409a4655837a)))) (q (q (q (w 0x16340cc85b7080a 0x1d664b7887d0b12 0x33543b5cb6d1c69 0x1d640c38183001a) (w 0x7046228c891e3e 0x3c6444f81c9121e 0x181e0de83070c0e 0x20c443e85891e51)) (q (w 0x181c42c81e903be 0x7240de896f0caa 0x1aa44e741bd860e 0xa3c66743078d46) (w 0xea459883ae8c0f 0x1bcc38f81588cab 0x2316629872c8eb3 0x6d2463c6a71379))) (q (q (w 0x144c50548f393d2 0x31ba494cbc90b52 0x24a6494850d0a22 0x1cd456d8eb1090d) (w 0x2ba24b6c7d50f92 0x25b42d685110a1e 0x25be3588bec92db 0x26ea3b9c7730791)) (q (w 0x1b5a505c6ad0d52 0x2145324ae98ab6 0x2d8e22e84049663 0xc25b8c67718c1) (w 0x1b3a336c66b0cda 0x2cc22f9c4050be6 0x126441f4b3185d2 0x3492599cb33105e))))))) (q (q (q (q (q (q (w 0x33ec3654b93811e 0x30f60448c2a97db 0x214261fce4f112d 0x21221b7c36f17b6) (w 0x46e2858ed30236 0x4645edc093036d 0x333e0098eb698df 0x334e34883870d95)) (q (w 0x4e266ac685184d 0x5f266bc03d0712 0x1ba269bc0150026 0x359664f84050c5e) (w 0x23426c4c6fd0c99 0xb3a6cdc2ff0602 0x2b0c14b4a5794ae 0x26b41404ac3874e))) (q (q (w 0xba40448b288503 0x38d61e88e789c4b 0x1836033860d1965 0xd82600c2eb1801) (w 0x1a9c3c54cb3842a 0x3ade35389929c9f 0x3b1e60087d11c05 0x3ba670187d117b1)) (q (w 0x3c0e24c88731c05 0x20ca782c43f178d 0x22ca787c8450ab6 0xd6c1664e299c52) (w 0x273278dc779140a 0x289a78fc889078e 0x3cb67018f2b94ea 0x3d1641486af1075)))) (q (q (q (w 0x3d2e4c586a51221 0x15ae2b585670f1d 0x354a7a6c5550b55 0x5544944f518e6a) (w 0x34ce24d8d329253 0x36627aac8291246 0x26fa6ccc2411c56 0x1ab441d4e2b8d5a)) (q (w 0x3d6e35689829eaf 0x21ea73cc3d71cf1 0x264a7aec9550296 0xe5a7b0c1bd0d5a) (w 0xdac1b34f63865a 0xb341f6823d1ed3 0x2a541dc8f529ed7 0x210c350883a9edb))) (q (q (w 0x3dc635789329edf 0x1dbc1f582c70731 0x1abc44242c78efe 0x390c4584f7390ea) (w 0x2bfc50589709eeb 0x3de67ab88309eef 0x25e2227c2ff089d 0x1ec0d44307860e)) (q (w 0x2c006817c92f3 0xfa45138f1e9ef7 0x4c7408ea89e3f 0x5e40bb88c29efb) (w 0x3e0634f88429eff 0x113a7c1c34711a1 0xec416144b5896a 0x3e1e0aa89089f0b))))) (q (q (q (q (w 0x6927c4c3d712f1 0x15fe2bf8f8b821a 0x69a7c6c2e91de1 0x32ca7c7c10b07aa) (w 0x156c4944cb38432 0x3e4e59b89c49f23 0x3e561aa83571dc9 0xfb47cbcf1b15e9)) (q (w 0x1abc4c14f999f2a 0x2c20d4f9b9222 0x231e46389ce9f3b 0x33f27cfc69f12c5) (w 0x1a844ae4cfd8702 0x1c6638c81229f43 0x26ea7d1c55b1975 0xb3a7d2c69f0d42))) (q (q (w 0x3ce27d3c20f041a 0x1cb44f38a950ef2 0x18b41eb8de89e73 0xdf418b83629f53) (w 0x3eb619c86d49f57 0x266a7d7c07101a1 0x1c7c0ab4fb18d3e 0x2082075c0eb0de6)) (q (w 0x14f20abc1e703de 0x1b2a220c53f0882 0x25d238fc3870d12 0x26fa7d9c91d0d62) (w 0x18544b04fb58ab6 0x543c94fb792be 0x2f427dcc013001e 0x543c84bd182ba)))) (q (q (q (w 0x1e3a7ddc013001e 0xfc7d74fbd8aae 0x99613288929f7f 0x224e4e3855b1309) (w 0x3f061ed82bd0349 0x19bc33880fb0c71 0x3f166f48f769f87 0x3f1e2aa86131d8d)) (q (w 0x23422f9cc1d0be5 0x9f46104fc987a2 0x3f2e2ae8ba29843 0x1f9e13e87e71861) (w 0x1b4a7e6c9011769 0xac46674fcf9536 0x2f7e3558bde9fa3 0x3b2e5ef8ecb123d))) (q (q (w 0x7447a8cf510f85 0x3f4e0498fcb9f96 0x3c82549ca930a81 0x354a7eac8d1002a) (w 0x22b2543c55d150e 0x1cd416681b51d4a 0x23447904ea58eae 0xd3e1a786709faf)) (q (w 0x32e06680cb08f5 0x33649b827d1381 0x22627a8cf511819 0x22ca7ecc9270126) (w 0x9f46bb4fdb9696 0x3f7635389b69aef 0x21227efc1ed10cd 0x218a7f0c1dd03da)))))) (q (q (q (q (q (w 0x3f964288fe38d5e 0x3f5e00a8e7f1fad 0x54009800f1195 0x3eee4d48fba9fcf) (w 0x23c27f3c9811fcd 0x15b444648f186fe 0x21ec2b689669fd3 0x27342b688889fd7)) (q (w 0x3fa67f489d29fdb 0x7ae0ed81eb1091 0x7ac41181d7103d 0x7ae7ad896883af) (w 0x218a4b4ce2b12f5 0x28bc4ba4e2b8a52 0x219c0f08888945f 0x259c7db86d883c3))) (q (q (w 0x6d43de8e189eb7 0x6a4283810e9fdf 0x234456b45078346 0x3fce23680689fe3) (w 0x3fd649e81551319 0x16b42cd8a0d141d 0x9b6136851e941b 0x283450786a11085)) (q (w 0x28364f387c90b5a 0x3fde4b1849b1081 0x26bc4e980471119 0x11e49d894f11c6) (w 0x271a69fc0931a7d 0x262a7fcc93d04fa 0x15542ad8fe91bfe 0xbc6b34dff93a6)))) (q (q (q (w 0x147c7f4cb2119c2 0x3e944634ffb8a3a 0x3e7e7cf8964918f 0x27247fec6a71371) (w 0x257435389629fff 0x1f2424d8dd0a003 0x400e7ee89c29ba3 0x2dba802c6a7137d)) (q (w 0x3a0a803c8d1001e 0x2552741c013001e 0x6cc0498fd902aa 0x175c2435009836e) (w 0x121a806c6512017 0x2b6c166900f8bbe 0x40463ff87f50eae 0xd9a809c2ed1b3a))) (q (q (w 0x260a72fc3631cbe 0x27cc43f501589c2 0x295416550179786 0x3ee64418fb894ab) (w 0x268280cca530a3d 0x1ab44b9501b8d42 0x2c0c14973936e 0x219c2948974a03b)) (q (w 0x40865a28986a03f 0x21f2559c15d1565 0x32ca811c8850d5a 0x7140ae902591fe) (w 0x40a662e90278382 0x40ae04b81730385 0x262a816cddd0389 0x10a817c9830d42))))) (q (q (q (q (w 0x10e06780d5086a 0x10d6421808912c9 0x71a764cec91081 0x9402050318156) (w 0x1061a8811a804b 0x39c208dc1f31e21 0xc4c6874e7186fe 0x2f9e2c38be69a1f)) (q (w 0x1f821fec3fd1715 0x8d473d47e18b8e 0x39ee1918eb29717 0x3c5a312c5c90c49) (w 0x7645984eb383fa 0x3b9e0ec8ee69663 0xeaa7a1c2211e85 0x2c0c6fd45478a8e))) (q (q (w 0x11fe581847e9bf7 0x13e25f3c68b17cd 0x74454344f983ce 0x40ce0308d7e950f) (w 0x13b427f83ff08b1 0x371c7224459962a 0xadc66741bb8376 0x34c60a58d3089db)) (q (w 0xd1221cc4070871 0x399c81246058c0a 0x40960e081c500ba 0x40ca81ac6151329) (w 0x4645e150338022 0x40de08d88ce9787 0x40e65ae864108ad 0x21da81dc14b111d)))) (q (q (q (w 0x354a81ec92b0ac6 0x222c04281cd839a 0x40fe45788411312 0x72e45681cb1111) (w 0x260a3b8c14b0ee1 0x862820c8850296 0x2f0c4545043863a 0x25c44998863110a)) (q (w 0x411635089be9787 0x13ba0e5c1cb10cd 0xbb441d50479b06 0x179c50950499372) (w 0x2a3c64c4a138bd2 0x11e023899aa097 0x2a3c1cb8c5514dd 0x158c3b84c558ed2))) (q (q (w 0x2264455886f1142 0x2dce5b984b88ee3 0x91a3b8c7711159 0x1c4c52487450002) (w 0x172471340018422 0xcbc12b80010b8a 0x30841cc82cf054e 0x1d4c000c27d147a)) (q (w 0x1cb43988a95167a 0x28fc455421182aa 0x17161848c2084af 0x15747018a911c31) (w 0x44c147458296 0x8446424001936e 0xbac16442118126 0x389e0f78dd8947f)))))))))) (q (q (q (q (q (q (w 0x2eea826c1ed10a5 0x39dc34e8c8b05b2 0x413e18f85bf1b9e 0x2f741a28d0f0d39) (w 0x1dac7334d0f863e 0x414618e8b6e8ed7 0x2dba829c6a113d9 0x413e463831f209e)) (q (w 0x257482aca731ca1 0x26dc77a86410efe 0x26e443184430772 0x1a844a3899f137e) (w 0x415e82780a1145a 0x3f843b58c451599 0x3a4282bd0570392 0x1dec4c18813165a))) (q (q (w 0xee432e8ef50ab6 0x26e443189b70c2a 0xd1451686a1137e 0x278446390570c86) (w 0x2cb62d09053209e 0x389e0e48e270389 0x32ca77ac1f71579 0x2f2a829c21b1cee)) (q (w 0x32dc57450578146 0x3ec6704cb78ab6 0x2e244c1505986d2 0x1a844df84cd20b7) (w 0x41761758a35145a 0x22a43b5811b0f15 0x77435088851076 0x417e0e481e703de)))) (q (q (q (w 0x413c46380a120ba 0x32ec2ad905aa0bb 0x28b41dc8a350d42 0x20ec82b88a8a0b7) (w 0x7bc0ee86a120c3 0x418c82d9044a0c7 0x2cb482788c720ba 0x416e0b48d10965b)) (q (w 0x29aa596cb2d13b9 0x1adc1dc89830ab6 0x411451686a10d7e 0x6f428e84e120be) (w 0x413c4638b2d0a4e 0x32ec2d28c14a0bb 0x260c4db855b0c2a 0x1a8435b86bb0772))) (q (q (w 0x12646e945a5945a 0x190c2d29044982b 0x6f428e84e120ba 0x413c4638b2d0a4e) (w 0x1b7c2a845a593ba 0xd140338b871e42 0x1b7e5ee83a9075e 0x2cb61d583d11ef9)) (q (w 0x322a827c0a30415 0x17469b82491b82 0xebc1e683d102f2 0x34de18f828f1d36) (w 0x3df236fc31f0dbd 0x1b7a596cb2d0516 0x285446346df8022 0x105455184049efb))))) (q (q (q (q (w 0x35e61398d789547 0xeac1d4831d042d 0x8f47b48a26a0bb 0x5c40b3886e9ed3) (w 0x5b40af8792a0bf 0x286650c83eaa0c7 0xde44f989e9144d 0x1a847ba88631306)) (q (w 0x27ec5135065945a 0x16b41bc8f2aa0cf 0x168435089ed10c6 0x260c79b88849e57) (w 0x3cac0f886a11266 0xfaa795c9d70142 0x27ec58389e315de 0x15542d587d50f9e))) (q (q (w 0x2ccc7958d7d0aa2 0x25c055806113ae 0x3ef23e7c1c1038e 0x16b42d486f90942) (w 0x127c4ebc5330226 0x289c3bf8a73140e 0x22a44c18379022a 0x251c4cf89ed10c6)) (q (w 0x168483286a111a6 0x3e224f1c0450142 0x344135803f193e 0x26c0fe8071140f) (w 0x35f64d08491141e 0x241c3ea86bd20cd 0x2572795c2eb0b5a 0x221479584991afa)))) (q (q (q (w 0x3cde05082eb1992 0x26dc3e082c70ae1 0x35f4320853d15de 0x19422b8c9330b46) (w 0xbac35d86bf0ff2 0x12642b8895c9afb 0x6f428e84cb1afa 0x260c0aa8f370a4e)) (q (w 0x278c35089331152 0x3df43e780a105d6 0x2bbc54545718b4a 0x257279bc5550b0a) (w 0x154421d84511a7e 0x35f269fc2eb1e6e 0x1364551895d0932 0x149c0de851d0a3e))) (q (q (w 0x1a844d088a91a7e 0x2842d287cf0ae2 0x3e2c20245719efa 0x281c25784ab193e) (w 0x390a3e7c0710136 0x281e0e481dd0382 0x2fe47d245718ae2 0x1a843c58a351a7f)) (q (w 0x17479245718ae2 0x101415d80ca9e4b 0x354068826b193e 0x25740fe848f082a) (w 0x14242488499141e 0x278c51a8fa51e56 0x260c664888502ba 0x17402b806505d6)))))) (q (w 0x15c435089331342 0x14267be85a50142 0x152c51a84e11f49 0x19417585091e6e) (w 0x2847be85710d42 0x5098b4a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,33069976172707831413409537855820249563701056847886),(2,297137347494770285183347638311),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(18,114910240563337),(24,9187577560622870315190),(32,711652309847171095),(33,435805674616520401644369838214),(35,5111781306086415285293226949607455),(44,6494024117452704669832),(80,1425454),(100,2040037),(101,71334740848004539675189385),(102,8855491099955487432747),(117,1683603422718953213516427619811334),(119,127242468005662085500534803),(120,121508115734677),(121,1657386792527921199),(127,703177750965524787600633831443),(130,7159938205905548295119050396401693),(132,7859258829188887683219),(141,87421711687819),(144,963853886832238615),(151,212523165492200682788326650029407069528578917757329434),(160,123615100178952994481725446),(164,9335174031210079281335),(171,85771571437601),(189,7490215850328657715346),(191,981886983952629915),(192,1026944424327389391),(220,18136064199188363872485390),(221,64986662710820437348311195),(222,14362820694),(229,8855148809893817745441),(230,10551947454772330766350),(233,1008885483583037465),(235,711652313672720417),(240,8855139800492855271457),(245,14631485530),(264,18943669410329915909079727572120764447),(265,29922832695026112912244742),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(274,1393959929388056814236432653625223710675165216),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(285,1094495120404373705),(290,10846928735012546469894),(291,10847144912192706764806),(293,788223404620783751),(296,163425616307353245215308726278),(297,2974049),(299,747786512751789650465547075598),(306,11678310537),(309,594274089419844137426158207116),(310,118209916371081),(312,136902553567369),(320,1089970077414260850),(321,2150183021712667094620374800023562),(322,747805852612901954708832616486),(331,1053937981860438154),(332,1053944578930204810),(333,1053944579064422538),(338,7383693401798483610300883088785451),(340,6715331001493094449206),(341,14020088496554242351149),(355,129357276573792385525563407),(360,842274847292006575),(361,824256050333212819),(362,12765628834200420999194),(375,282280554095039643588457807889),(377,1094477525197996179),(385,4612208486017445126173),(386,131953275027600),(387,16644980950),(391,11289920813158069854226),(392,11289920815357093109778),(402,950361788171845811),(403,1089971177462849682),(404,1089973376486105234),(411,1360181098931675150),(414,517249969341432039186687935647780430217282),(415,128150416794022560659816468),(418,1917155),(423,1094498966950027442),(428,4611951761045194137642),(439,136351656902713),(466,6936818042713054355603),(494,138551150198940),(495,9335151509361906786461),(507,14794739153262386675778),(510,1135044011537080521),(518,837768498281513018),(521,12027736550504451858438),(533,125732122559049518329413640),(538,9150512881256066572303),(540,1044949476249239623),(544,57491443542417847953778846112267059206),(545,2535581007247792759327057645002784),(546,12175328513094859710474),(547,12175328519691929477130),(549,8670987648569556943002),(551,72845455256526777952116878),(556,599233709255209296722970951818),(563,8892357587952934846621),(565,981899631557959818),(575,76171514204273408931684519),(581,986391134678106271),(586,123709823328401),(602,72845418363038630533013646),(603,1094498417932353582),(604,1026944424327389329),(606,932347937874485393),(614,37782510941183409924735008),(619,12470512451469814947858),(630,1067478468093370536),(636,563003285641297949),(637,1139536065151099025),(643,465519862336850895076083253388),(644,337599988537556305848898228719936166625312),(673,96218006151303),(675,66800641758581733673123996),(693,123314123386407213708361757),(696,5030631848239247655605823580545121),(697,2515266406971510306941989988876316),(699,133605831188693),(703,66196547657538609962229900),(704,9335110971468977643707),(705,1026942225773822109),(716,1135030266232520860),(717,12987016787981636993041),(722,76171477301746722820530273),(733,455617246170844980279215652895),(734,15101296673),(735,1859759),(736,626472622208523650349258932396),(737,1982691),(738,94907281256061970101428255),(743,1080965627274182828),(744,1135039063399170237),(758,13282196222757367775272),(761,76473745650163271243071657),(762,131957033337000),(770,1941731),(771,846779546028187787),(774,130305953980587),(785,13429734148749316948012),(786,307042076882487431396084695084),(787,13429788193594314203180),(789,4612203982417885093917),(793,139104060121269),(795,1080994218401956012),(796,837771247731761298),(810,9298001285247925452954),(811,1121530463809020113),(814,544988887400284185),(822,9187573052623585460403),(828,9298249016208954138736),(830,517282369375258677201055587897399556145186),(831,599233709292125307270466224332),(832,13724918087124272185396),(833,13724936101522781667380),(841,136903493345461),(842,9335156008563756302517),(843,9335169527061367193780),(844,1135041812513874100),(845,1135043461982617785),(846,9298276039463032750258),(864,124523824041332732282142752),(877,1139547610829095133),(879,76473524172118255018918027),(886,14351864145614343323654),(887,37783101309053563100954672),(888,14499438098204019736582),(889,14647012050793696149510),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,3023169),(895,3514655),(896,3547451),(897,309519165923766794971811274812),(899,3219725),(900,3350797),(901,3186959),(902,3481873),(903,3514641),(904,3547409),(905,14499591230488700059682),(906,1139536065151492256),(907,3186967),(908,118477903405421912725274630),(910,3547417),(911,136905506594969),(914,3416349),(915,3514653),(916,3547421),(917,3023135),(921,614054529363309102598229131288),(922,3547423),(923,14647165183078376472610),(924,14794739135668052885538),(925,14499591248083033849922),(926,3187015),(927,3186983),(928,563003285641232413),(929,3219763),(930,279806791223248854758038175773),(932,3350823),(934,1562793056464879630),(935,1445681871819423758),(937,3481903),(939,3547439),(940,1825580289944514897476308764278790),(941,14647165200672710262850),(944,36272091640008663909163026),(945,1139544311555875029),(946,3383607),(948,3383611),(949,6752292045284460093574),(952,4868357726708106529163214493966366),(953,2515266397298923014271456770277404),(954,3350845),(955,80273610948675),(960,1445717609772875824),(961,14942313105852063088706),(962,794833976715789493584905240608),(963,80273610948709),(964,711649014735487006),(965,80273610948710),(966,1089951383434608754),(967,15052993570294320398402),(968,1080944184179867760),(969,702641815480746012),(970,262473514573395310948597170186),(972,1661872248267030542),(974,3481935),(975,3514703),(979,282280555275775397087943393298),(981,1116972981198831736),(983,2892119),(984,3449175),(989,2842945),(990,2842911),(992,3514715),(994,454634856505781752285016908601761049657410),(995,1053922586415644778),(999,344405636788765221904144039516309688557707),(1000,3023201),(1001,136355885244595),(1003,1139544311555596466),(1004,3383655),(1008,297137347494716228791800496162),(1009,34156139382775536758947882),(1010,32644945066125572801159182),(1011,264948790484262715057731133471),(1017,136355885326525),(1020,1661890388665163808),(1021,26296350451642499535708185),(1025,297140974714950986839901093940),(1027,3579064710499651502097),(1028,3449209),(1029,2842959),(1030,11585118278274758623261),(1031,134156727959762),(1033,3416445),(1034,11142662183460473749518),(1038,3383659),(1042,133605831123122),(1043,851282596369686674),(1062,684627416971264024),(1080,37783211994004011390222362),(1081,1589832797848731696),(1097,9298212975316300472413),(1098,1026942225236975816),(1114,11806425144171730042905),(1116,55012028466717430552936502),(1118,837749804301860922),(1119,100617260490887),(1121,927821796849270862),(1122,710651031360953757292124667930),(1123,2031858),(1125,981864992377716826),(1127,1008886590141939808),(1128,1026919683100868776),(1130,1441184320109936669),(1132,76473524235186243129000075),(1134,15638126793),(1136,4169450593402606714912),(1138,833266548324286598),(1140,1135006073687965820),(1141,133605830336563),(1142,34155991763778151360233489),(1144,139104932520117),(1145,1445673074652561422),(1147,8965964399367460831366),(1148,1562782060006162458),(1149,995415928602190022),(1150,136904298660000),(1151,101167351849095),(1152,2974031),(1155,34155991763778153507848224),(1159,14362787926),(1172,29319845736439718850330655),(1204,16913186940),(1206,29319661219454985995280398),(1207,1491031),(1209,15705227370),(1212,66497856833787026402918545),(1224,1008905284121591904),(1258,133605361377478),(1259,2157844274811577919620249435283718168279648528276557742086),(1260,12322934001327489499206),(1261,827018908498896205596313862214),(1262,16107118704),(1263,16644964464),(1264,2031830),(1266,2031798),(1267,3383583),(1268,2629919),(1269,1445673074652561430),(1270,1117015863091576921),(1271,8412701700842472407194),(1272,157783945510944),(1273,10551947470165694996502),(1274,708176663915671796788658708502),(1275,10201538584),(1276,16644833376),(1277,3547457),(1278,184171956142112),(1279,157783677075488),(1280,7708172360418669915138071471022162),(1281,8264979067335235330075),(1282,3383599),(1283,84670516305953),(1284,981886980193509403),(1285,1982551),(1286,86749578223353285139169312),(1287,1080943082252017745),(1288,788217906391629963),(1289,18777475348516194467834805788690710562),(1290,1094477526070575238),(1291,15033376864),(1292,2213825487468602114080),(1293,12282380345),(1294,15704465514),(1295,1139536064883155144),(1296,1026937277300465809),(1297,11585037196439035723823),(1298,2515288693821595256373964144181282),(1299,1441214006924009504),(1300,8855419025868775497821),(1301,1292559484488859662),(1302,16644522042),(1303,136355549724784),(1304,87421711761553),(1305,12482961466),(1306,1753209),(1307,10551947470165694996494),(1308,10551974509357457203214),(1309,16644751542),(1310,11142315338119512449038),(1311,1360149213027319846),(1312,123155906691105),(1313,1094477525801844870),(1314,123705729622158),(1315,14630723674),(1316,282280554095039643588122443794),(1317,1441220604195176496),(1318,2434178864865468816020628893401122),(1319,109962371203209),(1320,14430118089),(1321,109413085282471),(1322,14508844018487257410519054),(1323,3793251319463543622375814440673294),(1324,1053944579265749130),(1325,139104596893867),(1326,1445688469694529562),(1327,37782510797050629058805791),(1328,14508844000472858901004302),(1329,1139547611231568050),(1330,2213825479221526577166),(1331,3121505),(1332,132506252337312),(1333,4612208486565724749856),(1334,963850593868234838),(1335,12765561280206010277917),(1336,138552827887740),(1337,3514721),(1338,2892097),(1339,1445708812874547232),(1340,3579082725449796026397),(1341,2213825487468333629454),(1342,1860030631871299598),(1343,29319698112943135964528654),(1344,132506252288160),(1345,24181431311148993462222862),(1346,24181431293134594952708110),(1347,3579078221848289452046),(1348,3121473),(1349,3579082729847909646368),(1350,136351656599606),(1351,3383643),(1352,2892123),(1353,1418683915904303130),(1354,3416379),(1355,2580767),(1356,707150362641645626),(1357,3121499),(1358,119861130215514),(1359,1134987379708313724),(1360,1139536065151606984),(1361,626466576730762747728709083290),(1362,139103322202272),(1363,139103590367388),(1364,1414228693312036890),(1365,16980418780),(1366,819735405792378934),(1367,9335079442422691348680),(1368,136901480038553),(1369,932333094467510411),(1370,932347937941610635),(1371,14315123807345938333762),(1372,16980418748),(1373,136353804435486),(1374,102815075917971),(1375,139104933011640),(1376,133606032556210),(1377,8633923006042299809964),(1378,842270997189091467),(1379,2892079),(1380,120409073901710),(1381,14698602643),(1382,100615112966278),(1383,96217939001483),(1384,102816082550923),(1385,113811198828698),(1386,136354475720800),(1387,1139547611231699122),(1388,120407261962387),(1389,3383631),(1390,2892111),(1391,3416411),(1392,1139547611097473208),(1393,139104933011688),(1394,2744607),(1395,2292167328366708793777896890294289),(1396,14020088509750865256508),(1397,990912328639307915),(1398,138548934582331),(1399,102265051201597),(1400,1089973374874959933),(1401,136905573982409),(1402,2066251526631850164238),(1403,14430101639),(1404,16309330130),(1405,14430150803),(1406,95668787273862),(1407,16242098279),(1408,837756402579324955),(1409,16711983288),(1410,102816686727315),(1411,3481969),(1412,1914091971019407408),(1413,1135030266030686301),(1414,94905289007684416478355482),(1415,1441182670238515217),(1416,2066251534878657216526),(1417,87421711761561),(1418,8634062630277010899082),(1419,8966176069101918019757),(1420,7674750867052342616200),(1421,102816753819802),(1422,1445688469694595098),(1423,2213875032012842336282),(1424,116010759078035),(1425,9298276039463033012434),(1426,2170465435547780508135207559380998),(1427,11142315338119445266446),(1428,2213825487468602064910),(1429,9335174029561348661427),(1430,76472970648196653763477643),(1431,173177108299808),(1432,270241818246037521),(1433,1080977169931051089),(1434,9298167940976341516444),(1435,9150422825756194070571),(1436,113810192195719),(1437,3481963),(1438,3416427),(1439,24181431311140196295327758),(1440,131953073455153),(1441,131951059410991),(1442,14020088508102268911676),(1443,14430101705),(1444,1094495120404332698),(1445,13577366650333239574576),(1446,1026944424931451080),(1447,123709756711120),(1448,118211594215559),(1449,936862535503896711),(1450,118211594543239),(1451,8043730777923791315082),(1452,12281339943),(1453,136351858401432),(1454,1090000867967975594),(1455,14362787894),(1456,76171514204273411884744904),(1457,125358554284109),(1458,16711614569),(1459,16710967353),(1460,833265998635532440),(1461,1121530463741837512),(1462,101716503879814),(1463,100617260744838),(1464,1878135743177261116),(1465,8412728725739240947857),(1466,1085492869623087313),(1467,1135044011537268948),(1468,720663361889640587),(1469,133603213631654),(1470,15101173920),(1471,1094477526070542490),(1472,52174511276858908223245567086349860904),(1473,95667175931953),(1474,1013397337668722827),(1475,1099011914909311159),(1476,16309248215),(1477,9335169527061702738093),(1478,23879015370781403396653070),(1479,1094498968963555482),(1480,1013412731167121555),(1481,1002758937318736161087940681743),(1482,136905573867689),(1483,16712106153),(1484,819740902477504566),(1485,8154384215269987958920),(1486,120410617782426),(1487,10551929440923711389721),(1488,1094498968359362743),(1489,104576031414278396255133725),(1490,18136064199188913963876366),(1491,1292566082363932698),(1492,8633918497494601515146),(1493,139104597278893),(1494,8634067138824709456076),(1495,1441220603993653277),(1496,1053958323832209555),(1497,1292583126337929242),(1498,13356005721448725102666),(1499,62871485144761566481203340),(1500,32342381650910976496230442),(1501,134702725243050),(1502,29319698112917294823981078),(1503,29319698112917294823981070),(1504,9335151511563212128460),(1505,708166386865487349836331925536),(1506,515043509127709532471063355532),(1507,12765709902292852490266),(1508,29319845736440270149648410),(1509,87421443252366),(1510,13577312604388663763017),(1511,986376289995956366),(1512,716158662683533451),(1513,29319698112943136233275424),(1514,8966176086144348250251),(1515,1094478076094898330),(1516,13577312604388730871887),(1517,10551893420373096783894),(1518,8966176068551893532811),(1519,1491059),(1520,37782510941179011878223904),(1521,14020088505352482938909),(1522,37782916774041237999452192),(1523,76473524289237686672859340),(1524,819740897712545809),(1525,100616656593031),(1526,1121529362954821816),(1527,1121529911972421813),(1528,846779545692659851),(1529,1058448728715903115),(1530,15089999657227509891106),(1531,4612172457219889520669),(1532,16309215379),(1533,16617114724944771795730637837180223498),(1534,8892393620597372199057),(1535,136904768413865),(1536,13577312604388260962351),(1537,37783101295536165739692064),(1538,15906644173),(1539,1562802403186180128),(1540,29319845736436971480768543),(1541,11843372707404541722672),(1542,104576695564619044209549341),(1543,1139547611231609033),(1544,100617193595046),(1545,1121529913046130869),(1546,100949475383920686996774982),(1547,1121528812662317265),(1548,12765561280203929632787),(1549,1139547611231781084),(1550,139104932987093),(1551,1441253593972998173),(1552,94904624852840169098043423),(1553,136901479940249),(1554,62870046267194771252543623),(1555,9003105606939157643476),(1556,131957033336999),(1557,264946674421302474197661204494),(1558,133597307232307),(1559,4361178634399294756335854894129287),(1560,12765561280205473407007),(1561,2089335797133173826439968242941962),(1562,1445681871819456526),(1563,29319845686895725909377038),(1564,3579082724901046706193),(1565,986403780672577675),(1566,264946674421302474197661204497),(1567,7600878300365559554063),(1568,1558330689396105298),(1569,626472924366164552817562976456),(1570,10738720907),(1571,10551893412126692425745),(1572,12323393402579374964815),(1573,1053937981860438159),(1574,75262421235841874316984368),(1575,2312442300053332916468614301057042),(1576,1139544862318100653),(1577,1032515441575152628765896966170),(1578,8377239354492949303023205873852442),(1579,24181431311140196295327761),(1580,981886983818403975),(1581,34155069322960886986653713),(1582,133603012305043),(1583,12281389107),(1584,1878069771875614780),(1585,133055739748507),(1586,74054491540395679445123098),(1587,1445724207648047164),(1588,11806479187366251831321),(1589,1445706064028385306),(1590,309512818472872952568855371802),(1591,86441406191725022686732313),(1592,123615100291544634567647238),(1593,1103507267192979656),(1594,309520072064724675183499501597),(1595,4612208486017445355549),(1596,60147454136610015368790030),(1597,2213861508018545573910),(1598,34156139369251542462447686),(1599,1139544860908806301),(1600,136905573933257),(1601,13577348635934797013040),(1602,86441553765684210439553055),(1603,87971601719431),(1604,123705729687694),(1605,1094477526137757862),(1606,1445724207648178236),(1607,5050916749138479490109036281053388),(1608,76473745632148873740386504),(1609,1761363),(1610,114859759901061978576609312),(1611,4169432579003828797472),(1612,12765709898993713274909),(1613,118211594018951),(1614,3579082729847909646365),(1615,1139536064882999453),(1616,1558361475721683018),(1617,810742502202261534),(1618,1441205211099496473),(1619,14020088509751939129436),(1620,913664732924815989599550169162),(1621,1558361475721682970),(1622,1094498968963309715),(1623,1121529913046376658),(1624,1139544311555612853),(1625,828762946549137542),(1626,1761351),(1627,37783211944481459865616416),(1628,37783211944482009621430304),(1629,4612231007314788188192),(1630,1589839391898402848),(1631,1058466873409495179),(1632,626472924476876542457211945160),(1633,1121529913046393045),(1634,76473192009122789901680778),(1635,9298276040561604878514),(1636,3579078226248215167005),(1637,1135043461982617789),(1638,29319845686869884500394006),(1639,1026919682631098536),(1640,1058449279075721355),(1641,139104932503705),(1642,76473745663672971553325268),(1643,1121489226216669329),(1644,76171514204266813741146311),(1645,14430052487),(1646,34156139261164601313984526),(1647,37782916796570231252451357),(1648,1089973376687325330),(1649,175934275977248),(1650,12987070831177098764368),(1651,11142306355109513519118),(1652,9298280542513307353309),(1653,1135044011537342665),(1654,1441220604195176480),(1655,1441220604195110944),(1656,1139539913106481325),(1657,100953238983591281860141130),(1658,102816619479187),(1659,106696890622551815101317200),(1660,136905506611381),(1661,134706416558269),(1662,824251651280019601),(1663,1418684466264162330),(1664,8265082710607321956496),(1665,626472924476876542457144828104),(1666,1139531665762648237),(1667,1441220603993825312),(1668,1558361475654434842),(1669,133603213639863),(1670,1445708812606111776),(1671,76171477315259724014502027),(1672,8412701696994047139994),(1673,5940414605465745850424),(1674,8265136760399987286172),(1675,15089945614031377539106),(1676,1012731670370424786612371341344),(1677,100617260753031),(1678,282280554205729115229634494482),(1679,14020966716625668972576),(1680,14315123789751940145186),(1681,4611951757196500664346),(1682,122407096840658888262115334),(1683,1026944424931295389),(1684,1441184319908610073),(1685,14905419600110645796898),(1686,819754099772031030),(1687,1139531114798727325),(1688,29319808829438023770046493),(1689,37782510941178462122401809),(1690,282280555164959807612756787240),(1691,5132051337498636936644635561001099),(1692,1589821252104241226),(1693,29319845736440270149992480),(1694,6899902026121131114550),(1695,14429610105),(1696,1013430876330262673),(1697,1099011912359174291),(1698,139102986313901),(1699,601707171482019217629267410998),(1700,1121529913046163637),(1701,14429577351),(1702,118208238706823),(1703,103366643761299),(1704,94905289007702009469853725),(1705,10551947455322220896270),(1706,9335079442422691332250),(1707,2213875027614258954266),(1708,1094498968963571890),(1709,16616688737389691836617105506075492358),(1710,37783101309046964621672465),(1711,981868288160776225),(1712,1441184319573041169),(1713,1135039063399309484),(1714,76473450448206100000374941),(1715,8929061901823105974406),(1716,1080994218401956011),(1717,76473561110659443088392348),(1718,309519165923789295375412863002),(1719,1950085030084952102),(1720,1121530460318908568),(1721,8744666513181148037259),(1722,8929061901823105974415),(1723,32340979549720044529565710),(1724,6973639401789924311054),(1725,11806479189566281744401),(1726,4464621021529240887328),(1727,599229175598864247485581377675),(1728,1089992620221554834),(1729,8855450582408893153424),(1730,8412728729037641613469),(1731,128107467563142),(1732,1445717610041507888),(1733,9335174031210683580598),(1734,9298276039463032791218),(1735,16107880560),(1736,711647911263723535),(1737,927828394320977935),(1738,13825917006),(1739,15033876576),(1740,255041945181199821217651351566),(1741,8892357563211104788625),(1742,13577312602188029493265),(1743,16107618416),(1744,102816753819818),(1745,10603913246),(1746,14362591262),(1747,1753270),(1748,102815075917981),(1749,1914091971288039472),(1750,12987070831177165439005),(1751,87421443252359),(1752,12215107614),(1753,16912924796),(1754,76170628652456088264343707),(1755,995415378779332754),(1756,12322934001327489499150),(1757,13825138766),(1758,905311496300560519),(1759,13355924648408021327914),(1760,833262149740863630),(1761,9298172442926029996188),(1762,8264857502583775559738),(1763,14429773959),(1764,118209782366343),(1765,7932942225442216337563),(1766,8929061901823173083271),(1767,134156727500975),(1768,13023838208638473871374),(1769,12322906976431257542726),(1770,12322906976431257542670),(1771,87971601817747),(1772,788217355763310608),(1773,96217939001479),(1774,824246152782291087),(1775,986391685037899935),(1776,109412078534791),(1777,62266099893248066233385094),(1778,1974499),(1779,9298172442926768193692),(1780,1139547611231781052),(1781,2957607),(1782,13319008618069786681350),(1783,9335151511563211866284),(1784,1139513522210095274),(1785,1135028616763613340),(1786,8633787863964255625246),(1787,6494042137350181625991),(1788,9335115476167445512380),(1789,76171514204273408931692711),(1790,990912328102027403),(1791,76171477279204534488146013),(1792,963872035687309342),(1793,12987016787981905813536),(1794,13577348635934797389872),(1795,905311496300560529),(1796,9187564045973885362352),(1797,10604142622),(1798,11621863147636018077725),(1799,8892393620597372297385),(1800,1085492869623152852),(1801,16241639454),(1802,100066162171934),(1803,8043492043707663343646),(1804,12765628834750780792858),(1805,101167352111273),(1806,990912328639144093),(1807,73148055835491684713087176),(1808,1139544860908757149),(1809,155186539809360768382819225098628385595426),(1810,2914855805465093472273),(1811,788217355762933793),(1812,9298140884736309698590),(1813,684603224963620951),(1814,1292566082095407129),(1815,8043694749126906568850),(1816,128106997809320),(1817,5829855740962542395422),(1818,1139543211641364653),(1819,134704335896755),(1820,1080981022584717456),(1821,9298212923638247186507),(1822,8929233021562488823895),(1823,133606367969458),(1824,15101296721),(1825,10604191774),(1826,842273746303697030),(1827,1121514518809747640),(1828,136901480013993),(1829,8855364996965891448886),(1830,123709756276893),(1831,80273610948723),(1832,12987016787981637378080),(1833,14362820666),(1834,4612208486565456117789),(1835,18112759891526742782501747786997104674),(1836,1634859997224173600),(1837,9298086833846011830353),(1838,11807055754785343373344),(1839,73146875104243433854058664),(1840,118211326050438),(1841,309519165923789313519502458912),(1842,133605830836307),(1843,828762947488833683),(1844,828762948495360138),(1845,1121523863249158325),(1846,8265069165717538734161),(1847,123706803478673),(1848,136904768413877),(1849,16443433173),(1850,1099011913835569335),(1851,76171477315281164759933111),(1852,1139543211641249949),(1853,9003105611335123452051),(1854,465521978879489530049099808910),(1855,124806650757288),(1856,8412557571359201657000),(1857,1026919682631073959),(1858,8412526040113757872262),(1859,1135041812513841332),(1860,8929151952371149840465),(1861,136903225057464),(1862,623997044472097268399485984968),(1863,134706483617971),(1864,1099011914909573335),(1865,309519165923789306371401580573),(1866,1012654900665982928595003260938),(1867,990912328102273181),(1868,68915671624569631903293594),(1869,1094478076094898346),(1870,68915671629080378624761991),(1871,2292159898610742275262896285294626),(1872,76473708765672976156090523),(1873,8154424767462272884882),(1874,8782877617357913024862267493269518),(1875,1121521114201645228),(1876,1139513522210095258),(1877,9187577527084074205336),(1878,2213861516815712436238),(1879,810742502202212376),(1880,10551929462364255281166),(1881,1026944420635943057),(1882,846779546028318867),(1883,15033327712),(1884,927840490828922958),(1885,927841584031326247),(1886,981870484633411611),(1887,86446239585456102966550542),(1888,38884340828257813667862648739894386702),(1889,1139547611231748280),(1890,8265123242997524987979),(1891,34156139337732942140399648),(1892,8929151952371149299727),(1893,1982646),(1894,8633913996085943459883),(1895,98967590600806),(1896,711654509138894875),(1897,963870386016215063),(1898,225322920576877649162462814222),(1899,225322920576877649162462814225),(1900,1094502817254269129),(1901,1094495120404390089),(1902,1441214007192444960),(1903,1441184869798633497),(1904,1621361843598065703),(1905,8265069139324829949967),(1906,23878056036510077672480790),(1907,252227419736555537),(1908,34156139369260889183739936),(1909,123709018071193),(1910,27808651491857247890653210),(1911,86441553675605619815735313),(1912,264946673646399610962649014289),(1913,7895918079570966880271),(1914,842260551761551505),(1915,2434178864865948503441732438204450),(1916,123315045737123898500644930),(1917,76473745650166568704188588),(1918,123708950945937),(1919,411078048925814595148352666896638757109794),(1920,111234162421339913628229664),(1921,34155991763780352463994912),(1922,104576695564622343550132250),(1923,117570471193471488694116358),(1924,788217906391629969),(1925,12987070831177367158816),(1926,20771215915288153484462596383238602758),(1927,9298140877039728304144),(1928,720663362090967179),(1929,1094477526070321287),(1930,123708950970513),(1931,1026944420837302417),(1932,117653515804703),(1933,11843057419692470886414),(1934,1657386792259280913),(1935,96723363809133159824875552),(1936,8966135553199758000274),(1937,7708172341677700124820318760296474),(1938,87421577420833),(1939,106390084321065885076029457),(1940,1026944424326987921),(1941,36574175444400738629181472),(1942,34155733486838174024327200),(1943,1026944424864284879),(1944,12765583798204147130397),(1945,11584825526706189361181),(1946,1139547611231649980),(1948,10588701346726209126426),(1949,1032515441575152628214060523546),(1950,282280555164973319511150526504),(1951,122406174417886809864421391),(1952,1139544311153205436),(1953,111234457600773039487164461),(1954,12214992912),(1955,1085491220019667089),(1956,7896026205551489368087),(1957,136354073067610),(1958,1585388571379499040),(1959,139103321710749),(1960,309517351944682983435171766286),(1961,8458542304514273450104985848602655),(1962,5111617873819429409602721307607087),(1963,9664389136),(1964,104576031414278396255363103),(1965,940910601039015841510602686524),(1966,8043708243427744768027),(1967,2434136767347830231678982132613144),(1968,123159665131616),(1969,11584825526706659303450),(1970,1085492868750647441),(1971,1121512318175740083),(1972,11806740428031483240480),(1973,96725208226775977787916302),(1974,126039482375448200147853343),(1975,16644177936),(1976,12482723895),(1977,12215091228),(1978,16644292638),(1979,1982678),(1980,14362476560),(1981,981871590655615111),(1982,1116995524207427718),(1983,8080601748622762098766),(1984,136349106462736),(1985,1103507265045233832),(1986,8707655931444491026493),(1987,6863008500583537827867),(1988,76472675437228434505547921),(1990,32342123247850964247633937),(1991,76472675473257231524511897),(1992,37782510941182860168790047),(1993,9150639005139001606187),(1994,23878388113937700028153887),(1995,794774432212046788024519090190),(1996,23878314295435657035898894),(1997,14631223386),(1998,113263121064075),(1999,136355683876942),(2000,13825417294),(2001,4612231007314721079328),(2002,1982585),(2003,166029410197518),(2004,9335174031210683146397),(2005,133602945179801),(2006,14020088505350335438901),(2007,62870046285209169762017416),(2008,136354475171936),(2009,131955758121072),(2010,1134963187700703323),(2011,8855491110951476633678),(2012,810742502202245148),(2013,1080962878159519856),(2015,515043810768819082324989821067),(2016,5111711970866114490478215791067284),(2017,9003105606937009922230),(2018,1139547610761838780),(2019,71637008782007447731953696),(2020,76472970657206052846985384),(2021,32342344752912628957028366),(2022,12359881541468409315402),(2023,1562817797959811164),(2024,1026919682966642856),(2025,32342344752912630030786589),(2026,601707776203323071159241900200),(2027,73450656238788712510881960),(2028,7600896314764337471503),(2029,911200037070355696843114283038),(2030,15704416362),(2031,1080947480969617441),(2032,86871619936289),(2033,10200997912),(2034,12215058456),(2035,981883686357368922),(2036,8929174500610688868526),(2037,9298086840441269624910),(2038,9298239962829606887517),(2039,264946977058585738679398121486),(2040,626472924476817994559859818664),(2041,66800715464475091397607563),(2042,9298140900131283918875),(2043,8929151952371149709393),(2044,9298212957725321977899),(2045,1089989319807393966),(2046,16107069552),(2047,16242311280),(2048,16242032718),(2049,16242262122),(2050,16912449651),(2051,8412539555311089189032),(2052,5801308950768048777592174132060182),(2053,12322897975829072568334),(2054,911224818389405779267588325390),(2055,12322888955985366671374),(2056,111527207249060129654824974),(2057,279805884750195533073965260814),(2058,1094492921111822426),(2059,86446239585456102966550550),(2060,118209178304679),(2061,1876089),(2062,8043618171440365453447),(2063,8855401009271242760281),(2064,940906973449409311594649436220),(2065,14362574876),(2066,101167351988383),(2067,6789226065828525613202),(2068,8965946382770330919069),(2069,986376289995858059),(2070,824246703410528401),(2071,16644784218),(2072,113810125045899),(2073,73148092724462484783751307),(2074,8634085101539662078048),(2075,67705712670180088998838368),(2076,73148720008353628869181578),(2077,9297861642867312123931),(2078,8043618171438351753274),(2079,708174850526816272957429399599),(2080,981870487519322139),(2081,842273747645841542),(2082,16912449657),(2083,599235522865317664702025842832),(2084,1080943082251624495),(2085,15237573604870793191453),(2086,837753100084658209),(2087,67706302984011993777897615),(2088,842273747310370950),(2089,623996742166607659126263726214),(2090,15827815375332908326944),(2091,96217938993297),(2092,1089987120784138406),(2093,8412701696994047139979),(2094,6936818045460759527558),(2095,842258351797813276),(2096,788214054274711568),(2097,6899798441129537486876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a441cd8cff1305 0x359c13e83090fa6 0x19041a289b716de 0x168c28e895d0996) (w 0x149c6be81bd0932 0x28435089330a12 0x447be8571027e 0x149c28e81bc8a13)) (q (w 0x33fe07b8b6e93c7 0x14242b886a10f16 0x3cde0b78acc8a13 0x7740e481c51ee9) (w 0x3e2e2b8805d0a12 0x1a843c5815b1109 0x13cc3ca4fbd83ce 0x3dd23cac53f0a7a))) (q (q (w 0x14240ee8f8b1f7a 0x7f43e745098ae2 0x142628489dc8ae3 0xc7c46347cf959e) (w 0x2ada7c5c28f075e 0x324c5e44fbd8e16 0x34a468c506582aa 0x279c25087790f1e)) (q (w 0x1b0a68cc1b3177a 0x20242f58d290d06 0x1f344008ab713f6 0x4544eb86ed0faa) (w 0x5541bc8d190226 0x1a0e01e80128bd7 0x1c40fe8f8901a2 0x2ef450684910132)))) (q (q (q (w 0x7f47c446c38366 0x23b4124883b1d9e 0xfb41b586bd06ce 0x1f367d28fab0d42) (w 0x7f47c48683019d 0xb8417b883b00e2 0x3ef404a46839342 0x16b42cd84990942)) (q (w 0x1a0c3e6877f14e6 0x11416280810036 0x3eac350899f128e 0x1a0c3e6459b9f4a) (w 0x279c50687790132 0x3eac361859b146e 0x155c44285eb10c6 0x41942aa85590aba))) (q (q (w 0x114368898302aa 0x234c34f8fa5146a 0x1a844d0899f128e 0x25438586f48b37) (w 0xbd417883b30036 0x27cc51b8e0305ee 0x1cd43e483ed07d2 0x14f43e18a8f13f6)) (q (w 0x26441d409582aa 0x221464b82f70d06 0x2542aa85a30aba 0x27b47d589e30996) (w 0x260c2cd86bb0d7e 0x3dd4469899f1712 0x28d47d28a2d0d42 0x3e2c02282c50b42))))) (q (q (q (q (w 0x25628485a50f9e 0xbdc32e906110c5 0x2bbc4c18cc90aba 0x166e51686a1110a) (w 0x157450781050b55 0x27b4442898303ee 0x1a84469899f1266 0x5740b9859b038a)) (q (w 0x1742d081af02e2 0x166e322895c820b 0x34dc46345eb8932 0x1a0e0b386a11342) (w 0x132c2a084810b35 0x1942240c4070a42 0x30522cdc3ed0d7a 0x25744db90150902))) (q (q (w 0x6d432286430a3a 0x1f2439a8adb151e 0x16b451a8fa50faa 0x294406a4481827e) (w 0x20ec32281fd0836 0x325c0bf82e105ee 0x3e9435d86bf09c2 0x27b40de851d0a3e)) (q (w 0x22a42f584810a4e 0x168408286830d42 0x17402b85090b4a 0x136c3394095812a) (w 0x1e2c69f89e0820b 0xeba04ac0950d42 0x7744374481842e 0x77444e450983ce)))) (q (q (q (w 0x16962c2854e8a4f 0x1a842f5c1dd1151 0x1af650380948d07 0x2212361cf250d05) (w 0x1a843c581e71bae 0x25435e86c30392 0x1b0e0ee87888d7b 0x1a0a37ac50902c6)) (q (w 0x2564ee80950d7a 0x380c35ec64112c9 0x1dfc4e28a731bfe 0x253c4e98cef0886) (w 0xe62385c2eb135e 0x25943b486411f26 0x29e41f584990ef2 0xbac1db855d0296))) (q (q (w 0x2a123c4c93b120a 0x404c3e6c5d70bb2 0x2ac25189650f9f 0x46c0e388430102) (w 0x35bc3e1480185d6 0x10ec3f3853f0bba 0x327c20a84af091e 0x15c408781ab0aaa)) (q (w 0x3b54421808100e2 0x3e4c3b18cb11de2 0x26f44d88345138a 0x444e5890505d6) (w 0x24ec0aa88c713c2 0x223440088b10c82 0x241449d870b0f12 0x4032257c9cb137a)))))) (q (q (q (q (q (w 0x24c3988b070f3a 0x2dba2b8c499190a 0x1de43b483970612 0x259425783b107d6) (w 0x200445881550ae2 0x26f4482893b05d6 0x3df44c58789111a 0x231c5c480951396)) (q (w 0x2fe446344af93c2 0x12bc3f3c7ab13c2 0x20067c584af812a 0x2c6c14382490029) (w 0x231c58282f316f6 0x2544d888010f56 0x3eb41f44801895e 0x262c832893a9013))) (q (q (w 0xecc50948ed9162 0x2c1c1f58651076a 0x277632284ae93af 0x28365478cab0a39) (w 0x2712507ce030f92 0x10ec21f80690526 0x147403884cb0a82 0x201c3e48843151e)) (q (w 0x1cc2149c9650b5a 0x201e4f3877913ae 0x275e2988d291d3d 0x147c06a842d0835) (w 0x1c44eb886b03fa 0x201c17082f71086 0x253c47189e70ef2 0x259424c89bd135e)))) (q (q (q (w 0x1be4089853493af 0x107c39d878f0f6e 0x28dc048851f0836 0x238c14989d713ea) (w 0x1ab402289af129e 0x155c2ac8499137a 0x554507855d111a 0x2b3c45889dd12ca)) (q (w 0x200449d89e1095e 0xa4e04a898b1396 0x28dc42182f7100d 0x155c14980810132) (w 0x12640aa8a0f0ab2 0x238c4c589dd12ca 0x26f44e589af129e 0x2b3c45888011276))) (q (q (w 0x2e2404a84af13c2 0x2543f389e1118e 0x12be36f8d0e8527 0x1f0c48289fb1db9) (w 0x132c34e853d1a6e 0x26c45c38ba11776 0x1b7e74d83b1063e 0x19043dbca0f12c9)) (q (w 0x231c36f83450fcf 0x22344c5855d13c2 0x272c0b8816702f2 0xa4c031813f012a) (w 0x1d1432289648dbf 0x24ec0ae888d0f12 0x2b7c60c8c208f13 0x44c4fa872d152a))))) (q (q (q (q (w 0x21ac296878f0df2 0x11ec31a826b03fa 0x123c20a8c9f080a 0x238c248849f0942) (w 0x272c4d889af129e 0x2414458898b1276 0x2dbc38085c488f7 0x259423d85ab0faa)) (q (w 0x15c43b1808f1086 0xbac3858ed51dae 0x15c03289051f26 0x22c41a288c700ba) (w 0x27143c488ed02fe 0x26f409f893b1316 0x1144e5829313c2 0x1eda0bfc0950dbe))) (q (q (w 0x27844c5817f0c8a 0x2544e58293027e 0xa4c4f0813f0fce 0x5fe04a898b1396) (w 0x1d4c3bc8f690591 0xc24610876d0ed2 0x24147c982eb16de 0x22340ae88b11276)) (q (w 0x262c0bf89c50aba 0x2544e582930dbe 0x15044058dd288f7 0x147c26584070ae3) (w 0x262c21f84990a3a 0x271423d864512ca 0xa4c4e589e1027e 0x201c642447b812a)))) (q (q (q (w 0xbac32089650932 0x24ec4d7894f11c6 0x24122e2c8b11316 0x57423d85c50c86) (w 0x155c2ae8559111a 0x1b7c4de898b02fe 0x5fe04a89cb0526 0x231a23dc2eb165d)) (q (w 0x5fe4f0817f1712 0x2540bf8cff0f55 0x16fc33a45c58526 0x3e407b85c5118e) (w 0x254149817f0f56 0x375c08d87aa82ff 0x77444688431162 0x5fc0e481e703de))) (q (q (w 0xfec7304095812a 0x28540bfc51d09de 0x440e38acf0156 0xebc1478a148527) (w 0x2b322e2c8c7063e 0x25431f8635a0a2 0xee465d45c58b8a 0x2a0a385c55b0dbf)) (q (w 0x20441d849b05d2 0x22a444281c70236 0x132c21f82111a62 0xd4431e851d12ba) (w 0x1e2613e865b012a 0x2bbc820855d1dd9 0x8444548b13110a 0x18f44f6895d087e))))))) (q (q (q (q (q (q (w 0x1a844db827d0f12 0xd4405089e1145a 0x196c2e280950b42 0x18ec04a863f118e) (w 0x2c8433a45c5812a 0x2fe456647898642 0x17143dbc8c713c2 0x86466245c5948e)) (q (w 0x2006218841a8fcf 0x414a403c0fb06c5 0x1b7c4df480b9a1e 0x28d236fca2d0d42) (w 0x17162e288c71712 0x3cda476c63f16dd 0xc7c47649d782e6 0x2a4a4eec8c7012a))) (q (q (w 0x14741cd843f0996 0x2dbc31e830912ba 0x28b435089b704fa 0x27842e2813f012a) (w 0x17164ee8a470142 0x1a8436f8fb51305 0x25431f85c48dbf 0x3dc07c86748b8b)) (q (w 0x27b65c489e093bb 0x25431d88c70b8a 0x7bc0f6881e8b8b 0x283e0e481c093eb) (w 0x284e0b881e720c5 0x1bd253cc0a50389 0x171237ac50902ce 0x1dac5664a07940e)))) (q (q (q (w 0x281c34181c91e4a 0x28c0ab4a858b8a 0x724713815b038a 0x2a142e28a070d06) (w 0x1a0e0ee88a68b8b 0x30aa149c293095d 0x3e4c4b284350936 0xa4c31d863d138a)) (q (w 0x25442182e9118e 0x171448287ab1316 0x12be04b81c68527 0x2b3c2e287ab0526) (w 0x3172149c5c50f56 0x2396463832111ca 0xa4e14980110f6d 0x1ede6ef805f038d))) (q (q (w 0xa4c503c9ed118d 0x25947e9888c8527 0x27141d4863d07a6 0x1eac4058bdd063e) (w 0xb941978d349017 0xe646108541054e 0x27147c9843f147a 0x24c49d8155135e)) (q (w 0x2b7c3a9863b120a 0x32143968731152a 0x202c49d863d12ca 0x77404a83511316) (w 0x171448282931162 0x231c4f688c70cb6 0xa9e31f80948527 0xe5a149c8e50526))))) (q (q (q (q (w 0x1dfc3b783e918be 0x25431f8292865f 0x202e0fa81828527 0x239613e8a5d1ac1) (w 0x40c24f6ce771a15 0xa3c1d74a5d82e6 0x4163458104950b 0x1472345c68716d5)) (q (w 0x139433a44db89b6 0xf646f74a938642 0x2bbc1bc8e22960b 0x251c43189b71266) (w 0x37041c74b2f91a6 0x440bc8d7e982b 0x30ae226854a9833 0x2b3262ec5030269))) (q (q (w 0x71c2a884e300c2 0x106a62fc9d70a3a 0xbac3a74cc5885e 0x30ac5d64cc9944e) (w 0xc7c0b88ac49857 0x184c4704ac59c8a 0x30662288c1899ff 0x602020c0411e91)) (q (w 0x12a625884a917ce 0x138457c823b0809 0x343e20a8aa08477 0x357268cce8d16d5) (w 0x78c40f4d31893a 0xffc26f8bac9a6b 0x77c0f488209a7f 0x34d669a88469adf)))) (q (q (q (w 0x35fe41f81e910cd 0x146a6ffc2f70ddd 0xf1c5a2451b882e 0xdac33b8a6a9c47) (w 0x19c2713c6cf0d8e 0x2da63658b9716d2 0x8e4119838b1605 0x20a478e891c8467)) (q (w 0x388c49e4e8d921a 0x3a7e43b8935126e 0x3cd276bc1f90b65 0x1e426b8c6851ae2) (w 0x16ca778c16d02e2 0x14145b54f259a4e 0xf1c6ff4f378192 0x3d2637e83e69bff))) (q (q (w 0x2e127b4c0f5021d 0x19ac0184f7d82e2 0x4ec1a581108063 0xee47764f8b826a) (w 0x34d66b78d349f5b 0x259c4c68ff91879 0x263261ec9c7108a 0x3ed64e389671c32)) (q (w 0x11527ded03b1319 0x3dc4484445588da 0x403681089849ee3 0x405621f827d1505) (w 0x2b7c7da853d2019 0x24c4b350219026 0x1ea412e8738a077 0x33bc68f829f0b96)))))) (q (q (q (q (q (w 0xfa436b84f309ae 0x2614642895e8e73 0x348c3bc827d13ce 0x3b439c47a987d6) (w 0x7640e788208e73 0x41860aa853ca0a7 0x38627d0cfa112c9 0x55421f80870e9a)) (q (w 0x256c45389a51072 0x12445ba84c31302 0x1e663cc8b4a8e9b 0x147c832cd4b0835) (w 0xd62834c1c720cf 0x41ae4af890d04fa 0x228a836c27d1da9 0x74e0eb885d03a6))) (q (q (w 0x75e48d86af136d 0x2652293c52712ad 0x7bc417506f83ba 0x7bc419507192ae) (w 0x41d60f7883ca0e7 0x2d1283bc0e51491 0x228c1dc8c311536 0x265c4be89951d8a)) (q (w 0x41ee3e0832ea0f3 0x22aa83ec1dd1141 0x1eec70c507fa0de 0x10fc7688eeca103) (w 0x42160ea8846a107 0x421e0a583bd1dd9 0x7b47f25089887e 0x13cc30d8a4ca117)))) (q (q (q (w 0x1b6412e88db134e 0x347c6768b4515d2 0x10fc29d84cd0772 0x1f2454787d513f6) (w 0x13ce2d487cb1026 0x22b2806c3b92019 0x22f27acc9871eb2 0x7045e88daf02b6)) (q (w 0x72482681ef1056 0x3a7c54d8c0ca09b 0x3a7e49e893510ee 0x3fc40686af05dd) (w 0x1ca43808d611a52 0x132c53787c313f6 0x14744ae8857105e 0x379c0e481f903f6))) (q (q (w 0x196c2aa887b09b6 0x259c1dc895512b2 0x349c0fa8a8081ff 0x3fe4ad80ff05df) (w 0x9f48438e251041 0x2712846c3b9087e 0x18fc0504a1d943a 0x29bc3dd8d7aa11f)) (q (w 0x42368468887107a 0x3892848c27d2111 0x425613e90938772 0x423484bc9851066) (w 0x7240fd851d0996 0x3fc2aa84db1bce 0x3bb2846c63f0142 0x3ef47fc843f15da))))) (q (q (q (q (w 0x155484689c7131a 0xe4431f80a101fe 0x35dc2ee89a0a11b 0x20e41848bb90112) (w 0x1a7413e84cb0772 0x26d457c80c90986 0x8e42e68981134a 0x42340fa82ef0b6e)) (q (w 0x18fc05080ff0aaa 0x19dc62a40ff8c76 0xef46768a6b0ef2 0x132c35c83029073) (w 0xc0a4d2c9650a3a 0x269436586771926 0x3d740e7883906d6 0x259c4aa889d10f6))) (q (q (w 0x269613e90829073 0x3b0464283091189 0x22ac4438093039e 0x423c1dc8ed1134a) (w 0x221e07f85551072 0x3afa462c9a5211d 0x3af40498b0d152e 0x261443f81cf211e)) (q (w 0x3fc41c88871142 0x2bb446248878aaa 0x221c4c68555138e 0x18ec07f85551072) (w 0x9f45c18d229073 0x255444e895f02aa 0x208a443c0a112ce 0xee47768e2502aa)))) (q (q (q (w 0x1ea2462c27d087e 0x20f40aa83b905d2 0x1ea684b88c51156 0x3fe442282e91da9) (w 0x221c3d4898d1166 0x2840e482011b26 0x15543a6863f0b6e 0x27aa3a6c5890722)) (q (w 0x24423d4cedf022e 0x2aa462948878d5e 0x3fc31d874c918b 0xba411240ff9072) (w 0x7cc42b882f0cba 0xee449f895903e2 0x89638582248cbb 0x46c06a8d4b1185))) (q (q (w 0x165423984791706 0x2fe42cc8de50aee 0xfec2ca474d85c2 0x1d34112483987f2) (w 0x192432d85550cba 0x256407f89570b32 0x18fc0508955127e 0x40b43a6906a8cbb)) (q (w 0x28432e81c920e2 0x197607f8bf90c7e 0x41a23a6c27d1c49 0x3fc41c8599032a) (w 0x180c616853a93d7 0x1da421f827d1446 0x89254bc81d151e 0x172c54b89951292)))))))) (q (q (q (q (q (q (q (w 0x1de43bd88130dae 0x2aa61dc865b19de 0x7146228d4b0171 0x2be483380d495f3) (w 0x2843248aa905c2 0x35344654aa98c7e 0x9f471288330236 0x11cc23c8aa9130a)) (q (w 0x27ac6f285770b2a 0x2fe441c85990aaa 0x18fc050865d01fe 0x41d44ca49eb8772) (w 0x3bb409f81c09553 0x1f1a57cc43f04fa 0x7b408d88651b5e 0x155457c89951552))) (q (q (w 0x197407f8bf90b32 0x7241dc863f0142 0xb841ac465d93d6 0xd6483280d486b3) (w 0x24442ca847308f2 0x1474816851f09fe 0x25f44c2907304fa 0x20e44f581c90cba)) (q (w 0x18fc05080ff17f2 0x2246e885aa86b3 0x7a441a465d8936 0xd624f5c9f510ba) (w 0xba461e43598c76 0x27d61c88e5b108a 0x2aa60f9902d1b65 0x26745fc859913ea)))) (q (q (q (w 0xd6431f80a101fe 0xb1c51b43598c76 0x41843e187c10e6a 0x1c045c04af982aa) (w 0x1de43e18b0d99da 0x1abc17282e30a76 0x89421f827d152e 0x226c44e88ab1152)) (q (w 0x132c57c88a3114a 0x155431f851d0142 0x3fc1ac86490cb6 0xccc52f42258772) (w 0x125c27b88030672 0x206c2d585a90dae 0x2c3254bc3b90faa 0xb8c3578a9713f6))) (q (q (w 0x9f40498b2905ca 0x165422e863f0142 0x32ec1a289830aee 0x25fc450898512aa) (w 0xee4112897d1286 0x3fc1ac865b0aaa 0x2a5e642908e844b 0x3864586c7c30e6a)) (q (w 0xa420d4b8382aa 0x3f841c2851f0276 0x7244518f751b62 0x10fc13e8eec985b) (w 0x284616906f02aa 0x20e42aa83b90c7e 0x3fc1ac82250a4e 0x30f683e897c985b))))) (q (q (q (q (w 0xd6407f8225185a 0x1dec3b488c4844b 0x18ec11248c58ef2 0x2b5483d8e18844b) (w 0x28256ac155132a 0x23e48304c2d8126 0x1ef464248f982aa 0x2c347da47bd9c32)) (q (w 0x22cc4c6815503ba 0x2c362aa899d12ce 0x2c325ffc5f117fd 0x8941ac80ff0c76) (w 0x8961dc8f5a81ff 0x37cc834901d0835 0x57456643598a3e 0x7d40e281c11a96))) (q (q (w 0x1b5a622c359161b 0x3532475c39711d6 0x41a420d8c53832a 0x1ae46764c558a3e) (w 0x390c4fd81cf0606 0x13945378c450f86 0x14744f288850996 0x1ae635083910aaa)) (q (w 0x19f4506ca0d1021 0x5544698947133e 0x107c7218155118a 0x26845fc8d27188a) (w 0x26e41c8855513ca 0xee407f86a10d72 0x97409387328d73 0x6346778d1f0c3e)))) (q (q (q (w 0x73c5f1901719da 0x22c439a87291022 0x29bc62287c3151e 0x132c2728351118a) (w 0x223428e89e50296 0x3fc4e583910aaa 0x41da399c6b90772 0x33b467789f304ba)) (q (w 0x210c759886a9977 0xccc65d81d903aa 0x1f0c39a8701072e 0x196c28e84cb20c2) (w 0x23141a889b1135e 0xcce2aa83b902aa 0xc242658cc70ce5 0x1c0454783970a7a))) (q (q (w 0xccc36b881b1022 0x16241dc85550c3e 0x283436c433382aa 0x311445881550666) (w 0xee439989e517f2 0xe442aa86b91396 0x2fe4816433381fe 0x7bc0e485eb1076)) (q (w 0x279435089930dbe 0x314c04a46b98722 0x1f2c70146dfa0d2 0x22c47b681dd0e67) (w 0x25944e589e50dbe 0x166441c86b91336 0x40bc07f85550666 0x1ae60e485b68667)))))) (q (q (q (q (q (w 0x1b7e1b5843319da 0x40841cc8739072d 0x380c3ea87cb0e02 0x1e9a39cce0314ce) (w 0x14ec2d58a0d892e 0x1de43bf8a8f14e6 0x347c12e8a4c988b 0x13dc6228ced19de)) (q (w 0x186430d843f09e6 0x283227bc6d90dae 0x14ec2d584f10926 0x204440c8a8f14e6) (w 0x13ce21f84f309ee 0x13cc38080e5072d 0x7743e1872d13e6 0x22b47ac81551eda))) (q (q (w 0x13ce32d88db134e 0x5540ee88c50e71 0x196c46b89c11156 0x7d421685b689ef) (w 0x18661ac851f1a4e 0x2a3c29d843f03ad 0x186230dc6d71022 0xccc064873997f2)) (q (w 0x29442db4a0d8722 0x41841848e64988b 0x5543808a8f072e 0x89444e881b1022) (w 0x1c0440888ea844b 0x554475c7c3151e 0x314e38188ad1eb2 0x22ac0aa88eb20c1)))) (q (q (q (w 0x89428e84cb18a6 0x283407f8555068a 0x132c33b8302844b 0x37cc43d851d16d6) (w 0x1b7c36348eb8192 0x324c83046df8d96 0x1b5c4088a8f18a7 0x23ac69386df0cee)) (q (w 0x155444e8155118a 0x283419980c901fe 0x14746328b6a91d7 0x3242aa8df31da2) (w 0x22b478e882298cb 0x16dc58381550402 0x178c219877d118a 0x16da36fc6c70dbe))) (q (q (w 0x391c216836b1a26 0x3a2c2db4cbb8a32 0x33bc1f381c906d6 0x22b432180a105d6) (w 0x2a3c65d84cb20c2 0x1b5c40d881113f6 0x349c2aa86df0cee 0x8944758c650192)) (q (w 0x896506833301fe 0x1b7e30a8fcf1c31 0x892475c1c91889 0xbdc41d42258772) (w 0x319641c8c54941b 0x35265dc2250b32 0x215c0fe81370342 0x204096882f0922))))) (q (q (q (q (w 0x3c9c2d5836b05c2 0x33bc51c89f30b52 0x231439687cb19da 0x149c1dc81551eda) (w 0x15544ab8961113a 0x17f42ed85ea918b 0x2b6c40e8e031ba6 0x185424c881119ee)) (q (w 0x13dc21f84f3168a 0x13ce359850b20f2 0x28fc17585d90ca1 0x190c13984990142) (w 0x184445488ad1146 0x1554265866920c2 0x1d5c5478b070a3a 0x204440b847708da))) (q (q (w 0x141436b85951036 0x166446284f30cee 0x3fc19982251976 0x3245b544f38aaa) (w 0x20e419984f309ef 0x3862112c0ff044a 0x892279cb451536 0x2a547a942258772)) (q (w 0x22b254dc72d118b 0x30a41b04cbb9bea 0xdac35786cf1222 0x379c71b81c914d6) (w 0x13dc345851d0cee 0x26041c885551be6 0x8944c183b901fe 0x175c53e43618666)))) (q (q (q (w 0x33bc6018cf78ef2 0x20cc04382f7093a 0x7240fa82011142 0x19dc63383e69807) (w 0x20cc363836b05ee 0x16dc25c84331d16 0xd842c48d271806 0x25544c083330aaa)) (q (w 0x260c1dc80ff130e 0x190c0504333844a 0x33bc80682eb06c3 0x1f543e589fb1026) (w 0x3092601c9870b56 0x147c20d8c259a96 0x300c0e490731abe 0x13fc2ca847308f2))) (q (q (w 0x126441c85550a3a 0x261c4aa833312fa 0x30c2112c0ff044a 0x282199c1dd180e) (w 0x106c57c8c039a36 0x379c28f88b30392 0x1abc184892306b2 0x29bc3e18701072e)) (q (w 0x147426584e509fe 0x37cc4478fbd15da 0x26fc4c683910aaa 0x1a844e94c07844a) (w 0xe4439c4c31937e 0x2b9a39cc225136a 0x724100884505ee 0xbdc0ec8ae69a27))))))) (q (q (q (q (q (q (w 0x344c2db84b9108a 0x301c2c487391166 0x27344c68967136a 0x162611289bf01fe) (w 0x132c62a8c091165 0x20e44ce851d0932 0x26342aa85890b32 0x3fc11289cd12ce)) (q (w 0x8960e7908481ff 0x2ba22c4d01b1361 0x40d44cb47399022 0x301e549902c936b) (w 0x712604cdd72059 0xd82689c1c7032a 0x1c1c3ee4d77990a 0x261a037cee100de))) (q (q (w 0x2702383c9550932 0x10fc5da4dd19eb2 0x25f464288a29beb 0x20ec1748b2e9c87) (w 0xedc7124b2f937a 0x1a844468f931086 0xd441c880a1165e 0x1a844464b2f93ca)) (q (w 0x396e57783b71c8f 0x1f044f28391065e 0x40bc76fc53d1ccb 0x105c5668acf027e) (w 0x132c4f28b2f0a3e 0x7240fd8fa10a3a 0x2cbe6228bf90cb6 0x15545978a511dd5)))) (q (q (q (w 0xe442c78aa71542 0x38644e24b2f81fe 0x1d4c00086a11316 0x1cc454a8adf167a) (w 0x2840498ebf0e5a 0x3dd41a8863f1d7a 0x399470c400193ca 0x3dd475e8a1d205e)) (q (w 0x80c2db4e659f42 0xaf43724ebf897e 0x2cbc4758e649ea7 0x163c5538aa10aaa) (w 0x147a475c0ff0722 0x2cbe83481831f3a 0xd143b1859707f2 0x31e2732c39117f2))) (q (q (w 0x344c21f851f0102 0x3e848178555143a 0x3fc732851d0996 0xedc1974e6591d6) (w 0x52c1db8eec9eb3 0x2204762827d1eb7 0x35f47954f5d932a 0x2554798887a9afb)) (q (w 0x14742658af89e57 0x149c1db863f0142 0x423a57cc87b113a 0x2be400085091eba) (w 0x23ac32d8555205e 0xedc56a40019cca 0xfa256ac8811146 0x22244e583b70d7e))))) (q (q (q (q (w 0x2a3c4fd87c91c06 0x132c29e8bc90f86 0x2b567688ad50a3a 0x142444081cf1145) (w 0x2be456a8fa095f3 0x29cc1978f4a95ab 0x261c1db8ebd1c06 0x255443f897d1142)) (q (w 0x15540008af915aa 0x1ef2000ce6511d6 0x2847ba8a1d02aa 0x39947d085550c7e) (w 0x4d40cc82928f7b 0x327c28f803f082e 0x27e47f089e50d06 0x3fc3de81c91482))) (q (q (w 0x40bc0008e6511d6 0x264c4ec89b88003 0x1e7420389db0d42 0x10fc70c87bf0a3e) (w 0x3e847ba8a1d02aa 0x7744fc42938aaa 0x23ac14946839eea 0x681780011cca)) (q (w 0x3dd2149c1070269 0x391c82047bd83ba 0x14742658edf0296 0xe4472d48eb8aaa) (w 0x2b562c789f893b7 0x23ae81780ff11d6 0x2cba68ac3f91a29 0x34541c88b2f97f2)))) (q (q (q (w 0x3b7a723c8eb0b42 0x132c723902f1da2 0x252723c5550a3a 0x2794689863b1a96) (w 0x227424c88ac9cb7 0x336c31d80949ccb 0x391c4f28589193e 0x23ae475800101fe)) (q (w 0xe444fc8aa71541 0x2a9c6228d14954f 0x2b5447581c901fe 0x34545974aa781fe) (w 0x16841c888eb0a12 0x45538e5b154e 0x64758aa70f7a 0x1b1c06488dd1541))) (q (q (w 0x269445545098d0a 0x364c76088a1113a 0x81c05082b9178a 0xec41c2863f07b2) (w 0x18e41a0847308f2 0x13942cb8d6b0612 0x147427b87630ce2 0x2e5c55f8555068a)) (q (w 0x142468a8b2f0d0a 0x2be41c880ff0002 0x14241c88d15165e 0x327a31cc0ff0002) (w 0x32431c87bd91ba 0x3fc00086850d8e 0x345431d84f68c73 0x1ef4342850911d7)))))) (q (q (q (q (q (w 0x1a1436380c90c72 0x2ee2000c0ff0002 0x29cc19740ff84fa 0x1ef624c8fde8c73) (w 0x26965c3831f198d 0x4516834513ca 0x2b5627f851c954f 0x3df440f4aa7954e)) (q (w 0x2cbe0ef81e3109a 0x1e4c82f8b851add 0x2cbe0d78b2f108e 0x2ee642481df10dd) (w 0x2f160e2809d1a69 0x2ee2597cabd165e 0x45164225844a 0x2dec6e38a149773))) (q (q (w 0x2ee432189e5198f 0x73c4474d6f954e 0x19dc60f86ca9c8f 0x2a3c4fd88110dae) (w 0x10fc1e3853b0f86 0x249c49a893d10ee 0x31a44144c1f9256 0x122404488451042)) (q (w 0x36547f281d7087e 0x1efc20389fb0f3a 0x4fc29e851f0f86 0x12dc5b4866b0caa) (w 0x72431f81f903f6 0x2da61a28d490996 0x1e74634ccb50911 0x24c21f853b0f7e)))) (q (q (q (w 0x2da46d88d9503ae 0x147426584db1bce 0x331c7cd863f096e 0x14742658c1f0c7e) (w 0x426d8de70392 0x37cc2cc8d6f0aaa 0x249c74f889896d3 0x37fe24e8dfe983f)) (q (w 0x24f443b89371056 0x2b3272dc927126a 0x2dc43bd4e9f958a 0x3b065448edc96e3) (w 0x1b4c6cf861503ad 0x106c4088d1b1b66 0x4fc29e851f151e 0x396e0fd8e5b0caa))) (q (q (w 0x307c32a8f7b1cc1 0x132c27b86771cb6 0x19ac34486470a3a 0x395260fc51d09ee) (w 0x216c45081b3024e 0x37fc419820303f6 0x1ca432a813f031a 0x388c1e3881b0e6a)) (q (w 0x24ac43f8985130e 0x19ac60f8955131a 0x13dc28e86770d12 0x37cc00085550392) (w 0x49e5b485991ade 0x379a43fc0c90d15 0x37cc5b4887f024e 0x18ec093c5991ade))))) (q (q (q (q (w 0x20ec120882890ff 0xf1c7128a1916d3 0x307e5a18d951ee6 0x1d3a1acccc706b1) (w 0x211412088b50112 0x26fc4e6892310da 0x2d0c1ac8c1f12ce 0x12dc0e481f903f6)) (q (w 0x3b72120cdf30b32 0xc0c1e388ad18ce 0xa540be865486b3 0x21dc1ac893c8e9f) (w 0x1554120874f1256 0x12dc13981c90002 0x18443218df30b32 0x19dc344866b0cd2))) (q (q (w 0x379c23b887f09ee 0x132c27288950b3a 0x324093851d15aa 0x49e6f985991ade) (w 0x1972120c0a900d1 0x20ac4968359887e 0x12de49389350142 0x166618d828711a1)) (q (w 0x3aa2cec60711ed 0x14ec70c80490106 0x1f2456d8a8f090a 0x12621f849b0b56) (w 0x20e1d585990751 0x3ae17f83010819 0x31e22ccca431751 0x1d3e28e851f0996)))) (q (q (q (w 0x2f5c0318163042d 0x413444c487f9d36 0x1d3a44ac92d03ba 0x155417788f79fb2) (w 0x2422177c9271262 0x12dc0f986af180e 0x155444a8933068a 0x28421f82ef11ee)) (q (w 0x42aa8927126a 0xea2177c63f024e 0x36d4363819f1d1e 0x349c5ba85ef1502) (w 0x319425bc58d0192 0xd142bb8aa705de 0x24c3a7458d824e 0x36540eb843f1b62))) (q (q (w 0x18fc2c685550142 0x365c0ee8db08b1b 0xbbc663858c912b 0x57c58942ef8c7e) (w 0xe9c15886588b1b 0x3f9c68583cf0d8a 0x244418f8b8717fe 0x165423984770d5e)) (q (w 0x260c8178d49096e 0xd142bb82ef1256 0x86a177c1270002 0x46c42644b782c6) (w 0x307e24c89c0980f 0x1fd470183e51695 0x12643f4881d14e6 0x9060af824087cb))))))))) (q (q (q (q (q (q (q (q (w 0x290c0b18217074d 0x12da2cec6070b3a 0x10fc60f44b782ce 0x2672303c489090e) (w 0x3b744e649b5936a 0x12646548b4a983f 0x24b4050843f05d6 0x249c49a893d126e)) (q (w 0x59c0b188c298cb 0x31e67608b4498cf 0x3bfa654c11717b5 0x171c19a82ad06aa) (w 0x3c0c7968ec71dba 0x71a6dac20d05d6 0x57c6ed4df382be 0x1b4c33b8af29cb7))) (q (q (w 0x132c29d8a8f1022 0x39862aa8d270a3a 0x3762747c6af1211 0x6bc689904d0092) (w 0x249445d81870aaa 0x27642ed8df48093 0x380c3e48adb103a 0x2a4c024889903ba)) (q (w 0x10fc2aa8c651d1e 0x24f449b8927126a 0x10fc30a8e61125a 0x24d449e89371266) (w 0x1261a28931124e 0x319c323828f16fd 0x365466d8a931186 0x336c2ce4c65868a)))) (q (q (q (w 0x19dc265861a9a27 0x10cc21686c70a32 0x344c1d8819f0b6e 0x36cc0648d270aaa) (w 0x3246938c650c8e 0xbbc55380010092 0xa3c10b461b824e 0x191c0cd8b7f18cb)) (q (w 0xd1466d8a9310fe 0x1240648d270c36 0x49c1778001154e 0x147433584f68c37) (w 0x90614782409a27 0x67c5218abd0901 0x57c72d859d0482 0x16ac2eb85ea8483))) (q (q (w 0x1e743e48dd30c96 0x2a3c30a8499160e 0x10fc29d8d9f0f7e 0x36cc2658d9703ae) (w 0x11e422a82410a3a 0xd142bb85951b2a 0x2a9c00080490c36 0x191c2aa812705de)) (q (w 0x31941d7424185de 0xc7c68d887f0336 0xd14549864708ab 0xbbc55380490482) (w 0x1152024c001024e 0x260c09388871526 0xd1400080491256 0x380a024c2ef0c8e))))) (q (q (q (q (w 0x183c34e424183ba 0xbbe1d483af0796 0x24744898241112d 0x100c2ca4241921a) (w 0x66c74d44018802 0x2b544d282ef0c1e 0xbbe18f8049024e 0x115627f85051ce9)) (q (w 0x36a223cc0011ee1 0xc428e448183ea 0x6541d583a90c1e 0x3246938c45033e) (w 0x49c0248d6f08f2 0x20ac24e87ce8063 0x29442db82eb0402 0x24cc493863b126e))) (q (q (w 0x190c0508fd91a4e 0x49c06486190092 0x6560008d6f17f2 0x66c5bf8bdd042d) (w 0x2fe466d819510fe 0x49c0648d270062 0x2802018cd6f0092 0x36d20cacadf1026)) (q (w 0x1abc51f89930bd6 0x1d443e582411b3e 0x36546d981950ef6 0x85c12a8d4b1be6) (w 0x9cc14a828d199e 0x19dc34486690c22 0x13dc68984cb09ca 0x65605085550a3a)))) (q (q (q (w 0x66e28e866909ed 0x9060f6836d1e59 0x35bc093863b0329 0x190c23684770802) (w 0x20e456a859508f2 0x3aaa0cac0490062 0x13fc2828bef172e 0x20e479b85948803)) (q (w 0x186631d80488b2b 0x7741658ac71c05 0x184444c8fd904e6 0x249c2aa819b18aa) (w 0x24dc32180a105d6 0x18642ca847708da 0x35bc0938001125a 0xc601880491072))) (q (q (w 0x6540cdc643198d 0x3e6c018c0310092 0x2a645ee88ca832b 0x26046938bf919b6) (w 0x1d2c14244779256 0x322c39b8757047a 0xdd41b887d50c3e 0x3cb47018ec706d6)) (q (w 0x18ec4c3459585d6 0x2ac442d8d5f0b2a 0x25fc2fb855505de 0x25f418f898d1192) (w 0x11dc32188f512aa 0x44958195024e 0x16da018c0310092 0x208a024c4bf03f6)))))) (q (q (q (q (q (w 0x265a093c86f03c6 0x22c20cac88903ce 0x225a177c99b03ba 0x22aa23bc91303ba) (w 0x413c0e344bf9c2e 0x18fc27b45958382 0x142468a86850c33 0x3b0a30dc03113ca)) (q (w 0x2b5c46885f11c1e 0xf442398647068a 0x35ac2cb86e1079a 0x1a1423c82330802) (w 0x186c01889e50a12 0x2b5c7e48d6a8803 0x1a1423c834515aa 0x3fc22cbc03113ca))) (q (q (w 0xe1c2cb461b9cfe 0x10040648abf172e 0xc44f286850a12 0x1a145798aa0870f) (w 0xe1c6c585cd0803 0x39fa2cbc03113ca 0x35ac1e683d1172e 0x1a1423c859715aa)) (q (w 0xc44f283871b16 0x2ae46078c9e870f 0x11e44f2838707a6 0x372c0be43878062) (w 0x1fcc5eb8e9b00c6 0x11e66f28a93170e 0x165e5eb80631d35 0x2e1c68d87f3159a)))) (q (q (q (w 0x11e418f83450c8e 0x11e65fc83871772 0x2ae42e6ccdb0809 0x11e42c983d310fe) (w 0xe1c0188bb908aa 0x11e64f48edc88ab 0xe1c5dc819b08a9 0x11561e88b168337)) (q (w 0x14ec3e189fb1cb9 0x19bc6b584cb0762 0x21dc0f3834515aa 0x24d421f86850aaa) (w 0x142449689271256 0x142600080310336 0x1a142848af3193d 0x449880310336))) (q (q (w 0x23ac49884008a13 0x66c28480010d0a 0x33e420644018062 0x1a147d48c9f172a) (w 0x428484011262 0x6018819b070e 0xd1422a8ea706c5 0x66c0008149063e)) (q (w 0x49a000c031070e 0x2b5470f4031a0a6 0x273a093c0010a3a 0x247a0cdc6a50d56) (w 0x22c20cdc19b151a 0x324c2a04047808e 0x26244b1843f028e 0x2bc21c3c9bb15fe))))) (q (q (q (q (w 0xdac67d83e90752 0x237407d88070d8e 0x13fc0938c6309de 0x101c6e984910b62) (w 0x258c4c4851f0a3a 0x103631f89c88803 0x2662284c55d1c06 0x24c05085090802)) (q (w 0x1cd43ce87c91aa6 0x1f0c3df8a8f13f6 0x3b2c57f88c7070e 0x26240e789bb030e) (w 0xd24140438792c6 0x1a3c5cb86cb0dce 0x26b43178631080a 0x14265a681268803))) (q (q (w 0x26b44bb85b119d6 0x1a3c20086e28b27 0x2aac660440187f6 0x3b4c02088968c3f) (w 0x192e2b190868083 0x192a39bc02f06cd 0x3f52325c43f04fa 0x3bb2344cc270d12)) (q (w 0x17bc55047cf8296 0x1fce34280c90d8e 0xef644283bd1265 0x38442d883ff191d) (w 0x20e631d863d0192 0x24cc45487fb1109 0x2fb42d8487f90c6 0x232e7798830910f)))) (q (q (q (w 0x3b2a475c087036d 0x3e5c51348f586a2 0x24c1758f9505d6 0x26061e386d69263) (w 0x23aa4d2c2870585 0x3c6c1f64a018e6a 0x2a6665a8486951b 0x2622553c0710349)) (q (w 0xbdc5324aab8ab6 0x29445504ac7810e 0x2bc64d685b30b6e 0xdac2f1878107cd) (w 0x1e0617586cb0d8e 0x2bfe29685310f1d 0x2f3a1c5c34d0715 0x156c445898903e6))) (q (q (w 0x3b243a74b958ada 0x18fc21f82ff1206 0x26244b189c30cb2 0x15e431e863b0bde) (w 0x26b42d885551542 0x2b841bf82810c62 0x23d448f8f7717fe 0x2dd42d784009773)) (q (w 0x3ddc4d68af11772 0x2dd460b851c8803 0x164a578cf77135a 0x1ab42008af10c7a) (w 0x15e42d844019376 0x6047398b6a8b27 0x12b620089ad095a 0x2bc64d68aa11a31))))))) (q (q (q (q (q (q (w 0x100425685b1168e 0x2ee632280a0895b 0x1bea256c4ad1eed 0x2bd419a83c306ea) (w 0x14c52a4bcf94ca 0x50437c8407171a 0x2f3c08a81130a3e 0x12e442040538126)) (q (w 0x147424885012026 0x1b2c36788870bc6 0x26ec20089c9135a 0x12b44b180931eee) (w 0x2d744e14bcf915e 0x122432685f90876 0x75456d8b071652 0x1de43be82b3057e))) (q (q (w 0xa0443485d90bbe 0xe0c1c28ead07ce 0xbac5e7836b06fe 0x272447a891f0126) (w 0x12b44b188af0802 0x2bc25e7c3b11376 0x12442d88cfb15e6 0x100428f8407090e)) (q (w 0x2b6c7bb84ad12c6 0x21a40ea83e90ef2 0x22bc47a891f070a 0x2102579c36b0762) (w 0x106c216808701a6 0xb7c127826d0a3e 0xacc15e8af30102 0xe0c1c282810572)))) (q (q (q (w 0x12b44b188af06fe 0x247c5e780a11eee 0x386c2fa4af391ea 0x2bcc36788870866) (w 0x23d448f8bcf0142 0x11d46fc48878802 0x26b47458b61080a 0x2f3e46e8af095e7)) (q (w 0x14742808af30b62 0x3ddc20086cb0d9e 0x2f3c7bb4887910e 0x27a46a94af38802) (w 0x190c4818093144e 0x262444583871386 0x2bcc67485790b1e 0x258c20089c9135a))) (q (q (w 0x21a40ea836b095a 0x23d448f8887070a 0x33dc64b4387915e 0x210404382f707da) (w 0x14745b585010972 0xe1c2d8849114a2 0xdac1c2886903aa 0x258c4dd8f77110e)) (q (w 0x247c4d688af095a 0xe1e20089c911ea 0xbc277817519c1 0x604834841b01f2) (w 0x26b45288b6b0a02 0x247c28e851f0802 0x12b67bb838711ea 0xbdc624836b13f9))))) (q (q (q (q (w 0x210474489630d9e 0x7240fd8b4711ba 0x16c42db8af118c6 0x27247bb851d095a) (w 0xcba1c3c3870802 0x23cc6b044018dfe 0x2b6c54c44ad828a 0xe1e1c388c6910f)) (q (w 0x262218ac31506c5 0x9b406948f39596 0xdfc1c2828100e6 0x81a4fec8f5123e) (w 0x1e9a578c0d300f6 0x25da278c4f10a1a 0x1436265850d0a3a 0x128c7fb863d1391))) (q (q (w 0x14f454787c90b56 0x2f41c389990a1a 0x16ac234864e8f4f 0x2bce24f87c90fea) (w 0x6d400f80e30245 0x17d25e7c1b7059a 0x140428186cd19ae 0x21044b18415080a)) (q (w 0x28145e780850126 0xfdc22e8af313ce 0x147c3da87b90e2e 0x4941c285350a3a) (w 0x25dc4a689ab135a 0x23d448f81dd1416 0x19241c38999115e 0x30a43674bcf8d66)))) (q (q (q (w 0x3a1c27b4bed86ce 0x157429e4bef965a 0x5e40b389891116 0x2fb41c18bef027e) (w 0x41445b7878d0626 0x2bdc1c38999058a 0x26b454788f5123e 0x147c20a851d0996)) (q (w 0x2fb6457809312c6 0x1bb478381130365 0x1404202845d156e 0x10545f6893909ee) (w 0x26ac4d6851d0a3e 0x26640ee88df129a 0x22c0478869070e 0x279c457809312c6))) (q (q (w 0x1932607c9770c92 0xdd411382ad16ca 0x3b743c1836b06e2 0x1de43fa8af3144e) (w 0x266446f894d1356 0x127c5844c45870e 0x1f6c55b877d1dc2 0x4b402786ed07da)) (q (w 0x6d41658113022a 0x281460781b7059a 0x2f3c4348c4513ce 0x237c4a689ab0d66) (w 0x266445781dd1416 0xfda3edc8c7070e 0x17bc3dc850116c6 0x1b3c29a86cb0a3a)))))) (q (q (q (q (q (w 0x2c263598125070a 0x1b3c36585ef18e5 0x14ec22f85aa96c7 0x124c4434bcf8ab2) (w 0x101420a89630126 0x29cc5e7898909b2 0xfb43bc877f151e 0x26b422e8b6306d6)) (q (w 0x147c1c3899903ba 0x121a5e7c51d0996 0x18f44b14c0f8126 0x101c56d8c0f188b) (w 0x25dc3ed89c90a3e 0xa0262aca0b115e 0x1bec4e88691053a 0xdc41ba8bf50d96))) (q (q (w 0x26ac1f683eb06d6 0xbfc7fb469191be 0x3a1c31886590c7a 0x2eaa639c4910d8a) (w 0x129c05e903f143e 0x18c41ef888b00a6 0x237c4a689ab135a 0x2ffc348877913ce)) (q (w 0x23d448f88af03ba 0x1b1c2f783871332 0x9fc37640539392 0x3b9c1658113022a) (w 0x17e41654c8f810a 0x323c25380930912 0x14c4e8833d0c46 0xdfc140829d18e6)))) (q (q (q (w 0x168c529836706d6 0x281456d8c551026 0x1e8c34887790ef6 0x2adc39d878f0fde) (w 0x147c2038bcf0f06 0x22bc0ee88df0a3a 0x21a45ff86b31332 0x1f6c4e488c71612)) (q (w 0xe1c5058977058a 0x26ac4a688f5123e 0x24c6224053935a 0x124c2ac85aa894f) (w 0x1a46029908e8c47 0x26923d1c4a30189 0x24e444583cf00f6 0x2adc3c78f070282))) (q (q (w 0x16ac327861308d2 0x266446f894d1356 0x258a0a0c2f9070e 0x5043edc4990c8a) (w 0x29cc0da87a31082 0x4ac4f38b070e1a 0x1de43be877f022a 0xfb457a828110d2)) (q (w 0x247c1b5837f070a 0xe1c4cc81dd11ea 0x5061ba8bf48257 0xe1c4cc87db1391) (w 0x2bcc72b864e8f47 0x279c1b88375160e 0x6dc57a8a650e62 0x2d9464b47db83ba))))) (q (q (q (q (w 0x25344d587db025a 0xe1c4cc81dd11be 0x1a444e488c70256 0x1e8c45780530142) (w 0x1e8e02980a10d22 0x17d420285010d99 0x258c28e851f082a 0x38c0918021090e)) (q (w 0x279c56d81b7036a 0xfdc22e849f15e6 0x14d43da87b90e2e 0x26b40ee812b0f46) (w 0x266447a894d1356 0x282c4bb88af070e 0x1a4446386b31392 0x21c095c0530142))) (q (q (w 0x1b2a1fbc8af05ee 0x247c1b18329068e 0x2cb229ac01111ea 0x19140bf847f02f2) (w 0xd8c31f89ad0a6a 0xd9c12782491eee 0x14d600888f5123e 0x1472348cae51b71)) (q (w 0x93c29a8215100e 0x23d448f8f7706ce 0xd7c82c851c8a6b 0x3ddc47a891f0a6a) (w 0x23d41b4891e8d9b 0x1e8e46e85f48e2f 0x155437482c10355 0x10fc457888b0666)))) (q (q (q (w 0x12644c481c70e8a 0x2b2c07c80f51386 0x147432182dd12c6 0x3ddc31f89c90c8a) (w 0x1b3438b824f042a 0x7b41c1837f0502 0x247c29a838510d2 0x24e41c3899911ea)) (q (w 0x27243a2898881eb 0x191447689631596 0xe1c4cc88f5123e 0x7b432189c31eee) (w 0xdfc14083d71116 0x247c1c288690706 0xe1c4cc853511ea 0x24e4127835f042a))) (q (q (w 0x14d447a891f01ea 0xb0628e8f7681eb 0x23d448f80f520b2 0xb763c283ec81eb) (w 0xbdc73e809f1081 0x258c24c82dd05c2 0x18fc3c689c90c8a 0x3d414383d11d6a)) (q (w 0xe0c1bf828106d6 0x14d41c2886903da 0xe1c4cc88f5123e 0x19140bf8f7681eb) (w 0x2c4d68b2d02f2 0x247c29a83830022 0x294426246cd91ea 0x1cc4fe82c308ea)))))))) (q (q (q (q (q (w 0xb8417b88410132 0x18fc4e4849905ba 0xe1443481ed06d6 0x3d414483871332) (w 0x14d41c1837f0502 0x3ddc4b188f5123e 0x5140da42dd8c8a 0x20405488af08eb)) (q (w 0xfdc0678840898b 0x159c2988c5f040e 0x126470185ad0aaa 0x23d448f896302fe) (w 0xe1c4cc886903da 0x9b43228f771116 0x13147bb863f1392 0x1de43bf89e714e6))) (q (q (w 0xf5c15e8ca51116 0x24e416e83b10572 0x3d400580110d9a 0xe0c1bf828106d6) (w 0x14d41c2886903da 0xe1c4cc88f5123e 0x2fc0e3812a81eb 0x64409f806d0182)) (q (w 0x200c3848103031a 0x1b642d5846515fe 0x1dfc392881314e6 0x14c42968a6b0ef6) (w 0xf1c27c856d175e 0x26640f6894d1356 0x19147fb406d870e 0xbe44fe40bf817a)))) (q (q (q (w 0x266424880bf1082 0xdfc1408f77070e 0x23d448f85350706 0x106c1fd8cd8817f) (w 0x5a403484510a3e 0x26b42d5855b1312 0x2c1c3899903da 0x3ddc036888b00ee)) (q (w 0x3d44e880450512 0xdac1c28869053a 0xe0c1bf82810d66 0x2fc47a891f0a6a) (w 0x24e41d88e7c80db 0xfb467683e905c2 0xdac03687d513f6 0x26641c2886903da))) (q (q (w 0xa2407a89d1070e 0x14d41c1837f0502 0x141a036c8f5123e 0x2ebc1f4888b0762) (w 0xe1c4cc886903da 0x4542988f0c80ef 0x23ac2d685ab0226 0x1de43bf89e714e6)) (q (w 0x258c7fb88af00ee 0x15405488410412 0x1b404c80ad00ba 0x25344d58011008a) (w 0x7b41bf836b11be 0x247c29a838510d2 0x27441c3899911ea 0x44c37c405581ea))))) (q (q (q (q (w 0x1442988ef900db 0x16b42d581b5036e 0x258c7fb88af090a 0x6405980af013e) (w 0x7b446f894d1356 0x279c04083871332 0x1dfc539877915b6 0x2fe17b89c880ef)) (q (w 0x25da05bc645016d 0x3fdc2d68e3d1892 0x7b405b8ad312c6 0x247c29a838510d2) (w 0x2b6c1c3899911ea 0x3063bf8a730ef2 0x121477c80510df1 0x126420641038b56))) (q (q (w 0x25344d585310206 0xe1443481ed11be 0x266447a891f0a6a 0x40e07a89d1070e) (w 0x40c2d4855b11e5 0x22bc0da81b7022a 0x29c0518f7712c6 0x2041c3899903da)) (q (w 0x29cc3bc8adb13ce 0x1dc3c680db0efe 0xe1443480f513a2 0x15447a891f0a6a) (w 0x36e58585aa814f 0x2d40ad816f1fee 0x1e3405380b70182 0x7b43bf8a7300ee)))) (w 0x247c29a838510d2 0x27441c3899911ea 0x3bc05501ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(2,297137347494770285183347638311),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(18,114910240563337),(24,86871888756769),(32,963870386419859479),(33,435805674616520401644369838214),(35,5111781306086415294320222111416352),(36,123708548309137),(41,599210735790257346260511359023),(42,1121529359867404402),(44,6494024117452704669832),(54,1012654900665982928595003195398),(55,2434149142818697482735793425457162),(59,11843931224681399574642),(65,73450656103665879947215002),(74,1117024661265236065),(80,1425454),(95,1090003058869805073),(100,2040037),(101,71334740848004539675189385),(102,8855491099955487432747),(109,871585958248666650676053016608),(117,8892168412026620747834),(119,127242468005662085500534803),(120,121508115734677),(121,1657386792527921199),(122,1139547611164172402),(127,264948790484262719457119920175),(130,1139544310817661106),(132,7859258829188887683219),(141,87421711687819),(144,963853886832238615),(147,995415378846400712),(151,212523165492200682788326650029407069528578917757329434),(160,123617277192007762168791065),(164,9335174031210079281335),(171,85771571437601),(189,7490215850328657715346),(191,8929206034605515358342),(192,1026944424327389391),(202,1080987066341130273),(205,16644980918),(220,18136064199188363872485390),(221,64986662710820437348311195),(222,14362820694),(229,8855148809893817745441),(230,10551947454772330766350),(233,1008893188151312417),(235,15704965226),(240,8855139800492855271457),(245,14631485530),(264,18943669410329915909079727572120764447),(265,29922832695026112912244742),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(274,86871888822305),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(281,136904567079064),(285,8966104026352964985036),(288,34155733486838173957218329),(290,10846928735012546469894),(291,10847144912192706764806),(293,788223404620783751),(296,163425616307353245215308726278),(297,2974049),(299,747786512751789650465547075598),(306,11678310537),(309,594274089419844137426158207116),(310,118209916371081),(312,136902553567369),(320,1089970077414260850),(321,2150183021712667094620374800023562),(322,747805852612901954708832616486),(329,720662262310920328),(331,1053937981860438154),(332,1053944578930204810),(333,1053944579064422538),(338,7383693401798483610300883088785451),(339,1116993324646973537),(340,6715331001493094449206),(341,14020088496554242351149),(352,1982674),(355,129357276573792385525563407),(360,842274847292006575),(361,824256050333212819),(362,12765628834200420999194),(375,1117015863494377505),(377,1094477525197996179),(385,4612208486017445126173),(386,131953275027600),(387,16644980950),(391,11289920813158069854226),(392,11289920815357093109778),(394,101167352160403),(402,950361788171845811),(403,1089971177462849682),(404,1089973376486105234),(407,15791237118816493502490),(409,29319845736435871566487583),(411,1360181098931675150),(414,517249969341432039186687935647780430217282),(415,128150416794022560659816468),(418,1917155),(423,1094498966950027442),(428,264948488252807814148411097105),(432,1925166),(439,136351656902713),(451,16242188402),(453,1103483625746530456),(466,6936818042713054355603),(478,837755300987322429),(494,138551150198940),(495,9335151509361906786461),(498,898782251622495135889449672765),(510,1135044011537080521),(512,10589255290030399946778),(521,12027736550504451858438),(533,125732122559049518329413640),(538,9150512881256066572303),(540,1044949476249239623),(544,57491443542417847953778846112267059206),(545,2535581007247792759327057645002784),(546,12175328513094859710474),(547,12175328519691929477130),(549,8670987648569556943002),(551,72845455256526777952116878),(554,9335147005211651268781),(556,599233709255209296722970951818),(563,8892357587952934846621),(565,981899631557959818),(570,10551803340134145040398),(571,1008906382692761633),(572,1292595219489218592),(573,1418696009055592480),(575,76171514204273408931684519),(576,123707608785053),(581,986391134678106271),(586,123709823328401),(595,8929309561860936425487),(596,76473524262212790373720271),(598,17833426870879088896253966),(599,87421510361227),(602,72845418363038630533013646),(603,1022419930287661190),(604,1026944424327389329),(606,932347937874485393),(607,8634058098081557733406),(614,37782510941183409924735008),(619,12470512451469814947858),(621,16309215445),(630,1067478468093370536),(632,34458075608697675058839570),(633,309519165923766794971609792538),(635,136905574187208),(636,563003285641297949),(637,1139536065151099025),(644,8412728729038178861256),(646,133048558100563),(653,118211594494087),(659,1008919576832491553),(666,1121529360471679090),(673,96218006151303),(675,66800641758581733673123996),(693,123314123386407213708361757),(696,264946674495093971136369180698),(697,2515266406971510306941989988876316),(699,133605831188693),(703,66196547657538609962229900),(704,9335110971468977643707),(705,1026942225773822109),(708,2031845),(710,102815008792729),(713,139103322202320),(714,8264929562378313613464),(715,1094478076094898315),(716,73450877460084016599351430),(717,111232981865750740873904160),(718,8965964399368870273158),(722,1139531116342124698),(733,455617246170844980279215652895),(734,15101296673),(735,1859759),(736,626472622208523650349258932396),(737,1982691),(738,1116993321895403617),(742,1026938926769209479),(743,1080965627274182828),(744,1135039063399170237),(757,86868264493089),(758,13282196222757367775272),(761,76473745650163271243071657),(762,131957033337000),(770,1941731),(771,827016490425324027076103684110),(774,130305953980587),(780,136905573859503),(781,76473745663674068514472104),(783,76473745663681218024734920),(785,12986944727088460570656),(786,307042076882487431396084695084),(787,13429788193594314203180),(789,4612203982417885093917),(793,139104060121269),(794,842273747310297222),(795,1080994218401956012),(796,13024225507760060760090),(805,37782879876059936313434141),(810,9298001285247925452954),(811,1121530463809020113),(814,29319845682389375690997777),(822,9187573052623585460403),(828,9298249016208954138736),(830,517282369375258677201055587897399556145186),(831,599233709292125307270466224332),(832,13724918087124272185396),(833,136354475524129),(836,5050921699085469258634026959601832),(837,9187573055373505634504),(840,10588940058398791647246),(841,136903493345461),(842,9335156008563756302517),(843,9335169527061367193780),(844,1135041812513874100),(845,1135043461982617785),(846,9298276039463032750258),(860,15101198369),(862,136355213410382),(864,124523824041332732282142752),(865,5829828728713110102049),(877,1139547610829095133),(879,309520072839559989372977274906),(886,14351864145614343323654),(887,37783101309053563100954672),(888,14499438098204019736582),(889,14647012050793696149510),(890,6899793937529641377825),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,3023169),(895,3514655),(896,3547451),(897,309519165923766794971811274812),(899,8855419053355559501905),(901,4612231007314721071136),(902,3481873),(903,3514641),(904,3547409),(905,14499591230488700059682),(906,1139536065151492256),(907,133052853698674),(908,118477903405421912725274630),(910,3547417),(911,136905506594969),(914,3416349),(915,3514653),(916,3547421),(917,3023135),(921,15348200029416728420384),(922,3547423),(923,109413756493959),(924,15200680130468276559932),(925,14499591248083033849922),(926,3187015),(927,3186983),(928,563003285641232413),(929,3219763),(930,279806791223248854758038175773),(932,3350823),(934,32341680530503392922173457),(935,7932514332893906550798),(937,3481903),(939,3547439),(940,1825580289944514897476308764278790),(941,14647165200672710262850),(944,36272091640008663909163026),(945,1139544311555875029),(946,3383607),(948,3383611),(949,6752292045284460093574),(952,4868357726708106529163214493966366),(953,2515266397298923014271456770277404),(954,3350845),(955,80273610948675),(960,9187577489144211275823),(961,14942313105852063088706),(963,80273610948709),(964,1094498966547316883),(965,80273610948710),(966,1089951383434608754),(967,15052993570294320398402),(968,1080944184179867760),(969,702641815480746012),(970,470970237928200221631537325737655631298570),(972,309519165923712745178675937294),(974,3481935),(975,3514703),(977,131957033459880),(979,599197436794593856041718595601),(980,2213857004418918203417),(981,1116972981198831736),(983,2892119),(984,3449175),(987,8080520683829738029195),(989,2842945),(990,8855121755855695503393),(992,3514715),(994,454634856505781752285016908601761049657410),(995,1053922586415644778),(998,31738103154494604124217358),(999,27808651491857247890653213),(1000,3023201),(1001,136355885244595),(1003,1139544311555596466),(1004,3383655),(1008,297137347494716228791800496162),(1009,34156139382775536758947882),(1010,32644945066125572801159182),(1011,626468388938715869480406302854),(1017,9335174031211086225629),(1020,1661890388665163808),(1021,26296350451642499535708185),(1024,113263053447302),(1025,297140974714950986839901093940),(1027,116010826260627),(1028,114859759342606276786298912),(1029,557138910998504083376164716682),(1030,11585118278274758623261),(1031,134156727959762),(1033,3416445),(1034,11142662183460473749518),(1038,3383659),(1042,133605831123122),(1043,851282596369686674),(1052,1121528813467697371),(1062,684627416971264024),(1080,37783211994004011390222362),(1081,1589832797848731696),(1087,460561452940104994336547504170),(1091,1860104848973357070),(1097,9298212975316300472413),(1098,123157517418529),(1114,11806425144171730042905),(1116,55012028466717430552936502),(1118,837749804301860922),(1119,100617260490887),(1121,927821796849270862),(1122,1032515439619671655611281924127),(1123,2031858),(1125,7895918111459421577231),(1127,1008886590141939808),(1128,1026919683100868776),(1130,1441184320109936669),(1132,76473524235186243129000075),(1134,15638126793),(1136,4169450593402606714912),(1138,264937304471297597586343673873),(1140,1135006073687965820),(1141,10551893412126692392977),(1144,139104932520117),(1146,1982519),(1147,35727181023659416907044168557998325807),(1148,27808651527886044909617183),(1149,995415928602190022),(1150,136904298660000),(1151,101167351849095),(1152,2974031),(1155,34155991763778153507848224),(1159,14362787926),(1172,29319845736439718850330655),(1176,4169319975268645077023),(1204,16913186940),(1206,29319661219454985995280398),(1207,1491031),(1209,15705227370),(1212,66497856833787026402918545),(1216,1711436585662906397),(1224,1008905284121591904),(1242,9298240005718076661856),(1258,133605361377478),(1259,986388934379659398),(1260,12322934001327489499206),(1261,136349911326779),(1262,133605830647955),(1263,16644964464),(1264,2031830),(1265,945858184450154585),(1266,2031798),(1267,3383583),(1268,2629919),(1269,123155504037921),(1270,9298276039463032807607),(1271,8412701700842472407194),(1272,157783945510944),(1273,10551947470165694996502),(1274,5111746641952664380945541043281967),(1275,10201538584),(1276,16644833376),(1277,3547457),(1279,157783677075488),(1280,15975236169797300568081),(1281,8264979067335235330075),(1282,3383599),(1283,2031835),(1284,981886980193509403),(1285,1982551),(1286,79172421337137),(1287,10671570977),(1288,788217906391629963),(1289,6899798441129268748321),(1290,1094477526070575238),(1291,15033376864),(1292,2213825487468602114080),(1293,12282380345),(1294,16644915306),(1295,1139536064883155144),(1296,1026937277300465809),(1297,11585037196439035723823),(1298,2515288693821595256373964144181282),(1299,1441214006924009504),(1300,8855419025868775497821),(1301,1292559484488859662),(1302,16644522042),(1303,136355549724784),(1304,87421711761553),(1305,12482961466),(1306,1753209),(1307,10551947470165694996494),(1308,10551974509357457203214),(1309,16644751542),(1310,11142315338119512449038),(1311,1360149213027319846),(1312,123155906691105),(1313,1094477525801844870),(1314,123705729622158),(1315,14630723674),(1316,282280554095039643588122443794),(1317,1441220604195176496),(1318,2434178864865468816020628893401122),(1319,109962371203209),(1320,14430118089),(1321,109413085282471),(1322,14508844018487257410519054),(1323,3793251319463543622375814440673294),(1324,1053944579265749130),(1325,139104596893867),(1326,120410416078987),(1327,37782510797050629058805791),(1328,14508844000472858901004302),(1329,1139547611231568050),(1330,2213825479221526577166),(1331,3121505),(1332,132506252337312),(1333,4612208486565724749856),(1334,963850593868234838),(1335,12765561280206010277917),(1336,138552827887740),(1337,3514721),(1338,2892097),(1339,1445708812874547232),(1340,113810192195729),(1341,2213825487468333629454),(1342,1860030631871299598),(1343,29319698112943135964528654),(1344,132506252288160),(1345,24181431311148993462222862),(1346,842270998598467723),(1347,3579078221848289452046),(1348,3121473),(1349,3579082729847909646368),(1350,16926990832651539281272846),(1351,3383643),(1352,2892123),(1353,1094498968694874259),(1354,3416379),(1355,86447087842960514755067935),(1356,1504320478411087886),(1357,710651029405472784137509625887),(1358,119861130215514),(1359,1134987379708313724),(1360,1139536065151606984),(1361,626466576730762747728709083290),(1362,139103322202272),(1363,66496823744058005491163275),(1364,9297875171811827785852),(1365,8929205985121317691485),(1366,819735405792378934),(1367,9335079442422691348680),(1368,136901480038553),(1369,932333094467510411),(1370,932347937941610635),(1371,14315123807345938333762),(1372,16980418748),(1373,136353804435486),(1374,102815075917971),(1375,139104933011640),(1376,133606032556210),(1377,8633923006042299809964),(1378,8965959893569145757830),(1379,34155069259910492203434001),(1380,120409073901710),(1381,14698602643),(1382,100615112966278),(1383,96217939001483),(1384,102816082550923),(1385,113811198828698),(1386,14832820437),(1387,1139547611231699122),(1388,120407261962387),(1389,3383631),(1390,2892111),(1391,3416411),(1392,1139547611097473208),(1393,139104933011688),(1395,2292167328366708793777896890294289),(1396,14020088509750865256508),(1397,990912328639307915),(1398,138548934582331),(1399,102265051201597),(1400,37222603058982389799470212240630726792),(1401,15200626076826045120544),(1402,2066251526631850164238),(1403,14430101639),(1404,123155906789409),(1405,14430150803),(1406,95668787273862),(1407,123314123386405014953541657),(1408,837756402579324955),(1409,16711983288),(1410,626471413208890011438665793692),(1411,3481969),(1413,1135030266030686301),(1414,8302003207705168421010),(1415,1441182670238515217),(1416,2066251534878657216526),(1417,87421711761561),(1418,8634062630277010899082),(1419,8966176069101918019757),(1420,7674750867052342616200),(1421,102816753819802),(1422,1445688469694595098),(1423,2213875032012842336282),(1424,116010759078035),(1425,9298276039463033012434),(1426,2170465435547780508135207559380998),(1427,11142315338119445266446),(1428,2213825487468602064910),(1429,9335174029561348661427),(1430,76472970648196653763477643),(1431,68008977156269820473442337),(1432,270241818246037521),(1433,1080977169931051089),(1434,9298167940976341516444),(1435,9150422825756194070571),(1436,113810192195719),(1437,3481963),(1438,3416427),(1439,24181431311140196295327758),(1440,131953073455153),(1441,131951059410991),(1442,14020088508102268911676),(1443,14430101705),(1444,1094495120404332698),(1445,13577366650333239574576),(1446,1026944424931451080),(1447,123709756711120),(1448,118211594215559),(1449,936862535503896711),(1450,118211594543239),(1451,8043730777923791315082),(1452,12281339943),(1453,136351858401432),(1454,1090000867967975594),(1455,14362787894),(1456,76171514204273411884744904),(1457,9187564041576040202424),(1459,16710967353),(1460,819734300173066256),(1461,1121530463741837512),(1462,101716503879814),(1463,100617260744838),(1464,1445790178949693500),(1465,8412728725739240947857),(1466,1085492869623087313),(1467,1135044011537268948),(1468,720663361889640587),(1469,133603213631654),(1470,15101173920),(1471,1094477526070542490),(1472,52174511276858908223245567086349860904),(1473,596719441095838764395118460959),(1474,1013397337668722827),(1475,1099011914909311159),(1476,16309248215),(1477,9335169527061702738093),(1478,23879015370781403396653070),(1479,1094498968963555482),(1480,1013412731167121555),(1481,1002758937318736161087940681743),(1482,599211039165649095810855215197),(1483,16712106153),(1484,819740902477504566),(1485,8154384215269987958920),(1486,120410617782426),(1487,10551929440923711389721),(1488,1094498968359362743),(1489,104576031414278396255133725),(1490,18136064199188913963876366),(1491,1292566082363932698),(1492,8633918497494601515146),(1493,139104597278893),(1494,8634067138824709456076),(1495,1441220603993653277),(1496,1053958323832209555),(1497,1292583126337929242),(1498,13356005721448725102666),(1499,62871485144761566481203340),(1500,1695790),(1501,134702725243050),(1502,29319698112917294823981078),(1503,29319698112917294823981070),(1504,9335151511563212128460),(1505,708166386865487349836331925536),(1506,5903674261699917045793),(1507,12765709902292852490266),(1508,29319845736440270149648410),(1509,87421443252366),(1510,13577312604388663763017),(1512,716158662683533451),(1513,29319698112943136233275424),(1514,8966176086144348250251),(1515,1094478076094898330),(1516,13577312604388730871887),(1517,10551893420373096783894),(1518,8966176068551893532811),(1519,1491059),(1520,37782510941179011878223904),(1521,14020088505352482938909),(1522,37782916774041237999452192),(1523,76473524289237686672859340),(1524,819740897712545809),(1525,100616656593031),(1526,68626446201623113700837744848696369167),(1527,2776772210429706834962088008853335473495687307),(1528,846779545692659851),(1529,1058448728715903115),(1530,15089999657227509891106),(1531,4612172457219889520669),(1532,16309215379),(1533,16617114724944771795730637837180223498),(1534,8892393620597372199057),(1535,136905372393641),(1536,13577312604388260962351),(1537,100617260425262),(1538,15906644173),(1539,48060594291948071934803992),(1540,824246703410618513),(1541,11843372707404541722672),(1542,104576695564619044209549341),(1543,12322785372643577421855),(1544,100617193595046),(1545,1121529913046130869),(1546,74960226922158432969752718),(1547,1121528812662317265),(1548,8929210537655454359691),(1549,1139547611231781084),(1550,139104932987093),(1551,96723363809115567907266592),(1552,94904624852840169098043423),(1553,136901479940249),(1554,64987437370481044064665735),(1555,9003105606939157643476),(1556,131957033336999),(1557,8634067138824709456011),(1558,95662813470735),(1559,4361178634399294756335854894129287),(1560,16913465468),(1561,2089335797133173826439968242941962),(1562,1445681871819456526),(1563,29319845686895725909377038),(1564,3579082724901046706193),(1565,986403780672577675),(1566,1008926173902356513),(1567,7600878300365559554063),(1568,1558330689396105298),(1569,626472924366164552817562976456),(1571,10551893412126692425745),(1572,12323393402579374964815),(1573,1053937981860438159),(1574,75262421235841874316984368),(1575,2312442300053332916468614301057042),(1576,1139544862318100653),(1577,12766115223510536642591),(1579,24181431311140196295327761),(1580,981886983818403975),(1581,34155069322960886986653713),(1582,959382729845317768),(1583,8117553798960379060358),(1584,1878069771875614780),(1585,133055739748507),(1586,842269349062525062),(1587,7600900817820719300686),(1588,1504320478343938062),(1589,1445706064028385306),(1590,309512818472872952568855371802),(1591,86441406191725022686732313),(1592,123615100291544634567647238),(1593,338961949969565497618431674703008246800465),(1594,309520072064724675183499501597),(1595,4612208486017445355549),(1596,37783101309053561758670880),(1597,2213861508018545573910),(1598,34156139369251542462447686),(1599,1139544860908806301),(1600,136905573933257),(1601,13577348635934797013040),(1602,86441553765684210439553055),(1603,87971601719431),(1604,123705729687694),(1605,1094477526137757862),(1606,1445724207648178236),(1608,76473745632148873740386504),(1609,1761363),(1610,114859759901061978576609312),(1611,4169432579003828797472),(1612,12765709898993713274909),(1613,118211594018951),(1614,3579082729847909646365),(1615,1139536064882999453),(1616,1558361475721683018),(1617,810742502202261534),(1618,1441205211099496473),(1619,14020088509751939129436),(1620,86441110935733452277014553),(1621,1558361475721682970),(1622,1094498968963309715),(1623,1121529913046376658),(1624,1139544311555612853),(1625,828762946549137542),(1626,1761351),(1627,37783211944481459865616416),(1628,37783211944482009621430304),(1629,8855491084563197567006),(1630,1589839391898402848),(1631,1058466873409495179),(1633,1121529913046393045),(1634,128106930692230),(1636,4169216388078565064718),(1637,1135043461982617789),(1638,29319845686869884500394006),(1639,1026919682631098536),(1640,1058449279075721355),(1641,139104932503705),(1642,76473745663672971553325268),(1645,14430052487),(1646,34156139261164601313984526),(1647,37782916796570231252451357),(1648,1089973376687325330),(1649,175934275977248),(1650,12987070831177098764368),(1651,11142306355109513519118),(1652,9298280542513307353309),(1653,1135044011537342665),(1654,1441220604195176480),(1655,1441220604195110944),(1656,1139539913106481325),(1657,100953238983591281860141130),(1658,102816619479187),(1660,136905506611381),(1662,824251651280019601),(1663,8744265641680712368160),(1664,8265082710607321956496),(1665,626472924476876542457144828104),(1666,1139531665762648237),(1667,1441220603993825312),(1668,1558361475654434842),(1669,133603213639863),(1670,1445708812606111776),(1671,76472970819354333479035079),(1672,8412701696994047139994),(1675,15089945614031377539106),(1676,76171514204273411884818632),(1677,100617260753031),(1678,282280554205729115229634494482),(1679,14020966716625668972576),(1680,14315123789751940145186),(1681,4611951757196500664346),(1682,122407096840658888262115334),(1683,1026944424931295389),(1684,1441184319908610073),(1685,14905419600110645796898),(1686,819754099772031030),(1687,1139531114798727325),(1688,37783101309046414865858577),(1689,37782510941178462122401809),(1690,85772108693537),(1691,5132051337498636936644635561001099),(1692,1589821252104241226),(1693,29319845736440270149992480),(1694,6899902026121131114550),(1695,8966171583096624423118),(1696,1013430876330262673),(1697,1099011912359174291),(1698,139102986313901),(1699,601707171482019217629267410998),(1700,1121529913046163637),(1701,14429577351),(1702,118208238706823),(1703,103366643761299),(1704,94905289007702009469853725),(1706,9335079442422691332250),(1707,2213875027614258954266),(1708,1094498968963571890),(1709,16616688737389691836617105506075492358),(1710,37783101309046964621672465),(1712,1441184319573041169),(1713,1135039063399309484),(1714,76473450448206100000374941),(1715,8929061901823105974406),(1716,1080994218401956011),(1718,309519165923789295375412863002),(1720,9335174031209676587160),(1721,8744666513181148037259),(1722,8929061901823105974415),(1723,86446866482031630240448543),(1724,6973639401789924311054),(1725,11806479189566281744401),(1726,4464621025927287398432),(1727,1080947483117223969),(1728,1089992620221554834),(1729,8855450582408893153424),(1730,8412728729037641613469),(1731,128107467563142),(1732,1445717610041507888),(1733,9335174031210683580598),(1734,9298276039463032791218),(1735,16107880560),(1736,711647911263723535),(1737,927828394320977935),(1738,13825917006),(1739,15033876576),(1740,255041945181199821217651351566),(1741,8892357563211104788625),(1742,13577312602188029493265),(1743,16107618416),(1744,102816753819818),(1745,10603913246),(1746,14362591262),(1747,1753270),(1749,1914091971288039472),(1750,12987070831177165439005),(1751,87421443252359),(1752,12215107614),(1753,16912924796),(1755,995415378779332754),(1756,12322934001327489499150),(1757,13825138766),(1758,905311496300560519),(1759,13355924648408021327914),(1760,833262149740863630),(1761,9298172442926029996188),(1762,8264857502583775559738),(1763,14429773959),(1764,118209782366343),(1766,8929061901823173083271),(1767,134156727500975),(1768,7018308004812538888719964559761467),(1769,12322906976431257542726),(1770,12322906976431257542670),(1771,87971601817747),(1773,96217939001479),(1774,824246152782291087),(1775,986391685037899935),(1776,109412078534791),(1777,62266099893248066233385094),(1778,1974499),(1779,9298172442926768193692),(1780,1139547611231781052),(1781,2957607),(1782,13319008618069786681350),(1783,9335151511563211866284),(1784,1139513522210095274),(1786,109412398870107956041179215),(1787,6494042137350181625991),(1788,9335115476167445512380),(1789,76171514204273408931692711),(1790,990912328102027403),(1791,37783101309053563033591825),(1792,963872035687309342),(1793,12987016787981905813536),(1794,13577348635934797389872),(1795,905311496300560529),(1796,9187564045973885362352),(1797,10604142622),(1798,11621863147636018077725),(1800,1085492869623152852),(1801,16241639454),(1802,100066162171934),(1804,12765628834750780792858),(1806,990912328639144093),(1807,73148055835491684713087176),(1808,1139544860908757149),(1809,14020088508102268911645),(1810,2914855805465093472273),(1811,9187523452546557902880),(1812,9298140884736309698590),(1813,684603224963620951),(1814,1292566082095407129),(1815,8043694749126906568850),(1816,128106997809320),(1817,5829855740962542395422),(1818,1139543211641364653),(1819,134704335896755),(1820,1080981022584717456),(1821,9298212923638247186507),(1823,133606367969458),(1824,15101296721),(1825,5801323809674264364125649811922976),(1826,842273746303697030),(1827,1134992876326101023),(1828,136901480013993),(1829,8855364996965891448886),(1830,123709756276893),(1831,80273610948723),(1832,12987016787981637378080),(1833,14362820666),(1834,4612208486565456117789),(1836,1634859997224173600),(1837,842269348257308807),(1839,73146875104243433854058664),(1841,309519165923789313519502458912),(1842,8855364983771751915550),(1843,828762947488833683),(1844,828762948495360138),(1845,1121523863249158325),(1846,8265069165717538734161),(1847,123706803478673),(1848,136904768413877),(1849,16443433173),(1851,76171477315281164759933111),(1852,1139543211641249949),(1853,9003105611335123452051),(1854,465521978879489530049099808910),(1855,124806650757288),(1856,8412557571359201657000),(1857,1026919682631073959),(1858,8412526040113757872262),(1861,136903225057464),(1862,111230030769542853118722102),(1864,1099011914909573335),(1865,309519165923789306371401580573),(1866,1012654900665982928595003260938),(1867,990912328102273181),(1868,68915671624569631903293594),(1869,1094478076094898346),(1870,68915671629080378624761991),(1871,8965959893569145815174),(1872,76473708765672976156090523),(1873,8154424767462272884882),(1874,8782877617357913024862267493269518),(1875,1121521114201645228),(1876,1139513522210095258),(1878,2213861516815712436238),(1879,810742502202212376),(1880,10551929462364255281166),(1881,1026944420635943057),(1882,846779546028318867),(1883,15033327712),(1884,927840490828922958),(1885,927841584031326247),(1886,981870484633411611),(1887,123708548259985),(1889,1139547611231748280),(1890,8265123242997524987979),(1892,8929151952371149299727),(1894,8633913996085943459883),(1895,98967590600806),(1896,711654509138894875),(1898,225322920576877649162462814222),(1899,123709823377561),(1900,1094502817254269129),(1901,1094495120404390089),(1902,1441214007192444960),(1904,1621361843598065703),(1905,8265069139324829949967),(1906,23878056036510077672480790),(1907,252227419736555537),(1908,34156139369260889183739936),(1909,123709018071193),(1910,27808651491857247890653210),(1911,86441553675605619815735313),(1912,8855279415932480438384),(1914,842260551761551505),(1915,2434178864865948503441732438204450),(1916,123315045737123898500644930),(1917,76473745650166568704188588),(1918,123708950945937),(1919,411078048925814595148352666896638757109794),(1920,111234162421339913628229664),(1922,104576695564622343550132250),(1923,117570471193471488694116358),(1924,788217906391629969),(1925,12987070831177367158816),(1927,9298140877039728304144),(1928,720663362090967179),(1929,1094477526070321287),(1930,123708950970513),(1931,1026944420837302417),(1932,117653515804703),(1934,1657386792259280913),(1935,96723363809133159824875552),(1936,8966135553199758000274),(1937,7708172341677700124820318760296474),(1938,1026944423521681565),(1939,106390084321065885076029457),(1940,1026944424326987921),(1941,856720401243413320762238025787),(1942,34155733486838174024327200),(1943,1026944424864284879),(1944,12765583798204147130397),(1945,11584825526706189361181),(1946,1139547611231649980),(1947,1121528263443390664),(1948,10588701346726209126426),(1949,1032515441575152628214060523546),(1950,282280555164973319511150526504),(1951,122406174417886809864421391),(1952,1139544311153205436),(1953,111234457600773039487164461),(1954,12214992912),(1955,1085491220019667089),(1956,202863922315312),(1958,1585388571379499040),(1959,139103321710749),(1960,309517351944682983435171766286),(1961,1139544861982433421),(1962,5111617873819429409602721307607087),(1963,9664389136),(1964,15791237118264925724698),(1965,3394610777814538207261),(1967,2434136767347830231678982132613144),(1968,123159665131616),(1969,11584825526706659303450),(1970,1085492868750647441),(1971,1121512318175740083),(1972,954879131560116373),(1973,96725208226775977787916302),(1975,16644177936),(1976,12483739706),(1978,16644292638),(1979,1982678),(1980,14362476560),(1982,1013412731167056011),(1983,8080601748622762098766),(1984,136349106462736),(1985,1103507265045233832),(1986,8707655931444491026493),(1987,6863008500583537827867),(1988,76472675437228434505547921),(1989,7822140148965404983432),(1990,32342123247850964247633937),(1991,76472675473257231524511897),(1992,37782510941182860168790047),(1993,9150639005139001606187),(1994,23878388113937700028153887),(1996,23878314295435657035898894),(1997,14631223386),(1999,136355683876942),(2000,16644685902),(2001,4612231007314721079328),(2002,1982585),(2003,166029410197518),(2004,9335174031210683146397),(2005,133602945179801),(2006,37782326473734976247775258),(2007,62870046285209169762017416),(2008,136354475171936),(2009,131955758121072),(2011,8855491110951476633678),(2012,810742502202245148),(2013,1080962878159519856),(2014,9298140883638609731611),(2015,515043810768819082324989821067),(2016,5111711970866114490478215791067284),(2017,9003105606937009922230),(2018,1139547610761838780),(2019,71637008782007447731953696),(2021,32342344752912628957028366),(2022,12359881541468409315402),(2024,1026919682966642856),(2025,32342344752912630030786589),(2027,73450656238788712510881960),(2028,7600896314764337471503),(2029,911200037070355696843114283038),(2030,15704416362),(2031,1080947480969617441),(2032,86871619936289),(2033,10200997912),(2034,12215058456),(2036,8929174500610688868526),(2037,9298086840441269624910),(2038,9298239962829606887517),(2039,264946977058585738679398121486),(2041,66800715464475091397607563),(2042,9298140900131283918875),(2043,8929151952371149709393),(2044,9298212957725321977899),(2045,1089989319807393966),(2046,16107069552),(2047,16242311280),(2048,16242032718),(2049,16242262122),(2050,16912449651),(2051,8412539555311089189032),(2052,5801308950768048777592174132060182),(2053,12322897975829072568334),(2054,940906974040123966614305194043),(2055,12322888955985366671374),(2056,111527207249060129654824974),(2057,279805884750195533073965260814),(2058,264946674421302480245042307086),(2060,118209178304679),(2063,8855401009271242760281),(2064,69291121041790809157195973726378098714),(2065,14362574876),(2066,101167351988383),(2067,6789226065828525613202),(2068,8965946382770330919069),(2069,986376289995858059),(2070,824246703410528401),(2071,16644784218),(2072,113810125045899),(2073,73148092724462484783751307),(2075,67705712670180088998838368),(2076,73148720008353628869181578),(2077,9298086822845727629327),(2078,8043618171438351753274),(2080,981870487519322139),(2081,842273747645841542),(2082,16912449657),(2083,599235522865317664702025842832),(2084,1080943082251624495),(2085,15237573604870793191453),(2088,842273747310370950),(2090,15827815375332908326944),(2091,96217938993297),(2092,1089987120784138406),(2093,8412701696994047139979),(2094,6936818045460759527558),(2096,12765561280206010277919),(2097,6899798441129537486876),(2100,968387183005393050),(2102,264946673646399610962649014286),(2104,1008919575892967457),(2107,282280554095039643588122443799),(2109,12802864578875546140698),(2111,1053965468711075873),(2112,11843291631065303212058),(2116,309517351981630540618521722909),(2117,100065759469601),(2119,1974318),(2120,309517351981630540618521763869),(2121,37781846714259027175669777),(2122,37782879822005744863281169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2102053c31d0749 0x1e3404f863f017e 0x24e41d88287014e 0x2ebc67683e91116) (w 0xa041b5807707da 0x21a40f6838306fe 0x23d448f8535070a 0x3d44e883871332)) (q (w 0x3fdc605407780aa 0xbec17c83ed1392 0x39f432289c305c2 0xa041b582870c86) (w 0x21a40f6838306fe 0xe1c4cc8535070a 0x247c03b80f513a2 0xca438b40a791ea))) (q (q (w 0x1e34127853506fe 0xb7a05ac8f5123e 0x2d414380a70572 0xdfc140878d049e) (w 0x23d448f85350706 0x2d1202ac07700aa 0x270c4098acb1556 0x190c3bd8f771392)) (q (w 0x26641d88ca50c7e 0xe14434836b070e 0x274447a891f0a6a 0x380a053c05501ea) (w 0x26644b18acb1556 0x7b43228f77070e 0x266429a838510d2 0x15407a89d1070e)))) (q (q (q (w 0x1dfc53988f5123e 0xb8473e893880ab 0x272402a83ed19da 0x21a40f6836b0c7e) (w 0x23d448f8535070a 0x3d44e883871332 0x1c5a02ac0a700ee 0x1da41ca830905b2)) (q (w 0x24e41dc8ced0ef2 0x274402a8273050e 0xdfc140836b01ea 0xe1443481ed0706) (w 0x266447a891f0a6a 0x5ac74c4055870e 0x15602a88c680ef 0x29e0428a2b036d))) (q (q (w 0x14a05ac2590591 0xe1c4cc85310a5a 0x24e2029c0551206 0x9646ad40b78756) (w 0xb2c071804f003e 0x1d5c0db81b5059a 0x270a05fc3350e6a 0x129c05f40c18c76)) (q (w 0x25344d583ed07d6 0x27ec02a890311be 0xe1c4cc85ad0faa 0x4c4211803481eb) (w 0x48c1b883e90676 0x243828d210e36 0x3ac401080510dda 0x303c24281b501c6))))) (q (q (q (q (w 0x18f44b1809317b6 0x2b6c07a82e905ca 0x1f244fd87350e3a 0x25344d585ad0faa) (w 0xe1c4cc88f511be 0x1802010c0551206 0x10fc31385571cb2 0x1be43ac87f10f1e)) (q (w 0x169201ac493092e 0x26245c58a5b18e6 0xd40228153052e 0xb3c11e801f06ce) (w 0x18ec1d589c304e6 0xefc49c89d11116 0x26ac19583b30782 0x23d448f88df129a))) (q (q (w 0x8432483871332 0x1d5c09f82e30126 0x240c39a8bdb01c6 0x122201ac3b100aa) (w 0x3be42ef85a915ba 0x1441678773048e 0x3c1c37b804f0286 0x2f6c07187570126)) (q (w 0x14639f86fb0e6a 0xb3c1398393016d 0x34ac6908051003e 0x26ac1f483b1006a) (w 0x24c47a88df129a 0xe1c4cc8021092e 0x1d5c09f82e305ca 0x154481873517b6)))) (q (q (q (w 0x13c40a403592c6 0x3e941bd81150dee 0x26ac69587130ece 0x23d448f88df129a) (w 0x15448182e305ca 0xd9a028c36b01c6 0x17c405bc51f14a6 0x273c7bb80f58d9e)) (q (w 0xd41b5805106e6 0x247c3ab873517b6 0x154481809311ea 0xd9c48f403592c6) (w 0x40e80c805191ea 0x17c47bb805506d6 0xa0434984048257 0xac069807b00fa))) (q (q (w 0x247c4d68afd004e 0x34a098c05511ea 0x147c20d8029005a 0x1441bf828100f6) (w 0xfa40c5888b0262 0x247c2f785f10256 0x1461708f7711ea 0x401c15f83ab1ff5)) (q (w 0x3ddc02a89ad09da 0x4ae47a891f1ce2 0x1440a1c65917fe 0x4fc17088f5123e) (w 0xd43ea85a9118e 0x26640108ff70922 0x10ec6344035870e 0x26b432c85ef1a22)))))) (q (q (q (q (q (w 0x4aa028c2e11eee 0x19dc32986c90706 0x262402886130daa 0x36b42ad8bf51116) (w 0x237c4a689ab1df2 0x240c17288f5123e 0xe1c4cc85a900aa 0x23d40a1891e80a3)) (q (w 0x1b8c36281028257 0x17c47bb80550ca6 0x1444e8812b0207 0x29cc2d48555118e) (w 0x1dec3bf8adb1026 0x124409f80350ef2 0x125c02a89030126 0xe1c4cc802112c6))) (q (q (w 0x2fd4404403585c2 0x33820a1cef90df6 0x26240b2813102d6 0x36b42ad80511116) (w 0x17bc2f8810313a2 0x16a42aa88f5123e 0x14617083871332 0x27443188bff0501)) (q (w 0x19643098e710286 0x1f242d488c700a2 0x279c409879d0ef2 0xd40da872d0e62) (w 0x26ac17082e505c6 0x23d448f88df129a 0x240c0498ff70922 0x844b1849700aa)))) (q (q (q (w 0x154201ac3871332 0x1f9452a843b027e 0x155c3b9898904fa 0x266437d878f0ad6) (w 0xcd43688555070e 0x15448183ed07d6 0x1464d5894d11be 0xa044348cd3139d)) (q (w 0x40e12a837506ee 0x10ec21f85511311 0xa8452a8601027e 0x2fc3f5810300a2) (w 0x25344d583ed07d6 0x154481809311be 0x155c0ac40518aaa 0x1be4390878f0ad6))) (q (q (w 0x38c00f804f0012 0x6d416682cb147a 0x1de44f38a0517b6 0x18a431889c300a2) (w 0x266446f894d1356 0x1544818093070e 0x13c37c40518c26 0xb3416580e3003e)) (q (w 0x279c5028bdb036a 0x3a7457e41038126 0x95403b8367056e 0x33bc1b58bf51272) (w 0x40c3bc83ed07d6 0x3be42ad888b1312 0x26b402889d10e82 0x247c46f894d1356))))) (q (q (q (q (w 0x125c02a890311ea 0x266401089630926 0x113a028c035070e 0x7f457e8e810056) (w 0xdd4434836706c6 0x2fd4445893904aa 0x26ac4d6874119de 0x266447a891f11be)) (q (w 0xdac1f58055070e 0x1ba44e88ef907da 0x25344d583eb0762 0x4c62aa83871332) (w 0x155c3ac8a3d0181 0x15ac071801f009e 0x6d416682cb0f1e 0x279c502810317b6))) (q (q (w 0x26ac02881310ef2 0x3fdc24888df129a 0x125c02a89030126 0x266401089630926) (w 0xfb200fc035070e 0x2a2c3ea89fb017e 0x24c01a801f0b52 0x237c4a689ab12c6)) (q (w 0x15448183871332 0x35a00fc8af0c7a 0x17bc095402195e2 0x352c05d841b00ba) (w 0xe1414082710042 0x147c529836706fe 0x247c4638bff070e 0xba442082e111ea)))) (q (q (q (w 0x282c4bb80551206 0xe1405b40218c7a 0x2ffc010805310d2 0x15447a891f118e) (w 0x7e00f8a0b12ee 0xfb41f580bf0f41 0x221c2038779181e 0x237c4a689ab0a3e)) (q (w 0x240c0498a0b12ee 0x2622010c8af00aa 0x221c26c87c91e16 0x24c1c389990a3a) (w 0x222a01ac0551206 0xa044c483df150e 0x1b2c32b837f1922 0xe1c4cc89ad0d1e))) (q (q (w 0x23d448f8bff0922 0x14401a89d080a3 0x130425d8f65118e 0x124401082e91082) (w 0x18f44b18093003e 0x26b44578a0b12ee 0x222a00fc0551206 0x71c0f9813f18da)) (q (w 0x23d448f8ddd205a 0x861c389990ab6 0xd60e3848d20d1 0x8442087a7027e) (w 0x2d8c4c4836b0ab6 0x147c28e8afb09b2 0x26644d68f77118e 0xfec00f850d070e))))))) (q (q (q (q (q (q (w 0x18f4834402187fe 0x3fa459084ef02ea 0x231c675851f0a3a 0x15436880211eee) (w 0x8647a891f003e 0x318c6f08b2d20b9 0x3a0431883d10dd2 0x14745298fe906d2)) (q (w 0x3ddc4638bff0a3e 0x23d448f8055135a 0x7c01089d100a3 0x146028801e8043) (w 0x13e4445815f0069 0x294c7f4836706d6 0x2ffc675851f0a3a 0x1444e88f77118e))) (q (q (w 0x7c02a83871332 0x7e01088f5123e 0x414472280ab0f19 0x8602a88f5123e) (w 0x2c3a01acb210a39 0x57c51840519a1a 0x2de12f87e080a7 0x1e8a05ac0b51dfd)) (q (w 0x306367836704ce 0x2fb40da813f17dd 0x2c84010878d115e 0xe0c28e89ad1fd2) (w 0x289c3bc89e706fe 0x147c20a80c106d6 0x247c7bb88c715ee 0x272402a890311ea)))) (q (q (q (w 0x2fc1f54021803e 0x3daa05fc9fb07da 0x302095c9fb0eae 0x2e543124131870a) (w 0x3b2445785f90a5a 0x303c60085ad0102 0x29cc58882c913b2 0xa745028adb160e)) (q (w 0x1df43bf85e70bb2 0x3cb464b82810ef2 0xdac1bf8383144e 0x253428f84070182) (w 0x12644dd890305d6 0x27244cc802112c6 0x3ddc463813110d2 0x247c1c38055003e))) (q (q (w 0x36bc3c6401f91ea 0x21045e88b1302b6 0x7bc45788691116 0x7c0ee81ed03ce) (w 0x4d200fc3871332 0x2fca010c5b301e2 0x26c7d7405582e2 0x3c614f86fa8183)) (q (w 0x3b720a1c49914fd 0x151c5ae4159878e 0x6460ba855082df 0x2dba104c55b0a75) (w 0xc7410a425f917e 0x99e1b38363049e 0xd9a138c38306c5 0x94c6fa41bb8376))))) (q (q (q (q (w 0xa06043883e84a7 0x16c2144c46d08ad 0x14742848e11182e 0x4fc56942dd8c7a) (w 0xcae320834485f7 0x31ba19dc5790cfd 0x28043d0438783aa 0xe9670f84e88727)) (q (w 0x2e321dfc6db0cb1 0x28da1efc43b027e 0x12121fbc1551766 0x15543ce85b10922) (w 0x10fc0da8fef0e62 0x2dbc07b81c6881b 0x108e008800d0172 0x1b9a227c6a71d9d))) (q (q (w 0x1a9c4994457943e 0x129e0ea87a888db 0x193a25dc1631e41 0xf4468244c585ee) (w 0x13e628981b289d3 0x2892283c43f0f31 0xcd41e1825900d6 0xfac16680c30c9e)) (q (w 0x1c443fa8159144e 0x1e8456d89fb0eae 0x3c6444f406b83c6 0x36bc7be8a6c84b3) (w 0x73c4b5889f1722 0x77c42c81bd03ce 0x21f402981bc8787 0x6f212cc2590786)))) (q (q (q (w 0xf0e0e481c102be 0x20c41e181d9113d 0x78c43e43c384b2 0x96612c88310786) (w 0x16a21e1ca811e49 0x10fc61c450d8ab6 0x151e4ff81b48a6b 0x3cb22b3c1070349)) (q (w 0xd24735456b86d6 0x18a61ab8a8c8c4f 0x1b3a329c0931f31 0x30d21c5c6c70716) (w 0x195e1758a270126 0x16aa33fc1f90e29 0x3afc55046938946 0x1a3c0c046cd892a))) (q (q (w 0x14fa36dc5b10dce 0x8d477d453f8aba 0x18ce31986968dc7 0x3a8a1e1c1ff0785) (w 0x1c161d4867513ba 0x13fc2a280f909d5 0x37941a78ac289ff 0xc6e18d82350c76)) (q (w 0x243a1a7cb4d0b65 0x14943c747098d52 0x52c29f47118a46 0x152c0bd854e8a7f) (w 0x23745c48b7682f7 0x1c5628485b08e27 0x3ffa38bc1cf11a9 0x1b8c4ef471d9d36)))))) (q (q (q (q (q (w 0x1c741488287199e 0x3eea148c2491352 0x92414883cd07a2 0x3eec1a483628523) (w 0x1c8612489a91d02 0x261c7ff8d591b1d 0x16fc4b089c1181a 0x1de454786450c86)) (q (w 0x73c1b1836b175e 0x93c1cf8ef1115a 0xf3c4448291139a 0x2dfc7ff47598e42) (w 0x1c8639082b30eb2 0x1d663908bd71ffd 0x1dce0b181670f21 0x1e1639082870e39))) (q (q (w 0x395238ec0630e39 0x72c6a189cb0cf2 0xdac1be834d06fe 0x158c1338889139a) (w 0x1c743c88177130e 0x273412487851f76 0x222477887210522 0x72e12787590ee6)) (q (w 0x72e0e58b7b1ffd 0xa461be83811f75 0x19e64c38155126d 0x252238ec3c71101) (w 0x1c861f883f50bfa 0x2f2a3acc6a7003d 0xecc68b4773814a 0x1bf637e8c008f0b)))) (q (q (q (w 0x440bb8bb11629 0x1bf637e8edc8f1b 0x381a09cc03b0271 0x21452a479983fa) (w 0x163c0ff85b48f4f 0xf4c0af83aa8b6b 0x1ed60b181a28f53 0x154a3dcc29517e1)) (q (w 0x311a3edc551166a 0x2b1a3f0c2f713e2 0x75445147e583b2 0x2ba23f5cfe110ba) (w 0x2d2a3f7c3eb1512 0x30740c047f185d6 0x13a62c584e89013 0x31e240ad01f132d))) (q (q (w 0x14042774831878e 0x216616286469083 0xb0a0b7c29502dd 0x210436548698516) (w 0x222e71488a290fb 0x22be5998e6d132d 0x22fe0bc81671615 0x23564548b311075)) (q (w 0x10e00580730085 0xd9a039c5f10d9d 0x23441c18bff08fe 0x14d22f8c313063e) (w 0x424444045358ab6 0x25f44ca899d12ae 0x3ca246fcb0b125a 0x7ec81648ed8192))))) (q (q (q (q (w 0x51c27c8c9891e7 0x22a427cca8f13ce 0x2932481c6ad0ef2 0x347c36c82af09fa) (w 0x20440c7818d1302 0x267c0a384f90e46 0xfac12e88d31152 0x1ab435483c7175e)) (q (w 0xabe48185630d46 0x2c5c5eb83450975 0xc7c2859023079e 0x12ee15785371416) (w 0x2da27cc49d090d 0x369a481c64d084e 0x1a2225dc50b0976 0x174c403869b04e2))) (q (q (w 0x2e1c5d08f21104a 0x3a9c6854689863e 0x1a24505850b13c2 0x1a262858a0b0da2) (w 0x1a6e1318b1b199d 0x14dc25d868912dd 0x1a261c286ce8977 0x12ee35684bb1265)) (q (w 0x17e428b84090889 0x1a043c786d50a56 0x41842a0855f0ac2 0x1e5c402800709a6) (w 0x97414f86fb1492 0x1de46768cef1a52 0x279c56f88130f62 0x4645cf872d0e5e)))) (q (q (q (w 0x55435186a90d62 0x2ac443144458772 0x369c4f08399088a 0x267c4a388d30a16) (w 0xc2435683b902aa 0xc3c3a1876689a7 0x47412e832d06f6 0x27cc5cf8ced19de)) (q (w 0x1dbc3b486ff0ef2 0x1a8c35486b109a6 0x10ac3c7437b82aa 0x16e437c80330922) (w 0x158402685e30276 0x150434485550abe 0x144c431836b20c2 0x145408e8511023e))) (q (q (w 0x28dc4f98b9f19da 0x2a5437f87c10ef2 0xdec1cb876f0ed2 0x267c4a388d31b4e) (w 0x27847c8899302aa 0x13635683b90a16 0x2a541cc8445072d 0x7fc4318b9f0e5a)) (q (w 0xabc1dc9023009a 0x142c0aa8f911326 0x267c454894711a6 0x1ab40f589bf0d5a) (w 0xabe55f8e5e809b 0x2ba21bdc1450f4d 0x204c1cb90610cc2 0x5543968a9515be)))))))) (q (q (q (q (q (q (q (w 0x5f2215c55b146e 0x1ba45eb87890af2 0x7fc14582b70c66 0x1b145ad869d03f2) (w 0x3a6c15b8fd10cb2 0xc7c11783630ce2 0x1964362869c888b 0x111415f83d10572)) (q (w 0x111618f867106c6 0x9bc34e86dd0cb1 0xd8c33882690706 0x18ec2228ac31d72) (w 0x20945ba863f0636 0x18f44ad831f1bca 0x256c4128b750b6e 0x9be18f863d1bca))) (q (q (w 0x2f5c38285450001 0x2e841e886310dd2 0x254a222c31f104a 0x165c11586ad1b92) (w 0xc7c6f2895d0f12 0x29aa269c63d0c7e 0x134c1d883cf1fd6 0x1a741c2885703da)) (q (w 0xd8c1b5844512ce 0x9bc4ab863f0636 0x379433886770c7a 0x9c47d0426f863e) (w 0x18fc18d826f1d72 0x2902137c31f0c7a 0x2dea138c1c91672 0x39fc5604445805e)))) (q (q (q (w 0xc7c5bf82b30d36 0xda45eb834904c6 0x2852269c31f06c6 0x3426989dd0b7e) (w 0x47428f89528a27 0x1bcc44e81cf0366 0x2554025874b02ea 0x281479d8a3f050a)) (q (w 0x1dec4b3887b13ce 0xa7422a83cf0ef2 0xec473f8ead07ce 0x258474d8da105d6) (w 0x1904307893f1182 0xd1452980190bee 0xe442df80a116da 0x98c1b5823d04de))) (q (q (w 0x4fc18f836906c6 0x14a43a0401989a6 0x20d440f88451042 0x12c0428da28097) (w 0x29ec025cb431196 0x123c51081811686 0x5d430882250c8e 0xe1428f8f210a92)) (q (w 0xf441e782bf13da 0x8f428983b10742 0x2845d0882509a6 0x174c0078f13088a) (w 0xd8c1318671069a 0x22aa08ec31f06d2 0x29543ff88ad1fb6 0x74c5a1804b1d4a))))) (q (q (q (q (w 0x12445108181070a 0x5d4374848f13da 0x3c8427f816b0a92 0x174c5d08825027e) (w 0x3c4c222831f0ce2 0x191c57b8e9b04e6 0x47474d8b1709da 0x8f42698513001e)) (q (w 0xd342e9836904c6 0x28418f83630ce2 0x476181889c8097 0x64137804b1429) (w 0x255408e89668097 0x3dfc43d83d102e2 0x3a6c10a8e8518ce 0x12c16c824f0c8a))) (q (q (w 0x132c33b85d3069a 0x98c00c8ba10ce2 0xc7c1b4836309a6 0x12e7bb80198a26) (w 0x4762bc86db0675 0x115a09cc3850271 0x71a0e9c3fb0d1e 0x13646aa40b18162)) (q (w 0x5d46ed426f87f6 0x9341c18366850b 0xcee0438842853b 0x33222bc3451ab1) (w 0x169457c44ed85d6 0x14ae0b8906289ff 0xc6a2a4c6850cdd 0xffc5f3431b8c7e)))) (q (q (q (w 0x18ce00690508ac3 0x74a330c15b1461 0x2bac61541d38806 0x1a260058ac48d03) (w 0x3cda34dc5632111 0x8bc02146db87f6 0x9be201826e8087 0x37e236ec0c919d1)) (q (w 0x6bc80446f39572 0x1a2e1fd868a8e0b 0x2cba3a0c00d0ed5 0x83c14147438392) (w 0x1d2e07d851c8507 0x1eda256c1cf0959 0x3245b0476782e2 0x1dbe24e90128ed7))) (q (q (w 0x5ba3c4c0c91a31 0x172c3ca416f99a2 0x2960528a448f2b 0x1a2a2e2c6b30b89) (w 0x6ec81244038806 0x1a2e0bc90328377 0x5ba3b7c0890edd 0x27c40da416f8f72)) (q (w 0x39323d3c08505d2 0xba405347b183fe 0xf441e68e7e814f 0x1ee60bc8a848f6f) (w 0x6da088c1930221 0x42c7e841938d22 0x7f406781ad05fa 0x20162178c288d23)))))) (q (q (q (q (q (w 0x1264403c61519bd 0x20ec3a6895c9183 0x247e0268a329197 0x46446a4939837a) (w 0x1ab43c5494d90c6 0x256e174901492a7 0x264a48fc1c9123d 0x2a6c51c49638bd6)) (q (w 0x3f040d3496f8772 0x21ac352885092ef 0x21145f088329313 0x55449349999056) (w 0xb524d2c89d12aa 0x98460842d582aa 0x61602e818484c3 0x26324d4c43f07ed))) (q (q (w 0x1abc55649ab9c76 0xafc46849ad8f16 0x26ee56b8f351836 0x270e0e481a915f1) (w 0x36fa4e4c28d0689 0x306a4e8c72d167a 0x25e24f6cf35057e 0x33b24bcc13f03fa)) (q (w 0x2ccc4cc49f186ae 0x24042424999906a 0x27dc43549018bfa 0x27f677188a293ef) (w 0x24f24ffc55b12cd 0x28065768877078e 0x2552346c68d1c41 0x343c28c49ff93fe)))) (q (q (q (w 0x28c60f98c869457 0x28e62a88d810aa5 0x416a522c3b917c9 0x336c1154a4d88a2) (w 0x16a43de85a694a7 0x22040f188348b4f 0x126449b415782ae 0x295619686fa8f7b)) (q (w 0xe1401d81110275 0x7dc09a403b8272 0x36644dc4111806e 0x125c77c4a7f92c2) (w 0xa0a542c5a90b5a 0xe5c1ca804f053e 0x29240038282809f 0x4be212812e800f))) (q (q (w 0xa0e2cb82971d35 0xf9a14bc3d30449 0x205c4fd8b071906 0x41c3da43959036) (w 0xc842728e3e87cf 0x22cc31e8770884b 0x229c5a68aa11a4e 0x1236246851e8ee3)) (q (w 0x33bc1b58abf1165 0x22641758a271eea 0x1f0c4fd8e150032 0x132c450843b0a76) (w 0x11f428c89d5091e 0x22b432280a10aaa 0x16dc0e488a90c7a 0x1dc400c8e148f6b))))) (q (q (q (q (w 0x28445487b5082a 0x60423e86450c82 0x12347ba86db114e 0x19dc0e48e54891b) (w 0x1b3c36385b706d6 0x3b6c76c886f1eea 0x15e45a6857b1166 0x1554453848d0002)) (q (w 0xe14365448d9b4a 0x229c16e8da48db7 0x1dc6709848d1eea 0x1dc43dac1cf1105) (w 0x1ed63da88a6902f 0x2a84217851f1f89 0x351415c82bb046e 0xaec15c8fc490df))) (q (q (w 0xfb43dd8ba29107 0x1d6480088851152 0x40e4008817e8f77 0x260a2c5c5790b16) (w 0x1eec80148a78eb2 0x229c2c785550b16 0xb4c590458b8af2 0x3bac1c5851d02fe)) (q (w 0x105c2db81c90b16 0x2a84216836b082a 0x21bc441851f0d9e 0x8dc11782e11bd2) (w 0x15e415882b90576 0xcc21c42d39a8a 0x3c7406284f90bc6 0x1274583870d0f3a)))) (q (q (q (w 0xd2c09a403385ee 0x3b4443b40c58276 0xd2e75e892b028e 0x6f21c5c685172d) (w 0x9f44af44398d52 0x1eee0ec87e08b17 0x24423f0c1d91051 0xe2c30d486f9f0e)) (q (w 0x27567a4864e9107 0xb02262c49d0989 0xadc6a78bab1082 0x310a544c3d10dd2) (w 0x2a240bc811d14a6 0x2eac27482370d1e 0xeac6a7863119e2 0x4761e886e9056e))) (q (q (w 0x4743e9851d060e 0x1ba415b83a71756 0x13bc160411d87a2 0xf44160cd4f0b0e) (w 0xc1e08e8579056e 0x18cc4208a2b1eed 0x191411b811d0af2 0xc1e1e883070dca)) (q (w 0x18b4146816f2071 0x4742bc83d109d2 0x15c169886882df 0xb4c161468f87a2) (w 0x1a3c0be8e6f00fe 0x191c75a82870756 0xf4427482350d2e 0x5bc08e85790b1e))))))) (q (q (q (q (q (q (w 0xadc160407f860e 0xf4408e857900fe 0x2a845ba8e0880ff 0x2e2c31882d30b0e) (w 0xf4411b811d00fe 0x2d6c644817c80ff 0x342c789858f0af2 0xadc10b86e91bd2)) (q (w 0x3a6c2cb8bd70a26 0x3a6a03fc3d100fe 0x16a208ec2bd056a 0xfac1f485ab025e) (w 0x279c39287790f92 0x313a0b7c3b70e5a 0xfac15180df0662 0x27ec0c7818d07d2))) (q (q (w 0x2d2400040df8e52 0x63e32d8cea82fb 0x37c0ef86db103d 0x3dbc7a2883706a2) (w 0x203436b86770cbe 0x1f0c54787011022 0x158c34d814b1c32 0x11942fe40df878e)) (q (w 0x62406142a388be 0x128c3878a730d26 0x3241a4861a8313 0xaf679a8abf0716) (w 0xb062a783df0a95 0x3d02169c155094d 0x3f0c36543078b22 0x211c0f3885c8663)))) (q (q (q (w 0x117e0ef888087bf 0x27b479a814907b1 0x138464d44a79962 0x161e75f8b4c89d3) (w 0x12e215ec9ed0579 0x218c41d8ebf1e6e 0x19244d081df03c6 0x22a4024883a8b23)) (q (w 0x26da2fec0930112 0xf1c63c86478c82 0x16dc0e48885137e 0x1a3c31e89b88d1f) (w 0x26e2347c9a10302 0x19044db863d18f2 0x15543474697937e 0x1a3e2bd85790aea))) (q (q (w 0x22a41c3871312e1 0x20ec10181fb10c6 0x1de43be89e70066 0x26fc2db81c902b2) (w 0x1b1a2fec5fd110a 0x1644219815916e2 0xf1c2ba85550bfa 0x15ec4428579137e)) (q (w 0x26845a6868f12ba 0x17bc0e48e268867 0xf1c21989b91502 0x15ec5a689bf110a) (w 0x10ce2aa89a10af2 0x152a2bac7e1112d 0x13842638d0108e6 0x2740df44739db6))))) (q (q (q (q (w 0x72459c87ea898f 0x17f60aa85408b23 0x1a3e1748085017d 0x221234dcb5306cd) (w 0x12a372c9bf078e 0x7ec59c404b88fa 0x4e40ce813a8e1f 0xe14202859f086e)) (q (w 0x3a2c71886ce8273 0xf740f88b38833b 0xa6c18282c31272 0x24e20f8c04b0016) (w 0x112402581f11b5e 0x9c20f8c47108de 0x11c40f881c901a2 0x1a6c32080270056))) (q (q (w 0xabc5818e83033a 0xd8c31e86cb068e 0x19140258c23049a 0x4e42a74027870a) (w 0x101422d86cf0076 0x1a1c0ce869b004e 0x38dc1a382af1bf6 0x18f41b18b030d96)) (q (w 0xe14611824d0c82 0x1914025800b001a 0x24cc22189be804f 0xae4a3899f1326) (w 0x6f46c789730d5a 0x4e61b58c968077 0x6040de891f0b6d 0x67634386850ba6)))) (q (q (q (w 0x13ac0ce8641101d 0x18f427b41f1801a 0x6760ce81f107f6 0x7c667689e913e5) (w 0x3dda138c00d1b99 0x202c058419d833a 0x34005819d1672 0x19145a0419d95ee)) (q (w 0x28447289328537 0x25cc41d8aef0c8a 0x18f414d86ad2046 0x1c3c0fa8641027e) (w 0x12c0de8b390162 0x1ec4431429b95ee 0x29c1bd81192046 0x21fa053c6ad03b2))) (q (q (w 0x20ec24a8efd15de 0x9f41758433014e 0x25cc49986450142 0x6f43568da51b1e) (w 0x12c0ce86410536 0x38aa053c63d15ee 0x29c57b81bd004e 0xa6e57b804a833b)) (q (w 0xea157caf71eed 0x16a42aa89ed0c82 0x1dfc767819d14e6 0x363c0de8a270d5a) (w 0xdfc31e80a70096 0x12e1b582af0706 0xfb41f482e11f09 0x12e57b804a833b)))))) (q (q (q (q (q (w 0xabe5aa8f6706c5 0xabc7bb8abf0075 0x29c02586410536 0x1ab44b5404b8c7a) (w 0x29c025899315ee 0x9a025c6450142 0x29c025859115ee 0x1b9c5d583d8804f)) (q (w 0x3c8407c84d28097 0x16da053c31f1742 0x2dca14dc0c916e6 0x3afc2db85b3102e) (w 0x2be411280310392 0x12cc35c8af8855f 0xd3a161caf90062 0x2a405043059d7e))) (q (q (w 0xdee3538884868f 0xf661d885971401 0x39421eec69f1119 0x279221bca2714ea) (w 0x42045d7445b86a2 0x12442d888ae88df 0x13ae1dc8f3888e3 0xd44358851d121d)) (q (w 0x1ac45c4890e8b23 0x1a6e355801f06a2 0x1a6c387c63d0001 0x1aac00f86b1121e) (w 0xee439c471386a2 0x156c21f853b151e 0x132c27086771f36 0x37940eb851d0662)))) (q (q (q (w 0x7c15e89bf0c76 0x18f44ae83910d56 0x1ac448785b11326 0x1abc1a889e50e26) (w 0x1ca626d8b748e4b 0x27ec31f8d7b0141 0x156c0f785ab0faa 0x124438982bd137e)) (q (w 0x3d947a287291326 0x1aac00f89e509b6 0x268439286b1121e 0x3e6a389c6af06a2) (w 0x136c7b2871308e6 0x268431e87250e52 0xd44358890f0d5e 0x31d2239c6ab003e))) (q (q (w 0xe4444283bd0ac6 0x452885b0877b 0x243c355801f0d36 0xb4a389c3510d62) (w 0x7fc4548fe50772 0x2dac33b83bd03ea 0x16cc28e84cb0e26 0x26fc7cd89a108e6)) (q (w 0x243c34d8001057a 0x2794355801f0d62 0x422a169c6af06a2 0x14f4701813f1626) (w 0x204440c8a8f14e6 0x11cc6cf83b90dae 0xd4434d8f9b0ab6 0x1f242f58e028e27))))) (q (q (q (q (w 0x156c4549061151e 0x19dc38947259326 0x3e6c2398d9f0e4a 0x415e89bf12ba) (w 0x264c358890f0d36 0x1aac00f86af05a6 0x243c649835113ca 0x1642389c3510d62)) (q (w 0x19dc38983bd0996 0x415e89bf1f36 0x7c358890f0d36 0x1abc1a889e50d56) (w 0x2841dc87808b23 0x422c0f7883b20ae 0x11cc6cf84990bd6 0x26fc16989930b22))) (q (q (w 0x243c34d8001057a 0x2794355801f0d62 0x1646357895d06a2 0x2d1417a8353009d) (w 0x2f841f48d1f1dba 0x267c2398d9f0772 0x1a6c7cd855b0d5e 0x27ec380881306a2)) (q (w 0x380c027c7d50f96 0x264c24c855b0b22 0x367c15e89bf05a6 0x1abc4ae8f9b08e6) (w 0x7c4f2869b0002 0xd44358890f0d56 0x19c4272882685a7 0xcc21a9c6850a92)))) (q (q (q (w 0xb4c1c8832b8656 0x2794355801f0d0a 0x27c44f9433186a2 0x55446284eb0ef6) (w 0x1aac00f88a90bd6 0xee41a8869b1f36 0x13ae3578331137e 0xe44355832b003d)) (q (w 0xcae169835113ca 0x1b4c40d89fb19d9 0x1b3c2aa81c906d6 0xb4c4d08f2f0b6e) (w 0x19dc3578331137e 0xd444f2832b0d0e 0x26fa2c8c6ab003e 0xdac357833119da))) (q (q (w 0x20ec788878a8bd7 0x132c0f78419077a 0x243c5fc851d0a3e 0x3e6c355801f0d62) (w 0x26fc16983510d36 0xcac33b86af0662 0x1b3c2f584eb0392 0x1b4c40d89fb13ca)) (q (w 0x3e6c2c889930ab6 0xcac33b83510d36 0xef63578331137e 0x106630a864103ad) (w 0xb4c2398d9f077a 0xd443578331137e 0x13ae1758bb8877b 0xd444f28d9f189a))))))))) (q (q (q (q (q (q (q (q (w 0x11cc6cf83b90832 0x1abc19889bf05a6 0xd444f283bd0d8a 0x13c2d543bd8656) (w 0x6044c9855b0922 0x27941958687077a 0xb4c4d086ab003e 0x26fc1a8869b1f36)) (q (w 0x3d140f786af0662 0xef40c08a211326 0x1a1c16986af1342 0x7c1a889e50656) (w 0x357440f404f8d56 0xcae1a98f3485a7 0x1e1c3bb84430f8d 0x20d2198ca9f0f22))) (q (q (w 0x20821a9c8af1aba 0x264a06fc83301be 0x7d46eb43bd9c56 0x16460fd8f088833) (w 0x16aa2f5c1f90381 0xf4c74d469b90e6 0x316c31f89ca8da7 0x24ec4c58155087e)) (q (w 0x210c5bf8b4903b2 0x18404c805d12ca 0x271454987ab015a 0x3c5a04cc8b1068a) (w 0x2644e747138402 0x2a45fc87aa8133 0x26a204cc9cf0132 0x2594265898b03b2)))) (q (q (q (w 0x13a445888431276 0x27c78980b30a3a 0x273c0408099015e 0x13841604099938a) (w 0x22344c585d70b06 0x12742568ae7192e 0x210c04381d9013f 0xb844688cdb05f2)) (q (w 0x22c44d882df1b82 0x27a059c36b0682 0x26c404381d905ee 0x724023409f9162) (w 0x33c37484950d22 0x27c42180371736 0x2d6c66d84db080a 0xa6415982b7056a))) (q (q (w 0x18fc4e580b314b2 0xdac49d864512ca 0x346c1b38b7b0612 0x11e4d8800b049e) (w 0x259404fc2d51315 0x29243228d5901da 0x2cdc184832d04ba 0xe5c1f583e904f2)) (q (w 0x2a5456f87790732 0x273c4d7872d13ce 0xe44458834506a2 0x138404f40b3938a) (w 0xcbc28e87c10996 0x27e4e288b112ca 0x241476e863d1395 0xe5c3b487790c8a))))) (q (q (q (q (w 0xe643228b3681db 0xc3c69487790ed2 0x2438d875d0246 0x142c4a788e301ca) (w 0x3b4022839106a2 0x2600d865b0f56 0x18f41cc847b1395 0x2402389051f26)) (q (w 0x6cc040809f084a 0x26f432d80b3036a 0x231c4e283911162 0x2594389833a8013) (w 0x223415386451336 0x2c8a00dc9b1076e 0x262c2708b8f0b4a 0x4fc0a28155111a))) (q (q (w 0x210c30984c4813f 0x2c1c2c787130dd2 0x1cc44cd89651396 0x6d415386450c7e) (w 0xec445889b10036 0xee44e983b7111a 0x11c16d80988037 0x244de865b0036)) (q (w 0x264588345013e 0x3a5a00dca81069d 0x1b1462840478b0a 0x14204cc6310cb2) (w 0x1460f683790a66 0x30da04fc9fb02b1 0x154c2a7843b0aaa 0x1f247a6854a8167)))) (q (q (q (w 0x6d459f89e70876 0x2892059c0b3027e 0x183437440ed88ca 0x5660ae8a108247) (w 0x2eec7408e490b81 0x2bfa153cdef074e 0x15e42a8406d80da 0x1df435a8daa856b)) (q (w 0x136c70842b78daa 0x218c43087590583 0xc3e5c4800085b7 0x218416d850919d6) (w 0x1c3a16dc63d13ee 0x218416d82c10af2 0xcee3ac886285b7 0x111482342db85b6))) (q (q (w 0xb6c4268645050a 0x39bc568851d0a3e 0x2fe43ac434f90a2 0xd3e7f18863069e) (w 0x1d647f284450a3d 0x11960b6884d10c6 0x23d223dcd4b0c69 0x11ec42884c597f2)) (q (w 0x13a61a78465038e 0x13a42ebcd4b1099 0x702232c465038e 0x183623284e982e2) (w 0x1fd45a58d7110d9 0x7c56d806b02fa 0x2144355845b1892 0x1274175885f1096)))))) (q (q (q (q (q (w 0x1e84624406b90ae 0x1274035812b0c6b 0x20403080ab10ae 0x1ae0e4817105d6) (w 0x211c0358e451fc9 0x2e1440f860d03ea 0x213c232800b02e2 0x1ae16d8867069e)) (q (w 0x2dba1a7cedb1699 0x23842fc88650c86 0xc242aa85b10922 0x2a3c1cb854114de) (w 0xedc3bc8d570ed2 0x216c42382f71ac2 0x57440f81c90996 0x71428e813f02e6))) (q (q (w 0x214c7f281c711e6 0x219c005801100d6 0x4ac3d0446585b6 0x3f940e08c490392) (w 0x215c4278b41093a 0x2ac054805d103e 0x219c2328081012e 0x3fec428446585b6)) (q (w 0xb14035801f0d56 0x175e5fc85d68c1b 0x35843bc8adb1891 0x215c0fa849d108e) (w 0x164456981c1103e 0x219c2eb860d0142 0x1194035885305b6 0x219c17b81c70baf)))) (q (q (q (w 0xbac2eb460d85b6 0x39bc0fd884f037e 0xb6c433860d103e 0x183607c851c8baf) (w 0x2e2419d4691909a 0x7d428e80f90306 0x175c0358465038a 0x1ac6a5869080d7)) (q (w 0x3902035c4650bae 0xf8c42386510b1e 0x119616d8867076e 0x1c4a2ebc58f0b65) (w 0x21240ec881f10c2 0x216a348c06b044a 0x418235acc851712 0x147426585b10aaa))) (q (q (w 0x216c777881f0966 0x1a44429806b1092 0xcec5c48a8f13ce 0x11942f2886a8d8b) (w 0xfb4436836b157e 0x1de43fa8cef1dba 0x1a4442982eb0d8a 0x218c16d88670676)) (q (w 0x12e416944659772 0xaf42d8886d0922 0x2843218865061e 0x100c23288570d6a) (w 0x21844f386a110d6 0x1a44429806b1092 0xcec43182db10ce 0xee43dd881e85a7))))) (q (q (q (q (w 0xaf42d8886d0972 0x216c0aa89f70806 0xb6c43388611712 0xcec429806b1092) (w 0x3bda187c46510ae 0x5140c6867d09fa 0x28046778ced0dae 0x15e42bd886d108e)) (q (w 0x15542848001083e 0x1c8c4088465061e 0x196c34882d30ef2 0x215442588530676) (w 0xb6c433886110be 0x3f92169c06b1092 0x423e830f8032 0x2142232c2d31712))) (q (q (w 0x119419d44fd91ea 0x119415e898888cb 0x30143048d688a13 0x8141e986d30dd2) (w 0x142418f81050972 0xb4c03582db10c2 0x142623285b30b62 0x334466d86331099)) (q (w 0x301431b84c90c86 0x12e410283d30dd2 0x1ac16d88611e5e 0x1fc23285b30b62) (w 0x3074463460985a6 0x13f428482db0c12 0x136c25c44fd8a12 0x142623285b110c2)))) (q (q (q (w 0x1a3c3b787a12015 0x21c321884f10c6 0x207c42f88551096 0x219c03588490a12) (w 0x16cc0e4849105b6 0xb4c23285b1061e 0x10fc74b885a8c13 0xbdc0438cdd0876)) (q (w 0x1854284881f040a 0x219c187860910ca 0xb4c035884905b6 0x16c424885b310da) (w 0x1ae19d846509fa 0xade1f58395056d 0x2a62169c34f0001 0x156c7d642db810e))) (q (q (w 0x155c2ac8ab6861f 0x321c6eb8c068677 0xe5600088f4869f 0x21747f0834f07bd) (w 0x7a1a7c1c913d6 0x356400f43df9b16 0x13f6462801e88cb 0x142641480871219)) (q (w 0x247441f808914fd 0x45c035460988fa 0x3e0a33ec0410c6f 0x15e42a745d38ba6) (w 0x1ad65d384748d23 0xe5a33ac675003d 0x2d32185c3bb0616 0x7a1ddc0011db2))))))) (q (q (q (q (q (q (w 0x460d46c594c6 0x17ce58185f28da7 0x482304c60912c1 0xbcc00f41218c6e) (w 0x18de5fc801e85e7 0x3c5418280010929 0x1c3e1578aba860b 0x380425c86870d95)) (q (w 0x123438783050b72 0xc14811448d8392 0x1ed40e4848d039e 0x123657c82250062) (w 0xc457c84c30d71 0x75440f448d891a 0x764424470f9046 0xe5a387c70f03d2))) (q (q (w 0x39fa38dc1550772 0x74440347238796 0x26e46b6864683a3 0x2abc4df8c3b1266) (w 0x11441fd89a109b2 0x264c2598b4e8c8f 0x26f2323c63d0c8e 0x26fc3518a1f1886)) (q (w 0x264c454893303a2 0x1244259817302f2 0x10744db848f13de 0xffc32389710c82) (w 0x26c00589a107f6 0x28431e89b908a2 0x2b8c50541d18c8a 0x24ca323c97113c2)))) (q (q (q (w 0x26fc3ed8d6d02f2 0x26e43238993110a 0x26dc32280a10c7a 0x10741fc8d870c82) (w 0x744510848f0016 0x26c22889a1110a 0x1b9434b464792ba 0x3cbc11285550af2)) (q (w 0x107432380a51d7e 0x123c32280a10016 0x268444281d11442 0x7464ae809b08a2) (w 0x191e5b480891d75 0x7a351ce331161 0x196c19444e189c2 0xc5e18b801e8653))) (q (q (w 0x7a338c671003d 0x19cc00f466f8cde 0x1c96521801e8ce7 0xc9a334c669003d) (w 0x196c27743278cb6 0x1a16342801e89df 0x7a26fc4df003d 0x139400f44e789ce)) (q (w 0x19ae335801e89cb 0x7a18fc31f003d 0xc8c00f46878d0e 0xc86190801e8647) (w 0x170a39ccb49003d 0x196c5bb45c38cb6 0x1d765d0801e8eb3 0x7a3c0cbdd003d))))) (q (q (q (q (w 0x2dec00f47879836 0x15862b0801e8f63 0x7a3b1c763003d 0x209400f45778aee) (w 0x1f2e661801e8f6b 0x7a1fec65b07f9 0x309c00f47d39a06 0x1f8667c801e8fb7)) (q (w 0x359a405cd0b003d 0x196c670480f8cb6 0x5260a4801e902f 0x7a3b5c65b0ed5) (w 0x196c6ba48199a92 0x20866a3801e903f 0x318a36ec65b0db9 0x196c6fd48258cb6))) (q (q (w 0x20de6c6801e904f 0x7a423cad7003d 0x39dc00f484f9b9e 0x1a7634e801e90bb) (w 0x7a430cb89003d 0x236400f48699d22 0x21ce5c3801e90d7 0x7a43fce9b003d)) (q (w 0x37a400f48c59916 0x1f5e3eb801e91a3 0x170234cc65b0d31 0x196c75045c18cb6) (w 0x238e761801e91b3 0x7a47acb17003d 0x196c5ae49059cf6 0x262679a801e923f)))) (q (q (q (w 0x7a4d0ccb1003d 0x3c8400f49a99826 0x11fe32d847e9363 0x3dda4e7cfab003d) (w 0x196c46349e98cb6 0x27b632d9000918f 0x7a4f8c65b1f3d 0x2afc00f49f7a052)) (q (w 0x1a2e32d868a9417 0x7a508ca15003d 0x2a4c00f44038806 0x2896656801e942b) (w 0x7a082c105003d 0x196c82c423b8476 0x5fe32d817e9457 0x7a521cd37003d))) (q (q (w 0x196c60c46898d12 0x27764ee801e94a7 0x7a0cdc65b0335 0x167400f40018002) (w 0x296669f801e8b3b 0x7a2cbc597003d 0x3ea400f40838106 0x115622a801e94c7)) (q (w 0x7a537ce9f003d 0x196c3c44a759ae2 0x19b6336801e8f13 0x7a2ccc599003d) (w 0x196c22c4a7f96fe 0x2a067eb801e88b3 0x7a1d2c65b0749 0x152400f4a8999aa)))))) (q (q (q (q (q (w 0x2a36571801e8a93 0x7a3f9c7f3003d 0x2f5c00f461f8c3e 0xc6e18d801e9527) (w 0x21f200cc019003d 0x3cec00f487d8cb6 0x134e269801e9533 0x7a22bc457003d)) (q (w 0x3c4c00f45138a26 0x210632d88409537 0x7a222c445003d 0x196c51c4aab995e) (w 0x186e30d801e9473 0x7a441c883003d 0x1a3400f417d82fa 0x26ee4dd801e8d1b))) (q (q (w 0x229a141c283003d 0xe2c00f48a78cb6 0x1096212801e8717 0x7a08ec11d003d) (w 0xcac00f496f92de 0xf661ec801e8657 0x7a183c307003d 0x1ca400f40098012)) (q (w 0x9c632d82708e53 0x7a15ec2bd003d 0x136c00f4abb97aa 0x12a6254801e89b7) (w 0x7a253c4a7003d 0x196c15340a7814e 0xb06160801e854f 0x7a169c2d3003d)))) (q (q (q (w 0x1b4c00f43bb8776 0xc16182801e8cb7 0x7a246c48d003d 0x161c24a401f8e3e) (w 0xc843a589e88b0f 0x1c7e47883290da7 0x1ab4353863712d5 0x29d44f2496b9326)) (q (w 0x346c184ef0002 0x376c0ba86450c7e 0x2bc0e281fb1912 0x2ae41534a758a3a) (w 0x346c03f839f0746 0x18fc6ed8a750f62 0xe3a153cdc70c86 0x1a646e087a30d8e))) (q (q (w 0x1ec468d83410746 0x371c31f8ddb06ce 0xa9e15380af1912 0x2f7a53acd8309dd) (w 0x10fc2b84ab9854e 0x101c7cd81d71b2a 0x11c426585718a3e 0xa9c55c80010a3a)) (q (w 0x2bc0e2813f03f6 0x5d432186450c7e 0x4fc2b842a79bb6 0x376c0ba8643115e) (w 0x132c15386450c7e 0x15c4611820a8ae3 0x2bc0e28dc7054e 0x1ec22b8c51d1cb6))))) (q (q (q (q (w 0x371c2b889e5118e 0xd041d18c148ae3 0x376c4f283671a36 0x2bc2b890571b8e) (w 0x211c420851c9573 0x1b7a420c00d1bde 0x36546d9884f0cee 0x2f7c7cd8d9f03ae)) (q (w 0x1914321863f1616 0x4fc14383a11082 0xe86321863f0b7e 0xbe43d18627001d) (w 0xe8416f83a70496 0x18fc6ed81751cb6 0x2bc11982a71b8e 0xa9e2b890571572))) (q (q (w 0x174c00782d10d91 0xb7c12582f90f46 0x376c11982a70746 0x15c482b8dc70c7e) (w 0x113a119cab9015e 0xdfc1d182df05f2 0xd9c3d88d1b053a 0x371c2b88ab90466)) (q (w 0x116a119c0af1bb6 0x34f41d383e10d0a 0x86c0af8a6f0ce2 0x8ac116821918ca) (w 0x92e0b681710466 0x92c0ba864502fd 0x2c52125c23302da 0x18dc3c542a789c2)))) (q (q (q (w 0xb4611986af0d56 0x18da1d0cacd1559 0xb5c1d7457197be 0x71c2b8831d19ea) (w 0x92c11982d10742 0x4a119c24b159e 0x2032125c2fd05f2 0x57456742d19c1a)) (q (w 0x376c567821485fb 0x1b9c3178694863b 0xb5211cc2390dd2 0xd144d445718996) (w 0x189e481864e8ba7 0x40da317c1ed069d 0x12645e94695990e 0x1b7e36688288d93))) (q (q (w 0x21d2374c1f51c99 0x244c2c7880d83be 0x244a420c85103da 0x245c0f381e30dbe) (w 0x244a427c8410dbf 0x213c43a858f03de 0x1e640838aac9207 0x29be48b8c9f1e22)) (q (w 0x29bc26381990f31 0x24620ccc917193e 0x66423b4a6f8d42 0x21d42c789031052) (w 0x6660e48841109e 0x210648b86cd08ed 0x27415485671559 0x6fc063c0c7012e)))))))) (q (q (q (q (q (q (q (w 0x35142e7813a8acf 0x3d942b382a90a86 0x4ca2b3c917021a 0xf541eb8d2d04d2) (w 0x31c0678567035a 0xaa40cb81108267 0x31c0998111837e 0x31c08880d0818f)) (q (w 0x44615481c0818f 0x34b2063c0c7013a 0xf41548f891f1e 0x72442080c7006e) (w 0x1b7c43a40c78332 0x203442840c7818e 0x29bc4904133818e 0x7b478b89128333))) (q (q (w 0x31c42881c9122e 0x4ce2ba80c78266 0x4cc0f78f4f1225 0x20a45f480c71052) (w 0x13dc0cc40c7818e 0x3afc28285b70986 0x79c48981c9092a 0x77c42881e31052)) (q (w 0x161c0e48de710ea 0x78c41481e71226 0x21d40ef8851122e 0x27455640c7818e) (w 0x131c5564097812e 0x72409a8107032e 0x11da099c0c700e2 0x31c48b81331d66)))) (q (q (q (w 0x65e15c83da8267 0x34425c81c508ed 0x4d40868133122e 0x11da099c0c70392) (w 0x245c09980971e2e 0x31c0e48135020e 0x72408884768267 0x4460998037018e)) (q (w 0x44448b8eb3018d 0x16dc5288d268223 0x7bc4898b5f0b66 0x20a406381c9122e) (w 0x72478b41118222 0x20a2063c0c7122e 0x44442880c703d2 0x4ce1fe8f24818f))) (q (q (w 0x244a0ccc4cb0cdd 0x44442880c703da 0x44648b8712818f 0x16cc6c2800116bd) (w 0x6fe48b81f50dd2 0x16dc0df8f4f0265 0x4ce48b81f513ca 0xb6a0dfcd850b65)) (q (w 0xee464642a995b6 0x1a14491861519de 0x349a16dc0c70cee 0x369c2018f2f168e) (w 0x15421edcbdf122e 0x2444242857b0876 0x1de409f815515b6 0x31c1dc8cef0f76))))) (q (q (q (q (w 0xbdc24e8133112e 0x248c2c782bc88ef 0x4444148bdf08ee 0x4cc44b81110a12) (w 0x242448e83db121a 0x11de2bd800087b7 0x2f7c48b8da70582 0xf6c31e83db098f)) (q (w 0x12ec48743db93ca 0x4cc0638d8508ee 0x245c1ed839117be 0x24442d9858f1246) (w 0x12ec49145679c9a 0x131e31e84c68aeb 0x131c48b84031e5d 0x369a2e7cbdf13ca))) (q (q (w 0x245c2e78d27168e 0x121402083928b9f 0x3a5c70e843b09c2 0x31fc34289e48727) (w 0x3a3236fcbdf07b6 0x1de43fa83ed16ce 0x225c06389e50552 0x243424e82f70266)) (q (w 0x20a4263891d0b9e 0x1b7c2ba480d8222 0x2f7c06383931222 0x225c28483db0722) (w 0x24742e7890d093a 0x243c0888829098e 0x159c0ff8133101a 0x349c2d780328727)))) (q (q (q (w 0x10447583930e62 0x173c4868509101a 0x159c0ff84c7123a 0x31c48b81111052) (w 0x24ca019c133112e 0x18c422d88d107a2 0x44623986af0d56 0x5a099c4c117f9)) (q (w 0x79c49641e383c6 0x17bc099439390ee 0xf6c64f8e7887b7 0x262a11bc631046e) (w 0x146222dc88d0296 0x7b422f4473976e 0x1a4427f445f869e 0x3b741758d888983))) (q (q (w 0x5c0f788ce898f 0x14264088c9489ff 0x3242c4456793f6 0x15d613880948193) (w 0x1b322c4c5551c05 0x1b0c46745af8192 0x1a46520809b0b9f 0x123a361cd390b55)) (q (w 0x2eca366c09b1442 0x1faa36fc9f302aa 0x2782406c1c90b6e 0x1940d24841804e) (w 0x324366406580b6 0x1b360fe8aa6834b 0x24f2427cb4107d5 0x2be2475c98d0dbe)))))) (q (q (q (q (q (w 0x3dc2032c1c900ca 0x1ab434b4903809e 0x1ebc28b46978142 0x1f4479347af8b5a) (w 0x36cc3e8c4a31696 0x367c0eb8f9b1e8a 0x13bc00049179b2e 0x1e47f981a89243)) (q (w 0x1016064840480f3 0x287a537c0c91541 0x3240c04a1f8192 0x2a860648b748303) (w 0x4a00ac0c90029 0x32400740138192 0x2a9e0648c42801f 0x160a3e9c0c90fa5))) (q (q (w 0x32464f45838192 0x27be06489ee9573 0x3552557c0c9155d 0x32425c4abf8192) (w 0x2b060648e108973 0x21aa561c0c91d01 0x32474e486b8192 0x2b1e0648d84958b)) (q (w 0x3442569c0c9199d 0x3245964ad78192 0x2a8e0648aa295bb 0x366a041c0c90105) (w 0x3245a64ae38192 0x2ba60648d2695cb 0x2a02575c0c91ec9 0x32427d4a818192)))) (q (q (q (w 0xb7606482dc89f7 0x2d8a03bc0c900ed 0x3241e14aed8192 0x19fe064867e8787) (w 0x288238ac0c90e29 0x3242f84a218192 0x2bc60648e828be3 0x1732404c0c91011)) (q (w 0x32430d45cd8192 0x220e06488828c37 0x35924ddc0c91375 0x32478b4b038192) (w 0x29360648a4c9613 0x3cba389c0c90e25 0x3243944b158192 0x6e064801a8e53))) (q (q (w 0x161a254c0c90951 0x32416045878192 0xeee06483ba8583 0xb4a182c0c90609) (w 0x32452142d38192 0x119e06484669487 0x6fa125c0c90495 0x2fd41f440c98192)) (q (w 0xdfc5628366837f 0x1a3c3ea4ac5846a 0x25242a885550d26 0x76e0ed89a311ae) (w 0x17f61f983f10bf9 0x8261f983f10411 0x17f42a082fb1135 0x251a17dc3f307e2))))) (q (q (q (q (w 0x2c244a2468f8d5e 0x12340ec81dd105a 0x240a349c1c91136 0x21844a048d786a2) (w 0x253a481c9470d5a 0x1a844a349a38d42 0x15f62be8aa6962f 0x251a555c4df1555)) (q (w 0x253a58dc9410d5a 0x190449f4b17962e 0x2c8e0ba84d29643 0x1b0e1f983f10d85) (w 0x2cb615e863d0001 0x251c48186a1129e 0x111428f4b2f9636 0x3fc4928b319422))) (q (q (w 0x18ec31e8949127e 0xfcc1fa863f11de 0x156c58d868f1216 0x2cbc4a889031286) (w 0x7242b340ff928a 0x14ec53487c3151e 0xfc416085550002 0x2c6c481894307e6)) (q (w 0x268c597895101fe 0x2b024d1c947124a 0xd1423e87b50002 0x268c18f863b0032) (w 0x1a3c4858b1b01fe 0x3f3424140ff9206 0x16c415e849112a2 0x252c1fa83f107de)))) (q (q (q (w 0x240c23e800101fe 0x156c15e89509347 0x251424c862f0d86 0x250c55880011346) (w 0x11f418f80ff1296 0x1a3c48589490032 0xd1405346c39206 0x1a3c48589030d86)) (q (w 0x1a3c405890a8d87 0x1b0c32190189347 0x242c4d183831636 0x242c18f83690d1e) (w 0xfda361cb170d1e 0x204055889b0d26 0x240c4a183f307e2 0xfde49f86c3124a))) (q (q (w 0x17f409f81c71135 0xfdc3f487c10a82 0x109413e87770c06 0xfd41f88b211292) (w 0x250c361892507e6 0x242c0138b1b1206 0x21e21fbc93f0d1e 0x4fc0e487c11eb2)) (q (w 0x2b3c0e282fb05fa 0x240c4a186c3124a 0xbee347890b127e 0x2ed430988d112a1) (w 0xfd41f889490e42 0xec432180ff1296 0x1efc3e08b3b065e 0x226c34985fd02aa))))))) (w 0x250c361892505f6 0x242c1fb88ef1206 0x2fb8d1e 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(2,297137347494770285183347638311),(3,18943649122957368540276134029824450600),(4,41210814485549178256930170534673997856),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(12,102816619053134),(13,132506252435616),(15,136901345615986),(16,8301845569073558265992),(18,114910240563337),(19,136903090692231),(21,623989486508427838791505797152),(24,86871888756769),(25,123707273224246),(26,118209782333587),(29,623994323983093686772468932640),(32,963870386419859479),(33,53199119357152700186869899),(35,1139531115805499549),(36,123708548309137),(37,9335151500564874297500),(38,76170370379994962885828640),(39,483383),(40,4464548958985185861649),(41,102815008792721),(42,1058448728715944075),(44,6494024117452704669832),(50,67707963380129261694312481),(53,123709487775768),(54,136129065463146919049809389030130734678022),(55,2434149142818697482735793425457162),(57,136905372401833),(59,8080516178031825715357),(60,507612241893141447603477659787),(63,1139534413333717165),(65,6936818041063652671602),(74,1117024661265236065),(75,6715330995445109481526),(76,626472924402940925382088851629),(79,15975443379911454359581),(80,1425454),(82,123708950962321),(83,8338910223695779127410),(88,113810125045895),(89,542281209391555010140188172302),(90,411078048925822023393198867443441444667426),(91,297137347494716231541116469282),(95,8782530966338077492384473463119886),(96,62871780292669494613074056),(98,99516540985480),(99,12214255649),(100,123708950970525),(101,71334740848004539675189385),(102,8855491099955487432747),(109,871585958248666650676053016608),(111,539789010548616072404778049552),(117,8892168412026620747834),(118,2515288693821595278891962281033762),(119,127242468005662085500534803),(120,123616354638624696568184866),(121,1657386792527921199),(122,9187564034427402510510),(127,16174170179),(129,8377647825138995449960361045000223),(130,1139528917520367730),(132,7859258829188887683219),(136,139104395567159),(141,87421711687819),(142,842273747243212914),(144,1013393482733314071),(145,9335043406478376927403),(147,995415378846400712),(149,15975704552955713945614),(151,25942769225122153660669548427196984680334556897306),(152,1121528263040491673),(153,8892393620596902437009),(156,6825804271210400710688),(160,123617277192007762168791065),(161,34155733468823776454246414),(164,9335174021861613166706),(171,123155772473377),(172,788217906391654539),(183,47688082829932397457917331615655370778),(189,66499000698567076326113426),(190,8154429267762761384050),(191,8043748803316745814131),(192,123709286916303),(194,8043618172539877081231),(196,8701433523733667265032464413892622),(199,1135044011469906035),(200,990912328102273183),(201,279803768244540444497489870862),(202,1080987066341130273),(203,1135011022429913265),(204,134155586125907),(205,16644489331),(206,96722773211589328304013344),(210,7822351843439678726283),(220,18136064199188363872485390),(221,7932942225992777457819),(222,14362820694),(223,1012731670813146644380595273760),(229,1080966727188471920),(230,10551947454772330766350),(232,542282420494383192432915890202),(233,1139547609620979900),(235,15704965226),(237,38884361224586312683049590792032346129),(240,8855139800492855271457),(241,5387097863744825597981),(245,14631485530),(248,37782289436121743336136726),(260,1558314197057232963),(264,18943669410329915909079727572120764447),(265,29922832695026112912244742),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(274,86871888822305),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(281,118210050777247),(283,9335174030107010637969),(284,9335137989766931775669),(285,8080642294766794014834),(288,34155733486838173957218329),(290,10846928735012546469894),(291,10847144912192706764806),(293,810745251450986635),(296,163425616307353245215308726278),(297,106692315775975040398090319),(299,747786512751789650465547075598),(300,14362001441),(303,100617260744847),(304,12282372265),(306,11678310537),(307,842274297670393994),(309,594274089419844137426158207116),(310,118209916371081),(311,1139531116678127770),(312,837770147750010995),(320,8855085735304879136783),(321,70729097265501268822294642),(322,986391134476689543),(324,995415378242396298),(328,8855270421928506237040),(329,720662262310920328),(331,9334903784441547784225),(332,1053944578930204810),(333,1121520016703094929),(334,136901479964807),(337,1630361895557537869),(338,7383693401798483610300883088785451),(339,70730241089747271422132338),(340,15237978922789741256721),(341,14020088496554242351149),(343,118208104464417),(346,1139534415481356442),(347,37783396483989134968750112),(350,139104932823154),(352,1085491220020125810),(353,113810057953313),(355,129357276573792385525563407),(360,37782326473739374294351901),(361,8302030246898474532978),(362,104576031409769848825667615),(365,5050926636938846930977585092804656),(366,1121528813467656392),(375,1117015863494377505),(377,842266599142613106),(381,9187118136278152495171),(382,96217939026059),(385,4612208486017445126173),(386,8302003195060381950066),(387,1139527816330846322),(389,11585073224685896048666),(391,37782510941175713343291418),(392,11289920815357093109778),(394,101167352160403),(395,100617462112370),(397,132503701987442),(398,788221754682327186),(399,102816619585650),(400,100617327632498),(401,102816350888050),(402,950361788171845811),(403,819754100241612915),(404,837768498751094899),(405,626472923849592661209804882034),(407,15791237118816493502490),(408,41875550224929795667250472380984057888),(409,29319845736435871566487583),(411,1360181098931675150),(413,117269494288334069109948482),(414,517249969341432039186687935647780430217282),(415,128150416794022560659816468),(418,1917155),(419,87420772114478),(421,8043618172539943247899),(423,123155503128600),(425,39881383643373516288566959917022797856),(428,264948488252807814148411097105),(432,1925166),(439,136351656902713),(445,10469924892),(451,10551929466763308425241),(453,139104932405362),(457,1008908581581832225),(458,995415378846400567),(464,80273610948662),(466,8043735295270669844595),(477,8597196169775274377330),(478,1008889886260535383),(479,76473745654669071034745008),(481,132506251927705),(492,9297983257652658847805),(493,9187564045973415370897),(494,136349911769116),(495,9335174026812032729202),(498,898782251622495135889449672765),(499,56826413324833400894414988),(507,1121458984613077039),(510,1135044009322422387),(512,10589255290030399946778),(513,136905305530482),(514,14228750536),(518,557105359801759038414996586510),(521,12027736550504451858438),(524,123705729720467),(529,7600882812768327196816),(530,1053960522586808434),(533,2535585955985303143781221217329166),(537,9187491980134247612463),(538,9150512881256066572303),(539,34155733468823775514845216),(540,14362820723),(544,57491443542417847953778846112267059206),(545,2535581007247792759327057645002784),(546,896319142465953906),(547,12175328519691929477130),(549,8670987648569556943002),(551,98967590600819),(554,9335110950026084720754),(555,1053962723757801586),(556,579422134970316159343226077299),(557,9150566931048664883227),(559,123155772538913),(562,1017933926738837618),(563,1085491220086784157),(565,981899631557959818),(566,12483190842),(567,2535566147433517388745280015540250),(568,1080984870673580113),(569,532377693172809480414463901836),(570,10551803340134145040398),(571,8302030246898272804978),(572,1292595219489218592),(573,7932942225442417533066),(575,76171514195235423015723123),(576,123707608785053),(581,986391134678106271),(582,86871888511009),(586,123709823328401),(595,76473745587108477003858034),(596,9335106467318923386994),(598,2176931990524217401358),(599,87421510361227),(602,72845418363038630533013646),(603,1022419930287661190),(604,123709286916241),(605,5829734127279257632800),(606,932347937874485393),(607,8634058098081557733406),(608,9335038905074752634913),(610,14429610039),(611,4169450606596746240032),(614,37782510941183409924735008),(617,102816619380850),(619,12470512451469814947858),(621,14430150770),(623,120410819158130),(624,120410953375858),(626,118211661160562),(627,120410684416114),(628,102815075917963),(629,13892460593),(630,8855491099951259574315),(631,981901281160478835),(632,34458075608697675058839570),(633,309519165923766794971609792538),(635,136905574187208),(636,12322933991431280402446),(637,139103321710737),(638,1032479775902164654429017956383),(639,8264798949741574537249),(643,309519165923762285324668370958),(644,124531166457979011974258720),(646,12987070831177367224352),(649,102816619323506),(653,118211594494087),(659,1008919576832491553),(661,842260551895662620),(666,37782879903088132489469969),(671,12765583798203610259485),(673,96218006151303),(675,2066251526631850197006),(676,1139547610090717298),(688,9335133493865563725938),(691,130881421211865377698963488),(693,55916988558237004380626976),(696,104579868404599722252656671),(697,2515266406971510306941989988876316),(698,74962256091032537166405729),(699,124259646742642),(702,626472924366164547869290889416),(703,66196547657538609962229900),(704,9335110971468977643707),(705,121510733349021),(707,123709756219537),(708,12987503185538090393632),(709,8634004010904221769771),(710,102815008792729),(712,1013406134097363089),(713,139103322202320),(714,8264929562378313613464),(715,846779546564911218),(716,70729060313450380912541810),(717,111232981865750740873904160),(718,6936818041062914310258),(722,1139531116342124698),(723,106394327247843223807918159),(727,139103321661585),(730,1139534414742790297),(733,455617246170844980279215652895),(734,15101296673),(735,1859759),(736,626472622134709627167352127603),(737,1859699),(738,100614307520609),(742,118211728736391),(743,8264852994036614610977),(744,1135039063399170237),(745,1121524962358108274),(747,139103321718941),(757,123705729695897),(758,13282196222757367775272),(760,9298280512273448853676),(761,9335174029559335420073),(762,131957033337000),(766,1558295503346032671),(770,1941731),(771,827016490425324027076103684110),(772,4868288391184024437630446938226735),(774,14429675667),(780,136905573859503),(781,9335173996571838972018),(783,76473745654662473360932978),(785,12986944727088460570656),(786,307042076882487431396084695084),(787,61146921975065661993044060364001869858),(788,2029358046730835386382),(789,4612203982417885093917),(791,123155503652897),(793,102816619544723),(794,15938955241026447081551),(795,14429610098),(796,13024225507760060760090),(803,7600878292668508332047),(805,37782879876059936313434141),(809,2914833288017047978015),(810,9298001285247925452954),(811,34155069241904340769439775),(813,76473745632143375913828466),(814,29319845682389375690997777),(816,87421711704209),(820,134705409843314),(821,134704335839346),(822,9187537010630480781426),(823,134155586912370),(824,134155586650226),(825,134154512908402),(826,124258908258418),(828,8855419042361449373723),(830,68008792679818029053501463),(831,1139534414675697817),(832,1053963273782313099),(833,136354475524129),(834,139104933027954),(835,136905641074802),(836,842273746303672434),(837,8080637777418975797363),(838,1139531664151781490),(839,548919),(840,67707483562114764608946209),(842,67705749572681483053834336),(843,76169964371445072297164832),(844,1135041810701647987),(845,34155991763780352531103776),(846,9298276030114096889970),(849,9150296712870456139806),(858,148570637919755583192276615182),(860,15101198369),(862,136355213410382),(864,124523824041332732282142752),(865,12550291523),(866,1139547609016713330),(868,34155733468823776722993184),(870,66496713050082214595928203),(873,12282388627),(877,136905573720217),(878,1135044010866090099),(879,27506087995559712257204246),(881,9335174029561348718773),(882,138548934918205),(884,123709756268701),(886,14351864145614343323654),(887,37783101309053563100954672),(888,14499438098204019736582),(889,1139540462124204220),(890,6899793937529641377825),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,34156139337725794039750688),(895,3514655),(896,3547451),(897,309519165923766794971811274812),(898,708167596529302768272017711126),(899,8855419053355559501905),(900,14362787955),(901,4612231007314721071136),(902,3481873),(903,86871620321313),(904,123314123386405015691821122),(905,15100780689),(906,1013428127618678984),(907,1441184320109928477),(908,118477903405421912725274630),(909,11585118278274758623263),(910,1008892086827352125),(911,9335173999871112142963),(913,8375673092609590755485),(914,842271545871089778),(915,3514653),(916,1085491219684532338),(917,3023135),(921,15348200029416728420384),(922,3547423),(923,109413756493959),(924,986406529451376754),(925,14499591248083033849922),(926,3187015),(927,3186983),(928,824254400059138195),(929,8301877093721261146145),(930,279806791223248854758038175773),(932,3350823),(933,14429872275),(934,32341680530503392922173457),(935,7932514332893906550798),(937,3481903),(939,3547439),(940,1135044010866016371),(941,14647165200672710262850),(942,1017928977057505394),(944,36272091640008663909163026),(945,1139534964968824946),(946,3383607),(947,986391685037809803),(948,3383611),(949,9298280541412453318771),(951,4169432591649756012561),(952,1013431425616298014),(953,113810125037713),(954,3350845),(955,80273610948675),(960,8670811988389457387634),(961,14942313105852063088706),(962,123616834470149993273892898),(963,1139547610761887858),(964,9298280541413057298547),(965,80273610948710),(966,8634062628076712738963),(967,15052993570294320398402),(968,1080944184179867760),(969,702641815480746012),(970,57491484122092335728539755907505143818),(972,905309847033118865),(974,3481935),(975,3514703),(977,131957033459880),(979,2213820975621899239441),(980,1139513521471742109),(981,1116972981198831736),(983,240186967199498103152342990870),(984,102816619479154),(986,124259109585010),(987,1139535512979595432),(988,986391134678147211),(989,4169319978016350355473),(990,8855274878243026100282),(992,3514715),(994,454634856505781752285016908601761049657410),(995,1053922586415644778),(997,1121520566459342962),(998,31738103154494604124217358),(999,27808651491857247890653213),(1000,309519165923789312967666040849),(1001,76473745654661923538010226),(1003,1139534962686836850),(1004,3383655),(1005,9003029041347177382002),(1008,136901480063090),(1009,34156139382775536758947882),(1010,4169319978016350322705),(1011,626468388938715869480406302854),(1013,123155906756641),(1015,37783211944481457986469920),(1016,13577366650333239574575),(1017,9335174030110500823154),(1020,1661890388665163808),(1021,26296350451642499535708185),(1024,113263053447302),(1025,297140974714950986839901093940),(1026,131957033328807),(1027,309519165923789306921090285597),(1028,9335174029560744911055),(1029,102816686727282),(1030,114359813734433),(1031,6863013049819072610419),(1033,3416445),(1034,8855446079355061403737),(1035,837770147146121331),(1036,1121520564580032626),(1038,3383659),(1039,6863013049819072684147),(1040,559615093345517799776568885302),(1042,121510196109427),(1043,76171514195235423082831987),(1048,37783101309053560886132765),(1051,9298276030114432434290),(1052,1121528813467697371),(1056,117661637206151),(1059,1139547610090455154),(1062,684627416971264024),(1063,11806997166751857737760),(1068,131957100494895),(1070,76171477238698530483658866),(1072,14698602610),(1076,1099002568590942322),(1077,9335038899576925937778),(1079,8043618185727237677083),(1080,37783211994004011390222362),(1081,1099002566443196530),(1086,9187460449436949430387),(1087,846779546565165170),(1089,1139547607003398258),(1091,1860104848973357070),(1093,9298167939323516395550),(1097,9298212975316300472413),(1098,123157517418529),(1107,14630674522),(1111,1080987069696835665),(1114,11806425144171730042905),(1116,55012028466717430552936502),(1118,837749804301860922),(1119,9298167922280885215325),(1120,309519165923789306371334471709),(1121,927821796849270862),(1122,842274297670320242),(1123,2031731),(1125,510074821463145431833873080352),(1127,1008886590141939808),(1128,1139547610761625714),(1130,5829819701717679595542),(1131,1523767),(1132,76473708626048742719709299),(1134,15638126793),(1135,5111746643766496111482519551737903),(1136,4169450593402606714912),(1137,1139547610493157490),(1138,264937304471297597586343673873),(1140,1135006073687965820),(1141,5111707018196975146580953457221654),(1142,1121520016501768337),(1144,139104932520117),(1145,1013410532143808657),(1146,8670816494190054449266),(1147,35727181023659416907044168557998325807),(1148,27808651527886044909617183),(1149,995415928602190022),(1150,136904298660000),(1151,101167351849095),(1152,32644945174223510810738702),(1153,14697775171),(1154,9003065053099081228402),(1155,34155991763778153507848224),(1159,14362787926),(1163,5111761502069503500052271492104224),(1167,1062978718233084019),(1168,66801195282514881545879698),(1172,29319845736439718850330655),(1176,4169319975268645077023),(1180,9298140915528608497696),(1190,391234996908447230999887470623),(1193,80273610948695),(1197,264946674421302480244974952462),(1201,123155906347041),(1204,16913186940),(1205,15033589856),(1206,29319661219454985995280398),(1207,37783138157505163081015310),(1209,15705227370),(1211,623988277582909994478114914452),(1212,66497856833785376866967579),(1216,1711436585662906397),(1220,1139547609687883890),(1224,1008905284121591904),(1228,41875550200192758055287337251053502480),(1232,1139534962821079154),(1234,8043708259925788049435),(1236,1121520564311597170),(1237,9298212975317508284491),(1238,100065357152390),(1240,8338910223695174844530),(1242,9298240005718076661856),(1245,76473745587108476802629746),(1249,67707963312575267686416417),(1252,124807120527531),(1255,100617461899378),(1256,10588913037351588585514),(1258,4169450593402606780464),(1259,986388934379659398),(1260,12322934001327489499206),(1261,136349911326779),(1262,124255217016946),(1263,16644964464),(1264,2031830),(1265,945858184450154585),(1266,2031798),(1267,3383583),(1268,1753203),(1269,123155504037921),(1270,13825368142),(1271,986403230916870298),(1272,136353267212366),(1273,10551947470165694996502),(1274,5111746641952664380945541043281967),(1275,6789226065828525613170),(1276,16644833376),(1277,3547457),(1278,8265069173412978876431),(1279,9298140911124588765262),(1280,138550948626493),(1281,8264979067335235330075),(1282,3383599),(1283,2031835),(1284,981886980193509403),(1285,139104932528242),(1286,79172421337137),(1287,10671570977),(1288,842273747310264434),(1289,6899798441129268748321),(1290,1017931725567844466),(1291,15033376864),(1292,2213825487468602114080),(1293,12282380345),(1294,16644915306),(1295,139103053766856),(1296,116562259992721),(1297,11585037196439035723823),(1298,1017933924591100018),(1299,1441214006924009504),(1300,8855419025868775497821),(1301,950361788238839923),(1302,16644522042),(1303,136355549724784),(1304,87421711687815),(1305,12482961466),(1306,1753209),(1307,10551947470165694996494),(1308,8080637785666051260531),(1309,16644751542),(1310,11142315338119512449038),(1311,1360149213027319846),(1312,123155906691105),(1313,626454183912765950797248815218),(1314,4612172457768638611488),(1315,14630723674),(1316,282280554095039643588122443794),(1317,1441220604195176496),(1318,986402131270672523),(1319,109962371203209),(1320,14430118089),(1321,8080637788417044865139),(1322,123616354661143794283773986),(1323,3793251319463543622375814440673294),(1324,8634067138824910782578),(1325,139104596893867),(1326,120410416078987),(1327,37782510797050629058805791),(1328,14508844000472858901004302),(1329,9335174026808475754610),(1330,2213825479221526577166),(1331,3121505),(1333,4612208486565724749856),(1334,963850593868234838),(1335,139103322218696),(1336,138552827887740),(1337,3514721),(1338,594279228978066643760893263987),(1339,1445708812874547232),(1340,113810192195729),(1341,2213825487468333629454),(1342,1860030631871299598),(1343,842273747041992818),(1344,8043744285425212391538),(1345,24181431311148993462222862),(1346,8276094665860160089353458796740640),(1347,3579078221848289452046),(1348,76473745587107379573063794),(1349,3579082729847909646368),(1350,139104932921458),(1351,3383643),(1352,2892123),(1353,846779546565034098),(1354,3416379),(1355,86447087842960514755067935),(1356,1032495794575179479080858001434),(1357,842273745229897842),(1358,119861130215514),(1359,1134987379708313724),(1360,132506252378321),(1361,76472638732920062094139546),(1362,139103322202272),(1363,76473745650166570851860680),(1364,9297875171811827785852),(1365,1121520566727778418),(1366,819735405792378934),(1367,1139531116342493384),(1368,136901480038553),(1369,932333094467510411),(1370,932347937941610635),(1371,14315123807345938333762),(1372,139103053611165),(1373,8670956105778502656114),(1374,102815075917971),(1375,1139531116342476954),(1376,132506252443860),(1377,842273747646120104),(1378,1121499123834855559),(1379,1013431426086076573),(1380,120409073901710),(1381,14698602643),(1382,100615112966278),(1383,96217939001483),(1384,102816082550923),(1385,98967590625448),(1386,14832820437),(1387,986399382491603098),(1388,120407261962387),(1389,3383631),(1390,9334894775043940892811),(1391,3416411),(1392,1139547611097473208),(1393,1085466478256726161),(1394,123709890977992),(1395,2292167328366708793777896890294289),(1396,123709890822301),(1397,132505379938449),(1398,1121528812528042168),(1399,102265051201597),(1400,98967590600871),(1401,15200626076826045120544),(1402,2066251526631850164238),(1403,14430101639),(1404,123155906789409),(1405,14430150803),(1406,95668787273862),(1407,123314123386405014953541657),(1408,837756402579324955),(1409,9335137985368885264541),(1410,626471413208890011438665793692),(1411,3481969),(1412,123705796829329),(1413,1135030266030686301),(1414,8302003207705168421010),(1415,1441182670238515217),(1416,2066251534878657216526),(1417,87421711761561),(1418,123709823811791),(1419,2031683),(1420,7674750867052342616200),(1421,1753155),(1422,1445688469694595098),(1423,2213875032012842336282),(1425,986391135013560434),(1426,2170465435547780508135207559380998),(1427,11142315338119445266446),(1428,2213825487468602064910),(1429,9335174029561348661427),(1430,9335174030110031011954),(1432,968376736504201330),(1435,9150422825756194070571),(1436,113810192195719),(1438,3416427),(1439,24181431311140196295327758),(1440,131953073455153),(1441,131951059410991),(1442,14020088508102268911676),(1443,14430101705),(1445,13577366650333239574576),(1448,118211594215559),(1451,8043730777923791315082),(1452,12281339943),(1453,136351858401432),(1463,100617260744838),(1468,720663361889640587),(1470,15101173920),(1472,52174511276858908223245567086349860904),(1473,596719441095838764395118460959),(1478,23879015370781403396653070),(1480,1013412731167121555),(1481,1002758937318736161087940681743),(1484,819740902477504566),(1486,120410617782426),(1490,18136064199188913963876366),(1491,1292566082363932698),(1492,8633918497494601515146),(1494,8634067138824709456076),(1495,1441220603993653277),(1498,13356005721448725102666),(1500,1695790),(1502,29319698112917294823981078),(1503,29319698112917294823981070),(1504,9335151511563212128460),(1505,708166386865487349836331925536),(1506,5903674261699917045793),(1507,12765709902292852490266),(1508,29319845736440270149648410),(1510,13577312604388663763017),(1516,13577312604388730871887),(1517,10551893420373096783894),(1519,1491059),(1520,37782510941179011878223904),(1521,14020088505352482938909),(1525,100616656593031),(1530,15089999657227509891106),(1531,4612172457219889520669),(1533,16617114724944771795730637837180223498),(1535,136905372393641),(1536,13577312604388260962351),(1537,100617260425262),(1540,824246703410618513),(1550,139104932987093),(1551,96723363809115567907266592),(1552,94904624852840169098043423),(1553,136901479940249),(1554,64987437370481044064665735),(1558,95662813470735),(1559,4361178634399294756335854894129287),(1560,16913465468),(1561,2089335797133173826439968242941962),(1565,986403780672577675),(1566,1008926173902356513),(1567,7600878300365559554063),(1568,1558330689396105298),(1572,12323393402579374964815),(1573,1053937981860438159),(1577,12766115223510536642591),(1579,24181431311140196295327761),(1580,981886983818403975),(1581,34155069322960886986653713),(1582,959382729845317768),(1583,8117553798960379060358),(1584,1878069771875614780),(1586,842269349062525062),(1589,1445706064028385306),(1592,123615100291544634567647238),(1595,4612208486017445355549),(1596,37783101309053561758670880),(1597,2213861508018545573910),(1598,34156139369251542462447686),(1600,136905573933257),(1602,86441553765684210439553055),(1603,87971601719431),(1604,123705729687694),(1606,1445724207648178236),(1609,1761363),(1611,4169432579003828797472),(1614,3579082729847909646365),(1616,1558361475721683018),(1617,810742502202261534),(1619,14020088509751939129436),(1620,86441110935733452277014553),(1621,1558361475721682970),(1625,828762946549137542),(1626,1761351),(1627,37783211944481459865616416),(1628,37783211944482009621430304),(1629,8855491084563197567006),(1630,1589839391898402848),(1631,1058466873409495179),(1634,128106930692230),(1636,4169216388078565064718),(1637,1135043461982617789),(1638,29319845686869884500394006),(1645,14430052487),(1646,34156139261164601313984526),(1647,37782916796570231252451357),(1649,175934275977248),(1650,12987070831177098764368),(1651,11142306355109513519118),(1654,1441220604195176480),(1655,1441220604195110944),(1656,1139539913106481325),(1657,100953238983591281860141130),(1662,824251651280019601),(1663,8744265641680712368160),(1667,1441220603993825312),(1668,1558361475654434842),(1675,15089945614031377539106),(1677,100617260753031),(1678,282280554205729115229634494482),(1679,14020966716625668972576),(1680,14315123789751940145186),(1681,4611951757196500664346),(1682,122407096840658888262115334),(1684,1441184319908610073),(1685,14905419600110645796898),(1686,819754099772031030),(1687,1139531114798727325),(1688,37783101309046414865858577),(1689,37782510941178462122401809),(1690,85772108693537),(1693,29319845736440270149992480),(1694,6899902026121131114550),(1696,1013430876330262673),(1701,14429577351),(1702,118208238706823),(1704,94905289007702009469853725),(1707,2213875027614258954266),(1710,37783101309046964621672465),(1712,1441184319573041169),(1713,1135039063399309484),(1721,8744666513181148037259),(1723,86446866482031630240448543),(1724,6973639401789924311054),(1725,11806479189566281744401),(1726,4464621025927287398432),(1727,1080947483117223969),(1735,16107880560),(1736,711647911263723535),(1737,927828394320977935),(1738,13825917006),(1739,15033876576),(1740,255041945181199821217651351566),(1742,13577312602188029493265),(1743,16107618416),(1746,14362591262),(1747,1753270),(1750,12987070831177165439005),(1751,87421443252359),(1752,12215107614),(1753,16912924796),(1755,995415378779332754),(1756,12322934001327489499150),(1757,13825138766),(1758,905311496300560519),(1759,13355924648408021327914),(1760,833262149740863630),(1761,9298172442926029996188),(1762,8264857502583775559738),(1763,14429773959),(1768,7018308004812538888719964559761467),(1769,12322906976431257542726),(1770,12322906976431257542670),(1771,87971601817747),(1773,96217939001479),(1774,824246152782291087),(1775,986391685037899935),(1776,109412078534791),(1777,62266099893248066233385094),(1778,1974499),(1779,9298172442926768193692),(1781,2957607),(1782,13319008618069786681350),(1783,9335151511563211866284),(1784,1139513522210095274),(1786,109412398870107956041179215),(1787,6494042137350181625991),(1790,990912328102027403),(1791,37783101309053563033591825),(1793,12987016787981905813536),(1794,13577348635934797389872),(1797,10604142622),(1809,14020088508102268911645),(1810,2914855805465093472273),(1812,9298140884736309698590),(1814,1292566082095407129),(1815,8043694749126906568850),(1818,1139543211641364653),(1819,134704335896755),(1820,1080981022584717456),(1825,5801323809674264364125649811922976),(1827,1134992876326101023),(1828,136901480013993),(1829,8855364996965891448886),(1831,80273610948723),(1832,12987016787981637378080),(1833,14362820666),(1841,309519165923789313519502458912),(1842,8855364983771751915550),(1843,828762947488833683),(1844,828762948495360138),(1847,123706803478673),(1849,16443433173),(1852,1139543211641249949),(1855,124806650757288),(1861,136903225057464),(1865,309519165923789306371401580573),(1866,1012654900665982928595003260938),(1876,1139513522210095258),(1879,810742502202212376),(1882,846779546028318867),(1883,15033327712),(1890,8265123242997524987979),(1894,8633913996085943459883),(1895,98967590600806),(1898,225322920576877649162462814222),(1899,123709823377561),(1902,1441214007192444960),(1904,1621361843598065703),(1906,23878056036510077672480790),(1907,252227419736555537),(1908,34156139369260889183739936),(1910,27808651491857247890653210),(1912,8855279415932480438384),(1914,842260551761551505),(1916,123315045737123898500644930),(1920,111234162421339913628229664),(1922,104576695564622343550132250),(1923,117570471193471488694116358),(1924,788217906391629969),(1927,9298140877039728304144),(1935,96723363809133159824875552),(1937,7708172341677700124820318760296474),(1939,106390084321065885076029457),(1941,856720401243413320762238025787),(1942,34155733486838174024327200),(1944,12765583798204147130397),(1945,11584825526706189361181),(1950,282280555164973319511150526504),(1951,122406174417886809864421391),(1953,111234457600773039487164461),(1954,12214992912),(1955,1085491220019667089),(1960,309517351944682983435171766286),(1961,1139544861982433421),(1962,5111617873819429409602721307607087),(1963,9664389136),(1965,3394610777814538207261),(1967,2434136767347830231678982132613144),(1968,123159665131616),(1969,11584825526706659303450),(1972,954879131560116373),(1975,16644177936),(1976,12483739706),(1978,16644292638),(1980,14362476560),(1984,136349106462736),(1988,76472675437228434505547921),(1989,7822140148965404983432),(1990,32342123247850964247633937),(1992,37782510941182860168790047),(1993,9150639005139001606187),(1994,23878388113937700028153887),(1997,14631223386),(2000,16644685902),(2001,4612231007314721079328),(2003,166029410197518),(2008,136354475171936),(2009,131955758121072),(2011,8855491110951476633678),(2012,810742502202245148),(2014,9298140883638609731611),(2015,515043810768819082324989821067),(2019,71637008782007447731953696),(2021,32342344752912628957028366),(2025,32342344752912630030786589),(2028,7600896314764337471503),(2030,15704416362),(2031,1080947480969617441),(2034,12215058456),(2038,9298239962829606887517),(2039,264946977058585738679398121486),(2042,9298140900131283918875),(2044,9298212957725321977899),(2046,16107069552),(2050,16912449651),(2054,940906974040123966614305194043),(2055,12322888955985366671374),(2056,111527207249060129654824974),(2060,118209178304679),(2064,69291121041790809157195973726378098714),(2065,14362574876),(2067,6789226065828525613202),(2069,986376289995858059),(2070,824246703410528401),(2071,16644784218),(2072,113810125045899),(2077,9298086822845727629327),(2078,8043618171438351753274),(2080,981870487519322139),(2081,842273747645841542),(2082,16912449657),(2084,1080943082251624495),(2085,15237573604870793191453),(2090,15827815375332908326944),(2091,96217938993297),(2096,12765561280206010277919),(2100,968387183005393050),(2102,264946673646399610962649014286),(2104,1008919575892967457),(2107,282280554095039643588122443799),(2109,12802864578875546140698),(2111,1053965468711075873),(2119,1974318),(2121,37781846714259027175669777),(2122,37782879822005744863281169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea1fac6430849 0x23bc1fa8777015a 0x1a3c485802707ee 0xbee58b8b1b127e) (w 0x25041fac0010b61 0x251424889470d5a 0x1efc3ce89d90906 0x250c1f883ef0bfa)) (q (w 0x11f436189251206 0xfde07f894b05f6 0x1f0c17b89fb1ac1 0x7ec2a08879105a) (w 0x71c0e2813f03ea 0x3fc4a583f307e2 0x240c4a186c3124a 0x71a241c3f71136))) (q (q (w 0x1e6c56f8541027e 0xfbc241894513b2 0x240c4a183f307e2 0x226c07f894b05f6) (w 0x7d40e043f787ee 0x15040a58879027e 0x2b7c2fe889b07e6 0xfdc04084890f36)) (q (w 0x250c1f883ef05f6 0x120e36189251206 0x1b2429982bd129d 0x254458988550c5e) (w 0x21e424189450412 0x155409f814b1136 0x2b7c29d85410bfa 0xfdc04084890f36)))) (q (q (q (w 0x252c361892505f6 0xfbc481894301fe 0x251a07fc3f307e2 0xedc79942098d4e) (w 0x3fe10480fe85f7 0x826562829d15a5 0x6d21f7c59f1759 0x3a520a9c08d02a6)) (q (w 0x20a1f8c0ff0226 0x12e42d843f38e46 0x120e00082bc87ef 0x3a244c6af018d) (w 0x9343d845fd853a 0x58c5664603801e 0xf2c1e7860302ce 0xbe46fb460390fe))) (q (q (w 0xeac2e8861085f3 0xa54229863b0896 0x136456a854e8897 0x7547168ca88ba3) (w 0x1a3e26c84048c5f 0x1c3a04ec09d038d 0x1fac349c2250e26 0x42626e81088d87)) (q (w 0x6ca390c1f31811 0x167438e4723974e 0x1c8a2cec3b1133a 0x19846f1477782aa) (w 0x56e0ad8011001a 0x6ca3cdc6611551 0x1efe07f81b71726 0x15844dd85791511))))) (q (q (q (q (w 0x17f656285fc8fd3 0x25c2416c3d10755 0xdd407843bd877a 0x3c638b8d2907d6) (w 0x29b238bc0ff17f5 0x1c944108465144a 0x215643081bc9043 0x1ab435386af1042)) (q (w 0x3c5618df09043 0x226e1628b6e90f3 0x23be6c78ffd10c1 0xfac1f4825d1701) (w 0x169a481c9fb0e02 0x3eca2d3c997102a 0x252262c91d098a 0x242e4cb800d0262))) (q (q (w 0x24dc38f82d11399 0xc24190904309a2 0x261c008800d1562 0x242c4ba8a2f11de) (w 0x265c5898a291112 0x134647784c50bd6 0x3dc558851d145d 0x3de26284d101f2)) (q (w 0x78651481e10b51 0x33b2262c1f31e11 0x1092268c55b14ee 0x20540f045eb8c82) (w 0x3ff431b41e1932e 0x1f5c1c7471f9b1e 0x7fc06447d7908e 0x10fc1528dbe9217)))) (q (q (q (w 0x6cc0a983f0854b 0x139627280fc924b 0x1bda49fc0ff1649 0x3fc37c46f781fe) (w 0x15ce07f85728df3 0x1e0a3adc0ff0eb5 0x3fc55b478381fe 0x1e3e07f878e9283)) (q (w 0x1bb239dc0ff0e75 0x3fc37846ed81fe 0xcf607f833c8de3 0x1f12401c0ff1005) (w 0x3fc69247c581fe 0x251607f8c709287 0x30ca128c0ff04a1 0x3fc77c494781fe))) (q (q (w 0x110e07f84429293 0x3c1a4a5c0ff1e7d 0x3fc312494f81fe 0x2fe07f80be8c4b) (w 0x40a4a8c0ff15fd 0x3fc7af410381fe 0x1c4607f871092e3 0x2a12097c0ff025d)) (q (w 0x3fc0b7497581fe 0xcee07f833a82df 0x29fa036c0ff00d9 0x72c59840ff8c06) (w 0x163445646039b3e 0x265c0ca8fdf03ba 0x268e1c881bc832b 0xb0a1a5c1af0695)))))) (q (q (q (q (q (w 0x284c37a42c3835e 0x24864908db68deb 0x16ca33ec1af0cf9 0x8cc617446788ce) (w 0x13602689a29427 0x622258c4b11011 0x23944db418983ca 0x19048248aef1076)) (q (w 0x11f4499888503a2 0x19140508169027e 0x640e8c1bd0d5a 0x79631e84e108fa) (w 0x5141db87a71ead 0x36940de90231466 0x268e0508809891a 0x1fac3488a211f7d))) (q (q (w 0x1234526857b1482 0x28a6008800b0392 0x1904322803b0141 0x2974514863d0e72) (w 0x154c26f85510b0a 0xee23e801908a2 0x11f400c80ad1345 0x35cc7a98068815b)) (q (w 0x38dc18b8b0514b6 0x2c320864516de 0x11442a9847d0032 0x26c05640698c7a) (w 0xfe401d859f00d2 0x15442a984df0e72 0x265201dca5d08a2 0x31e412b883d03b6)))) (q (q (q (w 0x1de40668ff9140a 0x26c5a0884f1652 0x11442a885550102 0x107424740698142) (w 0x1914500864100d2 0xec43589ef149a 0x1ce423e80190016 0x154c26f8a290c7a)) (q (w 0xee52e84510aa2 0x6f42aa86450d2d 0x28a423e80190e72 0xf642a984df14ba) (w 0x154401d85790af6 0x8ec0e8403b88a2 0xfec1fc847d0032 0x27e2034c03b0c7a))) (q (q (w 0x31e449a40ad812a 0x307a0e8c937127a 0x1da43bc88110dae 0x19dc18481d1072e) (w 0x18f4050866f0cea 0x4fc3208645068a 0x440bd8555091a 0x1a45578a0114ba)) (q (w 0x11f400c81e508a2 0x203a01dc03b02d2 0x1a601d80110016 0x31e4802417b8c8a) (w 0x29047ee8ffd0142 0xa2c2f888c683b7 0x76e0ed83b10756 0x69420a87890159))))) (q (q (q (q (w 0x2c5b7855503b6 0x6965a38ae4815b 0x136452e863d0159 0x30ec0d285c30896) (w 0x294c0bc84510aa2 0x2b6322803b02f6 0x5e41378aa30a3d 0x1a4056803b14a6)) (q (w 0x3574414403b8c8a 0x247448d89091246 0x22045f1892c80d3 0x31a056c9b5133a) (w 0x21846d3417b8d56 0xec0edcbdf034b 0x79635681bc8077 0x8ee4ce81dd1165))) (q (q (w 0x267212bc4e10a9d 0x22cc72381dd0e26 0x7740ec884483bb 0x1a9c00041dd9166) (w 0x274a137c1af009a 0xfe44df86a10c32 0x136c28e85cd0cd6 0x2e321eccdb31a36)) (q (w 0x23a220ec9ab1fea 0x38dc1b1444b8706 0x1942228c6cb0a3a 0x23a2247d0110f9a) (w 0xdf41c0869d1392 0x21b407f880b070a 0xc7c0d781d5091a 0x7ec06d899c83ab)))) (q (q (q (w 0x36e06980cf0922 0x2114174808914f5 0x284132823d01b6 0x2a6c4b386430f62) (w 0x122c0b68a9f004e 0x3fc53f831f00aa 0x190c616801881b7 0x29cc06d88b3036a)) (q (w 0xfa43bc877f13ce 0x29fc1d882b9027e 0x36e08e828d11ea 0x2dbc0da80272075) (w 0x30c41f4877913ce 0x28418f880b06d6 0x8d41e78655027e 0x112a26fc3b1063e))) (q (q (w 0x137c1b18c310692 0x24c00c4349863e 0xdac3d8823d14ae 0xd2443f82731016) (w 0x34221a4c31f0142 0x115c28e898d1356 0x1de408c8a8f12f6 0xec409f83e918f6)) (q (w 0xa1c06d83a714fe 0xe141c188e910da 0x202c1b58c3106fe 0xd2600c8349063e) (w 0xd14222851f014d 0x134c0b8816d153e 0x23a406d83491166 0xdac618838306fe))))))) (q (q (q (q (q (q (w 0x202c1a488b31646 0x21b4644899c81b7 0x2a7c0ef81e71536 0x57c0b8816d111e) (w 0x36c0ea88b309a6 0x756356897a81b7 0x79e0b8815d1401 0x752054c0a90389)) (q (w 0x1f042a084cb0a3a 0x259c0e489ab065e 0x4fc32186450152 0x5c40b9898d127a) (w 0x248a054c9bf03ce 0x2a40b8893d009e 0x9bc160804c8153 0x24f40eac8b3137e))) (q (q (w 0x248c45981d901b6 0xa7c68e41d98c7a 0x1c4c723426f84ba 0x36c459893d03aa) (w 0xd440ec88450c7a 0x28047de88e483ab 0x766174893d111e 0x76414fc1f508cd)) (q (w 0x1f3c21f896683b3 0x15544478a01014a 0x7644228f470f36 0x18fc0508ff903aa) (w 0x36c49e863b138e 0x19dc0cc41d5931a 0x7664a8850c8333 0xd26546838b0f45)))) (q (q (q (w 0x2da225c6151dd1 0xfb472883350852 0x2de3bc87c907d6 0x8e61ea8ab90471) (w 0x289a214c4a10675 0x87c1e4445786d6 0x15644a8806d0eea 0x250210fc1150ab6)) (q (w 0x1214209843d0e7a 0x16ac3e48adb090e 0xfb41f482f1043e 0x28dc0db8115025a) (w 0x14b44fd873502a6 0x87e24c8a870a62 0xbc42f6862517b1 0xab405b44df85ea))) (q (q (w 0x137c1f586510c9e 0x104c4f380030ef2 0x14e439e87dd036a 0x16ac4a0873b0ab6) (w 0x121c2428dd50c46 0x87c3d087d50ffe 0xe24c85310a5a 0x1ffc6e986250c9d)) (q (w 0x27cc1e4421f8f42 0xfac1f68371025a 0x87e10f89fb0e6a 0x53c328872b0365) (w 0x8841f886f90bda 0x1f74209821f043a 0x254439d873d0eea 0x156c2ae85590676))))) (q (q (q (q (w 0x23424c85310a5a 0x110210ec0030122 0x1cba10fc5ab1522 0x2992077c10101de) (w 0x347c5fa82270556 0x1cb440989e70ef2 0x1c1c2434101836e 0x1bc438c42218c0e)) (q (w 0x28dc4f980910557 0xdc06243c982a6 0xd341a08672818b 0x104e6eb86948683) (w 0x2af46e28b79119d 0x1472220cc870722 0x2b5a243cf8b18ba 0x235c06344df889a))) (q (q (w 0x20ec0f789928a83 0x154e0e48d4c83df 0x101400784171631 0x3422cfc07d00f6) (w 0x72461245f19a96 0x16e466d8ae88c33 0x154c0e486191482 0x2ba401c85f08c33)) (q (w 0x18643f5870f0b72 0x203201cc5530392 0x6846de45f18aa6 0x167a0d0c5b915d2) (w 0x31409d8135021a 0x17c40d08a41006e 0xe62a981c90072 0x8940188037090d)))) (q (q (q (w 0x154c00681c90072 0xa6014851e8073 0x1a4a062cb090e1d 0x248428d41a18aa6) (w 0x6042d9857b15d2 0x4d401c800d021a 0x121c01481c90342 0xa400681c90342)) (q (w 0xbbc1c280c6801b 0x258c3f586a10d5e 0x7243f580290276 0x1532006c553001a) (w 0x173a014c4e302ca 0x2be400680291bfa 0xe635389628053 0x173c01d816902fa))) (q (q (w 0x5f60148af9001a 0x5f408387990b05 0x290457c87eb0052 0x59426081dc8053) (w 0x4ea0becaf909c6 0x4c01f80cf04d2 0x42c0868f89080a 0x1940b48061089a)) (q (w 0x8ec2e7858500e2 0x1fac00681c902fa 0x1960148a4115f2 0x1b340d4810b032d) (w 0x10b447d813b80e2 0x101401f80d1019e 0x1c4030844d0afe 0x290457c87eb0392)))))) (q (q (q (q (q (w 0xfc149417d8da2 0xd0c4bb41a18b06 0x138c07e81a1034e 0x7240be85cf020e) (w 0x290457c87eb001a 0x5942e740fd8da2 0xa403280fd02d2 0x16f2014c00d15f2)) (q (w 0xc2032c0290af6 0xa403282250b0e 0x31c35588608053 0xa40068a0f13ae) (w 0xa430681828053 0xe4a032c1c90382 0x4481680c7009e 0x1960e4815700ca))) (q (q (w 0x3f603287210a81 0x2b320b2c6af03dd 0x5f600681c91bae 0x5960be8165018d) (w 0x7240bec15d0381 0x19607e806502ca 0x3f62d98a5115d1 0x2d5a0b2c1e91055)) (q (w 0x147464481c100ba 0x9401041a19a6a 0x7a40358b131912 0x3400b822d0452) (w 0x7240be81c91bae 0xa40e481a10d72 0x8b41c6402180ca 0x137409b803d205a)))) (q (q (q (w 0x12e428e850318ba 0x16dc0e4829b001a 0x2c247dc40258392 0x8b4115822903be) (w 0x12e457d800d0392 0x19401286b900d6 0xe542d941378042 0x40b406380290392)) (q (w 0x8409b81c90022 0x8435c84b300ca 0xf54009402180ca 0x3420d406587ae) (w 0x3e42774137885a 0x68616f80a082fb 0x288209bc1370a3d 0x4dc0108a4109b6))) (q (q (w 0x69e01089630d4e 0x12cc387890b0061 0xc60108137034e 0xf7209bcb4715d1) (w 0x1dc4574848d039e 0xc40e485b9168e 0x69e01086830042 0x42dc80210d05)) (q (w 0xa40e481a7118e 0xe1424441a78062 0x4c25a85f50d9e 0x26c060803d007e) (w 0x290457c87eb0392 0x18dc2e7409b92c6 0x34000801f0136 0x26e0e485b70fd6))))) (q (q (q (q (w 0x2d1c55c863d0f11 0x26c0e485b715f2 0xfc149817e8353 0x3404d81a9024e) (w 0x16dc3f58a4115f2 0x16dc01c409b8392 0xe601080310392 0xaec08680cb0809)) (q (w 0x4ec00981ad1c5e 0x35401e803f032e 0x173c34880710182 0x290457c87eb0392) (w 0x3440c2813a807f 0x147c20d843101b2 0x18dc2e7803f00e2 0x26c01c82bd003e))) (q (q (w 0x290457c8029001a 0x72401885b70fd6 0x205a010c1a70042 0x147c1c286cf100a) (w 0x58c08384e48053 0x8400685cf0e4a 0x2252018caf90fd6 0xc457c81670f02)) (q (w 0x3fc44a40398042 0x68a01fc02115f2 0x8ea04dc10b0796 0xec41e9888b0dde) (w 0x10fc54189c30126 0x43451085270002 0x9a42488195027a 0x16406882e10602)))) (q (q (q (w 0x17c0508013007a 0x30f4139828b051e 0x26c01c907f10c2 0xc40b38a4100e2) (w 0x72401087eb15f2 0xe620a84048063 0xeb2018c031007d 0x13bc28e403f864e)) (q (w 0x68c086803f00ee 0xf9c2e781670516 0x8d4117807b079e 0x1fac010800d0392) (w 0xfe0188a4115f2 0xc45208cfd02f5 0x2be40b3809b0026 0xfc0e480210fd6))) (q (q (w 0x5401e81348063 0x173c0b181070136 0x8400681c90062 0xfc5208af90fd6) (w 0x5418c81088063 0x41c3cc803d080a 0x1f42e7829302c6 0x290401f803100e2)) (q (w 0x340e487eb15f2 0x3f415740318042 0xc601881c90b6e 0xc40e484e90041) (w 0x7a46448eae807b 0x2e411682290456 0xc455e8233002e 0x5e00681c90042)))))))) (q (q (q (q (q (q (q (w 0x1d0a012c0250061 0x8401880250e26 0xc200bc03d002e 0x78a01ec0210902) (w 0xf43a18793004a 0x2af40068017156a 0x5e0e480210062 0x55c22086f50381)) (q (w 0x84018800d0392 0x7b4209400d802e 0x342c6834f13d6 0x7240108031002e) (w 0x22f40278aac801b 0x7cc6eb811b190e 0x28200bc0530e42 0x5e456e4021850e))) (q (q (w 0xc61da83ea804b 0x20a01eccbd0a19 0x25f201fc3f3079e 0x348c4ce40539406) (w 0x204c711405980a6 0x246c460891c80bf 0x1ee486890910ea 0x240a041c6ad12c5)) (q (w 0x13b4166409b85c6 0x3c1449a40c1859e 0x2dc32840cb925a 0x1e143c740b78932) (w 0x1afc29786c118f6 0x2ef44f385570ab2 0x3660aa89f3199a 0x27641d9879d067d)))) (q (q (q (w 0x101c07280dd1a2e 0x147c64b83c90f1e 0x1adc35f85330a5e 0x155c06c86a50d76) (w 0x36624c83330ab2 0x101c54785710a41 0x36472886c90f92 0x124c2b485aa81b3)) (q (w 0x3f64a8897481bb 0x41e06e83710df6 0xfb2084c06d12e9 0xbdc2a381890efe) (w 0x1fd405b410b810e 0x1e9a018c7790062 0x20bc4b380b78772 0x27140498b26821b))) (q (q (w 0x137c347412792ca 0x25d209ac1690a9e 0x1e0c080413b8e22 0x144429185a30e22) (w 0x83451f88da8203 0x49e093893a827b 0x7244858d410e1d 0x5ee2ae8f5a82c7)) (q (w 0x381432882ad01d9 0x17941b9837707c6 0x219c42f884b10c6 0x32341f440ed86f2) (w 0x17120c4c613030b 0x12e42db419595ee 0x55481741978402 0x27820d3ca2d0347))))) (q (q (q (q (w 0x274c446858504ae 0x2c020d4c145027e 0x1a8427089bf0b4a 0x28b40d4813f146a) (w 0x69e46381af034e 0x3e4c09385dd1b7d 0x2cf43a9863b143a 0x2594642872d0e62)) (q (w 0x18f4050898b137a 0x24c24741278c7e 0x25944e581a985d6 0x2843218008835b) (w 0x6bc24c81ad039f 0x6b64b289cb137a 0x1de438989db1db9 0x321457389e71086))) (q (q (w 0x25944e589bd05d6 0x6bc0d6899b039e 0x73e57b8094835b 0x49c4c586410359) (w 0xedc100888c83bb 0x3e346ab85b71086 0x7744e28f930952 0x266c32280a105d6)) (q (w 0x272c4c581ad039e 0x274c4f289e1024e 0x49e51681a7118e 0x3e8450e82111305) (w 0x2841a8863b0d42 0x16bc41d41ad8c7e 0x6b20e7c99310c6 0x6b646389e50c7a)))) (q (q (q (w 0x124424c85b51325 0x289c2cd89db01da 0x277c35082eb1dba 0x2c1c3bc8fa106c2) (w 0x3b62fb873113ce 0x6d47d0809306c1 0x278c72840ed81da 0xbec44287131326)) (q (w 0xb5426586750612 0x279c54a8adf0f92 0x142c06c41dd8e5a 0xfdc4c940d9887e) (w 0x316c41d81dd01b2 0x267c4698983087e 0x1a844ef8fa1143a 0x3b41a287630002))) (q (q (w 0x69c5168127035a 0x28d206cc9e1118e 0x8044ed40ed832a 0x9f42db883b1aae) (w 0x190450e84a91f1a 0x264c32280a105d6 0x1a844ef898301da 0x28b409381ad118e)) (q (w 0x3664f280d9034e 0x3b626b86f90f59 0x36609380d92089 0x362093c86113c1) (w 0x24c84740d9940e 0xbc417a8006832b 0x1c6c6778edd065a 0x1cb44f38a950ef2)))))) (q (q (q (q (q (w 0xee40f889f30e46 0x10046bb400782aa 0x262c0aa80d90772 0x39413741a79276) (w 0x1c6c1cc8ced19de 0x1cb44f38a950ef2 0x1af20d6c1550772 0x291a0d3c9e5034e)) (q (w 0x285a0eeca2d02aa 0x6d20f1c3b91f46 0xd8404989df08f2 0x77451683b90c76) (w 0x3e820d3c0d9034e 0x25920d3c1a70c82 0x6b44ef8c850c7a 0x284691872305d6))) (q (q (w 0x26bc4c58009166e 0x28741dc8351035e 0x20ec38988848013 0x277c30a87bb17ee) (w 0x10fc10880a10c7e 0x1a844c183b906a2 0x185427582b683bb 0x7747d0863d13be)) (q (w 0x24350898303c6 0x28b40d183b9143a 0x278446381a701b2 0x6d2004ca0713ca) (w 0x2d1c20240d982de 0x68e00689e082df 0x24c20e40098012 0x3e9c05f41a792ce)))) (q (q (q (w 0xc3407741dd8eae 0x1bb44928d1709aa 0x156419d878f00da 0x234048821f043a) (w 0xe29880030a5a 0x1dea077c7bd124d 0x299c80641e389fa 0x198c15241f38b56)) (q (w 0x80656f8b3d05aa 0x1fb4100872d152d 0x267c5c185570eb6 0x125c32486a71fba) (w 0x65459f42018926 0x8040aa8fdd087e 0x1b4431d846d13da 0x8361bf83148403))) (q (q (w 0xee4215819513d9 0x656100846d200a 0x28cc49485550579 0x282100c483037a) (w 0x24d421f863f11ee 0x24f42ad89270c76 0x8760d782011272 0x69c64285db13a1)) (q (w 0x271c31f80a11ff2 0x18ec0d3c9bf12ce 0x1f0462942018402 0x190c4b780a1058e) (w 0x87e2ad83b902aa 0x18fc050809312dd 0x9f464988f88453 0x8a44af863f0142))))) (q (q (q (q (w 0x6f410f855b0772 0x65410e82011f22 0x80645381958012 0x403a10ec48303d5) (w 0x24c0ee8a7b0f42 0x3d61b580f4843f 0x90c15589450211 0x6d459380e502a2)) (q (w 0x1de44f38a050e0a 0x37407a8ced14be 0x2ca417189030faa 0x18fc050809304fa) (w 0x23244c183510a16 0x26341dc895512fe 0x18ec4c2892b043a 0x24e40ca80090402))) (q (q (w 0x6bc0ca8201043a 0x107c20d40f58012 0x1b4084c51f12e2 0x234c1758030832b) (w 0x32144f386a71ffa 0x87631c8e028403 0x11b4359820106c1 0x324c16a422993da)) (q (w 0xc084422f951e 0x156411787c91ca2 0x126421f83330aae 0x3ff47ee899f11a6) (w 0x55428586b30d4e 0x10fc2ad83328007 0x24001846c8213 0x27b2001c27113da)))) (q (q (q (w 0x11b400180a10402 0x3d400486b30452 0x1f22001c8a713d2 0xbac2474201910e) (w 0x249c0d78fd90453 0x3bc1b08235926e 0xaf44e6423b9266 0xbac24780308487)) (q (w 0x1d4c7d382430932 0x24c39889e712de 0x33ba121c6b3190a 0xaf44b383b903c6) (w 0x284121896105d6 0x25a20f1c0010c86 0x24a42aa82bd1f22 0x8ec0f18243837a))) (q (q (w 0x78e00180f50012 0x94a11dce491375 0x156c22585ab0baa 0x6f4000823b127a) (w 0x24d411a86ad0142 0x24cc493893701de 0x33ca077c3451352 0x23ac39884cb0f3a)) (q (w 0x1f24728819513e6 0x239c4d9850b045e 0x1564046809107b2 0x12641998b3f0aae) (w 0x5544e389ab139a 0x6bc83d8dd0832b 0xee42ad821d02aa 0x26a4359823b032a))))))) (q (q (q (q (q (q (w 0x40778155068a 0x177c10889b6832b 0x1d4c3ce80c10c0e 0x28464280930e62) (w 0x6560778351032a 0x27cc38d832d20ed 0x27ec39a870119da 0x291440d82f505e2)) (q (w 0x27fc1dc8fb7168a 0x257c4b0895912ce 0x131c2f188e28423 0x184c1d883830142) (w 0x196c4c489bb0476 0x40ca89610422 0x3bc1a289a906a2 0x240f180ef0486))) (q (q (w 0xd82077c00301ea 0x1c1c4aa89870352 0xce440141959306 0x1de436a8f0119da) (w 0x1cc44f38813160e 0xee40db82010e5a 0x1f642fd85e083c7 0x31f43ff87f51206)) (q (w 0x179c2058bcd048a 0x253c37b89410e8e 0x238417882f50352 0x25c2108c14d02a2) (w 0x8043fa81151e02 0x8840a18adb03c6 0x50e28580910822 0x78e1dc84010365)))) (q (q (q (w 0xe1420f87370835 0x1b428f885b12e2 0x6d4539808d1ca2 0x8440f18401065e) (w 0x18542b485650286 0x8ec4c683b903e6 0xd44359850b0002 0x261c0d480a11256)) (q (w 0x23244bf870712aa 0xd144d489851306 0x3bc0f58009032a 0xd82001c0f50006) (w 0x267400381ad1c86 0x1ab40de8001057a 0x17dc31d89970d4e 0x24b41a88009035e))) (q (q (w 0x25f44ab898f1326 0x6b43bb40078006 0x18fc0508e4304fa 0x6bc241899d0772) (w 0x255c4c7892d06a2 0x240f2899512fa 0xbd479e40ef9326 0x9e454a85bb0e36)) (q (w 0x1c8c36f872d06d6 0xee41a889f303e2 0xb5407380ec81eb 0x28dc0a987c10122) (w 0x157c07a81ad065e 0x8ec4ce83b909e6 0x142c4c788cd06a2 0x27f4175906c81db))))) (q (q (q (q (w 0x407640f5835e 0x26a4762897d12ae 0x265c07a80a103ca 0xd144ca8eb701de) (w 0x264c4be8053000e 0xe0048003125a 0x13f4399400797be 0x367c6d983b90ab6)) (q (w 0x369c00082bd1b2a 0x1c31d8f9b1ee2 0x159a029c0030012 0x156c5e387c3151e) (w 0x75c6ca81a7087e 0x41958f7102aa 0x3b67cd8da7068a 0x36546d98e4b0211))) (q (q (w 0x4195804f03ae 0x369c0768f71068a 0x2402980071f36 0xe0018d970006) (w 0x1e50f85ef077d 0x234c4428b0101b1 0x1a9c027c1af133e 0x2c0a029c5550b0a)) (q (w 0x3661d88aef03a6 0x1e2c1c1824d06c9 0x8dc09a83291d9e 0x2c0435a40ed8472) (w 0x389441d80ed110a 0x1a9c04981af01b2 0x28431d8fdd04fa 0x389441d40d98c7e)))) (q (q (q (w 0x18c473c813315de 0x17bc5ff88f11d9e 0x1a9c7ee827d01b2 0x14c31f863b0142) (w 0x284049846d1596 0x14e4f480090c7e 0x221206cc4d90a39 0x34a076c04f0ada)) (q (w 0x2bac40f881704ca 0x20ec170840500fa 0xee40768e251652 0x1a9c7ee89bf04fa) (w 0x63c06c863b1596 0x2431f80a10126 0x14e001805308da 0x3664cf813b137d))) (q (q (w 0x13a029c05313d1 0x380a027c5550b0a 0x3d624c80ef8402 0x279c4a8877901e1) (w 0x2c0423a8ba5177e 0x4d422e8aef110a 0x234c4cf81af154e 0xcfc10940f1809e)) (q (w 0xec417a82f10cca 0x1e7408a812d0252 0x64c0d58cdd1202 0x10ec02d84691b72) (w 0x53458085510ae6 0x14dc0d7813f028a 0x11424c86a7133e 0xc2c68b405b89ea)))))) (q (q (q (q (q (w 0x2a54018878f0ae6 0x2cfc39689e708c2 0x394427a805b036a 0x107c5e082010cee) (w 0x13c07a80f107f2 0x136455888631ed2 0x1b4447880b30652 0x234c4cf85370d66)) (q (w 0x190c7ee8ffd0932 0x16e35382710f16 0x2ce24c855501dd 0x218c33d83710309) (w 0x107c4a480291a2e 0x2cc7318029826a 0xee430a80ed11c2 0x234c4cf805b137e))) (q (q (w 0x190c7ee8ffd0932 0x2b2c35382710f16 0x2bbc580863880b7 0x2ce2aa85851c06) (w 0x19c032824905bd 0x5a403885510356 0x10c26c8f69040e 0x92c00986811562)) (q (w 0x3ff447880b30652 0x1a9c138878b0c86 0x155401440439c92 0x201c73188e1110a) (w 0x10c4df83b90c2a 0x16c04080871076 0x9c43c586431fba 0x2b2c2368009035e)))) (q (q (q (w 0x1a9c469899f0006 0xa60298ffd0932 0x380c0a88461088d 0x6d451e8db90f2e) (w 0x281456d81030faa 0xbac01881dd13ce 0x234c01480a10126 0x1acc3538ffd133e)) (q (w 0x14c23685370012 0xa64f689e90006 0x2152021c5bf0a91 0x16e49980538d5a) (w 0x196001802910c1 0x21c2038c0b30579 0x153c1848677027e 0x1eba059c6750cde))) (q (q (w 0x6c44a287170e22 0x2360468091029a 0x1cb468b8a951ec5 0x2ef40d98c7b0e22) (w 0x144482a832e81db 0x2cc265808d01da 0x23842aa85650ad2 0xd144db86151cc6)) (q (w 0x1c44b483b90c86 0x12644cf88d312da 0x1940de8d8f0d5a 0xa431f81af00b6) (w 0x238a032c0090006 0xf542f789bb0706 0xd1452c84a70c3e 0x1a1431d804f0dce))))) (q (q (q (q (w 0x32e41728100809f 0x19bc13e86771652 0x155431d8de5136e 0xee435688d3133e) (w 0xe5c52a80d880e3 0x2a543e4827504ba 0x279c0dc8c7b14ca 0x2e340da85150e5a)) (q (w 0x152c2a7843b027e 0x124c469899f00e2 0x1ab4049896d092e 0x47c28b40718772) (w 0x1f5406c8945081e 0xb8c08089030f66 0x26dc13e8b2905ca 0x124c469899f0c76))) (q (q (w 0x1ab4049896d092e 0xb9452a408d8772 0xfac1f480d904ea 0x1de43e483970732) (w 0x6d439689e7152a 0xee403884cb011a 0x124c6c7804f12d2 0x25b44cf88d30932)) (q (w 0x16c04983510d5a 0x1940508861037a 0x13e00180290012 0xa4027805312b9) (w 0x218475b80298006 0xa44c981e50006 0x13e576851c8053 0x19601481db0005)))) (q (q (q (w 0x31dc2b1865f05a1 0x16b4286870680e3 0x36634386ca811b 0x204c3e4833d0a19) (w 0x1cb44f384a1093e 0x3be39483f481db 0x339a078cf27137d 0x3d63b782ed0112)) (q (w 0x40642383250a91 0x1dc2084c0810385 0x119c2d9801b1b86 0x4a612480a0823f) (w 0x282099c24f0141 0xb1405c40af815e 0x28e05180a08173 0x2ea09ac2d70141))) (q (q (w 0xb6405040bb858a 0x50e1628afc8277 0x203a0a6c5bf0141 0xb1440f4151858a) (w 0x61650980a082d3 0x2820c9cdc10141 0x39bc05041959cd2 0x6a675a80a0834f)) (q (w 0x24120d6c2c504d5 0xb1462541af858a 0x74e1628a108373 0x1d020f1c2c50c65) (w 0x2b3c05041f1858a 0x80616287e683e7 0x992108cad10141 0x16540504213858a))))))))) (q (q (q (q (q (q (q (q (w 0x8861628ba8843b 0x97a117c2c50b31 0xb1401a4237858a 0x8e613380a0806b) (w 0x282121c2c50845 0xb143c641cb8396 0x9263dc80a0848b 0x282127c2850141)) (q (w 0xb141414253a0ae 0x97e162901884bb 0x2820acc1590141 0x376c05042658b22) (w 0x9a652180a084cf 0x282135c2c508f5 0xc74050426f98ca 0x92e12580a084f3))) (q (q (w 0x282119c2330141 0xfc050428385fa 0xa1617c80a0807f 0x56a143c59d0141) (w 0x1314050415b858a 0x2a605480a08517 0x282147c3d90141 0x15d405042938a86)) (q (w 0xa9672480a08537 0x28211dc23b0141 0x9c405040438086 0x96600682588143) (w 0x40ac56c8daf0f15 0xaae044848e84e3 0x1c2156c0010b65 0x5c41d40718c56)))) (q (q (q (w 0x4be09785aa855f 0xaf415bc8610001 0x2d1c60e84048577 0x16cc1fe8788858b) (w 0x2b1c0b142c78b6e 0x7d406441638392 0x1da43bc85088193 0xb5e1318af085a3)) (q (w 0x15f216cca6f0b61 0xe428c42df87f6 0x1124557403985be 0x9c201cc03907f2) (w 0x83c09e427183ee 0x18541e28626827b 0x211c5958100841f 0x29cc2c487868203))) (q (q (w 0x3b7437e877f0c26 0x26247e388d085bf 0xa2a16fc2df0762 0xb7c44e416182c2) (w 0x315a145c8a3115a 0x22cc4b388451356 0x1322176c8b31fea 0x21b2177ce8b16fa)) (q (w 0x214a178c84503d2 0x28cc12c416582ca 0x20f40f4886485eb 0xbe60048f7483d3) (w 0x247441484a300d1 0x1aa412c42fb91ae 0x2d1c25882d885fb 0x3162180c9e905b3))))) (q (q (q (q (w 0x226a04ec09d1462 0x276c6ab430b8642 0xe84818813f02ba 0x2784175827d0bd6) (w 0xbe446b89df145a 0x19044f28a1d118e 0x2bdc4f043159772 0x220218ac1a3062a)) (q (w 0xc664f588cf0236 0x1f5218ac63d0629 0x29e40ab409b8136 0x2f7c080431d8392) (w 0x235c4918315068a 0x2424320891b0886 0x235c48e80c7122a 0x190476643259772))) (q (q (w 0x21d41db81451aae 0xbac19289130066 0x225c0638909123a 0xe62192cbb911ae) (w 0xc92193c55b05a2 0x138c3c543258c7a 0x9c4f486a70072 0xc9418a86410076)) (q (w 0xca622189be8073 0xae7ee86a70055 0x23bc3208bb90072 0x2f2421485ac8073) (w 0x44c03686670dda 0x1da453989f31842 0x1b63bc877f13ce 0x252c54a830d1841)))) (q (q (q (w 0xdd405a82270ea2 0xecc1da806d144e 0x11746ab808f0116 0x260c5048ed510c6) (w 0xb14469899f1326 0x1a9c175827d0262 0x235c7fe8fdd13d2 0x2ee43208325062a)) (q (w 0xe6705803908da 0x19045dc802b1ff9 0x20843c5402b8072 0xc94013803b144a) (w 0x19041a28039862a 0xb9c113406d8056 0x251c59382c91296 0x1ab41a481bc8117))) (q (q (w 0x1f8a05ac3151266 0xbac51f85d90bba 0xb9e19e85a88593 0x128424f8a731026) (w 0x193434d87fd0fee 0x1efc073853c861b 0x250c4a589e7151e 0x2bcc173408f811e)) (q (w 0x302073c7c91022 0x89c0738a05011e 0xc342ec85e90bce 0x156c0e883c50782) (w 0xbac05a893d0c2a 0x24dc499892d1256 0x1acc45d892f126a 0x2a2205acbb9062a)))))) (q (q (q (q (q (w 0xb9e60e80c18692 0xac0368345062a 0x2a3c3ca432b8c82 0x1de43f784a1093e) (w 0xee45f0804502aa 0x1f1c449898519de 0x4182196c995138e 0x1e3c56f8557099e)) (q (w 0x241c0d984a10e5a 0x308c43689510226 0x8f42ec823f0df6 0xb2451f808b0c2e) (w 0x9f44d988e7008a 0x9540a1408b85d6 0x3941b583651492 0xe6c4f98a270612))) (q (q (w 0x281454a86ff0ef2 0xed404587510eaa 0x26cc4c68d570766 0xc5401388d71fea) (w 0x22e5dc827d05d6 0xee42e587ef12fd 0x9c198808b0886 0x10945dc82eb062a)) (q (w 0x22c4cf83288117 0x1094196827d00b2 0x11f4175832b1272 0x2d418a80271772) (w 0xc94320802b00da 0x27341dc832680b3 0x261c33c8d8f0692 0x2d402c8997019a)))) (q (q (q (w 0x190418a8bb900da 0xec06040598056 0x211c60e83210432 0x228c45584431166) (w 0x16444c88a5115a 0xc9401383450056 0xae5dc8641062a 0xaf202cc335041d)) (q (w 0x139c362406d9b6e 0x864338408b8642 0x9c01d808b0436 0xcc4467408b8d0a) (w 0xac1808314816b 0x1dac73984f68183 0x3044f48315168e 0x3965a384f68183))) (q (q (w 0x1a142b083450fb6 0x30401c420f8116 0x3fe201cc641068a 0x3b746ab877b18c2) (w 0x19dc500834b03a2 0x2c5427b8555026e 0xbac18a8403168e 0x30410789391772)) (q (w 0xc5419286410056 0x19dc4c041378072 0x13dc2aa88891022 0x2d1c58a87130ed2) (w 0xee4201883f0732 0x261c4e68d8f1f1a 0x24dc06689c10cf2 0x83c5dc8039026e))))) (q (q (q (q (w 0xc94320802b0182 0x37ac7704039862a 0x109c00e85d9048e 0x23845948a1904b6) (w 0x22cc65d83b9098e 0xbac13e80c1041e 0xe444c88ad1156 0xc5435988d70056)) (q (w 0x765dc8641064a 0xae0458c1d1511 0x7401cc08304b1 0x22e00e82c302c6) (w 0x22c00e800d1b49 0x1d2c44d401d8c7a 0x9c5dc89e902a2 0x248a045c31517be))) (q (q (w 0x247448d84430202 0x235c48489151226 0xd1404583151772 0xd2401540c18c82) (w 0x156c0e8402b862a 0xec0e3892b03ce 0x24b449e88bd0156 0xc54013801d1772)) (q (w 0x19041a280c10056 0x4bc2d440cd8116 0xfac05689a71112 0x204409e8f1f1dba) (w 0x1db43b487530ef2 0x2c2c1cb872714e6 0x5740f38309065e 0x2ac0e3889b027e)))) (q (q (q (w 0x33405a803b003a 0x190404583450056 0x2ee418a80c1004e 0x22c06080270616) (w 0xae31e83151772 0xbac16d80e51b4d 0x235c484891d1236 0x190418a808b1772)) (q (w 0x226c33584f68157 0x2b60138b470a3a 0x109c231856f0009 0x23845228a19110a) (w 0x9f406482eb098e 0x25a449986150772 0x6f44b98d8f0d5a 0x1904055820f015a))) (q (q (w 0x1acc5dc88d70116 0x18f4015801d062a 0x2acc53c84fe8057 0x72459c831d1bae) (w 0x2ae1c288fc8117 0x72406480a51a6a 0x7446b80c70116 0x225a00ec02b062a)) (q (w 0xae00e88d700ca 0xac00e80291c15 0x225c0d280028057 0x2282001c01d11ae) (w 0x22cc6d28be110c2 0x126417582f90516 0x226444e88ad1146 0xd8401580030052))))))) (q (q (q (q (q (q (w 0x7401440a5803a 0x3dd4014c02b0006 0x8ec4348000815b 0x1a140a688f11b4a) (w 0x13841a280b2816b 0x15544458da50772 0x22cc65d83b91cc6 0x228c45580ad016a)) (q (w 0xa444c889d115a 0xac001801d014a 0x22cc14588b08007 0x22ac24c84431afa) (w 0x229444e88ad1146 0xac00180291132 0x66a001c01d014a 0x5c03d40298536))) (q (q (w 0x7446b892305f6 0x2834018402b8006 0x374c1bd8adb0e42 0x260c65a874511a6) (w 0x2b2c4eb827880f7 0x3f7403d8932814b 0x28c45789ed0d4e 0x2940bf80f9038e)) (q (w 0xa4359851d1456 0xc050801d06c2 0x5fa014c43917be 0x740508817014a) (w 0xa438f843900f7 0x1ea014c00317be 0x10e446b891312d6 0x205a014c0030052)))) (q (q (q (w 0x29601a81511b8e 0x154427180610741 0x249a056ca1f157e 0x249a059c01d0b16) (w 0x147470184cb1e56 0x1de43bf8a8f14e6 0x745858a011dba 0x2f7c0528028816b)) (q (w 0x2d0c09540298872 0xaea060c0811bba 0xd8401580cd803a 0x64a015c02913ca) (w 0x6145ad838f0532 0xd846018195062e 0x25400580af04ce 0xd1411d40af8c6e))) (q (q (w 0x7ca072c36111e2 0x147456684cb1882 0xd8409f80ca8203 0x1f24547810104ce) (w 0x24f4495855b1c06 0x32e31b801d124e 0x29cc0808e0312a9 0x4fc585832f0f82)) (q (w 0x2b340f9828303ce 0xdac58f412f803a 0x65409f83090772 0x2c1338c03051e) (w 0x407280cb025e 0x2bc00e863710c2 0xae00180290056 0xac4f040cb9b4e))))) (q (q (q (q (w 0x16142a2821c825f 0x1b2c1c283831376 0x19c407d806d0d0a 0x1a144788043068a) (w 0x58441d40fb86c2 0x126466f8d5d2046 0x25a4499895d0c2a 0x6f400e86ad12e6)) (q (w 0xac065812f01f6 0x4de1b080030052 0x25741dc855b1cc5 0x25cc4b481eb1266) (w 0x741b081370d5a 0x32c09780fb037a 0xae00180290056 0x27945f082df1245))) (q (q (w 0x392c43082eb1222 0x7446b8909121a 0x71c3908c588197 0x26f42478081086a) (w 0x21847d084991afa 0xa4065809505d6 0x3ee00e802b0006 0x249c4aa8be112cd)) (q (w 0x3c44c1412f803a 0x224095848f0faa 0x1c844578999025e 0xbac43082bb016a) (w 0xa400180cb01f6 0x278405ac01d0056 0x3c600e8dba8197 0x3394292850f0f89)))) (q (q (q (w 0x1dfc30e8a731ca2 0xee46778adb0dfa 0x267c2218be10062 0x1ab44b4893311a6) (w 0xbac078849905be 0x2d40de80cb0d66 0x28ba015c02b0052 0xac48e8029015e)) (q (w 0x402018c00311ae 0x1f240ca8a8f0016 0x156c26885ab06d6 0x4fc83d853e815f) (w 0x28c39081c71112 0x27341dc80af115e 0x44c380e5087e 0x363c4b0871f10c2))) (q (q (w 0x235c48e8003126e 0x270400e80310052 0x277a018c02b06c2 0x2d0c5f040a38056) (w 0xac49b801d115e 0x1f0465540318062 0x22240a5832f0a3a 0x261c2ad80310e42)) (q (w 0x28c15d89cd0772 0xa446b891d0006 0x21840158937003a 0x5cc25740318052) (w 0xac0188d8e8147 0xd4a018cf610057 0x3b145fb88810e42 0x26741b08995136a)))))) (q (q (q (q (q (w 0x265c000897d01ca 0x24b44fc803110c2 0xac4898003003a 0x27e2018c02911ae) (w 0x138462c40af8056 0xc241b4889b16a2 0x37740e3813f072e 0x1da407a88350e42)) (q (w 0xee46778779140a 0x24b415d8035133a 0x244c001801d12ae 0xbac4c9802911ae) (w 0x2bc01589970062 0xac4c986ad037a 0x10b42c987588007 0x1e8c28f84d90836))) (q (q (w 0x1c4c41d40298a3a 0x28415280288057 0xc00e88c717be 0x4184577907a8053) (w 0x1d642d885550b1e 0x132c26e83a5085a 0x14743d1817f0a3e 0x260c4998003003a)) (q (w 0x1eec01540319412 0xae03883b9110a 0xa435380311151 0x231c5ef82a50142) (w 0x1c4c2c38bc28063 0xc601889e880e3 0x3122014c02913d1 0x3e4197849d0f3e)))) (q (q (q (w 0x14748208aef1076 0x27a403d8419034e 0x1a9c48c893312ba 0x7400188d70052) (w 0x129a014cffd0062 0xa402940318af2 0x2c04577832e80a7 0x24cc03887130dfe)) (q (w 0x33fa038c8d71232 0x15ec4c487870762 0x12b46ae8885137e 0x20ec17b8087093a) (w 0x21841b089b700e2 0x22a4499895d0012 0xc014801d00a6 0x1c64308d8e80a7))) (q (q (w 0xfda029c02900a6 0x369c03dc4030002 0xedc3dd80a19052 0x2434004886f10ea) (w 0x242444b891d0066 0xa400e800311ae 0x21c28340af80a6 0x24ac415893505ee)) (q (w 0x21e00e8899124e 0x2d64178d5d12bd 0x20f40aa907b05a9 0x32e1dc88231066) (w 0x33bc45582a90ef1 0x2d406582f71aba 0xbb428e84cb010e 0x403d823b08e2))))) (q (q (q (q (w 0xd841a289a9003a 0x2bc02980290006 0x2be2b08a88810f 0x2d617c808703c9) (w 0x258403d82810819 0x270433c8d8f130e 0xbe41b080b5115a 0x14c014801d0006)) (q (w 0xd14057804c816b 0x24cc004808706c2 0x14c05a88a91372 0x49a004c0290006) (w 0x34c441d40538052 0x25a4499895d034e 0x6f44b980310d5a 0xd8400e88610dd2))) (q (q (w 0x14c0ed8071029a 0x14e00480290006 0x10640ac82931599 0x60c133408783ea) (w 0x4a43eb40b5959a 0x12c71b836906c6 0x34c406f40cb9342 0x37c06580a881bf)) (q (w 0xd1c0f9851d1912 0xd841a28a1d016a 0x431b81a7010e 0x3e844f089df145a) (w 0xa4001801d13ca 0x1a2054c0530012 0x4066807b08e2 0xc46b83611b4e)))) (q (q (q (w 0x2a40298029003a 0x2bc50a892080d3 0xd140218561094e 0x293c0d0404386c2) (w 0x15c0318dc3019e 0xd1c13281fb04a6 0x14c04380b480c7 0x2be00180690012)) (q (w 0x37fc0de807b1055 0x21dc49e903d0d5a 0x24dc4938933126a 0x92c03140b5803a) (w 0x147c528841a80c7 0x363a065c0010b62 0x25a4356895d01be 0x18c06581bd12e6))) (q (q (w 0x2d41a289a90016 0x24043801d0086 0x14c054806906c2 0x2572031c0030052) (w 0x25a40d386ad01be 0x18dc38f81bd12e6 0x10c05a8063015e 0x14c004801d010e)) (q (w 0x2a4014806906c2 0x1a9c0d240098006 0x282014c8d71232 0x1a9c01489e501ea) (w 0xedc76e8779140a 0xcc486891910ea 0xc46b8909123a 0x1b3a021c009003a)))))))) (q (q (q (q (q (q (w 0xaa42f1877908ae 0x12e43ff883b0ca2 0xbac24884d903ba 0x10cc2d8851d0126) (w 0x27a44f688a9133e 0xc46386a71ffa 0x8d2029c009003a 0x249c499882b093a)) (q (w 0x2400e89371132 0xec4356894c80c7 0x21844c486db037a 0xbe4389857b0d0a) (w 0x1de428a8a7c80d3 0x1ab41dc8cef11aa 0x369403489be8143 0x257441d849d0142))) (q (q (w 0x21840de8d8f0d5a 0x1c4c5a18d9300c6 0x74004804300a6 0x14c02d40a18006) (w 0xedc23c8bc280b7 0x21840de90230d5a 0x1c602980708153 0x218405485871011)) (q (w 0xc004805300e2 0xe92029c05b0142 0x1b3c28f851d085e 0x151c4df836b183a) (w 0x2824175802b0126 0x27a44f689331306 0x2400e86a71ffa 0x1ec0de402b8006)))) (q (q (q (w 0x7449980630d5a 0x16e17c80530006 0x257408c809314c9 0x1ab417581cf076e) (w 0x6f46c7804d2046 0x7405e807b0e26 0x16c00480030b42 0x18e02982f90056)) (q (w 0x1c600e89a50219 0x282441d80b7137d 0x11c415e8071091e 0xbe4015805b0002) (w 0x18c6c98b4300a6 0x1e9a038c01d0012 0x163c41d86e70762 0x13435681550d0a))) (q (q (w 0x13617c81bd03d6 0x26e44e683b9043d 0x1c415e89a712c2 0x16c00e800108e2) (w 0x2d0c02982f90056 0x2022038c00900c6 0x16c0318071009a 0x14c00480030056)) (q (w 0x364c247402b85f2 0xbac000807b08e2 0x22744568da50d4e 0x14c17c802b1152) (w 0xae004801d0006 0x147c0bf802f102d 0xa026c01d006a 0x231c4f08637161a))))) (q (q (q (q (w 0x210a029c02b0086 0x29ea02dc6a101ea 0x4104044839716b2 0x28143b4805b1076) (w 0x14c4ed8edd0ef2 0x18dc43082eb11e6 0x27847d089df145a 0x2400e8003118e)) (q (w 0x40b2029c0430056 0xac00481fb03e2 0xaaa02dc0030086 0x249c499882b093a) (w 0x7d462c4063803a 0x40658de10b66 0x1ab40de88610a3e 0x27a2038c01d0d4e))) (q (q (w 0x11dc2d9404d809a 0x102421e806e8143 0x13e42428d9d0186 0x9ec56d8b070e1a) (w 0x29ec3bc877d04ea 0x12740448edd1c4a 0xee42eb89be80df 0x13405081bd00de)) (q (w 0x61c0fa86e91306 0x245a180630d66 0x1c44ae805b1076 0xc021802b00a6) (w 0x96c6f64043803a 0x367421080231dc2 0x1df456d8b0709f2 0x2bbc76e8a7b0ef2)))) (q (q (q (w 0x2d0c35988d70086 0x257402d883b0112 0xc015805300e2 0x1c44dc8009003a) (w 0x2802001c02b0006 0x16ca004c3b11312 0x8e0fd804915ca 0xa015c1a30005)) (q (w 0xe4001404385fa 0x125428288ec8093 0x12458482250db6 0xc063802b0392) (w 0xe14177404991ae 0x74520870f0b6e 0xc063802b0392 0x32ca024c04911ae))) (q (q (w 0x7040e28e6700ba 0x7b418c404d870a 0xd3c22f81870cc2 0x1360e48c87009a) (w 0x7140ca816913ed 0x375c589815d070a 0x724026815713d6 0x60a026c8d7018e)) (q (w 0x7040e2805d03e2 0x235c0638023034e 0xac024804d1612 0x409a029c0030392) (w 0x18544ea405b8832 0xbd417881e90772 0x124400683450fd2 0xdfc1c1836b0b6e)))))) (w 0x10c0438b4300b6 0x1340e480ab1afe 0xc063802b0092 0x2ec05311ae))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,16107651104),(2,297137347494770285183347638311),(3,76473745654663023586574512),(4,9187469442890429513789),(6,1761313),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,10671595665),(12,102816619053134),(13,132506252435616),(14,1695930),(15,136901345615986),(16,102815948431406),(17,123709756268689),(18,9335038892432046751883),(19,136903090692231),(20,14698365110),(21,16644964538),(24,626472923849615181406763450482),(25,123707273224246),(26,118209782112303),(28,15033679905),(29,14698537099),(30,37782510941183409924800544),(31,68613440102104832433602606),(32,963870386419859479),(33,16107651187),(35,1139531115805499549),(36,16107651230),(37,9335151500564874297500),(38,1121519465001115681),(39,1121528812796477624),(40,4464548958985185861649),(41,16107651217),(42,1058448728715944075),(44,61147023404446352143336129904047947810),(45,8301863596116787060893),(46,131957100331165),(47,15385147569556775731229),(50,1008919578711162911),(52,42041399451132745116256913113479503903),(53,123709487775768),(54,76473745551076383328977010),(56,123707541676135),(57,136905372401833),(59,8080516178031825715357),(60,507612241893141447603477659787),(61,616566683415312990749636829298),(63,1139534413333717165),(65,123155906224161),(67,1013410532143898670),(69,123159195148321),(70,871582331249792817666055667744),(71,8377637925548612413358645560205327),(74,1117024661265236065),(75,6715330995445109481526),(76,626472924402940925382088851629),(77,58654497756310373103638112957756686368),(78,981886984019648647),(79,15975443379911454359581),(81,120407194738827),(82,968376186747904047),(83,8338910223695779127410),(85,1121520014555611289),(86,626463856500027076338846318646),(88,113810125045895),(89,1053944572620955691),(92,7600707155339020124207),(93,7600770205733803311151),(95,1072086298937728802744458010638),(96,1072128616322540679405517529120),(98,8301755495981633437729),(99,12214255649),(100,123708950962333),(108,136903493353586),(109,1135009922716500082),(110,12987070831176561827872),(115,4594123672021501247663737600865965848240980000),(117,8892168412026620747834),(118,3200327097113337301317755208825443255392542752),(119,8892344073305359761522),(121,1657386792527921199),(122,11142342383908612857873),(123,1080951332012187760),(126,8276094665860160089348510792810521),(127,842273747042017394),(129,1022662088029581465168818470943),(130,1139528917520367730),(131,479138343840596640478122039811007288967193),(132,87971601793039),(133,279803768244459379704197259281),(136,139104395567159),(141,87421711687819),(142,842273747243212914),(143,9298244504365607141406),(144,1013393482733314071),(145,9335043406478376927403),(147,16644792434),(148,100616656707630),(149,15975704552955713945614),(152,1121528263040491673),(153,100616522227758),(154,94019452526638),(156,6825804271210400710688),(157,11476983854),(158,166042362306595),(160,123617277192007762168791065),(161,92370185011247),(164,9335174021861613166706),(166,1859630),(169,10551947481160811274251),(171,123155772473377),(173,927828944950026287),(178,837753103238774817),(183,118211728761036),(189,3579078218551633723421),(190,981901281160552563),(191,8043748803316745814131),(192,123709286916303),(196,8744319704667450179616),(199,1135044011469906035),(200,990912328102273183),(203,123709286490257),(204,124252666609747),(206,96722773211589328304013344),(208,792727004046802990),(209,2031649),(212,846779545893888046),(214,594274089346003109689253003311),(215,9003065053097269018671),(220,1053936882281472047),(221,7932942225992777457819),(222,14362820694),(223,1012731670813146644380595273760),(229,1080966727187955758),(230,10551947454772330766350),(233,842273744625745967),(234,76171218979794941218095218),(235,15704965226),(236,8276094665860160089355107862577177),(237,1794230),(240,871582331471207838678326116464),(241,102816619323439),(245,14631485530),(247,123154966822945),(248,824246703410536495),(256,626468388938625793089275478063),(260,9187320822454533054599),(262,136901480063123),(264,102815008645166),(265,11208302639),(266,91819019944070),(267,94018043199622),(268,98416089710726),(269,124804368777350),(272,8633918497493259206703),(275,14905419600110310195234),(276,4169428075405744922638),(277,95117554827398),(278,99515601338502),(279,70729060223369592003510319),(281,118210050646062),(283,100617260490799),(284,842274297670090798),(288,34155733486838173957218329),(289,7600882804521184657455),(290,8634062628076712517679),(291,10847144912192706764806),(292,986391134677852206),(295,986391133402751022),(296,17531121683048928624328710),(299,990912328974418034),(300,704545),(302,70729097265501268687601711),(303,118208775643183),(304,12282372265),(308,626454183912689388502930833454),(309,7932942225440337117231),(310,118209916371081),(311,842267148361449518),(312,986375739837390950),(322,6383339152709354840110),(323,623989486545415906378987839534),(324,995415378242396298),(328,8855270421928506237040),(331,9334903784441547784225),(334,136901479964807),(335,132506251944093),(337,1630361895557537869),(338,136901479964718),(339,70730241089747271422132338),(341,34155954793723862473629713),(342,8302016736099390718066),(343,87421711335440),(346,1139534415481356442),(347,121510464962674),(349,1139547609352487026),(350,139104932823154),(352,1085491220020125810),(354,9335174029560073806028),(355,9298280541413325406323),(356,91278068831512751589679146),(360,11622570231469884006432),(361,8302030246898474532978),(363,101716906573991),(364,1139547610023649487),(366,1121528813467656392),(371,9335174029560812093554),(376,1134990678645768225),(377,842266599142613106),(380,16644522142),(382,942113),(385,4612208486017445126173),(386,8302003195060381950066),(387,1139527816330846322),(390,170161124192880507379784287869516688785440),(391,37782510941175713343291418),(392,11289920815357093109778),(397,132503701987442),(399,102816619585650),(401,102816350888050),(407,15791237118816493502490),(411,1360181098931675150),(416,115461137539186),(418,1917155),(420,1139547611030282354),(428,264948488252807814148411097105),(432,1925166),(439,136351656902713),(451,10551929466763308425241),(453,139104932405362),(464,80273610948662),(466,8043735295270669844595),(477,8597196169775274377330),(478,1008923974476546137),(481,132506251927705),(493,9187564045973415370897),(495,9335174026812032729202),(498,898782251622495135889449672765),(503,5111746643766533032005462230925468),(504,15089589791725851959306),(513,136905305530482),(518,557105359801759038414996586510),(537,9187491980134247612463),(538,9150512881256066572303),(539,34155733468823775514845216),(546,896319142465953906),(551,98967590600819),(552,1121514517198995639),(554,9335110950026084720754),(556,579422134970316159343226077299),(557,9150566931048664883227),(559,123155772538913),(562,1017933926738837618),(563,132506251952285),(565,981899631557959818),(567,2535566147433517388745280015540250),(568,1080984870673580113),(569,532377693172809480414463901836),(571,8302030246898272804978),(575,76171514195235423015723123),(576,123707608785053),(577,9335174017465445892210),(581,986391134678106271),(582,86871888511009),(583,34155954793723862473629710),(595,76473745587108477003858034),(599,87421510361227),(603,1022419930287661190),(605,5829734127279257632800),(606,932347937874485393),(607,8634058098081557733406),(614,37782510941183409924735008),(617,102816619380850),(621,14430150770),(624,120410953375858),(631,981901281160478835),(632,34458075608697675058839570),(635,136905574187208),(637,139103321710737),(646,12987070831177367224352),(649,102816619323506),(661,842260551895662620),(666,37782879903088132489469969),(675,2066251526631850197006),(676,1139547610090717298),(688,9335133493865563725938),(693,55916988558237004380626976),(699,124259646742642),(704,9335110971468977643707),(707,123709756219537),(710,102815008792729),(715,846779546564911218),(723,871582331471189790192002891855),(727,139103321661585),(736,626472622134709627167352127603),(737,1859699),(738,100614307520609),(742,118211728736391),(744,120410953392282),(745,1121524962358108274),(758,13282196222757367775272),(761,9335174029559335420073),(766,1121499123834781831),(769,1080982120619196528),(770,1941731),(772,4868288391184024437630446938226735),(781,9335173996571838972018),(785,12986944727088460570656),(788,2029358046730835386382),(791,2914855809863475519513),(794,15938955241026447081551),(795,14429610098),(803,7600878292668508332047),(805,37782879876059936313434141),(809,2914833288017047978015),(810,9298001285247925452954),(811,34155069241904340769439775),(814,29319845682389375690997777),(820,134705409843314),(821,134704335839346),(822,9187537010630480781426),(823,134155586912370),(824,134155586650226),(830,8301854571868054609943),(831,1139534414675697817),(834,139104933027954),(836,842273746303672434),(837,8080637777418975797363),(838,1139531664151781490),(844,1135041810701647987),(845,34155991763780352531103776),(849,9150296712870456139806),(865,10604445729),(873,12282388627),(877,136905573720217),(878,1135044010866090099),(881,9335174029561348718773),(882,138548934918205),(884,123709756268701),(889,1139540462124204220),(890,842258351462817825),(891,1823976541990764550),(895,3514655),(897,309519165923766794971811274812),(900,14362787955),(901,4612231007314721071136),(903,86871620321313),(905,15100780689),(906,1013428127618678984),(910,1008892086827352125),(914,842271545871089778),(915,3514653),(916,1085491219684532338),(921,15348200029416728420384),(922,3547423),(924,986406529451376754),(927,3186983),(932,3350823),(934,32341680530503392922173457),(935,7932514332893906550798),(937,3481903),(940,1135044010866016371),(942,1017928977057505394),(944,36272091640008663909163026),(946,3383607),(947,986391685037809803),(953,113810125037713),(961,1824012830304206920),(965,80273610948710),(967,1837523629186318408),(968,1080944184179867760),(977,131957033459880),(979,2213820975621899239441),(980,1139513521471742109),(981,1116972981198831736),(984,102816619479154),(986,124259109585010),(987,1139535512979595432),(991,1002817873374779577945752330262),(992,3514715),(997,1121520566459342962),(1000,309519165923789312967666040849),(1001,76473745654661923538010226),(1003,76472896852210410891444338),(1008,136901480063090),(1010,4169319978016350322705),(1013,123155906756641),(1015,37783211944481457986469920),(1016,13577366650333239574575),(1017,9335174030110500823154),(1020,1661890388665163808),(1021,26296350451642499535708185),(1024,113263053447302),(1025,36272091640008665385730100),(1029,102816686727282),(1033,3416445),(1034,8855446079355061403737),(1036,1121520564580032626),(1038,3383659),(1042,121510196109427),(1043,76171514195235423082831987),(1046,1139513521673158810),(1048,37783101309053560886132765),(1051,9298276030114432434290),(1052,1121528813467697371),(1056,117661637206151),(1059,1139547610090455154),(1062,684627416971264024),(1068,131957100494895),(1070,76171477238698530483658866),(1072,14698602610),(1081,1099002566443196530),(1084,76471457997162163891142791),(1086,9187460449436949430387),(1087,846779546565165170),(1089,1139547607003398258),(1093,9298167939323516395550),(1097,9298212975316300472413),(1101,100617260417071),(1111,1080987069696835665),(1114,11806425144171730042905),(1116,55012028466717430552936502),(1119,9298167922280885215325),(1121,927821796849270862),(1122,842274297670320242),(1123,2031731),(1125,510074821463145431833873080352),(1127,1008886590141939808),(1128,1139547610761625714),(1131,1523767),(1132,76473708626048742719709299),(1134,15638126793),(1135,5111746643766496111482519551737903),(1144,139104932520117),(1146,8670816494190054449266),(1151,101167351849095),(1159,14362787926),(1163,5111761502069503500052271492104224),(1167,1062978718233084019),(1168,8154442781860782784658),(1176,4169319975268645077023),(1180,9298140915528608497696),(1183,264949393471234821048244518918),(1193,80273610948695),(1197,264946674421302480244974952462),(1204,16913186940),(1209,15705227370),(1212,66497856833785376866967579),(1224,1008905284121591904),(1232,1139534962821079154),(1236,1121520564311597170),(1237,9298212975317508284491),(1238,100065357152390),(1240,8338910223695174844530),(1245,76473745587108476802629746),(1255,100617461899378),(1261,136349911326779),(1262,124255217016946),(1263,16644964464),(1264,2031830),(1266,2031798),(1267,3383583),(1268,1753203),(1270,13825368142),(1272,136353267212366),(1274,5111746641952664380945541043281967),(1276,16644833376),(1277,3547457),(1279,9298140911124588765262),(1280,138550948626493),(1282,3383599),(1284,981886980193509403),(1285,139104932528242),(1287,10671570977),(1293,12282380345),(1294,16644915306),(1295,139103053766856),(1296,116562259992721),(1297,11585037196439035723823),(1298,1017933924591100018),(1299,1441214006924009504),(1302,16644522042),(1303,136355549724784),(1304,87421711687815),(1308,8080637785666051260531),(1309,16644751542),(1311,1360149213027319846),(1314,4612172457768638611488),(1317,1441220604195176496),(1320,14430118089),(1328,14508844000472858901004302),(1329,9335174026808475754610),(1330,2213825479221526577166),(1333,4612208486565724749856),(1334,963850593868234838),(1336,138552827887740),(1337,3514721),(1338,594279228978066643760893263987),(1341,2213825487468333629454),(1343,842273747041992818),(1344,8043744285425212391538),(1348,76473745587107379573063794),(1349,3579082729847909646368),(1350,139104932921458),(1351,3383643),(1353,846779546565034098),(1356,1032495794575179479080858001434),(1357,842273745229897842),(1358,119861130215514),(1360,132506252378321),(1362,139103322202272),(1365,1121520566727778418),(1368,136901480038553),(1370,932347937941610635),(1372,139103053611165),(1373,8670956105778502656114),(1374,102815075917971),(1376,132506252443860),(1377,842273747646120104),(1378,1121499123834855559),(1380,120409073901710),(1382,100615112966278),(1385,98967590625448),(1389,3383631),(1392,1139547611097473208),(1393,1085466478256726161),(1397,132505379938449),(1399,102265051201597),(1401,15200626076826045120544),(1402,2066251526631850164238),(1403,14430101639),(1404,123155906789409),(1411,3481969),(1413,1135030266030686301),(1415,1441182670238515217),(1416,2066251534878657216526),(1422,1445688469694595098),(1430,9335174030110031011954),(1436,113810192195719),(1438,3416427),(1441,131951059410991),(1443,14430101705),(1445,13577366650333239574576),(1472,52174511276858908223245567086349860904),(1480,1013412731167121555),(1484,819740902477504566),(1486,120410617782426),(1495,1441220603993653277),(1498,13356005721448725102666),(1500,1695790),(1506,5903674261699917045793),(1507,12765709902292852490266),(1517,10551893420373096783894),(1519,1491059),(1525,100616656593031),(1530,15089999657227509891106),(1535,136905372393641),(1536,13577312604388260962351),(1537,100617260425262),(1550,139104932987093),(1567,7600878300365559554063),(1579,24181431311140196295327761),(1581,34155069322960886986653713),(1583,8117553798960379060358),(1589,1445706064028385306),(1596,37783101309053561758670880),(1600,136905573933257),(1603,87971601719431),(1611,4169432579003828797472),(1614,3579082729847909646365),(1616,1558361475721683018),(1617,810742502202261534),(1619,14020088509751939129436),(1627,37783211944481459865616416),(1629,8855491084563197567006),(1631,1058466873409495179),(1634,128106930692230),(1636,4169216388078565064718),(1637,1135043461982617789),(1638,29319845686869884500394006),(1649,175934275977248),(1651,11142306355109513519118),(1656,1139539913106481325),(1667,1441220603993825312),(1680,14315123789751940145186),(1685,14905419600110645796898),(1686,819754099772031030),(1687,1139531114798727325),(1689,37782510941178462122401809),(1690,85772108693537),(1693,29319845736440270149992480),(1694,6899902026121131114550),(1701,14429577351),(1702,118208238706823),(1704,94905289007702009469853725),(1713,1135039063399309484),(1724,6973639401789924311054),(1725,11806479189566281744401),(1736,711647911263723535),(1738,13825917006),(1739,15033876576),(1740,255041945181199821217651351566),(1743,16107618416),(1746,14362591262),(1747,1753270),(1750,12987070831177165439005),(1751,87421443252359),(1752,12215107614),(1753,16912924796),(1755,995415378779332754),(1762,8264857502583775559738),(1770,12322906976431257542670),(1774,824246152782291087),(1775,986391685037899935),(1778,1974499),(1779,9298172442926768193692),(1783,9335151511563211866284),(1786,109412398870107956041179215),(1793,12987016787981905813536),(1797,10604142622),(1810,2914855805465093472273),(1812,9298140884736309698590),(1818,1139543211641364653),(1820,1080981022584717456),(1829,8855364996965891448886),(1831,80273610948723),(1833,14362820666),(1841,309519165923789313519502458912),(1842,8855364983771751915550),(1852,1139543211641249949),(1855,124806650757288),(1865,309519165923789306371401580573),(1876,1139513522210095258),(1883,15033327712),(1894,8633913996085943459883),(1895,98967590600806),(1899,123709823377561),(1904,1621361843598065703),(1906,23878056036510077672480790),(1907,252227419736555537),(1910,27808651491857247890653210),(1912,8855279415932480438384),(1914,842260551761551505),(1927,9298140877039728304144),(1935,96723363809133159824875552),(1937,7708172341677700124820318760296474),(1942,34155733486838174024327200),(1944,12765583798204147130397),(1953,111234457600773039487164461),(1954,12214992912),(1960,309517351944682983435171766286),(1962,5111617873819429409602721307607087),(1975,16644177936),(1978,16644292638),(1980,14362476560),(1984,136349106462736),(1989,7822140148965404983432),(1994,23878388113937700028153887),(1997,14631223386),(2000,16644685902),(2008,136354475171936),(2021,32342344752912628957028366),(2025,32342344752912630030786589),(2030,15704416362),(2034,12215058456),(2038,9298239962829606887517),(2039,264946977058585738679398121486),(2044,9298212957725321977899),(2046,16107069552),(2064,69291121041790809157195973726378098714),(2065,14362574876),(2072,113810125045899),(2081,842273747645841542),(2085,15237573604870793191453),(2100,968387183005393050),(2104,1008919575892967457),(2119,1974318),(2121,37781846714259027175669777),(2122,37782879822005744863281169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc41dc8b1d1495 0x71409f82370612 0x2d0c5408a630382 0x34021805d010e) (w 0xdac37480ab02ca 0x14c02d837f0706 0xac0e48049009a 0x34d446b8003018e)) (q (w 0x12402680530156 0xc06381c90056 0xae847800391ae 0xd9a021c01d00c9) (w 0xe14039804984be 0x369c101830480a7 0x5143d388290d4e 0x242448c8875076e))) (q (q (w 0x16e00183c311ae 0x2b02024c3850091 0x27a4356843301b2 0x2b8402481bd1272) (w 0x10c02d838517fe 0x12600182f90056 0x163c02dc5ef0db9 0x742d8871508ee)) (q (w 0x15e402d405d8006 0x13645508ac10e2a 0x16e28e8003003a 0x1034031c63b136d) (w 0x24c02d89831412 0xc00e89ed0d4e 0x16c15b82c080b7 0x74015800305f2)))) (q (q (q (w 0x1964f4805b8086 0x1a441d8d7b12d1 0x24cc6d380650e26 0x218c1c389e70ef2) (w 0x7402186ad12ba 0x16c0de80490056 0x1fec13e806280d3 0x10cc03490230012)) (q (w 0x24cc032800305f2 0xac02186ad10c6 0x26024805b037a 0x24e4024c7f30579) (w 0x10c02d80650012 0x2122004c2f90006 0x18ec001404380a6 0x22a4353886080b7))) (q (q (w 0x188440140638012 0x29143f785310a5a 0x1961dc82e31516 0x29ac034c52d0ec1) (w 0x2e0201ec3b9007a 0xf41ba837100ca 0x9f45118eed01d2 0xb4431d88ab097e)) (q (w 0xee403188a11c52 0x228c35382bb1166 0x227445288990d66 0xac02188a9003a) (w 0xbe400488d7112e 0x19dc0c4403d8006 0x1b3c36383db06d6 0xeec65183b9040a))))) (q (q (q (q (w 0x47c459871500ba 0xaec39482c10fc2 0x49401e8bff1c16 0xc00e802b0086) (w 0x235c00488971132 0x260048da505f2 0x2201ec0dd01f9 0x119c041404385fa)) (q (w 0x72412c8043091a 0x233a004c0030012 0x1e0c69540438b8a 0xac05289e880bb) (w 0x196093806397be 0x2fac24d805110c5 0x1714350800f1076 0x262c24d895a80a3))) (q (q (w 0x28740288843086a 0x18ec346908f1cf2 0x45168fa10006 0x14600e806313c2) (w 0x1a844df870b1305 0x274c699898a80df 0x3e84028806f1086 0xac00b8a2d003a)) (q (w 0x1464f2800900ca 0x20e28e866b1135 0x3894041809d1edd 0x28744d0827d0096) (w 0xc31d908f1bca 0x744f080011f42 0x28b44fc805113b6 0x2794031800900ca)))) (q (q (q (w 0x38424b84f08107 0x3cc431185ab0a1a 0x1c9c3e08a73031a 0x22344c5845b065e) (w 0x2c2c03789af13a6 0x27e402889db0106 0x740328fa1145a 0x2182028c9e500c6)) (q (w 0x1444f080ef00c6 0x1460318003003a 0x1966d6809b1939 0x20ac21f855b0cb9) (w 0x1be4958935127a 0x20e449874d1e1d 0x267441a90951329 0x3fe40bd408792ae))) (q (q (w 0x26e447898d1356 0x3d52028c1a300a1 0x18c00482bb002e 0x74486890900a2) (w 0x235c01489111226 0x423a050cda70056 0x246c21f817b1d9a 0x21d4014891100b6)) (q (w 0x242400189130142 0x16e46b801d121a 0x18c00e80ef1b4d 0xa6014800300b6) (w 0x16144dd83831415 0x46c4a9405b9352 0x424c41d40a19462 0x2894050805b12d2)))))) (q (q (q (q (q (w 0x186a02dc95d10c2 0x17bc1c186590c62 0x211c50f8ae31416 0x2aac57589a9094e) (w 0x9c41de8064814b 0x20ec05289690ada 0x16c8118aef1c4a 0x267c4ae899304fa)) (q (w 0x6f44b986ad1266 0x235c8478de510c2 0x18c014863b003a 0x144004804d0006) (w 0xaec00b806e80b7 0x2402d804d0c76 0x24b4031800300a2 0x196729801d124e))) (q (q (w 0x2a22052c06d0a91 0x1a140258de50aee 0x18ec2e9801d0576 0xa4001805100c6) (w 0x196032802a8097 0x7415d8de50149 0x2a602880630006 0x13343f780e900d1)) (q (w 0xb441748a230732 0x2cc4ff882f10ae 0x1acc46b895512be 0x2a44fa83b9009a) (w 0x18ec02d802b02b6 0xc03180510012 0x71a034c065003a 0x288c09f8309046e)))) (q (q (q (w 0x20cc21f82d1061e 0x2ae1dc8e25107a 0x9f44c28d331079 0x1a404180ab8156) (w 0x13431d89f50772 0x740ad80a900ca 0x24029801700b6 0xc028802b0052)) (q (w 0xc31d8017010e 0x2a40328051009a 0x2400e802b02b6 0x28441d406980b6) (w 0x9f41dc895d1c4a 0x6f44b989690d5a 0x134001863b00d2 0x56c054806500a2))) (q (q (w 0x16c004801d0056 0x34c136845080cb 0x2bac56681c700ae 0x1bc04e8ddd01d6) (w 0x237c2e9804d124e 0x18ec032805b0096 0x18c31b801d09b6 0xac014800900a6)) (q (w 0x3542034c00300a2 0x259c4aa895f05a2 0x84c1b3406f90f6 0x15c57180d304da) (w 0x2bac566889b038e 0x26c055809d1bba 0x18dc029806900de 0x2c2c2e9804d09b6))))) (q (q (q (q (w 0x12c00e802b11be 0x2431d806500b6 0xc031802900a2 0x25743258932809b) (w 0x25cc4b490230d5a 0x7402681bd03d6 0x19402580030c76 0x24ca026c02b00b6)) (q (w 0x15e004804d00e2 0x15c03888cb12e5 0x379401888611402 0x18ec00d80230392) (w 0xa4015804d053e 0x7400180510012 0x192c442401b80c6 0x1c44ae8983136e))) (q (q (w 0x18ec00e81d500ae 0x12c031802b0052 0x24026829f0036 0x261c880038006) (w 0xa00dc3130005 0xa34001401d879a 0xa614a80028047 0xa015c7250005)) (q (w 0x5dc001403182f2 0x1360b580028097 0xa028c1750005 0xe8c001405782e2) (w 0x18e1cf800280b7 0xa032c1670005 0x5b4001406982be 0x1c61d3800280df)))) (q (q (q (w 0xa041c3ab0005 0xf4c00140878752 0x2761d780028137 0xa050c0090621) (w 0x8400140a9863e 0x2ae19180028043 0xa057c39d0005 0xf3c00140b387a2)) (q (w 0x2de55e8002816b 0xa05ec0091171 0x2e4400140c38eba 0x3363d880028197) (w 0xa067ccbf0005 0x160400140d39016 0x376678800281b3 0xa06fcd3d0005))) (q (q (w 0x52400140e185e6 0x3a640c800281cb 0xa075c00904a1 0x246e240f19bbe) (w 0x3ee697800281f3 0xa07ec85d0005 0x21cc00141019586 0x46643f8002821b)) (q (w 0xa08dc8c50005 0x23d4001411f9d52 0x49e0d48002824b 0xa097c1af0005) (w 0x74c00141378d16 0x5260f18002828b 0xa0a5c2010005 0x84400141519dea))))))) (q (q (q (q (q (q (w 0x566295800282ab 0xa0adc4b70005 0x1954001415d8b2e 0x586778800282bf) (w 0xa0b1c58d0005 0x8bc00141658442 0x5a653f800282cf 0xa0b5c2390005)) (q (w 0x1dc001405580aa 0x5b60c8800280ef 0xa0b8c1bb0005 0x72c00141738f52) (w 0x5de549800282eb 0xa0bcc2450005 0x2425d417b8636 0x6600c80028013))) (q (q (w 0xa0c1c2490005 0x93c00141858f6e 0x6262698002830f 0xa0c6c8bf0005) (w 0x2a6c00141918a26 0x65622280028327 0xa03fc07f0005 0xa5c001419b84ba)) (q (w 0x47608e8002834b 0xa0d3cabb0005 0x29c00141a99c6a 0x6be3448002814f) (w 0xa0ddc4550005 0x122c00141bd84d2 0x73e3b380028397 0xa0e8c6f50005)))) (q (q (q (w 0x9bc00141d384d6 0x77625e800283ab 0xa0f1c2330005 0x120400141e5956a) (w 0x7a6562800283cf 0xa0f5d0430005 0xfc00141ed8412 0x7ce2fe8002807f)) (q (w 0xa07fc0ff0005 0x11c00141f59592 0x8061438002808f 0xa104c82d0005) (w 0x36c001420f90f2 0x846301800281b7 0x48a001c0250005 0x9604d80470b0a))) (q (q (w 0x1a1442380af1bdd 0x48e0068da6808f 0x278210ec0b3041d 0xd1446380a908ca) (w 0x2b4a10fc36103b6 0x840f681d5041a 0x76c10f820d854a 0x1a9c601878a8443)) (q (w 0x88404e81830096 0x3a4c4df422583b6 0x8be04182090762 0xa141b5810b1075) (w 0xc40f5816b0266 0x3f744548885045e 0x89408086a713da 0xa9403b817506c2))))) (q (q (q (q (w 0x76c10f82211772 0x5ae09982848217 0x682085c10b1d6d 0x8ac15c81330326) (w 0x26a40c183e10267 0x2a40728a250232 0xa9411080770216 0x76c1b08345043e)) (q (w 0x42e356825880ef 0x1de847803900ed 0x1b2021c0430f55 0x211c2a480ab0906) (w 0x2ee41b0834517be 0x5f2036c07713ca 0x3aa0bec51d183a 0x1804048814f0542))) (q (q (w 0x20740a98dd5178e 0x1f2439a8adb151e 0x156c2d58e630faa 0x3e6c24c8615087e) (w 0x367c6ca81d71b66 0x1b45dc8db106c2 0x1b66cb812300ee 0x1b2048cab90355)) (q (w 0x6f4665406da11e 0x10c0ea815d01fe 0x4343da8c030c6e 0xd1446380a9014e) (w 0x3ae036807706c2 0x4d4569837f06cd 0x752086c2a50042 0x49a09ac02103da)))) (q (q (q (w 0x5fa00ac0150166 0x4fc62b883b02d6 0x3b3c24c843f0412 0x27b47ee88a91306) (w 0x4d40ba83610d4e 0x27a415288f1002a 0x2a3c331853a802b 0x380c1f287c91bea)) (q (w 0x26fc21f855b1cc6 0x1a9c4f68fdd1306 0x2ee403b8175002a 0x423c03680eb06c2) (w 0x1cca00ac2fd1d6e 0x4fc1d88b0b2042 0x4d40b4811901fe 0x29c06186370996))) (q (q (w 0x1dc1b08345108e 0x5d400c847d0152 0x1b40758015211e 0x5a40c68702824f) (w 0x132c010822b0402 0x264406d86371806 0x3a442380a70186 0x25f41b08345132a)) (q (w 0x2a41528077024e 0x5484781750032 0xfa093c06d01d6 0x2be40538c0302b6) (w 0x540548127001a 0x1dc03680eb054a 0xfe0e880f8802b 0x54036c1e313c1)))))) (q (q (q (q (q (w 0x9601280fa80ef 0x11e8478021008d 0x54075c1e31b4d 0x3ee08681f481f3) (w 0x3ec0e5815503d5 0x27a405340fb830e 0x78c086c361068a 0x5403b80f901f6)) (q (w 0x1de05785c0802b 0x21d449183c707d5 0x332c33840f98066 0x1c2057c0af024f) (w 0x21840204127824e 0x29441d2851c8083 0x4d428084f6826b 0x1b7209aca510a3a))) (q (q (w 0x4d438a85b111ba 0xaf40708920826b 0x423c02385490ac2 0x11e0a683611772) (w 0x3d12070cc8109ed 0x7fc0908d950fca 0x21c0af83b10066 0x16c428e80e10cd6)) (q (w 0x4108807b0b66 0x3a45dc908f1b4e 0x2f7c0ed8047029a 0x11e6d8801513ca) (w 0x1ec21f8c5b1e89 0x369c6ca81d71f36 0x11c6d8813f1b3e 0x423c5dc836103b6)))) (q (q (q (w 0x48c00a89e517be 0xd7c23f404781d6 0x486080809c81d7 0x6e00d80770151) (w 0x47c569812906d1 0x841b080470036 0x5dc3da80ae8037 0xd1402388c70152)) (q (w 0x5a200dc01b06c2 0x6e023801b118e 0x1d62010c20d008d 0x68203bc5d10f46) (w 0x28e422c806101d6 0x40403f82b900ee 0xa94041809d0da6 0x1fc090407782d2))) (q (q (w 0x3ae23f8366815f 0x2bc08fc13513d1 0xa94010816900ee 0x2ee402380150036) (w 0xda200dd08f06c2 0x6c02d80470276 0x300c10a836880b7 0x2a407f89dd037a)) (q (w 0x16c00d8345118e 0x49a03bc361008e 0x1dc46380a90f6a 0x16c1b08345008e) (w 0x113a010c02100b7 0x1de152807f11e2 0x12e02580310f15 0x300c0258bb90269))))) (q (q (q (q (w 0x5403b89e90d4e 0x1de02d801b008e 0x379a057c1330231 0x29c558807b040a) (w 0x2ee41f080af0306 0x211c3da80ff13ba 0xd1403b811901d2 0x16c00a801b06c2)) (q (w 0xb1a03bc021008e 0xc40f58285040a 0xe1400d8021009a 0x40403f80eb06be) (w 0x5402d80a9054a 0x1fc08f8077008e 0x1dc05481011772 0x11c02d82a5002a))) (q (q (w 0x6e0368015a11e 0x78c00d80fb0219 0x2a7200ac047002a 0x264878a710012) (w 0x89a00dc38900e5 0x247a010c7df1e86 0xb3a023c4530052 0xafc6b1405b927e)) (q (w 0xc401480470106 0xe0c2f94031819e 0x30742e68e4f0006 0x540a485c301b2) (w 0x18b4144891e808f 0x393c0f9802301ba 0x2c0bf406d8292 0x540a4804700da)))) (q (q (q (w 0x1e8c363404797be 0x1b614e81e90d32 0x540a480311c9e 0xc4036817e8063) (w 0x545ef80470292 0x5442c89e9118e 0x11e42c80148063 0xbac53d80591991)) (q (w 0x178c36e85b080b3 0x1b63f880f30922 0x2ea00ec01d0dc5 0xf6c379407380c2) (w 0x3b3c05986310132 0x1ca03bc38306fe 0x1c06b855111fe 0x13640128aeb040e))) (q (q (w 0x524029851d10fa 0x1dc1b3821313d2 0x1a9c17082e91076 0x1e00a8bdf0062) (w 0x209402581a903e5 0x1dc003851d10fa 0x1a9c17082e91076 0x2f7c01889e90292)) (q (w 0x281419b4007802a 0x3b3c09f87790412 0xe0c1bf854707da 0x62c0da404b86d6) (w 0x4b444286ff0b52 0x2c4453d80250eaa 0x8f443e8ee5059a 0x218c02583670a3a)))))))) (q (q (q (q (q (q (q (w 0x1c09587d500a6 0x27a435381491326 0x545ef80310126 0x23c4009400793da) (w 0x1a9c0a4878b17fe 0x2f7c003807f03e6 0x6fa003c0150062 0xf417182e5020e)) (q (w 0xfb40a083ea8027 0x1de43e48012804b 0x91c13f82ce8027 0x1ce08a874907e2) (w 0x348439f824700b5 0xdc4683405b85ca 0xf43ea89fb00b6 0x38c08a82e500e6))) (q (q (w 0x4c4f381b517b6 0x16e0098a050126 0xf408187790049 0x218c02d812b0faa) (w 0x267c4df899300a6 0x27a47ee86a711a6 0x27b431d83510126 0x27a40c782dc804b)) (q (w 0x2f7c00a8007004a 0x10fc3a740078062 0x1c46340258126 0xc632080079c16) (w 0x81c04d80650121 0x3cc4d3405b88e6 0x82032c5c70b92 0xcd408a81130dee)))) (q (q (q (w 0x332453d8a6104aa 0xd9c431823d0286 0x267c359804b0262 0x5243c5804511a6) (w 0xbac09587ff004e 0x14b400240219372 0x109c286849f10c6 0x1b407989930262)) (q (w 0x26fc30a80590fe2 0x4ac3ea87ff0042 0x260c46986b306a2 0x9c0a4878b0076) (w 0x16a002c9b905d6 0x1d4255810f09de 0x7416c813107fe 0x545ef8149058a))) (q (q (w 0x76003803b168e 0x156c653867709ed 0x204c583806d1326 0x26fc30a877b0efa) (w 0x8c40a140219372 0x289c1b58367104e 0x20ec00e89b90042 0x3f740028081010a)) (q (w 0xec5a389830062 0x1a9c00a81490f16 0x27a40038bdf004e 0x382c46380070c7a) (w 0x7d40be400585fa 0x27a40a48ddd038e 0x1e002801517be 0x5cc0148d4b042d))))) (q (q (q (q (w 0x4c40e381c10416 0x5442c80050486 0x2b341058d4c803b 0x4c400e805700d2) (w 0x1c5ef824313d2 0x20c2003c005002a 0x30431a401d8ada 0x264c24c8149038e)) (q (w 0x1a9c4f689e91ffa 0x865ef8005002a 0x3ff44c9856b02e1 0x2c2c35389ed13d2) (w 0x2f7c010805100d2 0x1e0028015000e 0x5481881491599 0x1c5ef80270043))) (q (q (w 0x1aa45364029800a 0x15c0378acc8063 0x1c5ef80270052 0x1e46382fd000a) (w 0x237432c40298c76 0x2b413086e114a2 0x27a41a881c718be 0x5e40a581cf0006)) (q (w 0x71a001c005002a 0x2e005845903a6 0x5e45ef80070006 0xe00280150052) (w 0x17e4095881b0db1 0x271432e82e91c4a 0x1a7c4f88f8113a6 0x67c10580531f62)))) (q (q (q (w 0x73c0b683b10aaa 0x704051808100c2 0x5e41a881c70742 0x116409b81c6808b) (w 0xc0058179008a 0x1c002801502f2 0x27a2001c02917be 0x2e0e3802d0a3e)) (q (w 0xc00a814902fd 0x1400589e917be 0xc31e80068007 0x18c437980988007) (w 0x236428e402d83e6 0x147c017836900c6 0x1bc1a880570742 0xb417f820a808b))) (q (q (w 0x5402281f300a6 0x105c0b88069000e 0xda40318d4b038a 0x15c1d0851f005e) (w 0x1e002806f06a2 0x260c442846f137d 0x2c2c35389ed1fba 0x4fc0b8836b000e)) (q (w 0x14001805100d2 0x1e4f4802917be 0x15c5ef8af71599 0x1c002800300de) (w 0xc2016c7090053 0x1c014802d1082 0x14001805700de 0x2e40e3400385fa)))))) (q (q (q (q (q (w 0x1d6471c85b0800f 0x7ec00340298dba 0x5fa003c011016e 0x1c5668061056a) (w 0x33140144011838e 0xa40c790688053 0x231c0e38ddd0a3e 0x2f7c4f480070022)) (q (w 0x1e00a80050006 0x1c5ef80210009 0x1c2003c0050016 0x8ac10b822d07c2) (w 0x1bc03480570432 0x13ec6438005000e 0x2e002800303f6 0x15c0ac81df1099))) (q (q (w 0x14744f4401180de 0x1bc001863b14ea 0x2c002800700a2 0x1fc0f98acc8043) (w 0x1c03780570006 0x1d3a001cbdf000a 0x26fc21f80890ac6 0x3f744c188851076)) (q (w 0xc35389e913da 0x1c02880690016 0x231c00a8021000a 0x2f7c0138acc8007) (w 0x1c001806f00ae 0x369a001c8c7000a 0x512002c0030576 0xc00a81bb03e6)))) (q (q (q (w 0x2794002c005000f 0x69418381968017 0x86001848d0e1e 0x9e45186a3086d) (w 0x151c139813f02d1 0x6401380930cae 0x9e00a82eb0006 0x9c014c36b01a5)) (q (w 0x9e3f589df0006 0xc0da813f0311 0xc00c80150126 0xbe4f38f75005b) (w 0x8400a8a270ef2 0x18ec01382110052 0x2784002800b0006 0xdb44864005800a))) (q (q (w 0x2f6c6ca400b90ae 0x86513877913ce 0x365c7f281030079 0x1de41758d951b66) (w 0x36c4513877f14e6 0x2814583813d00ca 0x1451387790efa 0xc10887eb002a)) (q (w 0x2464725848e804f 0xbac0498f951b2e 0x2c00a80030422 0x21241b688968017) (w 0x1fac013800b0063 0x21d2005cda70c76 0x9e4918033175e 0x54010863b1b3d))))) (q (q (q (q (w 0x21d482587788043 0xcc0138f9b0996 0x8433e80410a3a 0x140018db31b4e) (w 0xc0a010cdb10016 0x19dc28e88750996 0xdb43658f9b0066 0x36cc6d38fe510c2)) (q (w 0xdbc001836b000a 0x84018800b0042 0xc069400b8246 0x9e11e80cc8043) (w 0xec408c8273059e 0x1de4010836b07d2 0xb439889e70ea6 0x5400180190126))) (q (q (w 0x10dc31d88ac8063 0x5400180190a52 0x3cb4430888a807b 0xf444f863b0422) (w 0x21240018019002a 0x1fac01880291146 0xc6002800b0006 0x2c3c78f8713107d)) (q (w 0x1de4010836b144e 0xf600a802d13ce 0x3d4411886100f5 0x1de45028f751b4a) (w 0x22a400a8019144e 0xa4001863b115a 0xc431d8005007a 0x1232002c0030016)))) (q (q (q (w 0xc400281c9018a 0xc15d40058006 0x92018c9e50017 0x365c4308f9b0ab6) (w 0xc00a81d71b66 0x369c00280311b2a 0x8443fc8c00804b 0xf600180151976)) (q (w 0x1b92012c0251b61 0x18bc7738f450e26 0x5433e836d0d5e 0x24447a888748083) (w 0x246c49188610066 0xc00a80930082 0x1403580311b2a 0x36c40918da7004a))) (q (q (w 0xc61a280e4804b 0x8f408d40418006 0xbac51382cd06d6 0xfa2022c003002a) (w 0x6a40cd83b10052 0x379406184651242 0x5408282110322 0x2782025c0030152)) (q (w 0x1de4022804b0062 0x24c39889e70ea6 0x6400a8005005a 0xc63f58003004a) (w 0x3694018800b1ee9 0x65428f400b8062 0x4640ae82170063 0x841b583e90762))))))) (q (q (q (q (q (q (w 0x279c3bc80030322 0x20dc0104053805a 0x1fac0294059868a 0x1340c44053804a) (w 0x265c2d3808d1fda 0x1f2400580db102a 0x279c3bc804500a6 0x24c01687310ea6)) (q (w 0x943f580030032 0x1340bb405b802a 0x2ebc1f490230762 0x379401080a706d6) (w 0xc00580db00b6 0x1fac01689e70ef2 0xf2026c053004a 0xa600180190052))) (q (q (w 0x27ec0098ce301a5 0x12fc29d87c3151e 0x119426588a11116 0x2a400a8de50186) (w 0xa445288910032 0x212400180db1146 0x1fac005804d1b4a 0xb02005c025000a)) (q (w 0x30c23287b51242 0xc05481911bca 0x1d4c3bc80448027 0xb4049873113ce) (w 0xa60018019002a 0x9400a801310b1 0x62201ec00b000a 0x151441c40458006)))) (q (q (q (w 0x11c6f280c3014e 0x1401e80450016 0xf44f08003004a 0x2e0018048800b) (w 0x9600180510311 0x21c04e80811af1 0x19b401ec015038e 0x844175800d0a3a)) (q (w 0x1160018005002a 0x9043ea809f10e9 0x365c7f28db31c06 0x5402280691616) (w 0x218415d8211001a 0x369c6ca8003000a 0x67c0e1404593ca 0x19c03083ef01e2))) (q (q (w 0x1ce412b82a7173a 0x11a024c05109c2 0xabc3724045808a 0x2a3c650866e808f) (w 0xfa453587790cee 0x10fc2ad865d008e 0x36cc7cd86af06da 0xc00a81d71fca)) (q (w 0x328428e404d801a 0x345d78779151e 0x1743f740538ab6 0x1b2c027867708ba) (w 0x13e006852d0a62 0x13c69d8199196d 0xf1c029836b06e2 0x1974414801710ea))))) (q (q (q (q (w 0x248c488843f0ab6 0x22dc48a891b10a2 0x346f28015009a 0x18ec15d84db0092) (w 0x369c6cb8d950006 0x5e4f28045000a 0x9cc51f86470595 0x154309846b0c22)) (q (w 0x2c1c33686690c9e 0x1df4070851d140a 0xbac2d884710ef2 0x84403d8001116a) (w 0x5400b863b00d6 0x369c0ed8003000a 0x11c415540458246 0x5403d80011052))) (q (q (w 0x246448e890d0006 0x11448e82eb1b4e 0x5c00a863b03b6 0x11600a885913ca) (w 0x1146d3800301dd 0x1200bc1db002e 0x28fa022c017004a 0x1de41078a0504e6)) (q (w 0x334513823d049a 0x286c01a8211159a 0x6ec0548055002a 0x36dc37540498006) (w 0x6141a683410c16 0x524126838f041e 0x27e404a80cd06c6 0x6ec0038049014e)))) (q (q (q (w 0x5c0548005002a 0x1f5a003c0450006 0x3341b1834504c6 0x13600180170152) (w 0x1c7454c4007800e 0x3cb4027c88112fa 0xdac1f68b0b0ef6 0xd8c175813f00d2)) (q (w 0x2a400a82110312 0x14e00180db0032 0x29cc0f08e03009d 0x2c2c78f877b0efe) (w 0xd8c09f806906d6 0x6405480150312 0x1c029800301b6 0x1e0028017008a))) (q (q (w 0x1c22f8069141d 0x940534007800a 0x18ec026404f868a 0x1bc0188214809b) (w 0x540d78165019a 0x29a029c0030152 0x18ec02980451bca 0xc00b8007000a)) (q (w 0x464126821c800f 0x2b34053860f019a 0x2a402a8049004a 0x1442c80030322) (w 0x2b32022c015002e 0xc00a80350062 0xb340448f788063 0x7ec3bc8b43140a)))))) (q (q (q (q (q (w 0x8f41b581c51e3e 0x3340f38363046e 0x6405480550062 0x13a018c003002a) (w 0xc022803100a6 0xc60038017000a 0x29c02886e902bd 0x4c0268de502f6)) (q (w 0xc00b80a9000a 0x64c0e24007800e 0x940f880a70436 0xc054801500aa) (w 0x70c15981b8804b 0xc00a816902ee 0x1a45e28010806b 0x7240068025006a))) (q (q (w 0x1400b80070062 0xd22003c641000b 0x11f400c89e50006 0x1431e8003000a) (w 0x1423e80191b4e 0xc43040118006 0x11f400c81da802f 0x762012c003000a)) (q (w 0x279c5fa87d515e6 0xbac0db8a65017e 0xd7411180a08063 0x1f7c2138ee10bda) (w 0x2d2c079814f0ebe 0x1d9458381b30f7e 0x234c3bc877d13ce 0x45c357836d116a)))) (q (q (q (w 0x185400a82eb0006 0xf0429c8c78806b 0x17542f48227176a 0x1efc16480f304ee) (w 0x281440e8b070366 0x18543bc877d13ce 0x23c2f380e6808b 0x89c2ad8031061a)) (q (w 0xdd41b883c51226 0x1141f683eb01f2 0x185400a82eb0006 0x3c8a018c915116e) (w 0x6c41e084a50aca 0x24fc3d2878f010a 0x17a41f882a31622 0x9fc2f385d50bb2))) (q (q (w 0x2c1c1648b4b01e6 0x2814547881d1026 0xfb43bc877b0efa 0x44c08a861505d6) (w 0x17fc2ea80f2808b 0x1d445028b3d0fea 0xdd41b8893f0592 0xc408a8113008a)) (q (w 0xd445b89151232 0x36cc7f28f9b0c2a 0x1423e801903ae 0x1c6d880150006) (w 0x11f400c8da70422 0x1acc0088003000a 0x2794002863d004a 0xc002847d0032))))) (q (q (q (q (w 0x2c40a540118d86 0xc600a80510076 0x4bc01883490149 0x18f41a280150d0a) (w 0x2c40b340318006 0xc00a80510076 0x156c0238c78806b 0xc46d98d970fa2)) (q (w 0x947cd800703ae 0x11f400c8d9f05d6 0xc00280110c7a 0x155463c403b802a) (w 0xec06485b10dca 0x1df458387f10922 0x36cc00a86af116a 0x18f46cf8fe50062))) (q (q (w 0x6400381d70022 0xee001800508fa 0x156c0ee8b9918f1 0xc46d98d97122e) (w 0x947cd800703ae 0x11f400c8d9f05d6 0xc00280110c7a 0x17a012c03b002a)) (q (w 0x16c443a877b0aaa 0x94019818101f2 0x75c3e582eb0076 0xc46d38db31b3e) (w 0x5400383450c7a 0xc002847d0032 0x11f400c89e50022 0x640918003000a)))) (q (q (q (w 0x16001800508fa 0x156c0d980ed1999 0x61431688d0800f 0xc00f838b1106) (w 0x4600183df000a 0xc00280a91561 0xfa2012c1db003f 0x4941d8802f0ef2)) (q (w 0x2fac1b5837d001e 0x69c0c8804301a6 0x14001802503b6 0x544988d94801f) (w 0x8a2012c0030422 0x243461f89191c96 0xc1088d97004a 0x3c0048db1002a))) (q (q (w 0x2bd2007c6410022 0x2792017ca6106aa 0xa44069400f801e 0x34a018c0050006) (w 0x399417585e50272 0xa445188a91162 0x11f40dd801f0062 0x54001800f0032)) (q (w 0x183c08e819c8063 0xdf407e8e7f0c0a 0x1de4010836b0702 0x7c002802d13ce) (w 0x8600f8f750006 0x3e31d800f0062 0x2431d86410049 0x100a012c1db0022))))))))) (q (q (q (q (q (q (w 0x80c6f385b70986 0x51c1e387a71052 0x2444491803310ea 0x540ed8011004a) (w 0x279400780050006 0xc60018636804b 0xb32012c0251b61 0xb43988753004e)) (q (w 0x2d0c00180191b22 0x1a1436d4027802a 0x325a01dc0050006 0xec45885e51436) (w 0x22a44568823093a 0x142d78b43004e 0x64007863b0152 0x8400a8003004a))) (q (q (w 0x86091800f804a 0x3341b189cf05ad 0xc05480ff0046 0x3c2468021000a) (w 0x17bc546400f8006 0x8600185490fa6 0x26b2011c00305cd 0x344158803700f2)) (q (w 0x20409f81ad01aa 0xbac018802f000e 0x7f400a80030422 0x31aa003c07d000a) (w 0x2c4451384cb0362 0x1c1ad83570a3a 0x31e40b78a210762 0x156c6ca899f110a)))) (q (q (q (w 0x194c3578615003a 0x365c7cd89171b66 0x8443e582eb03ae 0xd1401180150006) (w 0xd1401180090d66 0x220a003c00f03b6 0x7600180e90222 0x221431e8fd31b29)) (q (w 0x25e47a24025802a 0x365404985351fde 0x1400180150002 0x605a8f9b0ab6) (w 0x2013c629005d 0x1abc76780250c7a 0x75c6cb8f9b1b66 0xc07480050036))) (q (q (w 0x3c1a28007003a 0x1c00e800903b6 0x1e0ed800f068a 0x89c502808f19cd) (w 0xf142f385e901ce 0x185463c830d0782 0x8c17589230ab6 0x22dc3598003123a)) (q (w 0x246400a8911122a 0x2ac59680a4803b 0x21d2012c003108e 0x30fc48680011f96) (w 0x18f46d38911002a 0x94491801b1a5a 0x246c1a280e9003a 0x140ed80071226))))) (q (q (q (q (w 0x27946d88003001e 0xa402589e08003 0x279c3bc847d0082 0x40018019005a) (w 0x7c0004007801e 0xc05480588037 0x400780070036 0x1c00f8f74800f)) (q (w 0xaf2000c0390002 0x15e401140078006 0xd144f2800b000e 0x22003c001001e) (w 0x1c0018203060a 0x142c38001000a 0x279c0e640098002 0xcc07c88750ef2))) (q (q (w 0x3e6c04282e9004e 0x400481db1e8a 0x48c6d88015000e 0x7c0148a2e800f) (w 0xa41084009800e 0x2600180070012 0x11f4004801313c1 0x1c00f80030032)) (q (w 0x1c00f81a30002 0x6003801f1eea 0x1ac406f80970385 0x1e00280b71b5e) (w 0x26015821b1361 0x36bc0b084af0f21 0xd4011400f81ee 0x54008834510b2)))) (q (q (q (w 0x12646cc40138002 0x1e2c46180bd0102 0x7dc00a84af0386 0x243c00281511b5e) (w 0x15c02880088033 0x6446740098006 0xac01e4019895e 0x4c4f2401b8006)) (q (w 0x3e00780048027 0x136c28f88011f15 0x36bc0fb800302c6 0x6a00ec00502a2) (w 0x36bc00e8009095e 0xbac320800502a2 0x2600a8001001e 0x27ec78f836b0d9d))) (q (q (w 0x16ac34d87d50bc6 0x140008163002a 0x58c4308b0b1b2e 0x2d0c0018001000a) (w 0x369c00a80130012 0x243a00dc009115e 0x22bc00d82110c12 0x540048b430006)) (q (w 0x243a004c9e50c82 0x140fb801d000e 0x40028773000f 0x369c00b89168037) (w 0x6c5a180090026 0x36bc00c4009802a 0x3c175803f000a 0x22c00680151b5e)))))) (q (q (q (q (w 0x1400481c9016e 0x1a4084400d8002 0x55c83888af1b32 0x22c00681ef1686) (w 0x240e48259018e 0x292004c001002a 0x2006c0030042 0x1e004863d000e)) (q (w 0x32007c63b0011 0x5415d8685025e 0xd646ca400d8006 0x365c7a281d71f36) (w 0x140b188611616 0x340018015000e 0x4004800f068a 0x2431e89e51b4e))) (q (q (w 0x2408581ee8013 0x4442c4007800e 0xab2004c0150016 0x7e45528a3b0006) (w 0x1c002867f0012 0xb4c6d340098002 0x7e40018ed70b6e 0x2e0008007000a)) (q (w 0x274038806907c1 0xac10b822b045a 0x240058b3903ca 0x1c0fc80cb0006) (w 0x2782003c0050002 0x1bc56681950a3e 0x2a40c48ab100ae 0x140018001000e)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h32 h59 h75 h95 h96 h97 h108 h111 h115 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,Z818,(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z300,Z3952,Z300,Z300⟩,Z1044,Z1971,Z2989⟩,⟨⟨Z462,Z4030,Z462,Z462⟩,Z1227,(R u98 Z2151 98),Z3339⟩,⟨⟨Z668,Z4126,Z668,Z668⟩,Z1428,Z2363,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z890 18),(R u34 Z1802 34),Z2773⟩,⟨⟨Z333,Z3971,Z333,Z333⟩,(R u18 Z1081 18),Z2028,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,Z1277,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3446⟩,⟨⟨Z715,(R Z4142 u115 115),Z715,Z715⟩,Z1481,Z2435,Z3688⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3915,(R Z190 u66 66),(R Z190 u66 66)⟩,Z935,Z1867,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z369,Z3993,Z369,Z369⟩,(R u82 Z1121 82),Z2056,Z3091⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3496⟩,⟨⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z4158,(R (R (R Z773 u75 75) u95 95) u111 111),(R (R (R Z773 u75 75) u95 95) u111 111)⟩,(R u32 Z1513 32),(R (R Z2537 u97 97) u115 115),Z3739⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3933,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z997 82),(R u34 Z1910 34),Z2922⟩,⟨⟨(R u1 Z415 1),Z4012,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1182,Z2102,Z3223⟩,⟨⟨Z648,Z4110,Z648,Z648⟩,(R (R Z1389 u95 95) u123 123),Z2337,Z3561⟩,⟨Z790,(R Z1552 u96 96),(R Z2617 u55 55),Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3860,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z828 u96 96),Z1751,(R u119 Z2730 119)⟩,⟨⟨Z310,Z3957,Z310,Z310⟩,Z1052,(R (R Z1984 u47 47) u55 55),Z2995⟩,⟨⟨Z489,Z4034,Z489,Z489⟩,Z1235,(R Z2166 u108 108),Z3380⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,Z1440,Z2368,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z901 82),(R u34 Z1813 34),Z2781⟩,⟨⟨Z340,(R Z3975 u115 115),Z340,Z340⟩,(R u18 Z1088 18),Z2039,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z569,Z4054,Z569,Z569⟩,Z1286,Z2230,Z3458⟩,⟨⟨Z721,Z4146,Z721,Z721⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3703⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3919,(R u1 Z205 1),(R u1 Z205 1)⟩,Z948,Z1880,Z2859⟩,⟨⟨Z386,Z3997,Z386,Z386⟩,(R (R Z1151 u31 31) u55 55),Z2060,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z625,Z4093,Z625,Z625⟩,(R u82 Z1325 82),Z2320,Z3506⟩,⟨⟨Z777,Z4162,Z777,Z777⟩,Z1525,(R u34 (R u18 Z2560 18) 34),Z3758⟩⟩,⟨⟨⟨Z244,Z3937,Z244,Z244⟩,(R u82 Z1007 82),(R u34 Z1922 34),Z2946⟩,⟨⟨(R u1 Z423 1),Z4016,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1190 32),(R Z2111 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z653,Z4114,Z653,Z653⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2343,Z3589⟩,⟨(R u32 Z794 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2654,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z838 1) 18),Z1765,(R Z2751 u125 125)⟩,⟨⟨Z318,Z3961,Z318,Z318⟩,Z1064,Z2011,Z3004⟩,⟨⟨(R Z510 u66 66),Z4040,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1260,(R u59 Z2180 59),Z3399⟩,⟨⟨Z697,Z4134,Z697,Z697⟩,Z1447,Z2374,Z3642⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3907,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u82 Z907 82),(R u98 Z1829 98),Z2794⟩,⟨⟨Z344,Z3979,Z344,Z344⟩,(R u82 Z1103 82),Z2045,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z591,Z4058,Z591,Z591⟩,(R u18 Z1296 18),Z2241,Z3464⟩,⟨⟨Z735,Z4150,Z735,Z735⟩,Z1500,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3719⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3923,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z965 u115 115),Z1893,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z401,Z4003,Z401,Z401⟩,(R u119 Z1159 119),Z2076,Z3177⟩,⟨⟨Z632,Z4101,Z632,Z632⟩,Z1341,(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨⟨Z781,Z4166,Z781,Z781⟩,Z1535,(R u98 (R u82 Z2586 82) 98),Z3762⟩⟩,⟨⟨⟨Z275,Z3942,Z275,Z275⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1197 32),(R u34 Z2119 34),Z3319⟩,⟨⟨Z658,(R Z4118 u115 115),Z658,Z658⟩,(R u32 Z1406 32),Z2351,Z3596⟩,⟨Z804,(R u34 (R u1 Z1666 1) 34),Z2691,Z3817⟩⟩⟩,⟨⟨⟨⟨Z88,Z3878,Z88,Z88⟩,(R u82 (R u65 Z864 65) 82),Z1790,Z2761⟩,⟨⟨Z329,Z3965,Z329,Z329⟩,Z1074,Z2019,Z3015⟩,⟨⟨Z519,(R Z4044 u115 115),Z519,Z519⟩,Z1267,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3424⟩,⟨⟨Z704,Z4138,Z704,Z704⟩,(R (R Z1471 u31 31) u61 61),Z2378,Z3680⟩⟩,⟨⟨⟨Z174,Z3911,Z174,Z174⟩,(R u82 Z914 82),(R Z1850 u108 108),Z2805⟩,⟨⟨Z349,Z3984,Z349,Z349⟩,(R u82 Z1113 82),Z2052,(R u59 Z3075 59)⟩,⟨⟨(R (R Z615 u75 75) u108 108),Z4062,(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,(R u18 Z1303 18),Z2285,Z3489⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4154 u115 115),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u32 Z1504 32),(R (R Z2487 u108 108) u128 128),Z3729⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3929,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z972 18),(R Z1901 u97 97),(R Z2911 u128 128)⟩,⟨⟨Z405,Z4008,Z405,Z405⟩,(R u119 Z1168 119),Z2091,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z643,Z4106,Z643,Z643⟩,(R u59 Z1356 59),Z2331,Z3553⟩,⟨(R u32 Z785 32),(R Z1547 u96 96),(R u59 Z2603 59),Z3784⟩⟩,⟨⟨⟨Z282,Z3947,Z282,Z282⟩,Z1032,(R u98 Z1949 98),Z2966⟩,⟨⟨(R u65 Z450 65),Z4026,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1211,(R u34 Z2132 34),Z3327⟩,⟨⟨Z664,Z4122,Z664,Z664⟩,(R u32 Z1413 32),Z2358,Z3614⟩,⟨Z810,(R u98 Z1735 98),Z2710,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3848,(R u1 Z10 1),(R u1 Z10 1)⟩,Z821,(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z307,Z3954,Z307,Z307⟩,Z1046,(R (R Z1979 u47 47) u55 55),Z2990⟩,⟨⟨Z471,Z4031,Z471,Z471⟩,(R Z1230 u96 96),(R u98 Z2152 98),Z3341⟩,⟨⟨Z669,(R Z4127 u115 115),Z669,Z669⟩,Z1429,Z2364,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3897,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z891 18),(R u34 Z1803 34),Z2776⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,(R u18 Z1082 18),Z2031,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z536,Z4049,Z536,Z536⟩,Z1280,Z2224,Z3451⟩,⟨⟨Z718,Z4143,Z718,Z718⟩,Z1490,Z2446,Z3690⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3916,(R Z191 u66 66),(R Z191 u66 66)⟩,Z936,Z1874,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z377,Z3994,Z377,Z377⟩,Z1126,Z2057,(R Z3097 u64 64)⟩,⟨⟨Z620,Z4083,Z620,Z620⟩,(R u82 Z1319 82),Z2307,Z3498⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4159,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R u32 Z1514 32),(R (R Z2538 u97 97) u115 115),Z3741⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3934 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z998 82),(R u34 Z1916 34),(R u59 Z2926 59)⟩,⟨⟨(R u1 Z417 1),Z4013,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1184 32),Z2103,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2339,Z3568⟩,⟨(R u32 Z791 32),(R u32 Z1617 32),Z2647,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z829 u96 96),Z1752,Z2733⟩,⟨⟨Z314,Z3958,Z314,Z314⟩,Z1057,(R u119 Z1996 119),Z2997⟩,⟨⟨Z497,Z4036,Z497,Z497⟩,Z1242,Z2170,Z3382⟩,⟨⟨Z681,Z4131,Z681,Z681⟩,(R Z1441 u96 96),Z2369,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z902 82),Z1824,Z2787⟩,⟨⟨Z341,Z3976,Z341,Z341⟩,(R u18 Z1089 18),Z2041,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,Z1288,Z2232,Z3460⟩,⟨⟨Z722,Z4147,Z722,Z722⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3704⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3920,(R u1 Z206 1),(R u1 Z206 1)⟩,Z949,Z1886,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z391,Z3998,Z391,Z391⟩,(R (R Z1153 u31 31) u55 55),Z2064,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z628,Z4095,Z628,Z628⟩,(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),Z3521⟩,⟨⟨Z778,Z4163,Z778,Z778⟩,Z1532,(R u34 (R u18 Z2561 18) 34),Z3759⟩⟩,⟨⟨⟨Z262,Z3938,Z262,Z262⟩,(R u82 Z1008 82),(R u98 Z1932 98),Z2948⟩,⟨⟨(R u1 Z424 1),Z4017,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1191 32),(R Z2112 u97 97),(R Z3229 u128 128)⟩,⟨⟨Z654,Z4115,Z654,Z654⟩,Z1394,Z2344,Z3591⟩,⟨Z795,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2664,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z840 1) 18),Z1770,Z2753⟩,⟨⟨Z320,Z3962,Z320,Z320⟩,Z1065,Z2013,Z3007⟩,⟨⟨Z513,Z4041,Z513,Z513⟩,Z1262,(R u59 Z2186 59),Z3405⟩,⟨⟨Z698,(R Z4135 u115 115),Z698,Z698⟩,Z1455,Z2375,Z3653⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u82 Z909 82),(R u98 Z1837 98),Z2795⟩,⟨⟨Z345,Z3980,Z345,Z345⟩,(R u82 Z1107 82),Z2046,Z3071⟩,⟨⟨(R Z612 u75 75),(R Z4059 u115 115),(R Z612 u75 75),(R Z612 u75 75)⟩,(R u18 Z1297 18),Z2242,Z3465⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4151,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u32 Z1501 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3724⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3924,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z966 u115 115),Z1898,(R u119 Z2886 119)⟩,⟨⟨Z402,(R Z4005 u115 115),Z402,Z402⟩,(R u119 Z1162 119),Z2077,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,(R u59 Z1345 59),(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨⟨Z782,Z4167,Z782,Z782⟩,Z1536,(R u98 (R u82 Z2587 82) 98),Z3763⟩⟩,⟨⟨⟨Z276,Z3943,Z276,Z276⟩,Z1023,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4023,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1199 32),(R u34 Z2125 34),Z3321⟩,⟨⟨Z659,Z4119,Z659,Z659⟩,(R u32 Z1407 32),Z2354,Z3602⟩,⟨Z805,(R u34 (R u1 Z1668 1) 34),Z2693,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z866 65) 82),(R (R Z1795 u97 97) u115 115),Z2762⟩,⟨⟨Z330,Z3967,Z330,Z330⟩,Z1075,Z2020,Z3016⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1268,(R (R (R Z2218 u75 75) u108 108) u111 111),Z3427⟩,⟨⟨Z707,Z4139,Z707,Z707⟩,(R (R Z1473 u31 31) u61 61),Z2379,Z3682⟩⟩,⟨⟨⟨Z176,(R Z3912 u115 115),Z176,Z176⟩,(R u82 (R Z916 u66 66) 82),Z1852,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z352,Z3985,Z352,Z352⟩,(R u82 Z1115 82),Z2053,(R u59 Z3079 59)⟩,⟨⟨(R (R Z616 u75 75) u108 108),Z4063,(R (R Z616 u75 75) u108 108),(R (R Z616 u75 75) u108 108)⟩,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3491⟩,⟨⟨Z752,(R Z4155 u115 115),Z752,Z752⟩,Z1506,Z2488,Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3930,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z974 18),(R Z1903 u97 97),Z2912⟩,⟨⟨Z406,Z4009,Z406,Z406⟩,(R u119 Z1171 119),Z2093,Z3220⟩,⟨⟨Z645,Z4107,Z645,Z645⟩,(R u59 Z1361 59),Z2332,Z3555⟩,⟨Z786,(R Z1548 u96 96),(R u59 Z2608 59),Z3793⟩⟩,⟨⟨⟨Z287,Z3949,Z287,Z287⟩,Z1037,Z1955,Z2972⟩,⟨⟨(R u65 Z452 65),Z4027,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1212,(R u34 Z2134 34),Z3328⟩,⟨⟨Z665,Z4123,Z665,Z665⟩,Z1418,Z2359,Z3615⟩,⟨Z812,(R u98 Z1736 98),Z2719,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3849,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z824 u96 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2727 119)⟩,⟨⟨Z308,(R Z3955 u115 115),Z308,Z308⟩,Z1048,(R (R Z1982 u47 47) u55 55),Z2992⟩,⟨⟨(R Z483 u2 2),Z4032,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1232 u96 96),(R u98 Z2160 98),Z3351⟩,⟨⟨Z670,Z4128,Z670,Z670⟩,Z1430,Z2365,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3899,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z894 18),(R u34 Z1810 34),Z2778⟩,⟨⟨Z335,Z3973,Z335,Z335⟩,(R u18 Z1083 18),Z2033,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,Z1282,Z2228,Z3452⟩,⟨⟨Z719,Z4144,Z719,Z719⟩,(R Z1494 u95 95),Z2453,Z3696⟩⟩,⟨⟨⟨Z194,Z3917,Z194,Z194⟩,Z938,Z1875,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z378,Z3995,Z378,Z378⟩,Z1129,Z2058,Z3112⟩,⟨⟨Z621,Z4085,Z621,Z621⟩,(R u82 Z1322 82),Z2309,Z3500⟩,⟨⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z4160,(R (R (R Z775 u75 75) u95 95) u111 111),(R (R (R Z775 u75 75) u95 95) u111 111)⟩,(R u32 Z1515 32),(R u34 (R u18 Z2551 18) 34),Z3745⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3935,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z999 82),(R u34 Z1917 34),(R u59 Z2927 59)⟩,⟨⟨(R u1 Z420 1),Z4014,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1187 32),Z2106,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,(R (R Z1391 u75 75) u123 123),Z2341,Z3572⟩,⟨Z792,(R u32 Z1620 32),Z2652,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z833 1) 18),Z1763,Z2736⟩,⟨⟨Z315,Z3959,Z315,Z315⟩,Z1058,(R u119 Z2003 119),Z2998⟩,⟨⟨Z498,Z4038,Z498,Z498⟩,Z1254,(R u59 Z2173 59),Z3395⟩,⟨⟨Z694,Z4132,Z694,Z694⟩,(R Z1442 u96 96),Z2370,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3904,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z903 82),(R u98 Z1826 98),Z2788⟩,⟨⟨Z342,Z3977,Z342,Z342⟩,(R u18 Z1094 18),Z2042,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z575,Z4056,Z575,Z575⟩,(R u18 Z1290 18),Z2236,Z3462⟩,⟨⟨Z723,Z4148,Z723,Z723⟩,(R Z1498 u125 125),(R (R Z2460 u47 47) u64 64),Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3921,(R u1 Z207 1),(R u1 Z207 1)⟩,Z951,Z1887,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z398,Z3999,Z398,Z398⟩,(R (R Z1154 u31 31) u55 55),Z2070,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z630,Z4097,Z630,Z630⟩,(R u82 Z1329 82),(R Z2324 u111 111),Z3524⟩,⟨⟨Z779,Z4164,Z779,Z779⟩,Z1533,(R u98 (R u82 Z2577 82) 98),Z3760⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3939,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1010 82),(R u98 Z1936 98),Z2958⟩,⟨⟨(R u1 Z426 1),Z4018,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1192,(R Z2114 u97 97),Z3317⟩,⟨⟨Z656,Z4116,Z656,Z656⟩,(R u32 Z1400 32),Z2345,Z3594⟩,⟨(R u32 Z796 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2671,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z859 65) 82),Z1777,Z2755⟩,⟨⟨Z323,Z3963,Z323,Z323⟩,Z1069,Z2014,Z3010⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,Z1264,(R u59 Z2190 59),Z3417⟩,⟨⟨Z701,Z4136,Z701,Z701⟩,(R (R Z1469 u31 31) u61 61),Z2376,Z3661⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3909,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z910 82),(R u98 Z1838 98),Z2799⟩,⟨⟨Z346,Z3982,Z346,Z346⟩,(R u82 Z1108 82),Z2047,(R u59 Z3073 59)⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4060,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,(R u18 Z1299 18),Z2247,Z3467⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4152,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u32 Z1502 32),(R (R Z2485 u111 111) u128 128),Z3725⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3926,(R u65 Z221 65),(R u65 Z221 65)⟩,Z970,(R Z1899 u97 97),(R u119 Z2891 119)⟩,⟨⟨Z403,(R Z4006 u115 115),Z403,Z403⟩,(R u119 Z1165 119),Z2083,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z634,Z4104,Z634,Z634⟩,(R u59 Z1350 59),Z2329,Z3542⟩,⟨(R u32 Z783 32),Z1545,(R u59 Z2596 59),Z3764⟩⟩,⟨⟨⟨Z277,Z3944,Z277,Z277⟩,Z1025,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4024,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1200 32),(R u34 Z2128 34),Z3323⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,(R u32 Z1411 32),Z2356,Z3604⟩,⟨Z807,(R u34 (R u1 Z1669 1) 34),(R Z2696 u115 115),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z886 18),(R (R Z1796 u97 97) u115 115),Z2767⟩,⟨⟨Z331,Z3969,Z331,Z331⟩,Z1076,Z2021,Z3017⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,Z1273,(R (R (R (R Z2219 u75 75) u108 108) u111 111) u123 123),Z3439⟩,⟨⟨Z710,Z4140,Z710,Z710⟩,Z1478,Z2380,Z3684⟩⟩,⟨⟨⟨Z184,Z3913,Z184,Z184⟩,Z917,Z1854,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,(R u82 Z1119 82),Z2054,(R u59 Z3080 59)⟩,⟨⟨(R Z617 u108 108),Z4064,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u18 Z1306 18),(R (R Z2299 u47 47) u61 61),Z3493⟩,⟨⟨(R (R Z771 u75 75) u95 95),(R Z4156 u115 115),(R (R Z771 u75 75) u95 95),(R (R Z771 u75 75) u95 95)⟩,Z1510,Z2499,Z3735⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3931,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z981 18),Z1905,(R u59 Z2915 59)⟩,⟨⟨(R u1 Z408 1),Z4010,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u119 Z1174 119),Z2094,Z3221⟩,⟨⟨Z646,(R Z4108 u115 115),Z646,Z646⟩,(R Z1362 u31 31),Z2333,Z3559⟩,⟨(R u32 Z787 32),(R Z1549 u96 96),(R u59 Z2609 59),Z3794⟩⟩,⟨⟨⟨Z288,Z3950,Z288,Z288⟩,Z1038,Z1958,Z2977⟩,⟨⟨(R Z455 u75 75),(R Z4028 u115 115),(R Z455 u75 75),(R Z455 u75 75)⟩,Z1214,(R u34 Z2137 34),Z3335⟩,⟨⟨Z666,Z4124,Z666,Z666⟩,Z1423,Z2361,Z3617⟩,⟨Z814,(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z826 u96 96),Z1746,(R u119 Z2729 119)⟩,⟨⟨Z309,Z3956,Z309,Z309⟩,Z1051,(R (R Z1983 u47 47) u55 55),Z2994⟩,⟨⟨Z486,Z4033,Z486,Z486⟩,(R Z1233 u96 96),(R u98 Z2161 98),Z3373⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,Z1436,Z2367,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3900,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2779⟩,⟨⟨Z336,Z3974,Z336,Z336⟩,(R u18 Z1087 18),Z2034,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z568,Z4053,Z568,Z568⟩,Z1285,Z2229,Z3456⟩,⟨⟨Z720,Z4145,Z720,Z720⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3697⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3918,(R u1 Z195 1),(R u1 Z195 1)⟩,Z941,Z1877,(R u119 (R Z2855 u115 115) 119)⟩,⟨⟨Z383,Z3996,Z383,Z383⟩,Z1132,Z2059,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z622,(R Z4091 u115 115),Z622,Z622⟩,(R u82 Z1323 82),Z2311,Z3505⟩,⟨⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z4161,(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z776 u75 75) u95 95) u111 111)⟩,(R u32 Z1516 32),(R u34 (R u18 Z2557 18) 34),Z3756⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3936,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R u59 Z2928 59)⟩,⟨⟨(R u1 Z421 1),Z4015,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1189,Z2109,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z652,Z4113,Z652,Z652⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2342,Z3582⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2653,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z836 1) 18),Z1764,(R u119 Z2739 119)⟩,⟨⟨Z317,Z3960,Z317,Z317⟩,Z1063,(R Z2006 u111 111),Z3003⟩,⟨⟨(R Z509 u66 66),Z4039,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1259,(R u59 Z2178 59),Z3397⟩,⟨⟨Z695,Z4133,Z695,Z695⟩,(R Z1446 u96 96),Z2371,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z906 82),(R u98 Z1828 98),Z2793⟩,⟨⟨Z343,Z3978,Z343,Z343⟩,(R u18 Z1095 18),Z2044,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z581,Z4057,Z581,Z581⟩,(R u18 Z1293 18),Z2240,Z3463⟩,⟨⟨Z724,Z4149,Z724,Z724⟩,(R (R Z1499 u95 95) u125 125),Z2476,Z3716⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3922,(R u1 Z211 1),(R u1 Z211 1)⟩,Z960,Z1892,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z400,Z4000,Z400,Z400⟩,(R (R Z1155 u31 31) u55 55),Z2071,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z631,Z4099,Z631,Z631⟩,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨⟨(R u32 Z780 32),Z4165,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1534,(R u98 (R u82 Z2583 82) 98),Z3761⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3940,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1011 82),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z429,Z4020,Z429,Z429⟩,(R u32 Z1196 32),(R Z2115 u97 97),Z3318⟩,⟨⟨Z657,Z4117,Z657,Z657⟩,(R u32 Z1401 32),Z2348,Z3595⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1663 1) 34),Z2690,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3877,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z862 65) 82),Z1781,Z2756⟩,⟨⟨Z328,Z3964,Z328,Z328⟩,Z1072,Z2016,Z3013⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,Z1265,(R Z2192 u47 47),Z3422⟩,⟨⟨Z702,Z4137,Z702,Z702⟩,(R (R Z1470 u31 31) u61 61),Z2377,Z3670⟩⟩,⟨⟨⟨Z172,Z3910,Z172,Z172⟩,(R u82 Z912 82),(R u98 Z1841 98),Z2802⟩,⟨⟨Z348,Z3983,Z348,Z348⟩,(R u82 Z1109 82),Z2051,(R u59 Z3074 59)⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z4061,(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,(R u18 Z1302 18),Z2276,Z3488⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z4153 u115 115),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u32 Z1503 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3726⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3928,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z971 18),(R Z1900 u97 97),Z2897⟩,⟨⟨Z404,Z4007,Z404,Z404⟩,Z1167,Z2088,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z639,Z4105,Z639,Z639⟩,(R u59 Z1351 59),Z2330,Z3543⟩,⟨Z784,Z1546,(R u59 Z2602 59),Z3773⟩⟩,⟨⟨⟨Z281,Z3945,Z281,Z281⟩,Z1027,(R u98 Z1948 98),Z2965⟩,⟨⟨(R u65 Z449 65),Z4025,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1202 32),(R u34 Z2131 34),Z3325⟩,⟨⟨Z663,Z4121,Z663,Z663⟩,(R u32 Z1412 32),Z2357,Z3613⟩,⟨Z808,(R u34 (R Z1729 u2 2) 34),Z2700,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z887 18),Z1799,Z2768⟩,⟨⟨Z332,Z3970,Z332,Z332⟩,(R u18 Z1077 18),Z2025,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z530,Z4047,Z530,Z530⟩,Z1274,(R (R (R (R Z2221 u75 75) u108 108) u111 111) u123 123),Z3445⟩,⟨⟨Z713,(R Z4141 u115 115),Z713,Z713⟩,Z1479,Z2381,Z3686⟩⟩,⟨⟨⟨Z185,Z3914,Z185,Z185⟩,Z924,Z1866,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z357,Z3991,Z357,Z357⟩,(R u82 Z1120 82),Z2055,(R u59 Z3081 59)⟩,⟨⟨Z618,Z4079,Z618,Z618⟩,Z1311,(R (R Z2300 u47 47) u61 61),Z3495⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R Z4157 u115 115),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,(R u32 Z1512 32),Z2512,Z3738⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3932,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z985 18),(R u34 Z1906 34),(R u59 Z2916 59)⟩,⟨⟨(R u1 Z414 1),Z4011,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1176 u95 95),Z2096,Z3222⟩,⟨⟨Z647,Z4109,Z647,Z647⟩,Z1369,Z2335,Z3560⟩,⟨(R u32 Z789 32),(R Z1550 u96 96),(R u59 Z2614 59),Z3799⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3951,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1039,Z1962,Z2978⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,Z1224,(R u98 Z2148 98),Z3337⟩,⟨⟨Z667,Z4125,Z667,Z667⟩,Z1424,Z2362,Z3618⟩,⟨Z816,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3832⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
