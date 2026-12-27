import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2332797 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 499741) (lf 68727060930667) (lf 136353267253326)) (node (lf 7674638256168252850312) (lf 113813212455051) (lf 139104933028053) (lf 7674638256168252850312)) (node (lf 1288081172622131214) (lf 12470512451469814947858) (lf 3211559) (lf 1288081172622131214)) (node (lf 96768433111182) (lf 1135028616763703500) (lf 3506539) (lf 96768433111182))) (node (node (lf 13355835527) (lf 1441222253261226016) (lf 132507057627309) (lf 131956831289446)) (node (lf 86321931657363) (lf 6241787981) (lf 68727329366109) (lf 86321931657363)) (node (lf 6912548903) (lf 1745107) (lf 3350935) (lf 6912548903)) (node (lf 7717953587) (lf 16242229475) (lf 3277173) (lf 7717953587))) (node (node (lf 13624254603) (lf 127008023060679) (lf 132506990543024) (lf 13624254603)) (node (lf 84122774184073) (lf 12322848423588720590862) (lf 8658067569) (lf 84122774184073)) (node (lf 15637815465) (lf 16711868617) (lf 3342673) (lf 15637815465)) (node (lf 16443154581) (lf 66528037642343) (lf 3408255) (lf 16443154581))) (node (node (lf 1140973575) (lf 1712329) (lf 133605831098546) (lf 1140973575)) (node (lf 85772310036618) (lf 132505178595529) (lf 3383707) (lf 85772310036618)) (node (lf 7315365933) (lf 120960977617098) (lf 3162467) (lf 7315365933)) (node (lf 8120639513) (lf 1117024664621220008) (lf 128653061865496) (lf 8120639513)))) (node (node (node (lf 9799024774) (lf 8389107741) (lf 68727060930605) (lf 1785946)) (node (lf 5570224147) (lf 129207314800843) (lf 1117027414004367540) (lf 5570224147)) (node (lf 270361) (lf 133604958691475) (lf 3309867) (lf 270361)) (node (lf 7583703081) (lf 6376087631) (lf 3342701) (lf 7583703081))) (node (node (lf 84122371432583) (lf 1745097) (lf 1135039063399170220) (lf 136355146301546)) (node (lf 47830433718291) (lf 15906480331) (lf 14020102025498287898684) (lf 47830433718291)) (node (lf 127004935774343) (lf 2007253) (lf 3522881) (lf 127004935774343)) (node (lf 133602810945683) (lf 1612345848116297766) (lf 3375481) (lf 133602810945683))) (node (node (lf 11476885643) (lf 127007486173319) (lf 64329148555347) (lf 11476885643)) (node (lf 1269787) (lf 114363102478534) (lf 1056881) (lf 1269787)) (node (lf 7181017131) (lf 16711753881) (lf 3473751) (lf 7181017131)) (node (lf 170428060811302) (lf 66528037642313) (lf 3539327) (lf 170428060811302))) (node (node (lf 9961593089371192508422) (lf 1663051) (lf 66528306159669) (lf 9961593089371192508422)) (node (lf 103914386186381) (lf 132505178546321) (lf 3408159) (lf 103914386186381)) (node (lf 12685025453) (lf 120410617757850) (lf 3342691) (lf 12685025453)) (node (lf 4094058539) (lf 1630362445917470762) (lf 119857237147676) (lf 4094058539)))) (node (node (node (lf 4764852231) (lf 103915929829532) (lf 139104396091627) (lf 136354072559706)) (node (lf 10403111059) (lf 981897982156300426) (lf 66528306077753) (lf 10403111059)) (node (lf 88521223381137) (lf 133605361344659) (lf 3424567) (lf 88521223381137)) (node (lf 16174686381) (lf 778319) (lf 3482023) (lf 16174686381))) (node (node (lf 1138699) (lf 56630151028807) (lf 13577380161132188991536) (lf 1138699)) (node (lf 188435) (lf 15906611405) (lf 139104597409980) (lf 188435)) (node (lf 3825541159) (lf 1540282755446358038) (lf 3293509) (lf 3825541159)) (node (lf 7852204085) (lf 128108608413863) (lf 3187075) (lf 7852204085))) (node (node (lf 86321394720907) (lf 1035945575462789254) (lf 1666395641519816754) (lf 86321394720907)) (node (lf 6107127827) (lf 1712209) (lf 3227907) (lf 6107127827)) (node (lf 15771984011) (lf 1794139) (lf 3391835) (lf 15771984011)) (node (lf 1515577) (lf 132506789404873) (lf 1179664) (lf 1515577))) (node (node (lf 113809185431687) (lf 58829979639883) (lf 13724918087124272185396) (lf 113809185431687)) (node (lf 8117414155484147122316) (lf 50033618231379) (lf 3522847) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 12839492372788570325020) (lf 3457383) (lf 15906218125)) (node (lf 1414163271698956314) (lf 130307900137643) (lf 136349911810076) (lf 1414163271698956314)))) (node (node (node (lf 11208302727) (lf 3825606689) (lf 139104127639725) (lf 1966192)) (node (lf 14161436819) (lf 1679437) (lf 1693423836756508728) (lf 14161436819)) (node (lf 1482921) (lf 1744981) (lf 3359035) (lf 1482921)) (node (lf 132503030833297) (lf 194621209362531) (lf 3506547) (lf 132503030833297))) (node (node (lf 2885902347) (lf 56630151012359) (lf 132507057660081) (lf 2885902347)) (node (lf 712727) (lf 44535523106831) (lf 1139544861982818492) (lf 712727)) (node (lf 11879653543) (lf 14430134423) (lf 3293515) (lf 11879653543)) (node (lf 16443154611) (lf 1044962122311188646) (lf 3416479) (lf 16443154611))) (node (node (lf 918828891648401546) (lf 12101532530700077023240) (lf 134156727894226) (lf 918828891648401546)) (node (lf 6107127827) (lf 62127843434513) (lf 3449251) (lf 6107127827)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3244381) (lf 4094009387)) (node (lf 991289) (lf 136905372803273) (lf 117657945423896) (lf 991289))) (node (node (lf 6493974569610265067656) (lf 12175328513094859710474) (lf 136905641320661) (lf 6493974569610265067656)) (node (lf 2214780943) (lf 50033618214931) (lf 3260709) (lf 2214780943)) (node (lf 11879637135) (lf 121510733389981) (lf 3359083) (lf 11879637135)) (node (lf 172626681348122) (lf 1062978719843958954) (lf 1687630) (lf 172626681348122))))) (node (node (node (node (lf 1138823) (lf 1024061) (lf 62129722712141) (lf 138552290541646)) (node (lf 7674638256168252833928) (lf 129207314784459) (lf 139104933028021) (lf 7674638256168252833928)) (node (lf 1288081172219478030) (lf 120410953392339) (lf 3309863) (lf 1288081172219478030)) (node (lf 1450033) (lf 995415378645057692) (lf 3539307) (lf 1450033))) (node (node (lf 11208417415) (lf 630857) (lf 1135039063399415980) (lf 136354877866086)) (node (lf 99516339658901) (lf 7315628109) (lf 68727329235005) (lf 99516339658901)) (node (lf 6912532487) (lf 14832804051) (lf 3375425) (lf 6912532487)) (node (lf 417811) (lf 16242262243) (lf 3309941) (lf 417811))) (node (node (lf 10403045515) (lf 127007083520135) (lf 132506722107568) (lf 10403045515)) (node (lf 10268893321) (lf 12322848423038629232654) (lf 1056893) (lf 10268893321)) (node (lf 15637881001) (lf 14430052505) (lf 3162451) (lf 15637881001)) (node (lf 3825623079) (lf 62129454243913) (lf 3441023) (lf 3825623079))) (node (node (lf 5301739535) (lf 15638077641) (lf 2007157) (lf 5301739535)) (node (lf 119857170497674) (lf 114912858284177) (lf 3244303) (lf 119857170497674)) (node (lf 11879686315) (lf 990912328639266970) (lf 3228003) (lf 11879686315)) (node (lf 136901614280857) (lf 1925227) (lf 136349643374616) (lf 136901614280857)))) (node (node (node (lf 1105927) (lf 8389107765) (lf 13429734148749316948012) (lf 126458467762266)) (node (lf 5570453523) (lf 120410416439435) (lf 1135041812513849524) (lf 5570453523)) (node (lf 270353) (lf 133605361377491) (lf 3326251) (lf 270353)) (node (lf 7583703057) (lf 778331) (lf 3285391) (lf 7583703057))) (node (node (lf 92919001391241) (lf 1745101) (lf 1974385) (lf 138554169589866)) (node (lf 204823) (lf 14832771277) (lf 139104664527069) (lf 204823)) (node (lf 15503515783) (lf 16443482325) (lf 3547567) (lf 15503515783)) (node (lf 12081062034) (lf 1612345848116068390) (lf 3424633) (lf 12081062034))) (node (node (lf 13624369291) (lf 127008023044231) (lf 64329148555315) (lf 13624369291)) (node (lf 237595) (lf 114363102478478) (lf 3162371) (lf 237595)) (node (lf 7181000715) (lf 136353804878024) (lf 3490135) (lf 7181000715)) (node (lf 170428060811286) (lf 66528037642281) (lf 113259361976336) (lf 170428060811286))) (node (node (lf 9731956875) (lf 50033081294923) (lf 68727329415221) (lf 9731956875)) (node (lf 8117288054694580748428) (lf 1080978823360118984) (lf 3440927) (lf 8117288054694580748428)) (node (lf 15906250925) (lf 1810525) (lf 3359079) (lf 15906250925)) (node (lf 4094058523) (lf 1630362445917274154) (lf 1277980) (lf 4094058523)))) (node (node (node (lf 2617434119) (lf 138551150149804) (lf 132507057873101) (lf 138553095848026)) (node (lf 12013723795) (lf 1053955576194228362) (lf 1693423836756607080) (lf 12013723795)) (node (lf 10805772432) (lf 981902380739747986) (lf 3473719) (lf 10805772432)) (node (lf 11879653521) (lf 1859683) (lf 3359091) (lf 11879653521))) (node (node (lf 1812062219) (lf 56630687899719) (lf 13577380161132188794928) (lf 1812062219)) (node (lf 5838659603) (lf 15906480269) (lf 139104597278908) (lf 5838659603)) (node (lf 7046766631) (lf 1540282755446259734) (lf 3342661) (lf 7046766631)) (node (lf 12416622771) (lf 127008828350631) (lf 3219847) (lf 12416622771))) (node (node (lf 112709673787531) (lf 1646665) (lf 1666395641519685682) (lf 112709673787531)) (node (lf 221195) (lf 62127843434573) (lf 3293443) (lf 221195)) (node (lf 128654404575370) (lf 51133398278219) (lf 3440987) (lf 128654404575370)) (node (lf 466997) (lf 132506789404841) (lf 131951059927056) (lf 466997))) (node (node (lf 13892722831) (lf 58829174300683) (lf 13724936101522781667380) (lf 13892722831)) (node (lf 8117414157133615890572) (lf 63227757764691) (lf 3178789) (lf 8117414157133615890572)) (node (lf 1450155) (lf 139103053766869) (lf 3506535) (lf 1450155)) (node (lf 172627352502314) (lf 129207851638955) (lf 138548935098396) (lf 172627352502314)))) (node (node (node (lf 13355786375) (lf 1441222253529727024) (lf 130307900154029) (lf 1982578)) (node (lf 7748434236364146507923) (lf 5436448843) (lf 16712114409) (lf 7748434236364146507923)) (node (lf 1482925) (lf 6241820755) (lf 3391803) (lf 1482925)) (node (lf 132503030800529) (lf 194621209395299) (lf 3539315) (lf 132503030800529))) (node (node (lf 5033517067) (lf 118211393167559) (lf 132506789224625) (lf 5033517067)) (node (lf 118207768879251) (lf 43435743043599) (lf 1056863) (lf 118207768879251)) (node (lf 12416524455) (lf 118211594469526) (lf 3342667) (lf 12416524455)) (node (lf 12685090997) (lf 127558852591782) (lf 3539325) (lf 12685090997))) (node (node (lf 918828892453707914) (lf 14027399367) (lf 134156727894194) (lf 918828892453707914)) (node (lf 6107127819) (lf 12396716465226405969936) (lf 3482023) (lf 6107127819)) (node (lf 7315234859) (lf 12765570287955624935450) (lf 3342685) (lf 7315234859)) (node (lf 8120639513) (lf 136905372803241) (lf 119856968712216) (lf 8120639513))) (node (node (lf 7674566190327676371080) (lf 12175328519691929477130) (lf 136905641320629) (lf 7674566190327676371080)) (node (lf 1812127759) (lf 63227757748243) (lf 3309861) (lf 1812127759)) (node (lf 1450127) (lf 139103053766813) (lf 3391851) (lf 1450127)) (node (lf 1548349) (lf 129758144315562) (lf 126457662455886) (lf 1548349))))) (node (node (node (node (lf 1204359) (lf 8389107765) (lf 68726792478765) (lf 119861129461846)) (node (lf 1204243) (lf 120410282221707) (lf 139104664330421) (lf 1204243)) (node (lf 1318945) (lf 133605092925651) (lf 3162411) (lf 1318945)) (node (lf 7583703085) (lf 1135028616360984732) (lf 3178861) (lf 7583703085))) (node (node (lf 13355901063) (lf 178126521466952) (lf 1080994218401956012) (lf 138553901154406)) (node (lf 117108525703317) (lf 14027432139) (lf 14020102025498824900668) (lf 117108525703317)) (node (lf 1324114368224616454) (lf 16443416787) (lf 3408193) (lf 1324114368224616454)) (node (lf 942131) (lf 1892455) (lf 3342709) (lf 942131))) (node (node (lf 11476787339) (lf 127008023109831) (lf 1085497268139327664) (lf 11476787339)) (node (lf 10268876937) (lf 114912858300559) (lf 8658034801) (lf 10268876937)) (node (lf 15637749897) (lf 16711868569) (lf 3293523) (lf 15637749897)) (node (lf 3825623063) (lf 66527500755017) (lf 3473791) (lf 3825623063))) (node (node (lf 5301723147) (lf 1908937) (lf 68727597867123) (lf 5301723147)) (node (lf 1286173) (lf 132505178595473) (lf 3375389) (lf 1286173)) (node (lf 12684992683) (lf 120960977617050) (lf 3260771) (lf 12684992683)) (node (lf 136901614182553) (lf 58830516477995) (lf 138548666662936) (lf 136901614182553)))) (node (node (node (lf 1543626759) (lf 139100905971869) (lf 13429788191944845393964) (lf 128657491050586)) (node (lf 10403094675) (lf 129206509461643) (lf 1135043461982617780) (lf 10403094675)) (node (lf 2214830105) (lf 120410953375891) (lf 3211569) (lf 2214830105)) (node (lf 11216124826914660876304) (lf 6376054863) (lf 3375473) (lf 11216124826914660876304))) (node (node (lf 110511187435657) (lf 14228750536) (lf 62129722695729) (lf 136355548954736)) (node (lf 5838675991) (lf 15906513101) (lf 139104127525053) (lf 5838675991)) (node (lf 126455112851590) (lf 1761367) (lf 3178821) (lf 126455112851590)) (node (lf 1482805) (lf 1612345298024710182) (lf 3449251) (lf 1482805))) (node (node (lf 13624500363) (lf 963883583378350214) (lf 64329148424243) (lf 13624500363)) (node (lf 6107144219) (lf 114363102445710) (lf 3187075) (lf 6107144219)) (node (lf 1342130966025822218) (lf 117661972889752) (lf 3539287) (lf 1342130966025822218)) (node (lf 170428060712982) (lf 13282196226605859799080) (lf 117657408552976) (lf 170428060712982))) (node (node (lf 113809185431691) (lf 58829174317131) (lf 68727597867093) (lf 113809185431691)) (node (lf 8117414157133615939732) (lf 941365585509941392) (lf 3473695) (lf 8117414157133615939732)) (node (lf 12684992653) (lf 68725718605853) (lf 3408231) (lf 12684992653)) (node (lf 4093992987) (lf 1630361895557480490) (lf 126454307012636) (lf 4093992987)))) (node (node (node (lf 4764917767) (lf 4094107697) (lf 132507057873069) (lf 1884262)) (node (lf 12013756563) (lf 1053962173263995018) (lf 13872528070710125199416) (lf 12013756563)) (node (lf 160532187676712) (lf 1089988771796639890) (lf 3506487) (lf 160532187676712)) (node (lf 16174686377) (lf 63229100089443) (lf 3391859) (lf 16174686377))) (node (node (lf 2885804043) (lf 56630687948871) (lf 13577380161131920359472) (lf 2885804043)) (node (lf 188423) (lf 8707854109071898132620) (lf 139104060407996) (lf 188423)) (node (lf 3825606697) (lf 12617996332616565440534) (lf 3375433) (lf 3825606697)) (node (lf 12685058227) (lf 127558852821190) (lf 3375485) (lf 12685058227))) (node (node (lf 95118293082253) (lf 7047028807) (lf 1666395090623021106) (lf 95118293082253)) (node (lf 6107127819) (lf 62127843434569) (lf 3326211) (lf 6107127819)) (node (lf 1417261) (lf 51133398278171) (lf 3473755) (lf 1417261)) (node (lf 466985) (lf 136904835915977) (lf 138548129792016) (lf 466985))) (node (node (lf 13892706443) (lf 58829979607051) (lf 13724936103172250435636) (lf 13892706443)) (node (lf 2214813719) (lf 63228026200147) (lf 3195173) (lf 2214813719)) (node (lf 11879669903) (lf 121510733455517) (lf 3178857) (lf 11879669903)) (node (lf 172627352502298) (lf 129758144512202) (lf 117661569302606) (lf 172627352502298)))) (node (node (node (lf 10134610055) (lf 1441222253529727008) (lf 139104396091597) (lf 2031736)) (node (lf 29139004497941) (lf 6241755211) (lf 136905574121656) (lf 29139004497941)) (node (lf 12081004712) (lf 7852433491) (lf 3506491) (lf 12081004712)) (node (lf 1466419) (lf 133606435250403) (lf 3178869) (lf 1466419))) (node (node (lf 10403029131) (lf 127007486189767) (lf 132506990739664) (lf 10403029131)) (node (lf 118207768879239) (lf 12322848423588720623686) (lf 25636634718) (lf 118207768879239)) (node (lf 15637749927) (lf 16711868629) (lf 3457359) (lf 15637749927)) (node (lf 12416622741) (lf 127008761233574) (lf 3359103) (lf 12416622741))) (node (node (lf 1171471) (lf 1646791) (lf 134156727763122) (lf 1171471)) (node (lf 120407060603027) (lf 132505178595533) (lf 3514795) (lf 120407060603027)) (node (lf 4094042157) (lf 12765570287405265141786) (lf 3318163) (lf 4094042157)) (node (lf 8120639541) (lf 1080992019110232232) (lf 1245208) (lf 8120639541))) (node (node (lf 7674638247921714299016) (lf 120410416455883) (lf 139104664576213) (lf 7674638247921714299016)) (node (lf 1288081172622163990) (lf 63228026183699) (lf 3326245) (lf 1288081172622163990)) (node (lf 1400999) (lf 139103053717661) (lf 3441003) (lf 1400999)) (node (lf 499765) (lf 129207784521898) (lf 128656685744206) (lf 499765))))) (node (node (node (node (lf 1204363) (lf 8389107757) (lf 68727060930637) (lf 1753174)) (node (lf 3422740499) (lf 129206375243915) (lf 1135043461982863540) (lf 3422740499)) (node (lf 270365) (lf 133605361361107) (lf 3244331) (lf 270365)) (node (lf 3288670225) (lf 6376087639) (lf 3244397) (lf 3288670225))) (node (node (lf 13356032135) (lf 1679561) (lf 1135037413930401964) (lf 131957099724906)) (node (lf 1237015) (lf 14832738507) (lf 14020102025498824769596) (lf 1237015)) (node (lf 15503532199) (lf 1810645) (lf 3440961) (lf 15503532199)) (node (lf 7717937171) (lf 1612345848116297798) (lf 3252619) (lf 7717937171))) (node (node (lf 13624270987) (lf 118211393151111) (lf 1990771) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 114912858267791) (lf 1056889) (lf 6789122479188201341064)) (node (lf 1400875) (lf 16711852185) (lf 3424599) (lf 1400875)) (node (lf 3422871575) (lf 66527500754985) (lf 3506559) (lf 3422871575))) (node (node (lf 5301723143) (lf 1646729) (lf 66528306159701) (lf 5301723143)) (node (lf 85837127663781805736280084) (lf 132505178579089) (lf 3359007) (lf 85837127663781805736280084)) (node (lf 15906218155) (lf 120960977551514) (lf 3309923) (lf 15906218155)) (node (lf 101716906541208) (lf 1630362445917470794) (lf 113260167282716) (lf 101716906541208)))) (node (node (node (lf 2617368583) (lf 139100905906333) (lf 13429788193594314162220) (lf 131956025983066)) (node (lf 12013707411) (lf 129207314768011) (lf 2039929) (lf 12013707411)) (node (lf 2214830097) (lf 133605092909203) (lf 3359031) (lf 2214830097)) (node (lf 11879686289) (lf 778327) (lf 3457393) (lf 11879686289))) (node (node (lf 900812294652502150) (lf 1630279) (lf 13577380161132188991568) (lf 138554572243056)) (node (lf 5838675991) (lf 14027432077) (lf 139104597410012) (lf 5838675991)) (node (lf 3288670247) (lf 1540282755446358086) (lf 3227973) (lf 3288670247)) (node (lf 7852171315) (lf 128108608643271) (lf 3539321) (lf 7852171315))) (node (node (lf 7453250302387237781643) (lf 1035941177416278150) (lf 1666395641519816786) (lf 7453250302387237781643)) (node (lf 221203) (lf 113813011087502) (lf 3195139) (lf 221203)) (node (lf 15772000427) (lf 136353670561944) (lf 3359067) (lf 15772000427)) (node (lf 170427658059798) (lf 136905372803303) (lf 119856431841296) (lf 170427658059798))) (node (node (lf 9731956871) (lf 58829979623499) (lf 68727597867061) (lf 9731956871)) (node (lf 8117414157133615939724) (lf 1728595) (lf 3490079) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 12839352759550854397980) (lf 3424615) (lf 15906349229)) (node (lf 3422904347) (lf 130307900334283) (lf 128653330300956) (lf 3422904347)))) (node (node (node (lf 4765048839) (lf 4094107681) (lf 139104127639757) (lf 1917034)) (node (lf 14161240211) (lf 1053962173398212746) (lf 1693423836756607032) (lf 14161240211)) (node (lf 1417385) (lf 1089990970819895442) (lf 3522871) (lf 1417385)) (node (lf 16174686353) (lf 194620672491619) (lf 3424627) (lf 16174686353))) (node (node (lf 5033287691) (lf 47834057990151) (lf 132507057856721) (lf 5033287691)) (node (lf 5838659591) (lf 1695823) (lf 1139544861982818492) (lf 5838659591)) (node (lf 7046832169) (lf 14430134471) (lf 3244363) (lf 7046832169)) (node (lf 12148170901) (lf 127558852821158) (lf 3391869) (lf 12148170901))) (node (node (lf 112710479126669) (lf 7047094345) (lf 134706483716307) (lf 112710479126669)) (node (lf 745499) (lf 44535523123217) (lf 3350935) (lf 745499)) (node (lf 3288703019) (lf 12765570287955625001034) (lf 3490139) (lf 3288703019)) (node (lf 466969) (lf 136904835915945) (lf 113259898847256) (lf 466969))) (node (node (lf 13892706439) (lf 12175256455500821782538) (lf 139104933028083) (lf 13892706439)) (node (lf 2214813711) (lf 63228026216531) (lf 3227941) (lf 2214813711)) (node (lf 1450151) (lf 139103053766861) (lf 3342697) (lf 1450151)) (node (lf 172627352436762) (lf 129758144512170) (lf 119860592590926) (lf 172627352436762)))) (node (node (node (lf 11208351879) (lf 1441222253529661472) (lf 139104396091565) (lf 2064508)) (node (lf 46731190542357) (lf 7315497035) (lf 2072701) (lf 46731190542357)) (node (lf 1368103) (lf 7852499029) (lf 3522875) (lf 1368103)) (node (lf 434227) (lf 15705358563) (lf 3228021) (lf 434227))) (node (node (lf 11476770955) (lf 113812943986823) (lf 132506990739632) (lf 11476770955)) (node (lf 31337759285257) (lf 12322848423588720623630) (lf 8658067577) (lf 31337759285257)) (node (lf 12416589993) (lf 14430150809) (lf 3490127) (lf 12416589993)) (node (lf 16443220149) (lf 1908841) (lf 3383707) (lf 16443220149))) (node (node (lf 1140973579) (lf 15638012103) (lf 1099011914909499570) (lf 1140973579)) (node (lf 120407060603019) (lf 114912858316945) (lf 3547567) (lf 120407060603019)) (node (lf 7315267629) (lf 121510733439179) (lf 3514795) (lf 7315267629)) (node (lf 8120639529) (lf 1117020816129196200) (lf 126454038577176) (lf 8120639529))) (node (node (lf 7674638256168252850316) (lf 129206509478091) (lf 139104664576181) (lf 7674638256168252850316)) (node (lf 1288081172622163982) (lf 12470404365078758055954) (lf 3162407) (lf 1288081172622163982)) (node (lf 1368207) (lf 139103053652125) (lf 3457387) (lf 1368207)) (node (lf 499757) (lf 1941613) (lf 131955220676686) (lf 499757))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb2a318c2610459 0x15aa319c2cf04b6 0x16fc273456b8b7e 0x18d607e84e78a46) (w 0x18de30a83c10c39 0x3f231cc5bf0a45 0xb7c165463b81ae 0x14a231fc0730c7b)) (q (w 0x16b42d5452989be 0xed2293c5270b57 0xd0c1164641873a 0x19161e084928c87) (w 0x12f2323c0d70c15 0x16a2270c4e10b7a 0x16fc2de46498b7e 0x14662df85188c97))) (q (q (w 0xeb42b8c4db0ae1 0x192e32585a88c9b 0x1924287464f897a 0x194614483608c93) (w 0x18c2329c13d07c1 0x19561668631854a 0xb8e16f82e30459 0x161a32bc4df09e1)) (q (w 0x894206852f0b4e 0x19662e384bc881b 0x13c425e84df0b91 0x196e06b80fe89e3) (w 0x182232ac655059d 0x42c2e8465d8716 0x19860ec81c88cbf 0x6aa331c2030435)))) (q (q (q (w 0x146429146658366 0x19a6208843c8ccf 0x14ba335c3210c61 0x19b611285590b4e) (w 0x11dc22e466f86de 0x14f62c8853c8ce3 0x144229fc55f0a7d 0x16fc2a744d989b2)) (q (w 0x146e2dc851a8a23 0x130c30f454f89d2 0x19d628885b48ce7 0x14ca33bc37b0c3d) (w 0x19e627e822509ae 0x12f233dc2450591 0xcfc32145c38b86 0xe441c785f48c87))) (q (q (w 0x143e2df850e8beb 0x125a33ec6490399 0x143c291467f8a4e 0x1a0e26e85148d03) (w 0x13ac2a3c5ad0a8d 0x136427546858666 0x1a1e1bb822c89d7 0x13ba344c5b90b6d)) (q (w 0x76430e44dd89ba 0x1a2e296822489df 0x135e08a84d709f9 0x154227ec47708b5) (w 0x14f4276468d8b72 0x187229ec2c109db 0x131c30e468f898a 0x49c1e983ba8d23))))) (q (q (q (q (w 0x1a5614583608d27 0x1a5e10182010be5 0x12f410f86390b79 0x18e61e083aa8b7b) (w 0x185a34cc38f0c0d 0x1a7630d869b872a 0x9fc0a7841b07f1 0x10fc13183de87f3)) (q (w 0x157c2e3441b8882 0x1a7e27881008b8f 0x110a347c68f0c31 0x163a350c26104ca) (w 0xdb430444db89b6 0xfea1b6c5eb0c3e 0x15e20b2c16502de 0xb322bcc5a90b7e))) (q (q (w 0x16b42cb46a38492 0x164e2df85928d4b 0x12622dfc3030459 0x199c0fa46a78b52) (w 0x16c426546a9843a 0x45400084f30d57 0x16562dc85948d5b 0x2357c1d90c51)) (q (w 0x942265c4cd0996 0x192424c44cd84b6 0x133416546b1839a 0x7642f144cd859e) (w 0x199c0fb46b383ae 0x1ade170822c8d6b 0x16d226fc4df0a3d 0x12c1fe451f8a32)))) (q (q (q (w 0xf0435346b98092 0x1aee1e084988d4f 0x17e235ec41107ed 0x197414486bf8722) (w 0x1b0e23184ae8d83 0x1aa625d82010d51 0x1b1623181fb0965 0x1aa2363c411095d)) (q (w 0xdcc34346a9834a 0x1222364c3610d0f 0x16c427946cb8652 0x15fa2a1c1150a86) (w 0x6fc25746cd8b22 0x6940fa46cf896a 0x15ee2dc857a8da3 0x1092369c2e10599))) (q (q (w 0xe541f646d58872 0x165c2d6857c8daf 0x7ca2cbc44f07ce 0xf4421e46d989be) (w 0x1b7619584b48db7 0x126236fc28906d1 0x12ec35d46e1877e 0x1b8e20084a88d77)) (q (w 0x8b2372c23d0599 0xc2c1b446e78642 0x15be2d6856e8dd3 0xb2a2d6c245059d) (w 0x9c19d46eb8086 0xc9c11640238046 0x1bbe15582610ddb 0x93a378c23b0591)))))) (q (q (q (q (q (w 0xa9c1b2424f84ba 0x11040a083de8de7 0xca411643df887a 0x1bde123833a8deb) (w 0x1be6116832706c9 0x14b237dc25d0459 0x14b611280010d56 0x1aae0cf81a30d59)) (q (w 0x45237ec1bf0919 0x7ec25a46798cf2 0x1c0619484ae8dff 0x932381c32106c1) (w 0xcac22c470584ba 0x1c2614482c88e0f 0xda2385c25d0675 0x16e427446f38de6))) (q (q (w 0x7d42a780fe8e1b 0x125a2a7c2030216 0x1702325c4bd0c96 0x5bc257470f8d1a) (w 0xd8402582928e23 0x19fc10e471386ca 0xac4213467f898e 0xfb40f784548e2b)) (q (w 0x1c6620083e68e2f 0x154238dc3cf0885 0xd6c31d85518e1a 0x171425e470d81ae) (w 0x1c5238ec5910b8b 0x1c56221843d02d6 0x1c7e2ab855f0cb1 0xd5c2bf85910aa9)))) (q (q (q (w 0xcea2aac27107da 0x12c375457f848a 0x1bae20b83f48b23 0x67422e472184fe) (w 0x72c341854a8e47 0x1c8e23187228d07 0x3f2392c4eb0395 0x171c2a546858d0a)) (q (w 0x18ea2e3c333097a 0x170425e472789e2 0x16dc2dc85c08e53 0x14cc11245b7897a) (w 0x16e62da84a48a67 0x163a278c4f101f9 0x157c2a5458f8e3a 0x170605c85c68a97))) (q (q (w 0x7e42e3c4df0b91 0x193c322471d897a 0x145e29585168e57 0x14ae25e81cb0b92) (w 0x1cb616580210591 0x1bdc123801d059d 0xb2439682508def 0x1cc605c80fc8e5f)) (q (w 0x892399c3c1074d 0x9c126452f8a5e 0x1cde1da8735876e 0xef239cc2490779) (w 0x12ba329c3b50ca6 0x9fc397473b88ee 0x1cfe06b835a8e7b 0x1232112c5310449))))) (q (q (q (q (w 0x123622c84610372 0x1032298c64f0931 0xb9c220440d82be 0xeb409983cc8c9f) (w 0x157c2ab4133874e 0x157e2e384bc8aaf 0x72a2e3c3bf074d 0xdcc25747418172)) (q (w 0xfd402682908e87 0x157c0fa474587ee 0x12f438783588abf 0x1d1e11a82bc8e1f) (w 0x3fa3a4c3cf0879 0x14f407f474b80c6 0x132430c453d80c6 0x191626286448e9b))) (q (q (w 0x14f231dc38b0c75 0x134c000453d8722 0x135626a800089a7 0x2267c4cf0001) (w 0x13cc08a400189a2 0x13ce27a811489a3 0x45227ac4f70229 0x13ec08a44f789f2)) (q (w 0x96629a8258822b 0x158225ec5c90979 0x16c427f44f98b62 0x13fe2d8850489f7) (w 0x13ca267c5b3099d 0x169c2b144f38b66 0x14d62d3859e8a0b 0x13d2000c5a70001)))) (q (q (q (w 0x169c29744f58b4e 0x15862c585648a5f 0x14e227bc58b09ed 0x15742a245398aba) (w 0x134e2ae84d28a8b 0x142a112c55d0449 0x148426a450b8a42 0x148615686d489ab)) (q (w 0x1cc22aec4c30cc5 0xe2c3864563871e 0x162e1c785c08acb 0x264004824b0625) (w 0x169e13887468b3f 0x8722d8c39f08b1 0x26422d45b38402 0x10741ef45c18626))) (q (q (w 0x198e27085228b93 0x7d2219c58f0865 0x32c0fa458f8406 0x9f439746d58402) (w 0x1c1e19187068e1b 0xc9622d832508c1 0xb24398c0470529 0x5ac2134747859a)) (q (w 0x10923a7c43d0886 0xf9a3a8c4b302de 0x198c11047538726 0x88429384988cc7) (w 0x110421e8183077e 0x1d5e177845c8eab 0x52433c4759833a 0x147e28f81f68eb7))))))) (q (q (q (q (q (q (w 0x10ca38ac3cf0e29 0x14a410e44338802 0xc12882cc8ebb 0x1d8614a875f808e) (w 0x59c21447638e5e 0x1d9e1fa83fd0ecb 0x1d12341c1a50d05 0x1b342a447698822)) (q (w 0x8d41ca832f07ce 0x1c623b5c2f704e2 0x11941ca86450af2 0x102420386788af3) (w 0x1d463a884ae880f 0x1204257476d8902 0x1d9e14487668edf 0x12223b8c1bf0969))) (q (q (w 0x1a942a94773837e 0x1dd61df843c8aa7 0x1dce25787730969 0x1d4a3bbc2a707e9) (w 0xdfc116475387fe 0x1dee25a877986fa 0x1dcc380c3270e01 0x1dfe2c3840a8efb)) (q (w 0x1e0612083d10769 0x1e0e2208263087d 0xe6418085450acd 0x1516132843c8603) (w 0xfd2246c39d0919 0x6c42394785873a 0xc1422c44738932 0x11cc249478788fa)))) (q (q (q (w 0x1e2623f845a88e7 0x1e2e06f828f06cd 0x1144227808b05fd 0x104c14183f48117) (w 0x1e3605e833a85ff 0xb0415e803704f5 0x10d4151840c8f1f 0xf9a206c3c1085e)) (q (w 0x1ba23c8c2a3053a 0x97c1db479381be 0x1dd41d34795877a 0x1e1415387448eeb) (w 0x9943344797873a 0x148c110479984c2 0xd9c04b83148f37 0x6240ef855c8f3b))) (q (q (w 0x16f610185bc8f3f 0xcba3d0c25d0c81 0x62410d47a3846a 0x11bc236840703be) (w 0x1d3a3d2c4a9094e 0x1dca3d3c22707a2 0xa4c1b347a9883a 0x1c4c18a8007012e)) (q (w 0x192c362821c8527 0x1eae1a3822c8d8b 0x1eb61bc83750459 0xfd41fe82b10ec9) (w 0x13d4283814c8ecb 0x1ebe20e84ae8a0f 0x8b23d8c41307e9 0xcf411647b387b2))))) (q (q (q (q (w 0xf541da47b58682 0xed412e87368f6f 0xd261a487aa8e6f 0x12d23cec79d06c1) (w 0x8723d5c41902ca 0x3741b247b98406 0x1ef6101821e8f77 0x492375c2830dd5)) (q (w 0x1a9422745018a02 0x83c25a47bf8b86 0x1e8e17b87a28f83 0x11123e1c6870e75) (w 0x9843d347c58332 0x6cc04a81aa8f4f 0xd823e3c49d08ba 0x1cea3e4c2b10552))) (q (q (w 0x1f243da47cb86ee 0xaac11647cd8616 0x1ed43e687ca8f9f 0x1f3620f84b08f97) (w 0x1a1c116841d0e75 0x170422c47d1860e 0x1f4e209822c8b83 0x1cba3eac2450769)) (q (w 0x19423ebc2c904ba 0x1bbc25747d98642 0x1f7613e879c8fb7 0x6360c684f30a19) (w 0x113c22a81af08e9 0x13ce3b6822c835f 0x8b2286c22b0fb9 0xd9a3b6c6870ede)))) (q (q (q (w 0x114165476f8f5a 0x1f6619387d8808b 0x129a3d8c27f0f61 0x8a41c147dd88ca) (w 0x6140c484d68fbf 0x1f8e05c81008fc3 0x89611285a308e1 0x194a376c2a70dd9)) (q (w 0x11e422c47e584ca 0x18f613f863c8fcf 0xf3c33d82a90879 0xb7435b47e985ba) (w 0x1bc617086f08d6f 0x8b239ec2270e79 0x1fae20887990e02 0xb323f6c13f0885))) (q (q (w 0x1cc6122867b0e62 0xd2e113822b0695 0x14023f7c0b90c75 0xc842d84501825e) (w 0x6d40d545b18652 0x1fce20887828fe3 0xfb23fac249059d 0xc443dd47f78296)) (q (w 0x25c048857e8f77 0x1f963f283b48ff3 0x1eda3d4c22b0f51 0xab411647b7847a) (w 0x1ff611f82cc8ff7 0xcba3ffc2f70661 0xb7c321480185ee 0x19fe232867e85bf)))))) (q (q (q (q (q (w 0x1d1a353c4e10d4d 0x200e113825d0f32 0x12ba2b2c0ab0ac9 0x14fc2c048058936) (w 0x202626f81f6900f 0x202e11682b10879 0x201620e88050879 0x203611683210e25)) (q (w 0x122a2d1c4d30b45 0x3341ac448b8652 0x20462778494901f 0x1352409c39d07f9) (w 0x87240ac0cf01a6 0x1ef2105c1dd0416 0x18fa35ac2030d6a 0x5dc1dd481784fe))) (q (q (w 0x206e0bd84409033 0x2076194832108b1 0x1f1c1b2481f873a 0x1f1e1e783b50746) (w 0xd82410c075059d 0x117a411c367012e 0x834259445f8352 0x209e09383b6904b)) (q (w 0xa5233fc2030cfd 0x2340794829854a 0x4f4096408d81de 0x20ae132822c827b) (w 0x20b61ce881f0e6e 0xfea417c1690881 0x1b0411681470562 0xe7c19481f70ca2)))) (q (q (q (w 0x148c230845d0a32 0x12ec354821d0c36 0x8ec3fc80950192 0x1afc18680910676) (w 0x17ac10081070d32 0x1772354c65d01ba 0x1b060eb84ef068a 0x147a354c6990d52)) (q (w 0x118c1fd84a7028e 0xffc380451f873e 0xd8c04880089063 0x1dd62b887749067) (w 0x20ca41ac68706c9 0x197435f86990dee 0x1bbc02183628def 0x20ce14582c9059e))) (q (q (w 0x2237bc6ef0ded 0x1c2241bc07500ee 0x60241cc6510dde 0x84408b8169025a) (w 0xefc08f86b08423 0x1b82358c3b5077a 0x8c28783bb0b52 0x67404980090396)) (q (w 0x76c35883a308ba 0xca419e85dd0c3a 0x29c41c84bb067e 0x15fc32e82451066) (w 0x19f2011c6bf0d32 0xeec0ed8497023e 0x8b43da82650c3a 0x1ba422e827d08c6))))) (q (q (q (q (w 0x24c3fc80a70976 0x7400480bb0bba 0x91441980230caa 0x1afc34c857f0cba) (w 0x9f437b867a8cfb 0xe8c1da8265045a 0x20e441980230cfa 0x1afc34c82450afe)) (q (w 0x1bdc16440238cba 0x197434c88330676 0x6940e5467d8d7e 0x12642d785170d63) (w 0x16be30e84bb077e 0x18740ed80a70d61 0x190c2ee833b0f6a 0x197435f867d04fa))) (q (q (w 0x1c0430f46e18d32 0xf9c24b83ff08ca 0x144c28786cd0b52 0x9a430b86e10976) (w 0x17743da861d03b6 0x186c33e827d0c86 0x1afc32e88390d3a 0x1b8601186150d32)) (q (w 0x1aec1ff843d0c31 0x143c36685a907ce 0x1b8431886b10a26 0x185430d869d0b5e) (w 0x29c41c86170046 0x1ed430e81db04d2 0x9f432185dd0676 0x1a6432e86bf0cfa)))) (q (q (q (w 0x24c00e800883b7 0x76c40e84610caa 0x20e419d839f1066 0x8c32e86bf0d32) (w 0x1174104851e803b 0x17ac004809508c2 0xdac15587ad0b22 0x1b241b080c90c3e)) (q (w 0x12ec13e86f30f92 0x7411d82470046 0x76e32e86990d7e 0x76c11687d90cb9) (w 0x1a6435f801d0476 0x8c0ed822d0b62 0x1a6435f801d0476 0xc9c354836483b7))) (q (q (w 0x7412380090cba 0x106a287c6bf0d32 0x17aa289c1170322 0xdac1ba84a70412) (w 0xd8c1ba85ea8a3f 0x1a622d7c0c90196 0xf1c2a145b1867a 0xe9c04581490342)) (q (w 0x15ac2c981f703ea 0x16ec2da820909be 0x12ec1ba851f0bd6 0xc6432e8351071e) (w 0x16c430e869508ca 0xa2c364861f0b5e 0x197430b869d0a1e 0x8ec11780230c2a)))))))) (q (q (q (q (q (q (q (w 0x186c34c86bf003a 0x1afc32e87d903b6 0x164435480088047 0xda412383610556) (w 0x8ec011822d04fa 0x1a6432e86bf003a 0x1afc41b8654803b 0xcdc32e8303061a)) (q (w 0x187a00ec01d0d32 0xa9417640238e32 0x76e04980088117 0xda41b383230f9d) (w 0x11640dc81aa8413 0x20a416643c788c2 0x143e33582cc8977 0xcea28fc4050949))) (q (q (w 0xc2c230424f849e 0x11640dc84608a87 0x6ac230456b8616 0x1be22b5c30b0ad6) (w 0x9941dd45938de6 0x164e38585928b5f 0x8222d8c2450779 0x82616782cb04b6)) (q (w 0x12cc25882b10705 0x9a41ff83fa84b7 0x19762ca84528b77 0x15fa335c1a50391) (w 0x143e12285ad0a1e 0x19f619083370ca9 0x1a6600f80210779 0xeda11fc23f0da5)))) (q (q (q (w 0x8140f9469d879e 0x1a843e94205833e 0x94612f82508d53 0x127212fc3d90879) (w 0x116404c86651056 0x1afe23b86bb88b6 0x1b4e20b87f10961 0x264369881d0d7d)) (q (w 0x1afe23b845b08b2 0xff235dc81d0d75 0x153a369c3f70552 0x17fc2e9862f00c6) (w 0xb6616c853c8a9f 0x172c301818b0d69 0xef4125834c8a7b 0x172e04c80090256))) (q (q (w 0x14f416c858b0b99 0x31c082854f0ce6 0x19940a3819d0b96 0x17d4012822f036e) (w 0x6c03e872d0496 0xd9c064869902e6 0x2409583bd0b3e 0xf740a880990356)) (q (w 0xab415482b30826 0x6ac08c82270562 0xf7200dc0990da6 0x5cc0be8441077a) (w 0xa0c15285c1066e 0x46424e801b07ea 0x89c36981ab0cca 0x116404c86bf0d76))))) (q (q (q (q (w 0xfda00dc81d08b6 0x1b6425e4025882a 0xab421342d98406 0xf7621f8443066f) (w 0xeda20ac7950499 0x1b74244453d873a 0x162e20f85128a9f 0x10660a7841907ed)) (q (w 0x10fa243c54f090d 0x9c415e454f8822 0x167e187824e857b 0x10922e5c4770961) (w 0x118c3ab44258562 0x12c421284b28b9b 0xaac3438382884b 0x922e9c32b0ef2))) (q (q (w 0x37c1b34025829e 0x1a6611582ec8beb 0x1b1a35ac3c10861 0x12d235dc4110ee2) (w 0x10fa2e9c4b10ba6 0x107c41746d9879e 0x1b8602580e08dbb 0x1fb2374c6a508a9)) (q (w 0x104425846f387b6 0x1be624184ae8def 0x8b238cc27106b5 0x9943d0475785d2) (w 0x1e861eb83b68ee3 0x1f3e20983d10459 0xb2a3e9c04b01c5 0x19342e247ed8512)))) (q (q (q (w 0x155c407464d872a 0xca4354482985de 0x14ea1eec3dd093a 0x1214116450b8a16) (w 0x12cc15686f4890b 0x1aa613086ef0ba6 0x1d0a290c16b0a41 0x130c3de46f588fa)) (q (w 0x1cfe1c5873e8e87 0x1f723dec2e104bd 0x130437147dd897e 0x1ffe1c387fe8dc7) (w 0x1d2a2d3c3890b4d 0xe2c32d43918722 0x1d2e1c487a28cb7 0x82a3d1c2611005))) (q (q (w 0xe3c3f1420b897e 0x1cae262872a871f 0x1c322aac3890aa9 0x131c3aa470d844e) (w 0xe1e1c388008eab 0xb622dec4c30b79 0xe343b542d98986 0x1036262840c8ed7)) (q (w 0x1a600084e300d1 0x138e320839d0e69 0x82239ac3950751 0xec409e47e38512) (w 0x1342664027804e 0xec60df849c827b 0x20061fb86d30851 0x181a20ac4150779)))))) (q (q (q (q (q (w 0x200e30d86090ffe 0x1d3a415c27107d9 0x16a3a7c43d0566 0x1cc03e405b8566) (w 0x107c24387cc80fb 0x1fd603b87f4890f 0x16de25f85b70fb9 0x16d41ac85cd094d)) (q (w 0x173632c84e10aae 0x17a2388c7110965 0x11dc24e45e98196 0x17e41388608905f) (w 0x17a606b85e89067 0x176605c80ab0bb1 0x3cc076803d00b1 0x1661728442807b))) (q (q (w 0x17122c9c30b0b25 0x2e40e648378982 0x75c084821c9073 0xace15984289077) (w 0x20f609881b10229 0x20fe33984830d21 0x198a401c54b1005 0x8d4160466383b2)) (q (w 0x5c40b5807e8583 0x11c43f085a49083 0xa3c1fe41b18362 0x1ce609587389087) (w 0x1292009c0130249 0x1a8a248c4310922 0xa2441146a380e2 0x1cb6144872c908b)))) (q (q (q (w 0x211e036828b0595 0x1272424c0d30995 0x49c3d0484b879e 0x1dfa426c39d0f43) (w 0x202425e44f589ea 0xb6600e82d88eff 0xc4a404c17b0595 0x1b7a189c461064a)) (q (w 0xbfc416432581ba 0x7425e484f873a 0x214e10f852910a3 0x60242ac0b50995) (w 0x83c08e4857828e 0xf4c2a74859841a 0x12d43c1877890b7 0x1e0c343485d883e))) (q (q (w 0x74263864a90bf 0xc7618e84748c97 0x1ca223ac4fb09a1 0x7d428d8861803a) (w 0x6d40dc84b290c7 0x219623b84b28373 0xea41d682550799 0x1a84158822c84ab)) (q (w 0x33c42443ad8882 0x2152424c4d1079b 0x107411648558162 0x114418e845490cf) (w 0x13e42d28397063b 0x1afa27cc4d109ae 0x2640d546bf873a 0x21ae23e84b290d3))))) (q (q (q (q (w 0xeb2436c4110881 0xe7420a43ad864e 0x110c21087b290df 0xb9c3ab44218882) (w 0x12e2210c4210eaf 0x1de23d9c36b03f6 0x21c6417886504ca 0x103a36dc2e90db5)) (q (w 0xba4221429f853e 0x1b6c3bd487387a2 0x1dee2bb82548db7 0x1ea3b0c7a30ec1) (w 0xf7421f48758186 0x61e0c3822087bb 0x1c9605c87250ac5 0x1b6243bc1d309a1))) (q (q (w 0xd3243cc16f02d2 0xd3624e832704ca 0xb941ed819b0885 0x176619685d890f7) (w 0xfea43ec4770b81 0x132c2c2487f851e 0x22060ce855e8b0b 0xeda302c0b90c09)) (q (w 0x15407748838746 0x2343e94055841e 0xf4c22147d3856a 0x89612b8224910b) (w 0x157a3e9c7d301dd 0x10042ff4887834a 0x7642f848898bfa 0x22360ec86009117)))) (q (q (q (w 0x7960f283d70939 0x223e0d282f708a9 0x5b6109816d01d5 0x14b23a9c753087d) (w 0x10743a442f385e6 0x35413a835c8a5b 0x58e0b1811c81ab 0x222425441418282)) (q (w 0x196c30948898c06 0x224e06b86129123 0x1cc433d82a90881 0x225e1558380912b) (w 0x1e721a7c22b069d 0x226611582830eca 0xaca02dc17100b5 0xe34160417182e2))) (q (q (w 0xaf61c482bc8567 0x1ad206ac38b01a9 0x46c24342c1898a 0xe3626487a48717) (w 0x198a1c4c3890e31 0x13042194487898e 0x10860cc84208867 0x2262264c20f10b9)) (q (w 0x8a434c466385fe 0x1ad60b3811c8d33 0x200238cc4010c2d 0x5d416547a582de) (w 0x1d64407417587f6 0x144628c851103ea 0xe223acc30b06c1 0x544421485d819a))))))) (q (q (q (q (q (q (w 0x22661bd83649087 0x17c2078c1b701e1 0x13402241b786f6 0x61e0ef8186808b) (w 0xf7a44dc5c90459 0x1d1c16482270552 0x138429186c4913b 0x12b6256885e8d8b)) (q (w 0xf242fc6b70591 0x25c230403d8226 0x1c1c1c0489f812a 0xbce17d82f29143) (w 0xd82423c2e5108d 0x1cc2451c713050a 0x1cda452c67b054e 0xab41fa48a7879e))) (q (q (w 0x12fc260862c9153 0x7406b8358897f 0x225e34c889686b3 0x185c2ee88330ac9) (w 0x1cfc33a86e28acb 0x182430b88330406 0x7b437146758c32 0x155c2da83eb0712)) (q (w 0x20dc32c84e10d9a 0x7b600e84010982 0xfae00e88810b99 0x12f40ec85290f71) (w 0x173600e86110986 0x7441d80ab0c69 0x89c11483808c6b 0x35c10183ea9103)))) (q (q (q (w 0x173632f85cd07d7 0x16f2455c01d0b79 0xe0415884410306 0x173438a839f0e0e) (w 0x225c1b5865f0ce6 0xac445045bd803a 0x22222e6c797073a 0x9c40f647078406)) (q (w 0x14e4118878e83db 0x11bc3cb81150c16 0x88c16a83ff0812 0x1e7c1c684a9094e) (w 0x196429486890a7e 0xf8c1b584bd0e52 0x12fc00e82030bee 0x203a204c6110c1e))) (q (q (w 0x65c2de44bd8e3e 0xe0415583ad0b9a 0x17341b58675064e 0x14e638c8618897f) (w 0x1ca434483df0e0d 0x185a2dec01d0ce6 0x18241ef861903da 0x19cc1f541ed8b7a)) (q (w 0xf7c20443eb86d6 0x22041b581ed07d6 0xc9c1c082b10556 0x42431a41ed897e) (w 0x18242ee820301ae 0x187c0f683450ce6 0xe0642e85ea83db 0x1cfa1f5c1070bd5))))) (q (q (q (q (w 0x1ca434686171066 0x65c4394409803a 0xac43c38382897f 0x1f7a2dec797073a) (w 0x12f42f545cd844e 0x1a4420444bd803a 0x18440ec87548c6b 0xfac44d87970c6a)) (q (w 0xac42e686ef06d6 0x17360f683270706 0x1a44204c36b0811 0x17341bf87eb0c12) (w 0xe042fc45cd83da 0xdac394868d0c2e 0xe062e6868f003a 0xbbc39587230abd))) (q (q (w 0x12f430a80cd0402 0x1a3c30e85eb0c32 0xdac1c085bd003a 0xe0630481ed0b9a) (w 0x10243b886a70c29 0x1de432185dd03c2 0x1734347861d0c32 0x740f6838106fe)) (q (w 0xfac2b241e18c12 0x18241b581e1068a 0x7841a081ed0ef2 0x1174414851c8703) (w 0x4740a381b503ee 0x19a41ed83fb02ca 0x7406681fb08ee 0x8c41e1825882cb)))) (q (q (q (w 0x1f8405f853305aa 0x18643a6821f043a 0x39c04e809f02ca 0x434288852309ca) (w 0x17742f58615019a 0x7ec1a284770bf2 0xac41538609003a 0xe0c12d82990556)) (q (w 0x11dc193836b0b7a 0x1de41c081e103da 0x2760f681e10682 0x27e125812b0779) (w 0x161a05fc5390c3d 0x7438740cd8a0a 0x43608f818081cf 0x40207ec01d01f9))) (q (q (w 0x741974101803a 0x3fe00e80fe82cb 0xd6a081c01d0205 0x741ab41e1803a) (w 0x96600e833283db 0xcc212dc01d0669 0x741ae432f803a 0xafe00e82be8663)) (q (w 0x1a7a161c01d0585 0x742954333803a 0xd5e00e84e0866b 0x19621adc01d0b85) (w 0x742e2435d803a 0xf0e00e871c8703 0x1932204c01d09e1 0x743df44bd803a)))))) (q (q (q (q (q (w 0x139600e872a89c3 0x121a278c01d0b6d 0x7441b4487803a 0x10ce00e84328a0b) (w 0x221a288c01d0efd 0x74353452b803a 0x14c600e85308a73 0x1c9a2afc01d0d09)) (q (w 0x743624565803a 0x212c20f848a803b 0x155c1ae45b78db2 0x2b6056855e8b7b) (w 0x4722e1c54b04b1 0x3aa2e2c5c108f6 0xa9417545cd80a2 0x18d6186857e85d7))) (q (q (w 0x5ae3a4816b0e35 0x40c326c65710a1 0x14a42da838c8cb3 0x130c101885106ae) (w 0x1a1634488608ceb 0xdba017c267005d 0xb743f542678ab6 0x1c221b7c4110e92)) (q (w 0xb3a34fc26104ba 0x154c19844bb8976 0xbdc073455388aa 0xba4173876c8d4f) (w 0x1c1e06587248d8b 0xe1a384c1a50e49 0x1544198470f8a96 0x16162c2840e8aa3)))) (q (q (q (w 0x1f238cc2a70521 0xa9c404407d832e 0x126c3a686730f5e 0x1ed435b8441087a) (w 0x1ed420e874d067a 0x1c76348874d0ce6 0x54c00180750279 0x8b43a4873c827b)) (q (w 0x186a38fc7bd0d6e 0xf643b147098e12 0x110438d8443083a 0x6ec08e472390da) (w 0x1c22393c6730dba 0x1b7408e472981ae 0x1cae33984b50d9e 0x1d3432a817b0d41))) (q (q (w 0x1c9a32ac25d0452 0x602379c6910de6 0x47421c82c50276 0x12740dd86f3027a) (w 0x12cc380841f0e3a 0x19cc34383210f8e 0x195413e822d0652 0x197c07f42c58512)) (q (w 0xb1421b82cd00ba 0xc8441a80c90e02 0x195413e822d0ce6 0x1cf640e861a858b) (w 0x13a42bd83e7072a 0x185c1cf8615058a 0x1a1c14482690f8e 0x1c041ff83210652))))) (q (q (q (q (w 0x19cc32a827d045a 0x2b42ee42c58d22 0x1a441a486070cbe 0x20d406482c5045e) (w 0x195438e822d0642 0x2b63a6827d0ce6 0x208c19087d10629 0x195438e86870d92)) (q (w 0x1a443a680ad0ce6 0x21940bc8882815b 0xca4193884b0de6 0xdbc3a4841d045a) (w 0x1cbc1658723079e 0x1c7432a8691015a 0x6d408e42c58ce6 0x4ec432845d10f2))) (q (q (w 0xf3c1da83bb0746 0x54c0c043159096 0x10e41d98665000e 0x1cec22e845910f2) (w 0xdbe425867310ca 0x153428b81d10cd5 0x186c1db8387023e 0x8bc163836f0746)) (q (w 0x181c1e7884b062a 0x1bbc05686090e3a 0xca433982dd0fd6 0x1c021d9c6b70642) (w 0x168a274c673083e 0x1b3c08e4015802a 0x12741ed84370a9b 0x197c39444378ce6)))) (q (q (q (w 0x13a421b81d10c0e 0xca437780ad0c12 0x1a4438e82c50d6e 0xc841d9839f08b2) (w 0xb7435b87eb0652 0x1d343398691058a 0x9fc3f5874c858b 0xa5221bc2c50ce6)) (q (w 0x52274c75f100a 0x1ffc1c381af0152 0x5617b85470d4a 0x542be883107cd) (w 0xc422c861b072a 0xc841a382950bba 0x18c416e83190652 0x131c1348673093e))) (q (q (w 0x1c74303874d0d22 0xb1430a80ad0c12 0x13a421b8617073e 0x1a443a686ed086e) (w 0x2b432a871d0ce6 0x1bcc2594015858a 0x107411683291096 0x1d341d987490dda)) (q (w 0xb1432a86730d22 0x16c03e4015802a 0x65c0c0405b908e 0x16c017801900e6) (w 0x1ed43eb813d0ec2 0x1044106841d0692 0x20fc25986f31096 0x19cc395841f023a))))))))) (q (q (q (q (q (q (q (q (w 0x1a4400a874d10f6 0x54172874c8033 0x640cb83ac805f 0x563a68015005e) (w 0x1dd42a440198bf2 0x8d43b5874b07fe 0xb5c2e8402f872a 0xe24198831b0a5e)) (q (w 0x4740d6831d03de 0x161c0cb81910a6a 0xaf44158149081e 0x14fc2ab857b0b2a) (w 0x127c1d385730ada 0x10ac348848f0ce6 0xe5400c82710e9a 0xbf40d3855280b7))) (q (q (w 0x52c0a4858480fb 0x7dc3d983888153 0x160426f8557015b 0x1f4054882b0b06) (w 0x113a09ec271093e 0x15f42aa86a5063e 0x2a4345882b05ea 0x4f406d80d90996)) (q (w 0x127c02d82310472 0x643a6842b0ce6 0xc7c2cb405b872a 0x15f43528355035e) (w 0x52c05640a987ce 0x36403e40ad81b6 0xcc405481ec80fb 0x13542d2853305ea)))) (q (q (q (w 0x5c11880ad00fa 0x15bc2ab83a9074e 0x160c2be858109be 0x126c1ed805b07ce) (w 0x1074220843d077e 0xbc30387b50532 0x1d34339849f072a 0x641388691091e)) (q (w 0x1ed404e87ae805f 0x186c23b881d0b82 0x543398609005e 0x1272017c74d0d22) (w 0x1f4404c866504ca 0x16e23b84fd08b2 0x197c38480cb0bd5 0x181c259837b032e))) (q (q (w 0x74409f87b50e4e 0x10f4221849d083a 0x185430b802f00b6 0x19cc348874d073e) (w 0x1a1c402880c80fb 0xa4c255807c8133 0x8a4132825f0682 0xbc02d8099044e)) (q (w 0x543398617073e 0xbe30a874d0d22 0x2014153817307f5 0xbc3f5841110da) (w 0xbe3a686910ce6 0xc9c116825d1031 0x20bc09f87270966 0x1ed439b83a308ee))))) (q (q (q (q (w 0x1c6c3a48669083a 0x54339802f079e 0x1852017c74d0d22 0x641ff876b114e) (w 0x182430b833d0c0e 0x1bbc17387eb0e26 0xca422c861b002a 0x1d3401787570642)) (q (w 0x1d5c38086730d22 0x663a68673005e 0xc54126802106dd 0xc843f583a3073e) (w 0xb9c00c8329067a 0x1a4400a86730eae 0x1d3401782610dde 0x65437c811c8033))) (q (q (w 0x1d3434886730322 0x10fc24d87ae80b7 0x6417682ad00b6 0x1d3401786ef04c2) (w 0x5600a86730d22 0x660b0815b03ed 0x1e0a017c0070521 0x13b41c8405b8322)) (q (w 0xf64221407d857e 0xf640cb84428133 0x2b620f87c08153 0x36606b85510cb5) (w 0x110206dc3570f35 0x1a1c259413d8322 0x542d985ea82b7 0x6be20885d282c3)))) (q (q (q (w 0x7b61fa82a50e89 0xe9a0f7c4db0701 0x142c0a642398466 0x56401d829d04f2) (w 0x7e40fa83590662 0x166c2cc84df0aae 0x96a0fcc0d708aa 0x1974430424d8a96)) (q (w 0x40c15d825a84bf 0xb9422042798662 0xa563ae88508523 0xa7603780290101) (w 0xaf602b82e70105 0xe020ddc1bb0761 0xd5c2dc42c58d9a 0x109216bc4010982))) (q (q (w 0x952176c11b0906 0x14fc1ae42558386 0x5e60bc82cc85fb 0x12a218cc2710661) (w 0x52435643418d0a 0x3fc0fb8035001a 0x146c1ae84dd0812 0x18c03e435590c2)) (q (w 0x1f617e85a680c7 0xbf616a82d30a65 0xd6611a85c306b9 0x1bb21a0c2030681) (w 0xdbe16582cd04ba 0xd861b086e106c9 0x21821d3c1070b65 0xb141f643a9802a)))))) (q (q (q (q (q (w 0xe1c3028258858b 0xec606b860e870f 0x106a1d9c2a309e9 0xf0a207c117083e) (w 0x1a0c12c441b834a 0x1a043dc4425815e 0xfc40a944378d62 0x59e0c0804502ce)) (q (w 0x1c7a1f8c2830edd 0xc7c238444f8826 0x16d41018341094a 0x1bbc33d447186ae) (w 0xb3401381668957 0x1cc02c82910596 0x3fa013c2e5032e 0x74c0ea81ff1092))) (q (q (w 0x36c4298657016a 0x59e00a88510666 0x21540fa81fd09a1 0xf3443b40fb81f6) (w 0x1aac07d8409066a 0x3ee00a885109be 0xa36146815107f9 0x3ea0afc15f0765)) (q (w 0x754148c06500ce 0x87c110816703fe 0x59e00a83570a46 0x4d40e481e90439) (w 0x5321d9c015025e 0x2ac2b244c18a12 0x13b6144863289d3 0x120624e84810df5)))) (q (q (q (w 0xeb227ac2e30dc9 0x4242ee43ad8dde 0x142634d86148213 0x196a131c26305d5) (w 0xd1c0f342eb8c9a 0x46c21084791096 0xa9416641e7822e 0xbbc0b242a5859e)) (q (w 0x142e1bb850c868f 0xb3a095c12b0f29 0x143603b824704fa 0x8fa1edc3db0885) (w 0xc1c22e423f80e2 0x22641f5444388fa 0x152623b84588a5f 0x1ee22a8c3770f51))) (q (q (w 0x1a5445145538986 0x61e26381868aab 0x10da2b6c6eb0cc5 0x8a427a44378986) (w 0xe1e196838689eb 0x87a00ec4c70039 0x131429c421f802a 0x131e08d85b6898b)) (q (w 0xc521a0c4c30681 0x79c19b43158d8e 0x172a0f3c6d90e36 0xb2a158c4b30562) (w 0x147a19bc6330ff6 0x35c0314207840e 0x174415b86091066 0x11040a0843c80c7))))) (q (q (q (q (w 0x506369841303da 0x3b20f6c0ab0bb5 0x35c2fb416d82da 0xc6606b8318887b) (w 0x130e30484e90bb9 0x185a021c04301c5 0xa5a031c5f900c6 0x3bc1f5451f808e)) (q (w 0x18dc4084539820a 0x15ce34786190c3a 0x1da22bec1d90c59 0x5bc39d45818282) (w 0x7642a9458390ca 0xf9c40382be8b0b 0x161e0c58852857f 0x209204dc0bb0135))) (q (q (w 0x8d40b2459588fe 0xfd435a83fc8b2f 0xc9c377880a8b33 0x168e177832e8b37) (w 0x43e2f5810f0ba1 0xf6a147c28f0f25 0x11ec00d43db832a 0x11722ccc5990037)) (q (w 0x47423f81b90dce 0xe40ab850688ff 0x12d22d3c1f503e6 0x16ce3bc822d083a) (w 0xea2151c2a30cdd 0x16f41c445b78d12 0x16e60eb85da8713 0x9622dec19510b5)))) (q (q (q (w 0x142cf4237846e 0x1b64156871a84b3 0x113e115844e8b3f 0x26611686b70131) (w 0x21aa2e0c39d113d 0x19ec04e45d386fa 0x107425a8377054e 0xf4440c86a08c9b)) (q (w 0x1aa4326822d0482 0x50617f81408483 0x8b21e8c5510fd5 0xb0a326c7d90d3e) (w 0x1ddc3b442c38a7e 0xd241a646558822 0x1dc4116434d88ee 0x6bc334465d903e))) (q (q (w 0x185c28480228cc7 0x200c1ae40238c32 0xac623b82b08ccb 0x139e2a984e70c75) (w 0x13a31dc6b71139 0x16441408053008a 0x1e941fb404580da 0x14e2cf87b4809f)) (q (w 0x1f542d8843b02f1 0xa94116406d848a 0x22943b886ec82f3 0x1bbc04e82450592) (w 0x104c0ba8440854b 0x117a0bac2dd04fe 0x1fc407842c9861e 0x9140bc40f18356))))))) (q (q (q (q (q (q (w 0xebc049833a82f3 0xebe24d845908ba 0xe2630b83890bf1 0x112c21dc5a508e1) (w 0x8141f482d90fc2 0x137c28286cd0802 0x117e10182d710a2 0x10c221dc7e10875)) (q (w 0xb6422f844b044a 0x1b3426d820507d2 0xc7c42884df0a0a 0xd04150820305ae) (w 0x95c3ad42058802 0x10c40ea82a1040a 0x141426d855d0866 0xb5c18f88510a52))) (q (q (w 0x81620083410406 0x40407e80610799 0x1024044833080c3 0x2261ae855701a2) (w 0x2ac20481eb0395 0x6ba112c8510a2e 0x2cc13c41af8fe6 0x6bc436427985f2)) (q (w 0x91c03b82ce85f3 0x7ac19a42478512 0x10c600a8409052a 0x1c5a219c2270b91) (w 0xdec177836704d2 0xe4c3f2444b9132 0xcac191845c88bf 0x62c08588aa88e3)))) (q (q (q (w 0x125410c843489b7 0x1660cb80588a0b 0x186a158c2b10c35 0x118430d45438a86) (w 0x164605c860688c3 0x1cea2e4c6710c35 0x96430d466f813a 0x10d410c853084b3)) (q (w 0xd5c2c683c905aa 0x101c24842d5802a 0x5410d81dd03be 0x10d20eec5330fc2) (w 0x13820f7c01503de 0xf2600a82f708ca 0x9e2203c0d70b1d 0x74c2d340d181a2))) (q (q (w 0x6a13cc135034a 0xc2c30d401b873a 0x6a60d4861a8617 0x186a23dc47b0c35) (w 0x116430d445b88b6 0x117622e861a88b3 0x12221cec39d0c35 0x111c1d14489888e)) (q (w 0x115e22b861a8747 0x86a110c0150441 0x111c18b421b802a 0x11de23b861a862f) (w 0x125a23ec47d0c35 0x5424c4491802a 0x124e00a8492892f 0x186a24ac0150929))))) (q (q (q (q (w 0xc1c30d4305860a 0xc26184861a860f 0x186a188c3110c35 0x54217430f861e) (w 0x126600a84a8885f 0x129a252c0150949 0x11e430d44a7802a 0x87600a821c88f3)) (q (w 0xcca21ac0150869 0x111c1d04333802a 0x12a622386ca8743 0x186a19ac0150669) (w 0x123430d45318e76 0x14ce2238772891b 0x186a2c7c7870c35 0x541ab46418c82))) (q (q (w 0x19c600a885086af 0xd721adc01506b5 0x541c0435d802a 0x11ce00a84728703) (w 0x186a1e1c0150785 0x5420446738dea 0x1a063c2861a8813 0x186a149c4470525)) (q (w 0x111c3ce46838f96 0x1a3e223877c8d0b 0x186a348c7bb0c35 0x20b430d456b8ad6) (w 0x12f600a84bc8d2b 0x186a270c01509c1 0x138c30d44fd89fa 0xe2e223838a89c7)))) (q (q (q (w 0x186a2e5c5cb0c35 0x20bc30d469b8f12 0xf1e1e3861a8d3f 0x218a35ac7c30c35) (w 0x5441d46cb802a 0x164e2c9861a8d9b 0x214a245c4470915 0x21c430d46e1802a)) (q (w 0xc4e189861a8dcb 0x186a35fc6bf0c35 0x213430d46e79026 0x144600a85108de7) (w 0x15b2295c0150a55 0x542b2456d888e 0x154622385508acb 0x186a37ac89f0c35))) (q (q (w 0x1d6430d409d813a 0x39e00a80e68df7 0x1a9a263c447098d 0x5406d46a7802a) (w 0x1c2643e861a81b7 0x186a2e2c5c50c35 0x541d345498a92 0x106e00a841a874f)) (q (w 0x13a21aac01506a9 0x14f430d44e9802a 0xd6600a83588a7b 0x1f2162c0150589) (w 0x5432c407d802a 0x79e0f3861a8cb3 0x97a285c4470a15 0x110c30d425f802a)))))) (q (q (q (q (q (w 0x81e00a82068887 0x186a38bc7e70c35 0x165430d45838b06 0x161e00a85868b2b) (w 0xbaa14ac0150529 0xa3c30d42eb802a 0x130e00a84c2851f 0x186a23fc47f0c35)) (q (w 0xa9430d45998b32 0x906120861a854b 0x186a2e9c5d30c35 0xb2430d434d869a) (w 0x17062e0861a8593 0xe2232ec65d0c35 0x541024389802a 0x10ee00a843a840b))) (q (q (w 0x199600a84470cc9 0x186a1e8c44707a1 0x5411243af875e 0x22600a8088844b) (w 0x186a223c86f0c35 0x54282447188e2 0x1416427861a802b 0x186a337c66f0c35)) (q (w 0x55c10f401b8036 0x71426881ff03e2 0x137c29481d503a6 0x87e0eb829483e3) (w 0x64e0c9818f0239 0x12d4259841d0909 0x186e3448498890b 0x23604680e301dd)))) (q (q (q (w 0xcd2077c3c10e69 0x19c081471d834a 0x92c09483ba8e3f 0xd3e113834e8e47) (w 0xa4a381c7030d09 0x1b82149c7130642 0xddc342472783f6 0x1292115c22b0506)) (q (w 0xa8e23287dd0546 0x1ffc342c54706b5 0x1cae062807a8e53 0x117239dc1690425) (w 0xbbc22c473f833a 0x1d2e14186fa8e8b 0x6aa17cc1fb05f1 0x107c02d474d8372))) (q (q (w 0x3242b1405b8d0e 0x181c056810f06ce 0x1adc3ab808b0df6 0x12d40b487830dba) (w 0x195c20f867300b6 0xba43e2408b8ce2 0xba624d843e821f 0x10fc02d849b0e21)) (q (w 0x107c02d84b502d2 0x107c256868e80b7 0x22c02d838b02d2 0x11140b4838a80b7) (w 0xc9c1a5822d04ca 0x12a4388841f0dde 0x193c1c1408b8236 0x99436d858a84cb))))) (q (q (q (q (w 0x12d402d865f0332 0x22c20f84b108fa 0x66610783ea8117 0x15141ef408b8116) (w 0x274152847d0d6e 0x107c1c584b50962 0x22e02d808b0332 0x2b2087c3d9021d)) (q (w 0x197c20f810f0ef2 0x1b62045c08b07d6 0x644264410f8322 0x179c10082948333) (w 0x15dc12a831c84cb 0x75427b84d70b42 0x1f6c220425583a6 0x107c0c8851305d2))) (q (q (w 0x586277816085d3 0x1b42087c41f021d 0x87429185190bd2 0x43c1c581fb09de) (w 0x22c174805b0332 0x1254293821c821f 0xefc30e82e983b2 0xd2e045841f087e)) (q (w 0x1bbc20f86dd0b95 0x43c1a585830717 0x17a4392434b8322 0x103c152860709de) (w 0xe0c191845d033a 0x16c0b484410556 0x1f3420f84af0332 0x22c087834b08c6)))) (q (q (q (w 0x107c1c584ae8117 0x43c1a584630116 0xe0c155813c8117 0x7ec25a84b10656) (w 0x107c02d81990116 0x72c00981c880b7 0x22e05e80088027 0x197c11681970d41)) (q (w 0x43e1f5837f06fa 0x164a09ec25d0b5d 0x15ac2a186f50126 0x726231873e8127) (w 0xc8e20887990d69 0x1bbc2cd86691101 0x8e612b82388657 0x87212bc6a506b5))) (q (q (w 0x14a410d421d83b2 0x334205421b8ce2 0x128c12f40cd872e 0x69417b852b0d4e) (w 0xe0e2db86e28697 0x3aa1c5c685065d 0xd72020c0410096 0x4442e6424d849a)) (q (w 0x29c1c586068223 0x764218438b85de 0x41402083ea872f 0xd6c0d286e88083) (w 0xce619c838a87b3 0xf9a0a0c7b10281 0xddc1a6438b817e 0x1b8418f81b087bf)))))))) (q (q (q (q (q (q (q (w 0x6c616b8383052a 0x67419782ef0b91 0x2bc1ae83350a96 0x9e43a140af8bba) (w 0xbe2205c2030aa6 0x764110821d0306 0xe743d8865c85f3 0xa243ec885e881f)) (q (w 0xbfc32e441f848a 0x1fa4347443f873a 0xe0224ac4110fd6 0xc4436f449b8ae2) (w 0xe7404944a38b82 0xdce1b984f2895b 0x1412264c3070e2d 0xc2438b44f7881e))) (q (q (w 0x14163ab84408613 0xca6194837d096d 0xdf62ee80ab0811 0x144e0c5810b01b5) (w 0x1d9c14488a90e59 0xd9c41180e08a33 0x8b418186c881c3 0x15162b286088a4f)) (q (w 0x15ae1ce86eb0cb9 0x4722bbc39d013d 0x18722c5c14f024e 0x31c08284ef003a) (w 0x53c08e81450286 0x6a4047858b0a7a 0x241a7830f08c2 0x9fc14382a70cde)))) (q (q (q (w 0x197436984170d02 0x23e2bb839d0ad6 0xe74187873d0919 0x31c0a88008818f) (w 0xe7432e86d30aee 0x19740a886d2818f 0x5f429e4143873a 0x50c004830f075e)) (q (w 0x19743698577018e 0x143a047c08f073a 0xf1424940c7814e 0x160432a86ba8287) (w 0x72c27580fc828b 0x53e1eb872281fb 0x193432882ab0fd9 0x2442a18259073e))) (q (q (w 0x134a048c097012a 0x1d040e7883d0246 0xd4c2cb40958172 0x9fe05c8728812f) (w 0x72632581c90669 0x12d2187c0cb0a21 0xc0c19b86cf0422 0x37c31986c90d0e)) (q (w 0xc14585ad0092 0x324295421180ea 0xc0e06f82110d2e 0x4b421484390301) (w 0x11c40d581190236 0xaac1cf838507f6 0x84418186fb0126 0x1c001804901be))))) (q (q (q (q (w 0x1d414585ad0596 0x46603a828b0412 0x181c05c855f0c0d 0x4641458821045e) (w 0x82406f83eb0192 0x2203ac28b00ea 0x179208cc075108a 0x126c39a411b8c86)) (q (w 0x124422681ca825b 0x118c3a241ab83b2 0x1fda0e5c6450b2e 0xe40fa420984e6) (w 0x71420441f583e6 0x1a9412a42118d96 0x36c1ca81ff0ae2 0x22ac370838106b6))) (q (q (w 0x181a139c627090e 0xd4283428b8a1e 0xcde1a286068607 0xf1a1a9c72d0231) (w 0xb0c1ae4381873a 0x54443f42c3846a 0xf3c26383dc82a3 0xebe05580fc870b)) (q (w 0x8721e2c03500d1 0x12121eec6d10cce 0x63221cc20d0ef2 0x19840fe81ff025e) (w 0x197a226c21d090e 0x2ec045418f831e 0xc9618683248117 0x1dba12fc1a504bd)))) (q (q (q (w 0x1eb43a54471850a 0x2041578078890b 0x15c037807a8923 0x190c1f5865f0052) (w 0x422037c109020a 0x7ba014c65f0052 0x124430a81830782 0xb4408280210496)) (q (w 0x190c1a2861d0052 0x42419f87570c32 0x422010c06f0cbe 0x8640f7449b8f1a) (w 0xb440f7c3c1098a 0x1d5c30c83450c3a 0x1bc32f8109067e 0xe4c41982be896b))) (q (q (w 0x17400f83e10772 0x1cec1098491022e 0x3ac30b80a30802 0x41418b80e3011e) (w 0x9841f5802905a2 0xb8c2fc82af068a 0x197c19f87570c32 0x12d430a80030c3e)) (q (w 0x1bc37782ad095e 0x190c010849b000a 0x138200fc109017a 0x7c37d846508be) (w 0x12bc30f84b50c2a 0x1bbc010849b05de 0xab431883450c3a 0x42419f87570c86)))))) (q (q (q (q (q (w 0x124a00fc06f0cbe 0xee41df83570b52 0x4241a2861d0252 0x1854125833b08ae) (w 0x1224107811d09ca 0x7c23181bf0dfa 0xd1430e80bd07d6 0x42419f87570c32)) (q (w 0x97a00fc06f0cbe 0x1854125849b05de 0x12e430f846503de 0x28c04686fb0952) (w 0xab430c801f01e6 0x18743ab8631055e 0x1bbc1a2833f0c86 0xb4408483eb0cbe))) (q (q (w 0xe082800300de 0x7e18680dd06c5 0xc00f85f50011 0xde4321402187d6) (w 0xfac01081090053 0x374297861e8043 0x1e2037c3eb061a 0x294116802d0326)) (q (w 0x10402382850146 0x187c004837b00a2 0x424001810500de 0xb6010865f07d6) (w 0x11e08482850c85 0xa407681b502d9 0x24050830d0136 0x4240018105008e)))) (q (q (q (w 0x22014c49f07d6 0xb401480df01ba 0x8600183eb0042 0x13c2014c70b0459) (w 0x85c38e402d8406 0x29408840478a56 0x16342da81dc80df 0xb54237846d0a46)) (q (w 0x18740ec864b06ae 0x26e1018109068a 0x192a052c61f0c32 0x187405281d90d86) (w 0x197c3ab86ef068a 0x190c1568299067e 0x1342052c5f90212 0xb7c32f40bd8312))) (q (q (w 0x1862052c0a50212 0x6fc164861f0af2 0x63c046811d041a 0xe7c134802b032e) (w 0x1ec03f836f0c2e 0x2403988170c7e 0x840018105008a 0x8b402b861d0c2a)) (q (w 0x29432f8343067e 0x1292022c10907d6 0x1112046c4650406 0x13941df8619032e) (w 0x119432f80a50926 0x18742da808d07fe 0x18541ab85a90c3e 0x147c0c9807e81bb))))) (q (q (q (q (w 0xffc3e982b5041a 0x185c1ca827107ce 0x15c2fc8609020a 0x14ca071c3eb0cbe) (w 0x190c3bc80e3082e 0x15ec06e833f0686 0x841f586150752 0x3760848045014a)) (q (w 0xb0205dc0bb04b1 0x186426280e38432 0xa1c15a83ff0826 0x3b630e83570b1a) (w 0x190c07683190c2d 0x14430a835d0aae 0x29412782ef0cbe 0x17e40108609013a))) (q (q (w 0x11408480bb0012 0x3b606e83eb0006 0x28c06081930105 0x10c43a408380a2) (w 0x144076808301d6 0xc082865f0012 0x8404e83eb014a 0x11408480dd0176)) (q (w 0x1141a28108808b 0x18640cb83ac808b 0x187c25585f90136 0x8b414c82a70107) (w 0x26e022833f0ef2 0xcc41f3831b0601 0xea42ab857b03c2 0x9c415a83ff06ba)))) (q (q (q (w 0xe942e08617052e 0x18240648085000e 0x1fe40fd852b0bf2 0x15c07580f30192) (w 0xcb41a1822d0136 0xcfc0528021020a 0xfac32f80a1008a 0x3cc021872a810b)) (q (w 0x197c1f581050a72 0xa64041865e8087 0x1de4376833f045a 0x29402183eb0686) (w 0x240288021008a 0x197c1f58003010a 0x21403580088087 0x108a035c65f0006))) (q (q (w 0x23c02082b5032e 0x197c1f58051013a 0xffc2db808c8137 0x14402082b48143) (w 0x20a020c65f07d6 0x26c05080410dda 0x3140b488590c3e 0x1ec03f802b0186)) (q (w 0xa64021806b02f2 0x24116861d00a2 0xd0c1a283eb0cbe 0xc0828085067e) (w 0x42402280a50042 0x8620b85308007 0x1302020c67d0675 0x19c40a404389a6))))))) (q (q (q (q (q (q (w 0x3c00884bc808b 0x1ae111827680a3 0x171a03dc1a5039d 0x80c10f40838726) (w 0x26e1bd85ea810b 0xcba050c39d0289 0x16ac26c85470356 0x18541ac85f88147)) (q (w 0x4942698502814b 0x30606b86088177 0x1ac4061c21504f1 0x125c324866a818b) (w 0xf3c02c40dd877e 0x1ee05c807a80b3 0x17e405c80c502cd 0x19c428b83a90a36))) (q (q (w 0xd5c291840a818b 0x184a075c3a90a36 0x9fc30340ed8fde 0x181c05c84088223) (w 0x80c0d841178bd2 0x4a630c861f0c2e 0x8120b4c1970a09 0x11d4009416d8876)) (q (w 0xe6c26a85688027 0x19c4294816082f3 0x15320c9c3eb031f 0xdfc3f541ab815a) (w 0x6ae20885bd0356 0xe4430e81a50899 0xd7426e842b0182 0x6c633885170a52)))) (q (q (q (w 0x6fe30e85850c3d 0x2341e480190199 0x185c13581ab0c3e 0xbdc06b83190662) (w 0xc30386090c3a 0x64c21583a50362 0xea4344868d0a36 0x7ec2e985b28033)) (q (w 0x18742e8821d097e 0x13740c980c10722 0x64338852906ba 0x19c429481be811b) (w 0x209a046c08d019b 0x9c41e9819b0ea6 0x16540568617023a 0x197c15b810f0142))) (q (q (w 0x732050c3a90af6 0x133c101821b0a02 0x196438f806509de 0x19c428b80d70172) (w 0x13741d4868d01a2 0xc303835d0a96 0xba0d8c3a50357 0x51c18986e70da6)) (q (w 0xbe2038511033a 0x23405081b10c3d 0x6630480190326 0x181a046c12f0025) (w 0x28605380b9011e 0x1802063c05d018d 0x1bb4255419385f2 0x64c08884950f32))))) (q (q (q (q (w 0x64e33885290032 0x7fc097814b01f5 0x121c20d866b016a 0x22342b282eb07ba) (w 0x145c21e86010bfa 0x190c1be41b18ce2 0x1b444a82dd0182 0x64c0d883a30222)) (q (w 0x1614301406d8032 0x31c17541938c02 0x64c063c1110aca 0x6403686710a52) (w 0x2b42ca811c80db 0x174c12086068223 0xa5421881fb0172 0x64036888d04ca))) (q (q (w 0x7763d187788327 0x1aa423f816f0e01 0x22520b7c2dd0d6e 0x1a4c0b782cd02f6) (w 0x91415287a3081e 0x240d4869a82df 0x941468739023a 0x45a012c39d0b7a)) (q (w 0x1b40c9816f03ba 0xb3420e881a82f7 0x65444241a98e8e 0x64c0b7811683df) (w 0x2b408e420f80da 0x8f40f7820f0872 0x64c012817b0352 0x152c1a3417b80da)))) (q (q (q (w 0x1c078851d08ba 0x54c024803f03ee 0x8bc1638181028e 0x7ec29081270d26) (w 0x2b42e984af023a 0x11f408b81dd0872 0x35c0bd82e10d6e 0x64c012816f0c0e)) (q (w 0x223414a400780da 0x1c00c86030406 0xbbc045857e804b 0xa04134805d01b2) (w 0x1cc433d82cd069e 0x139c30f403f848a 0xc14359857f014e 0xfc16e86b70c86))) (q (q (w 0x94003806d081e 0x76405c84e6804b 0x181c003861f0c3a 0x47c06e4007804a) (w 0x1822012c5b10faa 0x9c2fc4007800e 0x1e003865f0032 0x121c032818901f5)) (q (w 0x3f40ff80b505d6 0x187430c81a507ba 0x1c06b85f909de 0x6630480c70c12) (w 0x181c06080b9008d 0x186200cc0190006 0x7f405e403f800e 0xa5406d885503fe)))))) (q (q (q (q (q (w 0xbac2b2806509de 0xfe30485f9007e 0xa2a024c8170cb9 0x159402e80a70172) (w 0x143a036c03f05d6 0x29c30285cf00e6 0x183c0ec84310a26 0x1c01f806d0c22)) (q (w 0x47c0028446800f 0x145c0ce88390626 0xe742778671066a 0xc30380b90032) (w 0xe643c8403f800e 0xc6c2b3855b06e2 0x6ac03284d309aa 0x34432c871f0632))) (q (q (w 0x17e406086170712 0x181c05c83eb01ca 0x155c2a586710cae 0xc1d4857b06ba) (w 0x2f60c1885680db 0xfc00c83a500d9 0x197a01fc609000e 0x1c01f80190092)) (q (w 0xb141c984608093 0x3540a5827505de 0x3c1ae855700d2 0x145c0ce81a31072) (w 0x185c32c8671066a 0x42c30480c109de 0x12400186070172 0x64003803f056e)))) (q (q (q (w 0x6642a8060800f 0x187430f84ef0cfd 0x4a01fc00707a2 0x4e0ff81fd0312) (w 0x13bc0d2821d02ce 0xd5c33885230a2e 0xfc30c861d0bf2 0x10fc003403f874a)) (q (w 0x6241484049807e 0x1860b38333030a 0xfc02486190142 0x2e4051403f8bf2) (w 0x10dc33b85ea8093 0x12ac30380b90e0e 0x13bc0d287f50232 0x1b6003803f0512))) (q (q (w 0xe7439c84a30011 0x1c01f807500da 0x1b605c8396807f 0x43c30f82030fb9) (w 0x19d430f40a186d6 0xdac3d6837b04a6 0x2e438e40a387d6 0xc30384ef018f)) (q (w 0x2206ac03f01a3 0x1f3c32082431086 0xc441af86810eca 0x1eb41ba837b091a) (w 0x194a06cc39d07d6 0xbbc126822f0256 0x2427b80b90702 0x1c06c878b0d22))))) (q (q (q (q (w 0xfc00183eb0c0e 0x33201fc0d5073a 0x336003818f06f6 0xfac1bd802d0c3d) (w 0x1c1b580cd0c3a 0x17c40d286d4805b 0x15442df8712819b 0x1c0df83a30f02)) (q (w 0xfc1ab8523005a 0x6fc2a8829281ab 0x1c1ab852301aa 0x232016c02d007e) (w 0x23633581ff03fa 0x15f40d28487043a 0xd6c26c83570a46 0x694009821c81ab))) (q (q (w 0x187406a84ef090e 0xd5c1ad852309b2 0x4e06883a5005a 0x1ce405386350011) (w 0x1d42d8811f039e 0x3560a481f2805b 0x3c0ea80fb03fe 0x158c1c7874101a6)) (q (w 0x137c016860700f6 0x19c40d284dd09b2 0x1c314835d06b6 0x92016c03f0746) (w 0x124303402583b2 0xb41ad83a3004a 0x4e0688013007e 0xe9a012c0270cbd)))) (q (q (q (w 0x148c06582010422 0x1a4c088402d86ae 0x1554004404986f6 0x366185837b0d22) (w 0x12606c824b0091 0x181a06cc0b50201 0x12430f40dd8b26 0x2e42f582030c0e)) (q (w 0x13bc218802d052a 0x126009803f000e 0x24c26983930411 0x181c2bd81fd022a) (w 0x6140c480b50162 0x18403683a9052a 0x17e4277861902ce 0xfc00380490c2e))) (q (q (w 0x472024c61d0026 0x6642ca875703de 0x197c1f5810f0886 0xfa41c9845a81cb) (w 0x524103840508c6 0x187c2ae812f031a 0x148c085842b01ca 0xea42bd83570b6a)) (q (w 0x2e419a819f033a 0x181c1ad84d91072 0xf2c24b40e58006 0x196438f80650d56) (w 0xd5c2d481ff03d6 0x3c619a835d09ba 0x134427d82370249 0x152c10d81850312)))))))))) (q (q (q (q (w 0x39430c80f106ba 0xcd426c819f1072 0x17e405c84ef06b6 0x12400186070c2e) (w 0x4c01f8007074a 0x29c0e440498c3a 0x39618581d90afe 0x124072806d0c0d)) (q (w 0x1b600380130c3a 0xe4c22182690715 0x47c1de82e3059e 0x73412486a300e2) (w 0x67426c857b0012 0xcd41ad83a90d22 0x13bc01286190146 0xfac32f86170172))) (q (q (w 0x1d403680030c0e 0x4c01f861d0092 0x1142044007800e 0xe2430440138666) (w 0x126100830e808b 0x512036c0c90a21 0x1c600383a107a2 0x1132072c1b10bed)) (q (w 0x394060861d0722 0x13741ab8523034a 0x3961ad84d906ba 0x48c10480b10d59) (w 0x10c40fe81ff0242 0x222c10e8661072a 0x148c06685ed0bde 0x137c1ad84d906ae)))) (q (q (q (w 0x3c601681a50ce2 0x87435783950c45 0x118c25981fb052a 0x1c4c177845508a6) (w 0xd6c35283570a46 0xdec07885e681fb 0x15440d2802d01fa 0x1c41d4857b01ca)) (q (w 0x1faa038c42b000e 0x1c400383a10f62 0x3c6378852681cb 0x148c07d818700d1) (w 0x14405881490296 0xbac2b2841b06ae 0x30430b861d0c2a 0x1c415b80070c12))) (q (q (w 0x6dc1b3405181ca 0x4ca07ec0c90196 0x15d429b822f00d6 0xdc2658001059e) (w 0x3fc05b80b300ba 0x3c430380fd0812 0xd4415b842b04d2 0xd6c2b7835d09ba)) (w 0x3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,344406966280462052203692666599231495692320),(1,1761313),(3,2031847),(9,224855429742614),(10,931042135182645058132087799841),(12,1752057487357517834),(13,1121525515335147634),(14,1139531660124422176),(15,8117553798961654112403),(16,9335174026811630264434),(17,109417084915129658790273098),(18,16174932001),(19,16174932113),(20,968390482211733654),(22,262173),(23,3501536899980256258043176708946773079834984474),(30,544755279439118144216088346768),(31,16644923623),(32,968387732626915470),(33,3910907925650737283078),(34,1053962173397303322),(35,63224133402646),(36,344093),(39,9298240006267967348906),(40,9335169526510402822176),(41,1121528813870309552),(42,76472675437228434505547921),(44,1121528813870243985),(45,16980517037),(48,62127708831766),(49,8634058124474198917152),(52,2877773149089082458118),(54,10402365482),(55,66498779098929819039178891),(56,9335169526509597515808),(58,14698537099),(61,170432020537382),(62,3948067152569081397327),(65,1612416774937829446),(66,8388870169),(68,50032745381907),(69,118207768879242),(70,93695994230671415091544113),(71,1058472920454709362),(72,69521315270104604231188594),(73,124259512541298),(74,767558189237580618183309672458),(75,103366958025214777568649291),(76,9187564032779678744752),(77,139103053766684),(78,995415378846400626),(79,127008761372807),(80,14020610985033611501601),(81,995415922293219361),(82,126457662332950),(84,1121528812326690961),(86,1139543211641249949),(87,9335173981174783205432),(93,3763315956463528132614),(94,91268994965547),(95,138554573144173),(96,1785883),(97,1414193512026939441),(98,927804752271171616),(99,7718232120),(102,1414266632906145907),(104,16643940385),(106,1414189110893363245),(108,157232310370311),(109,3758489632),(110,986372990856740950),(112,990912328102019210),(113,111225640025577860217905185),(114,9335169526511543672864),(115,50583642456090),(117,68727195123744),(118,10552672637123050528800),(119,108203325485551235583762470),(125,1623493640064728121350),(126,9335169514414701215771),(127,157232310468622),(129,157231907782670),(132,1245217),(134,96768432914471),(135,139104395960353),(138,222104838832168),(139,119861130002464),(140,1058466873409659014),(141,1135025317288575000),(148,9298240005711097380896),(150,517972787999858726),(158,15503794342),(160,1085496717980836020),(161,1693419988130259017),(162,9335137998015014060238),(167,1121523315238051975),(168,129758144454795),(173,1139544860841803964),(175,33853944816850376856051752),(176,175938504720416),(177,98967926169768),(178,188022327492678),(179,5301993504),(180,132506990575761),(181,1121528813870252205),(182,37783359595007339177795636),(184,138554573168781),(186,132506923425997),(188,4206335084793312657414),(198,4132304886632550826000),(215,9335137998013872963760),(220,139102986346675),(221,136904768463029),(229,7627032830268672713277070407032911),(237,98416425255046),(240,1558296054712582170),(242,1121530463137374361),(243,623997044324487282061497999474),(246,119856968712215),(248,15976627795826120540183),(250,172627352502283),(252,34760528465067011962683442),(258,4612226512512260407344),(259,1711436585663029293),(260,1630361895557521419),(261,1441220608355901472),(264,32989174300698),(270,175929981108256),(272,175925618933792),(274,33538863005721),(277,9335110967620351402099),(284,13208332681419567013961),(287,1085481323139833991),(291,1058466323385409671),(296,1049465171377447046),(298,61484056214735868180431193447038656556),(299,371),(301,1540278906820018198),(305,1080992017700995275),(307,15052962048396000591900),(313,72544182771079783263895584),(326,129207784562827),(327,8670956121169920614514),(330,4026990624),(334,7674638256168789745799),(335,13429788193594314154028),(337,7707625170971705306018316785516572),(344,1139547608681250930),(345,12322888959833724805134),(350,72845344589573134576918664),(353,463918595677175822),(354,58830449360938),(362,544997682620997665),(363,563013732679901244),(364,8389017642),(369,116562259992721),(372,544999333566054432),(373,6107168782),(374,9335174029561348718773),(377,34759827421229969580310534),(382,1837530776011939919),(383,1085496717980950733),(385,3910943954999190028303),(387,120410819158130),(388,1121520566324584562),(389,120410953375858),(392,120410684416114),(394,626472924513770032253898473670),(396,1558304301049856079),(398,921139219441970303187357696050),(401,9335174030111171895410),(402,8670956121173276205203),(404,1139540462392541341),(405,1085496718383620314),(408,1558295504352788506),(409,2147663886),(411,16711360598),(412,1728663),(416,8389492828),(420,16711778457),(421,563013181447528474),(422,76473745564587181741637746),(425,1058466873409667279),(426,32340979518189348573102098),(427,413),(428,56630687948822),(429,420),(430,428),(432,990912328638890130),(438,138553096110173),(441,626472924366164547869290889416),(449,563012083009683516),(450,76171514199764861501964403),(451,1540350927046369350),(454,940931148534689195368192213052),(455,157236001505294),(462,129208120270962),(464,15436898419),(465,15705333875),(468,416),(471,252229069071138841),(472,131956025983003),(473,11807312349999518785568),(481,3355787290),(482,2877885740179345498118),(483,124258907996274),(486,26105569286),(492,7718322258),(493,136905372598441),(495,76473745564589931191795826),(501,1277985),(504,8670956115675248304282),(508,1058470171139219629),(515,172631714914354),(516,2147696662),(518,61147003124512628533347499552801423432),(522,8523413693231168536710),(524,139103993348269),(525,7717863450),(527,8892389116448727556303),(528,1121528812594897041),(530,517961790601494553),(535,1657386792527921232),(536,3758358550),(537,9335169526511208890573),(538,1657386792259289136),(541,37783359595007339177345073),(549,61484137663792735386492122205717807131),(551,9187564045424532250829),(556,134155586912370),(560,124258908258418),(568,8080597252170094690443),(569,113652751979878864227467348),(571,139104933027954),(572,136905641074802),(573,136905640812658),(574,139104664330354),(575,76472675576862014193336434),(576,9335174025161289031864),(578,71032472544650382047158386),(579,8120565792),(581,138554908246131),(587,206716307046456),(588,1711436585126035516),(594,1711436585663037500),(595,1711436585662906428),(598,1058472920723677298),(605,8634058125027579117706),(607,132506654941329),(609,14630977568),(610,66528037625912),(612,1121520566727778418),(613,213856219643910),(614,8486466158039661658246),(616,213308745809960),(617,222652312666118),(618,224851335921670),(619,224853617901608),(620,3449143),(621,8389533713),(622,3514655),(623,3547451),(624,63779392733266),(625,71032952232058840738758770),(628,6107168793),(630,1058466322848489614),(631,2031673),(632,563016481593065532),(633,76473745650166570851860680),(634,1040445326866129038),(636,61479310120983581885907971940762877992),(638,1139547610090455154),(639,3186987),(644,128658296430691),(645,9335038907277064642675),(646,986406529787338887),(647,1040449725315334286),(648,4026875930),(649,7583760401),(651,3547447),(652,76171182131347190535807111),(661,7718010906),(662,9335174030110903369933),(663,1139531116342100001),(666,3252597),(668,990895282450432033),(671,3514703),(674,14629994518),(676,1139547610090717298),(677,3514711),(679,1139543212648366256),(680,9335169526510470668403),(681,175930249510944),(683,3514715),(686,175930249510960),(688,3285347),(689,157236001505306),(690,6107168790),(694,8670987648570161209459),(695,3449191),(697,1693489815441162356),(701,3416427),(705,1139547609687761010),(706,175930250043424),(707,62126433763345),(711,1139534964968824946),(712,1753111),(713,986406526230118514),(714,1139531664151781490),(716,9187537018878160076914),(717,132506722214088),(719,1121528813870227632),(721,188030649032726),(723,94904587819736584939773992),(732,119856968712249),(733,129204025663563),(734,1139543212648358057),(737,235851083202582),(738,616562451916671906465533198450),(740,1139547609016713330),(748,10201260055),(781,1878069771338743868),(795,136354877808745),(796,13208413754460270542886),(797,614091105900292572029103235270),(798,1058459725644046478),(799,113813212446865),(801,14430077081),(802,1693419988130340967),(803,126458467762203),(806,129207314800844),(811,3547423),(813,157236269940750),(814,129208120082546),(815,1179681),(816,170432422887462),(817,9335137998015416565948),(818,119861129666582),(820,1139543212648366288),(821,170432020283430),(822,191870416814152),(824,432),(826,563016481458847816),(828,3099395317540793450536),(833,1139547609620996210),(835,139103053766856),(837,213310893555784),(840,990912325082046578),(842,8671010163818982113394),(843,16912711741),(844,117112015798416),(846,1121528813870399654),(847,1139547610493157490),(850,3449203),(856,170432020283414),(857,16644243513),(859,132505379938511),(860,129207784136843),(862,1139543212648317098),(863,1139547610694869106),(864,1761337),(866,76473745654671269923790993),(867,1139544862318485724),(868,1139531116342493384),(869,4026941466),(870,21475328025),(871,139104060407989),(873,129207784546474),(875,13355960682153647882282),(879,1058466323049865370),(880,4026925088),(882,9335174000970690699378),(883,1058472919582457970),(885,1139539913509396685),(889,1121525515335049330),(891,1139544862318485692),(892,1139547610761887925),(893,990912328974811250),(895,139104060407869),(897,990912328907702387),(898,117661570228358),(900,76473745587107379573063794),(901,118211594494102),(902,8486488679886492393677),(903,1932107468168159302),(905,8634067138824709456076),(906,76171514199766513923891408),(908,995415378242396298),(909,1121528813870252208),(911,1288072925882269703),(912,1139539913509298381),(915,12683968544),(919,8486466158589753508040),(921,13208413754460270772294),(923,1044962122311319758),(924,127008761307271),(928,170430141235250),(932,1121528814205984976),(934,139102986330258),(935,9298244509318241714317),(936,9335151511563212128460),(939,132505379938449),(946,9298240006267967611082),(950,9335174027361318961352),(956,139103053611165),(957,1010267275345448851108805279782),(968,1630361895557636173),(976,136904701657257),(979,1135039612953878729),(981,1139539913106604205),(983,1139544862318362829),(986,16711868620),(987,1121523315976560841),(996,130306826453197),(1005,139104597410001),(1008,224857711607857),(1009,1058466322848104590),(1013,139104396075212),(1015,157236270391328),(1017,1139543212648112304),(1018,127007486197895),(1022,936862535436583047),(1024,9298240006267967209642),(1034,27447746566),(1041,120960977551507),(1042,1139544860908757149),(1043,127558852821161),(1049,119860592730187),(1056,8744693534779314937998),(1060,234211372563652614),(1061,1121530463808970936),(1066,26105536522),(1068,139100905865373),(1075,1139543212782420168),(1076,14161445043),(1078,1139543212648169648),(1083,213309081354280),(1093,136349911293980),(1095,1666395090623094871),(1096,10552672637123050078222),(1097,138553095847963),(1100,1139531116342124698),(1101,76473708761179823500034248),(1107,9187564043226314358990),(1109,8389001248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2332797,get4 s2332797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2332797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9541bd86ff0529 0xf9c0a483ff019a 0x137c2bd8001058a 0x19c41d4856f0d4a) (w 0x188c314839506b6 0x1544215849f000e 0x32c22585ea8003 0x60c086406b8192)) (q (w 0x16c243866b02a6 0x1ac07f805d09de 0x137426c86a50af6 0x185c1ae835b0752) (w 0x14403a80010a12 0x6003807101ca 0x11a40c281890605 0xbac2b984870836))) (q (q (w 0x1824060861d0c32 0x400383570b52 0x19407f405187c6 0x7f42688855079a) (w 0x6140c480b5052a 0x18040b380610186 0x137c1ae84dd0c5a 0x51c20d40718ce2)) (q (w 0x1c414483fd01fa 0x10ba038c3e30742 0x12dc3f083ff05fa 0x118c234846703f6) (w 0x15cc243821d06f6 0x18541e085f902c2 0x430c805100e2 0xd5c2d4858d0a46)))) (q (q (q (w 0xdec1a940cd800e 0x10bc02482d10bd6 0xfd41fe83ff028e 0xf042c680cd0512) (w 0x1c430a861906ae 0x14400080070742 0x9a404480688093 0xadc25d82cf0062)) (q (w 0xbd4345403180ba 0x8c43c880890996 0x11441982090632 0x18241ae85570bf2) (w 0x13bc28940518c2e 0x8bc00b80510062 0x186439982eb01de 0x30430b861d0c2a))) (q (q (w 0xd6c2b785090c12 0x402483a90af6 0x2f41f64017800e 0x17e415c82bb086a) (w 0xc602e83570b1a 0x104028c5630c0d 0x47c053805d0062 0x18dc20480ff045e)) (q (w 0x1864035873301de 0x142430b861d0c2a 0x15bc352857b002e 0xd741ad83a909ba) (w 0x600380010092 0x129c25281df02bd 0x80c2a988ab0416 0x16d430e861f08ca))))) (q (q (q (q (w 0xf8c00083570a46 0x80c17440178856 0x186430f84650782 0x1c00b861d0c2a) (w 0x10141f440178002 0xc6c33c40318292 0x50c10381350f22 0x15ec14a84f10416)) (q (w 0x138429185a90b6a 0xd5c1d482031156 0x187430a861f08ca 0x400b85090c2e) (w 0xa7c1624001800e 0x169418e81e907d2 0x7f40ff84d70b12 0x4b200bc35b0d4a))) (q (q (w 0x36c00b8137025e 0x134a024c395052a 0x3fc162800d006e 0x69c0f581e90812) (w 0x135c08a85a5063a 0xd7426e81fd03fe 0xd5201bc35b0d4a 0x102436580870342)) (q (w 0x13c418d82a280d7 0x1c606b80cb03d6 0x2d442481210cc1 0x10c40ae81fd03d6) (w 0x148c24381d9043a 0x182c1ad84d906ae 0x21e00380d70c22 0x10c2044c8990bd5)))) (q (q (q (w 0x181c27780b58172 0x4044830b017b 0x21c30f80cb0192 0x29c05c80dc810f) (w 0x18ec11d889a8113 0x32e1cf858f0d6e 0x1940c4818501f5 0x21540f840cd82ce)) (q (w 0x1024338851300be 0x2740ec801c80bf 0x41ae84dd00a2 0x32c0ba87ea803b) (w 0xd7426e801d00a2 0x1872065c001000e 0xf0a00ec087003a 0x17c0e38069006a))) (q (q (w 0x10411786390162 0x3402e80a7056e 0xd7426e80ff0c32 0x18541ad856f0812) (w 0x1c065801d017a 0x7630f861d010e 0x1060a280830cd1 0x1bec0148283073d)) (q (w 0xdec19f830b0126 0x2ac2f886070bc6 0x20e053802d0172 0xa0c1f783290051) (w 0x1a1c36481fb06c2 0x1c2c048821d073e 0x14418580930b26 0x148c000801d0106)))))) (q (q (q (q (q (w 0x3fc02e80a706ae 0x1c204835d09ba 0x12143214029810e 0xc2c049870b073e) (w 0x2ac2f986070bca 0x29c014802d0172 0x21c00080070812 0x84414a401d803a)) (q (w 0x74101861101ae 0xd5c29185848053 0x164a014c01d0052 0x222c064828f0116) (w 0x24c0168211073e 0x1acc05e8203052a 0x1c00e8203052a 0x1f8a000c0010052))) (q (q (w 0xe3c00ec0c900ba 0x34400040298ac6 0x17413882c280a3 0x15bc02080810c2e) (w 0x1062fc823506b6 0x1f423e86c70c2d 0xac02082d10eae 0x2b42ca811d0336)) (q (w 0xc3038105021e 0x197c084860907d6 0x16ec24c40418bf2 0x3e41ac408383c2) (w 0x21e00186070586 0xd742a5808b812e 0x112048c0030c0e 0x14440a380910106)))) (q (q (q (w 0x1824020861f0406 0xd742ab83570b6a 0xbc423940418bf2 0x16841ab85a901ce) (w 0xd742a5808b0ac2 0x21a022c0030c0e 0xb541c6408784e2 0xe6c02282030122)) (q (w 0x18641e08733010e 0x181c2fc82350082 0x16d429186090006 0x1061ad856f06ae) (w 0x11630a861d004a 0x21e11182a10819 0xdc42ac853508e5 0x78418d80870117))) (q (q (w 0x1312043c3c10662 0x24616884350432 0x9a404880730595 0x163408383e3010e) (w 0xd742ab83570b52 0x19b41b840878782 0x100c150842e8123 0xcc40f0831b0116)) (q (w 0x155c1ab85a90b1a 0x118c22c408b86ba 0x24204bc2ef0c8a 0x19140b2831f0466) (w 0x22c137809701ce 0x181c043839f0c2e 0xd5c2d4865f020e 0xf04001835d0a96))))) (q (q (q (q (w 0x400386150c3a 0x131425080e2810f 0x20c30b408b8c8a 0x14440a3808b0706) (w 0x11430c80870406 0x16a42da85570082 0x1441ab835d0b1a 0x187400386150c12)) (q (w 0x19d2020c0010182 0x16a42c682d50116 0x168c297404586ae 0xd742a580030c0e) (w 0x181a041c0f50192 0x1c2043c00306b2 0x142427084510286 0x16a423280a106a6))) (q (q (w 0xd6c35283570b6a 0x21c2fc865f05ca 0x185407a80830c3e 0x1b7c1cf845880e3) (w 0x2411f822c8117 0x1d432f8311060e 0x129c231808a8123 0xdac10183570b6a)) (q (w 0x1c34038809106ca 0x17e4064865f05ca 0x3d4041861f010e 0x1c600186150c3a) (w 0x186405185a306c9 0x181c06480f500e2 0x1874001835d0a96 0x14bc07481ae80e3)))) (q (q (q (w 0xbbc04080790e26 0x181c081825b00ba 0xaf42a584dd0006 0xac0cd80b9020a) (w 0x2b40288595023a 0x197c1f5810906ba 0x104083809b00e2 0x1c30a85f9046a)) (q (w 0xae00080030c0e 0xbcc22482d30029 0x40c38f825b00ca 0x16a42c680030c0e) (w 0xd742a584dd06ae 0x9a4381401585aa 0x26c00a80f90586 0x15bc39983c1020e))) (q (q (w 0x181c30a823506b6 0x1ccc1c981cb0006 0x17e411a802b0c32 0x152c1ab85a90c0e) (w 0xc1ad856f06ba 0x1c038861d0c2a 0xf1a00ac0410002 0x10cc1a9839f0122)) (q (w 0x197c1f5869105ca 0x18641e084968057 0x5406884ef0056 0x16a4083861f0136) (w 0x10430e861506ae 0x8e200ac0070002 0x150413d82db07ca 0xa6c01d84d50a76))))))) (q (q (q (q (q (q (w 0x2dc05982b30586 0x8d402285c301f2 0x14fc08580030c0e 0x18541ad856f06ba) (w 0x40a015c2030a22 0x2c05c81a3078a 0x186405186910012 0x17e403a8051004a)) (q (w 0x80c36585110056 0x18741f58071002a 0x1041a8810b0c0e 0x4001835d09ba) (w 0x9843314001800e 0x153c0c186e103f6 0x22ac30f40158cd2 0x1a64116859f0306))) (q (q (w 0x70401e402b84c2 0x212c19583490916 0x1b840e881fb0d2e 0x1d240c1841301b6) (w 0x54015816b0e36 0x1c6a00ac001079e 0xcf43ab403b832e 0x17642a2403d8002)) (q (w 0xb9c01e86070692 0x5600080150076 0x4e437c81910239 0x167c296841d0556) (w 0x106000869d0f6a 0xac022c1770e35 0xe8c34e88a70082 0xec015c001002a)))) (q (q (q (w 0xac453803d0002 0x5600080150746 0xe74015c1410cb9 0x166c23f403d8036) (w 0x14b4022813f027a 0xf3c34f816b0e36 0x1f6c13088668083 0x10623b80410d32)) (q (w 0x14941b686970c35 0x7440de855d01e6 0x11623d81bb093a 0x114028c3db0239) (w 0x1d3c38a816b0226 0x1d241ff871b0306 0x1161e78041007a 0x14423d81e30939))) (q (q (w 0xf3c0b5861f008a 0x18a020c0010082 0x5401e804105a2 0xec00040418002) (w 0x14382403b8082 0x162e483150e9a 0x79c0e8818301b5 0xc9c190849d000a)) (q (w 0xec3ab8479067a 0xf3c00a803d0082 0x3406640058002 0x182430c806105d6) (w 0x882002c0050bf2 0x36200ac1d50312 0x843da403b80ce 0x10605c80a4807b))))) (q (q (q (q (w 0xcda022c3370bad 0x182426185650172 0x1d941b340518002 0x19606f847080c7) (w 0x19e20886c510d9 0x472038c0eb0c55 0x1ed203cc009029e 0x205407f40818dd6)) (q (w 0xd7426e803b019a 0x1d443e484ae810f 0x114422a846305de 0x12fc27181e68117) (w 0x2ea048c3cf032e 0x1ac406781cf0262 0xcc0078097834a 0x2e405580448143))) (q (q (w 0x17432d81ec808b 0x2e4303850f068a 0x76c23040a3814e 0x113c32640a78672) (w 0xdec1f540ab883e 0x2ce1418694815b 0x2c401a81590085 0x36006852b0836)) (q (w 0xd627e88690a91 0xe72021c0030c0d 0x1ed2058c393111e 0x18f41a440b78e42) (w 0xe8405b40bb80e6 0x1743f18664816f 0x158c1c780b90192 0x19c432b80b70c0e)))) (q (q (q (w 0xac43da40b78002 0x7ec3608294817b 0x1f8c06040bd817a 0x158c1c780c900ba) (w 0x32e30386710cae 0x2de00080b7017a 0x41d0808100a1 0x20406286068103)) (q (w 0x272040c0b707c6 0x181a01ec03d0d06 0x2dc040803d0082 0x20c060403d8002) (w 0xf402180b9008e 0xd241bf80208103 0xf408483eb0102 0x74405740218002))) (q (q (w 0xf6021869f0692 0x1ec2b1800f1091 0x3ac30f4081871e 0x8404ec3e30107) (w 0x14643b28118815f 0x35c1a540b78512 0x2f630f80430c12 0x5c41a0836b0a71)) (q (w 0x3241fb804f07fe 0x80c16c852b028e 0xe8401081a50c3e 0x34204404f815e) (w 0x195c07588911126 0xa4303400d8ce2 0xc9412380088053 0xb42f9802900ea)))))) (q (q (q (q (q (w 0xcca014c6710cae 0x169c0e28211003a 0x22ac2a9813503a6 0x148c1f180290406) (w 0x7633884df06ae 0x17542f2863d0c85 0x17402f84e90c0e 0x2244449861301da)) (q (w 0x19c432b80210c5e 0x4600883aa80bf 0x161c21d8069085a 0x84401983b10c8e) (w 0x22ac1ad856f0666 0x148c2a981d30406 0x70c0e281a306ae 0x154c09a81d30b4e))) (q (q (w 0x7402f82031156 0x8424783e3056e 0x137c1ab8523009e 0x17ea00ec0010ce2) (w 0x184034842d0022 0xd6c2b784db0876 0x34c19981d31156 0xd5c29185530422)) (q (w 0x5e43bd40118406 0x18842ff803b0026 0x195c10880d30022 0x7140e1835b0ade) (w 0x137c0e985a70346 0x154c45581350ce2 0x187c10183570a46 0x84247801d07c6)))) (q (q (q (w 0x422008c04f0002 0x44000865f0176 0x7602080428027 0x46a008c0130022) (w 0x3b4309860709d2 0x1fac33886570052 0x32a009c01102ea 0x22ac0c18099067a)) (q (w 0x400881750026 0x860eb83ae8027 0x4e00880250025 0x58c0fd84830ded) (w 0x51c3f981f3032a 0xbfc20886bd0eda 0xf8c33884df0106 0x4400081a50742))) (q (q (w 0x9a407b82c2804b 0xb64295814707fa 0x65c033861f0406 0x185432f85f9034a) (w 0x4400080250086 0x32012c3a10026 0x2f4057400d87c6 0x4c0088025028a)) (q (w 0x89c1f840258742 0x175c2f380c90692 0x114042802d0812 0x4419180130c06) (w 0x89436640298002 0xd5c29185e503ae 0x181c0e283588067 0x7540e983450b4e))))) (q (q (q (q (w 0x21410185530bba 0xa430a861f02ce 0x4401283e30646 0x19c426f83570a46) (w 0x4c00e80510002 0xa5404680da8023 0x4e0d286710a2e 0x1ed400ec03f0021)) (q (w 0x7c3d58078804b 0xa0c0a886cf01c2 0x44012841706ee 0xdfc412401f803a) (w 0xd2420b84b0804b 0xeea014c483041a 0xf5411e84ed02fe 0xa243fa81190d0e))) (q (q (w 0x181c05c80610bf2 0x186400e8011003e 0xd140148116803f 0x743d08419023a) (w 0x30401085dd0022 0xd1400e4029834a 0x69406080210bba 0xbdc03081f88043)) (q (w 0xe4c01086070172 0x69400f86090052 0x1f6a00fc3e30c32 0x16f4334811d0906) (w 0x7c1e7805b0822 0x1cda00fc011003a 0x4ec240402187ae 0xa61eb83b7076a)))) (q (q (q (w 0xee001822b0691 0x9401fc3490211 0x106408e40258906 0xc2b6803e8083) (w 0x1b3c0268718808b 0x105c369872107ea 0x1c84014404d807e 0x11402680410042)) (q (w 0x7c0018011003a 0x7401d81088043 0x95c0584029803e 0x4401080290c12) (w 0x13e200fc01f0086 0x3ac0ff801303aa 0xe941f181a503e6 0x19c426f848f0022))) (q (q (w 0x8600e835b0d4a 0x197c084829d0829 0x98c01081050006 0x5cc08e83b7035a) (w 0x51c1fa87a102fa 0x7405b88010852 0x229a010c011003e 0x7401080ab0f6a)) (q (w 0x27c00440218022 0x18c3b288230d72 0x8417f82830ada 0xda2010c01f0022) (w 0x106c22a80c905de 0xa61ad86a5034a 0xa201dc01f0139 0xa61c9814707e6)))))))) (q (q (q (q (q (q (w 0x10600e803f0075 0xa0c010802907f5 0xbbc1ec40298082 0x841c980290f92) (w 0x7c00640218082 0x36010801f017a 0x1ec3a0813110ed 0x10c1f1814d09fe)) (q (w 0x1b2c01c8517034a 0x187c10182d90ce2 0x340aa801f034a 0xfe4116400d8076) (w 0x29c04783090b8a 0x1bcc39c828d0012 0x1afc1ce87b7016e 0x44006801d003f))) (q (q (w 0xe7405985988043 0x7401084ad0de6 0x840028011001a 0x51c03640218022) (w 0x1afc05986e700c6 0x34001801f073a 0xa600e80210022 0xa430480c1005d)) (q (w 0x187c101867109be 0xc00f839d0d7e 0x84008801d001a 0x7c00d802a803f) (w 0x4400e800d073a 0x461148372801b 0x1b2200dc50d0f69 0x763da822704fa)))) (q (q (q (w 0x177200fc30d0011 0x741a28033010a 0x1d4000801b003e 0x7603b87fc8037) (w 0x74416682510901 0x181c1c7874100ba 0x441168261003a 0x19c428b86570a16)) (q (w 0x69400d8001001a 0x9a40a486d68023 0x3c26680fb012e 0x158c03d805d01a6) (w 0x145c32b80b9071e 0x181c1d4857b0ce2 0x148c30c8071002a 0xc418e401d86ae))) (q (q (w 0x74c2ce80fb072a 0x1d041e680d3012e 0x195c05c838f0ac6 0xea42bd86710a2e) (w 0x7e1ad86a5034a 0x1c41ab8523002a 0xb641d9801e8043 0x84310862f04e6)) (q (w 0x145c1ab852300e2 0x72010c1a50ce2 0x181c00880210016 0x4247800d0036) (w 0x26c284808a8017 0x6941ad86a5005a 0xc6c1334011801a 0xd04043845504da))))) (q (q (q (q (w 0x18642fc85090046 0x15ec01680bf0c3e 0x1a940d283510752 0x1c4008800d06b6) (w 0x2e006800b0022 0xa5406b83450b71 0x123c1ca803700d6 0xd5c2918015093e)) (q (w 0x12410a852a8023 0x188431382730762 0x6e00683a90af6 0x6c30a80110c2d) (w 0x46247849f001a 0x1fbc007801f0c19 0x44303838f00f6 0xd5c291801b002a))) (q (q (w 0x3433885170cae 0x2c000849f091e 0x187c2038608801f 0x694005867109be) (w 0x34c023400b801e 0x19c428b80b9012a 0xc4007c1a50086 0xbec22883a90af6)) (q (w 0xd6c352839508aa 0x22a008c043034a 0x1824008861f015a 0x18541ca81a5111e) (w 0x1a9400580430c2e 0x181a005c00d06b6 0x2842b140118102 0x5603d80b9071e)))) (q (q (q (w 0x4a00dc50b09e5 0x7600583a50d82 0x195c00e80150c0d 0x2c1d286710a2e) (w 0x1e003800a803b 0x12ec025806f05c5 0xe1c11782cf059a 0x1c3db87790036)) (q (w 0x197c1f5810900e6 0x10c001800b0746 0x3400e835d0a96 0x11c06480548037) (w 0x10c08280b9023a 0x197c30480ad004a 0xbdc18c401f87d6 0x1c2fc87a1003e))) (q (q (w 0x10c00583a30c2e 0x3400e835d0aae 0x8643a0400b8036 0x10c16b846b040a) (w 0x187c10186710a2e 0x1c2478619034a 0x74005800d0c2e 0xd40da82ec800f)) (q (w 0x2e003800d09fa 0x1de41bf83d50079 0x12bc154863e8037 0x1cc27a87790ea2) (w 0x181c34180a2803b 0xe7c00380b50862 0x19c432b800d0016 0x1b940c58726803f)))))) (q (q (q (q (q (w 0x7c00e81d10ba2 0x1c005839f08ee 0x4006802d0bd6 0x1a0c2c88060803b) (w 0xe7c00e80050bf2 0x4003800d0016 0x216437240058c32 0x47400d8582803b)) (q (w 0x4240f2801d03c6 0x1c23b800507d6 0x34000800b073e 0x140038128800b) (w 0x2e000848f001a 0x5b40e9819f0e81 0x145c30c80bf0c3e 0x2c02186170ce2))) (q (q (w 0x340028001091e 0x1ed41a64005800e 0x6cc0da81b90562 0x185a003c4fd006a) (w 0xea42bd80130092 0x7fc1a280108017 0x195c06185e10dc2 0x74c33884df0a2e)) (q (w 0x123c00581d503ae 0x14215849f0002 0x35412a4011801a 0x137c1ca80370037) (w 0x1a940d2856f0ce2 0xcda00ec1d506b6 0x145c32b85df002a 0x123c00581d70ce2)))) (q (q (q (w 0x14215849f0002 0x2c008801d001a 0x123c24f842b001a 0x6a008c001000a) (w 0x19c426f8395002e 0x6941d4857b0ade 0x560ea835b0d4a 0x341cf8011000d)) (q (w 0x74442540078002 0x47408f84830cd6 0x16c1d187a1076e 0x60c0294011879e) (w 0x5e05a80db0c0e 0xf3c008869f03a2 0x19c428b800d000e 0x176a003c001000a))) (q (q (w 0x4421285150e1e 0x1be420e87b50c0e 0x7440f1815b0b36 0x120c0dd884b04ba) (w 0xed4413822f023a 0xf3c02d800d0746 0x10a008c0050002 0x185200dc007018e)) (q (w 0x14215801b002a 0x185c000848f093e 0xf7c384401b801a 0xd419081b30372) (w 0xe7c00d854909fa 0x1c0018001001a 0x1eba008c0110037 0x11dc01f82270b36))))) (q (q (q (q (w 0x1c00d83cf0022 0x2a003c0050002 0x2e1ab85230aa6 0x632008c0150c49) (w 0x7d40ab84d10032 0x4410188ab05b2 0x1c400581d303aa 0x19c426f86570856)) (q (w 0x1c00281a5091e 0x3a005c001001a 0xc4228845505f6 0x10c30f8615072a) (w 0xd6c352800b0c2e 0x3400383a90af6 0x1c30f400b834a 0xaa41a2872e801f))) (q (q (w 0xd2411382dd0882 0x29430340118bba 0x4402880930112 0x2140058005073e) (w 0x84406488ab0306 0xd5c29185530406 0x3e000800f001a 0x1f2403283110011)) (q (w 0x1084054829d084e 0x414264875702d2 0x197c0cb810907d6 0x1fc02b84268013) (w 0xb0c220805d1082 0x182403e827105a2 0x9c0cb85f90012 0xe7c1f5865f0c2a)))) (q (q (q (w 0x1430b8043020a 0x3c00680070016 0x16404840098002 0x5dc1c2400b8cbe) (w 0xe94003801303a2 0x1400683a30d3a 0x197a007c0010012 0x3c00188a700b2)) (q (w 0x4004800d0746 0x5c002400f800a 0x472008c0010012 0x8b42cf8191032a) (w 0x212c3d3847908f6 0x1c006801103a2 0x3c00480050002 0x34001800a801b))) (w 0x140048007001e 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h97 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have good : Claims4 f s2332797 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 (R u29 Z1503 29) 32),Z2755,Z4112⟩,⟨Z404,Z1882,Z3003,Z404⟩,⟨(R (R u15 Z749 15) u31 31),(R Z2088 u33 33),Z3500,(R (R u15 Z749 15) u31 31)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z2376 u112 112),Z3808,(R (R u87 Z1178 87) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 (R Z1631 u31 31) 32),Z2795,Z4154⟩,⟨Z486,(R u34 Z1916 34),Z3194,Z486⟩,⟨(R u27 Z926 27),(R u108 (R u98 Z2145 98) 108),Z3613,(R u27 Z926 27)⟩,⟨(R u29 Z1242 29),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3847,(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z227 65),Z1780,(R (R Z2909 u119 119) u128 128),(R u65 Z227 65)⟩,⟨Z593,(R Z1983 u55 55),(R u63 Z3266 63),Z593⟩,⟨(R u82 Z1009 82),(R u108 Z2257 108),Z3696,(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),Z2652,Z3882,(R u82 Z1334 82)⟩⟩,⟨⟨(R u15 Z305 15),(R u108 (R u98 Z1836 98) 108),(R (R Z2964 u123 123) u125 125),(R u15 Z305 15)⟩,⟨(R (R Z665 u79 79) u93 93),Z2043,Z3341,(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z3765,(R u18 Z1094 18)⟩,⟨(R u32 Z1413 32),(R Z2699 u114 114),Z3935,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u29 Z1510 29),Z2768,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u1 Z421 1),Z1892,(R Z3015 u114 114),(R u1 Z421 1)⟩,⟨(R u32 (R u15 Z783 15) 32),Z2100,Z3524,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u32 Z1200 32),(R u63 Z2396 63),Z3817,(R u32 Z1200 32)⟩⟩,⟨⟨Z172,(R u98 Z1736 98),(R Z2805 u114 114),Z4160⟩,⟨Z516,(R u98 Z1937 98),(R Z3201 u61 61),Z516⟩,⟨Z953,(R u108 (R u98 Z2157 98) 108),Z3619,Z953⟩,⟨Z1271,(R (R Z2616 u55 55) u59 59),Z3858,Z1271⟩⟩,⟨⟨(R u65 Z237 65),Z1791,Z2920,(R u65 Z237 65)⟩,⟨Z618,(R (R Z2005 u111 111) u119 119),(R u63 (R u32 Z3273 32) 63),Z618⟩,⟨(R u29 Z1032 29),(R u108 Z2269 108),Z3721,(R u29 Z1032 29)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2664,Z3886,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R Z323 u23 23),Z1852,Z2969,(R Z323 u23 23)⟩,⟨Z705,Z2056,Z3462,Z705⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3774,(R u82 Z1113 82)⟩,⟨(R u29 Z1452 29),(R (R Z2722 u55 55) u61 61),Z3951,(R u29 Z1452 29)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1547 u93 93) u96 96),Z2781,Z4131⟩,⟨(R u65 Z443 65),(R Z1900 u97 97),Z3086,(R u65 Z443 65)⟩,⟨Z814,Z2109,Z3575,Z814⟩,⟨(R u87 Z1212 87),(R u63 (R u15 Z2402 15) 63),Z3830,(R u87 Z1212 87)⟩⟩,⟨⟨Z194,Z1752,(R Z2881 u55 55),Z194⟩,⟨(R u27 (R u15 Z524 15) 27),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u18 Z972 18),(R (R Z2193 u44 44) u59 59),Z3639,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2630,Z3866,(R u18 Z1303 18)⟩⟩,⟨⟨Z275,(R Z1796 u97 97),(R (R Z2934 u59 59) u61 61),Z275⟩,⟨(R u15 Z631 15),Z2011,Z3321,(R u15 Z631 15)⟩,⟨(R u87 Z1065 87),Z2276,Z3735,(R u87 Z1065 87)⟩,⟨Z1394,Z2679,(R (R Z3909 u48 48) u112 112),Z1394⟩⟩,⟨⟨Z333,Z1866,(R Z2989 u50 50),Z333⟩,⟨Z722,Z2065,Z3467,Z722⟩,⟨(R u82 Z1121 82),(R Z2355 u48 48),Z3789,(R u82 Z1121 82)⟩,⟨(R (R u29 Z1468 29) u31 31),Z2736,Z3959,(R (R u29 Z1468 29) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1623 32),Z2788,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u65 Z452 65),Z1905,(R (R Z3096 u44 44) u59 59),(R u65 Z452 65)⟩,⟨(R u82 Z907 82),Z2117,Z3589,(R u82 Z907 82)⟩,⟨Z1224,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3840,Z1224⟩⟩,⟨⟨(R u1 Z211 1),Z1765,Z2901,(R u1 Z211 1)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1965,(R Z3229 u128 128),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u82 Z997 82),(R u108 Z2200 108),Z3668,(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R Z2644 u123 123),Z3875,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1824 u44 44),(R (R Z2959 u123 123) u125 125),(R Z296 u66 66)⟩,⟨(R u29 Z637 29),Z2021,Z3333,(R u29 Z637 29)⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3745,(R u18 Z1081 18)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2690,Z3929,(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨Z400,(R Z1875 u33 33),Z2994,Z400⟩,⟨(R u15 Z729 15),Z2077,Z3493,(R u15 Z729 15)⟩,⟨(R u87 Z1161 87),Z2364,Z3801,(R u87 Z1161 87)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2749 u119 119),(R (R Z4105 u48 48) u112 112),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 (R u29 Z1504 29) 32),Z2756,Z4113⟩,⟨Z405,Z1886,Z3004,Z405⟩,⟨(R (R u15 Z750 15) u31 31),Z2091,Z3505,(R (R u15 Z750 15) u31 31)⟩,⟨Z1182,(R Z2377 u112 112),Z3809,Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R u34 Z1719 34),(R Z2801 u114 114),Z4156⟩,⟨Z497,(R u34 Z1922 34),Z3196,Z497⟩,⟨(R u27 Z937 27),(R u98 Z2148 98),Z3614,(R u27 Z937 27)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3848,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u65 Z231 65),Z1782,(R (R Z2910 u119 119) u128 128),(R u65 Z231 65)⟩,⟨(R u108 Z600 108),(R Z1984 u55 55),(R u63 (R u32 Z3268 32) 63),(R u108 Z600 108)⟩,⟨(R u82 Z1011 82),(R u108 Z2258 108),Z3697,(R u82 Z1011 82)⟩,⟨(R u27 Z1343 27),Z2653,Z3883,(R u27 Z1343 27)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1837 98),Z2965,(R u15 Z309 15)⟩,⟨(R (R Z670 u79 79) u93 93),Z2044,Z3385,(R (R Z670 u79 79) u93 93)⟩,⟨(R u82 Z1103 82),(R Z2324 u111 111),Z3769,(R u82 Z1103 82)⟩,⟨Z1436,Z2700,Z3938,Z1436⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1513 32),(R Z2776 u50 50),Z4127⟩,⟨(R u1 Z426 1),Z1893,(R Z3016 u114 114),(R u1 Z426 1)⟩,⟨(R u32 (R u15 Z785 15) 32),Z2102,Z3525,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u32 Z1202 32),(R u63 (R u15 Z2398 15) 63),Z3823,(R u32 Z1202 32)⟩⟩,⟨⟨Z184,(R u98 Z1739 98),Z2859,Z4161⟩,⟨(R u27 (R u15 Z518 15) 27),(R u98 Z1942 98),Z3220,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u87 Z962 87),(R u98 Z2160 98),Z3620,(R u87 Z962 87)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R Z2619 u55 55) u59 59),Z3860,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z238 65),Z1792,Z2921,(R u65 Z238 65)⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R Z2008 u111 111) u119 119),Z3317,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u29 Z1043 29),(R (R u108 Z2270 108) u112 112),Z3722,(R u29 Z1043 29)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2665,Z3906,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u87 Z329 87),Z1854,Z2972,(R u87 Z329 87)⟩,⟨Z719,(R Z2058 u112 112),Z3463,Z719⟩,⟨(R u82 Z1115 82),Z2329,Z3784,(R u82 Z1115 82)⟩,⟨(R u29 Z1453 29),(R (R Z2724 u55 55) u61 61),(R (R Z3952 u48 48) u112 112),(R u29 Z1453 29)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1548 u93 93) u96 96),Z2782,Z4132⟩,⟨(R u65 Z446 65),(R Z1901 u97 97),(R (R Z3092 u44 44) u59 59),(R u65 Z446 65)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R Z2112 u97 97),Z3577,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u87 Z1214 87),Z2488,Z3833,(R u87 Z1214 87)⟩⟩,⟨⟨(R u1 Z205 1),Z1754,(R Z2883 u55 55),(R u1 Z205 1)⟩,⟨(R u15 Z525 15),(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),(R u15 Z525 15)⟩,⟨(R u18 Z974 18),(R (R Z2195 u44 44) u59 59),Z3641,(R u18 Z974 18)⟩,⟨(R u82 Z1316 82),Z2636,Z3868,(R u82 Z1316 82)⟩⟩,⟨⟨Z277,Z1799,(R (R Z2935 u59 59) u61 61),Z277⟩,⟨(R u29 (R u15 Z632 15) 29),Z2014,Z3325,(R u29 (R u15 Z632 15) 29)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2281,Z3737,(R (R Z1074 u81 81) u93 93)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z2680,Z3914,(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R u87 Z336 87),Z1868,(R Z2990 u50 50),(R u87 Z336 87)⟩,⟨Z723,Z2067,Z3488,Z723⟩,⟨(R u95 (R u87 Z1157 87) 95),Z2361,Z3791,(R u95 (R u87 Z1157 87) 95)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2745,Z3960,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 (R Z1628 u31 31) 32),Z2789,(R (R Z4138 u48 48) u112 112)⟩,⟨Z455,(R u34 Z1906 34),(R u108 Z3111 108),Z455⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3591,(R u82 Z910 82)⟩,⟨Z1227,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3841,Z1227⟩⟩,⟨⟨(R u1 Z213 1),Z1777,Z2904,(R u1 Z213 1)⟩,⟨Z542,Z1971,(R u63 Z3235 63),Z542⟩,⟨(R u82 Z998 82),(R (R Z2222 u111 111) u123 123),Z3670,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R (R Z2645 u119 119) u123 123),Z3879,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),(R Z298 u66 66)⟩,⟨(R u29 Z638 29),(R Z2037 u48 48),Z3335,(R u29 Z638 29)⟩,⟨(R u18 Z1083 18),(R Z2300 u61 61),Z3749,(R u18 Z1083 18)⟩,⟨(R u27 Z1404 27),Z2691,Z3930,(R u27 Z1404 27)⟩⟩,⟨⟨Z401,(R Z1877 u33 33),Z2995,Z401⟩,⟨(R u15 Z735 15),Z2080,Z3495,(R u15 Z735 15)⟩,⟨(R u95 (R u87 Z1163 87) 95),Z2365,Z3803,(R u95 (R u87 Z1163 87) 95)⟩,⟨Z1500,(R (R Z2750 u119 119) u125 125),Z4108,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 Z1507 29),Z2762,Z4114⟩,⟨Z406,Z1887,Z3010,Z406⟩,⟨Z777,Z2093,Z3517,Z777⟩,⟨(R u32 Z1197 32),(R Z2381 u112 112),Z3810,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2802 u114 114),Z4157⟩,⟨Z498,(R u98 Z1932 98),(R Z3199 u61 61),Z498⟩,⟨(R (R Z940 u17 17) u23 23),(R u98 Z2151 98),Z3615,(R (R Z940 u17 17) u23 23)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2594,Z3849,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u65 Z232 65),Z1789,(R Z2911 u128 128),(R u65 Z232 65)⟩,⟨(R u108 Z606 108),Z1988,(R u63 Z3269 63),(R u108 Z606 108)⟩,⟨(R u82 Z1012 82),(R u108 Z2259 108),Z3704,(R u82 Z1012 82)⟩,⟨(R u27 Z1344 27),Z2655,Z3884,(R u27 Z1344 27)⟩⟩,⟨⟨(R u15 Z315 15),(R u108 (R u98 Z1839 98) 108),Z2966,(R u15 Z315 15)⟩,⟨Z671,Z2047,Z3451,Z671⟩,⟨(R u82 Z1107 82),(R (R Z2325 u111 111) u125 125),Z3771,(R u82 Z1107 82)⟩,⟨Z1440,Z2719,Z3939,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1545,(R Z2778 u50 50),Z4128⟩,⟨(R u65 Z437 65),Z1894,(R Z3017 u114 114),(R u65 Z437 65)⟩,⟨(R u32 Z789 32),Z2103,Z3546,(R u32 Z789 32)⟩,⟨(R Z1205 u23 23),(R u63 Z2399 63),Z3826,(R Z1205 u23 23)⟩⟩,⟨⟨Z185,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872,Z4163⟩,⟨(R u15 Z519 15),(R u98 Z1943 98),Z3223,(R u15 Z519 15)⟩,⟨(R (R Z967 u81 81) u91 91),Z2170,Z3632,(R (R Z967 u81 81) u91 91)⟩,⟨Z1288,(R (R Z2620 u55 55) u59 59),Z3861,Z1288⟩⟩,⟨⟨(R u65 Z239 65),(R Z1794 u97 97),Z2922,(R u65 Z239 65)⟩,⟨(R u29 Z628 29),(R (R Z2009 u111 111) u119 119),Z3318,(R u29 Z628 29)⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R u108 Z2271 108) u112 112),Z3724,(R (R Z1046 u17 17) u23 23)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2673 u50 50),Z3907,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨Z330,Z1855,Z2977,Z330⟩,⟨Z720,(R Z2059 u112 112),Z3464,Z720⟩,⟨(R u82 Z1119 82),Z2339,Z3786,(R u82 Z1119 82)⟩,⟨(R u29 Z1455 29),(R (R Z2726 u55 55) u61 61),Z3955,(R u29 Z1455 29)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1617 32),Z2783,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u65 Z449 65),(R Z1903 u97 97),(R Z3093 u59 59),(R u65 Z449 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2114 u97 97),Z3578,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1215 87),Z2499,Z3835,(R u87 Z1215 87)⟩⟩,⟨⟨(R u1 Z206 1),Z1763,(R Z2884 u55 55),(R u1 Z206 1)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1955,(R (R Z3227 u125 125) u128 128),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u18 Z981 18),(R Z2196 u59 59),Z3652,(R u18 Z981 18)⟩,⟨(R u82 Z1319 82),(R (R Z2641 u119 119) u123 123),Z3873,(R u82 Z1319 82)⟩⟩,⟨⟨Z287,(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),Z287⟩,⟨(R u15 Z633 15),Z2017,Z3327,(R u15 Z633 15)⟩,⟨Z1076,Z2283,Z3738,Z1076⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2681,Z3917,(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R u87 Z342 87),Z1872,(R Z2991 u50 50),(R u87 Z342 87)⟩,⟨(R u15 Z725 15),Z2070,Z3489,(R u15 Z725 15)⟩,⟨(R u87 Z1158 87),Z2362,Z3793,(R u87 Z1158 87)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z4103,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 (R Z1629 u31 31) 32),Z2793,(R (R Z4139 u48 48) u112 112)⟩,⟨Z471,(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128),Z471⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2125 34),Z3595,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,Z2525,Z3842,Z1235⟩⟩,⟨⟨(R u65 Z225 65),Z1778,(R (R Z2906 u119 119) u128 128),(R u65 Z225 65)⟩,⟨Z547,(R Z1979 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z547⟩,⟨(R u82 Z1000 82),(R u108 Z2252 108),Z3684,(R u82 Z1000 82)⟩,⟨(R u82 Z1328 82),(R (R Z2646 u119 119) u123 123),Z3880,(R u82 Z1328 82)⟩⟩,⟨⟨Z300,(R u108 (R u98 Z1827 98) 108),(R (R Z2961 u123 123) u125 125),Z300⟩,⟨Z651,Z2040,Z3337,Z651⟩,⟨(R u18 Z1087 18),(R Z2302 u61 61),Z3756,(R u18 Z1087 18)⟩,⟨(R u32 Z1407 32),(R Z2696 u114 114),(R (R Z3931 u48 48) u112 112),(R u32 Z1407 32)⟩⟩,⟨⟨Z402,Z1880,Z2997,Z402⟩,⟨(R (R u15 Z747 15) u31 31),Z2083,Z3496,(R (R u15 Z747 15) u31 31)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2374,Z3805,(R u95 (R u87 Z1166 87) 95)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z2752 u119 119) u125 125),Z4109,(R u32 (R u29 Z1501 29) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u29 Z1509 29),Z2767,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u1 Z420 1),Z1888,(R Z3013 u114 114),(R u1 Z420 1)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2096,Z3521,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u32 Z1199 32),(R u63 Z2394 63),Z3813,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1735 98),(R Z2804 u114 114),Z4158⟩,⟨Z512,(R u98 Z1936 98),(R Z3200 u61 61),Z512⟩,⟨(R u87 Z950 87),(R u108 (R u98 Z2154 98) 108),Z3616,(R u87 Z950 87)⟩,⟨(R u29 Z1254 29),(R (R Z2615 u55 55) u59 59),Z3854,(R u29 Z1254 29)⟩⟩,⟨⟨(R u65 Z233 65),Z1790,Z2912,(R u65 Z233 65)⟩,⟨Z612,Z1991,(R u63 (R u32 Z3271 32) 63),Z612⟩,⟨Z1023,(R u108 Z2265 108),Z3719,Z1023⟩,⟨(R u27 Z1355 27),Z2656,Z3885,(R u27 Z1355 27)⟩⟩,⟨⟨(R u15 Z318 15),(R u108 (R u98 Z1840 98) 108),Z2968,(R u15 Z318 15)⟩,⟨Z694,Z2053,Z3460,Z694⟩,⟨(R u82 Z1109 82),(R (R Z2326 u111 111) u125 125),Z3773,(R u82 Z1109 82)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z2721 u55 55) u61 61),Z3949,(R (R Z1441 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1546,(R Z2779 u50 50),Z4129⟩,⟨(R u65 Z440 65),Z1898,Z3071,(R u65 Z440 65)⟩,⟨(R u32 Z791 32),Z2106,Z3572,(R u32 Z791 32)⟩,⟨(R u87 Z1211 87),(R u63 (R u15 Z2401 15) 63),Z3829,(R u87 Z1211 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1746,(R Z2880 u55 55),Z4164⟩,⟨(R u27 Z522 27),(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),(R u27 Z522 27)⟩,⟨(R u18 Z971 18),(R (R Z2191 u44 44) u59 59),Z3635,(R u18 Z971 18)⟩,⟨(R u18 Z1297 18),Z2623,Z3864,(R u18 Z1297 18)⟩⟩,⟨⟨Z244,(R Z1795 u97 97),(R (R Z2933 u59 59) u61 61),Z244⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R Z2010 u111 111) u119 119),Z3319,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u87 Z1053 87),(R (R u108 Z2275 108) u112 112),Z3733,(R u87 Z1053 87)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2678,Z3908,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u87 Z332 87),Z1860,Z2978,(R u87 Z332 87)⟩,⟨Z721,Z2064,Z3465,Z721⟩,⟨(R u82 Z1120 82),(R Z2351 u48 48),Z3787,(R u82 Z1120 82)⟩,⟨(R u29 Z1464 29),Z2732,Z3956,(R u29 Z1464 29)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1618 32),Z2787,(R (R Z4136 u48 48) u112 112)⟩,⟨(R u65 Z450 65),(R Z1904 u97 97),(R (R Z3094 u44 44) u59 59),(R u65 Z450 65)⟩,⟨(R u82 Z906 82),(R Z2115 u97 97),Z3579,(R u82 Z906 82)⟩,⟨(R u87 Z1218 87),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3837,(R u87 Z1218 87)⟩⟩,⟨⟨(R u1 Z207 1),Z1764,Z2897,(R u1 Z207 1)⟩,⟨(R u15 Z530 15),Z1958,(R Z3228 u125 125),(R u15 Z530 15)⟩,⟨(R u18 Z983 18),(R u108 Z2198 108),Z3665,(R u18 Z983 18)⟩,⟨(R u82 Z1322 82),(R (R Z2642 u119 119) u123 123),Z3874,(R u82 Z1322 82)⟩⟩,⟨⟨Z288,(R u34 Z1811 34),Z2946,Z288⟩,⟨(R u29 (R u15 Z634 15) 29),Z2018,Z3328,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u18 Z1077 18),(R Z2297 u61 61),Z3739,(R u18 Z1077 18)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2682,Z3928,(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨(R u87 Z345 87),(R Z1874 u33 33),Z2992,(R u87 Z345 87)⟩,⟨(R u15 Z726 15),Z2076,Z3491,(R u15 Z726 15)⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2363,Z3800,(R u95 (R u87 Z1160 87) 95)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z4104,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 (R Z1630 u31 31) 32),Z2794,(R (R Z4140 u48 48) u112 112)⟩,⟨Z472,(R u34 Z1911 34),Z3177,Z472⟩,⟨Z917,(R u34 Z2134 34),Z3596,Z917⟩,⟨(R u29 (R u27 Z1236 27) 29),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3845,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R u65 Z226 65),Z1779,(R (R Z2907 u119 119) u128 128),(R u65 Z226 65)⟩,⟨Z579,(R Z1982 u55 55),(R u63 Z3265 63),Z579⟩,⟨(R u82 Z1007 82),(R u108 Z2253 108),Z3686,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),Z2647,Z3881,(R u82 Z1332 82)⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1828 98),(R Z2962 u123 123),(R u15 Z302 15)⟩,⟨Z653,Z2041,Z3339,Z653⟩,⟨(R u18 Z1089 18),Z2307,Z3763,(R u18 Z1089 18)⟩,⟨(R u32 Z1412 32),(R Z2697 u114 114),Z3934,(R u32 Z1412 32)⟩⟩,⟨⟨Z403,Z1881,Z2998,Z403⟩,⟨(R (R u15 Z748 15) u31 31),(R Z2086 u33 33),Z3498,(R (R u15 Z748 15) u31 31)⟩,⟨(R u95 (R u87 Z1172 87) 95),Z2375,Z3806,(R u95 (R u87 Z1172 87) 95)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z2753,Z4110,(R u32 (R u29 Z1502 29) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
