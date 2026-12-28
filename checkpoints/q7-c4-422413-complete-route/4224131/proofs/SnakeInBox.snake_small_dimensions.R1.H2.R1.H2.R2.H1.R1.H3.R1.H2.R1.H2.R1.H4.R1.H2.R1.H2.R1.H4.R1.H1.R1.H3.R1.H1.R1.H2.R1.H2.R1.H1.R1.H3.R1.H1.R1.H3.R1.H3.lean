import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s1871561 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 3350935) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 11879686315) (lf 1294437) (lf 11879686315) (lf 11879686315)) (node (lf 47834057990151) (lf 131956428636256) (lf 47834057990151) (lf 47834057990151)) (lf 1859683)) (node (node (lf 118208171548823) (lf 3408225) (lf 118208171548823) (lf 118208171548823)) (node (lf 16308986035) (lf 15033811040) (lf 16308986035) (lf 16308986035)) (lf 183623744045126) (lf 127008761233574)) (node (node (lf 1279072875734867994) (lf 3391869) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 8120639513) (lf 16912924796) (lf 8120639513) (lf 8120639513)) (lf 48934106587207) (lf 1666395090623021106)) (node (node (lf 125356406571176) (lf 10604478492) (lf 125356406571176) (lf 125356406571176)) (node (lf 102816283967642) (lf 131955220676686) (lf 102816283967642) (lf 102816283967642)) (lf 1558296054712647706) (lf 16980353213))) (node (node (node (lf 1466519) (lf 3547567) (lf 1466519) (lf 1466519)) (node (lf 96218744414351) (lf 16107421808) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564270279) (lf 15436914790) (lf 14564270279) (lf 14564270279)) (lf 133056343867619)) (node (node (lf 118209782210711) (lf 3408231) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685090997) (lf 16644423800) (lf 12685090997) (lf 12685090997)) (lf 794703) (lf 1630362445917470794)) (node (node (lf 87971601760398) (lf 3383707) (lf 87971601760398) (lf 87971601760398)) (node (lf 136901614297257) (lf 14631256154) (lf 136901614297257) (lf 136901614297257)) (lf 1540278906820018198) (lf 133605831098546)) (node (node (lf 127005875364007) (lf 119857237147676) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100906021045) (lf 15369683030) (lf 139100906021045) (lf 139100906021045)) (lf 120960977617050) (lf 2072801))) (node (node (node (lf 1728691) (lf 3359063) (lf 1728691) (lf 1728691)) (node (lf 96218677297294) (lf 1425443) (lf 96218677297294) (lf 96218677297294)) (node (lf 58829979639883) (lf 16913309820) (lf 58829979639883) (lf 58829979639883)) (lf 1941733)) (node (node (lf 10671595675) (lf 3391859) (lf 10671595675) (lf 10671595675)) (node (lf 101717107957927) (lf 14362787926) (lf 101717107957927) (lf 101717107957927)) (lf 63228026216531) (lf 129758144315562)) (node (node (lf 123705863954585) (lf 12483493912) (lf 123705863954585) (lf 123705863954585)) (node (lf 1116994424494424216) (lf 15704997994) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1777753) (lf 9298276040562678857908)) (node (node (lf 15637881001) (lf 1425566) (lf 15637881001) (lf 15637881001)) (node (lf 1135011022027194524) (lf 123159932829786) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 68725987057755) (lf 138555110064352))) (node (node (node (lf 47830433718279) (lf 3391835) (lf 47830433718279) (lf 47830433718279)) (node (lf 102816619602099) (lf 1523886) (lf 102816619602099) (lf 102816619602099)) (node (lf 128656686547147) (lf 133057014022256) (lf 128656686547147) (lf 128656686547147)) (lf 1612345848116068390)) (node (node (lf 14698143899) (lf 3375481) (lf 14698143899) (lf 14698143899)) (node (lf 101167352135830) (lf 15704965226) (lf 101167352135830) (lf 101167352135830)) (lf 16443416787) (lf 132507057873069)) (node (node (lf 1876137) (lf 126454038577176) (lf 1876137) (lf 1876137)) (node (lf 846779546229620890) (lf 16912957564) (lf 846779546229620890) (lf 846779546229620890)) (lf 66526963769369) (lf 16711884985)) (node (node (lf 129205167038635) (lf 13825720398) (lf 129205167038635) (lf 129205167038635)) (node (lf 1745097) (lf 138553095848026) (lf 1745097) (lf 1745097)) (lf 123709890977949) (lf 3383707)))) (node (node (node (node (lf 113811198828687) (lf 3375425) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684992683) (lf 1876126) (lf 12684992683) (lf 12684992683)) (node (lf 127008023109831) (lf 133055940280416) (lf 127008023109831) (lf 127008023109831)) (lf 63229100089443)) (node (node (lf 12282224791) (lf 3440993) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 1876142) (lf 1482805) (lf 1482805)) (lf 13893189774) (lf 1908841)) (node (node (lf 88521357582479) (lf 3416479) (lf 88521357582479) (lf 88521357582479)) (node (lf 101717107974297) (lf 1523779) (lf 101717107974297) (lf 101717107974297)) (lf 1540279456911474758) (lf 134156727894194)) (node (node (lf 1368103) (lf 11678220316) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 133054732320846) (lf 1548349) (lf 1548349)) (lf 1558296054712582170) (lf 139104664395965))) (node (node (node (lf 1728663) (lf 3342661) (lf 1728663) (lf 1728663)) (node (lf 96768768688294) (lf 16241639538) (lf 96768768688294) (lf 96768768688294)) (node (lf 15638012103) (lf 15705350250) (lf 15638012103) (lf 15638012103)) (lf 133056612303075)) (node (node (lf 119309428072601) (lf 3359083) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416622741) (lf 16912859260) (lf 12416622741) (lf 12416622741)) (lf 925775) (lf 1630362445917470762)) (node (node (lf 87421510402190) (lf 10604445720) (lf 87421510402190) (lf 87421510402190)) (node (lf 136901614297241) (lf 15033909344) (lf 136901614297241) (lf 136901614297241)) (lf 118761685926038) (lf 2007157)) (node (node (lf 126455515512999) (lf 123155772080156) (lf 126455515512999) (lf 126455515512999)) (node (lf 103916399599773) (lf 126458199326806) (lf 103916399599773) (lf 103916399599773)) (lf 120960977551514) (lf 2040049))) (node (node (node (lf 945853788618670228) (lf 3424599) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 132503030849709) (lf 1523747) (lf 132503030849709) (lf 132503030849709)) (node (lf 50033081278475) (lf 131956831289446) (lf 50033081278475) (lf 50033081278475)) (lf 2007269)) (node (node (lf 102815008792731) (lf 3506547) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107859607) (lf 14631223386) (lf 101717107859607) (lf 101717107859607)) (lf 133605361377491) (lf 129207784521898)) (node (node (lf 123156108116120) (lf 117657945423896) (lf 123156108116120) (lf 123156108116120)) (node (lf 103916399648939) (lf 16107651184) (lf 103916399648939) (lf 103916399648939)) (lf 66526963769431) (lf 2039929)) (node (node (lf 1400875) (lf 1491102) (lf 1400875) (lf 1400875)) (node (lf 499769) (lf 15369715802) (lf 499769) (lf 499769)) (lf 53332555816989) (lf 3227907))) (node (node (node (lf 10671562903) (lf 3490139) (lf 10671562903) (lf 10671562903)) (node (lf 12550856883) (lf 1425475) (lf 12550856883) (lf 12550856883)) (node (lf 14832738507) (lf 138554572243056) (lf 14832738507) (lf 14832738507)) (lf 1612345298024710182)) (node (node (lf 120409073901723) (lf 3424633) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167352037526) (lf 16107618416) (lf 101167352037526) (lf 101167352037526)) (lf 14564368533) (lf 132506990739632)) (node (node (lf 1482925) (lf 133051108442136) (lf 1482925) (lf 1482925)) (node (lf 103366643826858) (lf 15435874371) (lf 103366643826858) (lf 103366643826858)) (lf 136904298930391) (lf 2072701)) (node (node (lf 129205167055019) (lf 14362591318) (lf 129205167055019) (lf 129205167055019)) (node (lf 1876173) (lf 15369764960) (lf 1876173) (lf 1876173)) (lf 1843297) (lf 3244315)))) (node (node (node (node (lf 13825851535) (lf 3440961) (lf 13825851535) (lf 13825851535)) (node (lf 12685025453) (lf 15436333158) (lf 12685025453) (lf 12685025453)) (node (lf 117661570236615) (lf 136354475212896) (lf 117661570236615) (lf 117661570236615)) (lf 133606435250403)) (node (node (lf 14429708439) (lf 3514795) (lf 14429708439) (lf 14429708439)) (node (lf 12416622771) (lf 16107552880) (lf 12416622771) (lf 12416622771)) (lf 113813011087502) (lf 66528037642343)) (node (node (lf 87971601793174) (lf 3441021) (lf 87971601793174) (lf 87971601793174)) (node (lf 136901614297269) (lf 13825949774) (lf 136901614297269) (lf 136901614297269)) (lf 1540279456911474710) (lf 134156727763122)) (node (node (lf 100617059377319) (lf 12215091228) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389107741) (lf 138552290541646) (lf 8389107741) (lf 8389107741)) (lf 121510733439179) (lf 2072825))) (node (node (node (lf 1466523) (lf 3408207) (lf 1466523) (lf 1466523)) (node (lf 96768768688270) (lf 16644292728) (lf 96768768688270) (lf 96768768688270)) (node (lf 1663051) (lf 16108003440) (lf 1663051) (lf 1663051)) (lf 1876195)) (node (node (lf 1269787) (lf 3391851) (lf 1269787) (lf 1269787)) (node (lf 16443187381) (lf 1523894) (lf 16443187381) (lf 16443187381)) (lf 925793) (lf 1630361895557480490)) (node (node (lf 88521357631641) (lf 11678187544) (lf 88521357631641) (lf 88521357631641)) (node (lf 1116994424628740248) (lf 1876154) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 118761685827734) (lf 68727597867123)) (node (node (lf 12416524455) (lf 131951865233436) (lf 12416524455) (lf 12416524455)) (node (lf 139100906021037) (lf 131955757547606) (lf 139100906021037) (lf 139100906021037)) (lf 120410617757850) (lf 2040033))) (node (node (node (lf 954862087519273109) (lf 3490135) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1466419) (lf 15435874339) (lf 1466419) (lf 1466419)) (node (lf 129207314800843) (lf 133056342933606) (lf 129207314800843) (lf 129207314800843)) (lf 1892455)) (node (node (lf 12550643867) (lf 3539315) (lf 12550643867) (lf 12550643867)) (node (lf 828762948696850582) (lf 15033876576) (lf 828762948696850582) (lf 828762948696850582)) (lf 14698602707) (lf 1941613)) (node (node (lf 417827) (lf 123155503644696) (lf 417827) (lf 417827)) (node (lf 103916399583387) (lf 16241868914) (lf 103916399583387) (lf 103916399583387)) (lf 53332287348761) (lf 1693419988130136120)) (node (node (lf 102816082665643) (lf 1523870) (lf 102816082665643) (lf 102816082665643)) (node (lf 21475328056) (lf 131956025983066) (lf 21475328056) (lf 21475328056)) (lf 68725718605853) (lf 3449251))) (node (node (node (lf 12282175639) (lf 3539291) (lf 12282175639) (lf 12282175639)) (node (lf 133603213631667) (lf 14362722390) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906480331) (lf 138554706460786) (lf 15906480331) (lf 15906480331)) (lf 127558852821158)) (node (node (lf 14698373275) (lf 3449251) (lf 14698373275) (lf 14698373275)) (node (lf 100617260679318) (lf 16241836146) (lf 100617260679318) (lf 100617260679318)) (lf 16443482325) (lf 1990771)) (node (node (lf 1876141) (lf 136349643374616) (lf 1876141) (lf 1876141)) (node (lf 103366643826842) (lf 119860592590926) (lf 103366643826842) (lf 103366643826842)) (lf 1794139) (lf 1711436585662906428)) (node (node (lf 128654538801323) (lf 14631026778) (lf 128654538801323) (lf 128654538801323)) (node (lf 1630279) (lf 126458870415456) (lf 1630279) (lf 1630279)) (lf 193520556802136) (lf 3522845)))) (node (node (node (node (lf 1269911) (lf 3522881) (lf 1269911) (lf 1269911)) (node (lf 15906349229) (lf 15704768618) (lf 15906349229) (lf 15906349229)) (node (lf 126457663258823) (lf 138553498501216) (lf 126457663258823) (lf 126457663258823)) (lf 128658297356515)) (node (node (lf 14429905047) (lf 3359079) (lf 14429905047) (lf 14429905047)) (node (lf 12685058227) (lf 16241770610) (lf 12685058227) (lf 12685058227)) (lf 7584096335) (lf 9150634525732254580904)) (node (node (lf 87971601793166) (lf 3539325) (lf 87971601793166) (lf 87971601793166)) (node (lf 101717107875993) (lf 14362820694) (lf 101717107875993) (lf 101717107875993)) (lf 1540279456911376406) (lf 1099011914909499570)) (node (node (lf 127005875314855) (lf 12483526684) (lf 127005875314855) (lf 127005875314855)) (node (lf 103916399665309) (lf 123159664394326) (lf 103916399665309) (lf 103916399665309)) (lf 120960977617098) (lf 2072817))) (node (node (node (lf 1728667) (lf 3440975) (lf 1728667) (lf 1728667)) (node (lf 96768768655502) (lf 16912728188) (lf 96768768655502) (lf 96768768655502)) (node (lf 58829979623499) (lf 16644874360) (lf 58829979623499) (lf 58829979623499)) (lf 1908965)) (node (node (lf 155033018785802) (lf 3359091) (lf 155033018785802) (lf 155033018785802)) (node (lf 16443220149) (lf 13825917006) (lf 16443220149) (lf 16443220149)) (lf 1728595) (lf 129758144512170)) (node (node (lf 123705863954589) (lf 12215058456) (lf 123705863954589) (lf 123705863954589)) (node (lf 1116994424628641944) (lf 15436562534) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 118211594469526) (lf 66528306159701)) (node (node (lf 12416589993) (lf 138548935098396) (lf 12416589993) (lf 12416589993)) (node (lf 139100906021021) (lf 136353804124246) (lf 139100906021021) (lf 139100906021021)) (lf 1810525) (lf 1974497))) (node (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 168228769128482) (lf 1491118) (lf 168228769128482) (lf 168228769128482)) (node (lf 119860593524939) (lf 131957099724906) (lf 119860593524939) (lf 119860593524939)) (lf 1612345848116297766)) (node (node (lf 12550660251) (lf 3252619) (lf 12550660251) (lf 12550660251)) (node (lf 101167352135846) (lf 1876150) (lf 101167352135846) (lf 101167352135846)) (lf 16309248211) (lf 68727060930667)) (node (node (lf 1482921) (lf 15369175064) (lf 1482921) (lf 1482921)) (node (lf 102816351084699) (lf 16644522104) (lf 102816351084699) (lf 102816351084699)) (lf 66526426882073) (lf 1693419987324829752)) (node (node (lf 129204361732267) (lf 1294403) (lf 129204361732267) (lf 129204361732267)) (node (lf 1459221260487196738) (lf 133055537627226) (lf 1459221260487196738) (lf 1459221260487196738)) (lf 68725987057693) (lf 3547567))) (node (node (node (lf 100615985504407) (lf 3375457) (lf 100615985504407) (lf 100615985504407)) (node (lf 16308953267) (lf 14631157850) (lf 16308953267) (lf 16308953267)) (lf 1695823) (lf 127558852591782)) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 16644489336) (lf 1515577) (lf 1515577)) (lf 1761367) (lf 1666395641519816786)) (node (node (lf 1876149) (lf 138548666662936) (lf 1876149) (lf 1876149)) (node (lf 103366643761306) (lf 123159127523406) (lf 103366643761306) (lf 103366643761306)) (lf 1558296054712647754) (lf 1711436585126035516)) (node (node (lf 128655344107691) (lf 15033679968) (lf 128655344107691) (lf 128655344107691)) (node (lf 56630687948871) (lf 128657893703776) (lf 56630687948871) (lf 56630687948871)) (lf 15101272225) (lf 3326259)))))
set_option maxRecDepth 65536 in
private def p1871561 : Prog := (q (q (q (q (q (q (q (q (w 0x81a113c249044d 0x8f411d41f783ee 0xc7e11e8222840f 0x4b416943218476) (w 0xc9601c81688647 0x742193c0290095 0x1a40ce4329815a 0x90412182208657)) (q (w 0xa5c00182ae865b 0x85e1248216855f 0x85c11f432f843e 0xcce00d80448663) (w 0x8e4108c2490421 0x2f219ac1d5028e 0x90c120433780d2 0xba617480608673))) (q (q (w 0x36a19dc31100c1 0xcf603a80df001a 0x70a199c0370665 0x4d40a5433f8326) (w 0xd0e001804a8683 0x7521a2c00d0171 0x9402243478472 0x86612182188693)) (q (w 0xaaa0cfc069033d 0xa1a1a5c26301ca 0x2e21a6c28b0306 0x7600e834f8136) (w 0x9ac183817505e1 0x20c04381b084d7 0xd46124822a860f 0x15e06780570199)))) (q (q (q (w 0x75a066c249045d 0x7d412240cf8472 0x3720fac23b03ba 0xa32117c0a50152) (w 0x90c118423b839a 0x91606682388463 0x6aa11dc23b051d 0x1fa0fcc1f90456)) (q (w 0x6340c4407f8102 0x626121822c8103 0x752115c0530089 0x734172422d8396) (w 0xd4e0db81de8493 0x4c055813b0029 0x52c08481068027 0x1b405c4015829e))) (q (q (w 0xc09140ab80d6 0x4260e68346820f 0x752091c24503a9 0x2ac05e413b82ae) (w 0x78c05781d0848b 0xd1e04e80bc83c7 0x61a1aac09d01c1 0x46c0b44187831a)) (q (w 0x2740e4411b82da 0x59e08c816686af 0x6a21acc03b01b9 0x40c0a741a9836e) (w 0x53e0f480f08207 0x584197c32f02f9 0xd7604e81c286b7 0x84c11e820f0241))))) (q (q (q (q (w 0x84c18f817c841f 0x3de10580f68427 0x904121822102f9 0x85611282148417) (w 0x8f609581ef0549 0x57a120c0510089 0x2bc06e4243865e 0xc7e0f482a0815f)) (q (w 0x11210dc2250435 0xcbe02782258046 0x742194c1930651 0x63c0d341d18326) (w 0x78e09e81e2834f 0x202ac055012d 0x8240fe400183e6 0x611b8000812f))) (q (q (w 0x62a0f9c20103fd 0x64c0f1418b831a 0x7f610c820c83c7 0x1f2020c0970081) (w 0x1f607080dd0106 0x4e40e44097801e 0xcc40b141398386 0x80601180b883ff)) (q (w 0x7f40af4209813e 0x7de0fb80f483fb 0x7d40ea420d848e 0x7340ba80e503eb) (w 0x8de02782708433 0x52a123c2a300c1 0x42c0ce40218042 0x3fc0a1410b8342)))) (q (q (q (w 0x25e00880968663 0x5aa1afc0e303b9 0x59e0b3800f0232 0x91a1b0c09d016d) (w 0x26c05e436381da 0xcc6098833086cb 0xd8a1b3c09d01b9 0xcb40ee43638152)) (q (w 0x50e1088142865b 0x5f21b4c1cd03b9 0x72c1af43218642 0xdae0e581c486bf) (w 0xd7e06e835f0389 0x3da0a2c1310289 0x7340fa40f783e6 0xdb60aa829c83e7))) (q (q (w 0xdbe0f3812d0575 0xad40f7812b0575 0x71415e43718252 0xdc61b882ae86e7) (w 0xab2157c129055d 0x3821bac0e301ba 0xdc156437780f6 0x72c0e6837286f3)) (q (w 0x55c005800903aa 0x814103804b0562 0x7b415f80c101ea 0xb040728051049e) (w 0x11c027826503d2 0x12c012837106f2 0xaca023c37106f2 0xad40b78171064a)))))) (q (q (q (q (q (w 0xde4025800b008e 0xdbc15a420586e2 0xd7c1564265808e 0xde41ba42b386f2) (w 0x93c0aa82b0864b 0xab21afc01b004a 0x12c004829706ee 0xae21b7c37106f2)) (q (w 0x24192836f06a6 0x8140be82210672 0x12c1af82650582 0x11c15a837106f2) (w 0x7cc15982bc8573 0xaec0f582bf0182 0x5f411083390572 0x9941608205064a))) (q (q (w 0x2c004835f049e 0xdc41bc804b0036 0x182023c047056a 0x1fc0484205856e) (w 0x734196407f811e 0x33e10880ce811f 0x83e07f820f0661 0x6cc0d7811d022d)) (q (w 0x4760f38288822f 0x2ea0d9c02b00a5 0x8c025424f80d2 0x62411442658006) (w 0x2da0c4c19b035a 0x372159c0bb0012 0xdc02542b78136 0xaee09582d28573)))) (q (q (q (w 0xd6a093c1270619 0x4a416242bf82a6 0xa0c19e80608583 0x54c0a5827a864b) (w 0xdac145432d82a2 0x7d60ba821903ea 0x89c0b081410331 0x69407a8203042e)) (q (w 0x9fc13d81ef0512 0x7d40a8832d0296 0xf4007827d02ea 0x2c414280e1005a) (w 0x22c03180690166 0x3ac041828f04c2 0xc9403080e301da 0x31c0618271017e))) (q (q (w 0x9cc065828d04ea 0x21419e40f58506 0x9c407a80610283 0x9d413980c70186) (w 0xa0c03040f58506 0x5d410683528333 0x4e419441f581ca 0x7fc0ee42038386)) (q (w 0x3820ffc1750396 0x6c15c420d806e 0x840158048842f 0xae19081d48043) (w 0x372035c00300d5 0x5b210cc0e10106 0x42c082427f8022 0x2f40068224820b))))) (q (q (q (q (w 0xc8605480da8217 0xcb6037806d0115 0xb2a15fc131057d 0x12c02880030582) (w 0xcc614c80f5008a 0x1fe048807700fd 0x24605e809b0661 0x25e0708079012d)) (q (w 0x30c14c8219048d 0x86604880b1018e 0x85e0708089042d 0x50a172c12905c9) (w 0x4a4165414381fe 0x86410b8330867b 0x24607a80910162 0x24407a82af0095))) (q (q (w 0x85c12082b4842f 0x3d400d80f50122 0x24605283208037 0x29600d837901e9) (w 0x85e0b8817304dd 0xb2a10cc0370581 0x1440244241806e 0x90401b832284df)) (q (w 0x6c046809304de 0x23607a80a5003e 0xaea10cc0030431 0xdc15dc2c503de) (w 0x23410c82410006 0x82046c0f50036 0xdc14c4021803e 0x3d400d808d0433)))) (q (q (q (w 0xdc1668060811b 0x30c00d808d0643 0x23607a80a5018e 0xb54103822d038d) (w 0x5f415f81870446 0x1fc0a9817300d2 0xb405f826f0482 0x1dc16382d7003e)) (q (w 0x32c06383210532 0x3c00680a50186 0xe4164803104ce 0x1de00d80f5011a) (w 0x3403b80890179 0x6c052801f0532 0x3d401b808d01ea 0x22401040778036))) (q (q (w 0xa64006800f017a 0x7c0468077006e 0x6e07a801b014a 0x124018817f0365) (w 0x86014800f0296 0x1600a80690009 0x1b4002810300d5 0x3405e8021002b)) (q (w 0xb2a010c029001e 0xc16281290576 0xab414c8021064e 0x1ae01b83488043) (w 0x462009c0130295 0x15a03bc16d0236 0x4c04d814b03b2 0x4e01080250036))))))) (q (q (q (q (q (q (w 0x8bc06e814f00a5 0x4c00880750036 0x4e01080370042 0xad203fc0250095) (w 0x2241b2808d855e 0x13c019807f0086 0x8403580210026 0x1600283648027)) (q (w 0x1402b815b0119 0xdc02580030296 0x1600d80250042 0xdc002801101c1) (w 0x12a002c0210026 0xa401b8365002a 0x25c11782468023 0xd9403682970136))) (q (q (w 0xa5c0088029006e 0x482002c021000a 0x4a416e401183fa 0x9a40bb82f88027) (w 0x9241714015842e 0x84c0a240218252 0x8fc1a681f8804b 0x61c0db83530392)) (q (w 0x3841bb8073050e 0xa14003800b0012 0x10e03d81168013 0x9ca00ac01504d5) (w 0x7fc13e4057808e 0x984147803d038a 0x3ac076802d001e 0x27406d80e101c6)))) (q (q (q (w 0x1fe0cb828480d7 0x2360a9815704a9 0x23412e81550609 0xb9c0ac8252811b) (w 0x296011810a812f 0x236046809705dd 0xd3a04bc1870391 0x5a400a40c38046)) (q (w 0x7440e1401582de 0x29c05c40c78272 0x32e0188224814f 0x3d6011809f0179) (w 0x112067c0cf028d 0x67c1424103803e 0x682085c0fd01fe 0x8c1a24105820a))) (q (q (w 0x2e208bc0230686 0x2741014119800a 0x48609582e28237 0x18209cc18d00c1) (w 0x9fc06e41478132 0xd406c414f807a 0x51c06280b6806b 0x2da06cc2830332)) (q (w 0x5660ce80710136 0x67c0ab80fd0669 0x6640648071051a 0x72411781cb030e) (w 0x2c003827b038a 0x2741a38017004e 0x9c403a807b04e6 0x6c12580bf04ea))))) (q (q (q (q (w 0x9ec0ab80ce82b7 0xd94013828d002e 0x5640d180fd01b2 0x2fc13a819d0342) (w 0x8ba067c01b0496 0x6640a380bd000e 0x9d413980750506 0x69408e415984e2)) (q (w 0x4760ea81d70476 0x5ce14682110472 0x5bc0f081f3051d 0x9f406e80e302d2) (w 0x9ec0ab8173028a 0x9c0058007002e 0x92c05f809b06ca 0x33c142828b0036))) (q (q (w 0x1ec13980750316 0xa340ad827104ea 0x4440a7827c819f 0x4720a7c275021a) (w 0x3da08ec28d017e 0x7040df8055039e 0x3de092827880ab 0x6b407e810d029e)) (q (w 0x8e411383510336 0x2240cc80a9023a 0x1cc067806300ca 0x9d403d828700ea) (w 0xa12092c27304e2 0x62c13981250656 0x9c413a807b037a 0x1a4113807e824b)))) (q (q (q (w 0x75c0ac823900c6 0x9c413981a300e2 0x70a038c28d017e 0x1a40cc8187015a) (w 0x9cc04e815b00ca 0x9d4138807500f6 0x314038812480ff 0xd3403a80650332)) (q (w 0x1ec1398069050a 0x4960de827104ea 0x8a4087823100a9 0x4d40cd818904fa) (w 0x5340a580fd025e 0xd34146812502a2 0x66414280a3018a 0x18c03280690166))) (q (q (w 0x1d4039828104ee 0x9c413a807b050e 0x33c02ac273037a 0x36606480d88147) (w 0x1d413980550146 0x9d202ac27504e2 0x1d413980cf01b2 0x3da051c27104ea)) (q (w 0x6b407e810b021a 0x8e411383510336 0xa340ab8071023a 0x66414280c5069a) (w 0x18c03280690112 0x1d403982730146 0x9c413a807b050e 0x9ec0de801b0496)))))) (q (q (q (q (q (w 0xf4070405580aa 0x9c403a81f504fa 0xf613a80eb04c2 0x6bc086806b0101) (w 0x22c0348087060e 0x18e13a8075010a 0xa1c01e81eb0511 0x21404580b100c6)) (q (w 0x2a40cc80d100ea 0x9c400d80bf04ea 0x9d402d8324807b 0x2f202dc03d04e2) (w 0x1541454063800e 0x76c0c3811b00ab 0x1ae138827500f6 0x374035806900c5))) (q (q (w 0x18e138827501b6 0x18a035c1570289 0x16c0a38199018a 0xf613a8283007a) (w 0x36c02ac07f00a9 0x264192405b84ea 0x662031c27504e2 0x18c038c0a901da)) (q (w 0x16c13a803d051e 0x9d401e828f00e2 0x1b402a808a807b 0x9cc01e827100de) (w 0x2e400380e0807b 0x9d4139809b007a 0x35c00380b880ab 0x154139803d04ea)))) (q (q (q (w 0x4340b6827c80b7 0x9d415b827280c7 0x18c0d6405b80b6 0x1cc108835100d6) (w 0x3040ab810900aa 0xa2c138807b050e 0x15413a805b01aa 0xa2400a800880c7)) (q (w 0x18c14681eb03da 0xd340ca80d501c6 0x2c00e824b00f6 0xa3c07380b9002e) (w 0x2dc032819901d2 0x1d4139803d01a6 0x9d402d805504e2 0x5601380b88013))) (q (q (w 0x241428069016d 0x16c069801504f6 0x1541388273007a 0x2c04b400984ea) (w 0x2741b080b900d2 0x9d4138807b0012 0x2602a8273007a 0x2e405d8067028d)) (q (w 0x5e047817c802b 0x4e200ec029049d 0x4e201ec091065a 0xd7202ac0c50192) (w 0x444178405b815e 0xc24030406385be 0x1be04e81c480d7 0xd1a038c02306c9))))) (q (q (q (q (w 0x26c07040758046 0x21604482b880ff 0xb1c1068023017a 0x26c14e80090562) (w 0x3c2047c2c70562 0x24606e80e10106 0xba04bc17103b9 0x182000c00103f6)) (q (w 0xa408c402f861a 0x16e04c805a8053 0xaa04cc0a9014d 0x18c10740218042) (w 0xb2a031c2df05e2 0xa2051c2c702a6 0x28c16b40298136 0x29e01383408147))) (q (q (w 0x3cc12f836904b5 0x16c06340af8182 0x274055834680b7 0x2ee0bd81f0816f) (w 0x9e04d80270489 0x31e00d80c30011 0x25e0b8820b012d 0x14a055c0ab06c9)) (q (w 0xdc06e804501de 0x34e00d80c2819f 0x356014817b011a 0x31c011809b019d) (w 0x5ec09682d30012 0x52c04740bb8176 0x1fa067c15102a6 0x13408140d780f6)))) (q (q (q (w 0x8c04d80aa809b 0x34c02940ab84e2 0x5ec0048023008a 0xce4057802081a7) (w 0x5f401182210686 0x99417240218012 0x34c026802102e2 0x79c00480d50012)) (q (w 0x22010c0bb0156 0x8c13840ab8052 0x79c02d40af816e 0x274070807b030e) (w 0x8605d8021015e 0x2414f82650025 0x8614c80138042 0x25c015c0f30055))) (q (q (w 0xb5416c81cd02e2 0x24c0dc81ba80b7 0x2413282c08127 0x48a009c0130042) (w 0x1b406840218182 0x30c05e822f0036 0x25e00480230136 0x5440a980a7011d)) (q (w 0x7340158016814f 0x6fc0108250802f 0x5a4133812f009a 0x60c00b816f02ee) (w 0xb641688009039a 0xb02010c2cf05aa 0x5c0b7816b022a 0x25c01082d505b2)))))))) (q (q (q (q (q (q (w 0x79c00980a70026 0x50c16240178176 0x5940be8107043e 0x8609782cf02de) (w 0x4c00b813702d1 0x4dc0f1806e8057 0xa64037c09d01ba 0x25e00980170056)) (q (w 0x8240e2813d0651 0x23a04fc009013e 0x27c09980a30042 0x4c037817b0012) (w 0x79c00b802b012e 0xdc00440138176 0xb22010c013002f 0x33a010c02100b6))) (q (q (w 0x4c0108007001e 0x8401c80088043 0x1c12240218026 0x79c010402b801a) (w 0x3c0e440218176 0x84009805b801a 0xac009406f830e 0x4e40d380928057)) (q (w 0x2b4194806501f2 0x16c05c80bd038a 0x79c0068007001e 0x1bc05d80130056) (w 0x10410e40078042 0x4e050807c801b 0xd2010c16f06a5 0xdc1a1402b8136)))) (q (q (q (w 0x860718020806b 0x3c2015c0eb0055 0x19c1b2404182f2 0xadc041807e80b7) (w 0x32405c40678076 0x46088801080df 0x8d203ec1cd0275 0x2ec180407f83ee)) (q (w 0x2e2049c1e503d2 0xc340a3802f0152 0xdc144402f80ca 0x5d4098801080cb) (w 0x19c17082f501fe 0x24014834305da 0xc6404081af062e 0x3ac136806506aa))) (q (q (w 0xc4c01780870106 0xadc049831b00d2 0xa22008c365002e 0x6c2008c0110046) (w 0xdb4150402f80f2 0x1ec0d74065849a 0x1b4117806080cf 0xa6410c82b680f3)) (q (w 0x24e011822a810f 0x26c03780070551 0x24c00d801f002a 0x91c077817b0546) (w 0x86414c80e901da 0x2200ac31f010e 0x8c14b401f8432 0xaa402d8006810f))))) (q (q (q (q (w 0x8dc03082a100de 0x26407080910106 0x21c02282b70136 0x7c14b82a30532) (w 0x560048297002a 0xb2200fc1ef05a5 0x8c1a180350072 0xb400681628073)) (q (w 0x43407280230686 0x2402b8039020e 0xe402b400d802a 0x340ba80150012) (w 0xb60118008801b 0xae4133403980ae 0x3401c8049009e 0x3600a80090006))) (q (q (w 0x8c01a81e905b1 0x540048057001a 0xc60188342801b 0xc4029801b022d) (w 0x15c01c80030092 0x3600680150012 0x3400480370589 0x382018c0090096)) (q (w 0x3416280150112 0xb1401b809b017a 0xc40048057001a 0x3600480570046) (w 0x20c03c8139067d 0x2a4036809d06aa 0x27405c80bd06ce 0xc61b18298802b)))) (q (q (q (w 0x3201ac1290019 0x74c00340398256 0x1260f482fa800f 0x16e13380e505b1) (w 0x2040e08095066d 0x22043c1bd0302 0x2c00a4005800a 0x242007c357001e)) (q (w 0x3d40c54093845e 0xf204bc0690012 0xacc03d808b0282 0x1a404b818505aa) (w 0xdc009403d80ae 0xf414c82a7030a 0x3c15340138012 0x47c082400f8532))) (q (q (w 0x1ee034803d801a 0x414002c0050039 0x4c007801d80d2 0x3408f800900ae) (w 0x3408f801c801f 0x2c401b80928027 0x4c14c803d003b 0xa6406181db0012)) (q (w 0xa6401480090026 0x2201ec0090026 0x15200ec299003a 0x43415481b5005e) (w 0x8fc0af807d03be 0x8cc066821b0472 0x7405e80950382 0x30c05f801b049a)))))) (q (q (q (q (q (w 0x98c0ba834b0302 0x2ac14e81310316 0x240de803d0532 0x24011800f03b6) (w 0x4c403f8086803b 0x8c05f805b011e 0x8c1b281db0012 0x7403480050566)) (q (w 0x11c0078009007a 0x62c009400f8012 0xcc06b8075003b 0x3d400e402f80d2) (w 0x61403d401d80d2 0x40400c8148807b 0x57c0b081130002 0x21c11982150436))) (q (q (w 0xb5400981310046 0xacc00d8251007a 0xa4c161808f003a 0x340348005005e) (w 0x44c0004005807e 0x94121835b0032 0xa8403280018262 0x5402282a7009e)) (q (w 0xa4414d803f001a 0xa64019804d049a 0x2ac0118013853a 0x3c00480050532) (w 0xcc197400580ae 0x29200cc2990542 0x1a401782cb009e 0x15c00281710032)))) (q (q (q (w 0x32a002c009001e 0xd4165800f809e 0xb2a00dc2ad0012 0xac030401d806a) (w 0x23403780c50112 0x18c04d80c306ca 0xbfc173830305f6 0x60aa8000804b)) (q (w 0x13c02180350049 0x5402580450102 0x14014800d023e 0x6c019804d02ba) (w 0x9600480230012 0xd94015c08501c1 0x5418a402f8136 0xbf401681710002))) (q (q (w 0xa5416d82eb001a 0x13412c800f000a 0xcc02b8029004a 0x14004803f0036) (w 0x2d4044804a8003 0x26c0708091045e 0x2400080370012 0x24023802d03b6)) (q (w 0x401c801e8003 0x6000800d067a 0x414c83330011 0x14409482a0801f) (w 0x4004800d001e 0x40168296801f 0x11411e8052802b 0x3c004800d002a))))) (q (q (q (q (w 0xa6400480370002 0x9c14e400f8002 0x6200dc299052e 0x414b800902e2) (w 0x540094019801e 0x3c00d813f0032 0x240028001052e 0x12c00181208003)) (q (w 0x2415382bd0046 0xc00b82d48007 0x1dc005802e8007 0x47c18e800105ee) (w 0xddc00482bd001a 0xc640f382d5054e 0x2416a80370006 0xc04d82d48007))) (q (q (w 0x8406f4003857a 0x6ac086807302d6 0xa002c1b70352 0x414f400386ba) (w 0x5ec024400b8556 0x59c02082b6801f 0x340f381268027 0xbcc000831105f6)) (q (w 0xd4419c8004802b 0x87c110833b061a 0x5540be81e503d6 0x1c0b78257061e) (w 0x5401d8167018e 0x3408f80fb05f6 0xc2c0c1802905d2 0x64c001819100ce)))) (q (q (q (w 0x63c195806b059a 0x17c02c805d031a 0x3c01d80128007 0x19c006811f01f6) (w 0xc1668191031a 0x17c02c8205048e 0xc42002c00900ba 0x1417980010092)) (q (w 0x91c004800302f6 0x17402f8059040a 0x44169400180f2 0x7bc00e4003854a) (w 0x1401c8002800b 0x80404d8003855a 0xdc00140058012 0x1c400440078012))) (q (q (w 0x384001400d8006 0x2c40158008801f 0xc002800d0166 0xc406e4011800e) (w 0x2c403680070006 0x4e0088005001a 0x2c1ac80830001 0x2c4008800f0026)) (w 0x240028007001a 0x570006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871561 : (runProg 5 (evenMask 217) (s1871561,get4 s1871561 0) p1871561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1871561 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3613,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u82 Z1103 82),(R Z3973 u15 15),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1764,Z4137,Z1764,Z1764⟩,Z2488⟩,⟨⟨Z545,Z3759,Z545,Z545⟩,⟨(R u73 Z1280 73),(R Z4025 u23 23),(R u73 Z1280 73),(R u73 Z1280 73)⟩,(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z3874,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u32 Z1413 32),(R Z4049 u27 27),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2172,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z3940 u15 15),(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4110,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2299 u47 47) u61 61),(R u128 Z3219 128)⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z3620,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨Z1167,(R Z3977 u15 15),Z1167,Z1167⟩,⟨(R u98 Z1827 98),Z4142,(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R (R Z2538 u81 81) u97 97)⟩,⟨⟨Z557,Z3786,Z557,Z557⟩,⟨(R u82 Z1325 82),(R Z4032 u23 23),(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u40 (R u8 Z2020 8) 40),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3881,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1429,(R Z4055 u29 29),Z1429,Z1429⟩,(R (R Z2196 u47 47) u59 59),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z961,Z3951,Z961,Z961⟩,⟨Z1533,Z4117,Z1533,Z1533⟩,(R (R Z2325 u111 111) u125 125),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z3716,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z3981 u23 23),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1866,Z4152,Z1866,Z1866⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u73 Z645 73),Z3835,(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1369,(R Z4039 u27 27),Z1369,Z1369⟩,Z2076,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z810,(R Z3924 u29 29),Z810,Z810⟩,⟨(R Z1446 u96 96),(R Z4060 u29 29),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2223,Z3017⟩,⟨⟨(R u82 Z1011 82),(R (R Z3963 u15 15) u23 23),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1552 u96 96),Z4124,(R Z1552 u96 96),(R Z1552 u96 96)⟩,Z2332,(R u128 (R Z3316 u96 96) 128)⟩⟩,⟨⟨⟨Z521,Z3735,Z521,Z521⟩,⟨Z1262,(R (R Z4018 u23 23) u29 29),Z1262,Z1262⟩,⟨(R (R Z1901 u69 69) u97 97),Z4162,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u73 Z657 73),Z3858,(R u73 Z657 73),(R u73 Z657 73)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z4045 u27 27),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z2151 98),Z2783⟩,⟨⟨(R u82 Z909 82),Z3934,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1494 u95 95),(R Z4064 u29 29),(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2242,(R u128 Z3116 128)⟩,⟨⟨Z1058,(R Z3969 u15 15),Z1058,Z1058⟩,⟨(R u98 Z1736 98),Z4132,(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2359,Z3341⟩⟩⟩,⟨⟨⟨⟨Z346,Z3614,Z346,Z346⟩,⟨(R u82 Z1107 82),(R Z3974 u15 15),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1789,Z4138,Z1789,Z1789⟩,Z2499⟩,⟨⟨(R u73 Z550 73),Z3760,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨Z1288,(R Z4027 u23 23),Z1288,Z1288⟩,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2647⟩,⟨⟨Z755,Z3875,Z755,Z755⟩,⟨Z1423,(R Z4051 u29 29),Z1423,Z1423⟩,(R (R Z2191 u47 47) u59 59),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z917,(R Z3943 u23 23),Z917,Z917⟩,⟨Z1500,Z4111,Z1500,Z1500⟩,(R (R Z2300 u47 47) u61 61),Z3222⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z3641,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3978 u15 15),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1828 98),Z4144,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R (R Z2539 u81 81) u97 97)⟩,⟨⟨Z610,Z3801,Z610,Z610⟩,⟨(R u82 Z1328 82),(R Z4033 u23 23),(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R u40 (R u8 Z2021 8) 40),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R Z3919 u15 15),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1430,(R Z4056 u29 29),Z1430,Z1430⟩,(R (R Z2219 u111 111) u123 123),Z2965⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z3952,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1534,Z4118,Z1534,Z1534⟩,(R (R Z2326 u111 111) u125 125),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨⟨(R u73 Z455 73),Z3719,(R u73 Z455 73),(R u73 Z455 73)⟩,⟨Z1212,(R Z3985 u29 29),Z1212,Z1212⟩,⟨Z1867,Z4154,Z1867,Z1867⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z647,Z3840,Z647,Z647⟩,⟨Z1375,(R Z4040 u27 27),Z1375,Z1375⟩,Z2102,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R (R Z829 u72 72) u96 96),Z3929,(R (R Z829 u72 72) u96 96),(R (R Z829 u72 72) u96 96)⟩,⟨Z1478,(R Z4061 u29 29),Z1478,Z1478⟩,Z2229,Z3071⟩,⟨⟨Z1023,(R (R Z3964 u15 15) u27 27),Z1023,Z1023⟩,⟨(R u32 (R u31 Z1607 31) 32),Z4126,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,Z2333,Z3321⟩⟩,⟨⟨⟨(R u73 Z539 73),Z3739,(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R u73 Z1273 73),(R Z4020 u23 23),(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R u98 Z1936 98),Z4164,(R u98 Z1936 98),(R u98 Z1936 98)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z660,Z3860,Z660,Z660⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z4046 u27 27),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u98 Z2158 98),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨(R u82 Z910 82),Z3937,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4091,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2255,Z3177⟩,⟨⟨Z1064,(R Z3970 u15 15),Z1064,Z1064⟩,⟨(R u98 Z1740 98),Z4134,(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2435,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z3616,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u82 Z1113 82),(R Z3975 u15 15),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1794 u67 67) u97 97),Z4139,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,Z2525⟩,⟨⟨(R u73 Z551 73),Z3763,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R u82 Z1316 82),(R Z4030 u23 23),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R (R Z2010 u111 111) u119 119),Z2652⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3876,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1424,(R Z4053 u29 29),Z1424,Z1424⟩,(R (R Z2193 u47 47) u59 59),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z948,(R Z3944 u27 27),Z948,Z948⟩,⟨(R u32 Z1516 32),Z4113,(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2307,(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z3682,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3979 u15 15),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1852,Z4146,Z1852,Z1852⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z618,Z3803,Z618,Z618⟩,⟨(R u82 Z1329 82),(R (R Z4034 u27 27) u29 29),(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u40 (R u8 Z2031 8) 40),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z804,(R Z3922 u23 23),Z804,Z804⟩,⟨(R Z1443 u96 96),(R Z4058 u29 29),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R (R Z2221 u111 111) u123 123),Z2966⟩,⟨⟨(R u82 Z998 82),Z3957,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1535,Z4120,Z1535,Z1535⟩,(R (R Z2328 u111 111) u125 125),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨⟨(R Z511 u66 66),Z3722,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1235,Z4005,Z1235,Z1235⟩,⟨Z1892,Z4155,Z1892,Z1892⟩,Z2594⟩,⟨⟨(R u73 Z650 73),Z3841,(R u73 Z650 73),(R u73 Z650 73)⟩,⟨(R Z1388 u95 95),(R Z4041 u27 27),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u73 Z2103 73),Z2753⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z3931,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1481,(R Z4062 u29 29),Z1481,Z1481⟩,Z2230,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z1051,(R (R Z3965 u15 15) u29 29),Z1051,Z1051⟩,⟨(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z4129,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64)⟩,Z2339,Z3333⟩⟩,⟨⟨⟨(R u73 Z541 73),Z3741,(R u73 Z541 73),(R u73 Z541 73)⟩,⟨Z1274,(R Z4023 u23 23),Z1274,Z1274⟩,⟨(R u98 Z1937 98),Z4166,(R u98 Z1937 98),(R u98 Z1937 98)⟩,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u73 Z663 73),Z3861,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z4047 u27 27),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u98 Z2160 98),Z2912⟩,⟨⟨(R u82 Z912 82),Z3938,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4104,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2276,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z3971 u15 15),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1746,Z4135,Z1746,Z1746⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z3619,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u82 Z1120 82),(R Z3976 u15 15),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1795 u67 67) u97 97),Z4140,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨(R u73 Z554 73),Z3784,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u82 Z1319 82),(R Z4031 u23 23),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u40 Z2019 40),Z2697⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3879,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1428,(R Z4054 u29 29),Z1428,Z1428⟩,(R (R Z2195 u47 47) u59 59),(R Z2962 u123 123)⟩,⟨⟨Z952,(R Z3945 u29 29),Z952,Z952⟩,⟨Z1532,Z4115,Z1532,Z1532⟩,(R (R Z2323 u111 111) u125 125),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z3683,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3980 u15 15),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1860,Z4150,Z1860,Z1860⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R (R (R Z639 u9 9) u15 15) u29 29),Z3833,(R (R (R Z639 u9 9) u15 15) u29 29),(R (R (R Z639 u9 9) u15 15) u29 29)⟩,⟨(R u82 Z1332 82),(R Z4038 u27 27),(R u82 Z1332 82),(R u82 Z1332 82)⟩,Z2064,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z807,(R Z3923 u27 27),Z807,Z807⟩,⟨(R Z1445 u96 96),(R Z4059 u29 29),(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R (R Z2222 u111 111) u123 123),Z2968⟩,⟨⟨(R u82 Z1007 82),Z3960,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1536,Z4122,Z1536,Z1536⟩,Z2329,(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨⟨Z512,Z3733,Z512,Z512⟩,⟨(R (R (R Z1256 u9 9) u27 27) u29 29),(R (R Z4017 u23 23) u27 27),(R (R (R Z1256 u9 9) u27 27) u29 29),(R (R (R Z1256 u9 9) u27 27) u29 29)⟩,⟨(R (R Z1900 u69 69) u97 97),Z4158,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u73 Z656 73),Z3854,(R u73 Z656 73),(R u73 Z656 73)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z4043 u27 27),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u73 Z2109 73),Z2755⟩,⟨⟨(R u82 Z907 82),Z3933,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1490,(R Z4063 u29 29),Z1490,Z1490⟩,Z2233,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z1053,(R Z3967 u15 15),Z1053,Z1053⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),Z4130,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩,Z2345,Z3339⟩⟩,⟨⟨⟨Z544,Z3758,Z544,Z544⟩,⟨(R u73 Z1277 73),(R Z4024 u23 23),(R u73 Z1277 73),(R u73 Z1277 73)⟩,Z1958,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z671,Z3873,Z671,Z671⟩,⟨Z1394,(R Z4048 u27 27),Z1394,Z1394⟩,Z2170,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u82 Z914 82),Z3939,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4105,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2297 u47 47) u61 61),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z3972 u15 15),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1763,Z4136,Z1763,Z1763⟩,(R u128 Z2480 128),Z3561⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871561 ok1871561)
