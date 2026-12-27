import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2088312 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (lf 7315234859) (lf 1728595) (lf 113643749955258445950812216)) (node (node (lf 112160656195725) (lf 14630559834) (lf 112160656195725) (lf 112160656195725)) (lf 65424633159703) (lf 66526963769417) (lf 3490073)) (node (lf 5838659603) (lf 12617973920) (lf 139103053766861) (lf 3244369)) (node (lf 1288047087359016974) (lf 129207314768011) (lf 61030076604459) (lf 3506559))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 11142328842871013425166) (lf 6241820755) (lf 68727329366109)) (node (node (lf 81605370723237347941498886) (lf 138554169589866) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 16711622839) (lf 136904298930329) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 1745091) (lf 1843407) (lf 3244381)) (node (lf 88521223381137) (lf 15906480331) (lf 13429788191944442740780) (lf 128652524994576))) (node (node (node (lf 110511187435657) (lf 13825065027) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 9003002018649834406036) (lf 1007735)) (node (lf 7674638256168252833928) (lf 11585104750433446281258) (lf 12765696388745191374874) (lf 3309875)) (node (lf 50031738724379) (lf 7896134315035445444742) (lf 15101304993) (lf 3441003)) (node (lf 30239724216359) (lf 12322920481182758551622) (lf 15839396016) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 1466517) (lf 119311441649815) (lf 3449251)) (node (lf 14161436819) (lf 1423205656064000028) (lf 53332555816989) (lf 3350935)) (node (lf 981886983818403978) (lf 14564270217) (lf 15637995687) (lf 3424633)) (node (lf 1400875) (lf 53331750395921) (lf 16712114419) (lf 136349911810076)))) (node (node (node (node (lf 1204359) (lf 123156980039726) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 12470386349580669698066) (lf 136905574121656)) (node (node (lf 1140973575) (lf 138553095848026) (lf 1140973575) (lf 1140973575)) (lf 11437512780695877238806) (lf 119311441764505) (lf 3391773)) (node (lf 100615582834835) (lf 581699) (lf 123709890928797) (lf 3342675)) (node (lf 157231907782670) (lf 8634058123378647646346) (lf 109412288176133265261412394) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 5973385237) (lf 114852675792889672658419772)) (node (lf 113811198697611) (lf 1515673) (lf 9150562459341049888920) (lf 3309863)) (node (lf 6789122479188201341064) (lf 116561924391106) (lf 123159933796558) (lf 3440993)) (node (lf 15100813469) (lf 15906611405) (lf 16980484301) (lf 85772107743256))) (node (node (node (lf 1138699) (lf 14630469699) (lf 1138699) (lf 1138699)) (lf 12550856883) (lf 65426915254343) (lf 8658067577)) (node (lf 3422724115) (lf 103916399648939) (lf 14832853195) (lf 3424567)) (node (lf 6107127819) (lf 4899528713) (lf 123709890896033) (lf 3244397)) (node (lf 100617059360903) (lf 12322920480632667160590) (lf 134706483585203) (lf 10469269532))) (node (node (node (lf 13624369291) (lf 128656685744206) (lf 13624369291) (lf 13624369291)) (lf 2007225) (lf 972895731106496662) (lf 3383707)) (node (lf 86321931657363) (lf 12685107357) (lf 68725718605853) (lf 3227973)) (node (lf 85837127537679366701088780) (lf 58829174317131) (lf 15570878630) (lf 3187075)) (node (lf 58827026554891) (lf 14027448525) (lf 139104933028053) (lf 12482723875)))) (node (node (node (node (lf 106662426919046) (lf 136351119769646) (lf 106662426919046) (lf 106662426919046)) (lf 61026184060967) (lf 120410819158163) (lf 8389615723)) (node (node (lf 43433863553039) (lf 136354475212896) (lf 43433863553039) (lf 43433863553039)) (lf 101167352037526) (lf 136903762043081) (lf 3408159)) (node (lf 118209782161559) (lf 1630403) (lf 139103053717661) (lf 3490135)) (node (lf 6509830173) (lf 7315497035) (lf 129758144512202) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 14564368595) (lf 139104664395965)) (node (lf 927837190414786694) (lf 1531963) (lf 51133398278171) (lf 3408175)) (node (lf 7969822190145161560200) (lf 12027628456416746422278) (lf 53332555735073) (lf 3162467)) (node (lf 15100813457) (lf 44535523139599) (lf 7449731119) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 15704342595) (lf 1812062219) (lf 1812062219)) (lf 16308986035) (lf 65426781003799) (lf 3162371)) (node (lf 3422773267) (lf 103366643826858) (lf 14698569931) (lf 3359035)) (node (lf 85232590957988797898440714) (lf 7047028745) (lf 16309379299) (lf 3285391)) (node (lf 100067236438150) (lf 13893165199) (lf 134156727763122) (lf 10469531676))) (node (node (node (lf 15944059559947) (lf 119861129461846) (lf 15944059559947) (lf 15944059559947)) (lf 1098981675520901268) (lf 48934106603545) (lf 3326221)) (node (lf 14295474325) (lf 2072765) (lf 53332555702301) (lf 3162439)) (node (lf 121508719763613) (lf 58829979607051) (lf 2040041) (lf 3391869)) (node (lf 129205167055019) (lf 15101206733) (lf 1135043461982863572) (lf 15033172003)))) (node (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (lf 61026049777679) (lf 133605361344659) (lf 8255266875)) (node (node (lf 3154239495) (lf 16643981413) (lf 3154239495) (lf 3154239495)) (lf 66524279136281) (lf 123709622493337) (lf 3522847)) (node (lf 1253401) (lf 696393) (lf 9298167940976811344028) (lf 3440987)) (node (lf 18143888220177) (lf 7315628109) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 13745036271623) (lf 128655343566906) (lf 13745036271623) (lf 13745036271623)) (lf 11879702673) (lf 14832836821) (lf 139104060407996)) (node (lf 82209907429036952849072140) (lf 67624059232299) (lf 67626072694811) (lf 3522863)) (node (lf 3959660571) (lf 13490512007) (lf 12987084341976316379168) (lf 3309929)) (node (lf 417827) (lf 61028197556295) (lf 15906513073) (lf 117657945423896))) (node (node (node (lf 5033385995) (lf 16643981379) (lf 5033385995) (lf 5033385995)) (lf 133602945163411) (lf 12618104419557713690646) (lf 3260675)) (node (lf 12013723795) (lf 1548349) (lf 1810525) (lf 3506491)) (node (lf 120409073868947) (lf 13490512009) (lf 893029) (lf 3309941)) (node (lf 3825606697) (lf 44535523155985) (lf 1675405039932047444) (lf 123155772080156))) (node (node (node (lf 9887797121271134789642) (lf 16242098262) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 31339772698647) (lf 48934106505241) (lf 3178773)) (node (lf 3691192343) (lf 12685090977) (lf 105181121531399715324264476) (lf 3408207)) (node (lf 8117414157133615890572) (lf 129207314784459) (lf 1925227) (lf 3383707)) (node (lf 128655344124075) (lf 123709085524113) (lf 2039929) (lf 16912449571))))) (node (node (node (node (node (lf 155659) (lf 113261375242286) (lf 155659) (lf 155659)) (lf 4094042157) (lf 50033618231379) (lf 113643749955258445145505848)) (node (node (lf 1171471) (lf 128657491050586) (lf 1171471) (lf 1171471)) (lf 11437512781245968695334) (lf 53332287234073) (lf 3522841)) (node (lf 3691175943) (lf 12617908384) (lf 121510733389981) (lf 3162451)) (node (lf 157232310468630) (lf 8634058124478226456770) (lf 67627146371115) (lf 3539327))) (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 11142328842320922066958) (lf 7852433491) (lf 68727329235005)) (node (node (lf 96216999387275) (lf 16644980856) (lf 96216999387275) (lf 96216999387275)) (lf 12416639129) (lf 136903761928345) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 1679561) (lf 1794263) (lf 3318163)) (node (lf 10805813401) (lf 13758980237) (lf 16980484331) (lf 16241524752))) (node (node (node (lf 83572548509830) (lf 13826023502) (lf 83572548509830) (lf 83572548509830)) (lf 32439284424723) (lf 1761367) (lf 1007727)) (node (lf 1204243) (lf 11585104750433446281242) (lf 12765696388745191309338) (lf 3326259)) (node (lf 3959644179) (lf 1646665) (lf 15101272273) (lf 3457387)) (node (lf 30239724199943) (lf 12322785372643846045710) (lf 15570960560) (lf 16241590296))) (node (node (node (lf 11476787339) (lf 119860592590926) (lf 11476787339) (lf 11476787339)) (lf 2007219) (lf 14430134471) (lf 3482023)) (node (lf 1220629) (lf 1548475) (lf 68725718605909) (lf 3547567)) (node (lf 1286173) (lf 8560262142083443769480) (lf 15235342503) (lf 3449251)) (node (lf 32438747504683) (lf 53331750363153) (lf 139104664576213) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 11677769774) (lf 1597575) (lf 1597575)) (lf 90673421238059478307651596) (lf 12470404363979179180050) (lf 136905573990584)) (node (node (lf 43431850270727) (lf 15033213024) (lf 43431850270727) (lf 43431850270727)) (lf 828762948696850582) (lf 123709622509769) (lf 3490077)) (node (lf 118207768879251) (lf 614467) (lf 139103322218701) (lf 3359063)) (node (lf 1318945) (lf 1679437) (lf 109412288176132714901618730) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 96768768688270) (lf 7852499029) (lf 114852675792889672658288700)) (node (lf 113811198697607) (lf 2039993) (lf 9150593986187708924056) (lf 3326251)) (node (lf 7969714099905612644488) (lf 1630279) (lf 1843297) (lf 3490145)) (node (lf 10805780625) (lf 1695823) (lf 138554371817676) (lf 10200834072))) (node (node (node (lf 1006739467) (lf 14631329882) (lf 1006739467) (lf 1006739467)) (lf 12282388627) (lf 48934106488855) (lf 8658067553)) (node (lf 5570207763) (lf 103916399648923) (lf 14832853147) (lf 3473719)) (node (lf 6107389979) (lf 5973352521) (lf 1013430876934635680) (lf 3309933)) (node (lf 12282355879) (lf 14027448519) (lf 133605898215603) (lf 95667980976156))) (node (node (node (lf 13624500363) (lf 16242032718) (lf 13624500363) (lf 13624500363)) (lf 1548437) (lf 1777753) (lf 3293449)) (node (lf 14295408787) (lf 16980091067) (lf 68725987057749) (lf 3260741)) (node (lf 85837127663781805736280084) (lf 58829979639883) (lf 15168225446) (lf 3219847)) (node (lf 58827831861259) (lf 14027448521) (lf 16980582645) (lf 13825064995)))) (node (node (node (node (lf 1105927) (lf 138550143057966) (lf 1105927) (lf 1105927)) (lf 25841409253391) (lf 133604958691475) (lf 8389615707)) (node (node (lf 3154239499) (lf 138553498501216) (lf 3154239499) (lf 3154239499)) (lf 100617260679318) (lf 119311441666201) (lf 3440927)) (node (lf 118209782145171) (lf 1663171) (lf 139103053652125) (lf 3539287)) (node (lf 2214797329) (lf 6241787981) (lf 129758144512170) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 26941189365777) (lf 14832804051) (lf 139104597410012)) (node (lf 1187857) (lf 33539064487979) (lf 51133398212635) (lf 3440943)) (node (lf 1269787) (lf 12027664485213765386246) (lf 12987084341976316444752) (lf 3309923)) (node (lf 1008894837687255184) (lf 61028331806791) (lf 1648378493627121710) (lf 10201096216))) (node (node (node (lf 2885804043) (lf 15705071722) (lf 2885804043) (lf 2885804043)) (lf 16308920467) (lf 65426780905495) (lf 3187075)) (node (lf 5570256915) (lf 103366643826842) (lf 14698569883) (lf 3391803)) (node (lf 102814874558611) (lf 14027399367) (lf 133056612294850) (lf 3482023)) (node (lf 3288670247) (lf 936862535504150670) (lf 133605831098546) (lf 113260167282716))) (node (node (node (lf 24740957921293) (lf 123159664394326) (lf 24740957921293) (lf 24740957921293)) (lf 1499191) (lf 53332287348809) (lf 3244303)) (node (lf 1237015) (lf 16980091037) (lf 68725987057693) (lf 3211591)) (node (lf 8117414157133615939732) (lf 99740291179273090748661770) (lf 1908937) (lf 3416479)) (node (lf 129204361715851) (lf 123709085556881) (lf 8121147479) (lf 15704342563)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 11142049619144025096206) (lf 8043744303020015894674) (lf 8255135803)) (node (node (lf 5301723143) (lf 16912449637) (lf 5301723143) (lf 5301723143)) (lf 66524279021593) (lf 136903762026649) (lf 3178789)) (node (lf 48930482233367) (lf 696397) (lf 9298167940976811278492) (lf 3473755)) (node (lf 53328528777241) (lf 7315496973) (lf 68726792478797) (lf 119856431841296))) (node (node (node (lf 22541666230281) (lf 16241868858) (lf 22541666230281) (lf 22541666230281)) (lf 1450159) (lf 16443449557) (lf 1056891)) (node (lf 82209907429036952849072136) (lf 67624059232283) (lf 67626072629275) (lf 3244337)) (node (lf 6107144219) (lf 14430101703) (lf 12987084341976047943712) (lf 3342697)) (node (lf 811043) (lf 43435743043599) (lf 15638077617) (lf 119856968712216))) (node (node (node (lf 80396297311661228071944203) (lf 16644595832) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 133603213598867) (lf 12618104419007622332438) (lf 3293443)) (node (lf 14161207443) (lf 33539064438813) (lf 53332555817045) (lf 3522875)) (node (lf 120409073868939) (lf 14564335817) (lf 958565) (lf 3342709)) (node (lf 7046832169) (lf 53331750412361) (lf 1675407238955302996) (lf 10469810204))) (node (node (node (lf 86321394720907) (lf 136353804124246) (lf 86321394720907) (lf 86321394720907)) (lf 30239992635415) (lf 66526426882073) (lf 3326229)) (node (lf 5838675991) (lf 12685025441) (lf 139103322218715) (lf 3457359)) (node (lf 2214813711) (lf 129206375243915) (lf 61030211084363) (lf 3408255)) (node (lf 128654538793098) (lf 14027399313) (lf 66528440393817) (lf 100067235512366))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117659421818926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 47834460741651) (lf 136905641238745)) (node (node (lf 1140973579) (lf 16242131034) (lf 1140973579) (lf 1140973579)) (lf 11437512781245968695318) (lf 66526963769369) (lf 3244315)) (node (lf 5838659591) (lf 12349472928) (lf 139103053766813) (lf 3277139)) (node (lf 157232310468622) (lf 8043708269824413548682) (lf 109412288176133265261609034) (lf 3309953))) (node (node (node (lf 9597689991) (lf 128655075131446) (lf 9597689991) (lf 9597689991)) (lf 97318524510375) (lf 5704933397) (lf 68726792364093)) (node (node (lf 96216999387271) (lf 16913416316) (lf 96216999387271) (lf 96216999387271)) (lf 16711622839) (lf 9150593986187843240136) (lf 3326245)) (node (lf 119307817394327) (lf 1745097) (lf 1794255) (lf 3375457)) (node (lf 10805813393) (lf 14832771277) (lf 15906726093) (lf 136349106503696))) (node (node (node (lf 109960827576454) (lf 14362001475) (lf 109960827576454) (lf 109960827576454)) (lf 1378131176212152338) (lf 65426915254355) (lf 974959)) (node (lf 1543675923) (lf 11585104750433446215706) (lf 12765696388194831515674) (lf 3359031)) (node (lf 6107127827) (lf 5436416071) (lf 15101272225) (lf 3506539)) (node (lf 10846892702916925472774) (lf 12322920481182758551566) (lf 134706483716307) (lf 136349643374616))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 1548473) (lf 14430134423) (lf 3514795)) (node (lf 46731190542357) (lf 12685107357) (lf 51133398294557) (lf 3178821)) (node (lf 51129237069845) (lf 1663051) (lf 15571108038) (lf 3506553)) (node (lf 32438747488267) (lf 12396576851988690042896) (lf 16980549875) (lf 11677319203)))) (node (node (node (node (lf 1204363) (lf 128654538260526) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 133605092925651) (lf 136904768684216)) (node (node (lf 3154255887) (lf 128657893703776) (lf 3154255887) (lf 3154255887)) (lf 101167352135846) (lf 136904298930391) (lf 3522845)) (node (lf 100615582834823) (lf 680003) (lf 123709890863261) (lf 3408215)) (node (lf 2214830105) (lf 5436448843) (lf 130307900334251) (lf 95667175669776))) (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (lf 96768768655502) (lf 6241820693) (lf 114852675792889672121417788)) (node (lf 927820697673220230) (lf 16711622809) (lf 1794139) (lf 3375405)) (node (lf 7969822190145161576596) (lf 47834058006599) (lf 53332555800657) (lf 3514795)) (node (lf 123705863905425) (lf 44535523139655) (lf 7449960527) (lf 95667712540696))) (node (node (node (lf 2885787659) (lf 15033172035) (lf 2885787659) (lf 2885787659)) (lf 16308953267) (lf 65426915254295) (lf 8658034785)) (node (lf 1812127763) (lf 103916399583387) (lf 121510733439179) (lf 3506487)) (node (lf 50031738707987) (lf 7047094345) (lf 1859683) (lf 3342701)) (node (lf 11745419399) (lf 14027448463) (lf 134156727894226) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 2007229) (lf 53332287348821) (lf 3457291)) (node (lf 10537345173) (lf 139100906021021) (lf 53332555767837) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 50033081278475) (lf 1908841) (lf 3309947)) (node (lf 90068884478223274941366282) (lf 15101206735) (lf 16712114389) (lf 14362001443)))) (node (node (node (node (lf 1006706695) (lf 102266795671606) (lf 1006706695) (lf 1006706695)) (lf 61026049810471) (lf 133605361377491) (lf 8389615675)) (node (node (lf 5301723147) (lf 15704342629) (lf 5301723147) (lf 5301723147)) (lf 1515577) (lf 136903762043033) (lf 3473695)) (node (lf 963853893275631750) (lf 1728707) (lf 9298167940976811344076) (lf 3359067)) (node (lf 6509830169) (lf 7315529805) (lf 129758144315562) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 123157785346106) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 16443416787) (lf 139104597409980)) (node (lf 44531361882121) (lf 33539064487963) (lf 67626206978075) (lf 3457327)) (node (lf 1946378259) (lf 13893181639) (lf 12986944727638820388896) (lf 3342691)) (node (lf 319523) (lf 44535523106831) (lf 15906709713) (lf 13087473688))) (node (node (node (lf 5033287691) (lf 1982531) (lf 5033287691) (lf 5033287691)) (lf 102816619585683) (lf 12618104419557713788998) (lf 3195139)) (node (lf 5570453523) (lf 103366643761306) (lf 14698504347) (lf 3440955)) (node (lf 102814874558603) (lf 14564270279) (lf 827491) (lf 3178869)) (node (lf 3825541159) (lf 1712209) (lf 2007157) (lf 117658213859356))) (node (node (node (lf 42333143965709) (lf 14362124374) (lf 42333143965709) (lf 42333143965709)) (lf 31339772796967) (lf 66526963769431) (lf 3457297)) (node (lf 1677910035) (lf 16980091037) (lf 105181121531399715726983244) (lf 3162443)) (node (lf 8117414157133615939724) (lf 99740291233316286277107722) (lf 16712016073) (lf 3539325)) (node (lf 129205167022219) (lf 14027432081) (lf 8121147447) (lf 1982499)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 11142328842871013457958) (lf 1744981) (lf 13946297033705294348346)) (node (node (lf 43433863536647) (lf 16242262122) (lf 43433863536647) (lf 43433863536647)) (lf 1515703) (lf 136904298930377) (lf 3195173)) (node (lf 48932092911641) (lf 11953940565911115726914) (lf 1843419) (lf 3490139)) (node (lf 53328528777233) (lf 14027432139) (lf 68726792478765) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 136351925076026) (lf 40133852274697) (lf 40133852274697)) (lf 11879702673) (lf 16443482325) (lf 1056887)) (node (lf 7674566190327676371080) (lf 67623924949019) (lf 12765696388745191374922) (lf 3162419)) (node (lf 32437539397651) (lf 13893165191) (lf 15101305049) (lf 3359083)) (node (lf 1315106069726691362) (lf 61028197556239) (lf 15839592656) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 16912449603) (lf 10403029131) (lf 10403029131)) (lf 1515699) (lf 14564384979) (lf 3326211)) (node (lf 12013756563) (lf 68723570860077) (lf 53332555817037) (lf 3277117)) (node (lf 981870491076804746) (lf 15638077641) (lf 15638225095) (lf 3252619)) (node (lf 7046897705) (lf 44535523123217) (lf 139104933028083) (lf 128653330300956))) (node (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 65424633258023) (lf 66526963769429) (lf 3375385)) (node (lf 47832447000599) (lf 12416589985) (lf 139103053766869) (lf 3490127)) (node (lf 2214780943) (lf 129207314800843) (lf 61030211084331) (lf 3441023)) (node (lf 128655344099466) (lf 15101206673) (lf 113643749955258445950943320) (lf 102266258800686))))) (node (node (node (node (node (lf 1138823) (lf 119858445107246) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 50033618214931) (lf 136905574121688)) (node (node (lf 43431850270731) (lf 136354072559706) (lf 43431850270731) (lf 43431850270731)) (lf 11437512781245968597014) (lf 136903762043093) (lf 3326235)) (node (lf 5838921751) (lf 103366442483872) (lf 139103322218709) (lf 3293523)) (node (lf 157232310435854) (lf 8634004080183119200394) (lf 109412288176133265261609002) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 16241836086) (lf 10134560903) (lf 10134560903)) (lf 97318524477583) (lf 7852466261) (lf 114852675792889672658419804)) (node (node (lf 113811198713999) (lf 138555109113976) (lf 113811198713999) (lf 113811198713999)) (lf 136901614297241) (lf 8265118743802991411352) (lf 3211559)) (node (lf 119307817394325) (lf 1745101) (lf 1761487) (lf 3408225)) (node (lf 123705863938193) (lf 15906513101) (lf 139104127639757) (lf 138548129792016))) (node (node (node (lf 109961364447366) (lf 14362894422) (lf 109961364447366) (lf 109961364447366)) (lf 1378133375235407890) (lf 48934106587159) (lf 1720445434587955310)) (node (lf 1812111379) (lf 11585104749883086422042) (lf 14832853203) (lf 3408183)) (node (lf 3959644171) (lf 7047028807) (lf 15101206689) (lf 3539307)) (node (lf 10846928731713944436742) (lf 12322920481182758518798) (lf 134706483716275) (lf 138548666662936))) (node (node (node (lf 11476885643) (lf 13825253454) (lf 11476885643) (lf 11476885643)) (lf 1515669) (lf 14430036119) (lf 3547567)) (node (lf 1243039678521843730) (lf 16980091067) (lf 51133398229021) (lf 3195205)) (node (lf 51131384569883) (lf 50033081294923) (lf 15571108006) (lf 3539321)) (node (lf 58827831894059) (lf 12396644407632368042000) (lf 16443662549) (lf 12214255651)))) (node (node (node (node (lf 1597579) (lf 16241770542) (lf 1597579) (lf 1597579)) (lf 61026184060971) (lf 133605361361107) (lf 1121530463204868280)) (node (node (lf 5301739535) (lf 16242180192) (lf 5301739535) (lf 5301739535)) (lf 101167352135830) (lf 123709622509721) (lf 3359007)) (node (lf 118207768879239) (lf 811075) (lf 139103322218653) (lf 3424599)) (node (lf 2214830097) (lf 6241755211) (lf 130307900137643) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 113262180548666) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 7852433429) (lf 139104664527069)) (node (lf 927837190414786698) (lf 16711622809) (lf 67626206978131) (lf 3359023)) (node (lf 7969822186296669536392) (lf 47834057990151) (lf 53332555800609) (lf 3539297)) (node (lf 15100813465) (lf 61028331806795) (lf 7449960495) (lf 100065759117336))) (node (node (node (lf 5033271307) (lf 15033983072) (lf 5033271307) (lf 5033271307)) (lf 12550824083) (lf 47834326425623) (lf 1729453183732744288)) (node (lf 5570224147) (lf 102816351084699) (lf 121510733439131) (lf 3522871)) (node (lf 50031738707979) (lf 5436416009) (lf 1594329250314862626) (lf 3244399)) (node (lf 12282290311) (lf 13893197967) (lf 134156727894194) (lf 102265050841116))) (node (node (node (lf 1155085) (lf 138552290541646) (lf 1155085) (lf 1155085)) (lf 2007189) (lf 66526426882133) (lf 3244301)) (node (lf 117108525703317) (lf 1548445) (lf 68725987057741) (lf 3342661)) (node (lf 121506840682651) (lf 58829174300683) (lf 1621353596925313064) (lf 3375485)) (node (lf 102816082649227) (lf 14027448465) (lf 16980549845) (lf 14630469667)))) (node (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 61026049810447) (lf 133605092909203) (lf 8255266907)) (node (node (lf 43433863536651) (lf 1982565) (lf 43433863536651) (lf 43433863536651)) (lf 66524279136297) (lf 136904298930389) (lf 3490079)) (node (lf 963870385950048390) (lf 1859779) (lf 8265136760400524181660) (lf 3391835)) (node (lf 6509830161) (lf 5436448781) (lf 129207784521898) (lf 113259361976336))) (node (node (node (lf 13356032135) (lf 12483076154) (lf 13356032135) (lf 13356032135)) (lf 1369121227708629008) (lf 14295916693) (lf 139104597278908)) (node (lf 82209907356971112272592904) (lf 33539064422427) (lf 50033349713947) (lf 3506479)) (node (lf 1946378251) (lf 14430052551) (lf 12987084341976316444704) (lf 3211625)) (node (lf 352291) (lf 61028331806735) (lf 15906709681) (lf 113259898847256))) (node (node (node (lf 2885902347) (lf 1982659) (lf 2885902347) (lf 2885902347)) (lf 133603213631667) (lf 12618104419557713788950) (lf 3227907)) (node (lf 10403111059) (lf 102816283967642) (lf 990912328639266970) (lf 3473723)) (node (lf 120409073885339) (lf 15638012103) (lf 860261) (lf 3277173)) (node (lf 2751782921) (lf 53331750412365) (lf 68727597867093) (lf 119857237147676))) (node (node (node (lf 9887797121270329483274) (lf 128657222615126) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 31339772796951) (lf 53332287348761) (lf 3522833)) (node (lf 1677910023) (lf 12685090993) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 16712016073) (lf 3359103)) (node (lf 102266259726474) (lf 15101206729) (lf 7986667575) (lf 16643981347)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 11142328842871013457934) (lf 5973385299) (lf 2072701)) (node (node (lf 5301985295) (lf 136355146301546) (lf 5301985295) (lf 5301985295)) (lf 12416639129) (lf 123709622395033) (lf 3227941)) (node (lf 84628054144109948558278664) (lf 1646787) (lf 1843415) (lf 3539291)) (node (lf 53328528744465) (lf 14832738507) (lf 13429720636300764741676) (lf 9664503824))) (node (node (node (lf 9740205152083657170950) (lf 138550948364346) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1450129) (lf 16443416725) (lf 1056879)) (node (lf 7674638256168252850316) (lf 11584825526706189451290) (lf 12765561280206010400794) (lf 3277107)) (node (lf 32437539397643) (lf 14430036103) (lf 15101305041) (lf 3391851)) (node (lf 1368103) (lf 61028197523471) (lf 15839592624) (lf 10201374744))) (node (node (node (lf 11476770955) (lf 16913031292) (lf 11476770955) (lf 11476770955)) (lf 1548467) (lf 119311441748167) (lf 3350935)) (node (lf 14161240211) (lf 68723570860061) (lf 68725987057755) (lf 3309885)) (node (lf 981886983818403986) (lf 15638143177) (lf 15638225063) (lf 3375481)) (node (lf 7046766601) (lf 53331750412305) (lf 136905641320661) (lf 16241623068))) (node (node (node (lf 112159850864778) (lf 123159932829786) (lf 112159850864778) (lf 112159850864778)) (lf 65424633258007) (lf 53332287332377) (lf 3424537)) (node (lf 3691175955) (lf 12617973936) (lf 121510733455517) (lf 3539279)) (node (lf 1812127759) (lf 129206509461643) (lf 59930564976683) (lf 3473791)) (node (lf 3020251149) (lf 8265082710607389065360) (lf 113643749955258445950943288) (lf 11677491246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3a454c35b0651 0x1d8c359468f8ef2 0x22b609982d29157 0x1592457c7630ec1) (w 0x124c19448b18aa2 0x1abe3bc86ae8927 0x1d863b087630e51 0x1c92459c6010a76)) (q (w 0x1ddc32348b58d1e 0x1de43af46698cd2 0x22e63bc8724916f 0x1c943bbc7790eed) (w 0x14ec45ec6471177 0x1b463bc86d0917f 0x1b123bbc7770ebd 0x7c416848b7916e))) (q (q (w 0x230e33386989183 0xa42462c257051d 0xb42463c10d0392 0x1e0432348c984ae) (w 0x191c33387829197 0x1d4c34a46998d32 0xcac22a48cd8d6a 0x2346079828e919f)) (q (w 0x234e18983170b21 0x235630b86191065 0x201246bc14b0309 0x20a246cc8110be6) (w 0x207246dc5f30bee 0x237646d887b0bea 0x4246fc1e7043d 0x1da435e48e184b6)))) (q (q (q (w 0x6f4122869b0d7b 0x2396466818491c7 0xae615c82bb0446 0x239e0ca80f9030d) (w 0x16f2474c693030d 0x15c42df48eb8b46 0x23be24a860c91db 0x42478c5dd0ba1)) (q (w 0x1cb439548f3908e 0x1bee3a986fa91eb 0x1b2237ec72d0df9 0x22d429c46618cc2) (w 0x1c563bc871491ef 0x184c41f48f98e4a 0x199436c48fb9066 0x23fe3b986d291fb))) (q (q (w 0x23f438e49018d22 0x240e425801091fb 0x42482c7150edd 0x197c3774907909e) (w 0x191a484c6a5063a 0x141c194477d8efa 0x1224249490b8a16 0x124e0e582288913)) (q (w 0x57a331c6630d69 0x1b120afc161001a 0x90416141618ef2 0x15542ac85848d6b) (w 0x243e33286cc921b 0x1c3a488c697050e 0x244e349870f8ec6 0x1de4385491588b2))))) (q (q (q (q (w 0x229a48cc75f122f 0x1a4a48dc87d0be6 0x17d440d491d8cc2 0x35c08b491f90da) (w 0x248e40c80109243 0x20aa35cc6670d71 0x140419449258bee 0x207423a8828924f)) (q (w 0x245c39249299042 0x1dc63b987709257 0x182a496c6650d2d 0x17cc448492f892a) (w 0x1cac29c493190e6 0x199435b472b8cca 0xc72332c6970442 0x17cc41e49338dca))) (q (q (w 0x128446e49359062 0x197c3524937891e 0x184117465f837a 0x24e62ee860a8d4b) (w 0xb4a49dc5e10c15 0x19c168493d85ce 0x7bc483493f85a6 0x7c42ca49419012)) (q (w 0x20842fa88909287 0x251e11d82fe928b 0x164a4a4c8ff0d8d 0x72c116494b8aa2) (w 0x1de437b494d8476 0x1c5a4a7c7250def 0x254e38689518ee6 0x1a524aac5510ba5)))) (q (q (q (w 0x25661e389578df6 0x256e32586491121 0x2576410864d1051 0x23a6364876311d1) (w 0x182a364c8ab0d91 0x6bc18084a104da 0x25640c348ab8546 0x258648a818692bf)) (q (w 0x235441c861b1105 0x258e0e5856891ab 0x1a960f786a505a9 0x424b2c8010021) (w 0x4ec43f49679086 0x7bc11549698fb2 0x61a4b6c0a912d7 0x25c6110896f919a))) (q (q (w 0x1a5c3c0c72d0f01 0x25ce34c81868d2f 0x25d6171824905a1 0x25de0848255051d) (w 0x25e61ad835f0b85 0x25ee40284751021 0x25f640485af1119 0x1f6444984e910fd)) (q (w 0x1cf63bc873c92ff 0x260616f81e70589 0x1b1a4c1c2d31069 0x1d7c30146c78ee6) (w 0x97413282d2930b 0x1b263648282930f 0x1a6c4c4c7690ca1 0x17fa4c5c1bd000a)))))) (q (q (q (q (q (w 0x1214300498d8ada 0x264616c82d2931f 0x1124c9c2e30601 0x1944002436186c2) (w 0x175431446518ca6 0x194e11d822c8c53 0x22de14388b70c05 0x1b4e36987730d61)) (q (w 0x265641e81e71021 0x1b6a4cbc3eb0651 0x166431646678cce 0x266616f862a8db7) (w 0x263a4cdc2990c01 0x1942cb498f8532 0x1d84301499d80c6 0x26862d18592933f))) (q (q (w 0x249a4d1c5a30c65 0x175431b492789fa 0x252416049a589b2 0x26a63a98742934f) (w 0x26ae31c826d0c65 0x1cfa4d6c2f10c6d 0x166431c473f8ee6 0x26c633382c0935f)) (q (w 0x1c0a4d9c5730b79 0x26d637287038ed2 0x1bd24dbc5d50c01 0xb9c31b46f58ed2) (w 0x26ee0df82869373 0xb1a4dec3350ac9 0x127419449bf8da6 0x1b1e36387169383)))) (q (q (q (w 0x270e30382690c19 0x16224e2c47b0c01 0x1ed400849c79352 0xc1413283029393) (w 0x144c486e49397 0x90c4c546e5863a 0x27361fb83289313 0xa4a4e7c54d0b9d)) (q (w 0x95c16b49d184ae 0x242648481bc93a7 0xb0a4eac43b0c65 0xd541a049d78cce) (w 0x1464193851a93b3 0x146e21e85cc8a33 0x14da4edc2e705a9 0x18da4eec63b08ee))) (q (q (w 0x2343c749df89f6 0x18dc40949e18ff6 0x60c489845693c7 0x22d429b49e58c82) (w 0x263a4f4c18313cf 0x3ec0c1498f8bea 0x27b612b85d293d7 0x6124f7c7730d21)) (q (w 0x1ddc30049f19202 0x22f429b47778c8e 0x27ce4a8877a917b 0x137c4fac647097a) (w 0xa6c09149f78c96 0xdb437249f98076 0xd4c2b449fb86ce 0x23a414249fd86ba))))) (q (q (q (q (w 0x2806132860a93ff 0x17f2501c3a90b55 0x15942e6856d0baa 0x281e2b885c2940b) (w 0x282622c892b0a75 0xc02505c14b0305 0x27bc38b4a0d8346 0x52c2618a0b0e2f)) (q (w 0x101c20186e493df 0x127c24c8328941f 0x270624b89c09423 0x130a4e6c3f11399) (w 0x284e30b836b0276 0x1c6a50aca030b79 0xb423a1c7430ea6 0x14ea50bc26304da))) (q (q (w 0xf7c0c28a19916a 0x4e40c14a1b811e 0x3ec23b8914943b 0x63c3d44a1f93d6) (w 0x940234a218f0e 0x130a012c0c1017e 0x14da023c61309be 0x612511c4c111f2)) (q (w 0x1a5e04f86470d2e 0x1642512c2570ff9 0x98c2e94a278b4e 0x9342e74a298b9a) (w 0x28b617282d49457 0x1ff2487c90f0e21 0x24741424a2f85a6 0x19242d188129463)))) (q (q (q (w 0x115c48981869467 0x286650c8182946b 0x60a51bc4e11179 0x28e60838915922a) (w 0x1f2a4e9c1f513a5 0x1e043884a3b8322 0x191a3c0c4590c8e 0xbb43e5477b8ef6)) (q (w 0x137c2708813147b 0x278e26f89e3147f 0x278a520c4df1179 0xb9450649e389b2) (w 0x1bbe377831c9487 0x4cc0ab8a3b0305 0x29161798a0c9477 0x2902523c0370acd))) (q (q (w 0x22e43624a418c26 0x3e40ca82850a6e 0x1c4639687108d8b 0x1e0a45cc1070f01) (w 0x191c1638a498cce 0x293615483049497 0x1b3a527c8b50305 0xa143c186cf8dc6)) (q (w 0x3f414c8a518c8e 0x275e0a589d694a7 0xc1252ac2df0585 0x6bc1804a57852a) (w 0xb7c16887fc94b3 0x22d40c24a5b85b2 0x15445144a5d8a72 0x23e647c853894bf))))))) (q (q (q (q (q (q (w 0xc0a530c1070305 0x1c8c3ac4a638316 0x299618e85db0dda 0x1eb4533c23f1499) (w 0x62c0cb81950f1a 0x1ca4387845694d3 0x29b653488bc94d7 0x165a537c0db051d)) (q (w 0x17845154a7183ee 0x280650086369457 0x177419484310866 0x1ba418e45a78b4e) (w 0x159c01b83408dd3 0xcf42b54a738aca 0x29d62b88606867b 0x15aa53bc38514e1))) (q (q (w 0x1c1a08a7983a2 0x1544126825114ee 0x115c011800494ef 0x1d74385865708aa) (w 0x5240a2874f0ef2 0x14dc51185b30e4a 0x137c4bd8a6914da 0x29dc1d585211012)) (q (w 0x173c3098a7511b2 0x10c421a8807100a 0x204c194840f081a 0x1f943ff85a30b4a) (w 0x297c20085791002 0x10d430345b38aa2 0x16942b889c10652 0x169c409864b1012)))) (q (q (q (w 0x20042d98a331022 0x52c16345a794be 0x1c2e01b84688b67 0x17423a7c5d50c55) (w 0x29b62f08779849a 0x130a53bc0fb0f59 0x1bb418e4a7b8296 0x29f630986468ddb)) (q (w 0x28da53fc54d0b99 0x253c29c4a378c36 0x23124a7c08f078a 0x28f43fe48c5854e) (w 0xc7251ec14b0276 0x2a0620589b5936a 0x1c72541c23f0f19 0x2924323471d8e5a))) (q (q (w 0x2a1608382849493 0x18ca077c0ef0881 0x1ac1c244fd89fa 0xb0a543c5930b22) (w 0x141c3194a899492 0x137c31988129517 0x22ec29c4a8d89b2 0x130245dc4df14fa)) (q (w 0xb4a4f9c64713e6 0x242c3194a7d85ca 0x2a4616481f6951f 0x29cc4bd856d0bf9) (w 0x2a4e408880111b2 0xb5a54ac5710b79 0x23c0c24a978266 0xa3c019828c9533))))) (q (q (q (q (w 0x23c4ac81849537 0x2a7e047878c953b 0x106a550c2a50c15 0xc441a0441b862a) (w 0xe1618983848683 0xe1a1c4c3130711 0xc4c1c143878626 0x276618889d88707)) (q (w 0x15ba0f6c1b703d9 0x156c2ed456f8aae 0xcce18483328bb7 0xdca1bac30b06e9) (w 0x156c2ec43738616 0x91e0dc82468bb3 0x1682122c1b90489 0x15642cf45a18ab2))) (q (q (w 0x102e186840a8b3f 0x71a204c30d0811 0x6d40e241c7836a 0x7161848330836b) (w 0x263a198c1bb0a9d 0x6e4471454f8c9a 0x260630a898091c7 0x27ba4c7c61313ed)) (q (w 0xc2c4fd49ef8c36 0x27ee1868a0e93ef 0x294a45cc5f71171 0x64c5054a0f8bee) (w 0x196e32d800494a7 0x1232ec65d0009 0x195c00246558caa 0x1632c80048caf)))) (q (q (q (w 0x6f202dc66d00b5 0x1a740de46598d36 0x1a6e34f81bc8cdb 0x6f234ec6a10379) (w 0x1ab410541bd8d46 0x1a7e373831c8417 0x187218ec6eb0639 0x1e0c323461d8eda)) (q (w 0x191e3bf86468d43 0x1a22327c7850c9d 0x1d8c33f46898ee6 0x19d63a986748cff) (w 0x1a0202dc75300b5 0x1cb434546818e5a 0x19de37186768d17 0x1a32341c6e30d05))) (q (q (w 0x1da4398468d8dc6 0x1ab63b486f08d47 0x19b232ac76b0ca9 0x1dac34f466d8ed6) (w 0x195e3ae86568d3f 0x1ba234dc75d0d35 0x1d4400246e38eba 0x1a763a8869c800b)) (q (w 0x19aa18ec7510639 0x1c8c383466b8e46 0x196e391865a8dcf 0x19c2374c7230dd9) (w 0x1b8433d46718dc2 0x1a1e37086868cf7 0x1b0a355c6e10d55 0x1b8432e46c38dc2)))))) (q (q (q (q (q (w 0x155418783308cbb 0x1b8618b80108663 0x42375c8570021 0x214c00846ed90b6) (w 0x1c1e3ca80108de3 0x2902391c1971435 0x65450f472d8c96 0xae632182b88e63)) (q (w 0xf223a8c64b1175 0x1bec262845b02fe 0x1df432389510e1e 0x9a414747538ef6) (w 0x173c2b581d10ebb 0x2406d80e10682 0x14741c283270836 0x1644035851f0a42))) (q (q (w 0x169c52f85511296 0x1da647f82c28ec7 0x1f2a3b5c14114a9 0xea42e0476d8352) (w 0x204c2d48a8e8ee7 0x7ea3bfc8010c92 0xb4c168878380ce 0xb4c033815c8f0b)) (q (w 0x286e0fd82d69177 0x23c50fc7170309 0x295632d86c09483 0x2a8e300891908ad) (w 0x29823b4c7690d21 0x2a9e3e58aa58276 0x174a28dc4330a35 0x1f2a21ac5cf086a)))) (q (q (q (w 0x200c26c850d1426 0x2aa628e88070a42 0x177c40986491021 0x255c0c24aab8bc6) (w 0x4ec557c3c9155b 0x6a43c687cb011e 0x1fea558c18b0362 0x16ac2de4ab38bea)) (q (w 0x2ade080865c956b 0x130a55cc187020a 0x13a40a0862d120a 0x177c53a4abb85be) (w 0xcbc19686e4957b 0x2b064a8877a957f 0x136428487cb1426 0xf12561c6170b5a))) (q (q (w 0x2a7e1ea83fd153e 0x1db4562c4e91425 0x254437e8a9f0a96 0x2364561877b1196) (w 0x147c4008329157a 0x1484401836b0b5a 0x203428e88070c2e 0x100453f4a9f8ec6)) (q (w 0x254439f84c50b0a 0x2af42cc88d90ef6 0x178c31b8a8b147a 0xca454f88131216) (w 0xdac2d6851f1002 0x201c30b85211006 0x29fe3b1880d0a3a 0xb0c40986250985))))) (q (q (q (q (w 0x16643fe8a8b0296 0x1cfc3fd858504ae 0x1dec50788ff12a2 0x204446c854d0482) (w 0x10ec2e685d10f5a 0x29fc21884991382 0x201c2d6836b0c2e 0x148428e88051006)) (q (w 0x203440083290a3e 0x15342c244998ec6 0x1fec12b8a5a941f 0x16242fb862d03c2) (w 0x26a43bd876f0ffa 0x1c6c4a887151576 0x16b430b84e91426 0x36c20d4a5b86d6))) (q (q (w 0x15c446c877a94ff 0x147c5548a1512a2 0x203429088030b5a 0x15c446c4a8b87e2) (w 0x25442cc877b0b7a 0x185c2748a1314b6 0x1db452dc5ad100a 0x200c1f88a8b0a96)) (q (w 0x185c24c851f0a42 0x1db630f8763101a 0x1cd2545c0e10835 0x233a54fc3310cba) (w 0x178430448cf8802 0x2aee54185c29553 0x1742561c2a90601 0xbbc5614ac78802)))) (q (q (q (w 0x61a254c4a91593 0x64c04787471186 0x15343c680fb0b0a 0x29cc11f87ad0b32) (w 0x15c450384a10b7a 0x151430b88010952 0x1f2c1b585ad100a 0x1db4290880314b6)) (q (w 0x147c24c83f1064e 0x27ea254c763101a 0x116404d8095065a 0xf123b6c18708ae) (w 0x2ab60478a5b955a 0x4ec4f54acb947a 0x6a43d687cb159b 0x2a3a567c18b035e))) (q (q (w 0x204c40085a90bca 0x273a24cc4990952 0x1cfc16185850482 0x6344f5869111fe) (w 0xb9c17987fd0f96 0x15c450a44a985b2 0xa340e78964939f 0x18e250ac25702b6)) (q (w 0x14744034ad185ce 0x173224cc49915a7 0x279434c4ad58baa 0x204256bc0fb13d6) (w 0x141c4098649157a 0x125c55e45078872 0x2b6e324881115b3 0xff43c6818f1595)))))))) (q (q (q (q (q (q (q (w 0x28440d7854b07aa 0xdac51e84a90f5a 0x147c29088051006 0x166431f863b101a) (w 0x1d8c17987cb151e 0x204c55585070c6e 0x1264400832915b6 0x273c40844a995a6)) (q (w 0x200448588130c92 0x126425483f10ec6 0x1dfc2f288128a0f 0x1dfe24c84a90c92) (w 0x1eb407d81930ed9 0x1e342a5846b0942 0x230c387823f159e 0x15342c287470e82))) (q (q (w 0x281c2de8a730b32 0xdac3bf88110ae2 0x14744028803100e 0x202c400851f0a42) (w 0x18ec3b1880d0fca 0xfc41c5863f0c7a 0xe2e28384990952 0x1266465892d0305)) (q (w 0xc02254c0fd1545 0xe2c4074507852a 0x1d8e38b84c08e83 0x5ca3b6c23114ad) (w 0x4ec31b87cb087e 0x18da3bfc133147a 0x3f422b4a1185da 0x2a3e017801094af)))) (q (q (q (w 0x27da254c2990951 0x64c51a4aa3865a 0x2a1a51ac47b01f6 0x1ba43a54aab8b46) (w 0x1cdc2b74acb8b3e 0x27aa56dc66d15a7 0x99431b4add8326 0x17a62f48a0095bf)) (q (w 0x2b8609d84e90981 0x16f2571c2a31419 0x22bc572c5fd0ada 0xc02573c4bd0e32) (w 0x6543d682f30546 0x2bae1cf859095d3 0x18e4576c2f30f95 0x16a440384d909c2))) (q (q (w 0x14cc1ea85bc95df 0x232c47a85a915de 0x2bbe401880d0b5a 0x13642708aed0c6d) (w 0x2bc634f8ad295db 0x2bb4299834d07ae 0x2bbc194841d0bc6 0x23d42fe856d03ba)) (q (w 0x1df44658777115e 0x202c400880d0b5a 0x203c40388030ffe 0x28fc0fb859295df) (w 0x136454686390b8a 0xd941ce8ae6947f 0x2a1c2c8837b147e 0x169c52f84010aa2))))) (q (q (q (q (w 0x201c408880115de 0x2afa51fc8d9101e 0x10041618455029a 0x153421a85cd0482) (w 0x16242c2832903d6 0x16642d487fd05b2 0x10ac54689e30c6e 0x202c40084d909ba)) (q (w 0x16b42ea87e50ffe 0x8042d0414d86d6 0x1d240f5c58b0b0a 0xf5c2e686e30a9a) (w 0x14cc200840307b6 0x1cfc47a814d097a 0x232c333870f12a2 0xdac350877d0ef6))) (q (q (w 0x204c3ff880b0b5a 0x2bac543414d8baa 0x20342d385511346 0x236451f85d5029a) (w 0x201c4018801100a 0x18e24f1c80f1026 0x13642d48a3f85e6 0x283a55fc4e10f96)) (q (w 0x103454685cd0b32 0x200455f83290bc6 0x15342f185cc951b 0x16642d485850652) (w 0x14cc20083d50b7a 0x17f42b68a8d097a 0x22bc4a8873f11ea 0x20043be877b1196)))) (q (q (q (w 0x18da546c36b0b5a 0x2afc19485e305e6 0x200426c84e10f96 0x16a4178863495cf) (w 0x1022579c5e515df 0xf6c1eb8af5936a 0x12f4261853301a6 0x16143a2871d11ea)) (q (w 0x10343bc4af78b32 0x2bcc3bcc3290bc6 0x200454685f50ff6 0x17944d14a8d901e) (w 0x2bee2c8839f15f3 0x297c20683290aa2 0x2004546880d0b4e 0x18d2546c80f1022))) (q (q (w 0x16b41b58af704be 0x17342e8880d0a9a 0xca420e840d14be 0x2a342ea8ae715de) (w 0x202c40089e30886 0x204c40388030ffe 0x2bec54349e3901e 0x15442d38801151b)) (q (w 0x2bee30b8af7901a 0x203c409880713c6 0x16b41b589f493c7 0x12f41d6853293eb) (w 0x1c3c4a888f508aa 0x2bf63be877b1196 0x1c9c22a83b30a65 0x2bfe38c89510e1e)))))) (q (q (q (q (q (w 0xee4299892b08a9 0x2bf457f84bd075e 0x24ae00f83328773 0x17f457ec1dd0add) (w 0x2a0c2e04aff8eee 0x2022541c3d507be 0x144c19449e393c6 0x2c0e31c8b018a22)) (q (w 0x20040c887cb05e6 0x1dfc28887ca960b 0x2a0c29c477f9426 0x28f458187ca960f) (w 0x130c584c8010276 0xf140bd85389617 0x254437e88f50986 0x5ee1b5877b1196))) (q (q (w 0x10042c883650979 0x2c2a586ca5f0aa2 0x2c2e586880d06d6 0x1d1438e877f0985) (w 0x10342e6854d0b0a 0x2034194836b0bc6 0x20042cc85a70b52 0x1c9c5828b068eff)) (q (w 0x200c3bf8b0b12a2 0x25ec4038afb100e 0x2bda3bfc813101e 0x3ba57bc8030b5a) (w 0xf02077c5e3081a 0xca257dc3c51256 0x13843e580ef157e 0x203c57b877f09b2)))) (q (q (q (w 0x278c4bd84850f5a 0x201c40888091002 0x197c3a640ef9026 0x275621c89d48eff) (w 0x18dc4f1c25f0ba1 0xca42f184390862 0xca2582c8010b52 0x200458289d515e6)) (q (w 0x3be0778813101e 0xf141e086f31255 0x24ae240852d0d3e 0x1592579c7490b3d) (w 0x2c1e19b8b058ae6 0xbcc587c23f0605 0x66c3c687cb1623 0x1f2a0cdc18b033e))) (q (q (w 0x2ba60c5819115d2 0x3bc585818b11f1 0x204c256852b0756 0x1c1420448f9901e) (w 0xf5c261831d028a 0x27d43bd817b12a2 0x1ffc40585ad06d6 0x2c2e2a88b0682f7)) (q (w 0x169a589c0d30811 0x2c5e4078b159616 0x11d423e817b101a 0xd4c2de4b198902) (w 0xd742df4b1b86ae 0x9bc097435d8b82 0xa412885cf04d2 0xcfc087856b03ee))))) (q (q (q (q (w 0x297c1bd841712ca 0x252c2a88591150e 0x20040bd880d1632 0x120423584ad0756) (w 0x203c4bd847d08ea 0x5ee40884850f5a 0x1de640085a90ef1 0xcc420486e70e65)) (q (w 0x11c25e858501a6 0x189c3b787150e7a 0x2c7614f828e9633 0xcdc58fc4690b96) (w 0x2c644098779160e 0x166458a880d06d6 0x15aa3bcc111101e 0x105c4b2833f039e))) (q (q (w 0x16445438a5f06f6 0x23e2590c8010aa2 0x17d43fd87791506 0x1eb40bd86450bf6) (w 0x204423a847d090a 0x12f247cc46b12f6 0x2bea589c0471626 0x2c4c38d86fb1506)) (q (w 0x1a7c18e86f30e0a 0x1ffc4058b190b36 0x2c7c5834b1386d6 0x203458988f91636) (w 0x1fec08887791642 0x5ec32285f50bf6 0x120423584ad0756 0x203c4bd847d08ea)))) (q (q (q (w 0x5ee40884850f5a 0x204a3bcc23f0b85 0x108c19486270b52 0x23e62cc8801083a) (w 0xf6c1eb8af5160e 0x161429980d30a9a 0x1cfc3b888f50986 0x27d43bd88cb12a2)) (q (w 0x2c5c40685ad06d6 0x110c3ff880b0b32 0xbc01480bc962f 0xf7c0c5856b0f1a) (w 0x25942998537067e 0xdec1d1839d0e4e 0x1544586859112a2 0x297c20684170652))) (q (q (w 0x203c0bd8b171002 0x2b921bdc80f1616 0xf6c1eb8af50846 0x130c29980d307aa) (w 0x232c457895111ea 0xdac4fa877d0ef6 0x2c5c1bd880d0b5a 0x20443ff880b0886)) (q (w 0x297c407437b82f6 0xf221d1c3b90802 0x108e19784590036 0x15c4fac3310b15) (w 0x24cc39984230ca2 0x14cc1ed83d70dd2 0x1cfc37e88f50986 0x1dec465870f12a2))))))) (q (q (q (q (q (q (w 0x20342d6836b0efa 0xee420384030746 0x1ffc405837b100a 0x2c821bdc17b0fca) (w 0x34c54f43a3962a 0x12f42c28051003e 0x1cf41e083c50986 0x14cc39286f70e2a)) (q (w 0x15345144ae586d6 0x23e43b7873d0b0a 0x12f4069840115ea 0x203c3ff880b0986) (w 0x175c3134b178b32 0x62c39980ef0dd2 0x1dbc2c285370662 0x254438a89a90e4e))) (q (q (w 0x1ffc4058b170e36 0xe8c406852b1022 0x3be2cc84ad101e 0x23d458bca690a6d) (w 0x2c1c2a685850e8a 0x2b941ed83d701de 0x5ec3f287ff0b32 0x20341b585f30c8a)) (q (w 0x20442fa87fb0746 0x12b4407837b11b2 0xc6457d40ef8756 0x195438286f30812) (w 0x14400f80d3000a 0xf041e284c3097a 0x14cc39286f70e2a 0x2b9611f85c08cab)))) (q (q (q (w 0xdac0778a830ca9 0x17cc3fd83a3101a 0xdec32285f511b2 0xeac3f287ff02f6) (w 0x3be40784ad1022 0xdac46586fd1255 0x204c2d1880d0b5a 0x1ffc405847509be)) (q (w 0x16420bdc4db09ba 0x5ec51f437b8aa2 0x204c27087cb09b2 0x5ee077881109be) (w 0x24ac37c873f03d5 0x1fec1d1880d06d6 0x5ec32285f50662 0x1b8c37487490e66))) (q (q (w 0x202c4bd848108ea 0x12b440883ab0ffe 0x136c26f84dd101e 0x10342e6417b81de) (w 0x15345838ae683d7 0x2c54406836b0b0a 0xe8e26f88130b32 0x13643bd873f147e)) (q (w 0x137c40984e10f96 0x2bdc585880c8df3 0x12b41d586f90b5a 0x3bc26f8813101e) (w 0x7ae2f181ea8df3 0x2a4a3a4c5db0bf9 0x1ccc3748343029a 0xdac2c2854d0662))))) (q (q (q (q (w 0x202c2cc85a3101a 0x136c26e83ab0ffe 0x201440784df1026 0x22bc077817b0df2) (w 0x28fc3bd873f0efa 0x204c27087cb09b2 0x2aaa0a6c0ef09be 0x5342d6880d0aa2)) (q (w 0x12b41d58801157e 0x3bc26f8813101e 0x2b9c2b98778829b 0x204c1ea83df0f1a) (w 0x1be640780ef09be 0x1be4495ca690a75 0x5ec1d1874511ea 0x53446c80ef0c8a))) (q (q (w 0x1f2c26c8a3f101e 0x3bc26f881309c2 0x5362f285ce81df 0x19741b780950791) (w 0x14ec1ed83d70dde 0x168c406810514d2 0x2563f287ff1016 0x5ee1c9838f0781)) (q (w 0xf0402a801b0cb9 0x176c3bb43a3878e 0x1d643a4856f03ba 0x22bc34f86e90e6e) (w 0x283c2b243c18efa 0x11542b9832b075a 0xf0420e84210652 0x1c3c3ff880b1002)))) (q (q (q (w 0x20343bd873f0efa 0x166430f85a30b52 0x297c46788b08df3 0x233e1918573156a) (w 0x115422c80cf0815 0x20342c283ad141f 0x203c19888cf0b4e 0x1ccc38183d50b32)) (q (w 0x204c27586e91266 0x202c1ed83d70df2 0x201407788110ffe 0x1cfc3be870f12f6) (w 0x25237cc8d90ef6 0xcb422a8459019e 0x1c3c3ff880b0782 0x232c47a86fd0efa))) (q (q (w 0x40432d40958c3e 0x153439c858506de 0xcac0ee85650ade 0x1ddc2fe85730046) (w 0x10ac194845708aa 0x25420e83190842 0x1c3c3f287ff1002 0x1dec39f877d115e)) (q (w 0x168c40685a90b32 0x2561788ac28047 0x66c3d683198316 0x1d542b687488337) (w 0x153419886a30aca 0x5ec2c2832b0eab 0x2034011831b071e 0x1df4457861f0b46)))))) (q (q (q (q (q (w 0x166437e877b0e7e 0xe8c38440239196 0x115422c80cf0816 0x16141dd81888637) (w 0x28140698551101a 0x230c200844f0816 0x1cfc3be88af0d42 0xe8e195880f0ef6)) (q (w 0x113e2d385731161 0x113c406836f0b09 0xe8c22b81010cba 0x24cc39987030662) (w 0xcb419786e90dde 0x202c407831b0656 0x1df438787e50ffe 0x232c37e877b0e7e))) (q (q (w 0x204c27784eb0b32 0x3bc40886f90046 0x8e46c897b100a 0xeb422785851019) (w 0x1c0c1988a0f0656 0xf6c37489330e66 0x203c2cc87ff1016 0x233e1d083868df3)) (q (w 0xc6e1ed832d0635 0x28163be88af15fd 0xdec406836f156d 0x115c0be83c506ca) (w 0x14ec50286210746 0xcc4507832f1506 0xf0439b87330e06 0x1a7c37486ef1266)))) (q (q (q (w 0xc6c40788f51016 0x1df438788cb0dfa 0x1ce21e0c7ff0fca 0x115c50283a30dce) (w 0x18cc0be87550baa 0x204c29d83c50656 0xe641c9838f02f6 0x1ffc18d83c109de)) (q (w 0x22bc38784d90fca 0x232c47a86fd0efa 0x25ec40280ef1022 0x204a0bdc02311b2) (w 0x8c0bd84eb1356 0x168c4d5402389b2 0x14ec1db8ab882f7 0x124461872914d2))) (q (q (w 0x11544b287130e1e 0x28a437784010832 0x113c1a1832b0672 0x1f943ff880b0b4e) (w 0x15444bd88d9100a 0x283a0bec5ad101a 0xc6e1d983db136a 0x11541ccc40114bd)) (q (w 0x103c52f43a3901e 0x25921e0c8010652 0x22c420c86218672 0xde41e085731452) (w 0x5f44a5837b00d6 0x15440bd881309de 0x5f62d6880d09b2 0x1b9e2fe8afd0c01))))) (q (q (q (q (w 0x203a4dac69f0e6e 0x3bc403802302fa 0x13ac0bd881282fb 0x8c2d6880d02fa) (w 0x1c8427b402389b2 0xde42c8417d8dc6 0x148c01144f78b4a 0xc1a011c0ef100e)) (q (w 0x197c39d4a0f847e 0x1804373820703ba 0x1d7c313862b0bfa 0x115438689170ee2) (w 0xf6c1d98a5f0802 0x1c3c3948b169507 0xf5c54185d70636 0x20443f287ff1016))) (q (q (w 0x20340bd8813100a 0x203c01188d90b5a 0xd0c56d431b81de 0x1804549820703ba) (w 0x202c313862b0bfa 0xd0e46c88110fca 0x15cc1bd83790781 0x2b52541c8b1089e)) (q (w 0x22bc22a83430802 0x1c9c39489170ee2 0xc6c40985330e4a 0x154440283ab02f6) (w 0x16b44068a830656 0x201c01188d9101e 0x2f43c6431b81de 0xf7c0c5805f00c6)))) (q (q (q (w 0xce4299853712ca 0x169c394835906a6 0x11541bd85970e1e 0x15442008419099a) (w 0xc6c52f80bd8656 0x20142d6880d1506 0x201c407802311b2 0xcac1d1431b81de)) (q (w 0x236440288071506 0x167432f4339901e 0x189c2fe81dd0e76 0x1df44578777140a) (w 0x2b921a1c77b0ee2 0x20341a185d70df2 0x20443f2880b0672 0x1df4387880501de))) (q (q (w 0xf6c1ea877b0e7e 0x14cc1ef878d07ae 0x236418d88cb11ea 0x66c40943398046) (w 0x236418d88bd0672 0x168c57240238046 0x201c29180228637 0x148c4bd402381de)) (q (w 0x8e07788070046 0x6d2077c58d0ac9 0x7d431043398d52 0x15441bd85970b4e) (w 0xe0431083c08687 0x10643fe834306f2 0x5ec4098a5f0c2a 0xd0e40780231506))))))))) (q (q (q (q (q (q (q (q (w 0x133405e844f06f5 0x13644bd880514be 0x15ac1ab8566817b 0x190405e834286b3) (w 0x2b4205ec80f0046 0x135450d43438742 0x3cc46181828747 0x73c30089d10ece)) (q (w 0x56450a8965052a 0x17541d184d70266 0xe8e12b8ae90ba2 0x18da1a1c343070d) (w 0x26d42ea85d10596 0x14dc1ed83d70842 0x22bc39289e51432 0x1f2c349868f0322))) (q (q (w 0x135c09981571476 0xe8c3fd81070686 0x19041d587ff1016 0x18643fe86111026) (w 0x25ec40780bd101a 0xd0e4088023100a 0x56c26b806b13b5 0x1ff430888130686)) (q (w 0x8c05e880d0c32 0x18dc2e482d28687 0x203c1a184d305ce 0x18643fe86111026) (w 0xd0e01180bd101a 0xe1e2e8863105a5 0xa5c04d865b0671 0x61c1448137026a)))) (q (q (q (w 0x1fec0838a61050a 0x1b3c1c3824104ae 0x64429b872f1186 0x20443f287ff0996) (w 0x203c4bd88050c82 0x1f2c26c86190ffa 0x184440983430a0a 0x2f601180bd101a)) (q (w 0x14da19cc2571279 0x131c05e438794d6 0x171454640bd8686 0x297c40085a31346) (w 0x184c409880f0756 0x2f44038617101a 0xe7c54343438046 0x168c1d1c55106f6))) (q (q (w 0x204c40783ab1002 0x201c30b880d0c26 0x2f61a18023017a 0xd0e16b825f05a9) (w 0xf061ad835f11d5 0x60a05ec5230179 0xa64142444f91ee 0x133612082570ff6)) (q (w 0x179426ac2510b9d 0x55416a459d8aa2 0x204c2ce880c8c43 0x184c30b87fd101e) (w 0x8c05e88070c36 0x2f63ae85ce8047 0xdc06d80e103a2 0x15cc1ac88b10836))))) (q (q (q (q (w 0x1676192855114be 0x2ad2318c5731569 0xfdc28e85730b3a 0x2024407838b0646) (w 0xb64315459d8046 0x1d7635183308e77 0x1672318c3230c61 0x167601188090a3e)) (q (w 0x115a4dac57311d5 0x127e235849f14ee 0x20324e8c2570519 0x2c32502c5ad136a) (w 0x1f2c509880d0b46 0x147440384d90a1e 0xdac3aa8584942b 0x16f440684030b32))) (q (q (w 0xd541af83c1093e 0x1cfc50a854b08d6 0x1dec38788af12a2 0x201430f88110efa) (w 0x1474403851f11b2 0x203c1c583f7140a 0x127e2ce80231012 0xf042d183a30a95)) (q (w 0xfdc24f8617101a 0xe2c2ce83ab1002 0x202428e8807101e 0x24b4567449f8046) (w 0xfdc502849f1196 0x20142ce880f0716 0x1474403851f11b2 0x20323aac0231012)))) (q (q (q (w 0x201c3aa861715f2 0x2024407859d0a3a 0x255c1e2459d8046 0x1d8e3b181828eab) (w 0x20242ce8541093d 0x13cc29c40238046 0x140c27f8328893f 0x140e11f830489ff)) (q (w 0x24ca2cec5d50c11 0x1cac4654a158dea 0x286e01b81d08e57 0x159251dc5a90c65) (w 0x182a50dc5671436 0x16942c84a6b88d6 0x1244243832894ef 0x15941aa8a72890f))) (q (q (w 0x128c24d83288923 0x2a1e15783049507 0x22a2546c5711385 0x270a454c439074a) (w 0x16942de4a938aee 0x2ade157860c9557 0x289a567c2a10c11 0x3ec5044a2786f2)) (q (w 0x5144fb4ad5832a 0x2b9e12a829295b7 0x2ba6174824905a5 0x2aaa57bc0e7023d) (w 0x117c52f4aab939a 0x200445885510922 0x2be61d5857108bf 0x2a8257dc023101e)))))) (q (q (q (q (q (w 0x15c40114afd8bc2 0xa942a88a1a95ff 0x203c0118aff0c1a 0xd7c4584b0b95f6) (w 0xf7c55d4b1586aa 0x1f943ff865507aa 0x110c32ac6410c8a 0x137c235880d06d6)) (q (w 0xd6c3184abb95fe 0x2aec256852886b7 0xeac4048b0b1026 0x15c455f86549577) (w 0xdac4008443090e 0x2afe011846b101a 0x1774567c571159d 0x17dc3fd8023101e))) (q (q (w 0x2c2c55d8abf100a 0xdac32a4abb9012 0x195640984df101a 0x11fc58c85991625) (w 0x2afe26f836b0906 0x195455f82af0f59 0x183422186410c8a 0x204c57f86070baa)) (q (w 0x183232ac023101a 0x15c40118abf854a 0x195440285f70ff6 0x177453a46558046) (w 0x203c55d86551627 0x195658588090046 0x8a55dc0f90305 0x1fec4078aa9054a)))) (q (q (q (w 0x148c40285710bee 0x19560118655100e 0x73e08681cf0521 0x1fea585c25705a5) (w 0x117a57ec5f715fa 0x654396445f8756 0x1eb457c880d0b5a 0x20244078023092a)) (q (w 0x203a57cc46b0caa 0x1ccc4fa445f88be 0xf5c4fd86e900ae 0x14cc211804707b6) (w 0x1bf4388871d0e7e 0x19a4465877b0e4a 0x117c40685ad06d6 0x20141dc840315fe))) (q (q (w 0x202c30984df15f2 0x195440487e50ffe 0x148c403405788d6 0x9442e843b980ae) (w 0x11ac495445f8bc2 0xeb447c84549017 0x166437c858509d6 0x202c1ea83d70b7a)) (q (w 0x20041ad84910a9a 0x1844402846b0756 0x1cfc40685ad1026 0x1dec392876f0e22) (w 0x18442d686691196 0xee457f8afb101a 0x1954404881300ae 0xeb6155860880af))))) (q (q (q (q (w 0x15c2ee83b98ae2 0x270a02bc023101e 0x15e011805715fe 0x19562e68a8b0b9d) (w 0x15dc37cc5e10c0d 0x203c1c5849d1017 0xca2011c02300ae 0x17b430540578b4a)) (q (w 0x17a621985e88bdb 0xdce49986f506e5 0x286a37ac47714ad 0x2ae247cc60d054e) (w 0x2a9a495c185026e 0x275425249c3941a 0x61a4fac5a30782 0xddc53b4a5781e6))) (q (q (w 0x1d863b0853694ef 0x61a545c3250a2d 0x169c5864aa7820e 0x1ba43ac85d88b4f) (w 0x115c25c818295f3 0x282c51285d08973 0x2bfe4618a0a95f7 0x2c36313842715f1)) (q (w 0xcac14a89bb0ad1 0x3f42ef84590c12 0x26ee40287ad094e 0x1de239dc5d50e75) (w 0xfa44cb4b1787de 0xfac2bb8ab4932f 0x15c437c4b198652 0x2c8620785cc963f)))) (q (q (q (w 0x168c1e089d50651 0x95c55984cc8783 0xc8c19384a49567 0x2c960838a0a9647) (w 0x160435f8245058d 0x41404284c3000a 0xc02002c8d70296 0x916134808584da)) (q (w 0x282c00280cf1445 0x163088b250296 0x26f235fca250ff5 0x28962a889bd8ae6) (w 0x182a593c7170311 0x15c447c42ad855a 0x2bf458a85a691f3 0x169a57ec8130c26))) (q (q (w 0x23143d645a7944a 0x41c07d87fd0ff6 0x288c22b814b01e6 0x1c5457e8a5f0802) (w 0x184c29b8725122e 0x29dc19448c59026 0xabc30585df0b8a 0x1eb437c857714be)) (q (w 0x2004462846b08ee 0x162a37cc0231006 0x27b416b854d03c2 0x1ff409984b704ae) (w 0x10042288a0b0306 0x1c9439e872f1186 0x1cf62fb87fb0c8a 0x1f2c3fe825714f9))))))) (q (q (q (q (q (q (w 0x288c57081330296 0x184c2fb87fb0e7a 0x231629b87250e2a 0x3ec2ef8afb0ff5) (w 0x20143d684a71376 0xabc2ce86269377 0x2c641f485bd0b32 0x204c30988010936)) (q (w 0x26ea2cec525100e 0xd6c2ce84a70862 0x245c39786cf1186 0x14dc39387710e4a) (w 0x203440988c50ae2 0x1494403880f0df2 0x8c4018527100a 0xd6e4078b1f1012))) (q (q (w 0xd6c2cec46b163d 0x169c401435b901e 0x1c9438a86130046 0xb944e145a78a6e) (w 0x1fec0838285052a 0x4ec3fe87cb04ae 0x174237cc2410296 0x133239dc2d30e76)) (q (w 0x1cec37c87ad01f6 0x184c099814b0ffa 0x95c00287fc899b 0x175433985d10142) (w 0x1fec08286270cae 0x6140c183710af6 0x101c26684c314c2 0x8c3f287ff0802)))) (q (q (q (w 0x1b3c4618613117a 0x1c9438a872f0cce 0x1629b87270ee2 0x1fec31682571321) (w 0x52c083857b0ffa 0x288c22b84bd0266 0x1dc42d3880d000a 0x1c9439389170e2a)) (q (w 0x23644bd88bd0a6e 0x2014404835b1022 0x201c40986130a4e 0x203c01188030a4a) (w 0x1d62002c80914d2 0x10c42f440a18dd2 0x17742a885cd0caa 0x2c2c3fe435b91b2))) (q (q (w 0x1fec0998a3d0296 0x22f439e85f71446 0x173a266c6170a6e 0x106c52f45a78482) (w 0x182c14789d504b2 0x1fec3d680f3054e 0x28f453089eb0306 0x201c40285dd0c6a)) (q (w 0xbd428b45e98b46 0x17f42ea89a30c6a 0xc941f588eb0ada 0xdea339c5a30646) (w 0x100425f873b86ca 0x20443398a5f1612 0x230c38a88af0bd2 0x14dc39787250e52))))) (q (q (q (q (w 0x203c1ad85a3100e 0x149c29280051012 0x1eb21adc0231006 0x25ec23b85dd055a) (w 0x149c402835b08d6 0x1440780231006 0x282c35f435b9012 0x12fe12080fb0d8a)) (q (w 0x3ec25f8ac708ad 0x2bbc14a8a830f5a 0x230c48b86070c12 0x1cbc39286450ae2) (w 0x20344008537099a 0x11ac53a44bf8bba 0x1ff225fc5dd097e 0x17a607d8ab31416))) (q (q (w 0x160412b82c70ff9 0x1be453084c30ff6 0x185c12085e90f5a 0x28f40a58a2e8bd3) (w 0xa544db46078266 0x3cc200828f0ba2 0x29840c184c10ff6 0x1c5445785e90c0e)) (q (w 0x1ca446186cf0cce 0x14dc266872f0e4a 0x12fc40888d912f6 0x203c1ad880d0c2e) (w 0x201c29388051012 0x1401188030a4a 0x1640480050336 0x200a0cdc4750a75)))) (q (q (q (w 0x137c40380230a4a 0xd6e00288091026 0x26aa25fc5710ad1 0x168c51f44cd8b52) (w 0x203c2f28aec8bd3 0x201c404800506b6 0x1601188030a4a 0x116a1adc8e105a5)) (q (w 0xb12303c4bd12a6 0x3ec0c3467391fa 0x1b16120828c8d7f 0x1401185211005) (w 0x8e1788300800b 0xbc437cc5eb0c6d 0xbc41d486348e7b 0x20041af86050652))) (q (q (w 0x17ac30747e58872 0x17ac31a460f8556 0xaac17f480185e2 0xbc440085b7118b) (w 0x17741d6460f8c1e 0x183c39e87e5101e 0x192c409864d1022 0x1cf617882fe8c1f)) (q (w 0x20223f2c0f913dd 0x12743a0460f8c1e 0x200607c89fe8e83 0x18d246cc5e50c6d) (w 0x1bf43a248e18bca 0x23f633382c48e8b 0x16a431986050b79 0x143a0860e8c0b)))))) (q (q (q (q (q (w 0x1d0617883028c67 0x18dc4bdc2690601 0x192440982f11323 0x151431989a39022) (w 0x183e002860f0a7a 0x2a32319c0850c15 0x15cc1c549b78c1e 0x20443268809101e)) (q (w 0x268a4ddc005136e 0x15a24d1c005136e 0xe2c1b180430052 0x6c4558880f0656) (w 0xdac4d18547035e 0x18fc4d58a33101a 0x200c32488130c1e 0x202428e88070a42))) (q (q (w 0x144db88110c9a 0x290450940439376 0x20343c6813b031e 0x143c47587790f96) (w 0x26ec02184d90a7e 0x148428e8803100e 0x193432488091026 0x1600289b71022)) (q (w 0x173a021c23105fd 0x73411643638aa2 0x20942d6881a8717 0x1f2e0f0821e8c1f) (w 0xb5a401c5d1104d 0x15442cb480783e2 0x204611c822c901b 0x8aa409c2df0c59)))) (q (q (q (w 0x175440149a383c2 0x26ae30a88149007 0x26de0a181470cb9 0xca24ddc61b14f5) (w 0x1682286c50d0a12 0x22c441349c3872a 0x28be0ab82d4944b 0x28ce3fd823b12f1)) (q (w 0x28f6017822703a1 0x28961aa835f1449 0x289441285af1465 0x170c51e8568944b) (w 0x16f41d083d29467 0x148459185711466 0x20942d6881b0a4e 0x97c31b8ab49467))) (q (q (w 0xe24035822f0abe 0x248a1c4c525079e 0xf4c05580a904a6 0x1fec2e885cd0712) (w 0x20942d6881b0b5e 0x10e421d8431104e 0x289440c8a330652 0x10ec21885cc8713)) (q (w 0x154427b83291467 0x8942d887fa947b 0x29dc2e0894b1036 0x15ac51983290b4a) (w 0x289440c88270aa2 0xbb431c43898712 0x296052822c947f 0x290631f814b0e45))))) (q (q (q (q (w 0x29a62b482250b7d 0x12942918a41103d 0x20542ca8a690ae2 0xfc43c788211286) (w 0xc9c1fa83a7073a 0x1fec1c48a2508d6 0xdec41344a58b62 0x29042da80ee9483)) (q (w 0x165c2a8882681df 0xffa077c38901de 0x28f44134a41847a 0x8aa51ec819144a) (w 0x7cc03285431482 0x12940778a3d070a 0x28941d585b10ff6 0x7c416a40ef8712))) (q (q (w 0x28f62a88a32894b 0xfa41944a41904e 0x206c1c48a251032 0x154a077ca4101de) (w 0x16d440c856513c6 0x10ec45489d50c6e 0x28941f483290862 0xe242d6881b1032)) (q (w 0xb1a4eac0ef104a 0x190c0a589bb0b02 0x29a4128881494d3 0x10ec41385d10482) (w 0x28941f483290862 0x20ac26f86671032 0x1cbc392871513aa 0x65c1ea863f0a76)))) (q (q (q (w 0xfb441083ef0f1e 0x20942d6881b0712 0x207a1c4c46b01de 0x16b440d83890a4a) (w 0x281a077c0ef104a 0x97c31b43898476 0x275652083288863 0xfa42d2855d0b79)) (q (w 0x20644ea80ef14ee 0x7f411743e9944a 0x15841e8822c9483 0x1fec077823b0b86) (w 0xfa61f488250b5e 0x25821e5c3cb01dd 0xf2c1f4456181f6 0x125c55589c08797))) (q (q (w 0x209440c89d487d3 0xf2c40d8a250b5a 0x20942d285c092c3 0x16c43fd823b0b5a) (w 0x16fc2ae859093ab 0x3bc4ea839d0476 0x16c43fd89610b4a 0xf2c40d85ad104a)) (q (w 0xf2e26c853681df 0x1156262895308a9 0x165c2c983a10709 0x286050874892a7) (w 0xc023a4c25b05a5 0xd7c194496185de 0xb5406e82d093ab 0x29a63928536944b)))))))) (q (q (q (q (q (q (q (w 0x61253ac1411301 0x18542ed4a7b8276 0x1b063608759048e 0xb12555c257111d) (w 0x6fc2b54ab185b2 0x1ae40df82209567 0x15b40df88b6956b 0xffa576c5650ad6)) (q (w 0x3640084aef873a 0x105620a8a2895f7 0x1f5257ec1cb0521 0xea428b4b098a0a) (w 0x15a258cc6370c6a 0x19bc03b433b8676 0xc42b5466f8cae 0x7944c54b23805e))) (q (q (w 0x6fc3624b2983c6 0x2cae2b685c28d8b 0x262a596c97900ad 0x18224c5c07100e6) (w 0x165a4eac25d13aa 0x1e5a1d0c5930742 0x25ca597c09f011a 0x17dc22b4b31813e)) (q (w 0x4e43e94b33820e 0x13cc29b4b35905e 0x195427b89d4966f 0x173418a8a3308ba) (w 0x17dc43849d58b9e 0x9743054a33903e 0x1a824eac5cf13aa 0x8e43d149b19362)))) (q (q (q (w 0x8a40308a8e9673 0xb5451280618456 0x2cee13485ce951f 0x16fc2e183a70b55) (w 0x1d863b086008b57 0x15aa59ec3590681 0x15442b34b3f8aa2 0x2d0e13282d09683)) (q (w 0x106a5a2c32b0ad5 0x9745a14b478866 0x137c27087e29687 0x1f8424287a89693) (w 0x221c24287ba9697 0x2d3e4e685c2969b 0xa4e14985cb0ad5 0x172e41a84e10f9d))) (q (q (w 0xcc25a8c23b0605 0xdac1e24b538e6a 0x1f5c279888896ab 0xf7c3d24b579692) (w 0x9a431b4b5990da 0x1b6e3b886da96b7 0x27ea460c2511181 0xb425aec36d06ce)) (q (w 0x8ec1824b5f85d6 0xb8c1694b618552 0xb944c3830096c7 0x2d9e0f8895296cb) (w 0x2b1a5b4c1f10b2d 0x2d5c4bf4ac78baa 0x1d2406f85d092ff 0x2d1e2678b468e93))))) (q (q (q (q (w 0xca25abcb230715 0x8b21f9c3f307f2 0xb657d802d0066 0xe9448589270a2d) (w 0x6f21fcc43d1602 0x19c169466b8cd6 0x2dae131826d142e 0x2db6116806303f9)) (q (w 0xbfa517c2ed145d 0x27343184b6f85ce 0x26e25b8c325063e 0xfe431c4b738bca) (w 0x1e0c4c343f98c6a 0xeb62f583ac96eb 0x18d25bbc3d50e55 0x15c41d64b798b46))) (q (q (w 0x19c3a4815c875b 0x130a5bdc2d105a6 0x7842494b7d86d6 0x2dfe0f385868927) (w 0x2e061a080090835 0xca2254c47b0951 0x2e162d28b838ae6 0x229a5c3c6b90e3d)) (q (w 0x2e264ad88930c9a 0x2e2e41e847b0f61 0x2e36414847b0f5d 0x2e3e23a847b0f79) (w 0x2e3c3e284771121 0x21cc24287b8971f 0x8aa5c8cb8f10f6 0x72c1174b938472)))) (q (q (q (w 0x2e560e5828c845f 0x2e5e44684770f81 0x2e663e18477111d 0x2afa5cdc0630451) (w 0x2e7e2358b9d8ae2 0x2cb25cdcb9b0459 0x18342d586090876 0x2aee0c68aba965b)) (q (w 0xc025d0c29d05fd 0x285a5d1c2af05ca 0x16942ca4ba583e2 0x15c4306437986f2) (w 0x3b60768130974f 0x9c2098c09f1035 0x18ac07182410baa 0x23fc3b8816b0586))) (q (q (w 0x38e30a82df0d12 0x154a5d4c5af11bd 0x68c5644553862e 0x2e8e0d18ba29593) (w 0x281227ec5e309f9 0x184c3b54a058b62 0x1bd62fb86f48ed7 0x2dfa566c18d1599)) (q (w 0xc3457a4b7f8c32 0x2be62ad8af895eb 0xdca56ac47715a9 0x17dc25443738616) (w 0x2bb62fa8aec8953 0x2be05780070161 0x16442c9806b0709 0x2b863098ae08163)))))) (q (q (q (q (q (w 0x2dfa12dc25b0e91 0x17cc51a47498b5e 0x2dfe13482fe946b 0x2eae44981910fc5) (w 0xd025d6c6970ff9 0x291e4588551148e 0x1cf25d7c8f50a6d 0xf7c3d34bb1853a)) (q (w 0xf7c3e94bb390de 0x2db41144bb58f12 0xa325dbc1cb16db 0xe125dcc2ff04be) (w 0x15c4304439d873a 0x19525dec26d1777 0x1ac0fb4bbf8a36 0x164e2c985911783))) (q (q (w 0x2f064a58bc106f5 0x161a5e1c29d0601 0x15923aec6590eba 0x98c1474bc58aa6) (w 0x9341464bc78c12 0x2cf659e856a9793 0x251a5e5c36b0b15 0x35c0ae4bcd85c6)) (q (w 0x8ec14e8bb8979f 0xdac3aa4bb98396 0xaa45e641818302 0x2416482862a8eab) (w 0x6ca1c5c0ab0715 0x135a5e8c3ef07da 0x35c16944118822 0x25d43c182d289af)))) (q (q (q (w 0x168c5684bd385c6 0x2f56088828e95a3 0x22123a1c7430b15 0xbfa5ebc7df09d2) (w 0x2f661718975044a 0x289416a806902b9 0x2e365c6881c944b 0x19725edc1f1151d)) (q (w 0x2f4a5eec137026a 0x92416b4bd38492 0x2f860d2830297bf 0x95c4e88033051d) (w 0x2f9619f856897c7 0x18aa5f3c113051d 0x1dbc563c4c1158e 0x232c3348be98e3a))) (q (q (w 0x5640304beb8c26 0x11ec07e88b697db 0x15c450d48b78532 0x114e229818697df) (w 0x2fc6291852710c5 0x6ca5f9c5b70c11 0x1f5a5fac291021a 0x61446b8bf78272)) (q (w 0xbfc5f9863497f3 0x21fa5f9c2f10bd6 0xb125fdc86506d6 0xfd41944bfd8c32) (w 0x2fde0a58bf697ff 0x18d2600c36b13dd 0x7841144c0385ce 0x41c07c87b8980b))))) (q (q (q (q (w 0xa144a482c6980f 0x3026326872a9293 0x1f0c32684851179 0x154c50d4c0b911e) (w 0x5cc02e807e981b 0x193445f405d82f2 0xbc0fe822a80ff 0x4ec3e7402f800e)) (q (w 0x1ec407d883082f3 0x1ebc07d881c981f 0x2d5440d4c11980e 0x6543ce4c13904a) (w 0x233446b4c158326 0x30660468c17843e 0x306e2d781e7032e 0x170a60ec89d0f46))) (q (q (w 0x16c45d64c1f87de 0x41c14347fd8ffa 0x308609c8aba975b 0x224c611c5e5111d) (w 0x2dac26b8010984b 0xa34147803304da 0x223a613c26304d2 0x27c4324c298bc2)) (q (w 0x25c2616c5271857 0x1e72617c5b1013e 0x8c44b8808d047e 0x179c53f8a5e9863) (w 0x1494618897d111e 0x8c461788650a4e 0x9b418082ff0316 0x3cc14681bf1012)))) (q (q (q (w 0x30c61348263051e 0x61c619c18b0601 0x30d6134826d013e 0x308e6118c291711) (w 0x17d444785e11121 0x30de3098c249853 0x60c61cc71715c1 0x28340c587d912d2)) (q (w 0x260a61dc87f0602 0x149443f81330296 0x286c53b8b829307 0x25f42d888650aa2) (w 0x21ca5c1c809109e 0x12640838185185a 0x1ef2616c8cb125a 0x1f6461a8a0d01f2))) (q (q (w 0xb4c41a813910ca 0x24b461681331306 0x98c2f38b831196 0x30c44108c291012) (w 0x9b413483010316 0x18546124983911e 0x87c0f082d1106a 0x27c0c386950cc6)) (q (w 0x14944398865020e 0x190c61b887f0a46 0x30c4410880904c6 0xbfc11883010316) (w 0x260a5c1c26d04d2 0x8824c1cb831846 0x251c4be4b838382 0x17c44cb88ea9847))))))) (q (q (q (q (q (q (w 0x1b0e361875a8be3 0x29aa3adc5f710f1 0x29ae31585370baa 0x21a2612c1391511) (w 0xc0a614c5b10b5e 0xc545144c2d8472 0x95c2e84c31862e 0x186c33984c2986b)) (q (w 0x30f60468184986f 0x79c60c4c3f8296 0xdf44304c418b5e 0x311627586e89887) (w 0x311e27784eb0ddd 0x31122d3c5d50b4d 0x73419e4c4589de 0x31262a8875a867b))) (q (q (w 0x25aa625c61310e1 0x2a411540a38146 0x31365918b3c92d7 0x612627c4f30fa9) (w 0xf8c5654c51813e 0x31560a3865098a7 0x2bca62bc4a10c15 0x2e142e04af38d36)) (q (w 0x1f5262dc9cd18b3 0x15c42d54c5d8272 0x23f647e86a098bf 0xdf4438814b008d) (w 0xddc2ca4c6186ca 0x13642a54c638b4a 0xfcc3bb862b08d6 0x1dbc2e784350baa)))) (q (q (q (w 0x138c20443f38cd2 0x197426184c50e12 0x3fc08180530b02 0x1c5450588d717fa) (w 0x52c30a868f0da2 0x174c21a841a80a7 0x16060df828889c7 0x1b6e2e086db0d21)) (q (w 0x109c632c34b15e9 0x14e41f084c10c56 0x21cc3cc84df0a6e 0x18fc43a8521014e) (w 0x10d45c28b4e98cf 0x21dc2a8894b0476 0x319c43085290b5a 0xb0c162824303c2))) (q (q (w 0x23fc4a887710e4a 0x20c46b86910d1e 0x21c40a58615108e 0x175448284c098cf) (w 0x18fc2e985cf0802 0x31a62af85c2920b 0x8ec29c822d07aa 0x154443b80530e4a)) (q (w 0x1fb442284df120a 0x14e0a5863f0c2a 0x8ec21a8c5b169d 0x21842d688770aa2) (w 0x319c02988730a42 0x165a029c84710e2 0x1344479890583e6 0x8ec2e98b570832))))) (q (q (q (q (w 0x21842d688770aa2 0x207441880530a4a 0x137c4f38a5280a7 0x107c63244198c7e) (w 0x130429b8539071a 0x30c4a88725008e 0x235c47986910d1e 0x21d404180a90156)) (q (w 0x137c0a5863f0c2a 0x304459d8a0c8153 0x130438f88c31416 0x52c30a85d30802) (w 0x13462af85aa8187 0x30c2a8823b045a 0x148443984df0152 0x6a45a840a98c3e))) (q (q (w 0x21c4054852911e7 0x154459d89468153 0x149443085ad10ee 0xb6416f87d50152) (w 0x2be2029c83100a6 0x14dc1c6841f0696 0x11c260862b0a72 0x1a3c4a887710e4a)) (q (w 0x137c32586150d22 0x1b643688be88153 0x2a4505827f0586 0x192c26f8beb0bea) (w 0x2732054c14b0c2a 0x2b1a529ca0715b2 0x272a563c77112a2 0x2b1c27487d50352)))) (q (q (q (w 0x2b6630a86910476 0x6bc5f4c2391395 0x282c54c8c110f32 0x52c56c4c5b8296) (w 0x21cc290886118b6 0x2b66422881d0152 0x192443d823b14a5 0x2114054887315b2)) (q (w 0x2832054c81d108e 0x282c6088ad98552 0x15fc12182c698b7 0x107c586887715ea) (w 0x14dc1c6834b1892 0x11c29c80c30982 0x185443a884509be 0x30e40e85f50296))) (q (q (w 0x30c2bfc8f310e5 0x23fc49686151196 0x1c94348877112a2 0x15fa061cc5b0d1e) (w 0xb7c3ea80c30c96 0x2a643880a905b2 0x61416280831345 0x15fe0d289ca8187)) (q (w 0x2312479c08f0f32 0x25cc46e88c585de 0x8ec5648c1111e6 0x20c430a81390faa) (w 0x2a1c46e49a38c96 0x1e6447f81ab0ef6 0x60c54c80c31822 0xd2c2178af88187)))))) (q (q (q (w 0x14e40b5862b072a 0x1f5427985370c5a 0x232c46e85f5118a 0x24b434487710e4a) (w 0x8ec06186910d1e 0x21cc430864b1346 0x2074422851d0a4a 0x20c402980a90c2a)) (q (w 0x2dc02780788187 0x13bc0de86710076 0x14e41e28c45188e 0x1c9439183df0906) (w 0x1a3c3cc86750df6 0x6140d287b90d2a 0x8ec47983031592 0x21cc430864b1346))) (w 0x21d4422851d0a4a 0xb7416c87d50fda 0x2a4061883105be 0x1dc83100a6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(17,16980050080),(18,62871522110311706454532236),(22,7158142941701373878410),(23,8633913992795529732231),(29,4929155428245936084436875116986400),(33,12617973809),(35,12765709902292852490266),(43,1067482318531788994),(45,128451098641342737766514699),(46,66498447197151379519078544),(48,7158129430352400441490),(63,302093943945603180294606290976),(66,16443179168),(74,16979853465),(80,4192714342501109069515531197592107008643366978),(81,842269899086766219),(82,792729752825897095),(87,113261375783055),(88,8707921672962785788108),(94,1094498966547349654),(113,69289822828894851084498636427669774362),(118,7969822190145430036616),(119,119309226336310),(152,927841582420713487),(166,139104530219186),(175,119859250954395),(176,3383607),(188,837755298705260571),(189,16980467932),(190,2515266406971510306941989988876316),(192,2231330003076105049099597800194062),(205,106390195037559124084260896),(218,1324083581899038726),(222,1819509227992186914),(226,1468216364308684806),(227,1324087979945549830),(231,101167351931015),(245,1139544311555875029),(246,10994736874783114616842),(261,124523344187269095199424524),(279,100617059385486),(290,2007200),(291,168229171781650),(301,1099011912359174291),(329,8966067988208150691990),(342,136905573990553),(348,37176719721665058776023054),(396,16979796001),(397,139103993200785),(398,14794739153262386675778),(408,2900067),(409,1468220762355195910),(412,1139544308938367130),(413,127557778923686),(414,124258706907271),(416,963883583378350214),(417,12550750362),(428,15168250022),(429,73449401725068866288173190),(430,15839338672),(432,119306676412550),(433,134156727967922),(441,262473514573395310948597170186),(442,12175328519691929477130),(444,129207314784426),(445,133606502392010),(449,1053962173398221003),(450,981897982156300426),(451,2596440612436530886939045869649942),(452,16711811247),(453,113811266068615),(460,16309379155),(462,981899631557959818),(464,129207784546474),(465,73450951463258936370118850),(470,2072825),(476,2040052),(480,1139539912905294018),(485,12987503193784427675680),(500,9187537022178238865602),(505,1489754799553632993320497001743737984126840675937011859512),(508,9335115465721481019580),(516,1522263958689046546),(517,1522266157712302098),(520,8117553797862142460051),(522,133605831172311),(524,20771439021793189780191736550687686673),(525,981902380739747986),(529,6937411064062484277705970576605191),(536,139104597278899),(538,133605831123122),(551,38689205310393581574504470),(553,10552073586351041413134),(554,2474746153001084556514479980462106),(559,136905506832571),(579,1121515618656944322),(580,977399330331181209),(584,8560307183028392280258),(585,100617126535211),(588,38690127764707350038134806),(591,106390195055573522123587613),(594,1058449279075868826),(596,38690090862199362336251929),(604,6937292223330165317134395256340502),(607,16711729318),(614,16980345037),(616,1135035764192968871),(618,134156727894203),(619,846779546229465235),(625,8966135553199758000274),(635,129207784661197),(638,1139544312226996437),(639,995415927595483293),(641,12349341841),(643,12617777209),(646,1013431425616593053),(652,1135030266232520860),(653,133605831188693),(679,13872496542762679066649),(681,16242262243),(688,35666558697440186170810382),(695,197919140020264),(703,11812446353),(704,11437733491712570310678),(713,1062978719843827886),(718,16712097881),(719,1639370194860736556),(720,1639378441399271468),(723,133605830336563),(725,138554170474672),(729,11585104767475876511786),(741,8264979100320718872634),(748,204517216788564),(749,204517485224020),(756,139103993299101),(758,136903694917816),(760,614092315121282617532349014210),(770,9335174018565091754189),(771,2474746153303426691882579531448342),(775,1053955574717079606),(782,14905527725538191032378),(784,846779545692643467),(788,114856992344515369245704252),(792,138554170278089),(793,136903694680224),(803,1909596618937516142),(807,1819525176280154208),(808,14351864145614343323654),(809,11745411214),(810,9003105606939157643476),(811,14647012050793696149510),(812,1747451633954258978),(813,14942159955973048975366),(814,15089733908562725388294),(815,1842027226129039394),(816,3449143),(817,3481903),(818,10588926520659726876686),(819,3547451),(820,1860057023036440686),(821,1193508879787687970),(822,1769969632091111458),(823,1541626551262151097847801211600902),(824,3350797),(825,12802589859298276622362),(826,3481873),(827,3547409),(829,3350805),(831,3449113),(832,3514649),(833,3547417),(835,3350811),(836,3416349),(837,3514653),(838,3547421),(839,3383583),(843,316949526648482637352332951578),(844,1292603469987758190),(845,1787984030600593442),(846,1805998429110075426),(847,14499591248083033849922),(848,1945625415956480110),(849,3187043),(850,846779546028261515),(853,3350827),(854,3187015),(855,3383599),(858,11585361489697134043162),(860,3547439),(862,3186995),(863,1288077324331458574),(864,14905523218638552064018),(865,3055923),(866,101167351095335),(867,2842935),(868,11179258364214034972710),(871,3547447),(872,3383611),(873,2580783),(877,710640453186258681934912389180),(880,124804368777350),(881,14647165200672710262850),(882,2028448957264014187361744988487686),(883,931039717589282766653393403976),(884,14942313105852063088706),(885,133050705985670),(886,1116972981198831736),(887,15052993570294320398402),(888,1053922586415644778),(890,12618009843415447429145),(891,3383631),(892,139104932823228),(893,3481935),(894,3514703),(897,3187027),(899,657604719695413264),(901,7969961829222340280455),(903,3449175),(904,3514711),(906,3383643),(907,2842911),(910,3514715),(913,4722803380417313587217),(917,316949526648482647250957893664),(918,37783285790007848596078624),(920,4353868498392762761241),(925,133606502391883),(926,16980050096),(927,3416427),(928,16979984544),(929,104878816352577855496470570),(930,2974031),(932,13355929156955920621615),(935,114856992344515369245573180),(936,37783285790007848596013088),(937,21270122678717397559341061375638716486),(938,12550791321),(941,133055269232695),(942,60150041535618542340655862436522688546),(944,2596448046424512636448182318333984),(945,36875632109028400601186326),(948,10588980570453130493978),(949,11585118278274758623261),(950,10737885233),(952,3416445),(953,121509995192496),(955,316949526759199150936802656312),(956,15570960529),(957,1873567821918552174),(958,1891582220428034158),(959,1643868842524737570),(960,316949526648482642302819942422),(961,128654538793115),(962,1053945679448522926),(997,11142603596533210669070),(1010,27808651491856697866321945),(1022,3772959028103009775880162987212826),(1024,35665377961693285567373326),(1025,945855989252268086),(1027,1058448728716075162),(1029,136905506881737),(1030,133606435012778),(1032,96218408689806),(1033,940873120095352194018654511133),(1108,121510599205058),(1109,136904298651801),(1110,103366643826715),(1111,3449209),(1112,133606435258566),(1113,2596448046424512636445982758207520),(1114,2892063),(1115,316949224417000716495858483225),(1116,38690127728666462082613303),(1117,65893393987040003142942866),(1118,316949526648482647250957959200),(1119,316949526648482647250689458208),(1120,1094503914685292719),(1121,3547423),(1123,828762948495417479),(1124,1094478076094898346),(1125,1927611017446998126),(1126,2482463),(1127,1067481768373346442),(1128,101167352135703),(1129,15839617219),(1130,128657491705979),(1131,1288079525166710798),(1132,139104530170044),(1133,136351656632407),(1134,136353804632183),(1135,91277958146518317734944782),(1136,139104530301116),(1137,3689592037162287955986),(1138,166578159304718),(1139,1288082823433101326),(1140,170976205783054),(1141,139103993397456),(1142,16712040624),(1143,1121523864993988761),(1144,1139547611231568050),(1146,3514721),(1147,10589007612394074669088),(1148,1121520566526132377),(1149,1135026965348048954),(1150,316949526648482626907777875994),(1151,3416379),(1152,2580767),(1153,981864992377716826),(1154,1058470170803429515),(1155,1008886590141939808),(1156,247613398103517356856353030178),(1157,1139534415615557826),(1158,13355992209000575574090),(1159,2810167),(1160,10588962553855329222678),(1161,2810143),(1162,35666558697440186170818582),(1163,3383639),(1164,3088727),(1165,1135043459901522039),(1166,2547999),(1167,1117005969500332110),(1168,963870386218524806),(1169,819735405792378934),(1170,1135007169977966679),(1171,1139532216458084546),(1172,9150593984536427307062),(1173,1012721393541574235948188934158),(1174,3514655),(1175,1121530462063755417),(1176,1117015867252465760),(1177,14315123807345938333762),(1178,1117010367815278650),(1179,1013429225385042039),(1180,1139547611231617208),(1181,136905506881720),(1182,139100771729562),(1183,103366643826827),(1184,67706745750898610778406958),(1185,1062978718233223343),(1186,1117015865104982112),(1187,12617973935),(1188,2474746143328497263843946761764886),(1189,133606502391978),(1190,12282355854),(1191,2596420805395902284821451881316369),(1192,3416411),(1193,8670987648019868237962),(1194,133606435078322),(1195,2744607),(1196,10588926538254060666894),(1197,136354475286653),(1198,1117015865105063990),(1199,33248411874276951449583630),(1200,12349341853),(1201,127556637876399),(1202,783706608773414958),(1203,927821796849270862),(1204,1008926173768187931),(1205,932341891634380939),(1206,932347939015483531),(1207,166578159271950),(1208,33247231138523453776379918),(1209,38690127764707350038102030),(1210,12550856874),(1211,842274297670213779),(1212,14564270256),(1213,16443211936),(1214,1053965469784858720),(1215,1135030266030686301),(1216,94905289007684416478355482),(1217,134705208213600),(1218,124524082331790107717861432),(1219,12550873242),(1220,16616688732438838669006218255830958086),(1221,2028404380540865417948601748922374),(1222,113647623803040771750133816),(1223,37783285790007848596029514),(1224,139102986404000),(1225,12550865056),(1226,9150422825756194070571),(1227,116562259992770),(1228,940873120095352198416701022237),(1229,930969599633477189229053665305),(1230,129207784038539),(1231,106692426492474327390945336),(1232,139103993348266),(1234,139100838338653),(1235,11474424285991188971562),(1236,3481963),(1237,837769594638655542),(1238,16980541660),(1239,139102986403949),(1240,316949526648482626907777941546),(1241,15839396041),(1242,139103993200841),(1243,15089733922307694616582),(1244,139104597278907),(1245,1558296054712582203),(1246,15168299209),(1247,11179276380261476286490),(1248,1121520016837673154),(1249,1639378441399312428),(1250,930969599633477189228986564633),(1251,128452869835063674763034666),(1252,684627416971264024),(1253,1441952),(1254,123709286916290),(1255,1135044011000307920),(1256,1094477526137757862),(1257,8966176068551893532811),(1258,1121530463943221474),(1259,15975429857018816978994),(1260,977398780709625990),(1261,139100771664026),(1262,106390010462029247152390169),(1263,1139544861244612796),(1264,819750799357165583),(1265,134156727763133),(1266,37177715971965069708967958),(1267,10589007612394074734624),(1268,38689205310397979621015574),(1269,1288077324331466777),(1270,1094498968359362743),(1271,3394610777814538125334),(1272,173175229071374),(1273,316949526648482644502111731738),(1274,9335169523212271427798),(1275,2028466290842674116885172300431366),(1276,693282995252667918627511648273),(1277,2028466291749516060052333485178886),(1278,14027399334),(1279,35665377961693285567348750),(1280,1139547611298758872),(1281,138554371817693),(1282,9334989360532122624079),(1283,16711811248),(1284,2596440612436383308479007469862934),(1285,1288079525166710806),(1286,103366442328217),(1287,103366442352785),(1288,1139544860908806301),(1289,12765628834750780792861),(1290,12212194982943049449538),(1291,16443203754),(1292,38689205292379183065022486),(1293,127558516916398),(1294,1288061931168702486),(1295,190767415115790),(1296,702645114417455128),(1297,2596450515956845183492593700569114),(1298,8043694750228364476572),(1299,1139539913509396685),(1300,16309305554),(1301,136905506963639),(1302,102815746990234),(1303,1139531114798727325),(1304,10588962553855329320982),(1305,981902378725728346),(1306,4464503924086947323918),(1307,2596440616365724281638674877382685),(1308,35666558697440187714371610),(1309,139104597278925),(1310,133606435135701),(1311,1139540462862295197),(1312,8633913992245169733770),(1313,102816686514329),(1314,139100570230937),(1315,8966176093292985958600),(1316,1418704259554132078),(1317,316949526648482626357418082330),(1318,11812470937),(1319,194065949999126),(1320,316949526648482624708486250518),(1321,1121529912979112112),(1322,11326598117525976858630),(1323,157240296472590),(1324,123707676098713),(1325,33248411874279150472871950),(1326,38689205310393581574504462),(1327,16309379282),(1328,1288077325875019802),(1329,12617908257),(1330,37481017396572899777249346),(1331,10738671761),(1332,15200693630821462638624),(1333,517287688802416592696698589490016470663200),(1334,136905506832567),(1335,950360688727310483),(1336,8670987639222433071242),(1337,8560307181378587918530),(1338,94905289007702009469853725),(1339,129207784562893),(1340,1017922379652120710),(1341,1288079523354746894),(1342,102816283861146),(1343,981902380739747991),(1344,247615211787444229074806390802),(1345,1121515617918664857),(1346,11437512798288466075698),(1347,136901010129049),(1348,316949526648482626907777941530),(1349,8265136760399987286172),(1350,2040024),(1351,7158183480145401471146),(1352,851278747542053002),(1353,16711876809),(1354,16712040656),(1355,102816283967515),(1356,1288072926284955665),(1357,101167352135815),(1358,33248411874276951449616401),(1359,3652752582862803386374),(1360,136905573990583),(1361,16617195862012337906097615151594356742),(1362,10551947485560401297437),(1363,1288077325875019790),(1364,136905507012792),(1365,1008909133150576736),(1366,33248411874279150472871953),(1367,33248374958270805893660686),(1368,11585406525693340499994),(1369,15168225319),(1370,15975632529446603710478),(1371,136904768684185),(1372,1012721393541574235948188811274),(1373,1288059731944095769),(1374,136905506881749),(1375,136904768684215),(1376,1562819447629987950),(1377,12617777305),(1378,12765709907790410670109),(1379,69290938346567771455082516362423664666),(1380,1286297),(1381,269902968788159846498022473772),(1382,1288079527045734425),(1383,16712106167),(1384,139103993299131),(1385,215511326064680),(1386,38689980096166527024807961),(1387,2596440616365392222227649249099801),(1388,12617752729),(1389,2028466290842674116885172300505094),(1390,1288077323928805393),(1391,139104597278905),(1392,1558314196654506013),(1393,103366375219353),(1394,15839395985),(1395,842273746773524627),(1396,102816619405466),(1397,1062978719844114637),(1398,559608744307974275205379317782),(1399,8265082710607321956496),(1400,31737992492042912719716392),(1401,32947139744644018567708706),(1402,30226318708694410943070226),(1403,46528578015425498949826827398431260680),(1404,4427745545031283966018),(1405,873796744135131270),(1406,101167352111254),(1407,1950108670390173718),(1408,1139532215182966941),(1409,9335115460773275992221),(1410,15168250054),(1411,15168364745),(1412,9335047917225567240220),(1413,1094478076094898330),(1414,4237315833064344102634289852899956437501411394),(1415,12617777297),(1416,139098959618193),(1417,139104933011672),(1418,133606435135689),(1419,15570952337),(1420,76473561110659443088392348),(1421,15839338695),(1422,100617260572822),(1423,16712098008),(1424,1099011914909573333),(1425,15167774855),(1426,10551947485560669921312),(1427,190767012429838),(1428,2028404386283742739526497329102854),(1429,13960085609),(1430,76171514181751013419450544),(1431,113259361722383),(1432,316949526648482637352332951574),(1433,1540279456911474743),(1434,927843788289327131),(1435,106390195055573522660458525),(1436,133052786663440),(1437,133605830893746),(1438,1017931177355690118),(1439,133606434980006),(1440,133606435258534),(1441,12550873258),(1442,15167963207),(1443,995413179554291858),(1444,1134992874514653275),(1445,9150287705671201398812),(1446,9150566928848098377817),(1447,1044958822836748464),(1448,12617900192),(1449,3342435),(1450,100949364703452945466384398),(1451,124256626532487),(1452,9150512881256066981969),(1453,139102986404025),(1454,2028466291749516073564784185065478),(1455,139100771729578),(1456,11745362073),(1457,12550815898),(1458,102815075901594),(1459,71032730812578761746538634),(1460,1058470170803527855),(1461,16443203723),(1462,1053944579198673062),(1463,139100771778736),(1464,138554170417353),(1465,139104530170043),(1466,1053945129558458539),(1467,517497626549053662262234677280),(1468,139104597401788),(1469,73753441096000287909757084),(1470,104576584884155152513753114),(1471,16443211952),(1472,65894353330339971014918343),(1473,91277957912325089730568206),(1474,1067482319941173442),(1475,2842927),(1476,138555109933185),(1477,9150422813659485626426),(1478,9150548930945954291766),(1479,1117015863091470423),(1480,1117015867252736089),(1481,96218677125262),(1482,101167352135855),(1483,8634085116382599127127),(1484,1089994265327247447),(1485,96768768655499),(1486,16711876791),(1487,16711606361),(1488,12617965744),(1489,136901748301977),(1490,134705946517679),(1491,16711876792),(1492,11142315338119512449038),(1493,1135030261869674529),(1494,11437512798288466075686),(1495,15827882929327587393568),(1496,16980041904),(1497,9298086833846011830353),(1498,7600761199081552486428),(1499,1053944579668443311),(1500,1499311),(1501,16712106168),(1502,16711655608),(1503,9003105606939359002838),(1504,1094504467595215022),(1505,12617965728),(1506,133056612335814),(1507,1121523862913605782),(1508,133603012305062),(1509,896305464738879200475201789994),(1510,12550865071),(1511,981870491076845706),(1512,941366132379713688),(1513,128655411306670),(1514,968375087236792473),(1515,1089990967061094493),(1516,842274297670394023),(1517,8670843516337842946223),(1518,15089733908563463725062),(1519,102816619511962),(1520,103365905457297),(1521,1094477526137757831),(1522,127557778587783),(1523,968375087236792467),(1524,11745362065),(1525,40378910957826702979635957540736958490),(1526,66195846802871445708161179),(1527,136904365752494),(1528,14429143118),(1529,16980582584),(1530,554652754939808653133839728775),(1531,119857236893723),(1532,10552519480646496944142),(1533,8265123242997524987979),(1534,11585037196439035658266),(1535,954878033391009937),(1536,32342160285471893740584982),(1537,139104597409979),(1538,96768768655403),(1539,117657945169943),(1540,302093943945603180294874726432),(1541,4908897767164986788868716868894752),(1542,1089999768254857390),(1543,963872585039691799),(1544,117659959230487),(1545,6774904225824438300009259652792334),(1546,123154966257689),(1547,272374313882111892612714856462),(1548,272374313882111892612714856465),(1549,32342344752901634981748753),(1550,599233706487670701281841119279),(1551,127557241798801),(1552,1288061932712206361),(1553,8634085136179043098720),(1554,316949526648482626907777941533),(1555,134703195054263),(1556,128656685785135),(1557,1008919572671488015),(1558,103365838373009),(1559,2914801762269296590870),(1560,1990851),(1561,12617973793),(1562,1099011913835569335),(1563,27808651491857247890653210),(1564,1292601818639646749),(1565,4543799549901405213590205539958806),(1566,1288055334098911249),(1567,10551947470166701637649),(1568,32342123247851515010088977),(1569,8670956120623251374158),(1571,123315045737123898500644930),(1572,1058470721364090935),(1573,981902374900555862),(1574,1017931177355690127),(1575,7895909093815544946774),(1576,1288072927291637786),(1577,18112881625604793252998857081160564753),(1578,117570471193471488425607174),(1579,1121530462734844057),(1580,8671019169918859362480),(1582,963856087936098331),(1583,138555177124016),(1584,7018295619367111311143578477707323),(1585,129206509478058),(1588,124808529838247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088312,get4 s2088312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e2027c5991529 0x2b243dc403b8076 0x14e0c881950faa 0x62203cc5ad10ed) (w 0x2de16280a99202 0x62c061c23b1395 0x1474438403b8076 0x9c08b44838296)) (q (w 0x98412e812d01da 0x40c328402784a6 0x6c1a586e481db 0xe5c025842f018a) (w 0x60c29b85390c56 0x1dbc0b6816b030a 0x1b44345892d11ea 0x4e427982c30db2))) (q (q (w 0x316325861505be 0xbfa08bc23917c1 0x8e42bf426184ba 0x52c26f844e918b) (w 0x8ec13048f38c96 0x311612e83009347 0xec4d1c25f1345 0x8b41e8856a8077)) (q (w 0x26362ea898c87a3 0x4b4094802906c1 0x284a014c26504d6 0xaf433441298e2e) (w 0x17fa1b0c68f0306 0xbd446c4c5b83b6 0x40c025865098cb 0x4e450e818501fe)))) (q (q (q (w 0x319e2bb8b4e8097 0x1ee2635c5dd0c6d 0xa5414c8301035e 0x31be1548a5898db) (w 0x21c2638cb5b05fd 0x230c5058c211612 0x30445c885370e5e 0x193426c881d0f72)) (q (w 0x21e2584c87b10e6 0x21f417886370bca 0xaa417f4c738076 0x14c58482f118eb) (w 0xec43e8c730476 0x1d02029c8731062 0x31cc11d80530a82 0x21f41d6803b10fa))) (q (q (w 0xd2c499403b8076 0x14e4214804b072e 0x23d40b5816d0a6e 0x12e09c868b125a) (w 0x15c4029cb2d11d9 0x294a1cbc84702d7 0x16643144429908e 0x2fba314c94b13aa)) (q (w 0x15d4306468b8aa2 0x25e41d483288e83 0x15443144a538b82 0xb1402586d88c53) (w 0x192c30a813909e6 0xa1c04688e88097 0x68c0d28c110f32 0x21140c5804b0faa))))) (q (q (q (q (w 0x21cc40e87ed10ea 0x269e4d3828291d3 0x15442e78b3b0109 0x269c12088791613) (w 0x21f430a881d11d2 0x23a62d788770c8a 0x1064596c52510e1 0x1ee45c88c110f32)) (q (w 0x1f5420cc1a3034a 0x21d4422818b0096 0x21cc43e881d0fda 0x1974623862c98e7) (w 0x120407f85990092 0x180c142837b14e2 0x22bc330876f18c2 0x1b6436a86d10e3a))) (q (q (w 0x159c120856d0582 0x21d442285511612 0x20c430a881d0fda 0x21dc322887d0c96) (w 0x20142d888610b5e 0x31cc43c887b0076 0x16c443088731062 0x6fc0e1803b100a)) (q (w 0x2014418881d11d2 0x230c46b46d18076 0x31841be871f10e2 0x23a4406887891d3) (w 0x31e64398c778316 0x90463086c70505 0x1b1e43e8b09101a 0x85463c864510f2)))) (q (q (q (w 0x207436881e1042e 0x21dc43e88731062 0x20142d888610b5e 0x12c3ea46d18076) (w 0x21d4422818b0346 0x2fa025c8730fda 0x1e6402f823f07de 0x20c046880d14e2)) (q (w 0x198c38e821b18c2 0x90416086d70db2 0x21f430a85511612 0x21842d788771062) (w 0xec43c88050b62 0x2cb60a58b2c8daf 0x1b5c10c8279016e 0x20c443e86150096))) (q (q (w 0x20142d8886110e6 0x1b4414c87b90076 0x21c213cc81d10f6 0x31841be871f13ae) (w 0x1854584880d0482 0x85c63b887910fa 0x21cc418827903c2 0x21842d7887710fa)) (q (w 0x9e601d88050b62 0x21cc43e818b0831 0x86a1bec5b110c2 0x6544ff44198d92) (w 0x28f401387b91822 0x10640df83590652 0x1914439881d108e 0x16c4430855114ee)))))) (q (q (q (q (q (w 0x9e12085af10ee 0xfbc05f805f03ed 0x8643cc86c7047e 0x2c240138083011a) (w 0x21dc3228873103a 0xdf42d888610b5e 0x21f413c82df0faa 0x21e4418803b100a)) (q (w 0x2f042db8a1a804f 0x141c01340bf8aa2 0xb7c3ea837d05b2 0xec402887d04f2) (w 0x8fc3cc40279062 0x23a414a8197060e 0x21e443e880d0d8e 0x9c0f08217042a))) (q (q (w 0xb6416f87d506fa 0x21f440e883104f2 0x16bc43b864510e6 0xec40285b110c2) (w 0x85e16f87d4804f 0x218443e837d18e6 0x97418342798b62 0x2c2412089a705b2)) (q (w 0x21f430a881d04f2 0x16bc43b86451062 0x12a13cc03b100a 0x21f440e837d042e) (w 0x2c2412f8306842f 0xa5414c87b9042e 0x21dc40e883104f2 0x21ec01d88050b5e)))) (q (q (q (w 0x8c4107821110f2 0x9e01d8805004e 0x21dc013868b10f1 0x9e01d88050b5e) (w 0x83e30a8b2d0589 0x318410781e11019 0x2cec13683068423 0x90411885510b9e)) (q (w 0x1854160821f0096 0x4c4db404b90fa 0x14c46238a79030a 0xf2431683450656) (w 0x252c1b28599078a 0x12c0f08551101a 0x218404f88e70f72 0x1fb443a88450422))) (q (q (w 0x1bf44968805103a 0x199c35c88cb0e3a 0x2374334876f0d42 0x21f4439864b0c2a) (w 0x10dc28d81768097 0x17c51485250836 0x2034538800d00ce 0x17e630803b0aa2)) (q (w 0x21f416f87d505b2 0xaa418341779062 0xec402821f0462 0x70414142118346) (w 0x194432c8217852e 0xacc0c480ff0206 0x1ee410881e5056e 0x5dc430809f11ce))))) (q (q (q (q (w 0xb6416f82dd0faa 0x1fb443a88450096 0x21ec01d8805103a 0x1ae4465871d125a) (w 0x185446e86a10d9e 0x20c443e88730c96 0x79c107887c8097 0x8143a4417790ee)) (q (w 0x194439a86590662 0x88c0e181c1136e 0x5dc430809f1752 0x21145fe8143028e) (w 0x21dc0f387ed10ea 0x65c5bb85c0840b 0x1d2411b85990c4a 0x1a6c39a86bb0662))) (q (q (w 0x88c11881c10cbe 0x1ae43f688751752 0x1a840f3877b0e7e 0x83e16e864b0c2a) (w 0x79c10e82310605 0x90c525421185b2 0x70410842378286 0x1e6432c81a50423)) (q (w 0x24c04c808d0ca2 0xb743ea8237041e 0x21dc0f3820505be 0x1fb443a88450096) (w 0x1ae401d8805103a 0x1dec39f86a10cce 0x21cc325861511ba 0x9c43c883110fa)))) (q (q (q (w 0x27c29288608097 0x83e0a58871040b 0x8c413cc2af072d 0x239c10f837d8f72) (w 0x17c418420f841e 0x106613d818880bf 0x218404f84378446 0xb6416f87d500be)) (q (w 0x20141078a4b058a 0x232c38e892d0076 0x185435086670d72 0x20c443e881d0c96) (w 0x9e613c87b8841f 0x27c5d488e706f9 0x5de43b817710c2 0xc1c14382af1821))) (q (q (w 0x1e6432c81a503b2 0x24c04c808d0ca2 0x211410e82230462 0x76640e87ed10ea) (w 0x51c04984191495 0x70c0e086590ca2 0xb7c16e87d503b2 0x199c107817705b2)) (q (w 0x8dc49686b90d9e 0x21d442288cb0d42 0xec402881d0fda 0x21f432588310c2a) (w 0x1e6411f839682ef 0x1ee40c382af032e 0x24b416088e704fe 0x185435886b711fe))))))) (q (q (q (q (q (q (w 0x239c13c41d990fa 0x9f416086d9125a 0x76410f82230462 0x307a0ecc87d0c2a) (w 0x1e64430823f0ae2 0x764107c09f011a 0x5dc418803b100a 0x50c62a41d9903a)) (q (w 0x8dc05482c6846f 0xa0413e81c10cb2 0xabc50640a98386 0x1adc49688e70f72) (w 0x21d442280a90446 0x207430a88050fda 0xb7c3ea82dd05b2 0x20140bb81d9041e))) (q (q (w 0x2a6418887d0076 0x79c43b81e10c51 0x192c30a86690ede 0x8c45c1417790e6) (w 0xabc32883070cb2 0x1ee407f81030316 0x21144738189030a 0x21820ecc7ed10ea)) (q (w 0x1f540ec809f00be 0x5dc16c82df056e 0x1a84496871d0d72 0x192c30a881d1196) (w 0x21dc0f181e510fa 0x20c443980a903ce 0x286a02fc03b100a 0x177c1d083290aea)))) (q (q (q (w 0x21dc02f8c4913aa 0x211c05481e103ce 0xec402881d1062 0x9c025887910e6) (w 0x12e1f4860c804f 0x16c402fc52110c1 0x185452440a9900a 0x237443e887b0c92)) (q (w 0x20c401d80270152 0x9c2418615058a 0xc1a0bbc87d1062 0xb642a88b3b017e) (w 0x5dc16f87d50352 0x21ec3248a4b0482 0x2a446e887d0c2a 0x20c401384830076))) (q (q (w 0x264108898883b3 0x76443b84370126 0x1a84525892d0d72 0x1fb443a88451196) (w 0x2a430a8805103a 0x192446e84830076 0x1f540d482dd10f6 0x20c443e817705be)) (q (w 0x8d43cc4177804e 0x15441f989890442 0x40c13b827b0316 0x21d44228189030a) (w 0x78c0f288470fda 0x232c49681e710ee 0x2a2412086a10d72 0x17a0ecc6490c2a))))) (q (q (q (q (w 0x20740ec805f813e 0x3fc07641d98906 0x624109828881db 0xacc10b865901da) (w 0x1a8449686cf03b2 0x1fb443a88451196 0x19242418615103a 0x23740bb81e303ca)) (q (w 0x2a443e880510f6 0x5de418803b004e 0x76610f82310851 0x304415785e118ad) (w 0x76435b892d0312 0x26220ecc48300be 0x78c0f281c30382 0x8462b88ab6841f))) (q (q (w 0x79c43b80bf0851 0x9c054817703b2 0x21e401d88051062 0x2a62408532804f) (w 0x5de17782ab0601 0x7662d781e71361 0x84e110876d050d 0x16bc43b85a31781)) (q (w 0x9de013803b100a 0xd6419485e31641 0x26342b34279837e 0x17c213ec5510b9e) (w 0x18d42888b010ae6 0x21dc43085a30c72 0xa0642385af0b62 0x21c42c48505135d)))) (q (q (q (w 0x1cf20a7c14f00b2 0x8c40bf8287052a 0x79c5fe821d0446 0xb7613b8878856f) (w 0x532183c29505fd 0x21dc1bec5510482 0x1dec47f86b9056e 0xade32686a10d9e)) (q (w 0x5fc11082310e79 0x2a241418289052a 0x1a8436786b9056e 0x27f44d942838c9a) (w 0x1d242cc86391602 0x53c32d87330662 0xb1443b8c5d05e6 0x90c13a820f04fa))) (q (q (w 0x1fb443a88450482 0xade0e181bf108e 0x7841cbc5511341 0xadc0ec82c110ee) (w 0x1dec39f88ff0506 0x21e4326877d115e 0x201440e883105ba 0x21ec46e80270076)) (q (w 0x13f45ff428390e6 0x1e642d185c106ba 0xade11888470466 0x218216ec7570bb5) (w 0x4c04e8a79066a 0x310c5384013900a 0x4c4c48049012e 0x2114111821d056e)))))) (q (q (q (q (q (w 0x207441887ed10ea 0x10d4194803b100a 0x15440138a270482 0xdf40134013908e) (w 0x20c443c861910ee 0x25e10288048093 0x190c11181e11341 0x21e430c88770aa2)) (q (w 0x1664037820a813b 0x68c15b863902ea 0x1f5432c82f30a0a 0xafc0998139046e) (w 0x2ca43f68875108a 0xa240818c1101fe 0x1abc47f8661042e 0x12404e86b10d66))) (q (q (w 0x20743f68875108a 0x237443d8027100a 0x186c4388879012e 0xa0c418861910ee) (w 0x154451382790076 0x186c43b887110f2 0x20c442382830c32 0x24c32d4049804e)) (q (w 0xeb4024406f8132 0x78c10e4049804e 0x5fc11140998406 0x27635086b91496) (w 0x196404e81e501d9 0xf4a04ec289042e 0x18e0fb80630aba 0x145c6318a7706ee)))) (q (q (q (w 0x10f42f889970a4a 0x21842d186390c6a 0x16c413b828110ee 0xec40288470b5e) (w 0x40e02482d9004e 0x262443880550989 0x10042ff81db0026 0x15442e785d30baa)) (q (w 0x1c743f68875108a 0x9043be88af1196 0x1b3c143801b043a 0xec4028223103a) (w 0x4e41886a10d72 0x18d44c485d518b5 0x1d242c5859900aa 0xcc4037873282eb))) (q (q (w 0x6c009887702ea 0x8741188307050e 0x90c15a82b30446 0xb643f68875108a) (w 0x22bc367877b0e7e 0x1a8435c80990efa 0x40c43c887b0c9a 0x2014439804911ba)) (q (w 0x9c418881d0076 0x21d44228099013a 0xec402881d0fda 0x1a8436786b90092) (w 0x21ec32688dd0206 0x2a7a009c83110e6 0x2ea42c4874900aa 0x168200dc203040e))))) (q (q (q (q (w 0xcc43a4858b0722 0x196432f86a30e9a 0x9d413e88770036 0x211412082430566) (w 0x6fc30f87ed10ea 0x18da02ac1c10386 0x27649383290bc6 0xd640a58871144e)) (q (w 0x16820bac8470aa2 0xe4402c865d0e9a 0x76e30f87490b16 0x4fe09f814f0fa9) (w 0x6c32e8b5303b5 0x1fb44228285019a 0x1f5200dc2d9027e 0x53e16c82db141a))) (q (q (w 0x194436e813d05c1 0x1ee40a786590d3a 0x4fc00d82950532 0x2114525817510ee) (w 0xb6430f87ed10ea 0x1b3c35c877b0e7e 0xe5c43b401b8d42 0x6c09ec1e103ce)) (q (w 0x1ae43bd873f00aa 0x6fc3be88af0d42 0x4c43c81c10386 0x21ec46e864d0206) (w 0xec402881d1062 0xeb40248873004e 0x14146324013804e 0x21cc15c81910faa)))) (q (q (q (w 0x6e43c861b10e2 0x6c0df83590139 0x211c2a88a27012e 0xb64013803b100a) (w 0x21c430c88770092 0x20c400988790c36 0x6e2d185c08027 0x1262d182f111c1)) (q (w 0x2ff202ac87910ee 0x25e35888ff0906 0x79c04b805f0445 0x25e21c8a5280bf) (w 0x2184241809f016d 0x79c02f827b0a42 0x207443c804910ee 0x276024887880bf))) (q (q (w 0x2aec03786df05c1 0x198c49680990446 0x304414386cb0d9a 0x20743f688450f72) (w 0xb6463788dd0c3e 0x26241b889ee80df 0x1f5443882db031a 0x211426c850f09f6)) (q (w 0x9ec46c87ed10ea 0x1ee403781c30382 0xacc04e887718de 0x90c02f82d9056a) (w 0x31b202fc81d10f2 0x9dc02f806f85e2 0x201440e883110f2 0x21ec00980270076)))))))) (q (q (q (q (q (q (q (w 0x2661788c6e80bf 0x1b5433082851822 0x1bc09e881d0582 0x30444a4406f903a) (w 0x21dc0f3881d0906 0x1bc16c804918de 0x20c403782d918da 0x9c01d8805103a)) (q (w 0x17c46e887b0026 0xee01383ad10f2 0x152024c8cd043d 0x20c4013803b0c32) (w 0x137c0a58ac68077 0x154459e40558c2a 0x52c35a805480bf 0x2e6c016406f8c2a))) (q (q (w 0x72c016cafd051a 0x9a41328634813b 0x131c2198a7e8207 0x9342f285d1051e) (w 0x4fe1fd89b2827b 0x170a0a7c77f0b41 0x2c0a0bac57307f6 0x1cfc2c5413f827e)) (q (w 0x97c132828c83b7 0x81604f88d683c7 0x61c0df80f30521 0x2ea43698bfc8417) (w 0xa4145423783ce 0x279c61f427584be 0x19ba13bc64b09be 0x3dc1cd804d0412)))) (q (q (q (w 0x5b4162862d01ea 0x1a343338771143a 0x185439787271186 0x21aa07bc13905be) (w 0x220a104c89d0b5a 0x228a13cc6110c26 0x2954123427b8be6 0x229c26f888684fb)) (q (w 0x18442d688be8507 0xa2e40d882507be 0x21b2159c08f154d 0xb215bc8870a4a) (w 0x1882005c00b0392 0x1664586402d83de 0xf7c43642b98b82 0xafe29b853908ea))) (q (q (w 0x542170c5251035 0xada1bec6570d0a 0xade5538aa5013e 0xe5e0c388cd0445) (w 0x223a1e9c613158d 0x1a1c38443f3958e 0x546069840b02a2 0x1e3c40f83df05c1)) (q (w 0x1a443b88a6a85c3 0x116a20cc68f0e4a 0x9f2214c309061a 0x1e6a068c1b901a2) (w 0x9f60468b2f0a4a 0x220c047852510d1 0x9f400281f10f42 0x12062358a68886f))))) (q (q (q (q (w 0x14dc29d83e3188d 0x141e2bd8aca8907 0x14460838a3114c1 0x288c29b8451149d) (w 0x11343b144518c82 0xf1a228c451088a 0x1c9446186f708a6 0x257a229c6450e5e)) (q (w 0x114c29d844d0892 0x1494170881b011e 0x17dc3c78645095a 0x114e25789e4889b) (w 0xe820e7c1cf0dd5 0x17dc41344af8aa2 0x14ce30988848a63 0xe1a2aec6111139))) (q (q (w 0x117c305840108d6 0x2a0c30543878bc2 0x16864f38aa68aeb 0xcb423983db1411) (w 0x14e445a8aa68c43 0x1602312c3df011e 0x16c459845818cc2 0x2a941f986908c53)) (q (w 0x224c4bf887f12d2 0x98c5dd46578fb2 0x2b8232fc2af0cb3 0x2ada337c44512a2) (w 0x12062b8868f0902 0x206c2798685954e 0x127a343c5b10fa6 0x1c9408387cd05c2)))) (q (q (q (w 0x1a1e343866912e6 0x20ac43781070c51 0x1494226827d0d0e 0x16043494687895a) (w 0xb2c0ae81830d4a 0x376120813301ba 0xb2e16a82fb0455 0x20c16582c9128d)) (q (w 0x16060418aa68593 0x159a345c2af1799 0x22942b88bbb0b8e 0x1a4c3308289037e) (w 0xcac25f4567954a 0x1bec14483c7037e 0x2a9c34986950cc2 0x11d42d044bf811e))) (q (q (w 0x2a922d0c88704fa 0x228a2e3c47513ce 0x1c9429b847504a2 0x2343c4468d8d1e) (w 0x1a3434dcaa5154e 0x1a764bf8b890b42 0x207c29b88b514f5 0x1a9649487cd13c2)) (q (w 0x2e2422180050d3a 0xb24553469d92fe 0x25fc5c4868d0316 0xaa40c5810701ba) (w 0x94441340dd8346 0x62c34e80dd0593 0x197c46d81ab0346 0x1c9427982be81bb)))))) (q (q (q (q (q (w 0x1a3c3e9886f0f2e 0x1a360838aa70c52 0x206c27985b11811 0x1f34414882b05c2) (w 0x1a3646d8b2f0d1a 0xafc29b84750f49 0x20c0df86528d5f 0x230c3678aa70512)) (q (w 0x194e083818b0e5e 0x1ace3f08bb50335 0x13cc4538bb30335 0xd0a0cdc6af0d66) (w 0x1ad609986af83e2 0x1e3c40d8a990516 0x194c46189291056 0x1a34002819b0e5e))) (q (q (w 0x110c06e84ad0a4a 0x9040d581a30316 0x37632f88db1712 0x194e2b8846b156d) (w 0x9f4342465f8a6e 0x1aec240869a8d77 0x120453d46bb800a 0x1f344f0881f0903)) (q (w 0x14343897f0d76 0x1aee0998b628d0f 0x1a2c34346c794c2 0x1a1e0c581a30356) (w 0xb42364c18b0d8d 0x117c45246cb85c6 0x222409d84c10802 0x14a368c7e312fe)))) (q (q (q (w 0x6fc18b89710462 0x15c419585690aca 0x14944378bb3078e 0x1a544a886fb0da2) (w 0x1e9c0468aa70d22 0x2f340024053820e 0x18fc325882b00a6 0x6ac0d1818b0d0e)) (q (w 0x25544514053855e 0x229c3f08ae10802 0x14dc2d78475113e 0x24b44a887251196) (w 0x168434d86910d1e 0x2e24221897f0d4a 0x1a32343c00511b6 0x1434384ad0a4a))) (q (q (w 0x175c20546879712 0xb4c38482d90c56 0x224099813517ba 0x1dc45538a6108ae) (w 0x1c9439388c3122e 0x212423a85370e5e 0x221c3eb879b0fde 0x81c28345d7820e)) (q (w 0x11c4518b0d158e 0x1f843d2813b07c2 0x11d4239846d1132 0x232c21485390a6e) (w 0x25443b8870f0e4a 0x1a44349868f125a 0x41c2eb86c70a0f 0xe4457945d78316))))) (q (q (q (q (w 0x18ac0ee82070af6 0x200c30085fd0c4e 0x1dc44578401008e 0x1c9c3948a230e2a) (w 0x14dc45e813b0e4a 0x24a43e68829103e 0x110c2eb88230fce 0x25fc46d8b890316)) (q (w 0x20ac2e38888840f 0x81c2bdc8a70fc6 0x81e5c4818b12fe 0xb5c41581f10515) (w 0x1e3c40d87230266 0x1cbc46186c91252 0x1a1c10385250336 0x236c5c4818b0886))) (q (q (w 0x6ac0d180dd00a6 0x184c128888480a7 0x2224083856681bb 0x190406e87e31056) (w 0x2d12103c241055e 0x1f743ef83c70aa2 0x197c2798bb50fa6 0x1bec3928289037e)) (q (w 0x1a4c34a868f0cc2 0x9f41648107154e 0x268c002428b8482 0x190c31d86110516) (w 0x41c25f428b8c82 0x20ac3d3886f1766 0x81c25685250516 0x81e32086430482)))) (q (q (q (w 0x207c4428107070d 0x190431d818b0c26 0xe1c452428b855e 0x25fc145882b020e) (w 0x68c02986410c76 0x2a62145c2af0316 0x14e439788c30d76 0x1a143c782e11036)) (q (w 0x10dc54b438784fa 0x1225fcaa714c2 0xe1e31d83870d16 0x1c9429d846b1275) (w 0x2ed43ef84bf0d1e 0x18ec30884f30f9a 0x1c94329853a8acf 0x2ecc0478aa70d1e))) (q (q (w 0x159c41587a710de 0xa2c2568525070e 0x6ac0d1818b040e 0x81e15780530c76) (w 0x207c25f847513cd 0x184430980dd110e 0x18ec0c5897f0af6 0x4cc165800481bb)) (q (w 0x29840418b2f086e 0xb24145c18b154e 0xacc43742c98c22 0x1c8a159c82b0f4e) (w 0x24a43c7881b0d76 0xacc30882c90516 0x14940cd872f1186 0x62c22180dd095a))))))) (q (q (q (q (q (q (w 0x68c02982070c76 0x5745b140dd8356 0xa3c0928aa116d6 0x92415189770346) (w 0xa2e22583c6840f 0x232c45f89730dfa 0x24ec5b581ce8567 0x92414781251542)) (q (w 0x73e06e82a312ee 0x141a164c5331149 0x4ec0c186910cde 0xb2e23a87e1110e) (w 0x1cbc46186bb0305 0xa3c07982cb0a6e 0x14dc0998a4e8597 0x240c441847513a6))) (q (q (w 0xb243088613110e 0x3cc5c4897f0596 0x12165c249051e 0x230c0c38b2f17b2) (w 0x3cc146819b0e5e 0x4ec4f44387851e 0x229c4448475086f 0x14944bf82cb0fc6)) (q (w 0xa3c079810d070e 0x62c0e78b890492 0xa8c4bb81ab0346 0x94444740dd81ba) (w 0xe1e308888c8597 0x7c411d8bed05ad 0x18a42d68005111a 0x1494432884f1196)))) (q (q (q (w 0x30ec20089548897 0x126432b82d91846 0x224c43f89690c26 0x2d8a25fc1070bee) (w 0x22342a885d309a6 0x2a9c496844b0c22 0x12fc2928865011e 0x41c2fb879d1126)) (q (w 0x9c2225c821111e 0x251c4c1860b024e 0x224c225895b05c6 0x68c0d580dd0596) (w 0x24fa093c2a90316 0xa3c086890705c6 0x49c55582a312ee 0x16b44b940dd81ba))) (q (q (w 0x11d42928886824f 0xb4a138c537057e 0x20aa0b8c17102de 0x23c09342bf8c22) (w 0x137c1ef8862824f 0x129a165c5370a76 0x182c304843906be 0x12fe04f81868897)) (q (w 0x17ac156450781f6 0x2a9427089e6855b 0x1c7422384c08acf 0x171e30b889c888f) (w 0xe3404980ed1265 0x13042618a7b083e 0x22f44a8834b1186 0x12643bd872b0d42))))) (q (q (q (q (w 0x159a049c13b09c2 0x168c44f40ed88ea 0x232c22384988baf 0x19042284447917a) (w 0xbac613863488a3 0x111e22884468c13 0x115a21bc4e1086d 0x22f424c87110962)) (q (w 0x185c44644519196 0x19be3e582d08cbf 0x1a1631c84cb05a5 0x1f82345c5a31851) (w 0x22f215bc829056e 0x1bba346c777134a 0x230c1eb84ed1256 0x1a6e35088bf117a))) (q (q (w 0x1aee035858f119d 0x1e6a363c3810b29 0x1d42364c7a709be 0x184c04946d187be) (w 0x5f6440817c8da7 0x1384094c12914f5 0x1b5e55a82908dab 0x29ea36ec1331615)) (q (w 0x92458e46df9186 0x52c30d84468e13 0xa2410a82c68e6b 0x52c30d8498842b) (w 0x1f3c2fb86d28eaf 0x20b441b8833107e 0x1f3a369c8150fd2 0x1b5a3b6c83d01da)))) (q (q (q (w 0x1b5e4b986a101e6 0x2ae434d846d0ddd 0x4dc1ed83d7125a 0x1fa43fe82b31196) (w 0x27c2d88837105a 0x1b2439a469b800a 0x2a223bfc08d04fa 0x4945e347cb8482)) (q (w 0xa9c3fec5710c1a 0x233630a88889007 0x155e2ad85570bf9 0xa9c1478125174d) (w 0x6c1ae8aee8ab7 0x1f82467c5a30b2a 0x1b82474c7cd0bea 0x95c5f184e3127e))) (q (q (w 0x21c4083881e9257 0xc5c18885649277 0x114e25a84529293 0x115a25ac2510f09) (w 0x1bbc4fd865d0202 0x18dc2ea85fd069a 0x1c3c26c84dd09b6 0x1df445e88bf115e)) (q (w 0x230c48b84b892ab 0x14da25cc72f0e4a 0x2552229c4b908a6 0x230c08281850292) (w 0x130a082c6a112e6 0x1dec3958951071a 0x1b84271438d89ba 0x111a25cc25717c6)))))) (q (q (q (q (q (w 0x171c442495589be 0x263623a872c92bf 0x2686003800902b9 0x259a25cc4b90dd5) (w 0x1ada4d2c15b02b2 0x255441549a7975e 0x255632085f71466 0x25544d7c14b1029)) (q (w 0x29c24aac5f71466 0x1d0419449b18626 0x138439a47419506 0x233630d88cc93a7) (w 0x1374371870107c9 0x116429b8421068a 0x1c942ab842908ae 0x1a4c34788af0e1e))) (q (q (w 0x52c23a8a0b1432 0x24d44c6883c87cb 0x1cd24c6c83f1066 0x275644388a709be) (w 0x2f524ebc995113d 0x2aba4f3c29f049a 0x42511c3090616 0x241a513c93f1536)) (q (w 0x138a519c15502a6 0xf9a51ec28f0212 0x88a1f3c6e30e02 0x79c0ec86c58d8a) (w 0xb020ecc6a10d72 0xcfc23446c58d8a 0x29261d186388e03 0x2922525c49111f1)))) (q (q (q (w 0x29262d8868b1086 0x18d431b858d177d 0x9ee13d8878949f 0x1ac2054c3db0151) (w 0x6fc10e854d03b6 0x222430b88a083b7 0x944169421d84f2 0xf6e492887c84f3)) (q (w 0x2422492c5a51529 0x242644087ef1092 0x294e45084df1105 0x1d0430585df1149) (w 0x9742e745df9506 0xc5c00789b08e83 0x26c62f08bba801f 0x18d2525c5711495))) (q (q (w 0x35410b4a559306 0x1c1439b840b0ade 0x85e18e869f0142 0x23e239bc1bf1689) (w 0x292e52588f9892a 0x24922d9c1e70b65 0x183424d8a83132e 0x2496153849b8ae2)) (q (w 0x26ea534c4e11425 0x1d0e2d781e70e86 0x29ae41d86191139 0x64453fc1390309) (w 0x2a5e1738ac2952b 0x1f7a550c2e515b1 0x22744a88ac914d2 0x272a555ca6b0ef6))))) (q (q (q (q (w 0x18a45d4818b0462 0x148c0098107013e 0x1a8435c8aab110a 0x29ac43588271852) (w 0x2aae002889d1076 0x1d6c2fa88f91145 0x23e641385531556 0x2aae3bd895114d1)) (q (w 0x2a843ef889d0b8e 0x2ace55982228b8f 0xf141e385830656 0x2a5c0d587a307be) (w 0x184433186fb114a 0x64455386290d2a 0x148c43c8107013e 0x209c00285c7110a))) (q (q (w 0x154c55087df113a 0x171e36f871e8b07 0x2a5e04f8a690322 0x160c3ad8523110a) (w 0x227447c8aa10fbe 0x14614882710d6 0xeb444f4583911e 0x292c5c448f99142)) (q (w 0x228a525c64b10be 0x19345258ab5875a 0x160e44785830aa6 0xdac1e286d51769) (w 0x30fc3cb46d5965e 0x1f7404f8a949497 0x2fe254ac83910d2 0x218c3eb809f0322)))) (q (q (q (w 0x2a9c1704acb9066 0x4c15b847500fe 0x1a844618acb0a46 0x2a9c40a407f965e) (w 0x21a256cca950c32 0x24a577c82f0c32 0x2fe441740938322 0x1bec2568a950daa)) (q (w 0x1a84323807f1186 0x238236acb2f1852 0xbc463a8a1b0b6e 0x43c3804af38b06) (w 0x10342e882530dc2 0x145c1c1848900da 0x18dc31a83a90102 0x68c18b81f90bca))) (q (q (w 0xbc429180950356 0x1b5446e852302be 0x62c0d181ab015e 0x141d68af3012a) (w 0x23dc53d410f8b06 0x17d440f46e189c2 0x148c3708701910e 0x2cbc36a88dd11d2)) (q (w 0x20f430c889e95e7 0x2c0c15789389607 0x1e22584c46b08ea 0x85a586c191032e) (w 0x2ccc2148459068a 0xb841c984ed020e 0x155c29d85370d66 0x22bc330870f0e4a))))))))) (q (q (q (q (q (q (q (q (w 0xeb4349868f1606 0x62c0d58b2f15b2 0x148c0098b09012a 0x190446a8ac9095a) (w 0x187c2c18005021e 0xcac3318ab2821f 0x4e40c28a9d0d2a 0x1f844ca87a507be)) (q (w 0x2cbc326883d10da 0x1461483ad000a 0x85e30f864d11f2 0xb6c1b48235029d) (w 0x2ff43a4858b043e 0x1a5447f873f0cc6 0x1e9409c81850d22 0x22643fb87e1132a))) (q (q (w 0x2cbc31d883d10da 0x85c2a683ad000a 0x2540c581a30356 0x30a4087864d11f2) (w 0x221a087c61f000a 0x12d210bc89f0c2e 0xb862c182db85ce 0xabc4d8410f821e)) (q (w 0x97c13685ce8d67 0x1f8453a8886932b 0x29d641e889f114e 0x4b6232845d0259) (w 0x2ace0028b0d0da9 0x2b660cd88b515b1 0x4c46e8ab3161a 0x9b413585d1025a)))) (q (q (q (w 0x8fc5978ac904be 0x43c0028301060a 0x2602559c5830d66 0x20f445387e10272) (w 0x2ace1548ab29303 0x160a584c6151071 0x2b640094b1d8d66 0x2b6659788d50a46)) (q (w 0x2052590ca7b1595 0x14dc2fa85fb1332 0x23fc3b8872514ea 0x148c59086910d1e) (w 0x2ecc5da88dd09e6 0x2c7456c8af30daa 0x62c0d181ab165e 0x17ee08780051566))) (q (q (w 0x160c2fd86b31711 0x184441f410f821e 0x186441245fb8c32 0x235c41f46b3902a) (w 0x266617184b48dab 0x29d641585f5114d 0x43e08789990b05 0x23f22c1c2e31585)) (q (w 0xb643ec85f50272 0xc0c5648b891122 0x2ace41a8821150e 0x1f6416c8139046d) (w 0xaa456480910602 0x2acc118823f0f3a 0x20d40f38619012a 0x26241b7805a9567))))) (q (q (q (q (w 0x90c11a81c31316 0xb1c10f82230406 0x1a5447f866317fa 0x2cbc09c81850d22) (w 0x68c0d587d90f3a 0x21343f8888b0316 0x2acc0f3861910ca 0x21940028c29106a)) (q (w 0x26260878821111a 0xb844c44ab38b06 0x21fc2e38ac485c3 0x224c06e88730a46) (w 0x6ac3ec8b2f05c2 0x2624559818b0346 0x140878865111a 0x11d409c8722821f))) (q (q (w 0x227c3d088770fba 0x220a170c83910d2 0xf7c37082e10a46 0x227c3d087dd0c9a) (w 0x1a6c41842e190d2 0x9ec0ec882f0f9e 0xa8c39e41d9800a 0x1b5c00245c7821e)) (q (w 0x179409e86368d37 0x424c4c27b027b 0xc8421c84330e16 0x2041c1851700da) (w 0x98c31b86350752 0x2f540af82910496 0x2392036c5230222 0x20f43f08ba90272)))) (q (q (q (w 0x4f453540818c9a 0x20403689890d36 0x171c11882fb03f2 0x291461483ad05c2) (w 0x2bc597818b0546 0x1408780950356 0x2060d5850280db 0xb8430a84f30831)) (q (w 0x20e445087dd152a 0x97c2ad40af965e 0x43c151830505fe 0x78c2af899482bf) (w 0x1461481d90b56 0x7662fd82d90316 0x57c0ec825f17a9 0x68c0c5806d015e))) (q (q (w 0xc1459782ff05b2 0x1408782a30102 0x9044f882c082bf 0x1f8c2ad81e70272) (w 0x192c5c488f9107e 0x2cbc0af863b0c9a 0xbfc0c581a305b2 0x2040368005060a)) (q (w 0x25c20afc10f0546 0x6fc0798b2f161a 0x30a417d81e304ea 0x2045648231000a) (w 0x76608782a302be 0x22843ee82df015d 0x24b452b40af9072 0x2ea412686b7051e)))))) (q (q (q (q (q (w 0x20ea0fcc93504f6 0x148c4f38885183a 0x17ec34d87fd03f2 0x2cbc0c58c29015e) (w 0x9044df40af800a 0x156c0f38ba90272 0x2e2447c883f0fc6 0x2bc31d864d0c96)) (q (w 0x2b240ec8301165e 0x14040815f0462 0x1b6036810f0546 0x1b12057c09f105d) (w 0x198c34888ff03ce 0x9243c2415f8d2a 0xb8c17f41d985ce 0x1b45e9810e83f3))) (q (q (w 0xb640218ba880db 0x186434a815f0cc6 0x1f6409c8a988087 0x1f620afc18b0346) (w 0x8c411b8ac90272 0x57c180830505b2 0x2043ce80910086 0x2f4c41a42378546)) (q (w 0x21944468005046e 0x14614810f00da 0x43e5dd88da80db 0x21aa11bcbbb1711) (w 0x18544b9424b817e 0x1e3c3d3810704eb 0x185405f88a48583 0xace16083df0566)))) (q (q (q (w 0x1f3c41f84f30c49 0xacc40a82c18f22 0x9b4586810f0567 0x2ed2087c301060a) (w 0x1cac350807f0dbe 0x1e8a170cb0d165e 0x1c04370832187be 0x174416482e111d2)) (q (w 0x148c497812d12fe 0x9b4586810f004e 0x2cbc564826b04be 0x1b404a80050102) (w 0x25413682370602 0xc1412585b10602 0x882013c06d000a 0x198c16282c3041e))) (q (q (w 0x2a64348869511fe 0x2b243ec818f0272 0x224c3ce85b10c2a 0x21344328821106a) (w 0x254013888b0fe2 0xb640028081165e 0x9e18282310602 0x14c4087c5511329)) (q (w 0x9ae46688fa825b 0xffa1c1c1911439 0x6c1ae8927099a 0x27f21ffc5a3001e) (w 0x7dc4d9800703a2 0x18e426489270b2a 0x168c00783ff05f6 0x14e453d8bb487ff))))) (q (q (q (q (w 0x30fc3d244cd965e 0x2b2c266864d107a 0x87c35b892d11ea 0x145c1cf859503c2) (w 0x18e431a84d90bde 0xffc39e823105f6 0x2cbc0c583ad0b46 0x2eec03f44cd800a)) (q (w 0x185408788a480ff 0x2054160882e8a63 0x12b4096807f0a62 0x1fe13685290026) (w 0x1b8453d83d50db5 0xb8453a870111d2 0x24bc291826b12fe 0xb6417d826d00fe))) (q (q (w 0x6ac59781a30316 0x92c159801280ff 0x6ac0368005165e 0x4c226818b0346) (w 0x4b60d5818b0a52 0x24b4159cb211769 0xb0659788cb0e56 0xb863c785f50f49)) (q (w 0x2ecc1ef82df0832 0x1a3c3928539176a 0xf7c370444d97f2 0x11343c887cf1066) (w 0x148c135897f0582 0x1fc17f824b025a 0x13340028b2f0316 0x1b401381a30356)))) (q (q (q (w 0xd24335803e80ff 0x8840ff801703ae 0x8c405c80bb043e 0x1a5433a866302d6) (w 0x1f8c09c8185153a 0x226c43787a71766 0x192c5c4883f0ff2 0x46400784cd00fe)) (q (w 0x2cbc0d1818b00da 0xfe00280270356 0x21aa03fcb210f9d 0x2ee2d185930aa2) (w 0x109c1ca820118a5 0x18b416285390a6e 0x21bc16f84f30c56 0x23fc3b887250176))) (q (q (w 0x1e5c0c286910d1e 0x210443387d3166a 0x18fc32185b1105e 0x62c0368579007e) (w 0x9c0d58b2f0346 0x784558403f800a 0x295205dc8cf05fe 0x21fc30d80bb05f6)) (q (w 0x2ee41a85a307fe 0x884118810f05fd 0xb14161820f111e 0x2ec449861505be) (w 0x208442687f11116 0x21942d887d9106a 0x1a4434a88ff0cc6 0x1f643ce815f0272))))))) (q (q (q (q (q (q (w 0x2cbc01f8865106a 0x1b401381a30356 0x18544524027800a 0x9a05dc83b007f) (w 0x6ac2c140278552 0xb940d18302821f 0x57e309879a825b 0x23ba0ebc2a903f1)) (q (w 0x262a125c5290ae2 0x2e40e08021019a 0x19dc1108185030e 0x14e439786b91186) (w 0x13cc32585b107be 0x1fb4422887510e6 0x21f440e88610f32 0xc040c580dd0faa))) (q (q (w 0xeb4125852305c6 0x43c0eb8b2f0462 0x230c0c240219486 0x14d43268b588173) (w 0x11ac05c872f0a6e 0xc8c26b8045025e 0x4cc4d0851702ba 0x98c0c582d30d0a)) (q (w 0x260c5b585ef04de 0x18e431a830109b2 0x43c59782e70b46 0x1401380211486) (w 0x22d40cd40cd80da 0xf7c53d879a8383 0x1a8439588c3176a 0x1b841ef82e08497)))) (q (q (q (w 0x16c412588e90e02 0xc38184088497 0x14dc20f83731266 0x1c9402384c10007) (w 0xf8c348868f12a2 0x1b8453d813b07c2 0x21bc3e9879717e2 0x2cbc125884110ce)) (q (w 0x4cc472821e8497 0xb44160c2d303c2 0x92c32182c904a2 0x184c34c424b965e) (w 0x16c40c285f505c3 0x2244449887f12d2 0x25fc12588651042 0x92e5c48b2f0a52))) (q (q (w 0x1cbc12886b90cdd 0x16c41ef853910f2 0x21843cc887309e6 0x92c291887d0faa) (w 0x62c06e8b89165e 0x8406682e30602 0x75c11885791486 0x140368027021e)) (q (w 0x57c3d340218552 0x336625887c804f 0xe5a0afc19b10c1 0x92e2cb81d783c2) (w 0xfc392819b1061 0x9ec0c389730d1e 0x92e597824b0aa2 0x16c443081c1030d))))) (q (q (q (q (w 0x9d20e0cb2f0496 0x20d444989310b62 0x156c5c481c110ca 0x2cbc182818b0346) (w 0x6fc07982f1000a 0xa3454d80110702 0x14a4007828f0212 0xa8c040825f17aa)) (q (w 0x2c32125c06d0042 0x2eec0e042759592 0x25c431f8ac904da 0xa8c0408b2f04ea) (w 0x9d60c787d88383 0x21943ce8c2f1592 0xe0412582310382 0x3cc08481bf0022))) (q (q (w 0xa3c1468a9b0a52 0x204178825f17aa 0x8400282a3001e 0x17cc436410980da) (w 0xa445fa8afa8383 0x168c13186348497 0x192c159853885f7 0x24b447a8acb0daa)) (q (w 0x1f4a159cb2f0d6e 0x2104433886f018a 0x86c2d881b7105e 0x2cbc15983738442) (w 0xb7c3b48bf88567 0x20d44b488930fb2 0x2cbc135897f0566 0xa4412081bf05f6)))) (q (q (q (w 0x14294811117aa 0x6ac0c58a0d00da 0x42417f82310602 0x86a088c0210546) (w 0x78407981bf12de 0x98c2ca828f051a 0x168c31c86350992 0x8c4180818b000a)) (q (w 0x38c348421b85fe 0x1f4c59a818709e6 0x25c42d8882f10de 0xace617886481c7) (w 0x3cc0df8b8901c6 0x2834147828d0ab6 0x86c17f82310316 0xc040d58b2f0222))) (q (q (w 0x841518109000a 0xfc41840e380da 0x9ec5c4819b0d42 0x1b1c2db824d157e) (w 0x148c118821f03c2 0x16c4401815e8703 0x198c39283810c7e 0x61c34a868f1186)) (q (w 0x148c0d58b2f0316 0x185409c876882bf 0x224c3ec82df030e 0x3cc092815f106a) (w 0x62c15182910496 0x49612081ab165e 0x20c20afc2a31775 0x98c0af424b98ba)))))) (q (q (q (q (q (w 0x6140cd824a82bf 0xdca148c92d11ea 0x90459782910d6e 0xb7c30a8c248523) (w 0x20d444987d90b62 0x2e24148893110ca 0x90409281bf02be 0x2834007821b01c6)) (q (w 0x2cbc17f82310316 0xa8c08483010356 0x148c002806d0042 0x9245ea406d8222) (w 0x30bc4b240e38a52 0x24fc07981bf134a 0xa3c1468a9b05a6 0x62c11880e30492))) (q (q (w 0x25dc171830105fe 0x8601082a300da 0x1a1a036c1ab1395 0x38e136825f1776) (w 0x62c46a85270026 0xc1401085250346 0x426178806d0552 0x79c046814b016d)) (q (w 0x20d43ce887f020e 0x424088c88d1042 0xb6446a801300da 0x842938525000a) (w 0x2b2458680e28213 0x149417888d50026 0x8fc17b80210a4e 0x42411f81110212)))) (q (q (q (w 0x23542938013000a 0x42616c80210a4a 0x18dc2db85e51819 0x11d445e84d90c72) (w 0x14465892d056e 0x149c46e88d50026 0x1e92088cb0d0a4a 0x20f444f88871882)) (q (w 0x3b43ee41258c9a 0x16bc441882511f2 0x2b2458681250222 0x1463a8231047e) (w 0x187c08485250026 0x3b60108527075a 0x196c4c5837100b5 0x88c0de82430386))) (q (q (w 0x198c11982350b66 0x1a540468c4111fe 0x282c3ec879d0d22 0x52c0c581a30356) (w 0x25443f81e7020e 0x25f44468821106a 0x3b444587f1109a 0x23542938013000a)) (q (w 0x2752076c0210a4a 0x2e244c688bd08ea 0xc0c157818b11ba 0x149c009852505fe) (w 0x1cd449d89728223 0x149c4aa86d30efe 0x1e9a092cb0d0a4a 0x23e441f88891882))))) (q (q (q (q (w 0x2c34092864d0c96 0x23540888231047e 0x149c0098ac912fe 0x1bc44e415f8a4a) (w 0xb7c1c1869111fe 0x20e445087dd020e 0x18fc2d78883104a 0x4c2928ac902be)) (q (w 0x2043ce415f8a4e 0x2dc5c4808d055e 0x2b243ec82df11fa 0x79c08385f70296) (w 0x208441a887f1126 0x3b40af897d111a 0x23542938013000a 0x3b608480210a4a))) (q (q (w 0x24b415b84750d19 0xabc0c588dd1196 0x42617f8303052a 0x145c1bb806318c5) (w 0x265c47585931592 0xbc431c8635087a 0x18e00785250b46 0x177a036c23f00d9)) (q (w 0x38a0afc1e118c6 0x4c5648b0d04ca 0x1494135806d0a4e 0x38e01080ed00c6) (w 0x318c32b85751711 0x2dc3ec81e1031e 0x9b412f81070296 0x21fc04682a91592)))) (q (q (q (w 0x38c3ce8821106a 0x4c00282d900da 0x18c135800f0a4e 0x38e010852501da) (w 0x1e9c157815f1831 0x192c5c4883f1112 0x8c411f8b0d024a 0x9ac29380130222)) (q (w 0x852088c52512fe 0x1a4434988ff0cc2 0x16843b6814b164a 0x1a1c3528241020e) (w 0x4c0408b0d0936 0x14944bf826b0a4e 0x2b2408886450c7e 0x3b4007806301c6))) (q (q (w 0x159a009c0050042 0xaa400941118322 0xbfc05f888e8027 0x3b407180130552) (w 0x1e6c0cb85a08027 0x2c3205fc525103e 0x237408488bd047e 0x168c47040e3875a)) (q (w 0x11d426c80e281db 0x1e1413182b70c6e 0x424496823f161a 0x237417380051196) (w 0x257a071caa1075a 0x114a071c0e31332 0x228c083844708ea 0x2fc35285e50266)))))))) (q (q (q (q (q (w 0x2c3426c863505a6 0x43c56885a305f6 0xb9c002852501c6 0x8429383ad11ba) (w 0x4a071c0131542 0x228c076810985b6 0xeb417380e30c9a 0x3b443b40e38026)) (q (w 0x193404988790c2e 0x211443a887110f6 0x38c3ea881d0fda 0x237417380050a4a) (w 0x2a840108527075a 0x266444740e38026 0x2952092c01301c6 0xb9c07181250b46))) (q (q (w 0x42444e40e38026 0x38e00280e30b5e 0x145c09783230089 0x17bc13789a11242) (w 0xbec31a82a905a6 0x43c56885a313ea 0xeb417385250a4e 0x4c01080e31542)) (q (w 0x21d40498870808b 0x2074071c7ed108a 0x16bc04941098faa 0x21c443b864b0eb6) (w 0x20743f6884510ea 0x37425a87d510fa 0xb8c10e82af0602 0x14940028013008a)))) (q (q (q (w 0x24e56480210a4e 0x11410e80530b05 0x42401085250026 0x2b24292821d000a) (w 0x2e24010852711ba 0x442029c0450126 0x20943ee889f08ea 0x14c2d788771106)) (q (w 0x149c56480931712 0x11400280210a4a 0x20746248bee80a7 0x1e640468a7b05c2) (w 0x3743ea887d10e2 0x8429285270b06 0x4c0878045000a 0x149434e86868127))) (q (q (w 0x8458680450026 0x42407187d48213 0x25fc00288bd1252 0x23745868525008a) (w 0x2fa071c0210a4e 0x14944bf857b0c26 0x24c07180cd161a 0x1145648b0d000a)) (q (w 0x4c08785270a4a 0x160a049c02100a6 0x192c5c4887d039e 0x4c01085270126) (w 0x2342404093808a 0x3743ea88710f32 0x2c34292897f0b06 0x24c31f80051592))))) (q (q (q (w 0x4c0878527008a 0xc26140bf8042 0x1a3c4a8872515c2 0x29ec1f083e30d22) (w 0x1e6409d808d0dc2 0x21f4422887510e2 0x2c3405f81090faa 0x18fc3218ac912fe)) (q (w 0x149c1d5810f0126 0x4c00280210a4a 0xe0298579008a 0x21cc029c0dd0b05) (w 0x149c00980450006 0x274c3c840038042 0x1b5c13e808d0f12 0x14118806311aa))) (w 0xbfc4c48081161a 0x149c2928a4505e2 0x8400182a3075a 0x27)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123157517549721),(2,1425454),(5,828762948562706567),(7,129205704016046),(9,5132004283082943235760836045447255),(13,139103993200816),(16,123159128162457),(17,16980050080),(18,62871522110311706454532236),(19,1135026962529476624),(20,6973621448971180490896),(22,846779546028187787),(23,8633913992795529732231),(29,117660227911766),(31,138554706452539),(33,710633199889514336498672328718),(35,12765709902292852490266),(36,10588926520659726909454),(37,9187537022178238677176),(39,16711811181),(41,1135030263950286935),(42,8458366497383761163936758522937403),(43,1067482318531788994),(45,128451098641342737766514699),(46,66498447197151379519078544),(47,8966176083396844109958),(48,7158129430352400441490),(49,76473229069260067257565337),(54,1253521),(55,8458542304514384256673518287552571),(60,1053959967998656591),(63,47524322924691855512473308471092314126),(64,12349284497),(66,16443179168),(74,16979853465),(75,995414828620726448),(76,16980385945),(78,873799495061995695),(80,4192714342501109069515531197592107008643366978),(81,842269899086766219),(82,792729752825897095),(84,106390195037559124419797065),(87,927843781712404495),(88,8707921672962785788108),(91,36874451373270504478785550),(92,238046415110158),(93,138554706968699),(94,1094498966547349654),(97,1433760),(98,2535548817783202240660741470552093),(104,2435231454547406831622),(118,139104530292924),(119,119309226336310),(123,480499972275826670437391612152669622444048),(129,16980476089),(130,12706006444861489617883541118887532360939052904099200018677774),(135,12550611089),(136,38689205305894383684870173),(139,103365838348433),(147,316949526648469126552444125201),(148,32342160285471891928621070),(150,102816149643417),(152,927841582420713487),(158,9335146993666846294199),(159,9335115457474338201745),(166,139104530219186),(167,37480722248663320230166562),(168,27203930368164196423786506),(176,3383607),(181,1135044008315650224),(184,995398333932773533),(186,13490323601),(187,16711418013),(188,837755298705260571),(189,16980467932),(190,4421872330836653025046226767724572),(192,2231330003076105049099597800194062),(205,58491143595836943550005854831098126368),(218,1324083581899038726),(224,1117005965272211534),(226,1468216364308684806),(227,1324087979945549830),(235,51685637283911688675049486),(236,1139539361136042158),(237,4604520488878346767116093559791658),(241,12685074598),(245,1139544311555875029),(246,10994736874783114616842),(252,12550865072),(258,10551947481162623344672),(259,9187460436242742911129),(260,133056612122735),(261,10552366373101231144974),(263,2028404386284037923464322595741730),(264,16711876761),(265,51513710520542272821022295220805615630),(267,1117021365079072888),(270,138554170359931),(279,100617059385486),(283,1135041261549846657),(290,2007200),(291,168229171781650),(293,963872585308356635),(301,1099011912359174291),(304,12617932976),(309,138553096355963),(312,7140022237434078848244865241972753),(314,1008892084880678929),(315,309514329630174494103362076689),(316,133603280773274),(317,136355683942519),(318,79170877382671),(320,5132063721131266305786666357014575),(321,9298276025712023183453),(325,826977194986585728208567721998),(329,8966067988208150691990),(342,139104932790425),(345,554659400821551577332726366230),(348,34712983403689647988020765521403049105552361193538),(351,1135007169910759478),(352,3813556048864715026671452899508238),(356,138554707230843),(357,7139947984606919054668846254522385),(366,219910648012884),(381,139103993036979),(387,12617908281),(396,16979796001),(397,139103993200785),(398,14794739153262386675778),(400,1089950281171083343),(408,2900067),(409,1468220762355195910),(412,1139544308938367130),(413,127557778923686),(414,124258706907271),(416,963883583378350214),(417,12550750362),(428,15168250022),(429,73449401725068866288173190),(430,15839338672),(432,1022577162429878804993747976214),(433,134156727967922),(442,12175328519691929477130),(444,129207314784426),(445,133606502392010),(446,1825580289944514897476308764278790),(449,1288082823701569558),(450,981897982156300426),(451,1053965466496622688),(452,16711811247),(453,113811266068615),(454,2596450522304369846279297107755034),(459,33247194222517308220424206),(460,16309379155),(462,981899631557959818),(464,129207784546474),(465,73450951463258936370118850),(470,2072825),(476,2040052),(480,1139539912905294018),(485,12987503193784427675680),(488,1017927327051800742),(489,8458366497383761163934009743867930),(493,1135024766056366199),(498,174244678830521261250616423900806008455184),(499,247617025176164643819313709072),(500,9187537022178238865602),(505,567628210018593194584837845514156841074714),(508,9335115465721481019580),(517,1522266157712302098),(520,8117553797862142460051),(522,133605831172311),(524,47691105124375790901842761364011450400),(525,981902380739747986),(529,6937411064062484277705970576605191),(532,1540295949585768470),(536,139104597278899),(538,133605831123122),(539,38689205305894379993669654),(547,2596450519886038569186124844236826),(549,75264635291046463315312792),(551,38689205310393581574504470),(552,21270122678717397780720007957734227990),(553,2596452998183968774670684097085462),(554,2474746153001084556514479980462106),(559,136905506832571),(576,5050698839650492572326613590712334),(577,67797767510161627584789409331341950993),(579,1121515618656944322),(580,977399330331181209),(584,8560307183028392280258),(585,100617126535211),(588,38690127764707350038134806),(591,106390195055573522123587613),(594,1058449279075868826),(596,38690090862199362336251929),(599,133606435037354),(602,1094503364929478830),(604,539806541559686229030786384006),(607,1288072927291637782),(616,1135035764192968871),(618,134156727894203),(619,846779546229465235),(625,8966135553199758000274),(635,129207784661197),(638,1139544312226996437),(639,995415927595483293),(641,12349341841),(643,10551929466763308433433),(646,1013431425616593053),(648,35666521664332205174030362),(652,1135030266232520860),(653,133605831188693),(665,133055537717371),(679,13872496542762679066649),(681,16242262243),(683,13872528070710259392600),(686,133056611459195),(688,35666558697440186170810382),(695,197919140020264),(703,11812446353),(704,1288108114348269600),(705,12550668441),(713,1062978719843827886),(718,16712097881),(719,1639370194860736556),(723,133605830336563),(725,138554170474672),(729,94905178327237567212568623),(741,8264979100320718872634),(747,1139547061072363626),(748,204517216788564),(749,204517485224020),(756,139103993299101),(758,136903694917816),(760,614092315121282617532349014210),(765,138550948356203),(770,9335174018565091754189),(771,2474746153303426691882579531448342),(772,1139540461117464759),(775,1053955574717079606),(782,14905527725538191032378),(784,316948316947796188837672386582),(788,38690127764690308614586390),(792,138554170278089),(793,136903694680224),(803,1909596618937516142),(807,1819525176280154208),(808,14351864145614343323654),(809,16711360601),(810,9003105606939157643476),(812,16711614643),(813,14942159955973048975366),(814,15089733908562725388294),(815,1053965466362183771),(816,3449143),(817,3481903),(818,10588926520659726876686),(819,3547451),(820,1860057023036440686),(822,1769969632091111458),(824,3350797),(825,12802589859298276622362),(829,3350805),(831,3449113),(832,3514649),(833,3547417),(836,3416349),(837,1139541011677962287),(839,3383583),(843,316949526648482637352332951578),(844,1292603469987758190),(847,14499591248083033849922),(848,1945625415956480110),(849,3187043),(853,3350827),(854,3187015),(855,129205167055002),(857,1053944579600900150),(858,129205167054875),(860,3547439),(861,130305953980587),(862,3186995),(863,1288077324331458574),(864,14905523218638552064018),(865,3055923),(868,9298140877039728304144),(869,12550815914),(871,3547447),(872,309520677191744295698472108049),(874,86447494099196842124509198),(875,30575955900960059980957765043335987214),(878,1094478076094898203),(881,14647165200672710262850),(882,2028448957264014187361744988487686),(883,931039717589282766653393403976),(884,14942313105852063088706),(885,133050705985670),(886,1116972981198831736),(887,15052993570294320398402),(888,1053922586415644778),(890,12618009843415447429145),(891,3383631),(892,139104932823228),(893,3481935),(894,3514703),(896,1117012566570098778),(897,3187027),(899,657604719695413264),(900,102816619372694),(903,3449175),(904,3514711),(906,3383643),(907,2842911),(910,3514715),(913,4722803380417313587217),(917,316949526648482647250957893664),(918,37783285790007848596078624),(920,4353868498392762761241),(922,316945899096179484175469338656),(923,15167184935),(925,133606502391883),(926,16980050096),(927,3416427),(928,134156727894201),(929,302089711967283698051345506351),(930,2974031),(932,13355929156955920621615),(935,114856992344515369245573180),(936,37783285790007848596013088),(937,21270122678717397559341061375638716486),(938,12550791321),(939,38689980154715519794282518),(941,133055269232695),(942,60150041535618542340655862436522688546),(944,2596448046424512636448182318333984),(945,36875632109028400601186326),(949,11585118278274758623261),(952,3416445),(953,121509995192496),(955,316949526759199150936802656312),(956,15570960529),(957,1873567821918552174),(958,1891582220428034158),(960,316949526648482642302819942422),(961,128654538793115),(962,1053945679448522926),(997,443221224191930845765803925530),(1010,27808651491856697866321945),(1024,35665377961693285567373326),(1027,1058448728716075162),(1029,136905506881737),(1030,133606435012778),(1032,96218408689806),(1033,940873120095352194018654511133),(1108,121510599205058),(1109,136904298651801),(1110,103366643826715),(1111,3449209),(1112,133606435258566),(1113,2596448046424512636445982758207520),(1114,2892063),(1115,316949224417000716495858483225),(1116,38690127728666462082613303),(1117,65893393987040003142942866),(1118,316949526648482647250957959200),(1119,316949526648482647250689458208),(1120,1094503914685292719),(1121,3547423),(1122,11745337489),(1123,828762948495417479),(1124,1094478076094898346),(1125,1927611017446998126),(1128,101167352135703),(1129,15839617219),(1130,128657491705979),(1131,1288079525166710798),(1132,139104530170044),(1133,136351656632407),(1134,136353804632183),(1135,91277958146518317734944782),(1137,3689592037162287955986),(1139,1288082823433101326),(1140,1116992773615968284),(1141,139103993397456),(1142,16712040624),(1144,1139547611231568050),(1145,37782510941179011878092822),(1146,3514721),(1147,10589007612394074669088),(1148,128651182932074),(1150,316949526648482626907777875994),(1151,3416379),(1152,2580767),(1153,981864992377716826),(1154,1058470170803429515),(1155,1008886590141939808),(1156,65889777961274712713953320),(1157,1139534415615557826),(1158,13355992209000575574090),(1159,2810167),(1160,10588962553855329222678),(1161,2810143),(1162,35666558697440186170818582),(1163,3383639),(1164,3088727),(1165,1135043459901522039),(1166,2547999),(1167,1117005969500332110),(1169,819735405792378934),(1170,9187537008432262865049),(1171,1139532216458084546),(1173,601704753445917053985316331666),(1174,3514655),(1175,1121530462063755417),(1176,1117015867252465760),(1177,14315123807345938333762),(1178,1117010367815278650),(1179,1013429225385042039),(1180,1139547611231617208),(1181,981902378725490711),(1182,139100771729562),(1183,103366643826827),(1184,67706745750898610778406958),(1185,1062978718233223343),(1186,1117015865104982112),(1187,12617973935),(1188,1900739),(1189,133606502391978),(1190,12282355854),(1191,2596420805395902284821451881316369),(1192,3416411),(1193,8670987648019868237962),(1195,2744607),(1196,10588926538254060666894),(1197,136354475286653),(1198,1117015865105063990),(1199,133056612221051),(1200,12349341853),(1201,127556637876399),(1202,783706608773414958),(1203,927821796849270862),(1204,1008926173768187931),(1205,932341891634380939),(1206,932347939015483531),(1208,33247231138523453776379918),(1209,38690127764707350038102030),(1210,12550856874),(1211,842274297670213779),(1212,14564270256),(1213,16443211936),(1214,1053965469784858720),(1215,1135030266030686301),(1216,777502516148277350135245922351),(1217,134705208213600),(1218,124524082331790107717861432),(1219,12550873242),(1220,76473708639559541937594487),(1221,2028404380540865417948601748922374),(1223,37783285790007848596029514),(1224,139102986404000),(1225,12550865056),(1226,16309305533),(1229,930969599633477189229053665305),(1230,129207784038539),(1231,106692426492474327390945336),(1233,1466543),(1235,11179303422752780386336),(1236,3481963),(1237,837769594638655542),(1238,16980541660),(1239,837769592356388891),(1240,16712097976),(1242,139103993200841),(1243,15089733922307694616582),(1244,139104597278907),(1245,1558296054712582203),(1246,15168299209),(1248,1121520016837673154),(1249,1639378441399312428),(1250,930969599633477189228986564633),(1251,128452869835063674763034666),(1252,684627416971264024),(1253,1441952),(1254,123709286916290),(1255,1135044011000307920),(1256,1094477526137757862),(1258,41875712444587102793102556288214589472),(1259,9150639005139001606187),(1260,977398780709625990),(1261,139100771664026),(1262,106390010462029247152390169),(1263,1139544861244612796),(1264,819750799357165583),(1265,134156727763133),(1266,37177715971965069708967958),(1267,133605092679833),(1268,38689205310397979621015574),(1269,1288077324331466777),(1270,1094498968359362743),(1271,3394610777814538125334),(1273,316949526648482644502111731738),(1275,2028466290842674116885172300431366),(1276,693282995252667918627511648273),(1277,2028466291749516060052333485178886),(1278,14027399334),(1279,35665377961693285567348750),(1280,1139547611298758872),(1281,138554371817693),(1282,9334989360532122624079),(1283,16711811248),(1284,2596440612436383308479007469862934),(1285,1288079525166710806),(1286,103366442328217),(1287,103366442352785),(1288,1139544860908806301),(1289,12765628834750780792861),(1290,12212194982943049449538),(1291,16443203754),(1292,38689205292379183065022486),(1293,127558516916398),(1294,1288061931168702486),(1295,190767415115790),(1296,702645114417455128),(1297,4058639517422450851854),(1298,8043694750228364476572),(1299,58639839069355527435075730),(1300,16309305554),(1301,136905506963639),(1302,102815746990234),(1303,1139531114798727325),(1304,10588962553855329320982),(1305,8264983604474263158880),(1306,4464503924086947323918),(1307,2596440616365724281638674877382685),(1308,35666558697440187714371610),(1309,139104597278925),(1310,601707171445247327774319198361),(1311,1139540462862295197),(1312,8633913992245169733770),(1314,139100570230937),(1315,8966176093292985958600),(1316,626471110792895620445891321903),(1317,708163967464019834324151296032),(1318,11812470937),(1319,626471413319574997075018350763),(1320,316949526648482624708486250518),(1321,9298212975316300472413),(1324,123707676098713),(1325,33248411874279150472871950),(1326,38689205310393581574504462),(1327,16309379282),(1328,1288077325875019802),(1329,12617908257),(1330,37481017396572899777249346),(1331,10738671761),(1332,12765628837499559862301),(1333,133056611958907),(1334,136905506832567),(1335,950360688727310483),(1336,8670987639222433071242),(1337,8560307181378587918530),(1338,1135043457754038391),(1339,129207784562893),(1340,1017922379652120710),(1341,1288079523354746894),(1342,102816283861146),(1343,1288061931168702478),(1344,247615211787444229074806390802),(1345,1121515617918664857),(1346,11437512798288466075698),(1347,136901010129049),(1348,316949526648482626907777941530),(1349,8265136760399987286172),(1350,2040024),(1351,7158183480145401471146),(1352,851278747542053002),(1353,16711876809),(1355,3948040130970780033053),(1356,1288072926284955665),(1357,101167352135815),(1359,3652752582862803386374),(1361,16617195862012337906097615151594356742),(1362,10551947485560401297437),(1363,1288077325875019790),(1364,136905507012792),(1365,2596450522304369891318592856252445),(1366,33248411874279150472871953),(1367,33248374958270805893660686),(1370,16980525176),(1371,136904768684185),(1372,1012721393541574235948188811274),(1373,1288059731944095769),(1374,136905506881749),(1376,1562819447629987950),(1378,12765709907790410670109),(1379,69290938346567771455082516362423664666),(1380,1286297),(1381,708167596529302828199763984431),(1382,1288079527045734425),(1383,16712106167),(1384,139103993299131),(1385,215511326064680),(1386,38689980096166527024807961),(1387,2596440616365392222227649249099801),(1389,2028466290842674116885172300505094),(1390,1288077323928805393),(1391,139104597278905),(1392,1558314196654506013),(1393,103366375219353),(1394,15839395985),(1395,842273746773524627),(1396,102816619405466),(1397,1062978719844114637),(1398,559608744307974275205379317782),(1399,1053955574985613390),(1400,31737992492042912719716392),(1402,30226318708694410943070226),(1403,46528578015425498949826827398431260680),(1404,4427745545031283966018),(1406,101167352111254),(1407,1950108670390173718),(1408,1139532215182966941),(1409,1117021362931589240),(1410,15168250054),(1411,15168364745),(1412,1053944575775694954),(1413,1094478076094898330),(1414,85771571437601),(1415,12617777297),(1416,139098959618193),(1417,139104933011672),(1418,133606435135689),(1419,15570952337),(1420,76473561110659443088392348),(1421,15839338695),(1423,16712098008),(1425,15167774855),(1426,10551947485560669921312),(1427,190767012429838),(1429,13960085609),(1431,113259361722383),(1432,316949526648482637352332951574),(1433,1540279456911474743),(1434,927843788289327131),(1435,106390195055573522660458525),(1436,133052786663440),(1437,133605830893746),(1438,1017931177355690118),(1439,133606434980006),(1440,133606435258534),(1441,12550873258),(1443,995413179554291858),(1444,1134992874514653275),(1445,9150287705671201398812),(1446,9150566928848098377817),(1447,1044958822836748464),(1448,12617900192),(1450,100949364703452945466384398),(1451,124256626532487),(1453,139102986404025),(1454,2028466291749516073564784185065478),(1455,139100771729578),(1456,11745362073),(1457,12550815898),(1458,102815075901594),(1459,71032730812578761746538634),(1460,1058470170803527855),(1462,1053944579198673062),(1463,139100771778736),(1464,138554170417353),(1465,139104530170043),(1466,1053945129558458539),(1468,139104597401788),(1469,73753441096000287909757084),(1470,104576584884155152513753114),(1471,16443211952),(1472,65894353330339971014918343),(1474,1067482319941173442),(1475,2842927),(1476,138555109933185),(1477,9150422813659485626426),(1478,9150548930945954291766),(1479,1117015863091470423),(1480,1117015867252736089),(1481,96218677125262),(1482,101167352135855),(1483,8634085116382599127127),(1484,1089994265327247447),(1485,96768768655499),(1486,16711876791),(1487,16711606361),(1488,12617965744),(1489,136901748301977),(1490,134705946517679),(1491,16711876792),(1492,11142315338119512449038),(1493,1135030261869674529),(1494,11437512798288466075686),(1496,16980041904),(1497,9298086833846011830353),(1498,7600761199081552486428),(1499,1053944579668443311),(1500,1499311),(1501,16712106168),(1502,16711655608),(1504,1094504467595215022),(1505,12617965728),(1506,133056612335814),(1508,133603012305062),(1509,896305464738879200475201789994),(1510,12550865071),(1511,981870491076845706),(1512,941366132379713688),(1513,128655411306670),(1515,1089990967061094493),(1517,8670843516337842946223),(1519,102816619511962),(1520,103365905457297),(1522,127557778587783),(1523,968375087236792467),(1524,11745362065),(1525,40378910957826702979635957540736958490),(1527,136904365752494),(1528,14429143118),(1529,16980582584),(1531,119857236893723),(1532,10552519480646496944142),(1533,8265123242997524987979),(1534,11585037196439035658266),(1536,32342160285471893740584982),(1537,139104597409979),(1538,96768768655403),(1539,117657945169943),(1540,302093943945603180294874726432),(1541,4908897767164986788868716868894752),(1543,963872585039691799),(1544,117659959230487),(1545,6774904225824438300009259652792334),(1546,123154966257689),(1547,272374313882111892612714856462),(1548,272374313882111892612714856465),(1549,32342344752901634981748753),(1552,1288061932712206361),(1556,128656685785135),(1557,1008919572671488015),(1558,103365838373009),(1559,2914801762269296590870),(1560,1990851),(1561,12617973793),(1562,1099011913835569335),(1563,27808651491857247890653210),(1564,1292601818639646749),(1566,1288055334098911249),(1567,10551947470166701637649),(1568,32342123247851515010088977),(1570,12617932960),(1571,123315045737123898500644930),(1574,1017931177355690127),(1575,7895909093815544946774),(1576,1288072927291637786),(1580,8671019169918859362480),(1583,138555177124016),(1586,139104530170013),(1587,9187491975185238081712),(1588,124808529838247),(1589,1139547611231649980),(1591,15101034649),(1592,139102986404016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x924086893f0971 0x149c00989770e12 0xa8c010852505e2 0x2f2445140138006) (w 0x1a543318221037e 0x1e9409d808d030a 0x4c32687e1110e 0x2c3400283ad0462)) (q (w 0x291417882ff0102 0xc01085250546 0xa8c178813d10f2 0x4e01085270006) (w 0x116169893f02b9 0xbc403182fb12ee 0x18e1518525148a 0x4f400985af113a))) (q (q (w 0x841788527000a 0x111a009c0030546 0x2fe2049c73502f2 0x235436b40bf916a) (w 0x18c498897d03b2 0x8c418c8527075a 0x6ac3ce808d05fe 0xa8c29282f10602)) (q (w 0x4c40480210006 0xa34126888e80c7 0x1a543318221037e 0x8c43ce808d14f6) (w 0xc0417f83190356 0x29143ec887f05e2 0x2024031863f0546 0xc01085250026)))) (q (q (q (w 0x30fc16f84188027 0x1f5443e87991062 0x336007892480c7 0x3343ee40dd8f42) (w 0x16bc06e808d0902 0x2c3429380630126 0x149413582a30102 0xb7c20c8bf880c7)) (q (w 0x20cc3eb888904fa 0x2c34292826b00c6 0x160a031c2a30102 0x14945648063040e) (w 0x90402a869080c7 0x21e406282df187e 0x211443a87991062 0x1563ea887d0fda))) (q (q (w 0x28f2066c26b0126 0x1e8406285510482 0x1e7c3c587a30f22 0x3763c487a70f26) (w 0x1f3c3f0847504ed 0xb7c03740e38fc6 0x11d445188a7107a 0x1a3c47f87250a6e)) (q (w 0x2340718a7b0d22 0x15406685af01ba 0x9f405f827080ab 0x15441988710f36) (w 0xb645634055961a 0x21e430982571256 0x1f5409d81850d22 0x1e64438808d10fa))))) (q (q (q (q (w 0x18c02a897700a6 0x25fc1518081161a 0x4c29380031592 0x9da02ac0210a4a) (w 0x24944504063832e 0x14c53d883f0086 0x65c0468ac90fc6 0x222443e80810f4e)) (q (w 0x18fc3258b8910be 0x84292852700aa 0x15600980030546 0x23fc3b5824107e5) (w 0x30fa05fc2df0c26 0x1a44040879d031e 0x14c41a40bf817e 0x149c43982a3017e))) (q (q (w 0x2b243ec896912fe 0xc292887f1126 0x84009800500aa 0x1004536888e80a7) (w 0x614348895115c2 0x1e740468969031e 0x2b243ec82a30102 0x14c5c4887f1126)) (q (w 0xc009800500aa 0x20ea001c0210a4a 0x1d5c3d840138c36 0x4c44240218f76) (w 0x1eec10287b08027 0x186c3d840538f6e 0x186c40a40558f76 0x11dc22940bf903e)))) (q (q (q (w 0x33623b80fb08a2 0x2f0a06ec2a517e5 0x136446c4109834a 0x230c397810d8a6e) (w 0x4243d2808d030e 0x49617980fb0be6 0x20c2097c2f30211 0x230c46b81850dba)) (q (w 0x1e64046810d0e5e 0x494438810d825e 0xc5c882f304f6 0x5f2092c52b041a) (w 0x14dc1f183930842 0x61c34787250a76 0x3ec13e879b146a 0x33444381091092))) (q (q (w 0xbcc086412f82c6 0x494097887910e2 0xc5c882f30c3e 0x293a086c52b041a) (w 0x1543e088c90bca 0x1e1c04681050c2e 0x1efc5c882f30212 0x17cc3dd87b30f56)) (q (w 0x83400187b90f8a 0x37408687c30a56 0x1494295820d0006 0x62c5e141058a4e) (w 0x4161798105021b 0x49644384370fc1 0x374178829d1311 0x57e2b688ea825f)))))) (q (q (q (q (q (w 0x14dc21084f10142 0x1c941a283d511aa 0x286424c8ad7115e 0x4e4349868f0e62) (w 0x22043eb88330706 0x8409280cd1092 0x138404940218c3e 0x3ec3d487bb00aa)) (q (w 0x28dc41840218042 0x2e4401087d510e2 0x2f3c14740218a56 0x24e12482d3127e) (w 0x37401082e7053a 0x14942938105025e 0x86295820d0006 0x4be0ca81910f51))) (q (q (w 0x83400181050042 0x8fc0d940218a56 0xa74082c30105fe 0x14ac106800305e2) (w 0x5ec39283ca82fb 0x2340c3889d0d1e 0x2e4409e80fb0f46 0x1f0c295820d0006)) (q (w 0x4f4295820d0006 0xc040d2813d0502 0x149c14e82f30b5e 0x43406e817d0042) (w 0x3142010c17d05e6 0x121443640dd8496 0x185c5be413d8f6e 0x70e242883c837b)))) (q (q (q (w 0x2d3409e8053040a 0x230c105822080a7 0x119c2b241cf8d72 0x98c2f2828f0aa6) (w 0x18e431b817b0b6e 0x1e942428786840f 0x14dc29c813d07be 0x1a840ec8a6a8417)) (q (w 0x5ec10385e51312 0xeb410584d90c6e 0x1cbc295820d0006 0xbcc17f8301034a) (w 0x6941188b2f039e 0xbcc14e830105fe 0x22d461f41d982fa 0x1e5c417820b10c6))) (q (q (w 0x4fc30484d90a0a 0x1a2c421817b075a 0xc0ec85b11852 0x5f4179852b041a) (w 0x840be82f3021a 0x4fe14e80228043 0x149c0becc3f0f31 0x149c41741d99496)) (q (w 0x275449a42079062 0x85622186450be6 0x86e0c3808d0f21 0x90e3e38485114d) (w 0x92e39788c30409 0x3da03fc0af00fd 0x1fb442287d5187e 0x149c10387b910fa))))) (q (q (q (q (w 0x25fc10680030756 0x1cbc46184ad0a56 0x92c461807e815f 0x14a07bc4ad0e5e) (w 0xb7c31687751186 0x1ec2029cb4b095a 0xf5457241c38386 0x14c10585390b32)) (q (w 0x2e44293813d01ee 0x14ac10680030386 0x9ac10680030486 0x14e256852b12fe) (w 0x1f1207bcbf110c1 0x1f1a125c5f30a0e 0x4243d2426f8a0e 0x2e442918b4c8213))) (q (q (w 0x148c06e42718a56 0x21f206ec0f71596 0x14ac4bf8523189e 0x1494293887084ef) (w 0x14dc39788c301ba 0x141c3d840dd84ee 0x92c13786690c2a 0x1cbc46187250b62)) (q (w 0x1edc59a89ea8497 0x1f5c07d838284ef 0x9dc29287bb1066 0x37439788c30496) (w 0x14ac106800304e2 0x13cc28387a88497 0x14ac106800304de 0xa0627987e084df)))) (q (q (q (w 0xa4622185f31236 0xade3e984f310dd 0x1cbc2d8809f039d 0xb6c0ec820685b7) (w 0x2eca0ecc72f1186 0x14dc26f887d0a4e 0x1e1a16dc1d90a76 0xb860a58c3f13d6)) (q (w 0x110c1708c0f0435 0x2844fc8ad28437 0x229c1f180fb0d3e 0x1b243e3885d1136) (w 0x14dc1c984db09be 0x22bc33f87250a76 0x85410d86930d1e 0x14ac106800305b6))) (q (q (w 0x137c10542db895a 0x2e3c121852703b2 0x83400182db1722 0x16c441741d98a56) (w 0x2cbc46181cf11ae 0x81a16dc72f0462 0xeac293821b02fa 0xc39788c305b6)) (q (w 0x2eca0bec52b041a 0x81e29d853709be 0x1544515421b973e 0x310452982db914a) (w 0x14dc26f86c9107e 0x5f45cf84ad0462 0x73a0bec23103b2 0x1afa0ecc0f70b62))))))) (q (q (q (q (q (q (w 0x149c3dd887104fa 0x16c43db42e18a4a 0x230c0c381cf01f6 0xc59781d9039f) (w 0xb84118852b041a 0x834001872f1186 0x148c3cc41d98a56 0x3de07b83df0f36)) (q (w 0x17cc30a80fb0c51 0xf7c08487910f0e 0x426295820d0006 0x1c140e280010815) (w 0xc7422c82e18de6 0xf8c2f9869f01f6 0x219c3db8841146a 0x1c4c084879710da))) (q (q (w 0xbfc118818b039e 0x14ac106800304e2 0x69407b84eb0726 0x82c29d8bb30602) (w 0x14ac106800304e2 0xc040d28b2f0316 0x3dc5cf853a8213 0xf7c4d887a285ef)) (q (w 0xc660df8bc885f7 0x2bda1b8c97110d6 0x71401cc0010072 0x19fc1b8864508b2) (w 0x19ec35681870d26 0x120c1f1893301f6 0x1e5c43387b71082 0xe4c5d984eb05f6)))) (q (q (q (w 0x73c389853b0a6e 0x14ac10680030462 0x2cbc08482f7173e 0x6940be81d902c6) (w 0xa7417f83010316 0x73e4d888848213 0xbde32281c508b1 0xbdc35081cf0429)) (q (w 0x19fc38786ad0072 0x13ac34988c31266 0x61c33d839307c6 0x3ec241853b0a6e) (w 0x1e6c438827d08ee 0x9ac3dd88491102 0xeac29285271112 0x6940be81d90212))) (q (q (w 0x14ac106800302c6 0xa7417f83010316 0x834001829d020a 0x55c57440398a56) (w 0x14ac07b84430a52 0x11ac5ce827081ef 0xc0d980f70a76 0xbfa07bc52b041a)) (q (w 0xe407b8109847e 0x137c12140f78602 0x81c10d817d8416 0x8fc295820d0006) (w 0x289a07bc2ff01ee 0x73e1248ae902a6 0x73a0ecc84b0126 0x2e745c841cf90be))))) (q (q (q (q (w 0x73c26f853708d6 0x11dc43e41cf8a56 0x73c0d942158f8e 0x149429381d90602) (w 0x834001803901ee 0x69404941cf8a56 0x3dc29281cf0127 0x2c3a07bc0390602)) (q (w 0xa0445341cf834a 0x3de14e80f683b3 0x2e20bec17d040d 0x2cbc0d98ae90266) (w 0xc0410680030212 0xa3c54d81148173 0x6cc574824902a6 0x24c295820d0006))) (q (q (w 0xc0405c85250a4e 0x3dc397829d0a56 0x2ef401cc10d0072 0x20fc27987ce8127) (w 0x24b42e888cb007e 0x4542d8826f01b6 0x14dc22182b70522 0x834001827101ba)) (q (w 0x14c29b403f8a56 0x1fa01fc03f1692 0x92c46184ad1416 0x2a6c079803f0e5e) (w 0xbbc12f826d051e 0x1f3a01fc0930072 0x2bc21b80e307ca 0x9ec09285370496)))) (q (q (q (w 0x36c2e88bbb1722 0xa3c54d80f3022a 0xbbc12f826d12fe 0xe4295820d0006) (w 0xfc29285270756 0x14e5e885c0807f 0xa7401c82e3007d 0xfc177812e807f)) (q (w 0xe4295820d0006 0x65c0ca87868073 0x1fe0e08860807f 0x24e44385f310e1) (w 0x2be3f085f30fa9 0xe205cc2ef1785 0x15c43bc40218042 0x3762fd8b088073))) (q (q (w 0x164a071c2f118d5 0x157445240f78b46 0x17ec06e88a0821b 0x22245a682ca81bb) (w 0x496105817d0d92 0x22220e0c6d51111 0x1452103c83f0296 0x260444f421b874a)) (q (w 0x9be190886a8497 0x9f641f81e71141 0x2612140cc190f49 0x172c41942918cd2) (w 0xd423089d88597 0xbee09d883285ef 0x282c3eb43218f9e 0x13cc5da4371943a)))))) (q (q (q (q (q (w 0x17cc43b43739766 0xf2e5cb88768703 0x2eb206cc0d909ad 0x17cc4e243e58bee) (w 0x2a632680a887e7 0x204a1ffc5f71509 0x17d445b44098c2a 0x109e1928c668833)) (q (w 0x30a2107c1b9041d 0x185c2d944479492 0x114630d8742889b 0x22ca0a7c559029d) (w 0x64406244538c9a 0x10e2d78042818b 0x1732050c5570141 0xc7c21344618aa2))) (q (q (w 0x109e2fb8510863f 0x10da233c5f71471 0x192c03744378322 0x12061ef83c480df) (w 0x12021c0c381113d 0x120e3c8882f0122 0x126e3cc85f30f49 0x12e63e086190f61)) (q (w 0x1732264c3e91739 0x2e2c4184315862a 0x135e0a087e2899b 0x13ae3cd81930f75) (w 0x28840c681930f11 0x14c61528bbc8a23 0x1f0229ac4291089 0x20d22adc87708f6)))) (q (q (q (w 0x1e722b3c83108ea 0x1213acb0d04ea 0x11d443e45758186 0x6343ec457b9126) (w 0x60609d81808b2b 0x168616f81390585 0x16ce3e1818d0fbd 0x71a2e3c0f30c51)) (q (w 0x19b447186a70002 0x15643a441c78372 0x80c0e981c70aaa 0x2ea42268bfd0446) (w 0x1cfc33181c783ce 0x16bc348869511fe 0x242c31c41d38296 0x1556120844c8407))) (q (q (w 0x133458186190ab5 0x20d430c888c8ab3 0x27c0e982048b97 0x173612a8be683a7) (w 0x924146822505a1 0x17ee20685d08bbf 0x10c2070c0e114dd 0x146c28a443184c6)) (q (w 0x178e2f185fa8c13 0x96612c84170ba5 0xa1a2fdca030b81 0x15c424846259822) (w 0x195e2d180b08923 0x29d2335c5f51049 0x2222336c8e905be 0x19be450886f037a))))) (q (q (q (q (w 0x1e2226bc4d71111 0x52c2604675811e 0x19ee04787a68cef 0x19da342cb710a19) (w 0x17ea343ca0b0e2e 0x2fec3f245fb847e 0x1a2e410888d0f7a 0x21a44318c1b0f2d)) (q (w 0x30543de468d90ca 0xb7c61b469b807e 0x19ac44f469d8282 0x1a9604788e68cd7) (w 0x2faa353c29915d9 0xc9428a46c58f96 0x16b443146c78646 0x1c5c0de46c99106))) (q (q (w 0x71e13f81c68da7 0xe8c2a883a90c11 0xf7c47b8a9884ff 0x235c1d889ba8c13) (w 0x1dec3a888c312a2 0xe943b946d58d42 0x52c33986768daf 0x1411d8bb68ce7)) (q (w 0x86a36ec0210db7 0x253210dc9cf157a 0x235c4a280050106 0x2544461877b040a) (w 0x219444681bd0e3e 0x2bd433b46df8296 0x254407f834b08fa 0x1d5c3a8872d071a)))) (q (q (q (w 0x3fe0a585f50ef6 0x21b407f86dd1035 0x9ac36f844310ce 0x1e3a07fc4d90562) (w 0x15fa23ec2ef039e 0x1b863d2857f847e 0x1b842fa86dd08f9 0x1b7c07f86090daa)) (q (w 0x1464158826b09b2 0x2e44a240ff8296 0x22340de89510ef6 0x2b243db46d590ca) (w 0x2c3c3d046df8a32 0x1b144a882d9037a 0xac413584d90ef6 0x842ba47058296))) (q (q (w 0x1c1437085f508fa 0x1b540ca81970dbe 0x9ac26c80ff0316 0x3fe0a585190562) (w 0x8fc11d868d0009 0x86c07f447d8462 0x23c46f40ff8a3e 0x8fc11d879d000a)) (q (w 0x256a346c8650462 0x3fe28f80ff0436 0x3fa36fc23f1395 0x174207fc51f04fe) (w 0x10cc21e86e19346 0x8ec382c6d70a2a 0x1c2e13f8c29000a 0xf541ef85fb0f35)))))))) (q (q (q (q (q (q (q (w 0xac413584d90e56 0x2c3c3cd45fb90fe 0x17ec39ac18b032e 0xac417786dd0e02) (w 0x86c431887f0a32 0x3fc43f864b04fe 0x29d207fc51f0e16 0x19bc4a8877b0dba)) (q (w 0x224c158826b09b2 0x22240a5827f1712 0x3fe28f870b01fe 0x9fc07f851f0435) (w 0x169c31540ff8a3e 0x50436242c38586 0x23fc03745a785be 0x173a2fdc69100df))) (q (q (w 0x1c7c2a686670aaa 0x52c1b581bd08a2 0x146456484aa88a3 0x3fc21c853d0d8e) (w 0x3fc45489ce8aab 0x3fc29e827f0aaa 0x1c045a688bc81ff 0x2fec4dd455590fe)) (q (w 0x235433b466f911a 0x33c50e46c58562 0x1b7643387d315ea 0x107c36e83b117f1) (w 0x14e429b838d0696 0x23d433786c50986 0x1dec4658951125a 0x1b760a582b111aa)))) (q (q (q (w 0x1c2e43285ad1119 0x2b023a1c9110305 0xac446a866f0e16 0x1d4611e81748e93) (w 0xcdc23481cb0525 0x30040e980f3000a 0x25144468b010bea 0x4aa0e9c4d91122)) (q (w 0x240a074c0e90216 0x2db4060802f00f6 0x10411e81a101d2 0xf7c5a6879b0006) (w 0x235460488bd07aa 0x147c43f88870562 0x88a017c8830b5a 0x79c04f8271134e))) (q (q (w 0x15a40028003037e 0xd72020c5ad12c6 0x7ac28b407b8b46 0x3061d185510752) (w 0x19da074c3231515 0x186c343410b8c36 0x21fc228886483d7 0x193434c4223911a)) (q (w 0xac444387011596 0x21b422888f884e3 0x88c32688870c9a 0x2194326886c8527) (w 0x275c326888c8747 0xea6158800503ce 0x1146443864d10fd 0x218c48f8ac10215))))) (q (q (q (q (w 0x19dc0a58b268d0f 0x145c4d185e28ed3 0x1db628f823b0dae 0x1b763a4812f0db9) (w 0x19ac4748a97123d 0xa4c13886dd128a 0xc61485e50446 0x1364221876d000a)) (q (w 0xac446a851f0c3e 0x147c07f80c101fe 0x100438a86c484e3 0x1a2c10585d10e4a) (w 0x6940d185e51346 0x136411d83030316 0x3fc13882f30a3e 0x15a401981d08417))) (q (q (w 0x2c042b9833708d2 0x27c0e387688067 0x1dec335844d0296 0x254435c86671352) (w 0x1a1c33b871f0e36 0x1461480330802 0x9c407f84d90416 0x1d0a0e3c2b111aa)) (q (w 0x19340df87c501f2 0x62c0d1868b16da 0x8ec4a38303052a 0x18f417982b109b2) (w 0x2c020e8c14b12ba 0xcc14985c5160e 0x13640e381d1000a 0x9c428f80ff0c3e)))) (q (q (q (w 0x193439a802e8067 0x221c43f87011602 0x147c26c803310c6 0x3b407f827105e6) (w 0xbe07f827105e6 0x82019c23b1761 0x142f282230526 0x3fc30f84d90066)) (q (w 0x193401041c78a3e 0x82e443887f03a3 0x147c07f80c1038d 0x62c36a41c7805e) (w 0x21943a4814b03a6 0x111c28f84d90042 0xbcc0178033000a 0x74e30d80ff038e))) (q (q (w 0x8c411f869b182d 0x27c3178b0106ba 0x74c1d183a90526 0x2b8c28f861f09b2) (w 0xbc0198005088e 0x74e07f81c705e6 0x82a076c2f301d9 0xcc00280ed03a6)) (q (w 0x71c017851f01fe 0x242a017c0ff1626 0x76c2b440338916 0xd7c1aa8b070462) (w 0xdac4548b01012e 0x186c335891f03ce 0xa0e3c0050c8a 0x145c25586d70476)))))) (q (q (q (q (q (w 0xbc21c853d01d2 0x19bc5c3868c83a7 0x1c2c446832912f2 0x13640e9850f0a26) (w 0x74e07f802f0872 0x3020edc50b0781 0x76c105c3c10a26 0x74e07f802f03a6)) (q (w 0x12ac001823b012d 0x10e428b83a501d2 0x25e0e9852b005e 0xa4c45e8021038d) (w 0x18bc34d8005140a 0x16f43bc823b08fa 0x11ac30f84d912f2 0x22a40e9852b0c36))) (q (q (w 0x2c041af85130912 0x71e017809701fe 0x71c04b85130781 0x22f204bc02f01fe) (w 0x12ac4f381910e02 0x11ac26c80e90fae 0xcc43f864d0872 0x235444380ff005e)) (q (w 0x218c44185ad0562 0x1042aa41c7812e 0xd7c1aa87bb032a 0x71c2898b010912) (w 0x136446a88830b5a 0x21fc32688630562 0x221c07f802f0066 0x3fc019820b012e)))) (q (q (q (w 0xeb407f402f805e 0x1462017cc31005e 0x6343db40338a3e 0x4ec55d40418fa6) (w 0x1f143f08829012f 0x10e44e784aa81ff 0x9440b841c78d8e 0x76e1ef894e83a7)) (q (w 0x292105c02d06b5 0x54c00840a5839a 0x612138c1550447 0xe940e342938da6) (w 0x86c21c84950a2a 0x8ec28f8704838f 0x15342cd85848437 0x145420e851b15ea))) (q (q (w 0x120c069823f0dae 0x1c9437d81bd0152 0x19a432389510e7e 0x20542fa898f0ef6) (w 0x110c34288350042 0x1441b821d09b2 0xdac2d680330436 0x20fc324882f1072)) (q (w 0x2a6017883d005e 0x2a41aac2e50969 0x71a054c0330436 0x192c43741c78d0a) (w 0x255c473421b90ca 0xcc0e380a886b7 0x8ec0e983028153 0x2a441982e506aa))))) (q (q (q (q (w 0x15aa019c033005e 0x82a054c33f039a 0x259a0e3c02d0446 0x76a0aac15502a6) (w 0x7bc00841d3832e 0x10cc21e8c3483b7 0xcc28f827e8417 0x88e12888ac8067)) (q (w 0x23544198aab0f9d 0x17d441788390b5a 0x20d441e864d102a 0x1e4213fc02f0a3e) (w 0x9fc17981d3039e 0x20d426c883d0c9a 0x20e41b585ad0a3e 0xcc017882f1066))) (q (q (w 0xca13fc033075a 0xd5628f827f0182 0x65c30484bb1811 0xd521afc64d03a6) (w 0x9fe13f803301da 0xcc060c51f0181 0x7342b98be486ab 0x2d7a0e3c2ed038e)) (q (w 0x1724176c2e71176 0x9442f143a5882e 0x41417e86d70a2e 0x8ec25a410585ce) (w 0x147c17381050606 0x251a082c03304fe 0xc17383c18552 0x147c019827f020a)))) (q (q (q (w 0x4140e38b00820b 0xb9c25a803304fe 0xd54082c03304fe 0x416019810501da) (w 0x45a0e3c45d11e1 0x1c5453487cf05e6 0x70c0ca85370e4a 0x143c889e70f62)) (q (w 0x20d4326802103a6 0x13642d6836b0a3e 0x20e20e1c83d105e 0xcc41981c30182) (w 0x20e4076802f020a 0xcc01788330386 0x12ac234402f820a 0x96457382a30ac6))) (q (q (w 0xbb41d285cd0226 0x82c12b8b1901d2 0x5c409f40c185ce 0x95c019851f0182) (w 0xcc1d68105005e 0x17d4451402f9862 0x227a060c8270067 0x2282076c86d0b5a)) (q (w 0x2972082c86f0b5a 0x14e2089c3bd075e 0x230c3928185076e 0x44c261871f0e2a) (w 0x5c61d688a48227 0x170c2a982fd0095 0x158419585710aca 0x1e8c04788570c7a))))))) (q (q (q (q (q (q (w 0x1f0c290886b0362 0x11ac546404b835e 0x2a32025c04b0387 0x12a105c879091a) (w 0x2272025c20b0316 0xaac149860d07d2 0x15c43bc87a3011e 0x147444284e90276)) (q (w 0x2294290886b10ae 0x12842d94259875a 0xabc2d9427f82c6 0x12c12c827f0c66) (w 0x6a40bb404b82c6 0x12025c04b0fbe 0xaac2f642598456 0x215c4e6849704ff))) (q (q (w 0xc5c18a404b8096 0xc5611d800485db 0xee21aac4e90d39 0x26c06843a58bc2) (w 0x12e1d2804a875f 0x1f3a1dec91308b5 0x20cc41788390252 0xfc42da80b08253)) (q (w 0x111e2a2860a8873 0x5e60c18a0b02f1 0x165a226c08f030d 0x61a234c1f1144a) (w 0x149c3ad447d811a 0x122624a82108907 0x14ea245c0330eb6 0x21ac31e83df0386)))) (q (q (q (w 0x223a24bc0330906 0x1a3c39284970416 0xcc0478193030e 0x3e4241886b0bee) (w 0x9fa105c48b0f86 0x5d41fa8329090e 0x82c3d1823f0ef2 0x1d6c01988570ae2)) (q (w 0xcc5ce88268067 0x154c290849082eb 0x215c0ba848d07d2 0x147c13d41758ae2) (w 0xa7404e417582ea 0x84002823b10ae 0x223c01988270c7a 0x55c5ef403382ea))) (q (q (w 0x1260248186813b 0x34c3724175811a 0x31c37240d38842 0x31c0c1420b885a) (w 0x2c3a063c0f50242 0x299c3d140f585de 0x62c0ca81970f86 0xfa60ca87c284ff)) (q (w 0x6221fac1330311 0xbbc02e442d8d32 0x120e36f87a280bb 0x91a243c0030f85) (w 0x14da245c5db0d86 0x3343e1448d890a 0xcc293800310f2 0xab44514491911e))))) (q (q (q (q (w 0x223c2358b9908ea 0x5c60b888a2892f 0x2864255c64d0c96 0x8be041822e896b) (w 0x12ee39788c3030e 0x27659b809d0fbd 0x1f0c5cc80fb0976 0x272285c1f1111e)) (q (w 0x2ec0f885330c76 0x182a04ec55d0c3e 0x11d445182a7142e 0x148c43c81f108d6) (w 0x14561518afc8a27 0x144c04e84bb01e6 0x148c0f888790a16 0x187c299855d0176))) (q (q (w 0x2d0a04ec52b0c76 0x56c4ed450b83e2 0x142c46389770dd6 0x13b4374415b83e2) (w 0x12ec31089dd09e2 0x1f7c0ad87c301f6 0x148c517861d10f2 0xcc42a8897095a)) (q (w 0xac404e88a50c76 0x2d7a04ec1f10af2 0x12ee0f8815b8492 0xa3416984cb16b5) (w 0x56c112824903c6 0x42285c4bb12be 0x7bc42b825516ae 0x1494626822c8a27)))) (q (q (q (w 0x56449e45178a46 0x144c28b81c90dd6 0x154c4af81ef0a16 0x4b20adc4bb02b6) (w 0x65c3e187df1672 0x223c04e81950322 0x434292851d10d6 0x2ea04ec15b0592)) (q (w 0x2ce2096c09d1762 0x14143ef81390e46 0x4b424b817b0c76 0x14744358879111e) (w 0x4c05d85250a46 0x27604e883b14d6 0xb5a096c2a314b1 0x11a206bc25501ae))) (q (q (w 0x148428e8b67005a 0x168c03d820282b7 0x80e09c84268393 0x2b3212ac5eb1401) (w 0x14fc4da42d79186 0xdac44f44279216 0x125e38b84c488d3 0x18fc04789590899)) (q (w 0x1e74620888c8977 0x144e2b889488a17 0x1bec22b8b5d0789 0x1a54197832d0e1e) (w 0x18f40c384bb0d26 0x214a25dc08f0c7e 0x15244da451791a6 0x15dc2e145199216)))))) (q (q (q (q (q (w 0x14ce48082c48a37 0x5e61b881791065 0xdc62d188d307f1 0xd4e53983530ac9) (w 0x115a29ec1b10609 0x169a2a2c47b01f6 0x26540ad454989d2 0x1c4422d415b8aa2)) (q (w 0x159613689e28abb 0x15de17185df05fd 0x11322d3c1a90171 0x6bc3c487a901f6) (w 0x116a2dac18b0362 0xeee26281890776 0x22ac53680e10229 0x9341478a9b0a3e))) (q (q (w 0x16f6172811681c3 0x1b7a1f7c3ef0b81 0x271c32345c58316 0x2b240c787d48b93) (w 0x1ee22e6c5c50f32 0x17143cc85cd0326 0x176e26f85368b9b 0x177e1b585ad03a5)) (q (w 0x2092094c2cb0251 0x2aa2165c8770bee 0x20743ad85e38556 0x17ae46e857111ba) (w 0x106a2f6c9a90c8d 0x174c21a80df09a6 0x174e128899505a6 0x18d2305ca831271)))) (q (q (q (w 0x232a306c2eb142e 0x183230ec3c50dfa 0x2dd45a1462f8b46 0x12c439463396de) (w 0x19be324864b10f6 0x26e42e8825b168d 0x9442f28677927a 0xec43c868785ce)) (q (w 0x185c1b585c88d17 0x37c20d45c98b5a 0xea267c433099e 0x267c59b468d85c6) (w 0x14740d4815c8d3b 0x22bc3018b9104b6 0x4cc03381830d26 0x30445a1898704d2))) (q (q (w 0xc0c17f82950552 0x19bc43c85eb0b9a 0x15b401d868b10fa 0x5762b8887b0d1a) (w 0x9443c285510ba5 0x1a3401d8879041a 0x574337c3150bd7 0x8ac1e685c282bb)) (q (w 0x1a2c0ae85ab03e2 0xec2f588050cde 0xec2a883528077 0x57433785c30b56) (w 0xee42388790d16 0xb0a0aec6c912e5 0x1bba161c2df0aa2 0x24ca239c46d08e6))))) (q (q (q (q (w 0x2f2a2f5c3e107c6 0x1a8c328833103d2 0x5a20f4c63f0c76 0x47a337c0e50842) (w 0x394337841f016a 0x47e1c8814e816b 0x162a0a7c1cb13a1 0x4ec3ee43918bda)) (q (w 0x1a2e1718c6e8bdb 0x15da346cc39012d 0x16144284577853a 0x1162351c30b061e) (w 0x149c43c43bf877e 0x2412362c1070d87 0x12c451437f86fe 0x4e43ef46c78c92))) (q (q (w 0x1b5607c87568da7 0x183413182310581 0x300c173810316de 0xb2400986430b46) (w 0x40e435809f12be 0xb2442b842712bd 0x4c164895f15a2 0x215c1758bda8583)) (q (w 0x18ec2488102884f 0x1416088850c86 0xb24317895e8207 0x7c408144918026) (w 0x40e4af80130922 0xb04447800307d1 0x67c59c43e98206 0x124404a87c28923)))) (q (q (q (w 0x40c0c583e9084e 0xb2400982c1111e 0x10fc095401392be 0x40e48b86f4812b) (w 0x18ec0ca8b4d13d1 0xb0604f83c88257 0xa164c08d12e1 0xef455343e98a42)) (q (w 0x168c28b43bd820e 0x10fe292886a884f 0x144c00844918026 0xb8c5e981f501b2) (w 0xa3c54d857712ea 0x1bb20fac2a50492 0x364483896503a2 0x2a6c14781f5127e))) (q (q (w 0xa742bb82e30492 0x148c293802e83a3 0x9343b587de83eb 0x268c5ca45178482) (w 0x20fc53f87e28c1b 0x1b5e34c88d68c5f 0x25ca36ec52710e5 0x137c2ef46e5811e)) (q (w 0x219407d86dc8ddf 0x1a6436ec2051416 0x275c14046998c36 0x193431f883d110e) (w 0x21fa140c0050042 0x8fc14088350a16 0x2ec41d6818b0462 0x30ca140c005027e))))))))) (q (q (q (q (q (q (q (q (w 0x24c447e869905b2 0x79c5dd814b1712 0x260c43f897d111a 0xc00288350f7a) (w 0xa0429388d5053a 0x2e82285c1d11772 0xb143d382d9047e 0x1a4402188ff011a)) (q (w 0x81c13e819513d6 0x23e441f87c710fa 0x142c010864d0c96 0xc00285270502) (w 0x74446a829d1772 0x65402181c08a17 0x23e441f87c7013e 0x84326864b0436))) (q (q (w 0x2ee400181d1000a 0x62c05c41c1853a 0xd5402187d90dba 0x21940f38bfb013e) (w 0x1ef443f888d1126 0x74400281c1106a 0x142c14e8bb90006 0x2e65dc81d10502)) (q (w 0x3cc2f88b2f12e1 0xa3c31f81bf0abe 0x98c2f78021051a 0x8c411f89830bca) (w 0xeb407b818b16f2 0x1409f82f11762 0x7445dc800f053a 0x192c16d8b88801f)))) (q (q (q (w 0x2e400780050042 0x70644780f79772 0x260c0e0824d06c5 0x2e605c8bb901ee) (w 0x3cc118818b185d 0x2e84180821b037e 0x9b4010828d051e 0x2ee4002898304c6)) (q (w 0x1a6a07bc525053a 0xaca0e0c18b0dbe 0x6fc5c480f30042 0x97c0f18531051e) (w 0x4fc4e583010462 0x704292829d000a 0x9365dc80030172 0x224c49886150c51))) (q (q (w 0x10c446800f159e 0x219407d8507013e 0x20d43de898310e6 0xa740e880050042) (w 0x2e40e085230a4a 0x8da010cbb90006 0x8405c829d01ee 0xea432688348087)) (q (w 0x234402440f793ae 0x6cc28280f70862 0xeb40078231047e 0x1404f80431762) (w 0x2e40e081d1053a 0x18fc1268bb90006 0xeb410d400f8042 0x8400780438746))))) (q (q (q (q (w 0x26c2007c0b90a4a 0x273425340218542 0x2e9c503843b12f2 0x3f422c40b99776) (w 0x1e0211bc4770437 0x303c164424d8066 0x23435f42818f22 0xa863c487a90faa)) (q (w 0x1684120829d0519 0x23453f869111fe 0x192441e87a50fc2 0x2e240d481b10316) (w 0xa740f183008567 0x24b453f82a08593 0x2292150c2210d6e 0x192443642db8d8e))) (q (q (w 0x1a441e9886a86ab 0x13a443682770c92 0x62c22381af05b2 0x97c136886f0fa6) (w 0x2ec42d389cb1742 0x52c28f8861053a 0x1484417851d10c6 0x15040bd4277801e)) (q (w 0xf4a1d1c00f027e 0x21ac28b80e106aa 0xe8c43782df09d2 0x3104348886911fe) (w 0x169c3e9818f14fe 0x143cb8b2f053a 0x9dc118823b047e 0x147441788630296)))) (q (q (q (w 0x2f0a070c00f0a42 0x364513427785c6 0x92414e82e3051e 0x3840e885211086) (w 0x386290886a81b3 0x95c14782651615 0x926134894683a3 0x18da1d4c3ad0219)) (q (w 0x29ac08682eb0492 0x11343a887a287a7 0x64429b872f1186 0x21e44138475020e) (w 0x18ec2488523013a 0x249c26c83a91146 0x1f7c27d888f10ae 0x257c08683d30a0a))) (q (q (w 0xf4e28e800e8753 0x4341d4863314d5 0x158439b8c2e821b 0x1f0c04f819501f6) (w 0xc43c888f1732 0x190424885230a3a 0x8c4002895f0aa6 0x14da086c3a9021a)) (q (w 0x22bc1f943a988ea 0xa740a7443b8d26 0x53e171810d0f0a 0x111e43b855b08ad) (w 0x53e0a783d311a9 0x12463c886190f41 0x1f72253c51d11a9 0x30b2285c7cf0c32)))))) (q (q (q (q (q (w 0x142c248800305e6 0x6540c881970972 0x3740c584a70b96 0x14c632f887e8a2f) (w 0xb4c033823b03f5 0x19e1738b5f0606 0x14420fdc5170316 0x55c1548785185a)) (q (w 0x16860c5830105a6 0x8742d082e30a2d 0x2cda0fdc51703f6 0x17cc2a245178c96) (w 0x168632585da8a8b 0x8da160c5b10581 0x185c5e542378bee 0x17c630d86728bb7))) (q (q (w 0x18221dec5f70779 0x19343b04609832e 0xd4e4a483528c67 0x602066c1950199) (w 0xc3406941818b5a 0x197e326869c81a7 0x44a339c0331815 0x184c2a441138c7e)) (q (w 0xd7e1ef835e8a93 0x4aa05ac1990169 0x144415041198232 0x6660f8822a8257) (w 0x10e2150c5ad0bb5 0x298401d443987da 0x2984291803a8bb7 0x15ea34cc1fb029e)))) (q (q (q (w 0x229c221821d0a3a 0x2160d780848d3b 0x2bc22b7c7390add 0xd1c29b84f10842) (w 0xd1c0428892868f 0x77414a82990f8e 0x17442ea85fd0c02 0x1a7422b89150802)) (q (w 0x7ec086863b114e 0x14d43478725115e 0x4cc34c86930e1e 0x1f8c2218641020e) (w 0x226c10e80dd02ae 0x10042ce8b3289e3 0x43422f80dc8a6b 0x1a64349870f0a6a))) (q (q (w 0x14d6086821d0266 0x17542e844f189e2 0x111c3e0840107e6 0x18ec14a82a907e7) (w 0x41c221810d0c82 0x18ec1f94447913e 0x227c221810d0c82 0x216042888c87e7)) (q (w 0x1754300859d88ea 0x1a7644f86410c76 0xfcc34e84d30ba1 0x227a1f9c107021a) (w 0x145c042459d8b3a 0x1f0426985d10b3a 0x227c22383f30532 0x13c430887dd0a6a))))) (q (q (q (q (w 0x1a3c457870f0e4a 0x7ec08686990d26 0x37410e81570266 0xafe15f8824810b) (w 0xf941ff801d01a1 0x14455343f380a2 0x2145b1444786fa 0x21606e814f057e)) (q (w 0x21401d85230439 0x18ec4cd4085829e 0xe1c44944d38c82 0x227c30888a6870f) (w 0x10bc064848a89e3 0xa642698121050a 0x1a0c23d864101fa 0x245c3af87130d9e))) (q (q (w 0x14d65af80848917 0x4342e884cf0c6d 0x21416685e5010a 0x21449e810d0a6a) (w 0x1ba436042cd8886 0x225430c8836899f 0x214430c882c8a6b 0x214071810c8b3b)) (q (w 0xd3406484ce81c7 0x180c09082850856 0x38c58182990952 0x14dc29d84d90726) (w 0x1a0c36787250ebe 0x18ec37a8713122e 0x167429a81fb0c82 0x53c16686b301fa)))) (q (q (q (w 0x32454044a988ee 0x48414282370692 0x1a0c36789170246 0xe4c21087670ebe) (w 0x175422986330c02 0x18ec58185d10532 0x12b40fd810d0c82 0x3f42ce853511aa)) (q (w 0x100423b814f0d66 0x12a420088f10693 0x12a61668085021a 0x38c61885010c15) (w 0x2354042810d055e 0xaf436783fe855f 0x2ccc56b87130916 0x1904321863b0692))) (q (q (w 0x1acc042861f03f6 0x12e2267c5f9029e 0x129c2e584cf0552 0xeb45818475052a) (w 0x129e25385cb010a 0x177407182af0895 0x8a157c085021a 0x2140338085094e)) (q (w 0x19e17386768047 0x1742225c4750c65 0x112c2ea84a7898e 0x7ec08686411606) (w 0x235427d85cb09b2 0x131e14a82cd010a 0x43426385dd094d 0x129e166808511aa))))))) (q (q (q (q (q (q (w 0xa24248808d0369 0x196c06881ab0d52 0xd2400f82970972 0x4dc09a83f30fd2) (w 0x2a9c50e8b3308b2 0x230c367891714c2 0x11d429b872f0e4a 0x142c25382af1606)) (q (w 0x136427d85050b96 0x2140fd86410c76 0x167446a80230886 0x53c16686b3020e) (w 0x11342928aee852f 0xd1a157c10711aa 0x2ccc22c860103ba 0x22bc38787250bfa))) (q (q (w 0x142c15786930d1e 0x18ec0d581a30922 0x41c2ce85350c82 0x19442f541dd88ea) (w 0x14dc29d808909da 0x1fa44618725154e 0x4dc09a8713122e 0x18ec4f284570272)) (q (w 0x77209ac1070c82 0x4d420085d10baa 0x6ac0d184910a16 0x43423a84a90972) (w 0x53c359802303f6 0x38c581859d0a6a 0x10ea09ac2cd052e 0x18ec2e882af0baa)))) (q (q (q (w 0x6c424881fb021a 0x172c0d784b90532 0x38c5818023026a 0x53c16686b3052e) (w 0x115c09c848a826f 0x142c09b840113ca 0x6bc0d484b90ab2 0x38c58181350b96)) (q (w 0xb343598107052e 0x7ec0a786410046 0x8e22180850c3e 0x2354293802f16e5) (w 0x8c01d8085021a 0x8c01d8523029e 0x16d43ea4023829e 0x1a82017c51f0352))) (q (q (w 0x1e643c4849b05ae 0x1b92042c0270f0e 0x1eec3cd809301f6 0x29ec017409390e2) (w 0x27b449a402f8316 0xe0413d85510586 0x4ec5628ae10802 0x232c48d80af09d2)) (q (w 0x24b447f89510ee2 0x214047802f0d22 0x62c1e980d90126 0x147c0d881a9035e) (w 0x75c0024085801e 0x3cc0df857701ae 0x2a6c147828d022a 0x9c12b808f053a))))) (q (q (q (q (w 0x364042801304d6 0x6c40d7818b07a6 0x12042c00f0a3e 0x36404285b11772) (w 0x157c4ca82da810b 0x151c2e18ba103c6 0xaca049c085001e 0x30bc0f081bf12ea)) (q (w 0x1e9443d80fb02ea 0x62c06c86490f8a 0x18fc31d81b1035e 0x2ee4002800f0a3e) (w 0xc6461740af810a 0x1f1c43e80fb05b6 0x36411882fd015e 0x3c28f81af0316))) (q (q (w 0x24c0428bb9000a 0x221c562889e810b 0x2222049c8a70fc2 0x1ba2057c8870c92) (w 0xcca06bc4e709ca 0x1a7c57a86f30002 0x1e9c32487a48003 0x161410089c281c7)) (q (w 0x1ccc3a583310b16 0x2ab41ec80b50dd2 0x5a205ac63f0c76 0x194403984f50196) (w 0x1b8c49989090e42 0x1ce44088490fde 0x1cc33784051315 0x1fbc05a836f06d2)))) (q (q (q (w 0x3ec4fc88811092 0xce4419407388f6 0x19fc039813317ee 0x1a4434986890e7e) (w 0x15840c3832d065e 0x221423d80fb146a 0x1eec3eb879b1106 0xf4c29580d910e2)) (q (w 0x6c40d481af0316 0x18f4042861f001e 0x18fc31d890c80e7 0x45405a83e6822b) (w 0xdac509818109ce 0x1a4439f89510d12 0x4ec51186930cfe 0xb9c46440b58c7e))) (q (q (w 0x20e40f286da822b 0x1c402d81e1022a 0x2d7425d83d913f6 0x1fcc44a87a1113a) (w 0x100c196832f016a 0x11ec07d85450ac2 0x18f430f818b01b2 0x4ec349870f0d2a)) (q (w 0x1418a8492816b 0x24cc03881e900b6 0xf74197840713f6 0x2abc26284e709ca) (w 0x1e1c1b58a13155a 0x2d43d587c10f7e 0x1cfc4a886950c76 0x18fc09d8a230d22)))))) (q (q (q (q (q (w 0x202dc18b01b2 0x131427384e507ba 0xdac5098aad155e 0x16c3cc887510ee) (w 0x18ec295813b1446 0xbc34889510c7e 0x6bc0d8808500e6 0x606c800f0316)) (q (w 0x52439084f90525 0xcb41ec89fb0dc6 0x100c2b084bb0846 0x28d423d80fb06d6) (w 0x1f543c487a90fba 0x43e887c90fb6 0x1a4c34a870f0df6 0x62c29580d9005e))) (q (q (w 0x3c0d881a9035e 0x18fc31e80850c3e 0xe8c042400180e6 0x3a000c001005f) (w 0x5ea000c0010a3e 0x3c42d80850a32 0x2ab41ee80d680b7 0x1c609d836b0526)) (q (w 0x193c038805b113d 0x22643f087a5110e 0x36431f800110b2 0x6a40c583d30a56) (w 0x21430f800f0362 0x16e17888d88003 0x1c60078541010a 0x251c14785c70009)))) (q (q (q (w 0x36414e82f10862 0xbc038810d04f6 0x62c000851f0a82 0x1e32000c085001e) (w 0x20c04f808f129a 0x3c06c81b10002 0xbe59785748003 0x1b7c00080d90756)) (q (w 0x436f40718002 0x20f4324883e80e7 0x135c32487e0810b 0xa0205ac0af0282) (w 0xb2411881bf0256 0x16c40388265060a 0x147c06c80010aea 0x2f0c039800f0a22))) (q (q (w 0x45e140d78002 0x62206bc0d705c6 0x24b4323893517ee 0x3cc11086b70cc6) (w 0x9ac1648029037e 0xa8c18282310b06 0x3c28f80d7025a 0x16c4039807107a6)) (q (w 0xa606c80010aea 0x3cc0df86650311 0x16c403882c9051e 0x272c118829d01b2) (w 0x2f0c12f85750002 0x413b8085016a 0x409f83d30052 0x1f0a000c00f0b4e))))) (q (q (q (q (w 0xbea014c7a315ba 0x185441a407197ee 0xbdc5e240739126 0xa3c2b88b9d0042) (w 0x415280d90756 0x2d60d885028043 0x15c401085130991 0xa9432c800f0002)) (q (w 0x151c2e040018002 0x86289816a801f 0x35e09785950f79 0x1b2408985ad0bd9) (w 0x4ec08940d98c86 0x2e144a541158c86 0x4ae458801103e6 0x105c231840d0152))) (q (q (w 0x4b617684610aa2 0x4aa09ac5b1000a 0x297c618841708c6 0x4d42a880a90bce) (w 0x9e2054c5b1000a 0x4cc0a5883905d2 0x1b24321811301b2 0x2d840e040d98b5a)) (q (w 0x294c06c812b8316 0x14054870b00b6 0x147c29185b10b5a 0x17c2054c52703ea) (w 0x20bc200855f180a 0xb641718565132a 0x267c2d040d98476 0xbfc09e8295026b)))) (q (q (q (w 0x15c407680d90782 0x18fc11d85ab0ada 0x137c61480050c8a 0x287c26040d9820a) (w 0x7f404189870266 0x157c1148b9b045a 0x9742e885cf0802 0x1004260413784d2)) (q (w 0x148c06c8862827f 0x30a4002812b10ca 0x16c293851f0152 0x26541e040d983ea) (w 0x1704610858d0f6e 0x411d881b0456 0x235c29c808307aa 0xb7c03786910e4e))) (q (q (w 0x21ba0a0c19109c2 0x218c0a0814f82f6 0xb6453185388283 0x1a44347806f0e4a) (w 0x4ac46b416989be 0x21bc11d816902d7 0x219443183d50bd2 0x5ac43141698106)) (q (w 0x10042ea86e082d7 0x25443b8810b0c4e 0x17042cc816b0d22 0x219443184df0476) (w 0x53e0418169029e 0x9042008b7f0ba1 0x1bc163810b05b2 0x1c9439386670e2a)))))))) (q (q (q (q (q (q (w 0x42e26f814b0e5e 0x11ac5648b1f0279 0x8ac0f0810b0b42 0x5ec095886f0476) (w 0x20bc0a087d3029e 0x218c321863f03ea 0x149c05488650a46 0x1b2a085c0d90a3e)) (q (w 0x42c0f8812b84a2 0x2f440d410b81b2 0x28a431984650532 0x1784131886d027a) (w 0x1edc0ca86450baa 0x21bc26f85510006 0x7d406c810b02f6 0x2a4432852310c6))) (q (q (w 0x164a05ec51f0a4e 0x103412888b1170a 0x2f423085cf08c6 0x42c2a880a91086) (w 0x2942054c0d90a4e 0x1ef4448829901f2 0x1eec0ca8554817b 0x218c0a5882e81b3)) (q (w 0x20844a280bc8217 0x2fdc2998bf8817b 0x2fe419081848283 0x5a609d87cc829f) (w 0x5ae0cb83df0e55 0x1e3a0c0c0d10511 0x206c40f882b0da2 0x7761b5861c83af)))) (q (q (q (w 0x232a0f1c61b0dad 0x53c0a0892d0cda 0x8a404181e10252 0x4a65c4826b045a) (w 0x23ca0a0c7450789 0x4f439641e581f2 0x1ec209ec86310de 0x11343ce41e980de)) (q (w 0xfd40b941fb982a 0xc0400282671856 0x1f6417781a5022e 0x1ef407c809703f6) (w 0x184c465892d10ca 0x159446041739126 0x15244468401106a 0x1f644b481bd0982))) (q (q (w 0x5cc0018ac912fe 0x20844a288cb0e3a 0x149c43280a903ea 0x21fc44986131712) (w 0x16c000851f0a46 0x71c12a417383ea 0xeba0e3c1f50862 0x126452889730292)) (q (w 0x2c7a0fdc0f90daa 0x5cc2f085d108ba 0x7f412e8bba83fb 0x229a0b9c1730bc2) (w 0x7d41d281fd935a 0x8060b9864d0c96 0x8862f085e5114d 0x5cc325864d0402))))) (q (q (q (q (w 0x1e9c0d287e28403 0x81c07c8723086e 0x159422f87c70602 0x21bc235845d092a) (w 0x2c7c15588891056 0x5cc2918527038e 0x9441b141c78402 0x1b540fd883f043a)) (q (w 0x217444481950532 0x81e0d58be883f7 0x2b244bf835f0f4e 0x29d40fd87c70006) (w 0x26b4444882b10de 0x148c29381c703fa 0x5cc05481f50a3e 0xd7c3d341c78402))) (q (q (w 0x222456481ab12fe 0x2ecc0d2897e83eb 0x90c14c84530c66 0xc040c581f50f8e) (w 0x884415886f14ea 0x178413485e504da 0x148c29381c70baa 0x71e0b980a90a3e)) (q (w 0x22bc309854f0f75 0x75c39287290cd2 0x4220ebc61f024a 0x2092084c26904da) (w 0x177c0e985990e76 0x1dc426f878f0c4e 0x1c9c32087010bea 0x187c084812503ae)))) (q (q (q (w 0xc040c585e10baa 0x4f20e9c26904da 0x178430f81d3123e 0x9a413683010316) (w 0x75e4a3800283a7 0x147c291852703a6 0x71c10081730152 0x1a920e9c26904da)) (q (w 0x4943d2872f1186 0x75c3e2810903eb 0x62c0e9882910da 0x1784134826d0602) (w 0x5cc28f85230a4e 0x4260e3861f0402 0x1f140ca81f510d9 0x1744200868c83a7))) (q (q (w 0xbfc0d2825d0fc2 0x17ec41e41d78606 0xb6417182ef02f2 0x3e40e9823f03ae) (w 0x221c41487c5032a 0x25fc06c41d38c3e 0x36617182ef04d6 0x22f408c822304d5)) (q (w 0x73c4bf4119832a 0x121439680d90232 0x17d430f819501f2 0x17442008ae081b3) (w 0xbfc0d2825d0f52 0x7a208cc23f161e 0x1c7408c82d905c6 0x1eec30988cb0ef6)))))) (q (q (q (q (w 0x3660e985f501b2 0xb64171806f1029 0x19b408b80048233 0x1be30f806f040a) (w 0xb4c2e88133027d 0x464037881504a2 0x1c9439388c30e2a 0x121439685a10e5e)) (q (w 0x1ebc26f8613032a 0x1be0e980d9103e 0x235c2a884d51029 0x1e3c377808f104a) (w 0x36630986690bea 0x207c3dd86a50f35 0x1cbc39288c301b2 0x187c037869b024a))) (q (q (w 0x65409e406f83a6 0x187c03787b7123e 0x8040e381090772 0x148c28f80a902e6) (w 0x314419406f8a4e 0x21243f7824104a2 0x2043cd40d99102 0x1f5c43180710c12)) (q (w 0x1c4171804480e3 0x1f5c06c85d1082e 0x25fc15481730a4e 0x147c30f85231592) (w 0x9441718b7a808b 0xec44338af480e3 0x1304023841f019e 0x5e40a7817f071a)))) (q (q (w 0xd2c465871d125a 0x11439686130e56 0x5cc05485270886 0x2b24038861f12fe) (w 0x4a2022c5230a3e 0x8ec2e189950abe 0x1c9429c83d50782 0x4b43358ac50e2a)) (q (w 0x11448f870111d2 0x8040b980a90a4e 0x24bc0e3861f12fe 0xc56480710552) (w 0x148c084851f00de 0x8b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,15033811097),(2,1425454),(5,828762948562706567),(7,129757473013921),(9,16242131067),(13,139103993200816),(16,138555176714416),(17,15704932475),(18,62871522110311706454532236),(19,1135026962529476624),(20,10552627564844235284506),(22,846779546028187787),(23,113260436258831),(25,1982583),(28,16711811217),(29,14362787926),(31,83572548182049),(32,927827295346475041),(33,123159127793742),(34,133605092671520),(36,33247231138525652799635470),(37,16711950465),(39,16711811181),(41,8707795544681603104920),(42,981886983549706264),(43,1067482318531788994),(45,16980533468),(46,8117486214727653818512),(47,8966176083396844109958),(48,7158129430352400441490),(49,37782510941183409924726801),(51,9335151513211137122482),(54,1253521),(55,133605092671640),(56,1099011914372440220),(57,1135030263882932320),(60,1053959967998656591),(61,139103993143472),(63,1117010369157455950),(66,1135043458022514746),(73,856730678662757894598180143183),(74,74054676404190571306074248),(75,1288079524898250777),(76,16980385945),(78,133053189316731),(80,511805950012342415712345062848172661473346),(81,842269899086766219),(82,96768768483463),(87,1135043460169998426),(88,8707921672962785788108),(90,15101001873),(91,36874451373270504478785550),(92,9187442425692591358104),(93,138554706968699),(94,5030592233854947294693938174885938),(95,981886985562972214),(96,136355683680375),(97,1433760),(98,309515236545801054768156917789),(99,86448526675474819022266387),(102,38689980154718820477100057),(104,2435231454547406831622),(105,2028471242300489109506482273075206),(107,123155772538913),(110,138554170097787),(112,16242188366),(113,1135043455203942416),(116,1008927827197239452),(118,1117021364273741935),(119,119309226336310),(122,10738704529),(123,74962034901242087692312619),(127,86447346507247450219020379),(129,15237447501882203758617),(130,1135035762783256687),(133,981897980947316763),(134,16242262139),(135,12550611089),(136,38689205305894383684870173),(137,302090920856209824533436432410),(138,33551270577037458050121757),(139,103365838348433),(143,4575283463873991344162),(147,316949526648469126552444125201),(149,16308986026),(151,85772108308513),(152,927841582420713487),(154,21270183533376267081364230986264936480),(155,40380047032750051750518838772074504224),(160,13392831637457912545294),(166,139104530219186),(168,27203930368164196423786506),(170,7600900817820719300686),(173,1094503917168320687),(174,38884340952072371659930146627341434894),(175,139103993200745),(176,3383607),(180,819740900195745819),(181,316949526648482647250957885457),(184,16241361016),(186,33247231138525652799635473),(187,16711418013),(188,10552519497145680920598),(189,16980467932),(190,58491143595836943402431902241421746208),(192,51509978324424337611500157510006947846),(204,1058448728581857422),(205,58491143595836943550005854831098126368),(218,1324083581899038726),(222,12765628834750780792858),(224,15033630753),(225,2039897),(226,1468216364308684806),(228,9335110970917543968944),(231,12617752721),(232,1094477526070411414),(236,9298275991627162722397),(237,7158178969948368552070),(238,2596450522304369891315293583171598),(241,38689980154715519794282510),(242,309514329630138465306879983641),(245,3394610782212584636438),(246,10994736874783114616842),(252,12550865072),(257,26296313544650701335167005),(258,10551947481162623344672),(259,11745304721),(260,133056612122735),(261,16617236399593237087901235419493253126),(263,247607957310063223079140941863),(264,16711876761),(265,51513710520542272821022295220805615630),(266,9298122867041077305433),(267,1117021365079072888),(269,103367511405016790554042393),(270,138554170359931),(279,100617059385359),(283,12618009843414642122777),(290,2007200),(291,168229171781650),(292,16443211951),(293,777502516148493539412450148399),(294,599201669141852719513258737686),(298,139104932823256),(300,96768432914478),(301,1099011912359174291),(304,12617932976),(309,138553096355963),(311,1089984369185792081),(312,873801142584434822),(314,123155772473377),(316,133603280773274),(318,9298212957725321977899),(319,16241139745),(321,9298276025712023183453),(325,826977194986585728208567721998),(328,316949526759199147637865119800),(336,13355924648408021327914),(342,139104932790425),(347,9298086840441269624910),(348,34712983403689647988020765521403049105552361193538),(351,1135035761172635702),(352,1504245711217672239),(357,1053959972763656298),(365,138554707288193),(366,219910648012884),(368,990470509479418734849806630983),(374,16376553667),(387,12617908281),(394,1450030),(397,139103993200785),(398,14794739153262386675778),(399,136904298799280),(400,981886983817609243),(413,127557778923686),(414,124258706907271),(416,963883583378350214),(417,12550750362),(425,1044959372726902990),(426,1117005965943611470),(428,15168250022),(429,1508759205174255630),(430,15839338672),(432,1022577162429878804993747976214),(440,1139539912368390332),(441,76169927396920719559073873),(442,12175328519691929477130),(444,129207314784426),(445,133606502392010),(446,1825580289944514897476308764278790),(447,1058470171138973835),(449,1288082823701569558),(450,981897982156300426),(451,1135035763991208032),(452,16711811247),(453,113811266068615),(456,316949526648482652748918636586),(459,33247194222517308220424206),(460,16309379155),(462,981899631557959818),(464,129207784546474),(468,106390195037559124419862560),(470,2072825),(476,2040052),(477,471007626116469878267509846384612095508502),(478,3210102802481504583694),(479,846786654278452288556441452559),(480,12617900185),(485,8634085150470546735193),(488,1017927327051800742),(493,1135024766056366199),(498,1396163716999208998),(500,13892960409),(503,129756265054353),(508,9335115465721481019580),(511,1396163716999209010),(516,114852675792881974466011165),(517,1522266157712302098),(520,8117553797862142460051),(522,133605831172311),(524,38690090808156164995727385),(525,981902380739747986),(531,139103993094250),(532,1540295949585768470),(534,38690127764707349635448846),(536,16980345011),(538,133605831123122),(539,4722803382067185033238),(540,8671019177616581804241),(543,16242139214),(547,3189129079498663883898924197570814065795809286),(549,299617157098822182934086615072),(550,1288072926284922897),(551,38689205310393581574504470),(552,1117015867520983130),(554,2474746153001084556514479980462106),(560,134156727967954),(563,3247018808627060539418),(564,9150638968849547518027),(569,123314123386405015691821122),(574,1288055334098878481),(576,100949364658410351719751694),(577,16241655824),(579,133055940771864),(580,16711868569),(581,6957173540361199186782824117305369),(582,106390195037559124419411993),(584,1053944577050763280),(587,10588980587497104424986),(588,38690127764707350038134806),(591,106390195055573522123587613),(594,1058449279075868826),(597,16241401953),(599,133606435037354),(602,73143591151396114544148502),(604,1053944577587634200),(607,1288072927291637782),(614,9150548933144977547322),(616,1135035764192968871),(617,113643565487816607464349721),(625,8966135553199758000274),(629,981868291314892833),(632,1135043461243691128),(635,129207784661197),(638,1139544312226996437),(639,995415927595483293),(643,10551929466763308433433),(646,1013431425616593053),(648,85772108693537),(650,100617059246230),(651,12987070831177165439005),(653,136903157948592),(664,1053965472737747040),(665,10588980570453130428442),(666,128655343706213),(670,123707407597713),(674,1540297598853333017),(676,601677549331139985397229510685),(679,13872496542762679066649),(681,16242262243),(683,13872528070710259392600),(685,8634040080387332194393),(686,15827837887833084313622),(688,35666558697440186170810382),(690,16309174461),(691,8265105217604838694970),(695,222108395831336),(698,1310766),(701,9298167937122211668057),(703,1286289),(704,1288108114348269600),(705,12550668441),(718,128655343706179),(719,1639370194860736556),(720,12987070831177367224352),(725,138554170474672),(729,133051377188897),(734,102816082534545),(738,1187873),(740,38689980145717118780432426),(741,1053965470590263392),(742,14362001441),(745,133605831131323),(747,1139547061072363626),(748,204517216788564),(749,10552501480541370187802),(751,38689574267799654932013073),(753,16712098024),(770,9335174018565091754189),(771,2474746153303426691882579531448342),(772,4722803382616336842769),(774,12349530287),(775,1053955574717079606),(784,316948316947796188837672386582),(786,767587508603584607946885488678),(788,38690127764690308614586390),(791,86447494099214436525146126),(792,138554170278089),(803,1909596618937516142),(808,14351864145614343323654),(809,16711360601),(810,9003105606939157643476),(811,9335110971468910543052),(812,16711614643),(813,14942159955973048975366),(814,15089733908562725388294),(815,2535600817613114903316370364301341),(816,3449143),(820,1860057023036440686),(821,1117021362663121002),(824,3350797),(825,599230684468382176375038771232),(826,702640712008826895),(829,1134986279256711183),(831,3449113),(832,3514649),(833,3547417),(834,9298212979172309483677),(835,139104530120891),(836,3416349),(837,15101026457),(839,3383583),(843,316949526648482637352332951578),(845,123155504037921),(847,14499591248083033849922),(848,1945625415956480110),(849,13356496618756112220227),(850,10551974502760118951953),(851,559608744307974275205311963158),(853,3350827),(854,3187015),(855,129205167055002),(857,1053944579600900150),(858,129205167054875),(860,3547439),(861,130305953980587),(862,3186995),(865,16242040918),(866,133054798946327),(868,1053962173397459034),(871,3547447),(873,133051376427035),(883,931039717589282766653393403976),(884,14942313105852063088706),(885,133050705985670),(886,1116972981198831736),(888,1053922586415644778),(890,12618009843415447429145),(891,3383631),(892,139104932823228),(893,3481935),(894,3514703),(897,3187027),(899,657604719695413264),(900,102816619372694),(901,1053965471932342368),(903,3449175),(904,3514711),(910,3514715),(913,4722803380417313587217),(917,316949526648482647250957893664),(918,37783285790007848596078624),(920,4353868498392762761241),(926,16980050096),(927,3416427),(928,134156727894201),(929,35665377961686688497614870),(935,114856992344515369245573180),(936,13490315409),(937,21270122678717397559341061375638716486),(938,12550791321),(939,38689980154715519794282518),(942,60150041535618542340655862436522688546),(945,36875632109028400601186326),(952,3416445),(955,316949526759199150936802656312),(957,1873567821918552174),(958,1891582220428034158),(961,128654538793115),(962,1053945679448522926),(1024,35665377961693285567373326),(1027,1058448728716075162),(1029,136905506881737),(1030,133606435012778),(1032,96218408689806),(1111,3449209),(1112,133606435258566),(1116,38690127728666462082613303),(1118,316949526648482647250957959200),(1119,316949526648482647250689458208),(1121,3547423),(1122,11745337489),(1125,1927611017446998126),(1130,128657491705979),(1133,136351656632407),(1134,136353804632183),(1139,1288082823433101326),(1142,16712040624),(1146,3514721),(1147,10589007612394074669088),(1148,128651182932074),(1150,316949526648482626907777875994),(1151,3416379),(1159,2810167),(1161,2810143),(1162,35666558697440186170818582),(1163,3383639),(1164,3088727),(1165,1135043459901522039),(1166,2547999),(1169,819735405792378934),(1171,1139532216458084546),(1174,3514655),(1176,1117015867252465760),(1177,14315123807345938333762),(1179,1013429225385042039),(1181,981902378725490711),(1182,139100771729562),(1184,67706745750898610778406958),(1185,1062978718233223343),(1186,1117015865104982112),(1187,12617973935),(1192,3416411),(1193,8670987648019868237962),(1195,2744607),(1198,1117015865105063990),(1200,12349341853),(1201,127556637876399),(1204,1008926173768187931),(1205,932341891634380939),(1206,932347939015483531),(1209,38690127764707350038102030),(1211,842274297670213779),(1213,16443211936),(1215,1135030266030686301),(1219,12550873242),(1224,139102986404000),(1225,12550865056),(1226,16309305533),(1230,129207784038539),(1233,1466543),(1236,3481963),(1237,837769594638655542),(1239,837769592356388891),(1243,15089733922307694616582),(1244,139104597278907),(1246,15168299209),(1248,1121520016837673154),(1252,684627416971264024),(1253,1441952),(1254,123709286916290),(1263,1139544861244612796),(1264,819750799357165583),(1270,1094498968359362743),(1271,3394610777814538125334),(1273,316949526648482644502111731738),(1275,2028466290842674116885172300431366),(1277,2028466291749516060052333485178886),(1278,14027399334),(1279,35665377961693285567348750),(1283,16711811248),(1284,2596440612436383308479007469862934),(1285,1288079525166710806),(1286,103366442328217),(1287,103366442352785),(1288,1139544860908806301),(1290,12212194982943049449538),(1291,16443203754),(1292,38689205292379183065022486),(1293,127558516916398),(1294,1288061931168702486),(1302,102815746990234),(1304,10588962553855329320982),(1305,8264983604474263158880),(1306,4464503924086947323918),(1309,139104597278925),(1311,1139540462862295197),(1312,8633913992245169733770),(1314,139100570230937),(1315,8966176093292985958600),(1318,11812470937),(1320,316949526648482624708486250518),(1321,9298212975316300472413),(1325,33248411874279150472871950),(1327,16309379282),(1328,1288077325875019802),(1330,37481017396572899777249346),(1336,8670987639222433071242),(1339,129207784562893),(1340,1017922379652120710),(1342,102816283861146),(1343,1288061931168702478),(1345,1121515617918664857),(1347,136901010129049),(1348,316949526648482626907777941530),(1350,2040024),(1351,7158183480145401471146),(1352,851278747542053002),(1353,16711876809),(1356,1288072926284955665),(1359,3652752582862803386374),(1361,16617195862012337906097615151594356742),(1362,10551947485560401297437),(1363,1288077325875019790),(1365,2596450522304369891318592856252445),(1370,16980525176),(1371,136904768684185),(1372,1012721393541574235948188811274),(1373,1288059731944095769),(1378,12765709907790410670109),(1380,1286297),(1384,139103993299131),(1386,38689980096166527024807961),(1387,2596440616365392222227649249099801),(1389,2028466290842674116885172300505094),(1390,1288077323928805393),(1391,139104597278905),(1396,102816619405466),(1397,1062978719844114637),(1398,559608744307974275205379317782),(1404,4427745545031283966018),(1406,101167352111254),(1407,1950108670390173718),(1409,1117021362931589240),(1410,15168250054),(1416,139098959618193),(1418,133606435135689),(1419,15570952337),(1421,15839338695),(1425,15167774855),(1426,10551947485560669921312),(1429,13960085609),(1431,113259361722383),(1432,316949526648482637352332951574),(1433,1540279456911474743),(1434,927843788289327131),(1437,133605830893746),(1438,1017931177355690118),(1439,133606434980006),(1440,133606435258534),(1441,12550873258),(1447,1044958822836748464),(1448,12617900192),(1450,100949364703452945466384398),(1451,124256626532487),(1454,2028466291749516073564784185065478),(1455,139100771729578),(1458,102815075901594),(1460,1058470170803527855),(1462,1053944579198673062),(1472,65894353330339971014918343),(1474,1067482319941173442),(1476,138555109933185),(1478,9150548930945954291766),(1480,1117015867252736089),(1481,96218677125262),(1484,1089994265327247447),(1485,96768768655499),(1489,136901748301977),(1490,134705946517679),(1493,1135030261869674529),(1497,9298086833846011830353),(1498,7600761199081552486428),(1501,16712106168),(1504,1094504467595215022),(1510,12550865071),(1515,1089990967061094493),(1517,8670843516337842946223),(1520,103365905457297),(1524,11745362065),(1527,136904365752494),(1531,119857236893723),(1534,11585037196439035658266),(1539,117657945169943),(1544,117659959230487),(1545,6774904225824438300009259652792334),(1552,1288061932712206361),(1556,128656685785135),(1558,103365838373009),(1559,2914801762269296590870),(1560,1990851),(1566,1288055334098911249),(1570,12617932960),(1571,123315045737123898500644930),(1574,1017931177355690127),(1580,8671019169918859362480),(1583,138555177124016),(1586,139104530170013),(1588,124808529838247),(1591,15101034649),(1592,139102986404016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1140c58be904e9 0x147c03780031592 0x94401140458002 0x1be00988d5008f) (w 0x2c2040c22718d1 0x2a62a58591073e 0x33e144890f08b5 0x1cf206ccbd71149)) (q (w 0x6d2084c2390556 0xffc14486a903aa 0x50c19786cf0cb6 0x28243978147057a) (w 0x190431d853b096a 0x4663fa8855020e 0x20aa092c3ad0175 0x2a0c55b41299356))) (q (q (w 0x4f6000803a825b 0x4fe3e386150f61 0x49458a880b0249 0x15c4523414381ba) (w 0x9ac06e85250286 0x4961d68125008a 0x50e3c886150f4d 0x49441e861b110d)) (q (w 0x5ce1788c2c829f 0x4ec0a589870f9d 0x2fdc19041b58266 0x27c0b987ac838f) (w 0x6242a285110082 0x1c64461870f0306 0xec26c84c10e3e 0x150404c80011822)))) (q (q (q (w 0x106290851f0a1e 0xcbc261832d16b9 0x11ec348846712a2 0x1fd441387c314c2) (w 0x1042d9886b112e 0x264000803b09b2 0x4c290851f0a1e 0x6d415588a30a3a)) (q (w 0x143c2a082f10602 0x20f40c681ea82e7 0x2b5a0e9c7e10f8a 0x1543e784cd031a) (w 0x10431d86430c36 0x1744033840103a6 0xec26c81b502e6 0x147428780991822))) (q (q (w 0xaac46e826904ba 0x147c2a082f10602 0x244c2a240418002 0x1744033840102f2) (w 0x63444280010076 0x1043eb88870f76 0xc04155825d04d2 0x2640008c1105e2)) (q (w 0x147c28e850f0a82 0x20c04f82588083 0x206c54c878e80ab 0x12644658107125a) (w 0x6d6020805a82e7 0xdac44241d381c2 0x62434a86fb0582 0xcac5208005013e))))) (q (q (q (q (w 0x313459e856b000e 0x304428e81c70a42 0x2640e9851f0002 0x6d444e81b50aa6) (w 0x2ad20e9c04102f6 0x1f0c2d987430532 0x6d4019851d038e 0x26428f80011822)) (q (w 0x6d441381d3037e 0x6a44c840998002 0x26604c804105e6 0x1e120dac9af103d) (w 0x10421841d38492 0x10431b809903a6 0x104568809905ce 0x1ab433c40418132))) (q (q (w 0x109401e80e7038a 0x35433f81210246 0x11ec0c38a350d26 0x6433f8122807b) (w 0x20040c3803d0d26 0xa6423d85f701f2 0x3561348ade807b 0x298409e80451145)) (q (w 0x20f409c80011052 0xaac4c941c58fc2 0x11e023810c83a7 0x75647683a7140d) (w 0x82a0ebc475117d 0x2ae423941e9869e 0x168c575865683eb 0x148c022801283f7)))) (q (q (q (w 0x2a2410788fc83fb 0xf7c0cf88be8403 0x88625a888e841f 0x742111c71108ad) (w 0x27b427180df01b6 0x184c3e340db84ae 0x192c47c41d18f76 0xcac11b42278c9a)) (q (w 0x1f6402587e08487 0xea124c64b0c92 0x9cc01985f7008a 0x96607c8a0a84af) (w 0x1fca133c23b0b55 0x6de0db81bb0542 0x28cc37885df0e0d 0x8b429381cd02aa))) (q (q (w 0x6140c180831822 0xa1a0aac1530266 0x7344e4892301f2 0x123437641bb837e) (w 0x9de0a98a331392 0x9dc055817d0e15 0x1c9446581bb045a 0x1a4c347892d0cc2)) (q (w 0x2ae0a98b8902aa 0xa5405581370181 0xe2c38584988157 0x20843de894101f2) (w 0x54c05584df128a 0x29f4168802d0266 0x268c5c4820d0c26 0xb944a380010eaa)))))) (q (q (q (q (q (w 0x4d2016c61f0b56 0x228c3e180ab890a 0x1d5401681b2826b 0x187c2d585710316) (w 0x250412d888e805b 0x6fc3a14137841a 0x4dc07c822902a7 0x4d441087bd12d2)) (q (w 0x9a405280710182 0x15b400082ab1712 0xb40d585bd0316 0x16ac4e582f9052a) (w 0xb65e6861f095a 0x20843de84191121 0xcc2558aaa80e3 0x3062d688850026))) (q (q (w 0x83a09ac001104d 0x149444241379732 0x1e8c0d287df012e 0x27c046892d10d6) (w 0xcc14288010d9a 0x62c000882701f2 0xa6432c88a282ab 0x203c120830102aa)) (q (w 0x412e825f104e 0x5f623a851682ab 0x5543e18c6f0005 0xa64518415584be) (w 0xa0ddc0f91576 0x1a2c001425b8a3a 0x9ee56487de84ef 0x10b2140c10710f1)))) (q (q (q (w 0x104099801305b6 0x16cc4478a7d02ae 0x209c01980f9032a 0x26e2146c7c30002) (w 0x136406c82e712f6 0x1f7c1728be08527 0x22140008827012e 0x4c01986a11186)) (q (w 0x73e17281ce812f 0x2ac18181b1111d 0x229445182e30532 0x16bc44e85a30ae2) (w 0x15b40e785b3012e 0xcc58b823f07de 0x22143e18001104e 0x25c29081b2812f))) (q (q (w 0x1b0a055c80f04ee 0x22942d081cf9732 0x1c9453e816f15a2 0x239c2d7868f113a) (w 0x223c04680f912e6 0xcc0c580ab0352 0x4c3e18001104e 0x9dc04b87a3110a)) (q (w 0x30f2055c80f02aa 0x1cbc53e88c30266 0xaac45184850a6e 0x1e8c3e182e50602) (w 0x203c0aa8277012e 0x10da14bc88f0156 0x441380f9039e 0x1f7c44788850f86))))) (q (q (q (q (w 0x28420e7c277052e 0xa4c45282e512f6 0x223c0e784d909be 0x223c01f80ab110a) (w 0x9dc40780970a42 0x16c404f828c807f 0x16c407c8b30812f 0xfc43580970157)) (q (w 0x209c40780330026 0x9dc3e181550002 0x21e40fe80aa807f 0x441380331732) (w 0x141a055c0970f86 0x7f439788791186 0x16c401988bd0a6e 0x24f45688782839f))) (q (q (w 0x136427988a516be 0x1f0c44780ab039e 0x203c0aa8277012e 0x2ae28e803e812f) (w 0x10fa0e7c15714f9 0x73c3ef80ab012e 0xb6a01fc155007e 0xfc255888f0082)) (q (w 0x223c04c82da807f 0x38204bc03f0956 0x147c43c40998b62 0x10b40aac1070157) (w 0xcc0a5808d0132 0x22140098001104e 0x80414340998f46 0xc0c18282d9052a)))) (q (q (q (w 0x25c04c883a8403 0x80204cc80f007e 0x80611f86a10d9e 0x5560008155104d) (w 0x209c44b88550401 0x16c40aa81b10002 0x4c41d814b0066 0x203c04c80e1110a)) (q (w 0x1f7a04cc097007e 0x21e45cc81110afe 0x441380030a4e 0x21ac04c888f012e) (w 0xf40b840e1910a 0x2e6439880630222 0xc29387c310f2 0x52c4358001104e))) (q (q (w 0x3843d18197011a 0x20ec4428099111e 0x203c0198097007e 0x18e17883f8807b) (w 0x121a070c39515f1 0x4413809f11ce 0x232c4968099111e 0x25c407803d0b62)) (q (w 0x9ba01ec0130066 0x121429d83d50636 0x2ec09287251146 0x239c4b9868f021a) (w 0x209c01980f9032a 0x12ac2d883ab0002 0xfc2958487013e 0x1474447403f901e))))))) (q (q (q (q (q (q (w 0x10fc01e803f012f 0x6944c8403d807a 0x223a01fc50505e6 0x41c1cb40998a42) (w 0x5415a80d082ab 0x60c091828500a2 0x215407c829911ce 0x20ea0b8c4850066)) (q (w 0xad41424201894a 0x1a8436780f90932 0x1e8c0418b9284ef 0xb611d802c851b) (w 0x25ac3d1844d10d5 0x28e01e81ef0146 0x1e8c043808b153d 0x1fd41ea83fd16aa))) (q (q (w 0xb6c447408790aa 0x148c43c408b8956 0x6b424f888e83df 0x21ac1db808f0f46) (w 0x29fc61086c50f86 0x1b6449688f5143a 0x72c47e82c5104e 0xcc115822d03c2)) (q (w 0x4e416f818b007a 0x1f7c45280bb0116 0x6b601e823b1076 0x1d32149c23b0079) (w 0x15f40f6859f0d56 0x18b40ff804d00ea 0x13cc04c407582da 0x83405387a300ea)))) (q (q (q (w 0x23fc16287710d12 0x232c16f81390d22 0xcc0458a7f125a 0x22943ef8083007a) (w 0x13cc04b40998316 0x25e3ef88a501b2 0x1dc2cf86710e99 0x1d40ff804d0736)) (q (w 0x16b404b816d0c5a 0x1a24106809910d6 0x1a4447f82c50ee2 0x232c45282df0272) (w 0x62c0418a7f125a 0xf4019808b0fbe 0x13641d80bb035a 0x14da03ac47b0435))) (q (q (w 0x223c2a784850c46 0xc0c45187c30352 0x251c41382ab0552 0xb6416f87df0002) (w 0x23fc4578725058a 0xf434886930d1e 0x1de30f808b0c2a 0x44138a610155)) (q (w 0x185416286d9125a 0x2660d4804c812f 0x26404b82d916a1 0x25e30f82b1007a) (w 0x1340d28a990f45 0x1b6449682931396 0x187c30a82b1058a 0x7bc442404d90d6))))) (q (q (q (q (w 0x1f0c0f2872308ee 0x187c04583030346 0x1e8c000882710d6 0x8ec01e811704de) (w 0x13416c82df0fbe 0x13604b888f007a 0x1dc053c6c50305 0xa4c0008827009a)) (q (w 0x24b40538208809b 0x18a03bc001104e 0x1dc2d1801b00f6 0xb1436c829310ae) (w 0x209a031c04d114a 0x8240e58077814e 0x29e01e801b16da 0x1b0a055c07b06e1))) (q (q (w 0x14ec1d688a308ea 0x2ac10483ed111e 0x198431240d987aa 0x6fc34982a90a4e) (w 0x6c5b680a70412 0xa5400088270066 0x1da053c03d128e 0x1de05582090002)) (q (w 0x1dc347872501b1 0x18c11d82d9014e 0x13445282b1007a 0xaa413b87c280c7) (w 0x44a38827052a 0xcc03188fd05b2 0x54c5b64063807a 0xa5415487c301f2)))) (q (q (q (w 0xcc42b89470392 0x12ac447803d0476 0xac41788001104e 0x18e031804d114a) (w 0x215c03d892702f5 0x8ec03bc013021a 0x134452803d00c6 0x18e153828e809b)) (q (w 0x2740fe8281104d 0x2cc241407b807a 0x41c09a40a78316 0xa40c7827a81b3) (w 0x4041dd40298f46 0x29c0144101880e 0x232c496851f10f2 0x104045851d0026))) (q (q (w 0x2d9441d40298066 0x4cc09d814b0fbe 0x1474442818b0052 0x23c55388268053) (w 0x170411e87a315d2 0x17241508599010e 0xf40f081f1113a 0x147c43c852110d6)) (q (w 0x24b432389a90df6 0x10404580131196 0x51409980290066 0x52c41d813b0fbe) (w 0x20ec516851d110a 0x4cc09d814b0fbe 0x4d2043c51d110a 0x24b4014808714c2)))))) (q (q (q (q (q (w 0x22c00988791196 0xcc020851d0a3e 0x136026883a8053 0x137c2cc8a3f1149) (w 0x6f42e487df09b2 0x148c43588850182 0x21e25580330a4e 0x41c3e18709104d)) (q (w 0x3cc043887901f6 0x22743bd849912a2 0x78402681f1021a 0x223c255803d0066) (w 0x36424c40878052 0x12ac019810d0117 0x209a053c029111e 0x24b40838185045e))) (q (q (w 0xf401988cb0932 0x21c014888f0956 0x10c45dd819a8183 0x2e9411e81570996) (w 0xb8c5ed82d505a2 0x1494255803d10ae 0x60c34787251686 0x29c060801300f6)) (q (w 0x29e0438029111e 0x614060ca990519 0x21ac465892d026b 0x29c43c852703fa) (w 0x223c255803d0066 0x78a053c0870052 0x232c442892d0182 0x149c0fe852310d6)))) (q (q (q (w 0x223c255803d0066 0x29c41d80870052 0x4d609a803c8183 0x232c05d829300ed) (w 0x12ac0198135125a 0x1494009808a80ef 0x30443c807710d6 0x12ac0198087014e)) (q (w 0x293203bc029111e 0x20ea043c7a30342 0x9fc03b8139021e 0x21c3ef8029111e) (w 0x6fc0c040878f46 0x20c0288089045a 0x198401e885512e6 0x5aa045c0330efa))) (q (q (w 0x21ac44284810966 0x41c43c85270a46 0x9fc03b808b02fe 0x223c25586470df6) (w 0x28a045c0330052 0x1c24005801101e6 0x22c413829f12ee 0x9fc01e88570562)) (q (w 0x12ac465892d010e 0x2e0198029111e 0x23c226828b0a75 0x148c435826f10f2) (w 0x20ec0a588850a4a 0x1c9437d892d0016 0xcc33486471196 0x223c13f80770956))))) (q (q (q (q (w 0x2e04380b30052 0xe3c1ba846d1429 0xf1429c853b00b2 0x1a5434786fb0e4a) (w 0x9bc310808f089a 0x12b4292887910d6 0x4c0fe807b0af2 0x21c059800b021a)) (q (w 0x12ac019889710aa 0xa4447827f00ee 0x22432e400b8526 0x5140a484731572) (w 0x1494293888510f2 0x1fd43d1826f07c2 0x9fc03b889710aa 0x1cac45e8029111e))) (q (q (w 0x12ac465892d04fe 0x1660198029111e 0x42441381711145 0x19fc330892d0002) (w 0xf4019877d1196 0xa4447827f0956 0x80203dc00b0f86 0x4cc01e810d0576)) (q (w 0x136406a408785b2 0xa4c03d805905fe 0x9fc03b808705b2 0x21e203dc029111e) (w 0x1494291886b026e 0x1e8c02c84df110a 0xa444784ab0066 0x45c3ef40898f86)))) (q (q (q (w 0x22416c803d02ce 0x223c13f8077010e 0xf5c15c40898052 0xd2c43c852710d6) (w 0x22f433983d51732 0x1ec45280890e56 0x215404386690ede 0x1dc2558033112e)) (q (w 0x2c014888f04fe 0x11fc070407b8526 0x19cc315862d0696 0x1f0c42a872b117a) (w 0x223c25586690ede 0xed412640878066 0x2e6407d88bf12e6 0x1494291886b10f2))) (q (q (w 0xcc04384df110a 0xa4447827f0956 0x97c5ed40878f86 0x21c08680bb100e) (w 0x4cc01e8857114a 0xa4447827f00ee 0x1ee03d82930016 0xbac17a86d31075)) (q (w 0x1f7c01f826e810f 0x129441d81390232 0x209c43c886b1732 0x4c04e81fd0a4a) (w 0x4cc01e820d021a 0xa4447827f00ee 0x16408488a2807f 0xfc63884d90ce6)))))))) (q (q (q (q (q (q (q (w 0x1dc01e807b010e 0x2c014888f04fe 0xba441d400b8526 0xa609d814b0fbe) (w 0xb4c1c5824f0dd5 0x4cc014803d12da 0x129201fc14b1076 0x20ec01f82090052)) (q (w 0x4cc005803d0296 0xf412f88068053 0x4e417787de807f 0x824099803f1076) (w 0x2c01488850a4a 0x22bc1838602807f 0x228c23a853b0e52 0x16fc47683d50ada))) (q (q (w 0x104202cc0330b82 0x1de2b98b8509fe 0x1bac03b83530b85 0x7cc35d858d16ae) (w 0x148c292803d10ae 0x1984183828680ef 0x209c0838aa70d26 0x8a402a81bf0396)) (q (w 0x4e43ef805900ee 0x9fc01f8bdb1076 0x21ac104888f10f2 0x2214292851d0a46) (w 0xf401988570052 0xa4c099800b0c7e 0xfe17484a48053 0x15611583cf0b2d)))) (q (q (q (w 0xf40f081f10099 0x1484447827f0052 0x1541e68080809b 0xf4026822b0452) (w 0x13741a280a0809b 0x245450c85a109b6 0x228c2b684750752 0xcc42a8a070b86)) (q (w 0x29143ef405584fe 0x137c2708b99114a 0x1541ea844f0442 0x1a3c14a88af0e4a) (w 0x41c53087430d26 0xf440df81cb104e 0x21e413f804d0aa6 0x1494293888f110a))) (q (q (w 0x18fc01e80330a42 0x228a026c0290016 0x11ac5cc84750422 0xecc50c40558a56) (w 0xcc06c8055122a 0x13443580290c7e 0x229202ac27f0016 0x44c26c84df02f6)) (q (w 0x15443c8523110a 0x824014864304fe 0x156005804d10d6 0x7840f880971075) (w 0xb8c04c4059807a 0x1d0c14a82ff060a 0x8a40df81cb104e 0x2294014803300b2))))) (q (q (q (q (w 0x36401e82090082 0x154447851f10f2 0x272a005c00b009a 0x2e149800b0316) (w 0x75a00dc0ab0035 0x52c0c440298be6 0xf622381828067 0x1f12026cb3f0015)) (q (w 0x192c3e3864d075a 0x114134806680ab 0xb9c54782cf05fe 0x206a02cc2e704f2) (w 0x21b2033c78f011e 0x2da203bc7a5011e 0x1ef203dc3170626 0x22f405e405580aa))) (q (q (w 0x21e343800a8103 0x6ea044c64d0a75 0xeb407b408b8276 0x19341d687a4812f) (w 0x1404b81750f3a 0xb2c0f388148133 0x223204ec03b0bee 0x227a051c2270082)) (q (w 0x28c45086490096 0x9f2051c227111a 0x83404b88350c96 0x216a04bc0a303ce) (w 0x21ba053c85f0c92 0x147c60840ab86aa 0x12c02080848167 0x25e05181e7012e)))) (q (q (q (w 0x2c04b81e10255 0x1f1c32487c4812f 0x2ee5c481af0147 0x223205ec0450015) (w 0x192c41540c1844e 0x196206ac0011042 0x18d206ccb890556 0x1142a98a1b0b6e)) (q (w 0x406c820d01c3 0x41c4ae40f784c6 0x407b803b0002 0x26207bc0d9075a) (w 0x83431f83010316 0x8fc118808704ba 0x38204cc0f701b2 0x36404c82630002))) (q (q (w 0x2cc0244099841a 0x62c11880010c7e 0x22c3cd40b3835e 0x2343c387890f4a) (w 0x431e80b313c2 0x6bc1d6823f041a 0x311412089df0352 0x22e1318099012e)) (q (w 0x2ce41586491051 0x2ec071817501f2 0x431f818b0096 0x22c12e830101b3) (w 0x8c404b823f0132 0x16a41fc85c08117 0x22c13040998646 0x23440080b28117)))))) (q (q (q (q (q (w 0x431e80e30176 0x38602581b10316 0x20f2059c0010165 0x20fa07bc8350c9a) (w 0x22a084c8350c96 0x178c2a9408b84be 0x436000857117de 0x1f8a087cb89041a)) (q (w 0x192c3ec41138492 0x12c08741198fc6 0x4e407c80b6826b 0x2ec3f08137811a) (w 0x18ec32489cb0352 0x38c05982d9012e 0x43c1718135010a 0x2ec09b87e282a7))) (q (q (w 0x272c059863b0352 0x4d40718153010a 0xb64087809705c6 0x4dc132853c826f) (w 0x1d744504137821e 0x18ec12586491136 0x54e0dc80970c7e 0x22c10685990f0a)) (q (w 0x1cfc47f82350466 0x2cc07c81870d22 0x192408f4167811a 0xf143c2824b02a6) (w 0x14c2e080ab07aa 0x23fc39f86fb02ce 0x6e40c386910d2a 0x8d4070808d01f2)))) (q (q (q (w 0xa5407180b30466 0x6c402580bb01b2 0xbfc0c581af0352 0x25c106863f0606) (w 0x14e09b810f0116 0x2364508649113d 0x22c10682e30f09 0x52c08381888177)) (q (w 0x147405740e18166 0x24b428f803b01c2 0x18fc048821f0d6e 0x38c04b82310002) (w 0x2ec0428053047e 0x2aa029c10f026a 0x4d402980918a42 0x2be0208053821e))) (q (q (w 0xca417885ef0c6d 0x16c00540bb8b52 0x216a070c05300b7 0x21a087c84f0c9a) (w 0x10040f5411f808a 0x11442f281c10ba2 0x11400185251822 0xeb408f80f70002)) (q (w 0x10c045820d0016 0x38426c8053015e 0x17041ae83f8815f 0x18ec0a0858881c3) (w 0x249c05d411f8c7e 0xeb4178810f07f2 0x6fc13a8154826b 0xec4ae863f13fa))))) (q (q (q (q (w 0x16c28280010a46 0xdac228813507f6 0x2bc04b83d5023e 0x47e02983ad0182) (w 0x18d409ac5e50015 0x161c2a68a1a826f 0x8c410f86b10e7e 0x18fc31d85730b86)) (q (w 0x40608097041a 0x10cc2e84141823e 0x26405d8329087a 0x1ae410f82310b82) (w 0x5342a685870e8e 0x18ec08f81410016 0x30404580970c7e 0x14c1d682f1021e))) (q (q (w 0x22c2cc81368117 0x14c05782f1013e 0x2a029c0530082 0x3640f0808b895e) (w 0x14c2d285c10462 0x25e02085470362 0x16dc21a899504c1 0x154450d80b1170a)) (q (w 0x266029820d0002 0x148428e80a7012e 0x25e025800b0082 0x2641f885a50151) (w 0x1544290851d08d6 0xe6422b40a980a6 0x147c01d863d0e26 0x84a057c0530002)))) (q (q (q (w 0x18fc31e86b90d9e 0x2ec05480ae8177 0x2ac04f80b3014e 0x3112054c0410a42) (w 0x244a984e31522 0x2a40df805f000e 0x147c608820d0aa2 0x14c28e85210002)) (q (w 0x17e005804b012e 0x88a04bc80d0015 0x109c05340a98802 0x22c400540a78af2) (w 0x2be523800a8157 0x2a05dcbc10015 0x83405d40998132 0x17e02f80530d16))) (q (q (w 0x1694290851d0131 0x12c02980a700be 0x2662f0800a80bf 0x29e427864b10bd) (w 0xee2019c09f0065 0x168c09b40998132 0x2645c4805305e2 0x43c070405380be)) (q (w 0x17e02980050476 0x10cc05dc5d10015 0x268c2d4810f0652 0x14c002894704d2) (w 0x27bc07b405f80be 0xdac0b7893d01f2 0x44ae845101d2 0x6c06083030316))))))) (q (q (q (q (q (q (w 0xf0402a89a30476 0x6e26c8053000a 0x10c00d85050365 0x1d442b985c307d6) (w 0xf0411d830300be 0x9a431b8053000a 0x1040298005128e 0x10e28f8c068037)) (q (w 0x6e17883ad0035 0x15d202fc0530629 0x23c04840c180a6 0x2e2206cc01b1712) (w 0x24a048c01b0122 0x4e408940938a3a 0x3640d4863b016e 0x2e2402181b101c6))) (q (q (w 0x2de060801b0166 0xa64005880d0125 0x6fc056828700ca 0x784114822b039a) (w 0xb641718085016e 0x14c002823b0c7a 0x1a444a881a90146 0x3640c386930cc2)) (q (w 0x2e2402181b101c6 0x3040c5801b0166 0x15aa032c0910756 0xc41148b6d0b1a) (w 0x2441d58b9b015a 0xa5414381bf045a 0x1a4c3308065128e 0x6c407180d9030e)))) (q (q (q (w 0x62c0598b890086 0x6c11d863d0182 0x2d5a018c053000a 0x7c404685870a9a) (w 0x2e6c0f080ad0062 0xa1c0df8229045a 0x16640328947052a 0x8ec31f863d0c76)) (q (w 0x1a4439f8053000a 0x3640c386930cc2 0x2e2402181b101c6 0x3040c5801b0166) (w 0x8ec00780910756 0x6c5c48053000a 0x10d4005400f8182 0x3c0d789ca8063))) (q (q (w 0x1400d823b1712 0xaac182400f80a6 0xa1c14a80208087 0x3e40c386930cc2) (w 0x15c40ea812d00aa 0x6fc007863d0316 0x8ec11580830452 0x29c06a8053000a)) (q (w 0x8ec00780430036 0x3c0258053000a 0x29c15580b88087 0x14e007801b0096) (w 0x42409c85331439 0xbfc08c82d905c6 0x35415581a3020e 0x30402580530316))))) (q (q (q (q (w 0x784007801b0c76 0x17c000803b0086 0x2a007c00b008a 0x85c0ee401b84f2) (w 0x10e007889f110e 0xd0c50b80df0881 0xefc553404b81d6 0x1cbc39288c3122e)) (q (w 0x1e44304053820e 0x3c2d8869680ab 0x2c42db822a80bf 0x4419381f3133a) (w 0x154413182530caa 0x1142e94065808a 0x1d3c23040458aa2 0x1d8c34884010ee2))) (q (q (w 0x4ec3098107154a 0x18443e34079801e 0x11c09240858f82 0x2460b28150811b) (w 0x24e0c58177025d 0xe72051c239150d 0x150c546406980d2 0x2c61889cc814f)) (q (w 0x24ec0338c12815b 0x151c06140b3820e 0x154421c8a46816f 0x16c405b80048173) (w 0x14fc078805c8183 0x17605683270a8e 0x13a416f80791851 0x2dc3e98005031e)))) (q (q (q (w 0x4f440d879700ba 0x2c29080c10a3e 0x1e605c800a80bb 0x147c28e805d0d92) (w 0x17629080ad064a 0x147402e80790209 0x2b4192851f0082 0x2e441d405d8a42)) (q (w 0x147c41785ad1072 0x148405683250a3a 0x2dc000805c816f 0x5cc55381b480bb) (w 0x2de00788cb125a 0x41c3f3882313ed 0x3560a581890202 0x14742758ac90fad))) (q (q (w 0x41c56d842c81b3 0x35440a88370fd2 0xcbc05b818f01b2 0x23c1e383c5065a) (w 0x1c3c28f813d0a42 0x1c7437e892d0efa 0x10428e826b1196 0x2b243e940b7801e)) (q (w 0x2c9456e818f0f6e 0x218c40d882f0216 0x107409e83d5016e 0x232c4968521015a) (w 0x29c28f800111ba 0x10402e851d04d6 0xcc2ba40ad801e 0x1e6c3c8878f020e)))))) (q (q (q (q (q (w 0x232c49680ad0f2e 0x9ac02e800111ba 0x147c28e8521027a 0x3c05385470082) (w 0x14842a3802e8067 0x27dc2378456805f 0xcbc25b805d828a 0xf1c1e2842d065a)) (q (w 0x232c38786fd005e 0x1e9446e83d50efa 0x14843cb879f014e 0x1e6c3c58041004e) (w 0xec3c781070a3a 0x15d2013c00f0a3e 0x14843cb80270b62 0x1a44a140278a8e))) (q (q (w 0x12c1a180610b72 0x150c29f851d0a42 0x1e2017c1f100f6 0x2e4009404b87ee) (w 0x147c025401387ee 0x172025c51d0a42 0xd9c0c4889513f6 0x6dc196832f06da)) (q (w 0xf1c1e280b316aa 0x1c3c49686fd1352 0x10c3be88cb0c8e 0x1484060804b043a) (w 0xec1ea80410a3a 0x23c053851f11ba 0x1f5a021c00f004e 0x10b40c7813316ca)))) (q (q (q (w 0x148410e86c902ba 0x176007851d0082 0x14744b9858309d5 0xbc4e64061801e) (w 0x147442585b1000a 0x1842908012805f 0x10c49d805d005e 0x147c46e8027011e)) (q (w 0x14742a38033014e 0x151c14a89928027 0x1edc04a85d0804f 0xac01a847b0802) (w 0xcac1a088b908b6 0xf9412081bf0ad2 0x1df4330870f07fe 0x21b42a385430a3e))) (q (q (w 0x1044378613014e 0x27341fb851d10c6 0x3c29081071086 0xbe61485748057) (w 0x237401d85470056 0x148440d80a70a3e 0xcc00980270aa6 0x4c2dd89ca8027)) (q (w 0x147c2e940138a8e 0x12c01980130016 0x402013c0010027 0xff4013402b828a) (w 0xf7c47b844c804f 0x9440054033801e 0x10e129800a806b 0x2a025c5cf0015))))) (q (q (q (q (w 0x3c29d405d8aa2 0x1a6007853680c3 0x180203cc5dd0015 0x3c301407b801e) (w 0x29e00785fe812b 0x2a056c40d0015 0x104c00540b3881e 0x2e620b800a816f)) (q (w 0x18aa060c00f0a71 0x3c4b940d5801e 0x37e00788bc81b3 0x2942070c00f0e45) (w 0x3c50c40e3801e 0x3ae00788b881d3 0x1d4a078ca5f0015 0x3c33440f7801e))) (q (q (w 0x42600787768203 0x1a82085c00f0dcd 0x3c3bd410f801e 0x46600788ca8227) (w 0x126208fc4fd0015 0xdec005412d801e 0x4de0078ad4825f 0x2a0a0c6550015)) (q (w 0x3c45f414d882a 0x28600780a082a3 0x2a0a9c00f15d9 0x3c20c41559676) (w 0x59e271800a82bb 0x4420b5c00f06c1 0x3c2ab4111801e 0x5be007843682db)))) (q (q (q (w 0x23f20b8c00f0c51 0x3c3104175801e 0x49e007812682ef 0x2a066c00f0199) (w 0x2654005417f8e82 0x626230800a8303 0x10220cdc00f0521 0x3c3ab41a1801e)) (q (w 0x6c60078608835b 0x27ca0dac00f0d4d 0x30c400541b7801e 0x2c00785488373) (w 0x6f6176800a8377 0x2a0adc15b0015 0x3c1c841c99682 0x75e00785c883ab))) (q (q (w 0xea20eec5650015 0x3c21641e5801e 0x5ce007817283d7 0x78a0f6cc650015) (w 0x4ac00541e3801e 0x1c600780708257 0x2a0f7c00f041d 0x3c01440db81b6)) (q (w 0x16602c800a8053 0x2a007c00f0101 0x114005406580ca 0x4e009854a8017) (w 0x861d6823b0041 0x1f72022c5af0009 0x21c41540818322 0x1a3c392806083e7))))))))) (q (q (q (q (q (q (q (q (w 0x1e3a0ffc50708ee 0x6343d7818f00da 0x23720c6cac90f9a 0x2ea0c7c9370422) (w 0x17143c742018482 0x6360c687af0326 0x4cc0c9c2ef0035 0x1fec102805f102a)) (q (w 0x63408c892d118a 0x207c30985211036 0x2374020882b0a3a 0x1d44286405f8a3e) (w 0x3bc2d8854b000a 0x206c01381a71032 0x8f428d42058a42 0x20640d3854b0a1a))) (q (q (w 0x826013820500be 0x270403e82390049 0x206410484a1093a 0x81402f8027034e) (w 0x270403e80248413 0x9c0d384a1093a 0x152c18f850c804b 0x9c0d38819004a)) (q (w 0x2052012c20500be 0x3640f18c111746 0x2a4c286407d831a 0x17c01388190a96) (w 0x2720d3c1a7040a 0x1240f0808b0256 0x69c49b89c11822 0x4c4012823100fa)))) (q (q (q (w 0x206402f82090ff6 0x184c28f8521031a 0x104415851d103e 0x30440d64025840a) (w 0x147c46e4049831a 0x304430980d880bf 0x634020851f1056 0x147440f805f01de)) (q (w 0x206c012878f011e 0x3c4412405f8a42 0x304451a81270802 0xec46e8ac90f5e) (w 0x943c780670a3e 0x20a440a818d0c2a 0x1f6290881b0132 0x1f603e80411055))) (q (q (w 0x184c0b981330326 0x148401d80411056 0x4c0778937091e 0x147440f8025031a) (w 0x56c02e8a1a8117 0x20644e686310ae6 0x1424287807d013b 0x22e40c808b0a1a)) (q (w 0x272077c1d300f9 0x4c287850d0a12 0x206404580ef00be 0x4e0d4802500fa) (w 0x29a012c1a516c9 0x2c6c582405f8baa 0x20d42b3811080fb 0x9cc01d87cf1066))))) (q (q (q (q (w 0x43c04a80ec8117 0x15b404a409d8ece 0x3be2ea8200814f 0x168c08f807d0651) (w 0x62203ec05d09ee 0xca4059803104c6 0x17405584f70ae6 0x281a08fc8190656)) (q (w 0x6740604127847a 0x4c644987a71766 0x2eca0adcaa30979 0x3b2093c3d5024e) (w 0x22420b9c70b08ea 0x246404a41938506 0x52c24b419d88ae 0x157408c41a79416))) (q (q (w 0x78e23e87a083a7 0x12a100c57b114d 0xcac2b180cf0482 0x11c06e40cf837e) (w 0x8ec1d68c5e840b 0x8a42af804a8413 0x149c49685da841f 0x5d45fe870b0db2)) (q (w 0x1f6409c820f03c2 0x20d412f82ef04da 0x22341c385ab05c6 0x8ec061818b1042) (w 0xb640008209128a 0x5d64a382f1128e 0x1f6443f85050c6d 0x6fc3a181390296)))) (q (q (q (w 0x9a43de80f916da 0x8ec0c588350782 0xbe414a8209128a 0x441080c302ea) (w 0x16611d884f00b2 0x5640d980a503b5 0x1d5412e8987039e 0x213c016887f151e)) (q (w 0x16444980c305f2 0x21fa052c1750476 0xec3a1814b029a 0x157c3de807101f2) (w 0x2db42b683c1037e 0x25140c588210b56 0xbe414a82090002 0x5d411d80590186))) (q (q (w 0x1c2a02cc0a5106a 0x16402240718a4a 0x7a40914059911a 0x20b2052c3930242) (w 0x7540f081e70256 0x17d4187830b0c22 0x672095c20d008a 0x15b414a80fd08f6)) (q (w 0x1d542d589470f66 0x4ac3ff823b05c6 0x2f4043884510ba 0x4ae2fa8579061a) (w 0xeb42b882670219 0x4362bc812b10b2 0x1402281e703a9 0x15e42ce830f0616)))))) (q (q (q (q (q (w 0xf34420412b905a 0x166404185c10792 0x1cfc0f086a30456 0x46408981d50dfa) (w 0x15e4187830b0612 0x181c29784548227 0x2114083814b034e 0x1494293884d1092)) (q (w 0x44c2d688410a42 0x1674186830b0612 0x95c095823b0af2 0x2112086c10d105a) (w 0x2b42089c5f7017a 0x1684034885d09b2 0xfc1f487b308ee 0x298441687d10266))) (q (q (w 0x4344288b25154a 0x1c4c46185251092 0x41c21489170e4a 0x4ae29388450226) (w 0x6543e88ac90f65 0xf0a095c12b0322 0x23c1ef86a512ae 0x1e4a0a6c30b0612)) (q (w 0x2b243d9814d0afe 0x536426812b1082 0x8f450e81991059 0x23c38987931186) (w 0x41c1de84290106 0x6da0acc30d0612 0x2124270813b022a 0x564422852303fa)))) (q (q (q (w 0xc340a687d10322 0x2104089810d10a2 0x1eca08ac84d0256 0xc04f82c106b6) (w 0x4ac42081150ffe 0x4561858309109a 0x4cc0a5803f1059 0x25443ff87d1098a)) (q (w 0x181c38685b109d2 0x184c083842901ee 0x210442e88451092 0x1484020851f0a3a) (w 0xc2c1848113022a 0xfe0868851061a 0x17a010c2ab0041 0x440b405f8ada))) (q (q (w 0x2c538403f807e 0x98c0a08327070a 0x17429080bd02ce 0x1c004804d039a) (w 0x17403281668013 0xc462c40658372 0x344a982250086 0x9c29081b900ca)) (q (w 0x2ac02e8a79017a 0x260008009009a 0xe14006841b01e1 0x25c1948335066e) (w 0x24188805d0742 0xe1400383408063 0xe8404b80ad0a42 0x17401883250012))))) (q (q (q (q (w 0xddc194403181e2 0x42021c311066a 0x3c45c0833f0172 0x17402180b10646) (w 0x4bc03580090622 0x148405840438062 0x10e02e8043064e 0x16dc005822d14e1)) (q (w 0x2bc0038b23006e 0xc9400480bd0682 0xc4021858f0a42 0xc4402b400780ba) (w 0xde00380430012 0x59c06d800d03ed 0x50411282631436 0xd641ab8337169e))) (q (q (w 0xc4004831100ba 0x5fa003c037000e 0x209402e815504c6 0x4292881b0b5a) (w 0x3605e85288013 0x342018c0b70651 0x2984553828900a2 0xde01f88c30d9e)) (q (w 0xfc26e84db14c9 0x72402f804a8087 0x9040df802300ba 0x22bc2fa8285050e) (w 0x7ec0bd404b8cc2 0x1474010800280af 0x251c02e818080bf 0xaa428e85250e16)))) (q (q (q (w 0x172a032c51d0006 0x24b408c807300fa 0x4e449880651532 0x20d43ec879d00be) (w 0x148c2928865109e 0x22202fc51d04ea 0x230c39281c508ea 0x462032c6ff0dee)) (q (w 0x5ca035c3c70892 0x216c28e852500fa 0x2c0c2d1812e80e7 0x1cc52d806b06ca) (w 0x6c4070806503b2 0x1dc09c83df125a 0x20f43f087a5038a 0x9d4291813d0a4a))) (q (q (w 0x132032c05f0a3a 0x136195811f0396 0x18344b18295014d 0xf1c195804d0d66) (w 0x1cbc46185f3154e 0x1ca445787250dee 0x136321847500c2 0x1ae0a1807d0921)) (q (w 0x136026808f0f2a 0x2052039c5150f99 0x3cc0398a7f0a2a 0x1474001808f089a) (w 0x1de000878e80e7 0x134014805300e6 0x9d4030872f1186 0x17c23a851d0006))))))) (q (q (q (q (q (q (w 0x148c09e80650be6 0xecc23380768053 0x41c03b404d8272 0x1cc035812c80e7) (w 0x1e54291813d0be6 0xf7c3c88139009a 0x19423a8029176a 0x9d4291813d0a4a)) (q (w 0x206a014c05f0a3a 0x196083804d8002 0x1ae2928523027a 0x13b418e869f05c1) (w 0x1c3c392845703ca 0x60c48a86930d1e 0x9d41f083e300d6 0x1f4c25688670a3a))) (q (q (w 0x11d403f8797166a 0x17c292802910da 0x1ae01f8523027a 0x11d4035806501d1) (w 0x14940148b3510da 0x147413a8523027a 0x2984026402980be 0xeb415b404d9186)) (q (w 0x176406a40658182 0x1ba4098875905be 0x17e4236852d075a 0x1e5c1f183e110ce) (w 0xeb4437406b807e 0x1f4c032806b0a2e 0x2cd4026872f0eea 0x148c09e8525105e)))) (q (q (q (w 0x49402f851d04ea 0x13cc33a404d8052 0x194c03040658cf6 0x28ec541406b86e6) (w 0x1ac03c8255037a 0x147413a852509b2 0x682035c05f0052 0x1e441568131009e)) (q (w 0x11ac1ea8bb507be 0x1dd403580690182 0x17c28e82750a4a 0x19a027c04d0052) (w 0x90453080f300c6 0x31409c838314fe 0x2ecc3c8878b0f3e 0x18e01f8bb507be))) (q (q (w 0x6140a381f500c1 0x13bc3ed87cf0f92 0x304032862f09e6 0x148c09e852500c6) (w 0xa402f851d04ea 0xfc02788c3009a 0x11ac26c8254809f 0x147413a80610182)) (q (w 0x18e027802900be 0x128c54189270c09 0xf541ef82ad0f2a 0xa402f804f00c6) (w 0x4033404f809a 0x1e2409c8a7f14c2 0xa9c57e405f8f22 0x29fc079881500c7))))) (q (q (q (q (w 0xc047844d154e 0x1cbc461805f009a 0x147413a8029009e 0x1962928523027a) (w 0x2a9c07980630f99 0x17c032808f089a 0x134027872f1186 0x4f429280030052)) (q (w 0xa628e82750a46 0x182026c0011821 0xecc087404f88ee 0x1c3c46185f7046e) (w 0xf5401c405f8d26 0x18e0d580a28073 0x60a032c6b514c1 0x10a033c285123a))) (q (q (w 0x1c9403d80690b42 0x1a4c3478345115e 0x17dc530846701d2 0xd34021406b820e) (w 0x1ec04a80690b42 0x1a4c34788af0e4a 0xc72039c18301d2 0xfc3744077807e)) (q (w 0x1ee01f893280f3 0x26da03fc03f0ca1 0xfc0504097807e 0x28e01f8c468143) (w 0x342056c03f06f9 0xfc10540af807e 0xf601f803c8163 0xa1201fc03f0149)))) (q (q (q (w 0x3bc07140a58482 0x65c01940b78212 0x1d62f980748067 0x7fa05cc5f30895) (w 0xed422c40c1832a 0xf6c0298100818b 0x346392887d1056 0x6543d380630f8d)) (q (w 0x24c0b84063832e 0x49401080050006 0x1474449852510de 0x21f4415810707b6) (w 0x6fc61740938a46 0x15c450385690462 0x3042b083d50656 0x27c3e38215032a))) (q (q (w 0xf6c44980050006 0x35643e882b020e 0x13c19780370e5d 0x41c4378127026e) (w 0x4da06dc0630562 0x15c409385690656 0x21f43e380db037e 0x21bc06a821101b7)) (q (w 0x386449882b07b6 0x542077c1f106f1 0x3bc082808d024e 0x36c070846b1506) (w 0xf6c04980d500c6 0x21bc291885f1056 0x428e88930a4a 0x1ca402580d080c7)))))) (q (q (q (q (q (w 0x21f4415810700c2 0x1b60368bb28127 0x4e414a81f9107d 0x2eac03680e90126) (w 0x224c4378ac90fc6 0x8ec43e882b020e 0x230c2c0881080db 0x2540ae8767037e)) (q (w 0xf545d985c30ada 0x1f1c0ca82990126 0x21bc43e823b00da 0x246c45388930a4a) (w 0x147429180630402 0x17a036c0011056 0xa6406086930096 0xc04f87c711ce))) (q (q (w 0x1b40838893000a 0x229c292886f10fa 0x4415852300c6 0xa6401f405f8a3a) (w 0xd141c980d280c7 0x13c06f8051003e 0x1c940ca88e714c2 0x3f422b892d0202)) (q (w 0x221a036c1190e22 0x6401e4093835a 0x1c4409180c708b2 0xffc3668681125a) (w 0x2b200cc5f701f2 0x14409180c7002a 0x5426e80b0807b 0x4840348061069e)))) (q (q (q (w 0x1b3434088f50246 0x2004142806700a2 0xfa04fc0f9032a 0x1a403080150292) (w 0x23d4091818311ce 0x3e40ca8681125a 0x19e435e8246802b 0x484064842f01ce)) (q (w 0x74057403f832a 0x1a3c0c188e70292 0x153c143803f0cfa 0x27c00a87650d9a) (w 0x56242819501f2 0x7614c80f900cd 0x2ea01fc1570049 0x12033c26904ba))) (q (q (w 0x62c507409f8432 0x1f02056c2a905de 0x1f02056c0ad032a 0x2b43d0819f141a) (w 0x67c3e082a905de 0x20604080ad0f42 0x2b623a8211113d 0x416584890cd5)) (q (w 0x29840998b648163 0x22842d0872f1186 0x1f740d18081010e 0x21dc083888302de) (w 0x3060008825017a 0x18dc44f85d50215 0x1e417987390df2 0x108426c8a5309ba))))) (q (q (q (q (w 0x1c941a2845700d2 0x3a423388af0e1e 0x2c940a586930d1e 0x5bc3ee80c11072) (w 0x41c0588081112a 0x441280bd10ee 0x11ac05640b19106 0x2b605e88770162)) (q (w 0x1f7201ac035039d 0x16a058c4f31592 0x31e45080c189b2 0x81c3d040b18162) (w 0x96c29288690066 0x209405e8877020e 0xce05880ad0002 0x2ea04bc09b012d))) (q (q (w 0x1cbc2ea86cf014a 0x1f72052c0690172 0x15b44d1865f039e 0x20414c823b0b56) (w 0xf2c16587c1104a 0x228400080330a56 0x227a056c523010e 0x542010c0ad0042)) (q (w 0xe241ea804f00a6 0x1f044128081011a 0x14ac1e582cb10ee 0x21a429180010066) (w 0xedc2b040ad8a4a 0x13e029804f0766 0x1e82036c06d01d5 0x1f7404782f3022e)))) (q (q (q (w 0x37412088010406 0xa64027806d0046 0x8441c80ad113e 0x21dc16583cb10d2) (w 0x22543f985230a4a 0x441280810a56 0x227a010c0330f82 0x52c03540ad8132)) (q (w 0x2b414c8111002a 0x220c04088950fe6 0xcc3e088770042 0x8605e8001104a) (w 0x14ac01080bd0795 0x441282570066 0x1cbc46181e28043 0x23e42b885a1162e))) (q (q (w 0xf2c07e85251106 0x20429580bd10ee 0xcc3e08001104a 0x1ae2fc8021000a) (w 0x1e82056c6cf0509 0xf2c0f781510072 0x4040852b0596 0x30a443480330f82)) (q (w 0x2f4010800500d6 0x1e42b74039811a 0xd3c1c9842b03be 0x224034854f012a) (w 0x19f4392875f0246 0x30a2035c4850532 0x1ac080808d8a4a 0x840028081112a)))))))) (q (q (q (q (q (w 0x1f0401c889f0cd6 0x1ae00088250066 0x1f04040868f04b1 0x220c00088250066) (w 0xd4402140b180d6 0x1684034854f012a 0x19f4392875f0246 0x225403588830162)) (q (w 0x209414c866b0102 0xe444f84850002 0x220a021c0330f82 0x19ac44a87f3002a) (w 0x227c00088250532 0x1ae01987c10072 0x73c120808d01c5 0x14021883900d6))) (q (q (w 0x227c14c866b0042 0x209401987c10072 0x16a021c7dd0002 0x1ae03782050a0a) (w 0x23607e80bd10ed 0x20943ee806b0086 0x10e01987c10002 0x1f04000808d1049)) (q (w 0x1dc16e406b8066 0x25407283510726 0x224034851709a6 0x23d43af81210246) (w 0xa1436681610d02 0x121414c80230482 0x10c27980c680ef 0x21dc19580748113)))) (q (q (q (w 0x6fc2b6833b0ad2 0x245c4578287012a 0x1cbc39287290d9e 0x22406f80691852) (w 0x121414c8021000a 0x19ac021806b00ee 0xcc3e08039113e 0x22540408001104a)) (q (w 0xce0a2812c8043 0x2e4201cc0bd0279 0x24a021c0bd0386 0x6b2035c47b01f6) (w 0x4f403587bb009a 0x10c28e80bd099a 0x1ae197815a809b 0x11140038469034d))) (q (q (w 0x21b405e84cd009a 0x10445386130a42 0x206021851d110e 0x78403d859b03ad) (w 0x1941a1807f113e 0x4cc0a480050136 0xcc0b880d9125a 0x2e3446d8119025a)) (q (w 0x3ec30980810002 0x229c44c886d0fee 0x11ec23c8471110e 0x10428e80bd0072) (w 0xce0e180430a42 0x1ea409980250f0d 0x30445528a61089a 0x4644968001171a))))) (q (q (q (q (w 0x1ee43e285f3009a 0x14740e887bb017a 0x148401987b70082 0x962358a8d0086) (w 0x152019c00701d9 0x2a34019404d800e 0x1484026846b08f6 0x1f02026c0bd0a3a)) (q (w 0x1343db85ad000e 0x13602185210a3a 0xac200806b03a5 0x24b4388871d0176) (w 0x38c08c82450482 0x184c0008b8d11b6 0x229c44c886d0fee 0x1484020851d110e))) (q (q (w 0x9c0c5854b09b2 0x47408d846b0086 0x942e6847108f6 0xae0e180bd009a) (w 0x156c56286850f51 0x9c0c5854b000e 0x1f1c3dd87b508d6 0x46438e85210f6e)) (q (w 0x2f401285cd0be6 0x10428e802b03a2 0xac3e2804d0086 0x12fc00240258386) (w 0x1fe444d8014804f 0x20a4027886c8057 0x22bc05380aa8087 0x282c48a86930656)))) (q (q (w 0x229a026c0fb0296 0x53c39680df0182 0xec46d8025110e 0x205202ac0bd0002) (w 0xa6440f80498092 0x102a035c03b11b6 0x100406580b70092 0x9460884570242)) (q (w 0x1c4434080bd0076 0x10ac03d87030232 0x1ac0cd8109069a 0x4041c9875f02da) (w 0x236c01280df02a2 0x15405e80010076 0x93 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,15033811097),(2,1425454),(3,15772426458),(4,120408939290678),(5,1925307),(6,15034171598),(7,337597330061227851913247115226098717573152),(9,123707273224246),(10,164716273731153192063389518096352525123609),(12,122516275364204734410660073199990510682137),(13,12617998490),(14,36574359722669397432811545),(16,15704342625),(17,15704932475),(18,1245273),(19,1288125156241440790),(20,986390583445758096),(21,343025231344704382578043778658891330715673),(22,8634085135628683419739),(23,128656686186607),(24,950371684984570003),(25,9150598490336688799855),(26,14698373277),(27,8782575538526721289963643231977478),(28,86),(29,14362787926),(30,26127463994133958726140578880025561940489595437071),(31,120409073885329),(32,2072801),(33,337594339298158106480834684741964188090393),(34,11677851755),(35,15705006203),(36,5030577379783401662717072853172249),(37,15532712519341821059094),(38,39048526839925301199435410282872307737),(39,2393599185239316608915135606816793),(41,874021335142730654604222455840),(42,614084152805591022181381054496),(43,1139539913509388494),(44,128657893744736),(45,2072796),(46,1925347),(47,16913227900),(48,1585320401054597152),(49,209531928449054416897175884165599798392596960473333766),(50,86446866914429972905386016),(51,1720505),(52,1585320401323098144),(54,20273120532430233326231824551410679833),(55,15705260155),(56,1053965472804757600),(57,20106967008197411140685586270523703318),(58,12618117929805699014681),(59,318524734772897341001112406063783113596950),(60,1824012830304206920),(62,139103993290946),(66,1135035759159369752),(67,16980295867),(69,554663031953063579293235757111),(72,230284051237448895327593734154),(74,13872496543862660726840),(75,15089792469102850433039),(76,249),(78,8762615037766768227279770282033208),(79,95664961019919),(80,7626493056677130797079014851313736),(81,15053106169082507141192),(82,285857295180589077568871684060979617071126),(84,15828256739641262792726),(86,15975411823378518392854),(87,261236817746018310),(89,14698586323),(90,15101001873),(91,4259608110710796392204267426340886),(94,215),(95,981886985562972214),(97,1433760),(98,846786653429897554267639824399),(102,4353927050686886502425),(103,604174889392535395161493397526),(107,123155772538913),(108,4501537039216447504398),(111,36876591425296876782157856),(116,3579064711049474424854),(117,4501500998328492015671),(120,1925330),(122,10738704529),(127,86447346507247450219020379),(129,15237447501882203758617),(136,3579078226250094272541),(140,235303676592238),(148,1135009372893569078),(150,4501537039216447537174),(154,2072821),(155,4353868498393434210329),(158,1753174),(159,1135009370880303128),(168,36876591425296876513656864),(169,68311614263863674535338006),(174,4464580488031405129753),(175,139103993200745),(176,3383607),(180,819740900195745819),(181,124825944802240255769182230),(182,1693419988264460376),(183,436899197539819542),(184,4501537022175023988758),(187,35666890738838463496585238),(188,10552519497145680920598),(190,106390084357094681826557981),(192,1851581),(196,16376488146),(198,12214255649),(199,1013427576117600375),(201,9298276029017134923869),(214,4353927047386203684886),(218,68311614263863674467983382),(220,195),(221,4612217503662664540189),(224,15033630753),(227,119859250954267),(228,15772483750),(238,1720509),(245,4501537039216044851214),(246,16980344989),(249,963873136809312310),(259,11745304721),(270,138554170359931),(283,12618009843414642122777),(289,12618469216075332902937),(307,138554170474671),(309,138553096355963),(312,873801142584434822),(347,9298086840441269624910),(351,1135035761172635702),(414,124258706907271),(447,1058470171138973835),(453,113811266068615),(480,12617900185),(563,3247018808627060539418),(581,6957173540361199186782824117305369),(604,1053944577587634200),(616,1135035764192968871),(617,113643565487816607464349721),(632,1135043461243691128),(635,129207784661197),(664,1053965472737747040),(666,128655343706213),(688,35666558697440186170810382),(695,222108395831336),(705,12550668441),(720,12987070831177367224352),(741,1053965470590263392),(742,14362001441),(747,1139547061072363626),(775,1053955574717079606),(832,3514649),(833,3547417),(837,15101026457),(839,3383583),(845,123155504037921),(855,129205167055002),(857,1053944579600900150),(868,1053962173397459034),(871,3547447),(890,12618009843415447429145),(903,3449175),(904,3514711),(918,37783285790007848596078624),(920,4353868498392762761241),(936,13490315409),(938,12550791321),(1111,3449209),(1121,3547423),(1130,128657491705979),(1133,136351656632407),(1162,35666558697440186170818582),(1163,3383639),(1174,3514655),(1181,981902378725490711),(1187,12617973935),(1200,12349341853),(1215,1135030266030686301),(1244,139104597278907),(1246,15168299209),(1279,35665377961693285567348750),(1285,1288079525166710806),(1328,1288077325875019802),(1339,129207784562893),(1380,1286297),(1407,1950108670390173718),(1409,1117021362931589240),(1416,139098959618193),(1426,10551947485560669921312),(1429,13960085609),(1431,113259361722383),(1433,1540279456911474743),(1458,102815075901594),(1462,1053944579198673062),(1544,117659959230487),(1556,128656685785135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088312 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x8dc15e80ad0e25 0x6d4349832b14c2 0xa6407e805d0096 0x1b3c0b5828480d7) (w 0x20ca03dc7670ebe 0x1fe01280cd00d6 0x2fa040c05d02a5 0x236c02a804900fe)) (q (w 0x15605e80010076 0x12602a88d50091 0x5202ac05d00ad 0x1fa441b808b02c6) (w 0x10040814015902a 0x15e03480a50e4a 0x64c17985d70c71 0x1f84392806909b2))) (q (q (w 0x15e4505816f0d1e 0x20a441e80fd110e 0x28203fc0bd0076 0x100c26e80790ade) (w 0xd1422b80690b42 0x3a4457870f0e4a 0x52c349868f0e62 0x208c40f88151416)) (q (w 0x205203cc2990536 0x22603c881f009a 0x1a4c03988af02d9 0x54039ca0b0296) (w 0x18a00ac03b00f2 0x48c1438069002e 0x51c34186cf0e4a 0x119c09b8713122e)))) (q (q (q (w 0xcac0404017846e 0x2204419801700c7 0x1e404480150fde 0x2f401d80251822) (w 0xec46d802500fe 0x64a03fc0bd0002 0x1c9403484d903da 0x282c0b7868f0fc2)) (q (w 0x252044c887107a 0x8ec45783d51656 0x52c022869301d2 0x207c40a88251416) (w 0x5605e80148117 0x16c133855f16d9 0x16e195823b02a6 0x20cc4418017008a))) (q (q (w 0x136400a87ef1102 0x22403c808b00ae 0xec46d80251822 0x1fc02480bd0002) (w 0x332024c00b002b 0x2f4000803b11b6 0x207c037806c80f3 0x12403c87ef1102)) (q (w 0x401d88db004a 0xb4022406f817a 0x229a03cc82503e6 0x227c0438045005a) (w 0x1384043802a80ff 0x1fc14c805709be 0x94024807901fa 0x2f4000803b11b6))))) (q (q (q (q (w 0xae03780150562 0xb8c00d838b04e1 0x15c022897f0476 0x21c00586c91106) (w 0x221c40f829901fa 0x54037802b1096 0x401d88db004a 0x2a405b4015817a)) (q (w 0x18c03a401b8232 0x14c430d86130916 0xae07e829910fe 0xec43f804d1069) (w 0x1644108299017a 0xa6407e802b0036 0x12605e803b1042 0x6c024800b00b1))) (q (q (w 0x208414c80fd0056 0x236c01280151122 0x5605e80010076 0x28a015c1b900f9) (w 0x37c06c812d012e 0x208c3f3805f0252 0x149440d8177102a 0x304401580bd0076)) (q (w 0x2f401d88db002a 0x312015c0250002 0x54408c80d90e22 0x206c01586b30093) (w 0x149401d88db004a 0x405e80151822 0x185403e805e8057 0x20f43fb889900da)))) (q (q (q (w 0x2042458242809b 0xa6400d829900d6 0x1a0c01e40598c3e 0x119c2b0817d0e26) (w 0xcac3498729046e 0x185414c80810096 0x16402f86150fd2 0x9402682990036)) (q (w 0x3044256803b11b6 0x40dc80bd002a 0x2c0c036404d8056 0x6202cc8990fee) (w 0x8412086190fd2 0x6c011853500ee 0xac02680590532 0x12b401d88db004a))) (q (q (w 0x405e80151822 0xafa005c00b0033 0x206c024800b010e 0x149401d88db004a) (w 0x405e80151822 0x21c27840218032 0x236c44c87f700da 0x10bc048402b8076)) (q (w 0x1d7c09086f509a6 0x1b340b086810e22 0x744ff828500a2 0x6c02b80230482) (w 0x236c012802b0532 0x5460884ad0076 0x641588001017a 0x251a005c00b0042)))))) (q (q (q (q (q (w 0x1402e80090302 0x1494307881b0b62 0x6614c80628013 0x48401e816500d1) (w 0x245c46186830e4a 0x119c2b080170e26 0x1200bc299046e 0x15c26c8c2900b6)) (q (w 0x219c3f580170032 0x10c14c804f095a 0x304400580090a4a 0x401d88db002a) (w 0x26e200bc025017a 0xd415b4019826a 0x15c26c80170032 0x10c004804f0532))) (q (q (w 0xec46d80250016 0x2f400a8c110a4a 0x100406740098002 0x15b404081890392) (w 0x1ec26980950baa 0x224414c801b106a 0x5e03280268017 0x2a00cc2990095)) (q (w 0x1a4c2928865002e 0x224414c801b0032 0x2c02385ca8017 0x2e44882990036) (w 0x1e7405987510651 0x13dc2b0808f01e2 0x17404080050656 0xa6400580710b62)))) (q (q (q (w 0x213c448882110ca 0x542928c110012 0x401d88db004a 0x1a004c1c1017a) (w 0x2582005c0090a3a 0x115c20080670352 0x464496871101fe 0x221c07d800111b6)) (q (w 0x10410e85210066 0x2400580390a3a 0x5a40964015804a 0x4e3078013103e) (w 0x230c1168083030d 0x15b40ae809d037e 0x30a4002823b04ce 0x148400982990036))) (q (q (w 0x17cc28e8041043a 0x940058039002a 0x2405e80011822 0xa64017801a8027) (w 0x3044009818b031a 0xe400a85f30002 0x104290800b043a 0x9405e80090a3a)) (q (w 0x13740af80a08013 0xf5422b80690806 0x22bc3878725068a 0x1a4c347891501d2) (w 0x187c2f98a0b0296 0x1f41d580548017 0x2a009c0090f6a 0x1edc29287bb1822))))) (q (q (q (q (w 0x1f143dc80250026 0x1ec402087bd0002 0x2e00480bd010e 0x62c06b8b110d35) (w 0x14a2005c0410016 0x4e1d580bd000e 0x1ea406181a50f0d 0x5c40be83df000a)) (q (w 0x17cc024805300c2 0x5600087af0f8a 0x1ea41ef803f0f0d 0x1a3c392817d00c2) (w 0x1f1400a813f002e 0x7043e380010f5e 0x4c28e87bd1822 0x405e87b9004a))) (q (q (w 0x27a009c0090016 0x4cc3d880370d5e 0x60c5058459003e 0x1c944618917030e) (w 0x562d0872d0e5e 0x540c580f50d35 0x1eec60881110f52 0x1edc29085250f7a)) (q (w 0x1ebc00587c70026 0x1f142f980250002 0x2e05e80090f72 0x14743db80490f79) (w 0x3a009c7bb0a4a 0x2bc2588b650352 0x52400f8b330f52 0x1ec438881330276)))) (q (q (q (w 0x46409680d901d6 0x17cc0128617035a 0x2c3e087b90f8a 0x460880090f5e) (w 0x21c25c400f817a 0x3c0094015810a 0x1f142f980251822 0x2c00a80010f72)) (q (w 0x1ca007c0bd0012 0xbcc3d882ff052a 0x8ec3e285f3010e 0x4443d48c11008a) (w 0x1ee401285210f7a 0x1edc29287bb017a 0x2c3e0800f0b5a 0x4e00480010f5e))) (q (q (w 0xb43978aff0f61 0x304400987c70b42 0x149429087bb0f7a 0x3c2d680450f6e) (w 0x2c3e08025017a 0x772007c0010012 0xa5459983010802 0x9408c801b0e22)) (q (w 0x1ebc3dc87c50be6 0x62c004800b002a 0x2f40008c11001e 0x4c06180448027) (w 0x62c004800b0f82 0x20fa004c099001e 0x2e444882b164a 0x30a007cac90011))))))) (q (q (q (w 0x42009c009035e 0x29dc19e89bd0062 0x4602e80f106fe 0x2db40c082f109a1) (w 0x2411d83c10022 0x3400480030372 0x243aa8002801b 0x81c014400d801a)) (q (w 0x1d5400680090006 0xe0048003001e 0x2400080bd031d 0x6ec3e6400d8006) (w 0x5e4530893b102a 0x464496800b038e 0x2f409e800d04d6 0xc28e80410002))) (q (q (w 0x1c614400b801e 0x148428e8013000a 0x2e00580078006 0x2c004868b0005) (w 0x2d459781ea8017 0x1456482a9038e 0x1c29080090026 0x10428e826b0bee)) (q (w 0x2f42e681070006 0x160c0058001031a 0x5818b0012 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h57 h79 h86 h90 h95 h96 h115 h120 h123 h125
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088312 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1083 18),Z2064,Z3094⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z4125,(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,Z1361,Z2240,Z3437⟩,⟨(R u15 Z525 15),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2363,Z3691⟩,⟨(R (R u15 Z746 15) u47 47),Z1898,Z2716,Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u31 31),(R u34 Z2122 34),Z3194⟩,⟨⟨Z323,Z4161,Z323,Z323⟩,(R u90 Z1424 90),Z2268,Z3493⟩,⟨Z588,(R u98 Z1732 98),(R u127 (R u111 Z2416 111) 127),Z3745⟩,⟨Z814,(R u98 Z1937 98),(R Z2779 u56 56),Z3913⟩⟩,⟨⟨⟨Z185,Z4079,Z185,Z185⟩,Z1235,Z2166,(R u63 Z3237 63)⟩,⟨Z405,(R Z1469 u31 31),(R Z2299 u47 47),Z3560⟩,⟨Z628,Z1794,(R u111 Z2465 111),Z3805⟩,⟨Z922,(R Z1979 u47 47),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u90 (R u82 Z1322 82) 90),Z2205,Z3333⟩,⟨(R u65 Z452 65),(R (R Z1526 u26 26) u32 32),Z2333,Z3613⟩,⟨(R Z668 u79 79),(R u98 Z1840 98),(R u115 Z2630 115),Z3860⟩,⟨Z1023,Z2026,(R u90 Z2995 90),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1095 18),(R Z2088 u57 57),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z305 15),Z4132,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1367 u31 31),Z2253,Z3452⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),Z2368,Z3706⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1903,Z2724,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2132 34),Z3199⟩,⟨Z342,(R u96 (R u90 Z1432 90) 96),Z2273,Z3505⟩,⟨Z612,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u111 (R Z2430 u79 79) 111),Z3760⟩,⟨(R u96 Z819 96),(R u98 Z1948 98),(R u120 Z2793 120),Z3918⟩⟩,⟨⟨⟨Z194,Z4083,Z194,Z194⟩,(R u90 Z1262 90),Z2178,(R u63 Z3265 63)⟩,⟨(R u1 Z414 1),Z1478,(R u111 Z2304 111),Z3575⟩,⟨(R u15 Z633 15),(R u34 Z1803 34),Z2476,Z3813⟩,⟨Z960,(R Z1984 u47 47),Z2948,Z3941⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4109,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u90 (R u82 Z1329 82) 90),(R Z2220 u123 123),Z3341⟩,⟨Z486,(R u90 Z1532 90),Z2339,Z3635⟩,⟨Z693,Z1855,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3866⟩,⟨Z1039,(R u120 Z2040 120),Z3003,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4032,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1136,Z2097,(R u63 Z3126 63)⟩,⟨⟨Z310,Z4139,Z310,Z310⟩,(R (R Z1392 u95 95) u123 123),Z2257,Z3462⟩,⟨Z548,(R u98 (R u65 Z1689 65) 98),Z2374,Z3722⟩,⟨(R u15 Z781 15),(R u34 Z1911 34),(R (R Z2747 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u98 Z2145 98),Z3222⟩,⟨(R Z351 u79 79),Z1447,Z2283,Z3538⟩,⟨Z617,(R Z1769 u51 51),Z2450,Z3765⟩,⟨(R u96 Z823 96),Z1962,(R u63 Z2826 63),Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4093,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u90 Z1268 90),Z2186,Z3317⟩,⟨(R u1 Z423 1),(R (R Z1495 u95 95) u125 125),(R u111 Z2313 111),Z3589⟩,⟨Z643,(R u34 Z1815 34),(R u115 Z2525 115),Z3823⟩,⟨(R (R Z964 u81 81) u84 84),(R u111 Z2002 111),(R (R Z2961 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨Z249,Z4114,Z249,Z249⟩,(R u90 Z1337 90),Z2227,Z3380⟩,⟨(R u90 Z504 90),(R u96 (R u90 Z1539 90) 96),Z2344,Z3642⟩,⟨Z713,Z1872,(R u120 (R u115 Z2678 115) 120),Z3874⟩,⟨Z1064,(R u120 Z2051 120),(R Z3012 u114 114),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1148,Z2109,(R u63 Z3139 63)⟩,⟨⟨(R u15 Z317 15),Z4149,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1404,Z2262,Z3467⟩,⟨Z565,(R u34 Z1720 34),Z2378,Z3737⟩,⟨Z788,(R u34 Z1922 34),Z2753,Z3907⟩⟩,⟨⟨⟨Z146,Z4060,Z146,Z146⟩,(R u96 Z1216 96),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z377,Z1456,Z2295,Z3543⟩,⟨(R u15 Z621 15),(R u115 Z1782 115),(R Z2459 u47 47),Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),Z1970,(R u120 Z2901 120),Z3929⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4099,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1277,(R Z2195 u47 47),Z3323⟩,⟨(R u65 Z446 65),Z1500,Z2329,Z3595⟩,⟨Z663,(R u98 Z1829 98),(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨(R u18 Z981 18),Z2015,(R (R Z2989 u26 26) u57 57),Z3952⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4121 u57 57),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1349,Z2232,Z3412⟩,⟨(R u15 Z518 15),(R u96 Z1644 96),Z2355,Z3682⟩,⟨Z723,Z1886,Z2700,Z3881⟩,⟨(R (R Z1071 u81 81) u86 86),Z2055,Z3071,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4022,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1087 18),Z2065,Z3096⟩,⟨⟨Z300,Z4128,Z300,Z300⟩,(R Z1363 u31 31),Z2241,Z3439⟩,⟨(R u15 Z529 15),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2364,Z3697⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1899,Z2720,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1155 u31 31),(R u34 Z2125 34),Z3196⟩,⟨⟨Z329,(R Z4165 u57 57),Z329,Z329⟩,(R u96 Z1426 96),Z2269,Z3495⟩,⟨Z590,(R u98 Z1735 98),(R u127 (R u111 Z2420 111) 127),Z3756⟩,⟨(R u96 Z815 96),(R u98 Z1938 98),(R u120 Z2781 120),(R Z3915 u57 57)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4080,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1247,Z2170,(R u63 Z3238 63)⟩,⟨Z406,(R Z1470 u31 31),(R Z2300 u47 47),Z3561⟩,⟨(R u15 Z630 15),Z1799,(R u111 Z2466 111),Z3806⟩,⟨Z934,(R Z1980 u47 47),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3937 u57 57)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u90 (R u82 Z1323 82) 90),(R u111 Z2207 111),Z3335⟩,⟨Z459,(R u96 (R u90 Z1527 90) 96),Z2335,Z3620⟩,⟨Z671,Z1850,(R u115 Z2636 115),Z3861⟩,⟨Z1025,Z2029,Z2997,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1100,(R Z2089 u57 57),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z307,Z4133,Z307,Z307⟩,(R Z1388 u95 95),Z2254,Z3456⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),Z2369,Z3716⟩,⟨Z777,Z1905,Z2726,Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3200⟩,⟨Z345,(R u96 (R u90 Z1433 90) 96),Z2275,Z3525⟩,⟨Z613,Z1746,Z2435,Z3762⟩,⟨(R u96 Z820 96),Z1958,(R (R Z2804 u86 86) u114 114),Z3920⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4084,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u90 Z1264 90),Z2179,(R u63 Z3267 63)⟩,⟨(R u1 Z415 1),Z1479,(R u111 Z2306 111),Z3577⟩,⟨(R u15 Z634 15),(R u34 Z1810 34),(R Z2487 u128 128),Z3816⟩,⟨(R u115 Z961 115),(R u111 Z1989 111),Z2958,Z3943⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4111 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 (R u82 Z1331 82) 90),Z2223,Z3357⟩,⟨(R u90 Z495 90),(R u90 Z1533 90),Z2341,Z3637⟩,⟨Z694,Z1866,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3868⟩,⟨Z1043,(R u120 Z2043 120),(R u90 Z3004 90),Z3993⟩⟩⟩,⟨⟨⟨⟨Z88,Z4033,Z88,Z88⟩,Z1141,Z2100,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z314 15),Z4140,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3463⟩,⟨Z554,(R u98 (R u65 Z1692 65) 98),Z2375,Z3724⟩,⟨(R u15 Z782 15),(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1185,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z353,Z1452,Z2285,Z3539⟩,⟨Z618,(R Z1770 u51 51),(R Z2456 u47 47),Z3773⟩,⟨(R Z825 u79 79),Z1964,(R (R Z2829 u51 51) u56 56),Z3926⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4094,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u90 Z1271 90),Z2190,Z3318⟩,⟨(R u1 Z424 1),(R (R Z1496 u95 95) u125 125),(R u111 Z2315 111),Z3591⟩,⟨Z650,(R u98 Z1826 98),(R (R Z2539 u81 81) u114 114),Z3830⟩,⟨(R u18 Z971 18),(R Z2007 u119 119),(R (R Z2964 u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨Z261,Z4115,Z261,Z261⟩,Z1341,Z2228,Z3385⟩,⟨Z512,(R u96 Z1542 96),Z2345,Z3644⟩,⟨Z720,Z1875,(R u120 (R u115 Z2679 115) 120),Z3875⟩,⟨Z1065,Z2052,(R u63 Z3024 63),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1150 u31 31),Z2112,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z318 15),Z4151,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1414,Z2265,Z3488⟩,⟨Z572,(R u34 Z1723 34),Z2379,Z3738⟩,⟨Z790,(R u34 Z1924 34),Z2761,Z3908⟩⟩,⟨⟨⟨Z158,(R Z4062 u57 57),Z158,Z158⟩,(R u120 (R u96 Z1217 96) 120),(R u98 Z2157 98),(R u63 Z3232 63)⟩,⟨Z378,Z1457,Z2296,Z3547⟩,⟨(R u15 Z622 15),(R u115 Z1789 115),(R Z2460 u47 47),Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,(R u120 Z2904 120),Z3930⟩⟩,⟨⟨⟨Z218,Z4100,Z218,Z218⟩,Z1280,(R Z2196 u47 47),Z3325⟩,⟨(R u65 Z447 65),Z1508,Z2330,Z3596⟩,⟨Z664,(R u98 Z1836 98),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R u18 Z983 18),Z2016,(R (R Z2990 u26 26) u57 57),Z3953⟩⟩,⟨⟨⟨Z275,Z4122,Z275,Z275⟩,Z1355,Z2233,Z3420⟩,⟨(R u15 Z519 15),(R u96 Z1646 96),Z2358,Z3684⟩,⟨(R u15 Z726 15),Z1888,Z2703,Z3882⟩,⟨(R (R Z1072 u81 81) u86 86),(R u120 Z2056 120),Z3074,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4023,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),Z2068,Z3111⟩,⟨⟨(R u15 Z302 15),(R Z4130 u57 57),(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1364 u31 31),Z2242,Z3445⟩,⟨(R u15 Z530 15),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2365,Z3703⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1900,Z2721,Z3891⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1156,(R u34 Z2126 34),Z3197⟩,⟨⟨Z332,(R Z4166 u57 57),Z332,Z332⟩,(R u96 Z1427 96),Z2270,Z3496⟩,⟨Z598,(R u98 Z1736 98),(R u127 (R u111 Z2422 111) 127),Z3758⟩,⟨(R u96 Z817 96),(R u98 Z1942 98),(R u120 Z2782 120),Z3916⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4081,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R Z1259 u26 26) u57 57),Z2173,(R u63 Z3241 63)⟩,⟨(R u1 Z408 1),(R Z1471 u31 31),(R Z2302 u47 47),Z3572⟩,⟨(R u15 Z631 15),(R u34 Z1800 34),(R u111 Z2468 111),Z3808⟩,⟨(R Z940 u51 51),(R Z1982 u47 47),Z2946,Z3938⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u90 (R u82 Z1325 82) 90),(R u111 Z2209 111),Z3337⟩,⟨Z472,(R u96 Z1529 96),Z2336,Z3632⟩,⟨Z678,Z1852,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3863⟩,⟨Z1037,(R Z2034 u56 56),(R u90 Z2998 90),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4029,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u15 Z308 15),Z4136,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1389 u95 95) u123 123),Z2255,Z3458⟩,⟨Z546,(R u34 (R u1 Z1668 1) 34),Z2370,Z3718⟩,⟨(R u15 Z778 15),(R u34 Z1906 34),Z2733,Z3900⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2135 34),Z3201⟩,⟨(R Z348 u79 79),(R u90 Z1436 90),Z2276,Z3527⟩,⟨Z614,Z1751,Z2446,Z3763⟩,⟨Z821,Z1959,(R u63 Z2820 63),Z3922⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4085,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u90 Z1265 90),Z2180,(R u63 Z3270 63)⟩,⟨(R u1 Z417 1),Z1481,Z2307,Z3578⟩,⟨Z637,(R u34 Z1811 34),Z2488,Z3817⟩,⟨(R u115 Z962 115),(R u111 Z1993 111),(R (R Z2959 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,(R u90 (R u82 Z1332 82) 90),Z2224,Z3366⟩,⟨(R u90 Z497 90),Z1536,Z2342,Z3639⟩,⟨Z695,Z1867,Z2647,Z3871⟩,⟨Z1046,(R u120 Z2045 120),(R u90 Z3007 90),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4034,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1142,Z2102,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z315 15),Z4143,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1394,Z2259,Z3464⟩,⟨(R Z560 u79 79),(R u98 (R u65 Z1694 65) 98),Z2376,Z3733⟩,⟨(R u15 Z784 15),(R u34 Z1917 34),(R (R Z2750 u119 119) u125 125),Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z366,Z1453,Z2286,Z3540⟩,⟨(R u15 Z619 15),(R u115 Z1778 115),(R Z2457 u47 47),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),Z1965,(R u120 Z2897 120),Z3927⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4097 u57 57),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1273,(R Z2191 u47 47),Z3319⟩,⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),(R u111 Z2317 111),Z3593⟩,⟨Z652,(R u98 Z1827 98),(R u34 (R u18 Z2551 18) 34),Z3842⟩,⟨(R u18 Z972 18),Z2011,Z2965,Z3950⟩⟩,⟨⟨⟨Z262,Z4116,Z262,Z262⟩,Z1343,Z2229,Z3395⟩,⟨(R u15 Z513 15),(R u90 Z1545 90),Z2350,Z3661⟩,⟨Z721,Z1877,(R u115 Z2681 115),Z3879⟩,⟨Z1069,(R u120 Z2053 120),(R u63 Z3025 63),(R Z4011 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1151 u31 31),Z2117,(R Z3149 u57 57)⟩,⟨⟨Z319,(R Z4159 u57 57),Z319,Z319⟩,(R u96 (R u90 Z1421 90) 96),Z2266,Z3489⟩,⟨Z584,(R u34 (R Z1729 u2 2) 34),(R u127 (R u111 Z2411 111) 127),Z3739⟩,⟨Z792,(R u98 Z1932 98),Z2762,Z3909⟩⟩,⟨⟨⟨Z159,Z4063,Z159,Z159⟩,(R u120 Z1218 120),(R u98 Z2160 98),(R u63 Z3233 63)⟩,⟨Z401,Z1466,(R Z2297 u47 47),Z3553⟩,⟨Z624,(R u115 Z1791 115),(R u111 Z2462 111),Z3801⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z1974,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4101,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 (R u82 Z1316 82) 90),(R u111 Z2197 111),Z3327⟩,⟨(R u65 Z449 65),Z1509,Z2331,Z3602⟩,⟨(R Z666 u79 79),(R u98 Z1837 98),(R u115 Z2623 115),Z3854⟩,⟨(R u18 Z985 18),Z2018,Z2992,Z3956⟩⟩,⟨⟨⟨Z288,Z4123,Z288,Z288⟩,Z1356,Z2235,Z3432⟩,⟨Z522,(R u96 Z1649 96),Z2361,Z3686⟩,⟨(R u15 Z729 15),Z1892,Z2704,Z3883⟩,⟨(R (R Z1074 u81 81) u86 86),(R u120 Z2057 120),Z3092,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4024,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),Z2077,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z304,Z4131,Z304,Z304⟩,(R Z1366 u31 31),Z2252,Z3449⟩,⟨(R u15 Z531 15),(R (R u96 Z1658 96) u128 128),Z2367,Z3704⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1901,Z2722,Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4047 u57 57),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1161,(R u34 Z2131 34),Z3198⟩,⟨⟨Z336,Z4167,Z336,Z336⟩,Z1430,Z2271,Z3500⟩,⟨Z604,(R u98 Z1739 98),(R u127 (R u111 Z2425 111) 127),Z3759⟩,⟨Z818,(R u98 Z1943 98),Z2787,Z3917⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4082,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R (R Z1260 u26 26) u57 57),Z2174,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨(R u1 Z411 1),(R Z1473 u31 31),(R u111 Z2303 111),Z3574⟩,⟨(R u15 Z632 15),(R u34 Z1802 34),(R u111 Z2470 111),Z3809⟩,⟨(R Z941 u51 51),(R Z1983 u47 47),Z2947,Z3939⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4106,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 (R u82 Z1328 82) 90),(R u111 Z2214 111),Z3339⟩,⟨(R (R Z484 u2 2) u26 26),(R u96 Z1530 96),Z2338,Z3633⟩,⟨Z681,Z1854,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3864⟩,⟨Z1038,(R Z2037 u56 56),(R u90 Z3001 90),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4031 u57 57),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1133,Z2096,(R Z3123 u128 128)⟩,⟨⟨(R u15 Z309 15),(R Z4138 u57 57),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1390 u95 95) u123 123),Z2256,Z3460⟩,⟨Z547,(R u34 (R u1 Z1669 1) 34),Z2371,Z3719⟩,⟨(R u15 Z779 15),(R u34 Z1910 34),Z2736,Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4053,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3220⟩,⟨(R Z350 u79 79),(R u96 Z1439 96),Z2282,Z3536⟩,⟨Z615,Z1764,Z2448,Z3764⟩,⟨(R u96 Z822 96),Z1961,(R u63 Z2821 63),Z3923⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4086,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u90 Z1267 90),Z2185,(R (R Z3290 u32 32) u56 56)⟩,⟨(R u1 Z421 1),Z1490,Z2309,Z3579⟩,⟨Z638,(R u34 Z1812 34),(R (R Z2512 u51 51) u57 57),Z3821⟩,⟨(R u115 Z963 115),(R u111 Z1999 111),(R (R Z2960 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨Z247,Z4113,Z247,Z247⟩,(R u90 (R u82 Z1334 82) 90),Z2226,Z3375⟩,⟨Z498,(R u96 (R u90 Z1538 90) 96),Z2343,Z3641⟩,⟨Z701,Z1868,(R (R Z2670 u51 51) u56 56),Z3873⟩,⟨Z1063,(R u120 Z2047 120),(R u90 Z3010 90),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1145,Z2106,(R u63 Z3138 63)⟩,⟨⟨Z316,(R Z4147 u57 57),Z316,Z316⟩,Z1403,Z2261,Z3465⟩,⟨(R Z564 u79 79),(R u98 (R u65 Z1695 65) 98),Z2377,Z3735⟩,⟨(R u15 Z786 15),(R u34 Z1918 34),(R (R Z2752 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1208 u32 32) u56 56),(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z375,Z1455,Z2294,Z3542⟩,⟨(R u15 Z620 15),(R u115 Z1780 115),(R Z2458 u47 47),Z3794⟩,⟨(R u18 (R u1 Z836 1) 18),Z1968,(R u120 Z2898 120),Z3928⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4098 u57 57),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1274,(R Z2193 u47 47),Z3321⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),(R Z2327 u125 125),Z3594⟩,⟨Z654,(R u98 Z1828 98),(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨(R u18 Z973 18),Z2013,Z2977,Z3951⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4119,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1344,Z2230,Z3399⟩,⟨(R u15 Z517 15),(R u96 Z1643 96),Z2354,Z3680⟩,⟨Z722,Z1881,(R u120 Z2690 120),Z3880⟩,⟨(R (R Z1070 u81 81) u86 86),(R u120 Z2054 120),(R u63 Z3037 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1153 u31 31),(R u34 Z2119 34),Z3177⟩,⟨⟨(R u15 Z320 15),Z4160,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u90 Z1423 90),Z2267,Z3491⟩,⟨Z587,(R u98 Z1730 98),(R u127 (R u111 Z2414 111) 127),Z3741⟩,⟨Z795,(R u98 Z1936 98),(R Z2776 u56 56),Z3910⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4064,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u120 (R u96 Z1228 96) 120),(R u98 Z2163 98),(R u63 Z3234 63)⟩,⟨Z403,(R Z1468 u31 31),(R Z2298 u47 47),Z3559⟩,⟨Z626,(R u115 Z1792 115),(R u111 Z2463 111),Z3803⟩,⟨Z917,Z1977,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3932⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4102,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 (R u82 Z1319 82) 90),Z2198,Z3328⟩,⟨(R u65 Z450 65),Z1510,Z2332,Z3603⟩,⟨(R Z667 u79 79),(R u98 Z1839 98),(R u115 Z2624 115),Z3858⟩,⟨(R u18 Z986 18),Z2020,Z2994,(R Z3958 u57 57)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4124,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1357,Z2236,Z3434⟩,⟨(R u15 Z524 15),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2362,Z3688⟩,⟨(R u15 Z735 15),Z1894,Z2710,Z3884⟩,⟨(R u18 Z1082 18),Z2059,Z3093,Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
