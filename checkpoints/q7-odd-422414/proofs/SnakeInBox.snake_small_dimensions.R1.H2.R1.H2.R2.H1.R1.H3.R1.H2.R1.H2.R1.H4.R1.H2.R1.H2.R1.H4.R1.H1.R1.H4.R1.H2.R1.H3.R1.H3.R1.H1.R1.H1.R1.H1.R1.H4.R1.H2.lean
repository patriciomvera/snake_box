import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s420942 : Store4 := (node (node (node (node (node (lf 1138823) (lf 991349) (lf 1138823) (lf 1138823)) (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 499741) (lf 66526963769431)) (node (node (lf 13624369291) (lf 208914994659388) (lf 13624369291) (lf 13624369291)) (node (lf 15906250925) (lf 1277980) (lf 15906250925) (lf 15906250925)) (lf 7047028807) (lf 761885)) (node (node (lf 14161240211) (lf 3342661) (lf 14161240211) (lf 14161240211)) (lf 16174686353) (lf 1504246261309063182) (lf 15503769766)) (node (node (lf 85837127663781805736280084) (lf 3408231) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12349489302) (lf 696403) (lf 892973))) (node (node (node (lf 10134610055) (lf 1693419988130267192) (lf 10134610055) (lf 10134610055)) (node (lf 12416589993) (lf 3449251) (lf 12416589993) (lf 12416589993)) (lf 499745) (lf 136903762043081)) (node (node (lf 9731956875) (lf 3547567) (lf 9731956875) (lf 9731956875)) (node (lf 11476983951) (lf 1884262) (lf 11476983951) (lf 11476983951)) (lf 15638077641) (lf 53332287299617)) (node (node (lf 10268893319) (lf 3359063) (lf 10268893319) (lf 10268893319)) (lf 1466515) (lf 114363102445710) (lf 66528037642281)) (node (node (lf 53328528777233) (lf 3359083) (lf 53328528777233) (lf 53328528777233)) (lf 8120639513) (lf 14564368595) (lf 1657386792527921200))) (node (node (node (lf 13355901063) (lf 136905641238713) (lf 13355901063) (lf 13355901063)) (node (lf 163830185680906) (lf 3391869) (lf 163830185680906) (lf 163830185680906)) (lf 178126521466952) (lf 136904298930329)) (node (node (lf 13892722831) (lf 3162411) (lf 13892722831) (lf 13892722831)) (lf 11812520078) (lf 647243) (lf 12986944727638820388896)) (node (node (lf 963853893275631750) (lf 3359067) (lf 963853893275631750) (lf 963853893275631750)) (lf 12685090997) (lf 53331750412305) (lf 1080992019110232232)) (node (node (lf 160532187676712) (lf 3408241) (lf 160532187676712) (lf 160532187676712)) (lf 16711622825) (lf 1540279456911376406) (lf 132506789224625))) (node (node (node (lf 9597722763) (lf 136905573990584) (lf 9597722763) (lf 9597722763)) (node (lf 3020251149) (lf 3539325) (lf 3020251149) (lf 3020251149)) (lf 1630279) (lf 190221686226970)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 14027432139) (lf 1612345848116297766)) (node (node (lf 1269787) (lf 3440993) (lf 1269787) (lf 1269787)) (lf 12416508055) (lf 123709085573265) (lf 199018853187626)) (node (node (lf 1368103) (lf 3506545) (lf 1368103) (lf 1368103)) (lf 1466539) (lf 118761685926038) (lf 203417436569682)))) (node (node (node (node (lf 1204359) (lf 8121131093) (lf 1204359) (lf 1204359)) (node (lf 1892519) (lf 3375481) (lf 1892519) (lf 1892519)) (lf 12685058205) (lf 66526426882073)) (node (node (lf 13624500363) (lf 208914457788476) (lf 13624500363) (lf 13624500363)) (node (lf 15906349229) (lf 1687630) (lf 15906349229) (lf 15906349229)) (lf 14564270279) (lf 6510321693)) (node (node (lf 954862087519248530) (lf 3359055) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 1504246261309030414) (lf 1908841)) (node (node (lf 85837127663781805736280076) (lf 3424615) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12349390998) (lf 712787) (lf 132507057627309))) (node (node (node (lf 11208351879) (lf 1693419988130136120) (lf 11208351879) (lf 11208351879)) (node (lf 15637815465) (lf 3473785) (lf 15637815465) (lf 15637815465)) (lf 466993) (lf 136903762043033)) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 96768433111182) (lf 1966192) (lf 96768433111182) (lf 96768433111182)) (lf 15638143177) (lf 1585320401323098144)) (node (node (lf 14429659287) (lf 3408215) (lf 14429659287) (lf 14429659287)) (lf 1482805) (lf 113813011087502) (lf 136905372803303)) (node (node (lf 6509830173) (lf 3391851) (lf 6509830173) (lf 6509830173)) (lf 12416622745) (lf 16443416787) (lf 1657386792527724592))) (node (node (node (lf 900812294115631238) (lf 136904835801273) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1417387) (lf 3416479) (lf 1417387) (lf 1417387)) (lf 1745097) (lf 6241804363)) (node (node (lf 13892706443) (lf 3244331) (lf 13892706443) (lf 13892706443)) (lf 11409866894) (lf 6241755211) (lf 123709823844560)) (node (node (lf 1253401) (lf 3490139) (lf 1253401) (lf 1253401)) (lf 16443187381) (lf 62127843434513) (lf 1117020816129196200)) (node (node (lf 1482921) (lf 3441009) (lf 1482921) (lf 1482921)) (lf 16711622809) (lf 1540278906820018198) (lf 132506990739632))) (node (node (node (lf 10403029131) (lf 136904768684216) (lf 10403029131) (lf 10403029131)) (node (lf 11879686315) (lf 3383707) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 1810525)) (node (node (lf 12013707411) (lf 3522881) (lf 12013707411) (lf 12013707411)) (lf 16174686381) (lf 14027432077) (lf 1612345848116068390)) (node (node (lf 10537361555) (lf 3490145) (lf 10537361555) (lf 10537361555)) (lf 12013854871) (lf 132506252353741) (lf 199018181902378)) (node (node (lf 1384615) (lf 3359091) (lf 1384615) (lf 1384615)) (lf 103366039781530) (lf 118761685827734) (lf 203417436569650)))) (node (node (node (node (lf 1204363) (lf 136905641074869) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 3408249) (lf 12416524455) (lf 12416524455)) (lf 12684992669) (lf 66526426767385)) (node (node (lf 918820095555379338) (lf 3449251) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8707709976289488486540) (lf 1753174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15638012103) (lf 123160135106716)) (node (node (lf 1237015) (lf 3440975) (lf 1237015) (lf 1237015)) (lf 168228769128466) (lf 114363102478534) (lf 66528037642343)) (node (node (lf 2214830105) (lf 3457383) (lf 2214830105) (lf 2214830105)) (lf 11946737814) (lf 14228807826) (lf 1974385))) (node (node (node (lf 13355835527) (lf 1693419987324829752) (lf 13355835527) (lf 13355835527)) (node (lf 15637881001) (lf 3187075) (lf 15637881001) (lf 15637881001)) (lf 401441) (lf 136904298930389)) (node (node (lf 9731956871) (lf 3522845) (lf 9731956871) (lf 9731956871)) (node (lf 11812552870) (lf 2031736) (lf 11812552870) (lf 11812552870)) (lf 1663051) (lf 1585320401323032608)) (node (node (lf 14429642899) (lf 3424599) (lf 14429642899) (lf 14429642899)) (lf 12148170901) (lf 1712209) (lf 136904835915945)) (node (node (lf 6509830161) (lf 3457387) (lf 6509830161) (lf 6509830161)) (lf 16711622837) (lf 16443449557) (lf 1657386792259289136))) (node (node (node (lf 1138699) (lf 136905574121688) (lf 1138699) (lf 1138699)) (node (lf 1400971) (lf 3441021) (lf 1400971) (lf 1400971)) (lf 1745101) (lf 190221686292554)) (node (node (lf 13892706439) (lf 3326251) (lf 13892706439) (lf 13892706439)) (lf 1450033) (lf 5167996941) (lf 843875)) (node (node (lf 7969822190145161576596) (lf 3375457) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443220149) (lf 62128917192721) (lf 1117024664621220008)) (node (node (lf 1482925) (lf 3457393) (lf 1482925) (lf 1482925)) (lf 1116994424494424216) (lf 119311441649815) (lf 132506990543024))) (node (node (node (lf 10403045515) (lf 208914994790492) (lf 10403045515) (lf 10403045515)) (node (lf 12684992683) (lf 1179664) (lf 12684992683) (lf 12684992683)) (lf 1035941177416278150) (lf 794717)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (lf 11879653521) (lf 8707854109071898132620) (lf 1612345298024710182)) (node (node (lf 10537361547) (lf 3514795) (lf 10537361547) (lf 10537361547)) (lf 101167016493206) (lf 132506252353737) (lf 1941613)) (node (node (lf 11342766215) (lf 3391859) (lf 11342766215) (lf 11342766215)) (lf 1548349) (lf 118211594469526) (lf 203416228479026)))) (node (node (node (node (lf 9799024774) (lf 16443408564) (lf 9799024774) (lf 9799024774)) (node (lf 15637749927) (lf 3424633) (lf 15637749927) (lf 15637749927)) (lf 499761) (lf 136904298930391)) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 11879637135) (lf 1835104) (lf 11879637135) (lf 11879637135)) (lf 14564335817) (lf 123160135041180)) (node (node (lf 10268893331) (lf 3490127) (lf 10268893331) (lf 10268893331)) (lf 1482931) (lf 114363102478478) (lf 66527500755017)) (node (node (lf 2214830097) (lf 3506535) (lf 2214830097) (lf 2214830097)) (lf 1515577) (lf 5704933397) (lf 1657386792527921232))) (node (node (node (lf 11208417415) (lf 136905641238745) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 1441184869865881632) (lf 136904298930377)) (node (node (lf 113809185431687) (lf 3178789) (lf 113809185431687) (lf 113809185431687)) (lf 11812552846) (lf 630859) (lf 1585320401054597152)) (node (node (lf 14429642887) (lf 3473751) (lf 14429642887) (lf 14429642887)) (lf 16443154611) (lf 62128917192783) (lf 136905372803273)) (node (node (lf 123156108116112) (lf 3375473) (lf 123156108116112) (lf 123156108116112)) (lf 12416524441) (lf 1540279456911474710) (lf 132507057856689))) (node (node (node (lf 5033517067) (lf 136905574121656) (lf 5033517067) (lf 5033517067)) (node (lf 4094009387) (lf 3506557) (lf 4094009387) (lf 4094009387)) (lf 14228750536) (lf 190221686292506)) (node (node (lf 114908697059469) (lf 3326259) (lf 114908697059469) (lf 114908697059469)) (lf 7583703057) (lf 7315628109) (lf 1612345848116297798)) (node (node (lf 7969822190145161576584) (lf 3408225) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416606375) (lf 132506252353743) (lf 199018853187658)) (node (node (lf 12081004712) (lf 3482023) (lf 12081004712) (lf 12081004712)) (lf 1548467) (lf 118761685926086) (lf 132506722107568))) (node (node (node (lf 11476787339) (lf 208914994790460) (lf 11476787339) (lf 11476787339)) (node (lf 12685025453) (lf 1245208) (lf 12685025453) (lf 12685025453)) (lf 1035945575462789254) (lf 6510321693)) (node (node (lf 14161207443) (lf 3227973) (lf 14161207443) (lf 14161207443)) (lf 16174686377) (lf 1504246261309063238) (lf 15571148966)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (lf 12349489318) (lf 1728595) (lf 925805)) (node (node (lf 11342766215) (lf 3473779) (lf 11342766215) (lf 11342766215)) (lf 499765) (lf 1777753) (lf 2007157)))))
set_option maxRecDepth 65536 in
private def p420942 : Prog := (q (q (q (q (q (q (q (q (w 0x97a157c127022d 0x89c145425f8536 0x8ea145c2650412 0xa2413942298452) (w 0x8ee10481ed050e 0x6e2132c22704c9 0x4e415742738516 0xa6c13741398292)) (q (w 0x12404080e28517 0x4e609c814a8093 0x95a157c083037d 0x96a158c2910526) (w 0x97412342b384ba 0xad614d8250848f 0xad414742b784aa 0x936144824c8573))) (q (q (w 0xa42124c29b0491 0xcc05942918526 0x7405942bb812a 0x95414d8242857b) (w 0xb06132824e857f 0x2ca122c2890489 0x47c01182898106 0x8e0198149028e)) (q (w 0x10a08fc2bb000d 0x2540574043819a 0x4a40e940cd8066 0x3820a4c1f503e6) (w 0x9d2023c0470192 0xa6c13441d3844e 0x9a614d827a844f 0x9ba13ac227051d)))) (q (q (q (w 0xa0c106427b84d2 0x88411282948537 0x8041564225850e 0xa56149827c850f) (w 0xaee0fd82690505 0x9f613e829304c1 0x882138c29104e1 0xa2c12142c38402)) (q (w 0x9b613b826c8487 0x27604e809f015d 0x88a135c29304d5 0x48c08e427783be) (w 0x7ae0ef81ea8247 0x45a145c01d028d 0x34c103418f831e 0x742069c2150436))) (q (q (w 0x85610a8219011a 0x88a149c08b0435 0x45a115c22b051e 0x4540d3415d82ba) (w 0x97413c4115834a 0x6541158250834b 0x8ae0ef81d6834f 0x5720c7c18d031d)) (q (w 0x84145415b82b6 0x6960d2825a82bb 0x5e2120c2410221 0x88a128c1770022) (w 0x6ac12d825d052e 0x94408e817684b7 0x4640bf817684a3 0x964126816e84f3))))) (q (q (q (q (w 0x44611f8110849b 0x79e0f382710439 0x88210ec08703a1 0x61c128423f83fe) (w 0x50415f81ac84a3 0x94e12e825284b3 0x4fa122c24504c5 0xec021413f8236)) (q (w 0x10e11780708077 0x8c2038c23d0459 0xa04088422d851a 0x8be11c82348223) (w 0x8a118c239046d 0x4c409f40238002 0x8d613a822a827f 0x98211bc04b02f1))) (q (q (w 0xae40cb42398522 0x6541298266847b 0x94e098811b036e 0x43e14c8229021d) (w 0x82a114c00b000d 0x8040d08101044a 0x97614a81f8844b 0x592131c11b036d)) (q (w 0xfe0bd8177007e 0x4ce09b813303ad 0x4de11082b10355 0x9d60e08125037d) (w 0x242126c24d0355 0x392021c043045a 0x1cc103422d8192 0xadc0cc428183a2)))) (q (q (q (w 0x22c0e8428b8356 0x55403481ac851b 0x5a60b481648563 0x90215bc16302dd) (w 0x97412542318462 0x96e0d1825a8497 0x4da12ec16d040d 0xb405841378346)) (q (w 0xa6e124829a8573 0x34e06982810429 0x8560de827d03f1 0x5ea13ec27d03f5) (w 0x4640de416982d2 0x5a60b4817c8503 0x6960f581a50361 0x6f40ed826b04c1))) (q (q (w 0x5e400681228363 0x340e0412382fa 0x54c0f6400d8016 0x2b400e8228857f) (w 0x54c11d4229815e 0xd415482a3038a 0x90c0a0423b801a 0xb160a9813103d6)) (q (w 0x9c11d811f0546 0xa7415580d70166 0x26c05c80bb01f6 0x80405a80e700ee) (w 0x32404d80fa858f 0x9da163c2c700ee 0x40403381a1021e 0x20411d80b280cf)))))) (q (q (q (q (q (w 0x19c150805d000e 0x19c150410f8402 0xa74155810f00b6 0x27c05c80bb058e) (w 0xab407380b50136 0x58c0d3409b80ee 0x6840988101054a 0x104150812303be)) (q (w 0x24c05780fb00b6 0x9ca087c2a300ee 0x48e15681b5050e 0xaa403c82ad038a) (w 0x1dc04980ad0106 0xa940b181968477 0x5fc1478179056a 0x8940d08101043e))) (q (q (w 0x16c02082a1050e 0x28c07d80590452 0x8ec155814903ba 0x2b404180d901ae) (w 0x24c15680e70136 0xaec104404180ee 0xab406181b5050e 0x3cc07580408137)) (q (w 0x2ec114404181de 0x46c0b1821481d7 0x544098825881df 0x2ca112c19f01e7) (w 0x4c40a0423b8102 0x96604080e48283 0x3920a8c151035d 0x1a411241af81f2)))) (q (q (q (w 0x1dc03e82b880d3 0x1f60498095000e 0x2bc0168029000d 0x2f4039802d80fa) (w 0x2400780b080e7 0x2fc05d807680fb 0x864095821c8177 0x87410d40bd842e)) (q (w 0x2f4103816d0226 0x8760dc82a8817f 0xae015802f000d 0x6b2017c0fd04ed) (w 0x56c0d94225829e 0x7e40c981e68367 0x9a40da81df03ae 0x2dc0f6826f044e))) (q (q (w 0x55c0ac82ab053a 0xaa40e181ff029a 0x4fc12281b682b3 0x47209fc11b036a) (w 0x5ac0b2803f0006 0x4fc152400384a2 0x4a40e1814d0006 0x56415182a9041e)) (q (w 0x60410d82ac8007 0x134003413f82fe 0x5ae13281b882b3 0x8e40dc41b784fe) (w 0x2c400f80ac83af 0xadc16081b8803f 0x38406f804500f2 0x6d40bf81c30426))))) (q (q (q (q (w 0x22c04380b083cf 0x5dc092821a83db 0x6f4160817282ef 0xa9a0b9c1b502c6) (w 0x962036c29d00da 0x6240bb404f809e 0x19e05b806682ef 0x6260fa80a300ed)) (q (w 0x526041807b0291 0x75205ec0830179 0x5c20eac1bf04ea 0x67c14541718536) (w 0xd40198006833f 0x85c06780e0806b 0xa8c079829c819f 0x9c06680f38052))) (q (q (w 0x8e602580e08427 0x87a0a0c1410545 0x75e0ef81b503ae 0x7a2122c0c700ed) (w 0x6d40e281fb04f6 0x5c04b804284a3 0x8ac0ec821f0392 0x74c136828f03d2)) (q (w 0x8040fd827f04d2 0x58c152404383be 0x98a0cac195012f 0x72615282a9036a) (w 0x59c048822f0481 0x18c03081970132 0x40413b4017802e 0x6b2030c2570522)))) (q (q (q (w 0x57c11b409980d6 0x51c09681a7032a 0xb405c8076828f 0x38c063807b02cf) (w 0xad40a3419581c2 0xac0808277051e 0x1ac0d5817f008e 0x2640a6814f0546)) (q (w 0x77c03082b1053a 0xae14f82a70082 0xa8c0e1818b0391 0x3340f982190106) (w 0x31c05d8287015a 0x1860ff80950082 0xa9402281630499 0x97c030823901c2))) (q (q (w 0x96c09b825503ba 0x40403580410356 0x53401182a280c3 0xacc0dd81ad0236) (w 0x884147829704be 0x70c0e7821903fe 0x60409f82a9055a 0x37c15280790106)) (q (w 0x2660bf80410472 0x15400981130075 0x36c03d806f00ae 0x31c05d80ad005a) (w 0x254030817f0132 0x17c0208001000a 0x4e08082a700d6 0xee0238049000d))))))) (q (q (q (q (q (q (w 0x10401582ab0026 0x8fc10c4013853e 0x60412b82ad0522 0x12c15182a5044a) (w 0x402080e3023e 0xab2000c17f000a 0x3ec0c08103017e 0xae02580db054a)) (q (w 0xa1c024c1c503ad 0x38406380bf055a 0x1e404182a90056 0x17402082ab0002) (w 0x84c0574001812a 0x26406380bb0057 0xaa000c0950002 0xcc079402b812a))) (q (q (w 0x10c1564033804e 0xa2415480bf036a 0x2ec15580330166 0x31c07f81070056) (w 0x407e80fb0186 0x604a805d0082 0xce13b827103d5 0xaaa021c0c1015d)) (q (w 0x42401480430066 0x40d4806d021a 0xa8414f82a7012a 0x2dc0d240018026) (w 0xa9c14e806d02aa 0x40c07d40338556 0x2cc05c80db00ee 0xa40398195015e)))) (q (q (q (w 0x1604a805d000a 0x10e08180c701f5 0x1b401980bb0055 0x17404a8043054e) (w 0xa7c0208001000a 0xea000c0130542 0x6000829f0082 0x3c03f824501c1)) (q (w 0x4e1198090800b 0x1dc12280ed01bd 0x50c08c81c08067 0xee04980b3004e) (w 0x31c06481cd02cd 0x12e04180df042e 0xcc05c80930159 0x54c14e804b01e2))) (q (q (w 0x3b405d404b8106 0xaac0e581f7042e 0xea025c14d0096 0x2d402582bf0486) (w 0x20c05680b9053a 0xf407d403b8126 0x12e01a80c9045a 0xabc0e1803b0546)) (q (w 0x2b405d809f0556 0x1dc04980830512 0x12a01dc0f101da 0x24c05680b3013e) (w 0x2cc01382c48097 0x24c02582a3053a 0x12e05680b50172 0x37a02ac2ab0126))))) (q (q (q (q (w 0x3404680070192 0x60c0b84057837e 0x1341568045054a 0x1c08c8033045a) (w 0x340e080570386 0x10414f80e7037e 0x5bc143824a801b 0x13415281630306)) (q (w 0x394022807d000e 0x6d4020829f048a 0x254058800d0552 0xaaa02bc2ad0126) (w 0x8340ee81c503e6 0x924136828303b2 0x60c15b82ad049e 0x8b40268045054a))) (q (q (w 0x10414f80e7011e 0x2c400682a9036a 0x2341568093012a 0x3e4027400d80ae) (w 0x82a02fc095000e 0x18615680e7050e 0x7e406282030461 0x52c151406f83fa)) (q (w 0x76c08c812d0262 0xa0c12f8227037a 0x3403c80a900c2 0xaa2039c08f00be) (w 0x872039c073055e 0xa0c03c808304be 0x70c046820d00ae 0x3b403982ad01ce)))) (q (q (q (w 0x6d4049807b00ee 0x1ba02bc0830552 0x6c4130812f052a 0x5e408c815f037a) (w 0x15c0bf818502f6 0x32c07681b5055a 0x1c03b82a90072 0x20403d808301b2)) (q (w 0x254049808f00f2 0x17a01cc041053e 0xca02bc039001a 0xe402b805f81e2) (w 0x1f40d740398126 0x24c02f800d000e 0x524155400d812a 0x6e40ec81c503ba))) (q (q (w 0x184141825f044e 0x3b40da82ad0306 0x1ec04180770552 0x24c047800d00f2) (w 0xe41528041053e 0x4c411a802e801b 0x41415081b50342 0xc4033829c805f)) (q (w 0xa8401782a30063 0x55c0a0402f820a 0x91c15981ad054e 0x6d40dc81a104ce) (w 0x7cc0c481c3029a 0x20c154802f0556 0x2b4013806500f2 0x27c051809d0542)))))) (q (q (q (q (q (w 0x34403b8093020a 0xbe020829f01ce 0x3ec003805b0049 0x35c00c80370276) (w 0x7d405780a50102 0x24c03a80bb015a 0x43c01882a08033 0x29c00e800700b6)) (q (w 0x174003402581ce 0xa7403382a100b6 0x3ec01280af0172 0x39c04080d701b2) (w 0x12c0498075005e 0xbc04980190556 0x4d409080168033 0x6640dc81bd03b2))) (q (q (w 0xad412f822700c6 0x88c14c828f00e2 0xa8403281010342 0x16400e800700b6) (w 0x1e404080d701f6 0x77405080ad015e 0xa7c15481b50032 0x5e01780930082)) (q (w 0x5c15782110075 0x5e020807501ea 0xa2200cc183056d 0x1c04a80fb003a) (w 0x92400c82a5009a 0x70c00882090506 0x3940df81c1008a 0x10414f80e70106)))) (q (q (q (w 0x25415e80fa8023 0x13c06c804d000e 0x5f403c8280804b 0x58c152802501ca) (w 0x97c13481f902be 0x57c10a4031836a 0x3940bc811900f2 0x60c152802502f6)) (q (w 0xc4141820b02fe 0xa1c00882a9036a 0x91403b80ed055a 0xa7c073802f002e) (w 0x3405640118082 0x360088089010a 0x38a008c04f02b1 0x86a005c00b0012))) (q (q (w 0x14200bc129024e 0x972012c1870322 0x64410b8051019e 0x31c103402f830e) (w 0xde09c82a28063 0x67c028813102ea 0xa84000806b00a6 0x16402e801d033a)) (q (w 0x38412e80d501f6 0x5fc10b816d0062 0x3401782a7000e 0x1d400280de8003) (w 0x85c0b6825d0062 0xa32000c00d0002 0x31c14480ab0176 0x34005808101be))))) (q (q (q (q (w 0x2b2002c0010256 0x22c056401d8176 0x1da017c12b03a2 0x7402a802f039a) (w 0x3406f80c70002 0x56c0f181f4805f 0x542018c18f031a 0xacc01882a700da)) (q (w 0x6d415181b904ce 0x91414e80bb019a 0x340708195018e 0x1a4150403182fe) (w 0x9c151829d020a 0x2bc066802d01f6 0xb603b80bb01d6 0x1b415081a30055))) (q (q (w 0x2bc11480290086 0x174021402b854e 0x97c0da81b88073 0xa840d181ab04aa) (w 0xac060806d0072 0x36c0bf82a7005a 0x2f404182a90062 0x1e4043820f001a)) (q (w 0x40e18005000e 0xaa40188025005e 0x1e404380bd0106 0x83c0028007005e) (w 0x600680010386 0x8c0cd82530545 0x58c0ad81b50366 0x73c0e18219040a)))) (q (q (q (w 0x410d81cb0552 0x622002c2a5001a 0xe0e580fb0006 0x3ac00180db0039) (w 0x86410d80770176 0x472001c00d0002 0x3ec0ad803f02ba 0x31c06a8205000a)) (q (w 0x86c0e581cf0432 0x16003800d0002 0x30c0da827d0371 0xc03c80e10047) (w 0x7fc0e18005003a 0x86c0e582a90432 0x8a001c00d0002 0x1600e802d00f2))) (q (q (w 0x454010801b0279 0x3ec08b81f103de 0x354102802b0072 0xc1538005018e) (w 0x7fc0e781c3000e 0x86c0e582a90432 0x8ea001c00d0002 0x3400180058016)) (q (w 0x1600680048007 0xa8c14e80b50589 0x9c01a8029003e 0x44c0e882890106) (w 0x1400382ab040e 0x410d80750006 0x340008219001a 0x7e00682188037)))))))) (q (q (q (q (q (w 0x51415280ef0545 0x8400b812502ee 0x34c0da81650436 0x7fc06a820501f6) (w 0x1e404182a9003e 0x6c03b8033048a 0x340018005000e 0xa4c05640038002)) (q (w 0xc03d800d0002 0x8640f382168003 0x3406f80830552 0x9fc0e1816a8007) (w 0x35412e81f90436 0xaa40da800303fe 0xa9407d81630106 0x38403c804d007a))) (q (q (w 0x3400080c901be 0x58c12580188003 0xa1c15482a5036a 0xa7c0418045009a) (w 0x3402380df01c2 0xb0a002c0c9055a 0x1200bc1a1047a 0x80402440198002)) (q (w 0x8e404b81f88037 0x3a4130829f052a 0x37c03c81230372 0x6d41568201001a) (w 0x44400981da803f 0x87c099819303c2 0x80413582910586 0x9e40de401382c2)))) (q (q (q (w 0x4c14282610416 0xa9411c829f01d2 0x37c03c815f02c6 0x4e0da8201001a) (w 0xa840a481030175 0xb0c10f81a103ba 0x4c0fc8269051e 0x6c155801f038e)) (q (w 0x5404182a9036a 0x1e40078201000e 0x3f407b80df01c2 0x6400082ad001a) (w 0x31c00480dc801f 0x34040801d0166 0x16408080168013 0x31c01c80fb0542))) (q (q (w 0x1c0078001055a 0xa9200bc0190012 0x46c06d811902d2 0x1e415180fb037a) (w 0x2ec00e80cd0452 0x640048007001e 0x5c08080128037 0x71c06380390542)) (q (w 0xaac0048007002a 0x6400082ad038a 0x6c061827c8013 0x2ec11481b501f6) (w 0x71415580090027 0x3c00c8001055a 0x3c00c80128013 0x3c063801e801f))))) (q (q (q (w 0x7a007c0090002 0x42c12840138002 0x4156809b03be 0x3c15580130186) (w 0x22c0ea40098012 0x79404182af015a 0x3e00482a90002 0x20c00e80c701bd)) (q (w 0x3c1554013801a 0xa1c00482a90026 0x7b412240018002 0x26040800b01be) (w 0x6d40ff81b703f1 0xa94154800302c6 0x4403c8083000a 0x1c06480df01c2))) (q (q (w 0x24c00681c30012 0xda001c001012a 0x5cc0b681190236 0x14152821b042e) (w 0x4403c80a9008a 0x3406480df01c2 0x37a002c001012a 0x14003808101f2)) (w 0x3400182af0552 0x1012a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok420942 : (runProg 5 (evenMask 217) (s420942,get4 s420942 0) p420942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h79 h95 h96 h97 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u93 := (R (R (R Z3965 u15 15) u29 29) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s420942 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u62 (R u57 Z2966 57) 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 (R u87 Z960 87) 91),Z3854,(R u91 (R u87 Z960 87) 91),(R u91 (R u87 Z960 87) 91)⟩,(R u62 (R u32 Z1516 32) 62),Z2229⟩,⟨⟨(R u65 Z238 65),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1115 82),(R (R Z3940 u15 15) u79 79),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u34 Z1802 34),(R u62 (R u45 Z2339 45) 62)⟩,⟨⟨(R u65 Z450 65),Z3641,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u87 Z1218 87),(R (R Z1982 u47 47) u55 55),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z694,Z3786,Z694,Z694⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u57 (R u45 Z2070 45) 57),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3093 u59 59) u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1007 82),Z3861,(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u32 (R u31 Z1609 31) 32),Z2257⟩,⟨⟨(R u87 Z329 87),Z3339,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1167 87),(R (R Z3975 u15 15) u79 79),(R u87 Z1167 87),(R u87 Z1167 87)⟩,(R u98 Z1837 98),Z2453⟩,⟨⟨(R u91 Z546 91),Z3716,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u93 (R u91 Z1273 91) 93),(R (R Z2009 u111 111) u119 119),Z2665⟩,⟨⟨Z792,Z3801,Z792,Z792⟩,(R u32 Z1413 32),(R u98 Z2145 98),(R (R Z2881 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3112,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1044 u17 17) u23 23) u29 29),Z3874,(R (R (R Z1044 u17 17) u23 23) u29 29),(R (R (R Z1044 u17 17) u23 23) u29 29)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2268⟩,⟨⟨(R u87 Z336 87),Z3517,(R u87 Z336 87),(R u87 Z336 87)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u53 (R u45 Z1866 45) 53),(R Z2461 u64 64)⟩,⟨⟨(R Z560 u79 79),Z3733,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u82 Z1325 82),Z2020,(R Z2696 u114 114)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3827,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R u91 Z1429 91),(R (R Z2195 u47 47) u59 59),Z2904⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3120 u123 123) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1082 18),Z3879,(R u18 Z1082 18),(R u18 Z1082 18)⟩,Z1746,(R (R (R u45 Z2300 45) u47 47) u61 61)⟩,⟨⟨Z406,Z3613,Z406,Z406⟩,(R u87 Z1211 87),(R u98 Z1932 98),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z618,Z3760,Z618,Z618⟩,(R u91 Z1375 91),Z2046,(R (R (R u53 Z2722 53) u55 55) u61 61)⟩,⟨⟨Z917,Z3831,Z917,Z917⟩,(R u125 (R u93 Z1491 93) 125),(R (R Z2219 u111 111) u123 123),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2968 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 (R u87 Z961 87) 91),Z3858,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,(R u93 Z1532 93),Z2233⟩,⟨⟨(R u65 Z239 65),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1120 82),(R (R Z3969 u15 15) u79 79),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u98 Z1827 98),(R u62 Z2345 62)⟩,⟨⟨(R Z510 u66 66),Z3680,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,(R (R Z1983 u47 47) u55 55),Z2647⟩,⟨⟨Z695,Z3787,Z695,Z695⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u57 (R u45 Z2076 45) 57),Z2795⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3094 u59 59) u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1009 82),Z3862,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u32 (R u31 Z1611 31) 32),Z2259⟩,⟨⟨Z330,Z3341,Z330,Z330⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z3977 u15 15) u79 79),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,(R u98 Z1839 98),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R u91 Z548 91),Z3718,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1288,(R (R Z2010 u111 111) u119 119),Z2678⟩,⟨⟨(R u32 Z793 32),Z3803,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u91 Z1423 91),(R u98 Z2151 98),(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3117,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u93 (R u87 Z1051 87) 93),Z3875,(R u93 (R u87 Z1051 87) 93),(R u93 (R u87 Z1051 87) 93)⟩,(R u98 Z1736 98),(R u45 Z2281 45)⟩,⟨⟨(R u87 Z342 87),Z3521,(R u87 Z342 87),(R u87 Z342 87)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 Z1910 34),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z565,Z3739,Z565,Z565⟩,(R u82 Z1329 82),Z2021,(R Z2697 u114 114)⟩,⟨⟨(R u82 Z907 82),Z3828,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u91 Z1430 91),(R (R Z2196 u47 47) u59 59),(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3122 u123 123) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1103 82),Z3881,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1763,Z2329⟩,⟨⟨(R u65 Z440 65),Z3619,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u87 Z1212 87),(R u98 Z1944 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u93 Z650 93),Z3762,(R u93 Z650 93),(R u93 Z650 93)⟩,(R u91 Z1381 91),Z2051,(R (R (R u53 Z2726 53) u55 55) u61 61)⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z3833,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,(R (R u93 Z1494 93) u95 95),(R (R Z2221 u111 111) u123 123),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3007,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z998 82),Z3859,(R u82 Z998 82),(R u82 Z998 82)⟩,(R u93 Z1534 93),Z2243⟩,⟨⟨(R Z295 u66 66),Z3333,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1126,(R (R Z3970 u15 15) u79 79),Z1126,Z1126⟩,(R u98 Z1828 98),(R (R Z2378 u109 109) u126 126)⟩,⟨⟨Z512,Z3683,Z512,Z512⟩,(R (R (R Z1256 u17 17) u27 27) u29 29),(R (R Z2005 u111 111) u119 119),Z2652⟩,⟨⟨(R u32 Z789 32),Z3789,(R u32 Z789 32),(R u32 Z789 32)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R Z2115 u97 97) u109 109) u121 121),Z2859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3096 u59 59) u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1011 82),Z3866,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u32 (R u31 Z1614 31) 32),Z2261⟩,⟨⟨(R u87 Z332 87),Z3458,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z3979 u15 15) u79 79),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,Z1852,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R u91 Z554 91),Z3719,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u82 Z1322 82),Z2011,Z2682⟩,⟨⟨(R u32 Z797 32),Z3806,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u91 Z1424 91),(R u98 Z2157 98),(R (R Z2884 u55 55) u64 64)⟩⟩,⟨⟨⟨Z194,(R (R Z3118 u123 123) u128 128),Z194,Z194⟩,⟨(R u93 (R u87 Z1063 87) 93),Z3876,(R u93 (R u87 Z1063 87) 93),(R u93 (R u87 Z1063 87) 93)⟩,(R u98 Z1739 98),(R (R (R u45 Z2297 45) u47 47) u61 61)⟩,⟨⟨(R u87 Z345 87),Z3525,(R u87 Z345 87),(R u87 Z345 87)⟩,Z1182,(R u34 Z1912 34),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z614,Z3758,Z614,Z614⟩,(R u82 Z1332 82),Z2031,(R Z2699 u114 114)⟩,⟨⟨(R u82 Z910 82),Z3829,(R u82 Z910 82),(R u82 Z910 82)⟩,(R Z1446 u96 96),Z2205,(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z1107 82),(R (R Z3897 u15 15) u79 79),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R Z1795 u97 97),(R u62 (R u45 Z2332 45) 62)⟩,⟨⟨(R u65 Z443 65),Z3620,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u87 Z1214 87),Z1955,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u93 Z652 93),Z3763,(R u93 Z652 93),(R u93 Z652 93)⟩,(R (R u91 Z1388 91) u95 95),Z2054,Z2753⟩,⟨⟨(R u87 Z949 87),Z3835,(R u87 Z949 87),(R u87 Z949 87)⟩,Z1500,(R (R Z2222 u111 111) u123 123),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z3016 u114 114) u121 121) u126 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u82 Z1000 82),Z3860,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u32 (R u31 Z1608 31) 32),Z2255⟩,⟨⟨Z300,Z3335,Z300,Z300⟩,⟨(R u87 Z1161 87),(R (R Z3972 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,(R u98 Z1836 98),(R (R Z2379 u109 109) u126 126)⟩,⟨⟨(R u91 Z541 91),Z3686,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u93 (R u91 Z1262 91) 93),(R (R Z2008 u111 111) u119 119),Z2655⟩,⟨⟨(R u32 Z791 32),Z3791,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1394,(R u34 Z2126 34),(R (R Z2880 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3111,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z3873,Z1023,Z1023⟩,(R (R u32 Z1632 32) u64 64),Z2266⟩,⟨⟨Z333,Z3488,Z333,Z333⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R u53 (R u45 Z1860 45) 53),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R u91 Z558 91),Z3721,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u82 Z1323 82),Z2019,Z2690⟩,⟨⟨(R (R Z827 u79 79) u96 96),Z3826,(R (R Z827 u79 79) u96 96),(R (R Z827 u79 79) u96 96)⟩,(R u91 Z1428 91),(R (R Z2193 u47 47) u59 59),Z2898⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3119 u123 123) u128 128),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1081 18),Z3878,(R u18 Z1081 18),(R u18 Z1081 18)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R u45 Z2299 45) u47 47) u61 61)⟩,⟨⟨Z383,Z3561,Z383,Z383⟩,(R u32 Z1202 32),(R u34 Z1922 34),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z616,Z3759,Z616,Z616⟩,(R u91 Z1369 91),Z2045,(R (R (R u53 Z2721 53) u55 55) u61 61)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3830,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R u125 (R u93 Z1480 93) 125),(R (R Z2217 u111 111) u123 123),(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1113 82),(R (R Z3919 u15 15) u79 79),(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R Z1796 u97 97),(R u45 Z2333 45)⟩,⟨⟨(R u65 Z447 65),Z3635,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u87 Z1215 87),(R (R Z1979 u47 47) u55 55),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z671,Z3784,Z671,Z671⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2064,(R u62 (R u53 Z2755 53) 62)⟩,⟨⟨(R u91 Z951 91),Z3839,(R u91 Z951 91),(R u91 Z951 91)⟩,(R u62 (R u32 Z1513 32) 62),Z2223,Z2965⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p420942 ok420942)
