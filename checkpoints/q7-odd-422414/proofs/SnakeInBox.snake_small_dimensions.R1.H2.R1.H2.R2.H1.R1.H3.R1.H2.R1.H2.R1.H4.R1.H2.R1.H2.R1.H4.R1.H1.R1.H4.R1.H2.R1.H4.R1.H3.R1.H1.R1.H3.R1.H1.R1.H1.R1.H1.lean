import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (lf 1482921) (lf 963883583378350214) (lf 1062978719843958954)) (node (node (lf 43432789794823) (lf 1294366) (lf 43432789794823) (lf 43432789794823)) (lf 12684992653) (lf 5436465225) (lf 13724918087124272185396)) (node (lf 47830836387863) (lf 3825639475) (lf 136903762043093) (lf 3350935)) (node (lf 8043492070650799079562) (lf 68723839311901) (lf 1585337443887579168) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 58829979639883) (lf 139104127639725)) (node (node (lf 113811198697607) (lf 1687630) (lf 113811198697607) (lf 113811198697607)) (lf 97318524477583) (lf 50033618214931) (lf 2039929)) (node (lf 31337759301653) (lf 16443154581) (lf 12765570287955625001034) (lf 3391773)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 1612345848116297798) (lf 3178833))) (node (node (node (lf 1812062219) (lf 1179664) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 981897982156300426) (lf 132507057856689)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 981902380739747986) (lf 14020102025498824900700)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 6241869853) (lf 3309863)) (node (lf 720663361889681550) (lf 11806492703664571285536) (lf 66527500755017) (lf 3244381))) (node (node (node (lf 86321394720907) (lf 117657945423896) (lf 86321394720907) (lf 86321394720907)) (lf 837765199746654346) (lf 1062970472097464460) (lf 134706483716275)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 16443416725) (lf 1056893)) (node (lf 50031738707979) (lf 12550824107) (lf 995415378645057692) (lf 3359035)) (node (lf 4362346521) (lf 56630687948871) (lf 1080992019110232232) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (lf 56628003282983) (lf 5436416071) (lf 62129722712109)) (node (node (lf 81605370723237347941498886) (lf 117658348077086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1433647) (lf 7583965261) (lf 136905641320661)) (node (lf 10256777027746147745798) (lf 7852204085) (lf 136903762043033) (lf 3383707)) (node (lf 121506840682651) (lf 95509714830349899516968988) (lf 1859683) (lf 3162439))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (lf 3288670217) (lf 12175328513094859710474) (lf 132507057627309)) (node (node (lf 82209907429036952849072140) (lf 1917034) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11745419407) (lf 12470512453668838203410) (lf 1693423836756508728)) (node (lf 101715094462613) (lf 66524816023605) (lf 121510733439179) (lf 3440927)) (node (lf 18144022454295) (lf 9298023808194401697964) (lf 128108608643271) (lf 3277139))) (node (node (node (lf 5033385995) (lf 119856431841296) (lf 5033385995) (lf 5033385995)) (lf 58827026571307) (lf 5436448843) (lf 16175136944)) (node (node (lf 3422773267) (lf 126456722931776) (lf 3422773267) (lf 3422773267)) (lf 91882494649641645356941328) (lf 6241820755) (lf 139104664527069)) (node (lf 1269787) (lf 33539064487979) (lf 8389369933) (lf 3359023)) (node (lf 2214846493) (lf 12953460897) (lf 13282160193960348811304) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 136349643374616) (lf 112711552966797) (lf 112711552966797)) (lf 3288703019) (lf 44535523106831) (lf 134156727894194)) (node (node (lf 86321931657363) (lf 136354072559706) (lf 86321931657363) (lf 86321931657363)) (lf 63225878454323) (lf 1540282755446358038) (lf 8658034753)) (node (lf 120407194837147) (lf 1548349) (lf 778331) (lf 3277117)) (node (lf 106113677910173) (lf 12027664488512367419398) (lf 1630362445917470794) (lf 3359083)))) (node (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (lf 127005338443943) (lf 15638012103) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 131951999451166) (lf 96216999387271) (lf 96216999387271)) (lf 25841409253391) (lf 7583965201) (lf 139104933028053)) (node (lf 118208171548823) (lf 12685058227) (lf 977398781112287384) (lf 3457297)) (node (lf 121506572230797) (lf 139100906021045) (lf 133606435250403) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524455) (lf 113813212455051) (lf 1974385)) (node (node (lf 97316510998665) (lf 2064508) (lf 97316510998665) (lf 97316510998665)) (lf 26941189365777) (lf 133605361361107) (lf 136905574121688)) (node (lf 119307280507017) (lf 11511056563710483300376) (lf 990912328639266970) (lf 3178789)) (node (lf 10551960966121102983182) (lf 1532079) (lf 1044962122311188646) (lf 3490135))) (node (node (node (lf 10403045515) (lf 136349106503696) (lf 10403045515) (lf 10403045515)) (lf 58827026554891) (lf 7315529805) (lf 64329148555315)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 132503030849681) (lf 14832804051) (lf 139104597410012)) (node (lf 50029725442067) (lf 1414163272303001642) (lf 139103053766869) (lf 3178801)) (node (lf 2214846481) (lf 178126521466952) (lf 132506789404873) (lf 3514795))) (node (node (node (lf 17043571204107) (lf 105563585773596) (lf 17043571204107) (lf 17043571204107)) (lf 7315267629) (lf 12322848423038629232654) (lf 2007157)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 1378164161628233746) (lf 119311441748119) (lf 3162371)) (node (lf 120407060603019) (lf 68723839311931) (lf 6376087639) (lf 3408193)) (node (lf 106113677893777) (lf 113812943986823) (lf 130307900334283) (lf 3244397)))) (node (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 126455515512999) (lf 15638012041) (lf 139104396091627)) (node (node (lf 113811198713999) (lf 105564793733166) (lf 113811198713999) (lf 113811198713999)) (lf 1360112928808026126) (lf 63227757764691) (lf 1135043461982863540)) (node (lf 711652314142883974) (lf 12416622741) (lf 1794139) (lf 3211543)) (node (lf 121508719730837) (lf 106115557138589) (lf 1892455) (lf 3359055))) (node (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 129207314800843) (lf 13577380161132188991568)) (node (node (lf 792721505079378060) (lf 126456320278586) (lf 792721505079378060) (lf 792721505079378060)) (lf 62126769446959) (lf 120410953375891) (lf 136904768684216)) (node (lf 119309428007061) (lf 136901614280857) (lf 1810525) (lf 3309861)) (node (lf 10805829787) (lf 1581121) (lf 1908841) (lf 3473755))) (node (node (node (lf 13624369291) (lf 1245208) (lf 13624369291) (lf 13624369291)) (lf 129204361732267) (lf 13758980237) (lf 1666395641519816754)) (node (node (lf 14161207443) (lf 126457662455886) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 16443449557) (lf 1139544861982818492)) (node (lf 32437673615371) (lf 12685107379) (lf 139103053766813) (lf 3309875)) (node (lf 35736342732817) (lf 14228750536) (lf 136905372803273) (lf 3342691))) (node (node (node (lf 25840603750411) (lf 128653330300956) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 13893189774) (lf 68727329415221)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 102266662445202) (lf 118761685926038) (lf 3260675)) (node (lf 120409073901723) (lf 68723570860061) (lf 6376054815) (lf 3522881)) (node (lf 864779649745617040) (lf 127008023109831) (lf 129758144512202) (lf 3375473))))) (node (node (node (node (node (lf 141838208024582) (lf 3539313) (lf 141838208024582) (lf 141838208024582)) (lf 1482925) (lf 1035941177416278150) (lf 129207784521898)) (node (node (lf 43433863536647) (lf 102265185058846) (lf 43433863536647) (lf 43433863536647)) (lf 15906349229) (lf 7583965263) (lf 13724936101522781667380)) (node (lf 47830836371475) (lf 4094074931) (lf 119311441764505) (lf 3482023)) (node (lf 8043618172539877081226) (lf 68723570810909) (lf 12987084340327048937504) (lf 3260741))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 3825541159) (lf 50033081278475) (lf 130307900154029)) (node (node (lf 113811198828687) (lf 1753174) (lf 113811198828687) (lf 113811198828687)) (lf 11879702671) (lf 63227757748243) (lf 66528306077753)) (node (lf 10330428900450345598996) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3522845)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1612345848116297766) (lf 3211601))) (node (node (node (lf 2885804043) (lf 102264245534736) (lf 2885804043) (lf 2885804043)) (lf 8560118009301034123400) (lf 1053955576194228362) (lf 16175169768)) (node (node (lf 1812127763) (lf 113262583201856) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 1089988771796639890) (lf 14020102025498824900668)) (node (lf 7969822186296669536392) (lf 864792845361676440) (lf 68725718605901) (lf 3162411)) (node (lf 1318945) (lf 11806492703664302850080) (lf 66527500754985) (lf 3277149))) (node (node (node (lf 112710479093899) (lf 119856968712216) (lf 112710479093899) (lf 112710479093899)) (lf 1053937981860438154) (lf 1695823) (lf 134706483585203)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (lf 8855301943827497320616) (lf 9003002018649834406036) (lf 8658067521)) (node (lf 85232590957988797898440714) (lf 12550824091) (lf 1135028616763703452) (lf 3391803)) (node (lf 4362346513) (lf 47834057990151) (lf 1117020816129196200) (lf 3211625)))) (node (node (node (node (lf 9799024774) (lf 3277173) (lf 9799024774) (lf 9799024774)) (lf 56628003266567) (lf 7047028807) (lf 68726792478797)) (node (node (lf 87420906365067) (lf 119857371365406) (lf 87420906365067) (lf 87420906365067)) (lf 26941189349415) (lf 5436448785) (lf 136905641320629)) (node (lf 87421443301523) (lf 4094074901) (lf 136903762026649) (lf 3211535)) (node (lf 86322065875085) (lf 106115557187741) (lf 63229100089443) (lf 3211591))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 12175328519691929477130) (lf 1080994218401956012)) (node (node (lf 79724190736521) (lf 1966192) (lf 79724190736521) (lf 79724190736521)) (lf 792729753094504590) (lf 120410953392339) (lf 136905641238745)) (node (lf 101715631349911) (lf 35737953443865) (lf 121510733439131) (lf 3473695)) (node (lf 17044242358287) (lf 1581243) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 5033517067) (lf 126453501706256) (lf 5033517067) (lf 5033517067)) (lf 58827831877675) (lf 6241755211) (lf 132506990739632)) (node (node (lf 5570256915) (lf 128655746220096) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 7852433491) (lf 139104664527037)) (node (lf 17044376608779) (lf 33539064487963) (lf 6241755165) (lf 3408175)) (node (lf 35736342749209) (lf 869298094524989600) (lf 13282196222757367775272) (lf 3440993))) (node (node (node (lf 918828891648401546) (lf 86871887822876) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094009387) (lf 12322848423588720623686) (lf 134156727763122)) (node (node (lf 117108257235091) (lf 138553095848026) (lf 117108257235091) (lf 117108257235091)) (lf 63225475784723) (lf 1540282755446259734) (lf 1056881)) (node (lf 102814874558611) (lf 35738222026805) (lf 778327) (lf 3309885)) (node (lf 88521357598865) (lf 12027736546106405347334) (lf 1630362445917470762) (lf 3391851)))) (node (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (lf 127004935774343) (lf 13490512009) (lf 13429734148749316948012)) (node (node (lf 113809185431687) (lf 136350046027806) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417126) (lf 101553901283135817486237712) (lf 139104933028021)) (node (lf 118207768879239) (lf 12148170901) (lf 1117012018962530456) (lf 3490065)) (node (lf 121508719730843) (lf 103916399599773) (lf 15705358563) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 129207314784459) (lf 62129722695729)) (node (node (lf 6493974569610265067656) (lf 105565599039546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 120410819158163) (lf 136905574121656)) (node (lf 119309428007063) (lf 11511308765289616048152) (lf 120960977617050) (lf 3195173)) (node (lf 10551960966121102950414) (lf 1532063) (lf 1044962122311188646) (lf 3539287))) (node (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (lf 58827831861259) (lf 7315628109) (lf 64329148424243)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 16443416787) (lf 139104597409980)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 121510733455517) (lf 3211569)) (node (lf 4362346527) (lf 1679561) (lf 132506789404841) (lf 3539297))) (node (node (node (lf 25840603766799) (lf 113260167282716) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 113813078204559) (lf 68727597867123)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 133603213615283) (lf 118211661586583) (lf 3187075)) (node (lf 120409073885339) (lf 33539064504349) (lf 6376087631) (lf 3440961)) (node (lf 106113677861009) (lf 127008023060679) (lf 130307900334251) (lf 3309933)))) (node (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 126455112851590) (lf 1044953874296258696) (lf 132507057873101)) (node (node (lf 113810124955787) (lf 131953073193006) (lf 113810124955787) (lf 113810124955787)) (lf 11879702699) (lf 63228026200147) (lf 1117027414004367540)) (node (lf 963853893275631750) (lf 16443187381) (lf 51133398278219) (lf 3375385)) (node (lf 121508719730829) (lf 139101174472885) (lf 57731273482279) (lf 3440975))) (node (node (node (lf 110512261177481) (lf 85771570872336) (lf 110512261177481) (lf 110512261177481)) (lf 15637815465) (lf 120410416439435) (lf 13577380161132188991536)) (node (node (lf 792721505079378056) (lf 128655343566906) (lf 792721505079378056) (lf 792721505079378056)) (lf 62125695688721) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 119309428007049) (lf 106115288604825) (lf 6241869909) (lf 3326245)) (node (lf 88521357582479) (lf 35738222010417) (lf 66528037642343) (lf 3490139))) (node (node (node (lf 13624500363) (lf 102264782405656) (lf 13624500363) (lf 13624500363)) (lf 129205167038635) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 12013756563) (lf 128656685744206) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 14564368533) (lf 25636634718)) (node (lf 50029859659787) (lf 12685107371) (lf 139103053717661) (lf 3326259)) (node (lf 2214830097) (lf 1630279) (lf 136905372803241) (lf 3359079))) (node (node (node (lf 43432789794827) (lf 131951865233436) (lf 43432789794827) (lf 43432789794827)) (lf 12685025453) (lf 13893157006) (lf 68727597867093)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 133053390684339) (lf 972895731106496662) (lf 3285391)) (node (lf 120409073868947) (lf 68723839311925) (lf 6375989279) (lf 3547567)) (node (lf 434221) (lf 118211393151111) (lf 129758144512170) (lf 3408241))))) (node (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (lf 12081004712) (lf 1035945575462789254) (lf 1941613)) (node (node (lf 43433863667727) (lf 105563719991326) (lf 43433863667727) (lf 43433863667727)) (lf 15906218125) (lf 5436465169) (lf 13724936103172250435636)) (node (lf 47830836371463) (lf 7852171315) (lf 136903762043081) (lf 3514795)) (node (lf 1286173) (lf 68723570745373) (lf 1585337443887480864) (lf 3293509))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 58829979607051) (lf 139104396091597)) (node (node (lf 6420178585566483398790) (lf 1785946) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11745452199) (lf 12470404365078758055954) (lf 1693423836756607080)) (node (lf 10330428900450345598984) (lf 1515577) (lf 12765570287955624935450) (lf 3359007)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 1612345848116068390) (lf 3260753))) (node (node (node (lf 5033287691) (lf 105562780467216) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 1053962173263995018) (lf 132506990739632)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 62126769446929) (lf 1089990970819895442) (lf 14020102025498824769596)) (node (lf 7969822190145161576584) (lf 1116998273120764072) (lf 8389369941) (lf 3244331)) (node (lf 18144022470681) (lf 12953559217) (lf 66528037642313) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 128653061865496) (lf 95118293082253) (lf 95118293082253)) (lf 1053944578930204810) (lf 44535523139655) (lf 133605898215603)) (node (node (lf 15944596496403) (lf 128657491050586) (lf 15944596496403) (lf 15944596496403)) (lf 8855234388183685070992) (lf 1761367) (lf 8658034801)) (node (lf 87421711769747) (lf 12550758555) (lf 1135028616763637916) (lf 3506491)) (node (lf 88521357631641) (lf 56630151012359) (lf 1117024664621220008) (lf 3309929)))) (node (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (lf 1324083581899038726) (lf 7047094345) (lf 68726792478765)) (node (node (lf 113809185431691) (lf 126454441230366) (lf 113809185431691) (lf 113809185431691)) (lf 26941189349391) (lf 7583965257) (lf 139104664576213)) (node (lf 118207768879251) (lf 7852236853) (lf 136903761928345) (lf 3244303)) (node (lf 121506572230805) (lf 139101174472891) (lf 194620672491619) (lf 3342663))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 120410416455883) (lf 1135037413930401964)) (node (node (lf 97316511015053) (lf 1982578) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 133605092925651) (lf 136905641238713)) (node (lf 119307817394327) (lf 66524816023593) (lf 120410684874907) (lf 3490079)) (node (lf 86441664234464075638292494) (lf 1581231) (lf 127558852821190) (lf 3408215))) (node (node (node (lf 10403029131) (lf 128652524994576) (lf 10403029131) (lf 10403029131)) (lf 32438747488267) (lf 7315497035) (lf 1990771)) (node (node (lf 5570453523) (lf 131954281152576) (lf 5570453523) (lf 5570453523)) (lf 132503030849705) (lf 7852499029) (lf 139104664395965)) (node (lf 32437673631771) (lf 33539064422427) (lf 8389369885) (lf 3457327)) (node (lf 2214846489) (lf 630857) (lf 13282196226605859799080) (lf 3473761))) (node (node (node (lf 918828892453707914) (lf 1277980) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 12322848423588720623630) (lf 1099011914909499570)) (node (node (lf 99516339626131) (lf 128658296356966) (lf 99516339626131) (lf 99516339626131)) (lf 63225878437907) (lf 12617996332616565440534) (lf 8657969217)) (node (lf 120407060603027) (lf 35738222026797) (lf 778319) (lf 3350935)) (node (lf 88521223381137) (lf 118211393167559) (lf 1630362445917274154) (lf 3457387)))) (node (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 15638143177) (lf 13429788191944845393964)) (node (node (lf 96217938927759) (lf 138549069316126) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899417102) (lf 1728595) (lf 136905641074869)) (node (lf 118208171532435) (lf 16443154611) (lf 1117012018962432152) (lf 3522833)) (node (lf 103914386137229) (lf 139100906021037) (lf 16242229475) (lf 3293515))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (lf 15637749927) (lf 120410282221707) (lf 62129722499121)) (node (node (lf 720655664502898824) (lf 113262180548666) (lf 720655664502898824) (lf 720655664502898824)) (lf 62125695688745) (lf 133604958691475) (lf 136905573990584)) (node (lf 101715094446217) (lf 106115288703129) (lf 120960977551514) (lf 3227941)) (node (lf 10551960965571011592206) (lf 1433759) (lf 127558852591782) (lf 3359067))) (node (node (node (lf 13624270987) (lf 85772107743256) (lf 13624270987) (lf 13624270987)) (lf 10994736874783114616842) (lf 14832738507) (lf 63228563054643)) (node (node (lf 10403111059) (lf 117661569302606) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 14295916693) (lf 139104597278908)) (node (lf 32437673615379) (lf 1414163272302936090) (lf 139103053766861) (lf 3162419)) (node (lf 35736342732825) (lf 1745097) (lf 136904835915977) (lf 3162467))) (node (node (node (lf 43432789811215) (lf 119857237147676) (lf 43432789811215) (lf 43432789811215)) (lf 11879686315) (lf 13893189830) (lf 66528306159701)) (node (node (lf 117110136348821) (lf 136355146301546) (lf 117110136348821) (lf 117110136348821)) (lf 133602810945683) (lf 118761685926086) (lf 3195139)) (node (lf 120407194820755) (lf 68723570860085) (lf 6376087583) (lf 3473729)) (node (lf 864779649745649816) (lf 118210990497927) (lf 130307900137643) (lf 3342701)))) (node (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 126455515504774) (lf 1663051) (lf 132507057873069)) (node (node (lf 113811198697611) (lf 1523770) (lf 113811198697611) (lf 113811198697611)) (lf 97318524510351) (lf 63227623530515) (lf 1135041812513849524)) (node (lf 963857191810515078) (lf 12685058197) (lf 51133398278171) (lf 3244315)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 57731273252903) (lf 3457359))) (node (node (node (lf 900812294115631238) (lf 86871082516496) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524425) (lf 129206509461643) (lf 13577380161132188794928)) (node (node (lf 792721505079361672) (lf 131953878499386) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416605713) (lf 133605361344659) (lf 2072701)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 6241869901) (lf 3162407)) (node (lf 10805829783) (lf 11806492703664571351088) (lf 62129454243913) (lf 3539291))) (node (node (node (lf 7453250302387237781643) (lf 105563317338136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129204361715851) (lf 14832738445) (lf 1666395090623021106)) (node (node (lf 14161240211) (lf 131955220676686) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 16443482325) (lf 8658067577)) (node (lf 50031738740763) (lf 103916399648939) (lf 139103053652125) (lf 3211577)) (node (lf 4362346525) (lf 47834058006599) (lf 132506789159081) (lf 3424615))) (node (node (node (lf 43433863536651) (lf 136349911810076) (lf 43433863536651) (lf 43433863536651)) (lf 11879686285) (lf 113813011087502) (lf 68727597867061)) (node (lf 17044108140563) (lf 133052988022930) (lf 118761685827734) (lf 3293443)) (node (lf 120409073868939) (lf 35738221912093) (lf 1585337443887579216) (lf 3178821)) (node (lf 160532187676712) (lf 127007486173319) (lf 1062978719843958954) (lf 3457393))))) (node (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1646665) (lf 68727060930667)) (node (node (lf 81605370651179753903570950) (lf 113260301500446) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8707709976289488486540) (lf 62127843434513) (lf 139104933028083)) (node (lf 10256524826167014998022) (lf 4094107701) (lf 119311441666201) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 95509714816837451367415836) (lf 1585337443753263136) (lf 3342661))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 12175256455500821782538) (lf 139104396091565)) (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (lf 11745452175) (lf 12470512451469814947858) (lf 1693423836756607032)) (node (lf 84122774184073) (lf 35737953542169) (lf 12765570287405265141786) (lf 3408159)) (node (lf 1302559) (lf 7084401006900703232156) (lf 1612345298024710182) (lf 3162451))) (node (node (node (lf 2885902347) (lf 113259361976336) (lf 2885902347) (lf 2885902347)) (lf 32438747504683) (lf 1679437) (lf 16175169712)) (node (node (lf 5570224147) (lf 119859653066816) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 1744981) (lf 14020102025498287898684)) (node (lf 7969822190145161560200) (lf 1531963) (lf 6241820701) (lf 3309867)) (node (lf 35736342749213) (lf 12953526449) (lf 66528037642281) (lf 3375457))) (node (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 44535523139599) (lf 134156727894226)) (node (node (lf 46731190542357) (lf 131956025983066) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 1540282755446358086) (lf 1056889)) (node (lf 87421711769739) (lf 846779546229620890) (lf 1135028616360984732) (lf 3522875)) (node (lf 88521357631633) (lf 56630687883271) (lf 1925227) (lf 3342697)))) (node (node (node (node (lf 1006706695) (lf 3342709) (lf 1006706695) (lf 1006706695)) (lf 1324114368224616454) (lf 14564270279) (lf 68727060930637)) (node (node (lf 87420906365063) (lf 128653464518686) (lf 87420906365063) (lf 87420906365063)) (lf 26941189316623) (lf 5436416017) (lf 139104664576181)) (node (lf 87421443301511) (lf 12416622771) (lf 1117012018962530504) (lf 3293455)) (node (lf 103914386186381) (lf 103916399665309) (lf 194621209362531) (lf 3162443))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 97316511015049) (lf 2031736) (lf 97316511015049) (lf 97316511015049)) (lf 35737416622125) (lf 118211795902611) (lf 136905641107641)) (node (lf 101715094462601) (lf 66524816023577) (lf 120960977617098) (lf 3522847)) (node (lf 10551960966121102983190) (lf 1581215) (lf 127558852821158) (lf 3424599))) (node (node (node (lf 13624254603) (lf 131951059927056) (lf 13624254603) (lf 13624254603)) (lf 58827831894059) (lf 6241787981) (lf 64329148555347)) (node (node (lf 10403094675) (lf 133053792796736) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 14564368595) (lf 139104127525053)) (node (lf 50029859676187) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3522863)) (node (lf 35736342749201) (lf 696393) (lf 136905372803303) (lf 3490145))) (node (node (node (lf 1171471) (lf 102265050841116) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 12322848423588720590862) (lf 133605831098546)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 1378133375302656018) (lf 119311441748167) (lf 1056833)) (node (lf 102814874558603) (lf 35738222026781) (lf 778271) (lf 3375425)) (node (lf 106113677893785) (lf 127007486189767) (lf 1630361895557480490) (lf 3178861)))) (node (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 95668787273862) (lf 14564270217) (lf 13429788193594314162220)) (node (node (lf 113810124972175) (lf 1425454) (lf 113810124972175) (lf 113810124972175)) (lf 1360113478899384334) (lf 50033618231379) (lf 139104664330421)) (node (lf 118208171532423) (lf 12685090997) (lf 1117012018828214424) (lf 3162391)) (node (lf 121506572181645) (lf 139100906021021) (lf 16242262243) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 129206375243915) (lf 62129454063665)) (node (node (lf 792713258540826760) (lf 119859250413626) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416622097) (lf 133605361377491) (lf 1121530463204868280)) (node (lf 119307280490633) (lf 136902151184565) (lf 120410617757850) (lf 3260709)) (node (lf 88521357615247) (lf 105565599940766) (lf 127008761233574) (lf 3391835))) (node (node (node (lf 11476885643) (lf 86871619387416) (lf 11476885643) (lf 11476885643)) (lf 10994736881380184383498) (lf 15906480331) (lf 1666395641519816786)) (node (node (lf 12013723795) (lf 119860592590926) (lf 12013723795) (lf 12013723795)) (lf 132503030833297) (lf 14832836821) (lf 139104060407996)) (node (lf 50029859659795) (lf 1414162721943142426) (lf 121510733389981) (lf 3277107)) (node (lf 2214830105) (lf 1745101) (lf 136904835915945) (lf 3309923))) (node (node (node (lf 43433863553039) (lf 126454307012636) (lf 43433863553039) (lf 43433863553039)) (lf 12684992683) (lf 113813011087502) (lf 66528306159669)) (node (node (lf 954862087250813074) (lf 138554169589866) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213598867) (lf 972895731106496662) (lf 3227907)) (node (lf 120407194820747) (lf 68723570860077) (lf 6376054863) (lf 3506497)) (node (lf 864779649745649808) (lf 127007083520135) (lf 129207851638955) (lf 3285391)))) (node (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 50033081294923) (lf 139104127639757)) (node (node (lf 113810124955783) (lf 1572928) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 63228026216531) (lf 1135043461982617780)) (node (lf 1253401) (lf 16443220149) (lf 50033349713947) (lf 3375389)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 56631493189671) (lf 3490127))) (node (node (node (lf 900812294652502150) (lf 95667175669776) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 129207314768011) (lf 13577380161131920359472)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 1089990970954121427) (lf 68727329366109)) (node (lf 7969714099905612644488) (lf 136902151184537) (lf 8389369947) (lf 3211559)) (node (lf 10671546511) (lf 11806492703664571351072) (lf 62129454243881) (lf 3178845))) (node (node (node (lf 1155085) (lf 113259898847256) (lf 1155085) (lf 1155085)) (lf 129205167022219) (lf 15906480269) (lf 134706483716307)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 132504104607889) (lf 14832803989) (lf 8658067569)) (node (lf 50031738707987) (lf 103916399648923) (lf 1135028616763703500) (lf 3309881)) (node (lf 2214797329) (lf 56630687899719) (lf 136904835670185) (lf 3457383))) (node (node (node (lf 25840603750407) (lf 138548935098396) (lf 25840603750407) (lf 25840603750407)) (lf 15906250925) (lf 5436465229) (lf 66528305913909)) (node (lf 17044108140551) (lf 1482805) (lf 118211594469526) (lf 3326211)) (node (lf 6862900449933387776138) (lf 68723839311917) (lf 1585318752055590944) (lf 3195205)) (node (lf 1417385) (lf 127008023044231) (lf 129758144315562) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226615d82c51131 0x226441f82b91089 0x22662b6846a907f 0x1cc14a48fd8906) (w 0x1f6e41687da91ff 0x1dbc392c82d0e49 0x240e416876e9203 0x11e2482c15d035d)) (q (w 0x1c1c3bc49078132 0xf0c38287768ef3 0x205c40a49098e5a 0x16b2486c7731217) (w 0x12ec005490f8b22 0x244e28383d89223 0x1f2a48ac82d0e91 0x161240ac815102e))) (q (q (w 0x1a9248bc1d30ade 0x1c943e349198b76 0x1c2441586da9237 0x247e41687c6923b) (w 0x1f1c490c82d1055 0x24962c289238db6 0x1f7a3b0c82d0ec1 0x249e2d387df8e06)) (q (w 0x204a494c027042d 0x246436d89219242 0x1d2648187489257 0x1792496c4390a5d) (w 0x9423d492f846a 0x24ce41687f89263 0x10c41ec49359056 0x24e6383872e926f)))) (q (q (q (w 0x20443f8493b8362 0x24f60fe86150e6a 0x17e2389c7d10e25 0xae41e1493f8cbe) (w 0x250e41a86da9283 0x1cbc36d8707106d 0x1d343ff872a8e5f 0x251e08984fc928b)) (q (w 0x74c4a4c15d0361 0x253612782949297 0x2a4a7c7c70b09 0x20643aa495185ee) (w 0x7f417887310eab 0x25561b883bc92a7 0x1dba4abc30f05f1 0x1cdc0fe49598ec2))) (q (q (w 0x186432147378df6 0x2576343866a92b7 0xf424afc6190bf1 0x81237dc6fb0f06) (w 0x20843e44783866a 0x17643584961903e 0x259608888a292c7 0x259e0888507027d)) (q (w 0x1ddc4b4c7d10f9d 0x1e724b6c58312d7 0x1f443cf479d8ffe 0x25be1cd82048f3f) (w 0x6b44b8c91b0b05 0x20843b841ad8ade 0x5c40054973903e 0x5bc005497582da))))) (q (q (q (q (w 0x1ed24bbc16b02df 0x25ee3e38979905a 0x1d8a4bec7050ec9 0x25fe39387639042) (w 0x234a4bec97d0f75 0x260637781ef0dc2 0x20724c1c6ef118d 0x59c005498592f2)) (q (w 0x1c043c3498782ca 0x11d24c4c73b07a2 0x12e4005498b87f2 0x20c641886da931b) (w 0x14d23c1c33b0f05 0x244a4c7c555085a 0x12dc27a49138a06 0x1d36381874c9323))) (q (q (w 0x23524c9c09b0015 0x222246ac8870af2 0x235646a857b0aee 0x26560ba81770015) (w 0x22924cbc90d0d4d 0xb9c1a949998ad2 0x267606a811c9337 0x1ca43d7c8170f5d)) (q (w 0x1eaa4d0c4eb133f 0x1c1c40147ab905a 0x1c1c3a749a38c7e 0x269e2aa83d8934b) (w 0x207a4d4c7ab0f8d 0x1c1439649ab9042 0x26b628486b48e5b 0x1c1638287cf0b05)))) (q (q (q (w 0x1cea4d7c77d07a1 0x1ad2380c1fd0e02 0x1ccc0fe473b8d0e 0x26c6279847c8e67) (w 0xf024d9c3b31139 0x1a1c33449b592d6 0x26e64168798936f 0x20843db49bb8f8e)) (q (w 0x11ea4dfc7ad137b 0x1a1c35849c187da 0x1b9437688d09387 0x11bc3ce872a938b) (w 0x27263738892938f 0x23424e5c6250c8d 0x22ba4e6c6ef0dce 0x1bbc44f49cf8dce))) (q (q (w 0x11d402a80a493a3 0x26840d949d388f6 0x1e6e40b879a93ab 0x21fa4ebc43b0a5d) (w 0x20aa4ecc37106de 0x240e36d83c11206 0x3e2484c9090365 0x25140d940f98626)) (q (w 0x188c2fe4945852e 0x19222fec42f04b2 0x21da311c22f046a 0x21de45c888d029a) (w 0x6ca41ac7d11069 0x1b9c47c49db8e5e 0x105432449dd8dd6 0x278638187fc93bf)))))) (q (q (q (q (q (w 0x278e13b82830bfd 0x11ea3f4c82d0fd1 0xadc1e149e587fa 0x202640b880893cf) (w 0x1dbc402c82d1009 0x27a62f18648905b 0xd124f5c3fb08f5 0x110a4f6c1ff0406)) (q (w 0x27be299853708aa 0x8624f8c56b1145 0x25cc1df42198462 0x27d63f4881c93e7) (w 0x22024fbc4ab07b1 0x27c4c949f98ade 0x27ee40986a89327 0x2a4fec56d1141))) (q (q (w 0x9d410249ff822a 0x280e40c86f09403 0x28160fe80030e62 0x1a9a503c24904a2) (w 0x20844034a098cea 0x282e1568646900f 0x4f2506c24f0531 0x1d241e04a0f815e)) (q (w 0x1bc40014749852a 0x26ac3fd46f18de6 0x1fee016847a8de7 0x1d2a508c6730cb5) (w 0x25641df474b9042 0x25664ac83549427 0x1d9a50ac0d50015 0x181436347078e0e)))) (q (q (q (w 0x285e1b888c28ecf 0x180a50cc7611039 0x11f250dc05700b2 0x16ec3544a1d8872) (w 0x288630c85fa943f 0x1dd23ccc9330f31 0x2292381c7fd0e06 0xda436a47fd8872)) (q (w 0x186436849338ce2 0x269e2a889a69447 0x136434d4a258a5e 0x28a60bd8532944f) (w 0x1b42515c7ff0fd9 0x1a6a516c6d7063e 0x28be36b86d1063e 0x1faa518c24f0bd9))) (q (q (w 0xc4417c4a339042 0x43c085800a946b 0x28e630286d6946f 0x190a51dc70706a1) (w 0x1d2c3f54a3d8ba2 0x1fae4c989fc8e97 0x1b5a4c9c6050bd1 0x20643d34a3f89ba)) (q (w 0x1e3a520c77d0f4f 0x1a4436a478f9032 0x226c15b884e9487 0x291614482b91137) (w 0x1b1a44dc83f1135 0x27d43634a478c0e 0x292625b853693eb 0x1f72525c6070c79))))) (q (q (q (q (w 0xfb41ec4817902e 0x293e1bc8870949b 0x2946015802f09fd 0x11d2529c4d707b1) (w 0x10b41ec4a5587da 0x191c11d85e294af 0x105c1ec45e38c86 0xfec27f4a5989b2)) (q (w 0x297620783d894b7 0x1a7252fc4d107b1 0x298635886b90636 0x298e2dc86710d61) (w 0x299619285b90d71 0x1782533c30f0685 0x29a635886b5047e 0x18aa535ca2b0bd9))) (q (q (w 0x29b636886d50506 0x1b1a3a7c9a30e9d 0x1df2384c709103a 0x1df61e880031406) (w 0x268e366831f0d3d 0x1b424c4c98903f9 0x133c2974a0389b2 0xee01d83d894df)) (q (w 0x29c637086ef11a5 0x1602539c40f0801 0xf5c2b24a75936a 0x12442c245638ac6) (w 0x20063e888008acb 0x251a53bc4b709f1 0x137433349479226 0x29ee258853314f3)))) (q (q (q (w 0x1ac253ec43908e9 0x1ad22efc5df0a0a 0x13e253fc6b1047e 0x2102540c4ff081e) (w 0x2a1644b8a8380e6 0x14ca543c91b0b01 0x6ba544c53708aa 0x1c9a545c5790202)) (q (w 0x25fc0d84a8d9042 0x25fe1b881cf06a6 0x248636d89210d4d 0x248c2c04a8f8ce6) (w 0x2a4e4de882e9523 0x14fc54ac6db0a42 0x1df254bc5690dc2 0x199a20fc41f0846))) (q (q (w 0xa0c36844238b22 0x14bc02c84429533 0xa0c1024a9b8a66 0x1ba44cb83be953b) (w 0x2a7e22d862c932f 0x2a862f7834f0cb9 0x1c2629087090f69 0x17a23dac2db0c89)) (q (w 0x104c01f4aa38c0e 0x173c3244aa58046 0x13ac4d48584954f 0x2aa61b888b09353) (w 0x24143dbca8d0f6d 0x1df2546c15d0a4a 0x192224bc4a1092e 0x1aa4555c2ad0b72))))))) (q (q (q (q (q (q (w 0x1492556c32f0786 0x2a7a557c421029e 0x2a7e324864304fe 0x2ac63dd87d11285) (w 0x1ee63f687ff0f71 0x1fb621085ef0a42 0x2ace0d8891b0b09 0x6ba55ac075090a)) (q (w 0x4044d04ab7829a 0x12ac22049a19516 0x7401f4ab987b2 0x13fa00ec0bd0172) (w 0x14fc2924abb87f2 0x1640288478957b 0x2b064bd8580957f 0x1db43cb4ac38a46))) (q (q (w 0x2b1600184290dfe 0x10bc563c61f0bf1 0x1f3e40087ce9593 0x20062de848d0c71) (w 0x16b42db8235042d 0x16144dd846a9597 0x2b3e2408584959b 0x20d636d88350f61)) (q (w 0x1b6a568c7c90b01 0x9e41304ad3905e 0x2b5e2a68a9095ab 0x20ba56cc53f1521) (w 0x207e36d881f1042 0x1e1c1e8482f8d82 0x2b6e40e86c28f0f 0x15f256ec9730d8d)))) (q (q (q (w 0x1ec2415c82b123e 0x2413047b18fa2 0x1c1c41b491f85f2 0x2b8636d835715bf) (w 0x2b8e27a802d09f1 0x11d2572c1e11521 0x18e2573c4790052 0x2ba624188fd0f32)) (q (w 0x2bae571840309e9 0x2bb623a8ae70809 0x1a0a577c4830c79 0x24d436d46838612) (w 0x2bc62dd85a0926b 0x2bce3e587af09d1 0x175c2d782310d71 0x1e063c083d095eb))) (q (q (w 0x2bde2d7802f0801 0xff42db4af98b5a 0x16b449785b695f7 0xd761ae82f8925f) (w 0x1b4257ec5cf0d61 0x5741ab4aff8d0e 0x2c0e11d85e09603 0x1492582c42f15d9)) (q (w 0x1e141e84b0782ba 0x19bc18a869e8f0b 0x20543524b098cce 0x169c11285cc9617) (w 0x20ac36d42258b42 0x2c362ed82049057 0x1ad2520ca4107a1 0x1f443dd4b0f8a16))))) (q (q (q (q (w 0x1f460be85368f77 0x168256fcadf0db5 0x15443684b118b72 0x17e402d84409627) (w 0x2b7c1a94b158bf6 0x1e6e3cd87dc95bf 0x1f7616e82d70409 0x2a4e36d8a930a45)) (q (w 0x2a58bc27704c1 0xfe427a4b1981ae 0x2c7658c84f89637 0x190a50cca190d89) (w 0x1d40d84b1f8b9e 0x1d44e381b09643 0x3e606880f8938f 0x268a44dc3b91135))) (q (q (w 0x1b9448c49a389ba 0x245e37789169233 0x24123f5c7eb13f1 0x15a455e49058aea) (w 0x15963758564957b 0x2ba24a5c56f1295 0x15ac4d44ae98dd6 0x29d63778a749353)) (q (w 0x2ad2566c56d1599 0x15a456c4ab58af6 0x26862b789a095b3 0x271a561c5691585) (w 0x1ba44a749c78af6 0x1bf637e8002929f 0xa37fc6ff0005 0x1bdc00146f58dea)))) (q (q (q (w 0xe37c80028def 0x7f237cc73103f9 0x1ce40fe47318e6a 0xf463bf83d083fb) (w 0x1b6a39ac8370db5 0x208439046db9066 0x1c463ff87108e43 0x1c8a38ac77b0e29)) (q (w 0x20643ea47238ef6 0x1dee40c87888e73 0x1cf238bc8190e2d 0x20643a1473d9032) (w 0x1dfe40d87908e87 0x1cca37ac81b0de9 0x206c1e847339036 0x1bde40886f687a3))) (q (q (w 0x1e02398c8110e61 0x1fdc3d247819022 0xe3fb80028f13 0x1e52387c7c50e1d) (w 0x1f1437e47918f8a 0x1e163e287848dfb 0x1bfa3adc76d0eb5 0x1b8c4aa46ff8eda)) (q (w 0x1e562ba8a8c8edb 0x2b623d2c1d11569 0x7344d047c58dc2 0x2c1ff84c08fab) (w 0x7fc4f447f781be 0xefa3ffc62d04fe 0x116c323481186de 0x17042e189889033)))))) (q (q (q (q (q (w 0x208648e876e9037 0x17b2419c9350c79 0xb6c1024837869a 0x2686325895585aa) (w 0x178a4f4c42d15d9 0x134453c4a8d8c4a 0x19a4269866e94f3 0x2b663138204956b)) (q (w 0x11d4591c0550889 0x9fc3164b2588f6 0x1bfa593c6430c92 0x2ca60d981050206) (w 0x2bf2595c37f0e01 0x1c0c1e04b2d8d12 0x2b741e04b2f86e2 0x2cce06c84c09663))) (q (q (w 0x19ba59ac0df0981 0x8ac3804b378b12 0x2cee37986c29673 0x2cf61e1890d0d51) (w 0x191c32182ad0b72 0x2d0624a866a967f 0x125459b4b4385ce 0x173c54f4b3785ce)) (q (w 0x18141568b30953f 0x2cc62e786430c92 0x109a419c6071065 0x10b423c4b458096) (w 0x250c39681ae968f 0x2d2e3bc83be9693 0x1c225a6c81d0d89 0x8125a7c6070842)))) (q (q (q (w 0xefa5a8c337067a 0x101423d4b539042 0x11145aac055000a 0xe5c36a4b5795da) (w 0x2d6e13c862e96b3 0x2a5aec5f90c06 0x2d860478b5f8116 0x1f9a5b1c6710cad)) (q (w 0x186458a4b658dfe 0x184c3c287f296cf 0x2da63f185c88fe7 0x10e429a4b6b8e66) (w 0x2dbe573800a96db 0x2dc608081c51691 0x9ec5b9c3990409 0x183c4c44b7585b2))) (q (q (w 0x24d431c4b778c22 0x2dee18b820496f3 0x14d25bec69114d9 0x1b425bfc41d0292) (w 0x10e45ae4b818d22 0x2e162e78af89707 0x18fa5c3c6710d69 0xc7c36b4a6394c6)) (q (w 0x68c06780f69713 0xa427f4b8b834a 0x2e3e22a85f8971b 0x129a5c8c1dd14e9) (w 0x108454a4b939482 0x2e564b4857c952b 0x1722415c4831055 0x44427c4b97845a))))) (q (q (q (q (w 0x156c2ae83d89733 0x1fd25cec6d71737 0x135c5014b9f8e02 0xefa5d0ca2f1407) (w 0x125427a4ba383c2 0x23f647e852107b6 0x13f427a80d90989 0x184e3f88612974b)) (q (w 0xfcc5d3c5d10b59 0x2eae04086fe9753 0x85a5d6c4950a45 0xf445b44baf8056) (w 0x2ec62c88ba896d3 0x13f25d9c4110c85 0xb7c3244bb58222 0x2ee62c88b08976f))) (q (q (w 0x1aa25ddc5910bf1 0x12b433346838d06 0x1a0c3524bbd8d1a 0x2efe1f985b48d07) (w 0x11aa5e0c68f0cd1 0x12a25e1c44f0896 0x12a627384eb018e 0x2e5e3528b970d4d)) (q (w 0x8125e2c0d90015 0x1f042a74bc78746 0x33425247c18f02 0x17e2252c6590cae) (w 0x2d25e4c61b0866 0x2ea41ec4bcb88b2 0x114c22585e8979b 0x2f4638087e6979f)))) (q (q (q (w 0x16025e9c3f309e9 0x2f5e3628bd592c2 0x8125ecc22f042d 0xc5417c4bdb862a) (w 0x16dc20885ae97bb 0x2bce579858097bf 0x2c525c8c36f1721 0x2f862c88bbb08aa)) (q (w 0x13d25f1c3ff09f9 0x25c40d74be59766 0x2fa620a895a97cf 0x8125f2c61917ca) (w 0x197c3694beb8462 0x2fbe3b783c297db 0x2fc6089810d0015 0x130a5f6cbed1629))) (q (q (w 0x1db25f9c53501ba 0x240a5fac2c3065a 0xbc10b4bf786e2 0x2fee1f084e697f3) (w 0x2ff61ea83f31749 0x2ffe1e985d1164d 0x14d2600c41d0a69 0x2406e84438886)) (q (w 0x256a601ca9b0986 0xe541024c058ba2 0x248449983be980f 0x30261c88c069267) (w 0xf62605c701101d 0x2d6a606c5570aa6 0x2d6e2fc860308b6 0x956398874504a9)))))))) (q (q (q (q (q (q (q (w 0x250a3a2c11717c5 0x1afc2f447058e0a 0x30462778530981f 0x16b2609c6250da1) (w 0x2bd45fcc5af17f2 0x305e21983d8982b 0x13b6251810309d9 0xf6260cc61b0bf1)) (q (w 0x14041ec4c1b8bb2 0x17542d64c1d8a0a 0x30862a2857c983f 0x2be62d6840f15f1) (w 0x308e286850b07b1 0x173c57e84dd14c1 0xf542ec8a60984b 0x2fce5f9852e984f))) (q (q (w 0xefa614c33f0d71 0x5b42994c2b86e2 0x30be1b883c0985b 0xf842328c0f0949) (w 0xe8436b4c0f844a 0x1bfc26487869863 0x2b1e2198ac69867 0x30d634983910da9)) (q (w 0x195a61bc6350d8d 0x169261cc8311012 0xc7c34e45a58b72 0x187457a82049877) (w 0x30fe1d286d6987b 0x8dc35c4c418c42 0x310e30c85db0c8a 0xb82622c6930409)))) (q (q (q (w 0x2cbc31f4c4784ea 0x31261b88a74965f 0x20d45fdc49f17f5 0x27ce4f986c4906b) (w 0x2bfa625c4bd0cdd 0xb5c3254c4d934e 0x31461b88b30989f 0x23f2629c7cf0b05)) (q (w 0x1b4a47ec9b912f2 0x115c2974c558c0a 0x155457f4c5788b6 0xe761ce8b7298b3) (w 0x2dce25b8c571839 0x316e34582f30cd5 0x316262ec20105f1 0x2ca5b9cc1d16e6))) (q (q (w 0xe5c2b04c5980ca 0x317e3438aff0da6 0x2bfa630c6270da5 0x12c44d383d90c4a) (w 0x199c59a866898c7 0x836009820c966b 0x16b260ac5911829 0x103c5764c6587f2)) (q (w 0x133c4964c6788ea 0x31ae2168bf298d3 0xfaa636c42f07b1 0x1bfc562878d079a) (w 0x148c00c80490186 0xf3627484e70a42 0xb1e16387330ea5 0x1d4e1fd893109f9))))) (q (q (q (q (w 0x31be1ea869114d1 0x2a638c4d307b1 0x10a2639c093011a 0x1a1263ac9af0f1e) (w 0x31de32b865d060a 0x1b4a63cc69107b1 0x2df41ec4c7b8c42 0x31ae1eb8c6a96fb)) (q (w 0x2e064d38b8107b1 0x1ade33883250d6d 0x14d263ec7cf0c79 0x641f54c7f981a) (w 0xf32640c4e909ce 0xfb45d243cd893e 0x14c23c4c8387aa 0x10f4643c603190b))) (q (q (w 0x2fa4501850e9913 0x135c6344c8b8c32 0x32361f7847498d3 0x1b1260cc42f1831) (w 0x20542c04c8f8ce6 0x6c3c583e8902b 0x25ba00dc5a307a2 0xf542b043e9873e)) (q (w 0xafc161870092df 0x324618089528587 0x11ea649c41d08f1 0xf6c2d04c9598e6) (w 0x32663458204992f 0x1a0264dc45514a5 0x10f423c4c0b9816 0x327e3448666993b)))) (q (q (q (w 0x5ec29b4ca1895a 0x10bc23c4ca3897a 0x329e22b8642994b 0x11d2654c5cf1316) (w 0x17645934cab885e 0x2a1c4a44cad87b2 0x32be25d84f8950f 0x2c1260ac5cf1829)) (q (w 0x35c4ab4b0587a6 0x2fa450183d89963 0x8dc3244cb38c32 0x262c591847a996b) (w 0xf5c2874b2387f2 0x10542874cb787a6 0x32ee1f68b249973 0x178c23c84570ffd))) (q (q (w 0x329e6538b268fff 0x14ca65ec45514bd 0x12c436a866d06be 0x25e41e6466d8d1a) (w 0xf362c087c70f56 0x1ad265fc75705dd 0x1e144064cc198f2 0x331617386689987)) (q (w 0x18e4663c7cf0b09 0x332e2dc8b269993 0x11e41ed842d0b42 0x11cc2984ccd88f6) (w 0xf6c23d4ccf89fe 0x334e1fe847c99a3 0x2fe266ac4b30a65 0x12f46164cd78b9e)))))) (q (q (q (q (q (w 0x336e1fe85b499b3 0x2c6a66ec4cf0989 0x337e1fc84fd01b2 0x16b427e8235175d) (w 0x16b420a892e975f 0x2c2e58585848b5b 0x28ba670c31b0409 0x1ae2671c3d70c4a)) (q (w 0x307a672c5d70682 0x330c63b4c1f87de 0x33a625d82f899cf 0xf0a675c3d70c55) (w 0x1dbc2c286a90c6e 0x20c448e89691216 0x1f3c31f4ced9286 0x33c6248856519df))) (q (q (w 0x13a2679c3f108f5 0x244c5da4cf5893e 0x33de0b281c0976b 0x2a67cc49f09cd) (w 0x19cc4cb4cfb8876 0xfb43a989d2932f 0x33fe4be835499fb 0x340625b83ed09e9)) (q (w 0xf4c2078be91649 0x341634986b49a07 0xf641f4845b0da5 0x135c20a85db0d56) (w 0x1b543128c789a0f 0x17642ed83e90dae 0x342634986d298f3 0x268634786c91341)))) (q (q (q (w 0x190a685c70706a9 0x2d42686c3d908b6 0xcf435c4d0f8c4e 0x344637e880c867b) (w 0x189436886ab0c85 0x31e66838c789a27 0x1592683c4d90d39 0x81263ec49118fa)) (q (w 0x285268ac2d905a6 0x19ec5bb4d17957e 0x11640354d198cfa 0x34760a985229a37) (w 0x2f1268fc591125d 0x199c4564bc58056 0x21b42a688b09a43 0x349625b88ac9a47))) (q (q (w 0x1504458839710d9 0x14fc6244d278a7e 0x34a633588ac9893 0x34ae1c0854d14e9) (w 0x12e427f84730a6d 0x34b619788ae88e7 0x30ba697c36f0781 0x22824b6c53f12da)) (q (w 0xde43634d3188f6 0xfec296847c9a67 0x171c5bb452d94b6 0x19cc6944b778b8a) (w 0xe3c1024d358ce2 0x56437f43938726 0xdec1df4d3782aa 0xc243624d398652))))) (q (q (q (q (w 0x1be269dc37b077e 0x30ba69ec2af0566 0x13f269fc37112b2 0x56c37e4d41949a) (w 0x15045c84d4382ae 0xdac19383be9723 0x290e2ad8a429a8b 0x351e15782b303f9)) (q (w 0x2f6601382a117b1 0x199a6a4c2a30c8d 0x25226a5c4d9099e 0xed44404d4d9236) (w 0x35460ae87a49a9f 0x225a6a9c3b5112d 0x16446a54d558132 0x356604e847c9aaf))) (q (q (w 0x22b26adc4cf0981 0xc4436a4d5d9a96 0x22041d7889e9abf 0x358e0e881e31ac3) (w 0x2b126b2c2110409 0x3742974ac5808a 0xe8c36a4d678a6a 0xbd617a88ac9ad3)) (q (w 0x27526b5c3af1101 0x8442d749d58202 0x2cce2678b329adb 0x35be2c0897b0a41) (w 0x26fe29389bf09cd 0x14526b8c9bb08d9 0x1a0a289c51307aa 0x5ac0d045159986)))) (q (q (q (w 0x250a341c39702d7 0x8e45524cc38dde 0x5aa6b9c0b50172 0x16ec59e416b81da) (w 0x33c0d24b3d8572 0x106400e40cf8346 0x86a00ec0bd0482 0x10541ec421b846a)) (q (w 0x16446ab8af91aeb 0x2c4a88c4a9aef 0xbcc34586689897 0x35ee13d86469af3) (w 0x22826bec45b0bc5 0x12442418841012e 0x53c2ba81b09aff 0x36061f783d8829f))) (q (q (w 0x1440054d83931e 0x361e05284789b0b 0x36261fd809308f5 0x1e4a6c5c9a70a65) (w 0x2f1427e47938e62 0xb2c3234d8d89ea 0x1d3e3a782969b1f 0x14ca6c2c0251b09)) (q (w 0xf026c8c3d909ae 0x2f74333495992b2 0x18343614bdd8cde 0x365620784029b27) (w 0x19ba6cbc4ff09f2 0xc543374d99896e 0x28126cdc4b70cce 0xbe4337426b84d6))))))) (q (q (q (q (q (q (w 0x36426cec4b71b36 0x7844314d919512 0xdbc0ec83c09b3f 0x296c26784fc83b3) (w 0xfcc5654da187f6 0x180c56a85f89b47 0x36963a585ec95ab 0x36426d3c4150b69)) (q (w 0x21826d4c4f91502 0xfe42db486193fe 0x36ae0df89f893ff 0x1fac0ba84731145) (w 0x27e44fe856b1332 0x14b44fe47eb9b56 0x26640e081770016 0x15ac45189f90fd6))) (q (q (w 0x5dc4d885368a5b 0x5de08b800b0876 0x27f24d8c3f307b1 0x27e429689f102ee) (w 0x228a0bbc7eb1332 0x5dc0ba81c1022a 0x15ac4cc89f90fd6 0x14b61fc8aca82ef)) (q (w 0x1fae10582091409 0x161e52587cf0b0d 0x1b54369845b0ac1 0x36ae12788a893e3) (w 0x6e60bb81b913f1 0x16e43388b3b0c75 0x5da59dc6b90d6a 0x33ea6d6c9f9037a)))) (q (q (q (w 0x36a44f584790972 0x6e42b488a51b5a 0x33ee403865a8373 0x11ea6d6c9a50525) (w 0x13bc23d4daf87f2 0x105420884fc9b63 0x6e60dc89fc9b67 0x3652366c6cd1875)) (q (w 0x30ee27f84f90052 0x365601380290b6d 0xf626dac3f309f9 0x263c1ec4db7899e) (w 0x2664239800a9b73 0x26c0bb81bb036e 0x27e40dc89fd013e 0x6de1e98cba82ef))) (q (q (w 0x14d20dcc2b7185d 0x228a0ddc1690ab2 0x362a0bbc56b02ee 0x11ea239c3d90962) (w 0x16ba4cccb270822 0x115423c49f98b9e 0x32ee04f89e493fb 0x1ac26ddcb1f18cd)) (q (w 0x10442024b119622 0x36fe20784049b7b 0x3960a880e5030d 0x8120a8c5d90c85) (w 0xc3c1b085fb0c42 0x370635a8a7f12ae 0x1b542948c1d1669 0x19a41b083590c06))))) (q (q (q (q (w 0x1aca294c6870cce 0x14a46bac9571aea 0x19a433380df1b82 0xd7430045298d0e) (w 0x1b4436984550622 0xe54369435d8c3e 0x255c18782050c42 0x14a2300c6b514fe)) (q (w 0x37c1ae86011a96 0xd7634386690cce 0x7fc11b86490c5d 0xf6420a86b30686) (w 0x35e41d585fb1846 0x37c1ae8d7506c2 0x14a66a586690cce 0x18062fd84570c05))) (q (q (w 0x233447d807512fd 0x237442788bd1122 0x271c597889492ff 0x2cbe3768487058a) (w 0x211c47082c51a7d 0x220c24389c69a7f 0x2102243c8b51086 0xffc28849c7965e)) (q (w 0x2c13082150b6e 0x37c1b082f90406 0x2b2c2778400965f 0x35d6002825d1912) (w 0x121c44f89c71a7d 0x4f40e1897f1302 0x255c12282e7165e 0x235401683db0626)))) (q (q (q (w 0x8c05b8ae707fe 0x5fc0a48d950536 0x8542db87f70a6a 0x80c13083b50016) (w 0xeb406f836105f2 0x186c2f08d7504c2 0xf4c22d845708be 0xd8417c82030402)) (q (w 0xc4e2dc80df0c02 0xa9432385b70bc1 0x2cd413084ef0536 0xc4c2fc8433086e) (w 0x255c10082030d66 0xf4c300836105f2 0x199c06f835d0a52 0x20f2189cd4b0cd2))) (q (q (w 0x211a243c077010a 0x121e243888700e6 0x18fc2488483108d 0x120c664452994e2) (w 0x2144ed47f78dd6 0x120c6b8858491ab 0x74c440497f8dd6 0x21124e3c89f1303)) (q (w 0x21ca597c88503a2 0x332645a8887029a 0x17ea69fc54d0b01 0x10045654d718c3a) (w 0x11ea200c441000a 0x10f400583fd1b2a 0x328425883b10802 0x18046b88a6907b2)))))) (q (q (q (q (q (w 0x8144ab825b0c06 0xc4c53f86b5061e 0x1006334866701be 0x221c574c3e115d1) (w 0x22264448891111a 0x70c05e81d3165d 0x278431d88aa965f 0x22aa650c3c30eea)) (q (w 0x29c46508d758572 0x32865978897064a 0x23244618ae91189 0xeac4448ca1119a) (w 0x2cd45c183b30762 0x19a433380df12ae 0x14a2444c605083a 0x23ea294c8cd107e))) (q (q (w 0x242437188c58dda 0x1cac4f085291136 0x22040bb8b2f0366 0x2f467e8897090e) (w 0x36cc1a180fb0256 0xc941d983b10756 0x106444484190b72 0x9fc20083d50baa)) (q (w 0x180430185fb050a 0x96c6b885b906ba 0x1ad4187820512ae 0x37c18986b114fe) (w 0x11b2189c6690cce 0xae446144018906 0x14a631c863b0906 0x22aa444ca3b0e69)))) (q (q (q (w 0x1344262489b8c8e 0x8c41a249098a56 0x205640a86a69477 0x16ba574c5910b6d) (w 0x13442604b2f8b22 0x28fe51f869a9707 0x1a62650c6210bf5 0x124446e4699947e)) (q (w 0x150443f4a3f890a 0x26e4236487f8a7e 0x35e630c864499fb 0x11aa6e0c7d90b1d) (w 0x1084236446b8842 0x371625d8d969b87 0x23aa6e3c53f1161 0x21fe43f88750a9a))) (q (q (w 0x22826e4c6870da5 0x26ac3b34dcb87c2 0x373622d862a8ecf 0x2d026e7c66f1159) (w 0x14fc4524b418ce2 0x374e17b88ac9ba3 0x37363698dcd0da9 0x375627c8ae30231)) (q (w 0x35c26ebc2790409 0x5c429a4dd984b2 0xf841124ddb887e 0x37762418582844b) (w 0xae46efc5bb0c75 0x177431185ae9bc3 0x379616e82049bc7 0xbba6f3c039027d))))) (q (q (q (q (w 0x288a6f4c301018a 0x19125c4c6191712 0xe443694deb8b9e 0x8dc3254ded8d26) (w 0x37c630c86d29bdf 0x1eb26f9c4210a49 0x5cc29947ad9356 0x1b7c3038b789beb)) (q (w 0x31260bb8c4896f3 0x17aa6fbcc1d1ab5 0x103c4874df9849e 0x175c2d74dfb882a) (w 0x9642f28bf89bfb 0x8bc5fc425983fe 0x37e06f82f89bff 0xf62700c59106b9))) (q (q (w 0x1640c14e038baa 0x381e21c84789c0b 0x249e2c589270db5 0x2baa704c7f90c71) (w 0x10a2705c4f50822 0xf4c4cc4e0d8f26 0x383e2ed86489333 0x3846375879d0db5)) (q (w 0x10ac3a6804b0529 0x26bc29f878f0db6 0x183c4918c210afa 0xf7449a86eb0c7a) (w 0x15b4708846d08de 0x51a025c4830dd6 0xf7603380b11226 0x12e24188330095)))) (q (q (q (w 0x1fe429c8a390c79 0x28e6241891d1056 0x22c2610c68f1ad1 0x12e042804b1472) (w 0xb464d899d0341 0x228423d8479081e 0x273c1d788810096 0x4f44518c2302ee)) (q (w 0xf744558897028e 0xb7c16780ad0162 0x2672167c067055a 0x105c09e80b5004a) (w 0x283c23c43dd8a1e 0x244c6c484551a2e 0x6740d284d707ba 0xf761d783cb059e))) (q (q (w 0x5040a3801f1a2d 0x11e406a8a0e933b 0x308c2ab84550306 0x6944ce83dd157e) (w 0xebc1e582cf033a 0x12c45041838756 0x81437580f10306 0xb7c16982d91156)) (q (w 0xf141e383c9055a 0xebc44083ad112e 0x15fc6a688a48097 0x1caa1eec539181a) (w 0x17c0d880a90e22 0xf740d081a50292 0x117c6dd471183a2 0x116c6dd499d88b2))))))))) (q (q (q (q (q (q (q (q (w 0x22844ce81a51936 0x1c4424884851156 0x5dc61185090a1a 0x22ac6dd88a08e23) (w 0x116c1ee8491090a 0x14341d5889d1936 0x7440bb8c230a12 0x68a1eec3af1102)) (q (w 0x6c4054814900be 0x15943e989390e2a 0xf744aa88ab0922 0x21040e8871101e2) (w 0xf24156804b150a 0xebc44083c5075a 0x142445183ab113a 0x1504548404b82ee))) (q (q (w 0x116423c43dd8392 0x21454280b51142 0x1b5a388c89700de 0x22a445887158c3e) (w 0x160412785390a9a 0x1c943a687c7052a 0x7240a681b10e56 0x2145a388a0933b)) (q (w 0xf74452899d00de 0x1894684895487bb 0x1b8437588b11156 0x5dc025886d07ba) (w 0x225c1e282ad1846 0x22741d78881075a 0x2af4458404b8756 0x11542198d13114a)))) (q (q (q (w 0x22a430d85ff083a 0x1d3414a8245049e 0x6c4393872b137a 0x225c15682df150a) (w 0xeac44e814d075a 0x21641d78881038a 0x2a9423d43dd8096 0x2a1438888a105b2)) (q (w 0x225c1e4806f010a 0x1c461d78881075a 0xf7445586eb1339 0xeb444b83c5055a) (w 0xeac44e83af1102 0x2a1a1eec04b0e22 0x303445888a50dc2 0x22824cec5391736))) (q (q (w 0x2b9c507c8ab0906 0x17fc0b8800b0c36 0x374421985351ace 0x22c437085850b02) (w 0x91412788a90e2a 0x1c943a687c7052a 0x11640d14a398e56 0x25240a488a50a6a)) (q (w 0x7344ce8a390362 0xf4c38883dd10da 0x225c1e283c9055a 0x22741d78881075a) (w 0xf7602588590756 0x68437081491691 0xf6452184db1162 0xebc44083c50792))))) (q (q (q (q (w 0x125c29e8524933b 0x319c452841d02ba 0xf8424a88a1125a 0x229c10589d509d2) (w 0x101c20a840f0b6a 0x93412788a9133a 0x26f43d7874d052a 0x1c9c394872b040e)) (q (w 0x225c15681b3128a 0x4041d5889d075a 0xf740e68c1d1146 0xebc440804b10b2) (w 0x36c4f2800a933b 0x1acc0d083230bc2 0x13c1ec84d909b6 0x11e4102840f1ae6))) (q (q (w 0xb7c16982d908f6 0x1bc0428a851142 0xf141e383c9133a 0xebc44083ad112e) (w 0x34c216cc3dd0096 0xeb444b806f010a 0x22aa4cec3af1102 0x1bac45488b117d2)) (q (w 0xa542c0824f0dc2 0x1cac392874d0f8e 0xf64207899d0366 0xeb444b853909ae) (w 0xeac44e83af1102 0x10742a08524933b 0x22844968c67114a 0x275427483e1092a)))) (q (q (q (w 0x1c9c4de814d114e 0x227455b87290f5e 0x228c08081cd0756 0x34fa4eac3af1102) (w 0x1b5445588b10dd6 0x297251cc6ab0b9e 0x28e435985b509b2 0x81c12788a913aa)) (q (w 0xeb444b8945052a 0x1f1c395874d133a 0xeac44e8ab70e4a 0x30744518101039a) (w 0x1b24a2c3af1102 0x11e46b989d5809e 0x2a1445082d308f6 0x21b44a2806f010a))) (q (q (w 0x4040e6899d05b2 0xab41ee8c1d1146 0x225c1e283c70792 0x21641d78881075a) (w 0x9142ff404b8096 0xf760a6886c85b3 0x200a025c1770095 0x21b431f814d1276)) (q (w 0x21040d281d10922 0x814169827d150a 0xab426e869509c2 0x68c43644e18dd6) (w 0x6c40a4814d1277 0x9f431f88031272 0x210417281d10922 0x22ac37582ad150a)))))) (q (q (q (q (q (w 0x17ec64482609007 0x120c30388a11152 0x24743fc863f0c76 0x1a2c458862f0b2a) (w 0xeb41d582050d26 0x18fa4a2c8ab0dd6 0x744248853918a6 0xb4e16988411006)) (q (w 0x13841ec85d5128a 0xf1415688ab0dd6 0x22741d78881075a 0x8ec2dc86b50756) (w 0x12c0bb83c70d72 0x1a541ec44e18792 0x1ad427089550bb2 0x13861e3804b0d72))) (q (q (w 0x91c34ac1550fd5 0xa5414b81b1049a 0x1b6c4a1874d0e5a 0x229c0e888b10dc2) (w 0x2a1442082ff0d26 0xab416f89550b9e 0x30340d04803912e 0x5240a688a510da)) (q (w 0x21b24a2c1b11292 0x5040c180fb156e 0x251404287111142 0x13841e98897078a) (w 0x8ec10182e50642 0x1ae41e481771006 0x22741e3804b0d6a 0xeb41d788810756)))) (q (q (q (w 0x28e6375872e933b 0x22840a480850369 0x5040c1819d01f6 0x734436885900ce) (w 0xb9451c899d0392 0x13841e282030642 0x5dc40188ab0476 0x12c35a86b90792)) (q (w 0x22041d5889d078e 0xb961d68897075e 0x1bac17282d30409 0x8ec0bb88031156) (w 0x12c35a86b90b72 0xf141e383c9055a 0x22741d78881075a 0x14e449d404b8756))) (q (q (w 0x160c02f8149029a 0x1cb44b480a90362 0x210424889430e26 0x22ac15686e5150a) (w 0xf141e48d1512aa 0x12c45783ab113a 0x7441d683af1102 0x345442083af1102)) (q (w 0x228c5b8885880bf 0x7e00f803c8153 0x228201ec0f1028d 0x156443642d3810a) (w 0x21423c88a085cb 0x22041d6889700de 0x19c419144e1875e 0xd4c36280e305ce))))) (q (q (q (q (w 0x1c843b189ab030e 0x1602071cad106f2 0x273c29c832382ee 0x273c0bb89230096) (w 0x14e441547138096 0x3c445581831142 0x210442c886d05be 0x1c4c0e881cd0392)) (q (w 0x12c1e283c7139e 0xebc440817700be 0xb3c00f41838792 0x3c401e81a50282) (w 0x2b9c6c3401f8402 0x381201ec3af075a 0x69406780f514ae 0x228455f803d1a36))) (q (q (w 0x22041d588410f4a 0x1c4e0a48203075e 0x1c44390c72f0361 0x5240e680f507b2) (w 0x17c02589cf10b2 0x1c461d7888102ee 0x6c43c380790dfd 0x113c24680fd01fe)) (q (w 0x2a444928b491272 0x200e26381cd0e6a 0x1c440d2806707b2 0x52438982df1156) (w 0x21644e783ad112e 0x22040bb805f003e 0x60c1e383c5075e 0x228200fc04b0792)))) (q (q (q (w 0xf442088a51aa2 0x116403380630a6a 0x6840d180f507b2 0xeac44e83c5003e) (w 0xebc440817700be 0x12c1e48183139e 0x136c0788516803f 0x145c40188aa807b)) (q (w 0x1c4c16782df10b2 0xf40d081a50292 0x225c1e283c7003e 0x22040bb805f075a) (w 0xf240c189cf075e 0x13e4054401f8096 0x38a01ec1770282 0x1b5445880638a9a))) (q (q (w 0x17c1e283c70642 0x53402589cf02ee 0x22040e483ab113a 0x18a054c183075e) (w 0x2512031c1c9029a 0x115c27089430e5a 0x1b5c36a869707b2 0x72405480631162)) (q (w 0xf141e3801f10da 0x5dc02f83ab113a 0x60c4e783af1102 0xf200fc04b0792) (w 0xfb42078439097e 0x228416f847b0c56 0x1bc0428a8509c2 0x225c0d781b101f6))))))) (q (q (q (q (q (q (w 0xf541e98203075a 0x1b5c0e4814d003e 0x18c45886d50d1e 0x12c0bb805f139e) (w 0xf241e383af1102 0xeac44e83c50306 0x12c4e781770e5e 0xfb43ea88a2807b)) (q (w 0x2aca031c47b07b6 0x18c45080850906 0xb3c4558859039a 0x13403582df015a) (w 0x21b40d081a50292 0x225c1e283c7007a 0x5dc02f8203075a 0x60c4e783af1102))) (q (q (w 0x7c1e9804b0792 0x22ac2418584807b 0x210439282df0f8e 0x38e04287a50362) (w 0x2284031806f0e41 0x273c1d6889701c6 0x21640e6804b003e 0x17c054886d01e2)) (q (w 0xebc440803d02ee 0x2284042897e8097 0xb7c05688ab19e6 0x1074027800b00d6) (w 0x5740d188a50a6a 0x21640e6804b0292 0x2a443680f101da 0xf1400f83d3007a)))) (q (q (q (w 0xeac44e83ad112e 0x22040bb805f0406 0x7e0c183c9075e 0x22b201ec69707b1) (w 0x347c456404b921e 0xf4c1eb851080bf 0x2a62788b3280c7 0x2422071c4dd0d99)) (q (w 0xeb444b40f581ba 0xb3e3468b128307 0x2c1a1e2c6e3185d 0x1b7c52543c78aea) (w 0x5ae1c7816a8793 0x291a270c6dd191d 0x15c467a46cd8dbe 0x1c4e2b98aae8e23))) (q (q (w 0x2522390c57b1641 0x15cc5fd472f8aea 0x13b62bc84ec8fab 0x330a401c6dd1a71) (w 0x15b43fb49098ade 0x248e3758ddc8fef 0x2e8a49dc6e51bc1 0x15cc41a49458dde)) (q (w 0x25260ee8d2a906b 0x2a3a495c6e51255 0x15cc3f6499d8dba 0x27a61e989e88fdb) (w 0x27ca415c6eb1055 0x15a44b649f38dc6 0x26fe2b889be92db 0x34ea51cc6eb18f9))))) (q (q (q (q (w 0x15443364a478dc6 0x14a637585288cdb 0x2c2a2c3c6df0b0d 0x15e45944a4b8dce) (w 0x295e3778ae48af3 0x2cea543c6e9167d 0x1ba45564a8f8dbe 0xf362b483cc955b)) (q (w 0x33e2400c6eb1001 0x14146414aaf8ae2 0x10062b684009567 0x2e42491c56d1245) (w 0x15b44bf4ae58ad2 0x6e637181b892ff 0x2a52415c56d1055 0x1bbc4b64a958ae6))) (q (q (w 0x2c1e3718bf692db 0x3142585c6ed1679 0x1bbc5984b138dde 0x2ca61b789029643) (w 0xf84242807708dd 0x1c34044456b8ad6 0x1a7c334470d8dee 0x945c64b31956a)) (q (w 0x2cee16886489667 0x2bda59ec5390a65 0x2622487c90f0b22 0x16ec4554af784e6) (w 0x2d1e2c585a2967f 0xbe01785ab0435 0x86e470848510a5 0x2dc641d848510e5)))) (q (q (q (w 0x11e41ed841d137d 0x1e6e3cd846e937f 0x2e362d78bdf0bc9 0x1d76399875d0661) (w 0x17ec2fc805b04c1 0x172e5e885ca9723 0x1aca5d1c09f19e5 0x18043174bd1863e)) (q (w 0x10842f74bf78bf6 0x190c22f8b2697f7 0x314626984f8985f 0xfa0c0c0d50301) (w 0x117c0364c538832 0x323e04c80b698fb 0x1b5a3dcc7b90bdd 0x1a646304cc38c4e))) (q (q (w 0x134c34e4cf58c4e 0x1da639b87688d3b 0x334a67cc673115d 0x12dc3334cd38142) (w 0x345e25b8ae29a13 0x14d268dc0ff0dfd 0x10fc3e84d1f82e6 0x1b3437983c88fa3)) (q (w 0x34ae16187868de7 0x294a34cc6990da5 0x34c627c84ff081e 0x373434c8ceb0d35) (w 0x34e61f8847699d7 0x2cf269dc41d0a6d 0x207c2704b3d892a 0x2d043624d4d8dba)))))) (q (q (q (q (q (w 0x1eec40e8b418a46 0x2bb26a8c943123a 0x24745a64d878872 0x250c3cf8470969b) (w 0x337e66f800a9b77 0x1b526e8c3430d69 0x1b2c3224a999532 0xb6c70746cb8d66)) (q (w 0x37864e583d89bbb 0x31e435a4e058d22 0x31e632485d91c0a 0x381636986410d65) (w 0x2532708c14d10e9 0x31e26d2c24f1b4a 0xb546ee8c451c0a 0x37761f48c7998f2))) (q (q (w 0x3842702c6870d65 0x176c3654e1182ba 0x1b2e63c8ddd05b6 0x10843ca4c799a1e) (w 0xe361c686d29a1f 0x2b8a5a8cb510d95 0x1ab46304a5f94be 0xb54365864518c3)) (q (w 0x191663c8b51073e 0x20e2365cdab1139 0x1aa0edc1db03ae 0x1360d281a1009a) (w 0x21aa035c6e71249 0x228a5a8c15302ba 0x220463cc8590202 0x22a46e188a09b57)))) (q (q (q (w 0x181420e85ec9b87 0x36b66d687349bbb 0x2642709c4b71b51 0x382a70ac411082a) (w 0x16a406b800b0876 0x29e468b89910cd6 0x38541ec8c9b09ba 0x14cc5448e131492)) (q (w 0x1b7c36d4c9b896e 0xa4c021826a9c2b 0x285427c4e17852e 0x38661798bc0942b) (w 0xf02650c25b1941 0x175c19e4e1b8572 0x1419c8118867b 0x19c2af4e1d8012))) (q (q (w 0x233270fc1a1033a 0x22a241fca45107e 0x23141de4a45929a 0x1b8c56e48c58eda) (w 0x8dc1714add8eda 0x1bb437488f885c7 0x388e3038df89c43 0x11ba712c0d709f1)) (q (w 0xb7c3234e2787c2 0x1492715c6191c53 0x9fc05c4e2d99fe 0x1cc0d84e2f850a) (w 0x15143c24e3182ba 0x251619789449c67 0x203a595c37b1655 0x10c12b4e358586))))) (q (q (q (q (w 0x30de61b87049c6f 0x38e62a485450f0d 0x1a061848e350d01 0xa5a662c6711989) (w 0x38ca71ac2931c6e 0x85457d4e338a92 0x172e11685ca95f7 0xa4c14a8013041d)) (q (w 0x38ee030819c9c6f 0x38da5b6c17316d9 0x195a71bc6f90e7a 0x12f45144e3d892a) (w 0x390604989e49c7f 0x2f12721ca2b0bd5 0x10e45734e458876 0x392621d84789c8f))) (q (q (w 0x1aca725c1590de1 0x8446fe4e4d8b9e 0x1cc430942118b22 0x181c7218e148c27) (w 0x342e68587348e63 0x2d4e2b781d316a5 0x186c6fec42f0bfd 0x186c21985fe9c9f)) (q (w 0x394e23285a09ca3 0x39563378ab50981 0x2d064d589bd1681 0x15bc0ae853f17cd) (w 0x174c6bc4e578dc2 0x34ae2448d2a9af3 0x1a1272cc5411a39 0x17643244e5b8996)))) (q (q (q (w 0x397e26d81a49cbb 0x1ac2730c6870da9 0xf6c2d246c98d92 0x169c20585cc8b4b) (w 0x116c1ec4e638b46 0x392a732c64713be 0x93c4444e4b82aa 0x196472d865c9113)) (q (w 0x163433b86589cb7 0x1bf2733c7d703fa 0x1b52734c07f00f2 0x18643234e6b8d1a) (w 0x399626b8e649cdb 0x266c29f815d1681 0x10841e34e6f82ba 0x9d413f85fe9ce3))) (q (q (w 0x19243148c1a9ce7 0x93c1a84c1b8c8e 0xd440648c909ceb 0xc5c3694c9186aa) (w 0xcb449e4e778636 0x381420a8b029cf3 0x10545cd4b038e76 0x39ee39d8e051cc2)) (q (w 0x18fa73ec5390da9 0x185a73fc9e10906 0x113430b4b9f973e 0x3a0e2e886489d03) (w 0x2e72742c41d08ed 0x28cc2f74b9d947a 0x2c1a743c58b15a6 0x2143974e898572)))))))) (q (q (q (q (q (q (q (w 0x3a367348d469d17 0x692518c4211461 0x174c3244e8f80ca 0x25464a888ac9d23) (w 0x58e37b871d02c5 0x1bde10285db1155 0x11da38ec2b71081 0xb041e14e9387b6)) (q (w 0xe1e3b483869d2b 0x37aa3b4c53f0d89 0x9ec6f54e978be2 0xb5c60d4e998506) (w 0x3a6e37088b09837 0x3a7645385cf1155 0x28fc4238483109d 0x3a7e17988ac947f))) (q (q (w 0x235a750c07f1a85 0x16042c2853f090a 0x135c20a85109d47 0x2d32752c6b50d66) (w 0xb743244b4d8a7e 0xb4c4404ea78bb6 0x34b6696885885a7 0x1ad2754c2b91205)) (q (w 0x2cd2755c6930672 0x187c6fe4ead8d0e 0x1a1c53f82049bfb 0x31b663685f89d5f) (w 0x1c6249ac9350c7d 0x2aba084c1090dea 0x1244455471987b6 0x14742744eb19082)))) (q (q (q (w 0x250c5488b490f62 0xadc03b87488a3b 0x330e1ca8cc29d67 0x2bba38ec71d0781) (w 0x1f3c4914aef8572 0x33bc49147cf95de 0x14fc4244cef8906 0x1bc43f74eb590a6)) (q (w 0x13ee20184fa9d6f 0x1e1a75cc7851a8d 0x53a75dc54b0a8e 0x5745a44ebd9272) (w 0xabc3808eba9d7f 0x2b7a760c32d0652 0x54c4394ec385ce 0x14ec4c44ec591ae))) (q (q (w 0x1cb4146872e9d8f 0xdc44a18b071a16 0xa341aa4ec982ba 0x3b2e3bb87650782) (w 0x1492766c5cf0d71 0x2b4c38289bd0892 0x1940d14ecf8a7a 0x3b4e074800a9da3)) (q (w 0x22c276acb2b1c71 0x57444e4ed78f8a 0x3b6e033819e9db3 0x1ae2768c3a51da1) (w 0x68276ec3d90bb2 0x20ea76fc0f10746 0xe946e44ee186de 0x3b961028ee38c42))))) (q (q (q (q (w 0x3a42773c0f10281 0x17743244ee985ba 0x1cf410745dd85ba 0x1b8c7644eeb9a7a) (w 0x3bb603080b49d93 0x15f2754c6ed1d51 0x1a2c35a4eef8902 0x181c46e4ef18672)) (q (w 0x7744364ef391b6 0xd042eb86b29deb 0x3be60ee88729def 0x3bee37781dd1651) (w 0xcce19986fd0ebd 0x3bf61d48281033d 0x3bfe0af81610df9 0x31b61ec861f18d9))) (q (q (w 0x1df22e6cb650b99 0x7244384f018932 0x2c061278b009e07 0x1c4a782c625163d) (w 0x1ee41e347138a82 0x6a429147b9849e 0x149a0d4c49f0e22 0x1b02783c15b084a)) (q (w 0x8ec50046c1930a 0x28061cf8cf4930b 0x1c4c0e48ebd0f79 0x191447a4713810a) (w 0x2132784c8f711e6 0x3c2e45d888f1c62 0x3c362a08971029d 0x3c3e101839b1b99)))) (q (q (q (w 0x236a788c2171719 0x23ca789c8b5129a 0x225278ac8bd049e 0x220a44ac8c10e5e) (w 0x2ada78bc8b5010a 0x1d9c3234ab78392 0x3c2e78588e48ecf 0x37e278cc81d0d99)) (q (w 0x7844664f1b8b16 0x73442e4f1d90ce 0x78442b4f1f83a6 0x40428e4f2183a6) (w 0x7340e488548a3b 0x215c0eb886a9e47 0x3a2c4734f239e46 0x77c41d4f25917a))) (q (q (w 0x86a0edc1db10aa 0x86e2c285810a7e 0x3c9e0e881df10ad 0x3c9c41e81cd1071) (w 0x217c0eb88729e4f 0x219c0eb887a9e53 0x238477986c69e57 0x3cbe110820e9e5b)) (q (w 0x280228ac4cd0a29 0x18645c84a018406 0x3cce6a58b089e63 0x23aa79ac4831249) (w 0x160410d8eb51d46 0x225644a88ea8437 0x3a8e460815d11d5 0x145a75ac5ad09f9)))))) (q (q (q (q (q (w 0x5c42984f3787ae 0x3ad61fc8eb49e73 0x2c6c5fe8e451315 0x2e341fc85ad125e) (w 0xe2c0f883ca925f 0x1f1c2428cfc9637 0x33f61fc84fc971b 0x27ea722c25f0c05)) (q (w 0x57446b49fb923a 0x6cc0d780851e2e 0xe7e1cf8c7a9e2f 0x13e427f840f0a2d) (w 0x289c628869a98f7 0x247435f8e0898a3 0x120c2dd892b1056 0xb6e16d8e909c13))) (q (q (w 0x204c244848d0a29 0x24740358a911256 0x8b43ae45158b76 0x24d62dd89349e77) (w 0x20ee41d849110f5 0x314a79ec6cd11cd 0xa1463e4c538482 0x20fe144883e98fb)) (q (w 0x11aa2bbc5771c4d 0x15a472c446b8ae6 0x2ade2b78ab69c4f 0x280272cc5751e0d) (w 0x1bb44a04a018c8a 0x2b3e2b68ace9283 0x3bba6efc6e51bbd 0x80c67a4eef8dce)))) (q (q (q (w 0x15be2b78be699eb 0x2d4a5f3c6eb19e1 0x1b845a64b538dde 0x15ee2bd88d4969b) (w 0x36ea46ac5691e19 0x1b845484cf18ae6 0x6a62b881a89b77 0x39ba2b8ce071999)) (q (w 0x3546c24ccd8ad2 0x2b3e3738ace9b0b 0x1da22b6c56d1ddd 0x15cc6f947698dc2) (w 0x2b761b88adc8ae7 0x33ba2bac5751c61 0x1bb45774cef8dd6 0x20ce36f883295df))) (q (q (w 0x1f3a2b4c5691699 0x72446a47cf8dda 0x2d363708ccc91ab 0x15da666c48508d9) (w 0xf5c2214df3890a 0x110e4f784c309a2 0x269c36a8ce30079 0x3d607a8d3093df)) (q (w 0x32fa718c6550bdd 0x359c0054cbf8006 0x17fc14e84789cdf 0xd4c5a18d1c853b) (w 0x24ba777c76112f2 0x31944ff8eb5046a 0x3ad625b852e925f 0xf62783c14d06a5))))) (q (q (q (q (w 0x1cc0a74bd397a6 0x53e45b886f1086 0x254c39f8001041d 0x9bc18182210e66) (w 0x253458083550532 0x1d8c3a68001849e 0x1cae0ae87270e56 0x377a786c2e71601)) (q (w 0x25ec2b94c5598aa 0x3cfe0a985411246 0x220a7a0c1530ae5 0x7442b2414f829e) (w 0x3c7c79088849107 0x3c860ef88449e3f 0x3d0e45981e110b5 0x22f443383711289))) (q (q (w 0x359a47dc8cd11f6 0x2d6c6b34f458872 0x5c463f4f478872 0x38ee0f68e3a82e3) (w 0x2bca6dcc3ed1b71 0x14dc29a84950a72 0x331e663863e95e7 0x1224196832915ed)) (q (w 0x1fe44a789411276 0x2bde48e8ea90ede 0x24aa790cf2110b9 0x123457b85150cea) (w 0x4f257bc2b9126a 0x2b527a4c0e903da 0x2f1c0d04f4b8872 0xdc01c8b9b1da2)))) (q (q (q (w 0x3c0c4424f4d81d2 0x3d3e256866a9e07 0x21aa7a8c1ed0339 0x3c0e78181dd03a6) (w 0x3d4e46181d3110d 0x22327aac5590a65 0x2d27abc8c903a6 0x14fc61b4f598072)) (q (w 0x247440e8b0706e2 0x3d6e1b68700986f 0x3ec4bc8bad1b2d 0x120c491856f0f8e) (w 0x3d762ac887c975b 0x3212410c82113cd 0xcb474a4c8580b6 0x3d7e54683d89d2b))) (q (q (w 0x3cc4510827719e9 0xf4c22b85e29ec3 0x24ca7b1cb2508ea 0x3cc2499c91d0ede) (w 0x2f5a7b2ca2104ee 0xc546af4f678ce6 0x357e1348952862b 0x233a7b4c1f90099)) (q (w 0x232c46488b31e36 0x36c06e866e919f 0x78c0f088389e37 0x3dae53c855e9073) (w 0x2d32780c4a31e01 0x39d27b6c76306e2 0xff42ca4f6f85ce 0x1421c8a1d15aa))))))) (q (q (q (q (q (q (w 0x36842628a5a943b 0x1a347a74da1800e 0x3dc602a847a9e9f 0x14ba421cee11085) (w 0x5d466a4ee1886a 0xf5c22b8bf299ab 0x3dd64b983c49ee7 0x100a421c843077d)) (q (w 0x2afc29a4f778822 0x26c64e4f798876 0x3dee25c8a28993b 0x14ca770cee11535) (w 0x359c5b74a15942a 0xa7c010821696df 0x19242da841b0c46 0x12c454d441b8ba2))) (q (q (w 0x4546574f7d87ae 0x3dfe0028444995f 0x1b27c0cec506a9 0x1b605a80bb04fa) (w 0x19a27c1c9b11321 0x3e1635a8a7f14ce 0x2be27c3c5f108e9 0x8bc7074f898b9e)) (q (w 0x3e2e66b85cf0b5e 0x2f72379c3710de5 0x3da7c6caeb0b22 0x13445cc4f8f81a6) (w 0x23842b988ea9f23 0x3cf447248eb91ee 0x26f4475852311ef 0x1cda475c1771356)))) (q (q (q (w 0x291c13487a9044e 0x1b1426584a7078a 0x9427e44a7877e 0x3342534f3d8052) (w 0x129e1aa88eb06a6 0x23ae45080751081 0x3e4e36e86df11f1 0x222c4438a95111d)) (q (w 0x5dc0ae85229f2b 0x24147ccc7b71f2f 0x1ddc4b4821a9f37 0x1dc210dc177078a) (w 0x86c1df82ad0ece 0x29c444f83711a5a 0x2134242896c8437 0x3cf420147679196))) (q (q (w 0x3e760e988ca9e7b 0x211a7cfc1d3118d 0x231a423c8c303c6 0x21327d0c84903c6) (w 0x3144a94fa383c6 0xd4c11382bf0602 0x1c1c1e283bf120a 0x3cb441487791272)) (q (w 0x235c461815d06e2 0xafe538888711ba 0x223a482cf9f1115 0xae46d249539f3a) (w 0x21740e288849b4b 0x72c42a41c590e2 0x15cc1a686cc8397 0x28ac3dd881d0bda))))) (q (q (q (q (w 0x1b7c70a8943123a 0x227a70ac1770c0e 0x3e7e42c8f9d83c2 0x21926cfcd9f118d) (w 0x161a7d2c8cb03c2 0x161e62488cd0906 0x89c265860d1815 0x291c61587690d8e)) (q (w 0x181c41b44cb86e2 0x161c26588cd0d9a 0x1de42b984210a42 0x1f1c3f489790fa6) (w 0x5dc2c087c91356 0x231c1b888f68997 0x209e5ca88268b0f 0x5dc47385870906))) (q (q (w 0x232c738888491ef 0x1de44bc83c5118e 0x5dc2c087d30f8e 0x23847a982be972b) (w 0x302e0bb8a90857f 0x224424188270d99 0x209e0bb837103a6 0x120c1e3897b0af9)) (q (w 0x108441388cd110a 0x23dc605895302ee 0x239c7388890904f 0x108441b857292a7) (w 0x354241bc7e912f2 0x2d024bdc1771d86 0x2d7c717499b9336 0x191c22d862d14be)))) (q (q (q (w 0x297e0bb8b068c5b 0x2c1e1e983d50abd 0x191c36282ad1ee9 0x157c7c2845b0ce2) (w 0x13e454f84d10b26 0x29c429c81bd0436 0x158c0f381e506e2 0x21241278eb28437)) (q (w 0x3acc420484991ca 0x1d9e1b88767049e 0x213430289f51461 0x1d9c15682b70c8e) (w 0x29c429c884906e2 0x2cdc290476786e2 0x10841278e750bde 0x5dc3f489790ec2))) (q (q (w 0x32bc583862c9093 0x27d61568a5e8c5b 0x225c45087670c5a 0x210210dc21b076a) (w 0x444773476783c6 0x19c435a8d2d040a 0x20741de86c5064a 0x21244544a318ede)) (q (w 0xab416e82d71462 0x158c29c87670c5a 0xed444b88a114e2 0x229410d81c306e2) (w 0x1dc5c685828437 0x2bf2316c177090a 0x86c44f47678d16 0x28c62108e2c8437)))))) (q (q (q (q (q (w 0x191a59bccaf1f19 0x13442af845b13ea 0x86c5838347166e 0x1bdc19c8f9e93eb) (w 0x178c32f8e730d6a 0x2f842fc86470c86 0x13442af845b08aa 0x2c1c3188347166e)) (q (w 0xebc44f89f50436 0x5744bd421b9162 0xdc453885391102 0x182c5c949f58436) (w 0x86c4404b378ada 0x164422d8f6a8437 0x1d844cd4b4197c2 0x1c824cdc76f0ee2))) (q (q (w 0x25c60bb848512e2 0x27d645289f5113d 0x57c33d8b370d8d 0x25ec2b489ab12d2) (w 0x193456989431f2a 0x3e5a59bc177111e 0x1db25c6c15d19fe 0xf9413885a10d46)) (q (w 0x1b1c2b6841f0fe6 0x25a440b815f0cf6 0x15a454b87791356 0x2b4c4a1883112f6) (w 0x221c449888d0e6a 0x107e0bb8371171a 0x1ef44d287070001 0x22a444b8573010a)))) (q (q (q (w 0x1664450815d075a 0x3e5a000c64d0a72 0x29e458484951562 0x5dc29c80010b26) (w 0x12547cc8e8a8003 0x206254bcaeb112e 0x164c53c855f003e 0x27d410d8001153e)) (q (w 0x13445754ab18dc2 0x2d045838d7d0abe 0x39cc40c4d519562 0xeb454b4e2d88aa) (w 0x116c49f4a978a72 0x32f419f855f0d6a 0x734575885909a2 0x86c6a888a1152e))) (q (q (w 0x2ac45a089f5160e 0x1c06b84fa8437 0x24fe16f881889f7 0x86e458821b1149) (w 0x19ac35a84fb12ad 0x3cb227dc4d109ba 0x232a4fac8c306e2 0x26f44bd857306e2)) (q (w 0x385254bc17715a6 0x5dc5a74ab18842 0x25ec54b8a16969f 0xd4c66286c4942f) (w 0x26e41ed846a952f 0x1b3424a881d09ea 0x22a4235c483169e 0xdc429c8f931156))))) (q (q (q (q (w 0x161a662c89f1142 0x3e4c29c8cc5103e 0x3e522c3c1770436 0x2ac44a9481f9f2e) (w 0x254c41588f292a7 0x2b4c4de88a1075e 0x86c29c81771f26 0x227a2c3c8a50b0e)) (q (w 0x5dc4cd495386e2 0x13f479e81c09337 0x23ec08881e51563 0x346247dc3471122) (w 0x12542908e0d0ada 0x184433e816115d6 0x225a0b0c1770c1e 0x120c31f83b5056a))) (q (q (w 0x171c5fa88c3110a 0x5240ae88fb02c2 0x1de44bd86c70d8a 0x2b4c4d589bd0e6a) (w 0x24743fc894312d2 0x20ac466416182ee 0x3e4c0b083711186 0x21a40888ab082c3)) (q (w 0x70c0f081491126 0x2b4c61b897b1eda 0x23e4468817706e2 0x158c5838b4102c2) (w 0x179c10d8f930a72 0x3e5c44041618b0e 0x12547cb8d6a856b 0x2c1c0b0853915d6)))) (q (q (q (w 0x161c5a08ad3137a 0x5860bb821b1f26 0x221c42f81cd0b01 0x584452458782ee) (w 0x1b34424881c82c3 0x23cc78a8a308cfb 0x2092434c177068e 0x19c42dc86c51cfe)) (q (w 0x231419286b50d72 0xc9454748258572 0x237446182b915ba 0x16a433448c59de6) (w 0x3c74088895709fa 0x1ad435883251856 0x1dbc40e86c50ce2 0x225c65788f31092))) (q (q (w 0x298a47dc347076a 0x26ac4f086c50906 0xae441287710eea 0x20961da889711f6) (w 0x2094466867d1195 0x19f61da8897118a 0x120c412c7c70af9 0x23344658607106e)) (q (w 0x19f4462c3711186 0x1c1c253467d82ee 0x258449187d30f92 0x5dc46244a79246) (w 0x22440e984ca918b 0x11ae23588cd0c9a 0x5740e9899b094d 0x193447988cb111e)))))))))) (q (q (q (q (q (q (w 0x231433e82bf08d6 0x193429c84e51682 0xafe0b086a10436 0x11ae30386c10ae5) (w 0x14842108b5b1151 0x197c362881d12f2 0x5dc24a85390ce2 0x11540b0821b14d2)) (q (w 0x228457584d10abe 0xafe4a982bf160e 0xafc36f86e31199 0x129e1d782bf8436) (w 0x1c9c33ec7631699 0x1ac42d4866691f7 0x1c1c78686689337 0x15cc3dc87bd0b12))) (q (q (w 0x22a42b9c15d0842 0x22aa3dcc8a11102 0x2204454815d08d6 0x1ee433888a108d7) (w 0x2d0429c83ad112e 0xafe25382bf0436 0x199c334833719d1 0x1b047cb47bd8d6a)) (q (w 0x17e423588871de6 0x19c457584950cbe 0x25c4420446b94d2 0x197e0f881c302ba) (w 0xf6422d845508d5 0x129c15f8b0709f6 0x58410d83470a72 0x266c27a41618dc2)))) (q (q (q (w 0x22c40b088a48437 0xafe0bb88fc82c3 0x29120e5c1c70395 0x4440e0889700de) (w 0x2cda235c3b503ca 0x11ac442889306e2 0x285c4d2814902ba 0x5dc53884e50e6a)) (q (w 0x129e16883b688d7 0x2d042b1853908d5 0xab44508b070a2e 0x11ae0b084d71cca) (w 0x22a424182b90de5 0xed444b88ab113e 0x14e4450846b104e 0x2b42235cb4114e2))) (q (q (w 0x23444498f6d03a6 0x11ae23588a489f7 0x217c4fa81e117a9 0x1b060bb8a711186) (w 0x132c4248f191e39 0x7844b646f38c9a 0x219424188cb0572 0x354c46286f311e6)) (q (w 0x2a7c360882711ee 0x2d0423586a10a12 0x11ae53881610a72 0x2b4c4d585e313e9) (w 0x23b2360c17714e2 0x2a540bb88f31c12 0x23d41b88b4e8de7 0x178c37988f911a2))))) (q (q (q (q (w 0x2d840e046f394e2 0x24147d08a970292 0x2a443b189ab0386 0x1bcc463837115a6) (w 0x125405484bb0d82 0x5dc53885931612 0x22c04789108d83 0x52442381c11876)) (q (w 0x29c429c897b1522 0x4440bb88c306e2 0x3db456846f383ca 0x1bcc462c8871ea6) (w 0x5dc53885391186 0x99c13085fe8de7 0x213c3f983b50116 0x19ec363856d0382))) (q (q (w 0x26ac4b4814903c6 0x250c4bd8a910ad2 0x179c1a3882b15a6 0x382446447f382ee) (w 0x29c43f9884f919a 0xdc442747f382ee 0x1fce0bb8a710fe6 0x178c3f9882b11f1)) (q (w 0x145c29c81e50222 0x2e4c20f47f389ae 0x57c33d856d110a 0x25ec2b4896902ba) (w 0x5dc538864d1286 0x13ea20fc4e512a6 0x91420f44fb82ee 0x18c42fc85ff0b12)))) (q (q (q (w 0x107e53884fb0bce 0x2b4c4668f6d1121 0x107c3e28f571c12 0x1fcc0bb8a7109f6) (w 0x116c22385390de6 0x229426b851708aa 0x2c1c2b185390d82 0x58426b855f08b6)) (q (w 0x1c1c7b7441f88d6 0x19c43e988970cd2 0x7845eb8581076a 0x217c46d84fb86e2) (w 0x15a60bb8a711186 0x21243e38f9f0b01 0x79c00e456d82ee 0xab415b864b109a))) (q (q (w 0x15b443281e114be 0xed444b889f06e2 0x15b62c9856914e2 0x3e7c35084cb1151) (w 0x15b4284864d0a72 0x157c22e845b0ac6 0x164c2b48a7109ae 0x58420f850908d6)) (q (w 0x13ec47244cb8a72 0x14e42658863118e 0x58420f850914e2 0x11ae0bb846b0b26) (w 0x5dc46b88c51185 0x2e541568e648997 0x209c29c84cb1e3e 0x29c429c846b0996)))))) (q (q (q (q (w 0x11ae0b0841f0a12 0x89c13882d91921 0x1c1c4d58c2b0d8e 0x29d43e987c90ef2) (w 0x3e7c0bb83710b02 0x193444f85090a72 0x115420f846b14e2 0x58426b855f08b6)) (q (w 0xebc000888085b3 0x645282d90dc2 0x22a430388370d99 0x15f43e387c91356) (w 0x5dc37088ab0906 0x1cbc666883c883f 0x22a449c89b90842 0x160424387d30f8e))) (q (q (w 0x24fc1d68f27112e 0x228420f81770a72 0x135c2af8539075e 0x445285090dc2) (w 0x22aa000c2d902c2 0x107e2f188a11056 0x2242235c01f1cc9 0x2a444158867039a)) (q (w 0x35cc42044cb82ee 0x125459980fb09fe 0x1e945618bad1cae 0x57432f8483039a) (w 0x11ac44088ab10b2 0x142437088a108ba 0xebc45281770a72 0x157c22d8b41083e)))) (w 0x58426b8563160e 0x22c416c80010a72 0x3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76171292748756839694975035),(1,220453289410566),(13,59485062437019035034756677438475403335),(14,8596975459854200217740),(15,1581233),(23,15637995687),(29,954875282531164297),(30,1139545409590984885),(37,1058473471284658290),(38,544755279439118145865691332752),(47,74962256311735308865028210),(49,119311374590104),(53,66526762369056),(54,61661120461090940959932552),(84,119861331779735),(103,8117414157133615882380),(111,116010960453811),(113,134706416558269),(114,703177750965524787600633831443),(122,8929219545404263325846),(124,116560246309013),(132,3172948079714691530758),(167,5801308944722386652897029327806496),(168,136905372827849),(177,27202970889757340920266758),(181,8117409665079062012051),(183,842259452384133254),(184,986399382491603083),(187,95),(192,8043492070650799120522),(193,1581102),(212,856757874586225719177164103711),(214,316940458302531670870973399054),(219,1053962174002225353),(220,96718677547955175890878481),(221,1139531115805270173),(226,7084261378817700397089),(229,702645109115854879),(236,96718788228419618215272465),(237,85772108693537),(254,222104838832168),(262,1324083581899038735),(264,9187573052624927580329),(268,126456253759655),(269,75264635376620353927962834),(274,7302553858654636807933867944697928),(298,32038452888361113923944458),(300,614090803705735664516096958635),(309,18438037404183536125165574),(334,8707921662516351344815),(346,12765858518331776712763),(351,1022603762376592206078753235018),(353,1842034374364004401),(355,33851841631294956146851856),(359,1139544312226996437),(361,113260301246479),(365,132506654875817),(369,8855301948225745174700),(370,139103053766684),(378,99517816004722),(393,1121530463943221474),(394,139102986346675),(401,193522637176864),(409,297122838540062315287765139462),(414,1121523315305357481),(430,1139547611231772898),(451,37478951172067865624117276),(454,1139544861982597307),(457,103916399558813),(462,106115557032093),(463,1139544861915488429),(482,11806479192865622065184),(483,12765561280205473407007),(484,13577366650333239574576),(486,2596433187516747221688384177684512),(488,216059672625224),(494,85765866643483),(500,139101174472872),(512,1504264403250921486),(525,1085494518286459078),(529,1099011915513651410),(545,599233709255209296722970951818),(569,9335146996416699236506),(579,927828394320977935),(587,27506272503542194532073478),(594,916177787583101432530488442964),(595,8892195436922919960721),(596,846853145309238580850876645446),(613,8855148807693183713359),(624,14020088512500852293692),(630,12618090908207934595091),(649,136354006220952),(650,316950131222090942203143372832),(654,38689094625429387980562457),(660,111228776327857510518947887),(662,8523413693780991524998),(690,1585329197549879313),(693,12322888959833657434129),(695,38689020788883260604366870),(696,886441239347285044121161228386),(697,4949509614492260563728624028868639),(698,86441553675605619815735313),(699,12322888959833724805134),(700,123623216985036756824997898),(701,4722722293080878473238),(707,106393072896298048308346958),(722,1612416773058781222),(726,9150666051479267909830),(741,36271648864101102483046444),(742,297139463225581012236298698758),(750,132504641413265),(751,1121530462063894697),(753,1117025214578606280),(766,8670987641972487217325),(768,129207784546474),(777,33853944816841031007174696),(785,16174620839),(790,38689020784402751794970641),(802,139104932995265),(822,9335147000265996673211),(830,126039482375444899532595231),(832,297140974715081595626671513649),(833,76472675500278829288685715),(842,2089234281818527575651939109789706),(844,9335169527061367193780),(846,1135041812513841332),(859,1121523865060548665),(868,9335174027911947329752),(869,128655343083563),(870,14020088508102268911676),(877,28455207006),(888,213856219643910),(890,216055242899462),(891,1121524412400894064),(892,213308745809960),(893,220457719136328),(894,222652312666118),(895,224851335921670),(896,224853617901608),(897,3023169),(898,576512435524599840),(899,3547451),(900,2596457946921700691196017059119164),(902,23575750664013640577925126),(903,3318031),(904,1540294300586926102),(905,3948013102773798428701),(906,1139539913106628796),(907,3186967),(908,1540340481685938263),(910,96719378807960052785602592),(912,10551893412126692425745),(913,3547421),(914,3383583),(917,5821333838919515698717910129434638),(918,3514655),(919,10551947470165694996494),(920,4612194984015730294826),(921,216057524879400),(922,28992077918),(923,220455571390504),(924,3187043),(925,1139547611231617208),(926,3186983),(929,3186987),(930,1040450275608092807),(932,316932297315451575566866841614),(933,2973999),(934,3481903),(935,316946806048744545341571121166),(937,118761685901447),(938,3186995),(941,3350835),(942,2361439975203838165016),(944,3383611),(945,3416379),(947,9187573055923462799541),(948,1711436585662898236),(950,11806479192865622130736),(956,3547457),(957,3187015),(958,3099395317538511470598),(959,3219787),(960,218258695880776),(961,106115288629401),(962,222656742391880),(963,224306009833544),(964,3285329),(967,3187019),(968,3318091),(969,181972664418344),(970,27808651491856696322809878),(972,3023183),(973,13245185627274198171662),(974,3481935),(975,3514703),(978,576504185093308433),(979,3187027),(981,3383639),(982,3121495),(983,3449175),(984,3514711),(986,1085497268139204777),(987,2842911),(988,4949509652879861495890230110543919),(989,3514715),(990,616567893005251421379734544570),(992,37480131907821365445066780),(994,8389353504),(999,34156139315207796238442528),(1000,1058466323049701515),(1002,12618090917005437362255),(1005,3383655),(1006,132503232192657),(1007,3481959),(1012,3383659),(1013,31131758528153741401669642),(1014,32342381650910976496230442),(1019,508966138500735008),(1021,113809588076679),(1022,129206509461594),(1023,623996742093032377856529334414),(1024,1657386792527913033),(1025,11806479223652350337056),(1026,3383667),(1027,3416435),(1028,3449203),(1032,96718788228419618752167965),(1034,38690090862203211298045984),(1035,3449191),(1036,132505983885488),(1037,36573880323514957748928556),(1039,57493857441348988631852450900605550651),(1040,38689094508318756245340177),(1042,1855553421529808976),(1045,7584055375),(1046,3039553),(1047,4722929496601989464156),(1048,28186771550),(1049,4612194984015461744688),(1050,4722884453457749270607),(1052,83572547919905),(1053,1080949682140225564),(1055,1080969473349263407),(1057,6490831634016568900885639239827472),(1059,927847086018904097),(1060,8377236837509392865375709563412527),(1072,48060409819999336426815512),(1076,39881586234721108129432972288642637850),(1083,8486340030308973068315),(1087,138553096110173),(1089,1585329197549871121),(1092,38689574254271261716135983),(1098,708177872841491411418101317646),(1100,1504246261309063238),(1101,15839133808),(1127,7342831510231565632045059540516911),(1130,4722776354418281652238),(1141,113259361591311),(1149,86749393237969451354644511),(1151,11142049619144025038865),(1152,2629919),(1153,4722789856972772868128),(1154,981890282486972449),(1155,113813010899089),(1156,28723126303),(1157,3449209),(1158,3088705),(1159,73450914556265487358607560),(1161,119311441690777),(1162,3383599),(1163,193519415730207),(1164,1693419988130340967),(1165,2892063),(1166,27717009502),(1167,6862999541770848927915),(1168,576527280542302264),(1169,1585329197416046624),(1170,70375053066272),(1171,38689869460746878073749542),(1172,95668787273871),(1173,544999334170386526),(1174,1058466873409683663),(1175,74962330121229603585056975),(1176,113812742267015),(1177,626464155521392693809531781152),(1178,38690090848697360352673840),(1179,954876934080757899),(1180,3547423),(1181,111225640025577860217970735),(1182,37480722275684918531293224),(1184,11806425149669892284448),(1185,28723642462),(1186,1441218405574606873),(1187,968386083359498375),(1188,563001634830286877),(1189,10551947473466041819150),(1190,11142315338119512449038),(1191,15200662103973998108704),(1192,842271545871089778),(1194,132504104632497),(1195,102266997989522),(1196,316932297315501115712523730970),(1197,139104396075240),(1198,1139547611231568050),(1199,1139543212648317130),(1200,3121505),(1201,1121530463808848073),(1202,87421443301462),(1203,64987179116067311202762888),(1204,3514721),(1205,2892097),(1207,995415378108162204),(1209,3121473),(1210,120407060603014),(1211,102814874558598),(1212,3383643),(1214,2842939),(1215,508950193568481294),(1216,10603733025),(1217,119859653386330),(1218,128105185681579),(1219,87421711769734),(1220,3099395317540793450536),(1221,127008023109834),(1222,986406530055225478),(1223,1139531116141191322),(1224,1094495120471548102),(1225,1630433364417462346),(1226,120407194820742),(1227,37783396492972694723559456),(1228,9298244509316563935374),(1230,563016481593081912),(1231,2810143),(1232,76473598089728629153702081),(1233,136355885326525),(1234,3547439),(1235,139103053766856),(1236,4722758340022389440534),(1237,3416445),(1238,1121530462063755417),(1239,213310893555784),(1240,1040449725651321031),(1241,1302586),(1242,13023977812529401692192),(1243,1139547611231699122),(1244,3383631),(1245,2892111),(1246,3416411),(1247,62569253608759576897404954),(1248,118211393167502),(1249,1139547611231748312),(1250,136352327802993),(1251,12886196257),(1252,136350046101534),(1253,139104395829424),(1254,16644571265),(1255,2031745),(1256,1572993),(1257,7637843854910089724038),(1258,918845935957803149),(1259,990912328639307915),(1260,1134992872366907451),(1261,4722789838828884639758),(1262,16644964481),(1263,132505715417264),(1264,3481969),(1265,129206173802669),(1266,127007485706375),(1267,96718788228417968880746513),(1268,1035948325181448397),(1269,118211392684167),(1270,136352328261805),(1271,626472622208528145703354466485),(1272,9335151499467107565724),(1273,37783211921949166198521888),(1275,986406530055766216),(1276,1121528813870399654),(1277,576527279736995896),(1278,121509928083598),(1279,1040455773166624934),(1280,1139543762806513837),(1281,139104060383445),(1282,1918659564040838266886),(1283,32340684347767820887670790),(1284,13872528070710057934904),(1285,16175169585),(1286,11142315338119445266446),(1287,16107814993),(1288,13651153631026661179442),(1289,11622025262927475834912),(1290,66499000725604620498452614),(1292,11622025295916583059516),(1293,129207784136843),(1294,599234011486632664189098901639),(1295,13872528070709923864632),(1296,1139543212648317098),(1297,1139544862318485724),(1298,1139531116342493384),(1299,1117027414004408500),(1300,990912328639144083),(1301,3481963),(1302,139104060407989),(1303,9335169527061367455956),(1305,3416427),(1306,103916332540050),(1307,87421443301514),(1308,4169450601098382671889),(1309,1116998273120764071),(1310,132506990731465),(1311,131955220938833),(1312,186372858675272),(1313,1139547609218121885),(1314,11142887295272188502030),(1315,114859759342597481028821024),(1316,1094495120404332698),(1317,4464634540575400001568),(1318,968390482010407111),(1319,7084252354570109820987),(1320,118211594215559),(1321,121510599164104),(1322,118211393175753),(1323,51683221053465),(1324,134704738697353),(1325,968389382498336903),(1326,119311240364231),(1327,562985691509030944),(1328,9298280542513307254996),(1330,136903694032953),(1331,864792845294567576),(1332,9187577558973267247304),(1333,1914089222441615402),(1334,9335151511563212128460),(1335,990912329109119178),(1336,16913006721),(1337,977398780709625990),(1338,3468402252761268617248),(1339,1094495120471548054),(1340,133605831188693),(1341,1094498968963555482),(1342,129207314800838),(1343,136905573990569),(1344,118211594494102),(1345,79167991570447),(1346,95667175546895),(1347,8892393559564879331360),(1348,120410617782426),(1349,10551929440923711389721),(1350,9335169526511208865992),(1352,70375053164576),(1353,4722789871818260496410),(1354,4722848418613416312911),(1356,139104597278893),(1357,8634067138824709456076),(1358,130304812941480),(1359,9298280541963685781725),(1360,7505387856700126030729720984199195),(1361,13356005721448725102666),(1362,109412682498185),(1363,136905372786864),(1364,138542827675707),(1365,16174096433),(1366,113650834045416351547523097),(1367,1540294300586926150),(1369,9187568539678377894089),(1370,133605831123122),(1371,1288061931101593622),(1372,64987548258139110620332170),(1373,1040449725517127830),(1374,1558314196654440474),(1375,13892804747),(1376,1562819445750726688),(1378,32039412254177976394047494),(1379,1139539913509396685),(1380,1139539913509298381),(1381,1040455772025503878),(1382,4722726814275510779936),(1383,1585333594590093344),(1385,27918336094),(1386,8670987639222433071242),(1387,576529478088654877),(1388,1139543212782157992),(1389,15200693646216236204092),(1391,4722789854223926706202),(1392,4722789853673566847002),(1393,118761685926023),(1394,409863304178434077),(1395,13893189767),(1396,1094503917571063974),(1397,8486475169637500305608),(1398,1035945575932575944),(1399,13577312604387052888111),(1400,13208413754460270772294),(1401,542278793643060786316869632022),(1402,1121523315976634537),(1403,2596455474971332059999057069072416),(1404,8560329705974532849870),(1405,1040455772629491847),(1406,1121530463808970968),(1407,1139547611231781084),(1408,94904624852840169098043423),(1409,76473745663680668939780273),(1410,1058472370632253645),(1411,138553297944777),(1412,9298276039463033012434),(1413,36574175471409690399072288),(1414,1121528814004240556),(1415,1121530461929537689),(1416,108208048433055081740124230),(1417,616566985867709920896671506464),(1418,8707921672962785788108),(1419,851282595832750218),(1420,98416425255046),(1421,7121285486749087408273),(1422,7969961829223145488518),(1423,136905372827879),(1424,616566985867709920896671514656),(1425,8634116677871190270156),(1426,1053962173465329862),(1427,1135039612953886924),(1428,38689094508320405579890717),(1429,1842040971433844776),(1430,9187573055923462799573),(1431,1094503917638443174),(1432,9298276039463032750258),(1433,118211594018951),(1434,9003105606939157643476),(1436,1842029975445053484),(1437,132506721837201),(1438,120406858768467),(1439,131949516365927),(1441,134156726722611),(1442,12175256455500821782571),(1443,13208386729564038815782),(1444,4722789838828884672534),(1445,15975456864322930016288),(1447,2596457948433337581060219975884860),(1448,711654509138894875),(1449,35738154893343),(1450,8486466158039729242251),(1451,70730646931632093518201032),(1452,1139544860908806301),(1453,9298240006267967611082),(1454,9298240006267967471818),(1455,716152614832693382),(1456,87420973490319),(1457,1666466560019808338),(1458,198463056855046),(1459,76473450479738995181469900),(1460,33853797224878442478633000),(1461,33853797224871843798024232),(1462,8670960626971927077021),(1463,990912328437940362),(1464,927827294809628700),(1465,9335174031209609765079),(1466,869298643810885777),(1467,37783396483989687744757812),(1468,4612194984016132948048),(1469,103916265373864),(1470,76473745650166570851860680),(1471,120960976511003),(1472,9335174027361318961352),(1473,995415378779332754),(1474,75264524642109967228846280),(1475,136903694680181),(1476,1139543212648267957),(1477,544757697290793403921059741836),(1478,27808651527886044909617183),(1479,1062978719844114637),(1480,8707921672960638042284),(1481,34457559077345613054541842),(1483,931039717589282765553613455432),(1484,972895731106177177),(1485,139103053611165),(1486,9335137998565105172637),(1487,37480832969660159670714408),(1488,9335169527061367455961),(1489,113812943659143),(1490,8929206035155875692742),(1491,1085494518957547718),(1492,1085494518957662409),(1493,15089792453708613804042),(1495,69823804983961881857605799),(1496,8966203116541158547657),(1497,132506990485703),(1498,968386083359547545),(1499,132506721984657),(1500,76171477315286115515269330),(1501,1094504467595583690),(1502,1139544311555875029),(1503,1044962121573015718),(1504,1139544311555596466),(1505,12322848430735546228806),(1506,116009685147786),(1507,1139514621117661341),(1508,1085496717980950733),(1509,7564079388915934544008),(1510,8892371099301170544844),(1511,1630361895557636173),(1512,1121523863249158325),(1513,8523368657785053659340),(1516,11879637135),(1517,134702188298408),(1518,1094498968359354514),(1519,127008761258150),(1520,73450951463264434129682638),(1521,1040450275608019079),(1522,9335137998014275797193),(1523,4169432586699873189905),(1524,1139543212648243401),(1525,101716906573991),(1526,5132051339918259620950751416254652),(1527,15200693613226860347424),(1528,118207768879242),(1529,8929215044004330766538),(1531,9298240006267967209642),(1532,1044962122310992040),(1533,13355924648408021327914),(1534,8929264583050610270409),(1535,1135039612953878729),(1536,120960977158219),(1537,599233709292125307270466224332),(1538,1139543212648358089),(1539,1139514622124392616),(1540,139100906021032),(1541,8590688288),(1542,121510733349021),(1543,1247046469598402444111371694857565554346160133588142177020594382037064),(1544,66499000730108219589451930),(1545,1139544862318362829),(1546,75264598474127207284015278),(1547,1058466323184050376),(1548,1085496717980852429),(1549,1121528812594897041),(1550,136903762043084),(1551,1121523315976560841),(1552,1139544311152943261),(1553,136903761952921),(1554,76171514204273961841959128),(1555,9298280542513911234761),(1556,1121523865061171353),(1557,96718788498638895130804256),(1558,990912328638898323),(1559,1135039612953886861),(1560,1139540462862344349),(1561,28110587807869519404285958),(1562,1139547609687875765),(1564,4722888963654916227154),(1566,616566986089566322167060824244),(1567,1139540462862180509),(1568,1139539913106366621),(1569,9335174030111171870889),(1570,1139547611365474472),(1571,7084346957107501006992),(1572,4612095881731566338080),(1573,8966135553747701547142),(1574,9335174031210750632136),(1575,1085497268139040913),(1576,9150688575523980214422),(1577,128103306305670),(1578,911200342474988358849300062256),(1579,130306826453197),(1580,53199119357155448965939336),(1581,1121529911972421813),(1582,102266595254418),(1583,626472924476854018960980017339),(1584,76473745654669618575777965),(1585,76473745663681217957617864),(1586,1044962122311327951),(1587,1035947225669820618),(1588,1058466323519676623),(1589,8929215044004330725581),(1590,9335110971468507898056),(1591,9335174029561080512725),(1592,134704336044232),(1593,113809252556943),(1594,32039633624114613744893962),(1595,921139219441970303187357958226),(1596,117657944973335),(1597,9150553451042148909206),(1598,130302598029450),(1599,986399382491603098),(1600,846849518089057877544720253000),(1601,8929206035155875651785),(1602,13892935819),(1603,1058470171139195019),(1604,129207784562827),(1605,9335169526511544508630),(1606,127007486197961),(1607,7637744776267170939016),(1608,777460801270952862130324717608),(1609,13892698187),(1610,113812742226065),(1611,1612398074985767010),(1612,1121531013698519208),(1613,1094502817254269082),(1614,129206509101195),(1615,1121529913046376658),(1616,1139539913509134509),(1617,1094495119531794579),(1618,129206509478030),(1619,1135039612953886923),(1620,9187564043225576104141),(1621,129206509478086),(1622,9298280541963685626060),(1623,1094493471136538771),(1624,102266997989527),(1625,1139543212648243404),(1626,132506721919145),(1627,136354006221005),(1628,1117020815256895700),(1629,127007485845639),(1630,121510196502728),(1631,2140056527769685803014),(1632,9335174016365196017848),(1633,1139543211641364653),(1635,38689795660254835611402272),(1636,7600896314770914394139),(1637,1135039612953657449),(1639,544759813907237043329574289551),(1640,13892698183),(1641,1040445326933483655),(1642,990912328840241299),(1643,9187564043226314031272),(1644,1094495670428213395),(1645,1044962121035858055),(1646,1089990971155439762),(1647,8523368657784717525126),(1648,134702590951592),(1649,9335169527061703000269),(1650,1121523315305160857),(1651,7504798598752878612143434870915144),(1652,8966086009753687195827),(1653,626472622208523650349258932396),(1654,38690090848692410603995168),(1655,4169432585602442068000),(1656,4722776353871411855374),(1657,113812943519879),(1658,9335169527061702738093),(1659,5903674262249538740366),(1660,136347831410803),(1661,1878064824006098994),(1662,1040450275608486038),(1663,1562782060006162458),(1664,8966104026902922125513),(1665,9335137988668561154249),(1666,1139547609419415733),(1667,1135041812513890484),(1668,1099011914909573335),(1669,4722789854223926640666),(1670,1085495068377907400),(1671,264946977058585753522872246294),(1672,205060126621702),(1673,9335174030110165246157),(1674,106114953126033),(1675,1094495120471548039),(1677,15089576277628300705802),(1678,104575551798932480008347677),(1679,990912328102273181),(1680,134155586912370),(1681,16912711773),(1682,120410953375858),(1683,103916398944347),(1684,134154512908402),(1685,34155253821948813988233265),(1686,136349642924089),(1687,96718788228419618215297053),(1688,995413729243398294),(1689,114852675792881974466011165),(1690,945853786672275573),(1691,1842004685268148230),(1692,932356187030143111),(1693,120410617364555),(1694,1747432393037717551),(1695,12987084357369612992541),(1696,7969961830324536705174),(1697,1824007878944710662),(1698,96718788228419618550841369),(1699,1819489987075645487),(1700,132506990272655),(1701,133605831155925),(1702,4612231017210527318076),(1703,1433630),(1705,1302574),(1706,113809185431598),(1707,1094503917571219669),(1708,932356186829086859),(1709,981904030141407378),(1710,124259378307186),(1711,34456304550111119189278738),(1712,524318),(1713,270353),(1714,1040430481714544807),(1715,120960977551507),(1716,1139544860908757149),(1717,1581086),(1718,1044962122311000233),(1719,38689094629935189986983968),(1720,1085496717980573866),(1721,7342524800849396482188),(1722,131945757810735),(1723,73450914551754191149842636),(1724,9335137998015349260457),(1725,132506990387373),(1726,9150670554528803823816),(1727,87420771901521),(1728,1040448076048335047),(1729,76473081472792229632860314),(1730,10403111055),(1731,8671005662968670707912),(1732,118211392708743),(1733,1139531116342476954),(1734,972895730300936330),(1735,132506990272685),(1736,986407629500252314),(1737,114852675792886373519163437),(1738,127008760782983),(1739,8486470663288824971398),(1740,1094498968963571890),(1741,1094498968963571893),(1742,8966135553749580988562),(1743,981890282084319265),(1744,8929206034605582499975),(1745,8523413693780588871814),(1746,279807093823562070999276314638),(1747,1040450824424702118),(1748,986406529988247702),(1749,117658348617751),(1750,4722789847626051567654),(1751,127008023109774),(1752,977399330801049742),(1753,128107534688406),(1754,1040450275608436886),(1755,119311173255368),(1756,76472638732920062094139546),(1757,68725785722912),(1758,1049465171377447046),(1759,1035947225669755014),(1760,224308023312483),(1761,100953939941841238550511630),(1762,73450730012249808406995078),(1763,16912195675),(1764,1139547611231781052),(1765,113256610586695),(1766,9335151511563211866284),(1767,124258908258418),(1768,75264635255001721095913624),(1769,102816350888050),(1770,7969961829221736317074),(1771,130304208887976),(1772,1085496717980590253),(1773,1058466873409249419),(1774,1630433370859986986),(1775,13577348635934797389872),(1776,1139543211104600240),(1777,1085494518957547689),(1778,1085466478122467473),(1779,65289410570967669760229521),(1780,1378133375638200343),(1781,1121528814205984944),(1782,1139547610761617589),(1783,1085497268139139241),(1784,1139544862318485692),(1785,12322888959833657188366),(1786,990912328639144093),(1787,9187460452737296728210),(1788,13355929156955920621615),(1789,1094503917571219657),(1790,1139539912234213546),(1791,8560329705971848167591),(1792,1139547611231772903),(1793,1121524415823773900),(1794,1139547611231748280),(1795,129207314800782),(1797,8597218685024632193230),(1799,136905372336297),(1800,981870484633411611),(1801,1094495120403939478),(1803,6125438744705404038538038238920710),(1804,1139544311555645621),(1805,96718788444595699669393440),(1806,9187311814154826997899),(1807,5111707026057354508643886771110033),(1808,136355549028417),(1809,109412398870107956040917039),(1810,972895731106341011),(1811,1558295504352665629),(1812,132506990420113),(1813,1139543212648046737),(1814,1085496717645291693),(1816,109412029908191688335450154),(1817,222659493994568),(1818,747805852612901954708832616486),(1819,747746613255447441372409577512),(1820,224308761436232),(1821,56825306493165181198278795),(1822,1666447868389384290),(1823,1094495670428459155),(1824,127007485730951),(1825,1914089222441812010),(1826,1058470170803527819),(1827,129207314800775),(1828,120410415939723),(1829,1751932692720738310),(1830,1121530463808970936),(1831,1085496716705767594),(1832,1085496717511073962),(1833,108202698242201285848326219),(1834,8966135553199758000274),(1836,12765628834200420605963),(1837,921139219441970303187357696050),(1838,136905372541104),(1839,66498926925102680015872140),(1840,1139547611231649980),(1841,891425031574052344718489354278),(1842,132505983983792),(1843,8195009592078595304595239553302568),(1844,1823983689688825871),(1845,1139544311153205436),(1846,139104396075184),(1847,990912328101871750),(1849,129206173704365),(1850,11585037196439035723823),(1851,139104060121269),(1852,2515318405289453831147565816905772),(1853,9335174031207529119901),(1854,139104597016669),(1856,13429788193594314154028),(1857,132506654941360),(1858,113812742193227),(1859,38689869460746878073782314),(1860,37783101250491923128770592),(1862,19646963250823612227272719),(1863,66497856833787026402869393),(1864,132506654736553),(1865,113813010628679),(1866,96718788480624495413166097),(1867,75264524660127115389788336),(1868,1121528813870096557),(1869,2064513),(1870,136904834941030),(1871,102816485367922),(1872,14942272553111431372815),(1873,9298140900131283918875),(1874,9187577548526832779416),(1875,136905372278929),(1876,4169387534761486311456),(1877,1139547609419391129),(1878,76473745663672971553325268),(1879,9335174031209408135340),(1880,16107307089),(1882,1094495670428688586),(1883,200662080110598),(1884,25390246441301327309316143),(1885,224306613780509),(1886,15975290212992829071374),(1887,38689094625413994817773590),(1888,299609599688991978583224606749),(1890,8043708243427744768027),(1891,28110882955774701039091752),(1892,309513422935706200340051525663),(1893,8681188242660230442564585647194127),(1894,1121528813870317752),(1895,4722789871267564748826),(1896,76472675437228434505547921),(1897,707149264137044102),(1898,4612104892779514535976),(1899,16912179232),(1900,102260688543771),(1901,66498483964537087903039633),(1902,9187564034979037544632),(1903,76472675473257231524511897),(1904,8634067138824709456011),(1905,9335174031210683146397),(1906,76473745663677916805136541),(1908,132506654679185),(1909,252559414977468399692252766214),(1910,5903665248452677296264),(1911,68626344792006845190309010120823250970),(1912,1121529912375025817),(1914,10469515297),(1915,1121530463137374361),(1916,927827290380312609),(1917,423374103060545565),(1918,41875144472763757057525538908229812372),(1919,1824007880823758854),(1920,34759827421229969580310534),(1921,105563720744993),(1922,1139547611097522381),(1923,11584825526706189361181),(1924,8633945489401927565418),(1925,47524647472956074956047890093449797664),(1927,9335151511563211907253),(1928,74962256293718159831400582),(1929,747786513489713412628992614414),(1931,47524322924691855586246767918727815190),(1933,133605830647955),(1934,1080969473886650401),(1935,105563720712225),(1936,864774701003046945),(1937,86871888822305),(1938,5801363423756554586020167551287327),(1939,86871620321313),(1940,927827295346475041),(1941,1080949682677350433),(1943,1324114368828596230),(1944,76473450479738993033724076),(1945,9298276039463033053394),(1946,576522881019273248),(1947,1117012018358452376),(1948,8117553796212875042955),(1949,3874104517194728964120),(1951,34156102417216048789192733),(1952,104576031414278396255363101),(1953,864793393237540897),(1954,1058466873409659027),(1955,76171182131347190535807123),(1956,55616380669045303061651592),(1957,71032730817082911062605962),(1958,626446022704158281875865084041),(1959,1139544310817661106),(1960,56825306493165181198278796),(1962,1139531116342124698),(1964,7416311777693990502540),(1965,15089729419809256800296),(1966,9335169515515353694236),(1967,9335169526511208923336),(1968,626472622208528154501192302766),(1969,74962293200719308108980422),(1970,76473450479738993235148974),(1971,316950433453550339013965479968),(1972,36557907971070132391120708948521549968),(1976,113813078196363),(1977,8929291605748087439565),(1979,1049465170840576134),(1980,120960977592459),(1981,990912328974688403),(1982,8966171583096624423118),(1983,1053962173263995015),(1984,777492238729148972721857060906),(1985,73450766923757856256327884),(1986,75264635376617605148704920),(1987,1067482319538479302),(1988,75264524642109967430238414),(1989,1121528813870399662),(1991,954879131560116373),(1992,8154433776310929318041),(1995,12765561280206010277919),(1997,27808651527885493341773846),(1998,12885172249),(2000,981890281547448353),(2001,1053921484755968033),(2002,1053947876122378273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc0e98ac1078d 0x93c509835482c3 0x236c1b781d5065e 0x237c762887310be) (w 0x347443c42d99186 0x2f7220fc177152a 0x26f420f446b995e 0x221a20fc17715a6)) (q (w 0x220227dc8d71f36 0x157e45288a91a1e 0x158e4e28e211199 0x389a2b4c3f5128d) (w 0xd5424a87650f76 0xb641b7824f1732 0x230c762887311b6 0x22a216cc9cd11ae))) (q (q (w 0x25e4452886d1e82 0x227c697886c8adb 0x107e20f88a48cbf 0x19ee2b6876f0cbd) (w 0x19ec360cef5113d 0x14e44e68819055a 0x1bce15686488cf7 0x227c3608d2d0786)) (q (w 0x29e427a8b990b52 0x1dbc33d856109a2 0x19ee4e685390ada 0x164c2358495083d) (w 0x273429c82d90cf6 0xb661a383b5112e 0x93c3f685891799 0x125445088a51152)))) (q (q (q (w 0xed444b853917a6 0x416c855b0aba 0x1bc1568f12883f 0x4446d981c10c92) (w 0x217a33dc34703ca 0x52433d87c994ae 0x1cd44de89a50a46 0x235c4618b9b15a6)) (q (w 0x19ee0bb89cd0a72 0x218a3f6c5391815 0x1fce0bb88c714ae 0x1fcc3f68a951f49) (w 0x21323f9c9cd0a72 0x12141fa81c116be 0x148c2c18b9b0292 0x250c54a89bd12d2))) (q (q (w 0x22940bb853915a6 0xfd45af4827939a 0x2e6c7d188378382 0x2a5429188cb0292) (w 0x209c45281770a72 0x44427e8ad3137a 0x125433d87f303ca 0xb6420f859308d6)) (q (w 0xd1c00083b5112e 0xb660bb8caf139a 0x22ac4368f3f1151 0x389c439441f9142) (w 0xafc3e3446b91ae 0x22ac45484211246 0x108415f88248cf7 0x14e445588a90906))))) (q (q (q (q (w 0x22940bb88a1139a 0x2bdc6a942bf85b2 0xb660bb88dd11be 0x217c08888371769) (w 0xb640e1884703c2 0x2b4c4de85230292 0x14e446188d91736 0x5dc2ae89cd0d7a)) (q (w 0xab44e5856085b3 0x1dbc27c865f09a2 0x14e42af856d01f6 0x478188a1139a) (w 0x3c0c20f455f857e 0x107e15f855f114a 0x157e5ee80d70cdd 0x2f4c2c9865f89f2))) (q (q (w 0x26f440f84950fe7 0x14e40bb834715a6 0x2734000855b0aba 0xafe452841f057e) (w 0xf6220fc2d11d05 0x2ef41da88259b46 0x2f842c8874508b6 0x116c5de85608e8b)) (q (w 0x25ba413cbe10b22 0xb8c05e483787a6 0xed40a2819713da 0x65e088803912ce) (w 0x5dc4e685391521 0x221c2418890907b 0x213619486f8908f 0x2bac6be84d10ac1)))) (q (q (q (w 0x213e30c8be1106e 0x11ac42fc82b10f5 0x5dc4a187bb1a3a 0x231c0ee887488d7) (w 0x20dc575849508d6 0x273429c884f104e 0x218e00082bf107a 0x51c432c8391e41)) (q (w 0x81411b823905ba 0x2fb41d18199074a 0x18641ec8be51cda 0x6662ad855d0386) (w 0x35ca3a2c745138d 0x21840df883900c2 0x13e427a8ae31732 0xef2430c1c309ca))) (q (q (w 0x3c7469688758572 0x98402981c10222 0x64c1d2841d0bfe 0x12545f6852106d2) (w 0x15740e1853910c2 0x7841a383b5112e 0x2bbc455419382ee 0x64c24a860505b2)) (q (w 0x1dbc65781e110c2 0x250c3dd891d0ff2 0x218c0cc8745139a 0xed444b8001107a) (w 0x271c44f8177057e 0x65c4824193907a 0x2e6c0c98d9f1f42 0xafc00088630332)))))) (q (q (q (q (q (w 0xd0a0c9c83d0386 0x27c427e83170222 0x255c4db8f4f0b52 0x1a1c53f86b10e76) (w 0x255c3344197995e 0x1a1c65781970b26 0x3cfc44841978e76 0x6667cd886b111e)) (q (w 0x222c4c18e110add 0x13ec05e8a3f0332 0x13f407d812f0256 0xd0c4ab89b70b52) (w 0x117418b83a704f6 0x12ec268856113e2 0x29fc2e7821b092a 0x14e434386b10e76))) (q (q (w 0xd1c0008193032e 0x19a425d89568333 0x6642c98aeb057f 0x64c41b86870e76) (w 0x65c78183470002 0x65e0008193068e 0x17542c982bf1c15 0x1cec1a381971736)) (q (w 0x40c986870d62 0xc5c4f183a6832f 0xd1c41b89f1197a 0x666268873b0d0e) (w 0xafe4558cef1141 0xb6637586ef1199 0x18441f8865057d 0xe8c18c8167033a)))) (q (q (q (w 0x225c0de83430016 0x12ec1da8bb5022e 0x3ec7cd8880837b 0xce477242bf914a) (w 0x36cc0de82bf1e3e 0x15745cd85d90822 0x380470584950332 0x29fc39d8539032e)) (q (w 0x64c34386b10b72 0x1c0c29441938002 0x1ee445241979282 0x237c2b98f088333) (w 0x6620dec6e71392 0xebc1d688970a72 0x6f447441998326 0x207c45241bd8dce))) (q (q (w 0xafe0bb89430f76 0x206227dc3af0325 0x1a3c34683d912aa 0x20dc0c980010332) (w 0x21b40e488808a53 0x14e445288a10cf6 0xafa27dc4fb0a52 0x1fcc24a83af139e)) (q (w 0x1a341a381930a72 0x66400084fb0aba 0xfcc5d78bde8333 0x277423542bf8b22) (w 0x209c5758495114a 0x66429c884f106e 0x2f941ec446b8002 0x223227dc61917da))))) (q (q (q (q (w 0x14a6449889115e2 0x237c46e8af111b1 0x14a40ae81b5010a 0x250c418872d102e) (w 0x1e6c57841b582ee 0x222c47180850906 0x6d446b88e911ce 0x3ec1ed8589075e)) (q (w 0x225c27c84f50cbe 0xafc27d89dd068e 0x15742ad83a107b2 0x40c983ad08d6) (w 0xad20dac1770332 0x5dc4ee89430f76 0x6d424a83af114a 0x15742ad83a109f6))) (q (q (w 0x64c0cc853908d6 0x1c4c44041998002 0x6d6454886d1142 0x13d215acb5106a5) (w 0x17542d483d909a2 0xe7c6e4859308b6 0x1ef419b820507d2 0x1a1c39d86b114fe)) (q (w 0x41a381930332 0x66677c88c28327 0x22842c0856d0f8d 0x14e40bb89cd0d82) (w 0x20dc4138d7c857f 0x135c2b082bf066f 0x34c215fc0010326 0x17bc24a85890abe)))) (q (q (q (w 0x93c4508421152a 0x2a441a389131f4a 0x5dc5698a330a72 0xe7e4e683b5112e) (w 0x244c1cf8f1f1521 0x5dc4e6855d0a72 0xe7e15f81930002 0x22921f4c7e91bf1)) (q (w 0xafc2ae8cb3073e 0x21ea15fc1930002 0x66441588cd03ba 0x2b921cfc1771522) (w 0x232c43c88f30572 0x158c29c839e88d7 0x1f24461439f857e 0x2a444898f1d1056))) (q (q (w 0x158c0c9853902ee 0x41cf855d057e 0xe7e69683c2857f 0x13ee0e4885f10e5) (w 0xeb444b83af0369 0x2edc79341b5857e 0x105429c83af1522 0x14a60bb84d70a2e)) (q (w 0x14a41d789a10379 0x1af429c8517082a 0x225c318819309ae 0x244c15f8001075a) (w 0x64c0da80010aba 0xebc2658586837b 0x5dc4ee894312d2 0x157448981bd0997))))))) (q (q (q (q (q (q (w 0xafc0c98539036a 0x13ec42341b58002 0x2a444b4857d075e 0xcdc0bb89dd1286) (w 0x135c00085390ac2 0x6f60da82bf0326 0x157465989130995 0x429c81b5037a)) (q (w 0x6d645282bf0326 0x26dc333831119d1 0xd1c58f8593037b 0x116c000868713e2) (w 0x64c0da84d70ac2 0x1c1c4248f80857f 0xcde12787d30f8e 0x15f40cc84831e39))) (q (q (w 0x6660bb82d90b02 0x148a235c33708d5 0x1c1c5a882b51686 0x5dc3e389790fa6) (w 0x11ac44b83b5056b 0xda428482bf0332 0x6d434384d713e2 0xafe29c80010326)) (q (w 0x236c79483370b01 0x54c777446b82ee 0x1f1c19b88790997 0x120c795433782ee) (w 0x5dc23585810afa 0x21ec0a9886888d7 0xcdc23586eb11ba 0x14e415f86450306)))) (q (q (q (w 0x135c4f883690a12 0x64c0da80010d0e 0x14140008b9b114a 0x347215fc193036a) (w 0x29d4438815319fe 0x22c02b81c10386 0x220414d82e104c2 0x19ac24a80a9171a)) (q (w 0xab410282450622 0x39b42ed85ff13c6 0xda4343834712b6 0x5dc26540a982ee) (w 0xae40f08a748537 0xa6c42a887110f6 0x1f1c15a83b5112e 0x142434380a90332))) (q (q (w 0x21b2054c17706d2 0x2e4c7cb429b8536 0x39439380e7137a 0x219c7928481030e) (w 0x1bac42388dd10f6 0x3c8c5a885810afe 0xa6c38f87c7075e 0x60c0bb83470c9a)) (q (w 0x1a1c27280a90c8a 0x115445283690a12 0x27c42b0844708b6 0x415f868709ae) (w 0x2e6c0c981b50a72 0x40c981b50a0a 0x21b40ea88568003 0x2272054c1c50396))))) (q (q (q (q (w 0x39e1d580e58002 0x225a0c9c9731c35 0x108431641b58762 0x72e7128dd4838b) (w 0xa6e00083b11139 0x230c46581c51089 0xad653887ec838b 0x444e83b3138d)) (q (w 0xecc0724001856a 0xafe0bb8d6e856b 0x16da000c0e70001 0xd9a073c3ff042a) (w 0x5bc0ce426384c6 0xcde11885b482df 0x7120c9c1930d99 0x7160bb8583136a))) (q (q (w 0x11ae26884d715d5 0x137462d8a7f1ba1 0xc341c344cb89a2 0x14a6413800089f7) (w 0x39441e83b31301 0x5dc549455f913e 0x3941d5855e8ac7 0x15b630c85e28abf)) (q (w 0x132a2b7c2371605 0x71446344cb89ae 0xb640ed8a3f14ea 0x38120e2c177107e) (w 0xb6610285db1bde 0xb8c11e80bd0389 0x7d444b85d71c0a 0x164c1ac89b6838b)))) (q (q (q (w 0xad416c8c09038a 0x1b3c1c8839508ba 0x132c4f8856106d2 0x157c34380e50a72) (w 0x27c20e2c29b0002 0x394235829b980e 0x20dc000855f0d0e 0x86c268829a85b3)) (q (w 0x1cec53f833905b2 0x1a1c07281c50a12 0x23320e2c0010abe 0x20fc0ed8a7519de) (w 0x190a0edc1771142 0x740ed421b8bb6 0x3af444241db8b72 0x29d43e988c710e2))) (q (q (w 0x2f441f84870332 0x15bc0ed8e05047a 0xad478181f50436 0x11741028a7f0a12) (w 0xda43678391072a 0x20dc23589f10ac2 0x39429c83b1112e 0x157c0e285290d0e)) (q (w 0x3941d581770002 0x4a4095816e8333 0x3e1417b8db30ad2 0x37342c98285136e) (w 0x1ac42ea85d91cf6 0x4ae3438397183a 0x28fc0cb81ad1121 0x271c243889f0dde)))))) (q (q (q (q (q (w 0x6446d9801d01f6 0xd9c1d981490312 0xbcc19c82e3112e 0x18842f982050762) (w 0x181429c812b06ba 0x16e473d83250bbe 0x157460e86b10bb2 0xeac1cb8b9b0d0e)) (q (w 0x6642ae855b18be 0x600080e50abe 0x6ba00ec1771029 0x5dc0d940e582ee) (w 0x5be0bb84e68257 0x6c20cbc1770b09 0x5dc292419982ee 0x6be0bb8522835b))) (q (q (w 0x160a0d8c1770a41 0x5dc2be41b382ee 0x76e0bb84ea838b 0x149a142c17709d1) (w 0x5dc4a7429b82ee 0xb660bb846c856b 0x11c2171c17708dd 0x5dc4ed42f382ee)) (q (w 0x11be0bb870888db 0x1592238c17714e9 0x5dc4ce44cb82ee 0x13a60bb891c89cf) (w 0x1cd2275c1771241 0x5dc418452182ee 0x14960bb8ad28a47 0x1b6a293c1771285)))) (q (q (q (w 0x5dc570452982ee 0x12a60bb84a88abf 0x2f0a2b2c1771691 0x5dc51c456f82ee) (w 0x15f60bb8c808ae7 0x25222bfc1771249 0x5dc5bc458182ee 0x16160bb89268b07)) (q (w 0x292a2c3c1771871 0x5dc59445b782ee 0x18b60bb87048bbf 0x370a33dc1771255) (w 0x5dc41746c182ee 0x1b6e0bb8d4c8d9f 0x2b7a382c17717cd 0x5dc035470982ee))) (q (q (w 0x1c4e0bb873080d7 0x20ca38fc1771111 0x5dc744473182ee 0x1d160bb89028e6b) (w 0x36ea3cdc1771d0d 0x5dc6d647b982ee 0x1f260bb8ece8f7b 0x3bea3f6c1771a15)) (q (w 0x5dc76447f382ee 0x14760bb851c902b 0x145240fc1771d51 0x5dc785451582ee) (w 0x20ae0bb8d3e904f 0x3c5a417c17713f5 0x5dc56b483182ee 0x20f60bb8cc69067))))) (q (q (q (q (w 0x2082422c1771ecd 0x5dc79a482182ee 0x21260bb8cec908f 0x3afa427c1771269) (w 0x5dc579485582ee 0x217e0bb888290af 0x76a0bbc1771265 0x326459a48618f62)) (q (w 0x1874739864690c7 0x1ad4533866a90cb 0x191a433c68909a2 0x246ea48698c3a) (w 0x11ec23c8405088a 0x21ae17188a0880b 0x262a438c0750255 0xc6c34e487b885a))) (q (q (w 0xd0a34ecafd1d9a 0xf6c17148838636 0x7644808198910f 0x23423d41d9829a) (w 0x222e22b83d89113 0x1fe40d984530c79 0x31c2446c4890f8e 0x223e35c86b50bb2)) (q (w 0x224e23f853d0365 0x1782382c5b90e09 0x5340cc48c59b66 0x1c943e381969193) (w 0x1324065877c9197 0x233611182928efb 0x11c00b822304d5 0x66414b82950186)))) (q (q (q (w 0xc1c49c89a50256 0x23463138d7a84d7 0x9fe58f827f154d 0x185612783c50c29) (w 0xf02466c8cd1c6d 0x9ae3bc83c304d6 0x3f409180c101c9 0x237609380b48183)) (q (w 0x712471cf591735 0x716373852712d2 0x2d2472c7830795 0x24e429041918322) (w 0x23de4d5852491cf 0x19c0cf81370179 0x1840b3819e91fb 0x1a6c28680f69203))) (q (q (w 0x93c2af49038642 0x65c4dd82e29223 0x103c53e42e38906 0x2486375851c923b) (w 0x158a15dc2bb11fd 0x127c14d4563893e 0x9ec14080bc91ff 0x1ede3db829a8503)) (q (w 0x185a492ca2d0409 0x115422049279d6e 0x2dc0278c7c9257 0x2c7c582493388f2) (w 0x32d249ac15107b2 0x17645ab493f8bb6 0x191c55386490c4a 0x1ab436949439cda)))))))) (q (q (q (q (q (q (q (w 0x1b22356c9430c82 0x23fa364c1510bb2 0x1b244d34947883a 0x252649f86b88d93) (w 0xbe24a7c99f0509 0x3dfc6334953862a 0x25565928c1d1b7e 0x259e129824b124d)) (q (w 0x25b6139826d06a9 0x22a24b7cd2d113d 0x2cea4b8c8a70b16 0x189c61f497b8bb2) (w 0x2bd462185969307 0x25224cdc5db1386 0x260c10249498bb6 0x5743db872e933b))) (q (q (w 0x268613f82048f6f 0x26d657e86931336 0x31124e2c4e917dd 0x1ae43588627127e) (w 0x176c56c493f8c86 0x2c3449f49c9927e 0x1b647c88342939b 0x10c41ec86910d6a)) (q (w 0x1b6604d847916aa 0x1d340a7894d104d 0x149c29483670e5a 0x10c44c7805d00de) (w 0x11845cd89c7157e 0x1ad434883d90862 0xab44e882fd18c2 0xb2c44b827d05ae)))) (q (q (q (w 0x9d46e485951442 0x273446886d90c8e 0x24fc2ec85db1392 0x53e039819880bb) (w 0x227202ec05d0015 0x27f41ec427d948a 0x1bc36986d70d22 0x2744294874d04fa)) (q (w 0x24fc44b82ad0bb2 0x37242ca8a210596 0x191c4e6827511a2 0x2944fe44319392) (w 0x1b5c34883b307b2 0x17400484310da6 0xb2c16b893f0bb2 0x27244e688d10c8e))) (q (q (w 0xf6422a8ae680bb 0x176436986d70d22 0x2734468805d127e 0x127c0d7405d9392) (w 0x38740c08262814b 0xec44a18d310766 0x186432089f109a2 0x37b43648b9b0c4a)) (q (w 0x80c49f85d9186a 0x1a4c35a8317061e 0x1bc236418180ba 0x274444080a9080a) (w 0x20e44f388428153 0x13a4519876f119e 0x6fc44b89330a4a 0x34c407d80a9076a))))) (q (q (q (q (w 0x1b245cd84d11286 0xc5c19289d10daa 0x190430286930d6a 0x18642ec862507b2) (w 0x1747558c530302 0x269c36a40a9927e 0x1d4c0548e768303 0x1ad418b81810d5a)) (q (w 0x24fc2ec805d0d26 0x6be5cd89f08153 0x6040548e6110ce 0x1a4c75586b5062e) (w 0x24fc2ec85db00ba 0x2c25984e280bb 0x26d402e40a9863a 0x38b413b86d680bb))) (q (q (w 0x22820dfc6271442 0x2784294426380ba 0xc761ef85a085af 0x1482202ccfb0a49) (w 0x10e429b44319696 0x24401980ba8c83 0x1ab653585288123 0xd12364c53f0645)) (q (w 0x67a36cc6af0636 0xc5c5e8482781d2 0x1ac444186b89073 0x210e51585288d63) (w 0x181c36f84e915b5 0x9e013821c90cf 0x360210ecc230e75 0x220e23c847b085a)))) (q (q (q (w 0x65a467c4910365 0x1a4c6e648d18906 0x8ac5b549338406 0x250e6068b6c927f) (w 0x16c62d88bd908f5 0x1ab24dac09708f5 0xd8c29946ad8842 0x37426046638cc6)) (q (w 0xa6a4e4c4d10a56 0x22a424f89cd8842 0x1b1a4edc8a51142 0x115423a48f791ee) (w 0x1126224842693bb 0x10c008824b1409 0x1cb42b2819906aa 0x279e29287630a4e))) (q (q (w 0x22bc3728a1f114d 0x1dbc4098aac93db 0x12e425b82fc93eb 0x27f6137893e93f7) (w 0xf84509c8610a4d 0x9bc1858a04942f 0x3040918229001e 0x3e09581250786)) (q (w 0x1b3a060c37111ed 0xb0442641238ce6 0x4961e083bf057a 0x26ba114c49702dd) (w 0x2042185c48b091e 0x3c1df448b838e 0x23de4e88524801f 0x2292421c8430bdd)))))) (q (q (q (q (q (w 0x114c3094a05955e 0x28c602286f0943f 0x98a149c2b90525 0x17d41324a399966) (w 0x9961558c8504f2 0x2bba155c61b1269 0xec05b45f58e06 0x1c0e1b581fc8077)) (q (w 0x11e423d802f04c9 0xb4404c86490c8e 0x10f412e8602805f 0x24d614483b684cb) (w 0x386a522c439190d 0xd40a145f58bea 0x292e0f68de68287 0x295e736823b12b5))) (q (q (w 0x4f40a0841714a5 0x6260c4819094a7 0x1acc3488a5d0d71 0x297604282f28323) (w 0x1da2531c1f30179 0xa124b9c3c112e6 0x148c3d78c0b167a 0xf2615c83c894cf)) (q (w 0x149a4eac45913a9 0x21864308a6b93a2 0x1cba538c4370bfd 0x10342e548e791ce) (w 0x3e5c32987688b97 0x26f44d583530ed3 0x1cbc0ae87270ec6 0x26423d4a758a7e)))) (q (q (q (w 0x2a4624a816e951f 0x11f2549c55518d5 0x2841fd8a95885a 0xf543488180952f) (w 0xf542558d8a8303 0x2a461f08a90955b 0x17207ac55501e9 0x24c6794ab1983a)) (q (w 0x2b0e2ea89a69583 0x2b4634684b10cd5 0x76a444c88913a5 0x1a1c33349d3933e) (w 0x98e322826295a7 0x20aa56bc25b1ae1 0x1554671482b8dc2 0x2b763718c2a95b7))) (q (q (w 0x240a376c6ed1c35 0x79c48044db89b6 0x233e37588ce9203 0x2342364c6e10d91) (w 0x116c7b948d18dd6 0x275e4eb8ee09207 0x22322b4c3d30ad1 0x1ba474a488d8dd6)) (q (w 0x2b865aa8aec95bf 0x20f2418c1a71061 0x1b9c00e483d8dd6 0x5863778160803b) (w 0x11aa576c6df169d 0x1b7c0c9446b87aa 0x71e0e381d88327 0x28e20ecc6ef0be9))))) (q (q (q (q (w 0x1444445f58c8a 0x14760e6851c8dbf 0x2112370c6e11065 0x1b9442748338dba) (w 0x2a618f80a88dcb 0x25ca422c1ed11f9 0x1bbc424484f8dde 0x22260f688dc9093)) (q (w 0x185246ec1ed11c5 0x1bbc605426d84da 0x5de37481768c2b 0x1ba61dc89d10781) (w 0x48a171c6eb05c5 0x1b8c06041238dba 0x1b7637588468183 0x345a377c1cd1241))) (q (q (w 0x116c6e448478a12 0xabc49f48e38daa 0x2486037888291fb 0x249fc3b31101) (w 0xeac44f497388f2 0x14b46ca8dae9473 0x2bde1bb8d9295e7 0x19aa314c6290c8d)) (q (w 0x4840c34b039962 0xdc447d894a8243 0x23ee52b8204830f 0x186c32389850c85) (w 0x3bf40d049858c02 0x2ca60ae89cc961b 0xbde25d82f70cdd 0x19be7308a9d15fd)))) (q (q (q (w 0x2d9a54ec5411815 0x1cb40cc4b35930a 0x2cee6ba889e966f 0x2bfa59ec9411155) (w 0x6625a0ce610506 0x1b7445048cb9196 0x21bc1c088c09687 0xf840b7486f93b2)) (q (w 0x15f43bd87e093b3 0x17e46eb86028fc3 0x5c621d81709693 0x2e405b81ed1549) (w 0x17fc30f8c1c954b 0x14d4267805717e6 0x17fa02bc43f0a5e 0x10cc30f86d7162e))) (q (q (w 0x30a202bc55500ae 0x135c6864b179846 0x2d364ec88a69697 0x2d3e2c88af51691) (w 0x86a5a8c2cd1c1d 0x1a2c189421b8c36 0x2b8c21f8a1496ab 0x4fa50aceb5096e)) (q (w 0x2d225abc03303d6 0x36c4ae4b4996aa 0x36dc3354b5f81ba 0x2dae102868f062a) (w 0x2db60b78dcb114d 0x38e25bcc8d11141 0x2e3619181970902 0x1b1c52382710df1))))))) (q (q (q (q (q (q (w 0xf061e083bf044e 0x291e1f68f7114a9 0x2e6c1ec86250dad 0x173c5a58c2494ab) (w 0x15dc3cc863e9727 0xa8c44b45778b76 0x1e666e488ac8547 0x2e560a28319027d)) (q (w 0x227a53fc68714fd 0x230a5ccc9d1138a 0x1fb2439c87306de 0x5744524bad849e) (w 0x21442dd884a975f 0x2ed676c88a49097 0x337a5e1c2cd1af1 0x1d4c4c5847b00aa))) (q (q (w 0x6e00d85a0979b 0x1fb25e8ca490001 0x37125e9c15306de 0x19346134bd5800e) (w 0x8b411185a297af 0xaae1eb82aa8447 0x2dea5f0ce5d07b1 0x2dee730873b14fe)) (q (w 0x2f7a5f3c5911e35 0x16441f98dfb1b1a 0x2ad46a58b1c97db 0x156c7354b1d895a) (w 0xfa61f4876e8ab7 0x27441e1876d1e85 0x22ec2c588b88edb 0x31a448e83d897df)))) (q (q (q (w 0x286650c835497eb 0x225a603c79f05e5 0x12dc5994c278142 0x2dee5a08b7a896f) (w 0x2d9e30c8b8f16cd 0x27e46f5822f19ad 0x1a1c10e8ea4845f 0x2e3e0ee8470843b)) (q (w 0x30a66ab8dfb07b1 0x30ae047810f0381 0x77e24281df0afd 0xa6a61bc5b9192d) (w 0x18fa61cc49f02ba 0x1e4c21342d785ae 0x9aa61dc44d04e6 0x238a039c2b700e6))) (q (q (w 0xa041d448e38d0e 0x30fe2178ad48503 0x2a2a621c0730a41 0x1ec41424a8b9c96) (w 0x1fee01287fa988b 0x1a4143845b0345 0xa1e15c883c80d3 0x20f621e8c850bfd)) (q (w 0x317e06c80d50c81 0x297c31686350181 0x318615c89c48183 0x1792638cf3315c5) (w 0x399a20cc4190482 0x12545084c7d8f0a 0xc0406289e69423 0x10c438485650582))))) (q (q (q (q (w 0x1b8e371837114be 0x268e51a89a30cd5 0x59e0b3808b0381 0x27aa4b5c96b15b9) (w 0x14b64ff852d1252 0x1a2427c8b030d69 0x2c0e1ec8929895a 0x2194323829d04c1)) (q (w 0x986727842f0c36 0x21963e389b91131 0x59a0dec6870379 0x6f4730489983ce) (w 0x13d42d4865e837b 0x16a406b84fe8cbf 0xbda333c6670cd6 0x1aac27a865f0b52))) (q (q (w 0x18d42db465f8cce 0x29147a545b78c66 0x14ec24087868cd7 0x25a44498c0b0afe) (w 0xcac4e249b98a4e 0x3004200432b8566 0x31c14d44018a72 0x149c3dd81570aca)) (q (w 0x2af620e8abc9803 0x10c249ec4511279 0xb0c59588670612 0x7f47198c0a8587) (w 0x200c56f82bd091e 0x11f2184c4e90ede 0x11f621c83fb0142 0x303425c8ddb0015)))) (q (q (q (w 0x2a361e98a8c9903 0xee44e886a30861 0xea674c83a8990b 0x125429a841d1541) (w 0x321e0a48f550ab2 0x1e04175849d0cb9 0x2e7c3f787f10de2 0x9c411586330c2e)) (q (w 0x1ef42058045002a 0x14844d28b470532 0x149440385290fbe 0xbae2c58843089a) (w 0x1b6a24ec96f02ed 0x19cc433478186f2 0x2f361fc8bcc8fe3 0x315264bc80d18ed))) (q (q (w 0x297a62ac3690776 0x35da0e7c2c5039e 0x22b264cc5911792 0x14f44d74ae995d2) (w 0x238c4564caf8a76 0x2c0e60e8b0291c7 0x22b21aec35d1159 0x30a450a4cb19b32)) (q (w 0x19f633e88ac996b 0x1d6428807511bd 0x65a375c6eb1155 0xf6c74246e78dce) (w 0x1ffe4cc87fe91bf 0x2eda4cccdc10bd5 0x37fc2d74cbd8b72 0x33163478f0e8b5f)))))) (q (q (q (q (q (w 0xdce1b982e906a5 0x331e1d585911721 0x274437586451d35 0x25764ae88ac8dd7) (w 0x273a4e8c00115fd 0x307468246eb8dd6 0x2cde59b8526939f 0x2cda5eacbd51159)) (q (w 0x22d259bc6eb010a 0x2cdc47088d7102a 0x21d6375887491af 0xd4a666c2710c25) (w 0x1b3a1a9c15d06e2 0x150e37585430c1e 0x183e21d8c0d1e71 0x22b2367c59116a9))) (q (q (w 0x1a3c456468b8d16 0x19a633488ac8d1f 0x1a6a2c8c5911159 0x19342cb469b8c9a) (w 0x198633088ac8b2f 0xf0a332c6651159 0x1bac1de43c38dd6 0xbf632682fc877b)) (q (w 0x65a262c64d0989 0x1bac19141978dd6 0x1a1e34388ac8647 0x1a9a346c68d1159) (w 0x1bac35446a78dd6 0x1a9637586a48d53 0x22b2256c4ad1159 0x12d445644b18962)))) (q (q (q (w 0x12fe32684be896b 0x22b2261c64d0985 0x12ec45644bd897a 0x18f6375863c8977) (w 0x1b1a31cc6eb0c71 0x1bac31d46c78dd6 0x1b0e37586c28c77 0x1b120d9c6eb0365)) (q (w 0x193417d46c58dd6 0x1a2634488ac85f7 0x18fa1dfc6eb077d 0x1bac236463f8dd6) (w 0x292652488ac88db 0x289a2cac64d0b29 0x1bac5044a278c9a 0x26a637589a89413))) (q (q (w 0x11ba530c64d14c1 0x1bac605446f8dd6 0x29ee53d88ac9817 0x2b32584cb091159) (w 0x1bac3d24acd8dd6 0x2bfe57f88ac8f4b 0x28ba5dccbb91159 0x19345d24a2f8c9a)) (q (w 0x2cb659688ac974b 0x22b25decbbd1159 0x1bac2744bb19762 0x13ae37584ea89d3) (w 0x14825cbc6eb172d 0x1bac29145218dd6 0x149637585248a47 0x14a2293c6eb0a4d))))) (q (q (q (q (w 0x1bac2af45298dd6 0x29e653c88ac8abf 0x22b255acab51159 0x1bac2b242cf859e) (w 0x30963268c248acb 0x22b260acc151159 0x19345fe4bbb9776 0x26464c888ac97fb)) (q (w 0x22b2601c64d1805 0x19345f94b7396e6 0x318e63188ac97e7 0x320a651cca31159) (w 0x1bac41a4c838c9a 0x2e863268ba0906b 0x22b266fc64d19c5 0x19345594ce39a02))) (q (q (w 0x33a66ab88ac9567 0x22b2676c6eb1a89 0x3364456466d8cda 0xf3637583cc99b3) (w 0x22b23a4c6eb0e91 0x366c4564cef9b3a 0xc4e18988ac99f7 0x22b22bfc6eb0afd)) (q (w 0x312c456447388e6 0x38e32680e29897 0x161a2c2c6eb0b09 0x26dc45645878dd6) (w 0x2cc659888ac936f 0x22b22efc6eb0bbd 0x345c456490f921e 0x340668488ac99ff)))) (q (q (q (w 0x33d2316c6eb0c59 0x2f044564cf58c9a 0x1a6632686989783 0x22b2675c64d19d5) (w 0x316c4564d059c0a 0x2f765ee88ac98b7 0x1c22626cc4d1159 0x326c45647098dd6)) (q (w 0x342670988ac9937 0x33c2685ce191159 0x19346834cf18dd6 0x1c7e375871e9a0f) (w 0x22b23a2c6eb0e89 0x1cec4564d0d9cc2 0x343e73d88ac8e77 0x22b268bce551159))) (q (q (w 0x38fc4564d199c02 0x1e6e375879a9a3b 0x1ef2108c2111159 0x1bac76547bd8dd6) (w 0x15ee375857a9a5f 0x1fb23e4c6eb0f91 0x1bac28e47ed8dd6 0x235637588d48a3b)) (q (w 0x24ba28ac6eb0a29 0x1934628492f8c9a 0x108e21188ac98a3 0x28024f7c64d13dd) (w 0x1bac4174a018c9a 0x34ce3758d32905f 0x22b2410c6eb1041 0x19347b04d3f9e9e))))))))) (q (q (q (q (q (q (q (q (w 0x215637588549a8b 0x240a42bc6eb10ad 0x193456d49038c9a 0x352e3268da095b7) (w 0xafa50ec64d1439 0x3c6c45642bf8dd6 0x600088ac9a9b 0x22b21cfc6eb073d)) (q (w 0x3ad44564d519efa 0x35be77188ac9aaf 0x22b23b3c7671159 0x1bac3a74d719f06) (w 0x1a76326869c8e9f 0x9aa449c6eb1125 0x1bac2b1426b8dd6 0x110e32684428ac7))) (q (q (w 0x271226dc64d09b5 0x3ab445649c58dd6 0x218e43188ac9aeb 0x22b2569cad31159) (w 0x1bac24549c39386 0x71e37581c68917 0x20424f3c6eb13cd 0x1bac38e48118dd6)) (q (w 0x3e375800e8e3b 0x492597cb2f1159 0x1bac50b41258dd6 0x210e3758842942f) (w 0x1ab2331c6631159 0x1bac54e46ad8dd6 0x31ae3268c6a953b 0x284a533c6eb14cd)))) (q (q (q (w 0x19345494a138dd6 0x33763268cdc9527 0x1012423c8471159 0x2b4445644058dd6) (w 0x2bde3758af695a3 0x22b207ac64d01e9 0x327c456497392e6 0x232e37588ca993f)) (q (w 0x22b25a0cb411159 0x3abc4564b5f96be 0x285650a88ac9aef 0x22b25e8cbd11159) (w 0x30844564b4f969e 0x2d565aa88ac9843 0x2f4a337c66f1159 0x1bac2184bd38dd6))) (q (q (w 0x15de37585768863 0x239a488c6eb1221 0x29fc45648e78dd6 0x2e363758b8c94ff) (w 0x15a17bc2f71159 0x2dac45640578c9a 0xf0637583c096d7 0x22b20c3c1871159)) (q (w 0x6f44564b499692 0x156e2ad88ac837b 0x310a195c6eb0655 0x2fb44564c438dd6) (w 0x87610e88ac97db 0x2eb2326c64d1725 0x2f9c4564b938dd6 0x199e33388ac975b))))) (q (q (q (q (w 0x22b25f3cc291159 0x1bac63049a39346 0x30637580c09853 0x26e250cc6eb1431) (w 0x1bac16b49b98dd6 0x2dee5bd88ac85af 0x22b2494c9291159 0x29dc4564b1d963a)) (q (w 0x1ce375807294ef 0x77a630cc711159 0x197c45641df8dd6 0x12de25b88ac8cbf) (w 0x2562600c6eb1801 0x1bac16149598dd6 0xc2637583088587 0x22b2175c6eb05d5))) (q (q (w 0x2c0c45646eb9932 0x31c665a88ac9607 0x22b264cccc51159 0x27444564cb5998e) (w 0x331677888ac93a3 0x2fea367c6cf1159 0x189401e48ad8b16 0x390a01ec6d70daa)) (q (w 0x22da5fdc5290b16 0x2282663c8b50d5a 0x2ca2356c8a90d5a 0x26ac3634b29892a) (w 0x39d418684049af3 0x35ee290870705d2 0x18ea6bec5bb168d 0x11ea2e5c63d0b96)))) (q (q (q (w 0x12346954d8180de 0x36362418acc9a57 0x364e1d08e8f0f05 0x36660e481dd1ac1) (w 0x366e43685391816 0x302a6cec6e11161 0x72449f4d9f8a72 0x1b826d0cd9f127f)) (q (w 0x36844364da383ae 0x36b6370886c9b43 0x22ac27784751685 0x1b5c312845718ae) (w 0x207c4554db7983a 0x37061b486251b77 0x1d1445582ad0c95 0x370436886ab103e))) (q (q (w 0xeac44f8db706d2 0x22926dbcc1d112e 0x36846db8dc1953a 0x142442c81d70762) (w 0x7c44f4dc390da 0x75c6e18d9c9b8b 0x3676436850910b2 0x228442083f91929)) (q (w 0x227a64ac6dd0922 0x244c1d5885913ea 0x15fc64a88ab15b6 0x22c44528f7b09d2) (w 0x21b4605854d0a82 0x24fc6ce88af1b42 0x244c24e493f90da 0x315224ec89f115e)))))) (q (q (q (q (q (w 0x19ec40f87f90ce2 0x337c4558b0b09d2 0x7746d688b1093a 0x24fc45383ab113e) (w 0xec444b8d9d115e 0x229224ec86d1b42 0x207c5e988ab15b6 0x2e7a49fc89d06de)) (q (w 0xcac5fd8327055e 0x8bc45384310fe6 0x22741b786310c4a 0x24fc2cb88a9088e) (w 0x22c444b86cb03ba 0x25a44c78b78845f 0x25643bb88a50292 0x22ac15c86ed15ca))) (q (q (w 0x24fc2848859045e 0x2274436836f03ba 0x225c24e86cb1162 0x22ac29c8cde845f) (w 0x34ba49fc81f1816 0x25fc452896902a6 0x107421988ab11a2 0x37f42ff895b1142)) (q (w 0x1b441d382770d56 0x187c1dc8a2d0dae 0x21b41b781dd127e 0x8bc0ee8d9f113a) (w 0x22c424e886d112e 0x34ac56d88aa82a7 0xca42a08547114a 0x10c43f98c0b0afe)))) (q (q (q (w 0x77444e836f115e 0x344c455422f90da 0x1fcc2bf83271a56 0x14e40ee836f0862) (w 0x2164436889d0a8e 0x9de24e822f0a12 0x353c0a68121156d 0x1de449c8723077e)) (q (w 0x216413b83230fa6 0xdbc0ee822f0a12 0x54c24e889d10da 0x77421841219162) (w 0xee460e891312de 0x127444e886d06de 0x21b40ee86e082a7 0x3cda090c1530242))) (q (q (w 0x206c729415387a6 0x94c12586770892 0x25c45fd84a50bd2 0x148c4048817114e) (w 0x1bec3d485291456 0x8be2f389af0f1e 0x228413bc6dd1155 0x8bc6328ba9074f)) (q (w 0x15fc27285e70b2e 0xe9a224c415080e 0x11244548cb314fa 0xe9a224c8a5081e) (w 0x25c2391cc691966 0x22a453685e905b6 0xe6c20e82050e46 0x12ac36a8a99144a))))) (q (q (q (q (w 0x54c22483d909b2 0x151c4528ba10c0a 0x22c429c85410a96 0x14a46d18c0b1456) (w 0x227c24e889d115e 0x21b40eb811f0242 0x25c424a8c7685b7 0x202c4c5852f00ae)) (q (w 0x210437d842d120e 0x1b74265848d1142 0x151c32288a51156 0x202445885390a82) (w 0x368c605857f0f8e 0x227c24e84e90a46 0x1a8443681d70242 0x15e16d8c1d088e))) (q (q (w 0x35aa0ebc54d0f01 0xe6e19182db8392 0x15fc64a848d045d 0x115c4548d6705b6) (w 0x22ac5d086050c3e 0x15042a388a515b6 0x75c4588d9b0736 0x111c45784e90f8e)) (q (w 0x15c42c89130a12 0x127444e8121113e 0xea02bc86d09ca 0x34541218c8f004e) (w 0x28b460f86af040a 0x165c31589d5145e 0x13641ec841514b2 0x31e42b2402794da)))) (q (q (q (w 0x1a6c4408c23029a 0x2fcc0138203075e 0x31ac5fa8a6d09b2 0x1b7426588a11082) (w 0x150445285390c62 0x15c1d5889d10da 0x17b43658182804f 0xee30288a9083a)) (q (w 0x28ac01d8a6f17e5 0x2e8402b83ab0a52 0x22ac3228c8b0c8a 0x229429c8057004e) (w 0x300a013c86d0a82 0x5ba01dca9b099e 0x3aec35284090c9e 0x9a432487010b72))) (q (q (w 0x1ba42f685e9055a 0x1b545128369083a 0x204c1ea84d9099e 0x28ac29387b109d2) (w 0x5dc194832d0a52 0x16c44b841218a72 0x107420789df0bd2 0x4845f983d91972)) (q (w 0x14a43bc8a2b0076 0x181445485970a42 0x22bc65b8ba11916 0x229429c80571146) (w 0x227c0cb886d0a82 0x25c44c94121804e 0xf6420e8c1f02a2 0x165c4548c6b17e6))))))) (q (q (q (q (q (q (w 0xab4553897083af 0x1814374841d0bd2 0x133c5018369144a 0x28ac0eb83d50302) (w 0x22a427485290ede 0x75e02b8c6b17ea 0x2c7c45389710449 0xec2918903102e)) (q (w 0x1a8445580571146 0x344c65942259142 0x1e143f28224845f 0x152c0eb88a10902) (w 0x8bc013889f0a8e 0x22940cb88ab0242 0x48629c886d0a82 0x18d436b83690e89))) (q (q (w 0x25c420e85e90c0a 0x2df41ea8c1f17e6 0x165c4548c6b0c62 0x1d120ebc5291456) (w 0xca4695870106fa 0x75c4578849065a 0x228475d8c6b17ea 0x227c09088d1091a)) (q (w 0x14e402b8197004e 0x21b42a088a50a8e 0x9c27487c6804f 0x302a013c86d1b32) (w 0x15e013886d05b6 0xf5c219855517e5 0x227c0ee8c0a8243 0x9e013886d00ae)))) (q (q (q (w 0x22c44368d990dc1 0x7c1e54027804e 0x1c443d7852280af 0x25bc27388b083af) (w 0x307445783ab1ad2 0xf6426d84c301ee 0x68c0d0845901a6 0x3de267802702e6)) (q (w 0x776457896f09cd 0x8964518c7914cd 0x67c0ee84591839 0xe2c1c788b11f1e) (w 0x37d426780f7072e 0x367c01381731a3e 0x5cc42c81cd044a 0x16e432540f7804e))) (q (q (w 0x1d1435288ab055a 0x227c67c87f103a6 0xda41cb838b1162 0x13a445481a31026) (w 0x22bc219845708b2 0x141c284855718fe 0x3dc01381731226 0x22c419284e6844b)) (q (w 0x3a420b8683027a 0x37d426784c30a1e 0x302c533853901f6 0x22bc451802702e6) (w 0x90e0e98a38845f 0xb6e11280f7045e 0x31fc2618459104d 0x14342858a890aae))))) (q (q (q (q (w 0x3dc11282db1846 0x22a207bc02702e6 0x1bc436b8e590c3e 0x22c429c8caf1a4e) (w 0x245c3e28c0b0812 0x308c1d5889f03a6 0x149c3dd84e90f8e 0x66402288fe844b)) (q (w 0x102465786f102b6 0x40c082806b1816 0x149c3dd872d03ae 0x894457824305b7) (w 0x41408187b1140a 0x228c24f81d70a4e 0x2d2112c8a51102 0x33c0d28c73026e))) (q (q (w 0x217c450884100ce 0x349c66f88ab11a2 0x1f1460588b10a72 0x142429389690486) (w 0x220401382251226 0x30d45c540cf914a 0xe5c1eb815300ce 0x90e26d8d68826f)) (q (w 0x5242b280fb18f5 0x5ac66e82430342 0x73407b8513072e 0x9c09b83d910b2) (w 0xe5c36a84d9144e 0x30720b5c539004e 0x9c29c816b026e 0x229442c851d1146)))) (q (q (q (w 0x21640e68c0b01ee 0x30d422f8b8a826f 0x3074280855d0dae 0x80c026416b872e) (w 0x367c36a8a270642 0xe5c09b816b02a6 0x147445181cd004e 0x3b5c07b88a510b2)) (q (w 0x22940678859039a 0x15a026c88101ee 0x74c42c889f067e 0xdc53140cf839a) (w 0x66c1cc839d1a2a 0x33c42c889f1082 0x367c0e681d303a2 0x22c2067c881004e))) (q (q (w 0x3de1b483a109c2 0x8b41bb83750eb9 0x33e427386db0d4a 0x6a44514137915e) (w 0x15645cd88a50a0e 0x74c42c81371162 0x204c3d887bb039a 0x33c27485271816)) (q (w 0x227444080270a72 0x4e46c940cf809a 0x4dc42088b100ae 0x3dc0e681d110b2) (w 0x204c45780271816 0x3de44f84e9103a 0xc9427586710da9 0x31f209bc3a100ae)))))) (q (q (q (q (q (w 0x1fc42e2861105d2 0x1ed44558b770cf6 0xda41ce86c30c0a 0xc9411685b900ae) (w 0x139c2a485450d4a 0x3dc09b88b119f2 0x204c4578027113e 0x148c40484e9103a)) (q (w 0x162449788a281ef 0x1e1c26485870afa 0xdb439987010f16 0x18dc45388a10dd2) (w 0x2274455867b11a2 0x1ec427487c70ede 0x1034605844f0a4e 0x22bc351832d0652))) (q (q (w 0x1e1c7ad86e882d7 0x2292121c48d1a56 0xd440ae8651190e 0xdf6125836d0fda) (w 0x228c6d78a8d1225 0x252c4508a0500de 0x153c24084090a32 0x1cdc38087c30f0e)) (q (w 0x22ac51188a906fa 0x19d433988b10486 0x25bc194832d0ce2 0x9c0c286a90d4a) (w 0x204c3b788af113a 0x202429387b10e5a 0x28ac29087070a46 0x302c22783b90a52)))) (q (q (q (w 0x74c27487c7122e 0x2ce44e2437d9102 0x3214351878706da 0x25c21c5c6750cee) (w 0x22c42cc858712b6 0x1e1c71c8b970992 0x204c39987010fc6 0x1ba21c7c63109d2)) (q (w 0x5ac1c7836d0de6 0xe2c2758329065a 0x113c1be85b9081a 0x3dc0e989171816) (w 0x22bc274876f0f8e 0x33c026889d1102 0x3de36e889a809b 0xdc611806714c5))) (q (q (w 0xdf619f83cb073a 0xdf40a3819514c5 0x724436839d006e 0xcfc1e583af1102) (w 0x7846b0437d8386 0x292a0f0c859039a 0x3bb20b3c1671da6 0xe40b38a370116)) (q (w 0x63452541679736 0x2e6c0b38c2b021e 0x30ac047818882cf 0x2d40308a368313) (w 0xab44a6418d8382 0x22ac65988a913be 0x225c0c6806f1afe 0x26940c48987076a))))) (q (q (q (q (w 0x143445781c50a42 0x14e41d9889d02ce 0x59e5cd80390aba 0x34540c4c06514c5) (w 0xe8402b83350f06 0xe40b38981113e 0x21b45cd8d631082 0x7160e181e11b32)) (q (w 0x1e0c68a81350311 0xe8402b83351b26 0x7140e18981113e 0x1b5411b86d88313) (w 0x63c51b8b57027a 0x63403089870316 0xe3e1d780bb016a 0x229c24182b90aed))) (q (q (w 0x22bc45185b51156 0x19c4898a730c92 0x8dc1a08231047e 0x3d24102819f027e) (w 0x2c7688edf01d2 0x225c4508a37130e 0x25404b808b011e 0xebc44f838f00de)) (q (w 0x3b4476f82048463 0x8c40198037130e 0x7140e18189071f 0x7166cc886c8313) (w 0xebc7ce41898312 0x22021cdc18910b2 0x62442c839b039a 0x7360e888808313)))) (q (q (q (w 0x7461d781891082 0x7440f1c1e3113d 0x294a0c4c1891082 0x37120e8c3d709be) (w 0x70c09e8a371302 0x34540c689c68737 0x1841cd80f10316 0x7140e180b50176)) (q (w 0x227c6158980831b 0x62c07483cb0016 0x71403081c3032a 0x2f45ba8f50832b) (w 0x14921cdc1c50386 0x22c40e1804d0cfa 0x22941be88810312 0xda40cd889d0a66))) (q (q (w 0xe6c05683cb1636 0x36406a8981113e 0x51c0e28a370016 0x6340e1813d004a) (w 0x67c0678bd08337 0x23402a8051023a 0x66c004808b00c2 0x70c0a3813d004a)) (q (w 0x271a012c18d038a 0x65405e40cf9a2a 0x33a0cac0250386 0x2d840ca81c501e2) (w 0x7140c6802501d2 0x2f668a80bc804b 0xa02067c1c3066a 0xecc0b28f51062e)))))))) (q (q (q (q (q (q (q (w 0x6240e189810272 0x63644f8025038a 0x6344c08b610169 0x34d20c6c89f0386) (w 0xc44070419592ae 0x6540b28b0d0342 0x62445884d7099e 0x4cc1d981c30272)) (q (w 0x277c1ec4133838a 0x21d415688ab0266 0x13a4275876f077a 0xecc44b889d06e2) (w 0x308c4c088af076a 0x22c444f818d00ce 0x9419281c50312 0x1e0c03280ce8267))) (q (q (w 0x33e01281c50266 0x3a40c58c2b0015 0x33c0e18a37027e 0x227c4c081c500c2) (w 0x940e280650f06 0x2cc6c2819c8267 0xcd419d8d15073a 0x4a609481c50386)) (q (w 0x4a444f8a371301 0x260209cc0250266 0x4a444f81390116 0x70c05a80250266) (w 0x4cc05a40258266 0x2d844c041298386 0x9409f80e90252 0x4a60e280cf0386)))) (q (q (q (w 0x2e5409480bd113d 0x70c0678133004a 0x2c21a8460804b 0x3cc074828307b2) (w 0x14fc0cf81a3114a 0x62445881c30a72 0x40cf40bd838a 0x4445b08d0901d2)) (q (w 0xe7436d889f1302 0x62445881c306d2 0x14c03440cf838a 0x3cc07483d90016) (w 0x1a60e281c3033a 0x33e52980cf196d 0x3a404b8141033e 0xd144c08b610216))) (q (q (w 0x2f4034839d113e 0x22bc0e281c30406 0x42c067814080d3 0x227c4c08b61012e) (w 0x67c18b83990a72 0x1a410280f11ea2 0x1a645781c50386 0x6a469484dd0d3d)) (q (w 0x1a9c40987ab12f2 0x14e427c8d351146 0x2294192813b066a 0x36c1ce83cb034a) (w 0x3a406a80dd02da 0x22044c0800b113e 0x22bc034898700a2 0x7140c488b10386))))) (q (q (q (q (w 0x2bc01b80330072 0x3692034c0250156 0x22a445586070842 0x2f614189e30c8e) (w 0x17845dd8aed1151 0x116c25f84951156 0x7444d680e11cca 0xc7c188814114a6)) (q (w 0x2f410283391072 0x14e4606892b114a 0x22847a8819f06e2 0x42c07488971366) (w 0x2540458097130e 0xdf444f898116c2 0x62445881c300d2 0xdc0198039038a))) (q (q (w 0x9405580af00de 0x81413d80b880d3 0x25651a8d29063e 0x22bc27087ad0e21) (w 0x2e0c04a80e30d6a 0x18429c8c0d114a 0x28dc08588a31202 0x4c409781270222)) (q (w 0x26044c381c101f6 0xda41ce8393113e 0x7140c488b10386 0x9401b80330072) (w 0x38ec51b403780d2 0x70c4c381c1024e 0x1a40128033038a 0x4bc02b4039806e)))) (q (q (q (w 0x70c01c8981113e 0x2e204ac025006e 0x227c0e18069003e 0x294a034c0391302) (w 0x1a403380650f06 0x260444f81c50386 0xf2a034c0950072 0x70c07881351a2a)) (q (w 0x2c44724095838a 0x25403481a500ca 0xdc01c8981113e 0x960e281c3004a) (w 0x9442083af0399 0x784012884103c6 0x22046d58854804b 0xdc42184037804a))) (q (q (w 0xe644e80251162 0x1a607d8cfd1b55 0x1b0a04acd4f112d 0x3432057c7711356) (w 0x8dc35840b18742 0x176435840bd8c92 0x14fc31640cf9292 0x38e1d28cf481bb)) (q (w 0x260a078c5d9189d 0x3c631380f11736 0x2202079cbb3174d 0x42e44e88a511ce) (w 0x369a093c0051049 0x105c27a4129881e 0x4aa097c0b51ae6 0x278431d4131929e)))))) (q (q (q (q (q (w 0x19c468041338eea 0x229c57889190b12 0x4d64c88d7107b6 0xe3436980d71345) (w 0x1fdc33886051a52 0x22844b785bb1232 0x2fd448988a713da 0x2f94455813517ce)) (q (w 0x15442aa8d251a62 0x242c3e387db134e 0x9429c83230f96 0x35c6844135915e) (w 0x33bc06bccb11a9a 0x741d5896e8273 0x944898c1d115e 0x164c09c8d010ce2))) (q (q (w 0x349429985391512 0x21043ee80b68277 0x5b624184851156 0x940b688650365) (w 0x104c4508055009e 0x2644671800b07b6 0x14e420e813b19fe 0x14cc5248a8907b2)) (q (w 0x374c67d8d2514f6 0x13e2c981391962 0x4e465886631a01 0x2c3e8804e8277) (w 0x2a2460e8cff1ae2 0x4e46588dd31a4a 0x2dc68a81f482db 0x296c01188eb016a)))) (q (q (q (w 0x66407d806f09fe 0x1c94440802501ca 0x211c19187c702f2 0x5f42b38c4b08ba) (w 0x2c240b6814902e6 0x4e467d8d25004a 0x3920c6ca790a72 0x1f4c698893901f6)) (q (w 0x22040c683230aaa 0x4e4692802502f2 0x4d402741798a72 0x326c528802d0b66) (w 0x29e40b68b091a12 0x49c027402d9a4a 0xb400583b10fa2 0x32c46e98d251512))) (q (q (w 0x5e2016ca790272 0xb609d802d0292 0x2b3424185e31155 0x164c21985f1183a) (w 0xf6c1fa83ff1142 0x349401284ff14b6 0x33fc6ab841d005a 0x45c2b28880809f)) (q (w 0x52402780fb004a 0x22aa027cd250a66 0x100c2d486431b1a 0xf6462b842d1142) (w 0x34a41ed840f09b2 0x35406d84ff14ee 0x107402c804f0016 0x34940128d570a66))))) (q (q (q (q (w 0x94605402d805a 0xc8a016c02d0a72 0x942bf404f8f8e 0x1e7429440598906) (w 0x9fc5f58ecc81ab 0x662093c76713f2 0x1e9c03d84a9133e 0x1e1c4d78d370dfe)) (q (w 0x22c209ac103020a 0x131c2a283d9180a 0x2b3c0cb844f026a 0x228c28c80250646) (w 0x4ee2c88bc9005a 0x186416780f307b1 0x243a079c5911792 0x1a9458485b907aa))) (q (q (w 0x1254211867101e6 0x1f2c3d5890b02de 0x49c457813b0f8e 0xb445185910dd6) (w 0x11fc09a40f388c6 0x94457857f159e 0x25a401688a30a32 0x162458841278a4e)) (q (w 0x49c2858c9f0d12 0x69c6d584c70962 0x4d62918817005a 0x16242d085b90c85) (w 0x276209dcbc90c36 0x9409383230992 0x25a43d8802d1146 0xc9456e41278a4e)))) (q (q (q (w 0x9458b86b9113e 0xf6409385d91846 0x1de440b81350276 0x36ac45885210a46) (w 0x22ac07988a7034e 0x4d644e802d00b2 0x31343438be912c5 0x4d4093813b8c32)) (q (w 0x16445580f3114e 0x16445540f3913a 0x1c6ec8aca80b3 0x2ad42118bdd17b6) (w 0x2f242e883d90962 0x2ba4025823500b2 0xf6c1f088a70b22 0x16601688a301e6))) (q (q (w 0x3ce5a5895b160d 0xf4c57381711cdd 0x49e21680270aae 0x22bc67c8ccb0d49) (w 0x148c48586bd183a 0x1afc71e8df4826b 0x10743cd85e90d96 0x2024519813518ce)) (q (w 0x302c29185250a72 0x9c01288a712e2 0x5b60938bf51152 0x1e140b8c7e5172d) (w 0x151448586a5081a 0x302c291857f089e 0x3e2c0bcc8af19f2 0x165c45580250b32))))))) (q (q (q (q (q (w 0x49c5fa816d031b 0x2a0b6c2891156 0x12444208e41185a 0xf64267860f0afe) (w 0x946058539004e 0x17a41298426832b 0x654453897117f6 0xf642678df5113a)) (q (w 0x22a43038519004e 0x1494519853917ea 0x151424689af0f1e 0x942bf8c0b089e) (w 0x2d142f4419588c6 0x22a4453897117f6 0x26bc455878f0c0e 0xf542038c1f195a))) (q (q (w 0x165c45488a10d7a 0x220454589ae8337 0x168405183df07ce 0x173c74e89710ae2) (w 0x225c44e8b270b72 0x133c455816d1bea 0x2fd40cd83d9032a 0x113c29c80271142)) (q (w 0x28cc29188170afe 0x228c293872d0a4a 0x1af46118859183a 0x1f144528c0b0a8a) (w 0x5a46c840a3804a 0x9c4538a171b56 0xc945cc41959146 0x2a9c72682ad05be)))) (q (q (q (w 0xf6426c84cf032a 0x1f144528c23183a 0x121442084831156 0x656012857f0146) (w 0x227c374832b1da9 0x107c5db82ad112e 0x13a43b78025154e 0x36ac0b485328337)) (q (w 0x229c5a68a17092a 0x21040ca84150336 0x120c24284811156 0x9c3e288a50146) (w 0x942bf8c0b0a72 0x307445185230f5e 0x1f02051cc2310b2 0x229c5a687d50932))) (q (q (w 0x22ac65985971f12 0x61423184830902 0x3074451844f004e 0x1a4c72641959162) (w 0x35b41e18205064a 0x227c2cb82ad0b5e 0x32cc553827f0b9e 0x22c4274876f0c8a)) (q (w 0x2df20cdc0250146 0x26d20d1c597183e 0x1474557888107b6 0x68c0d4cbf5114a) (w 0x66c45584911082 0x216460e88a30a72 0x65445088b11846 0x15fc29187af0146))))) (q (q (q (w 0x228a0cdc0251816 0x308c42c8c1d0352 0x1ebc05181951142 0x94605857f0a46) (w 0x6a628c89548347 0x71624c84cd0b0d 0x1f043c2849f192d 0x21040d18971038a)) (q (w 0x9c0c2848d0922 0x942bf8c0b089e 0x228c35085231012 0x68e0cd80a3183a) (w 0x1f040e6c40d0639 0x32cc0d48971038a 0x66c45381a31156 0x28c45881951142))) (w 0x9c0c28c1d1146 0x942bf8c0b089e 0x28e29188170f5e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(1,220453289410566),(7,53174921293809348404454691480333893642),(13,7261360160768925175141195976376392),(14,544999332760715296),(15,1581233),(18,33),(19,14563901555),(22,14698602610),(23,1085481322133446801),(27,963857191877173307),(28,138550947881016),(29,579422437386288076322892251251),(30,9335137989766931775669),(37,1058473471284658290),(38,1117012015338209395),(39,27649605664),(43,106115490054304),(44,71032472413995956953145367),(46,9335174030109896728768),(47,74962256311735308865028210),(49,119311374590104),(52,8523368653383382794263),(53,8120827936),(54,61661120461090940959932552),(57,15975173127648921772049),(58,9150512881256066441231),(72,6494042131851751071879),(74,376862),(81,136903761952883),(82,12765664863547799822362),(84,544759813944144032382082695302),(87,1445724207648178236),(88,9335174018563480723570),(94,75264524646608067821510808),(96,4612194975767178207264),(103,9187564034978299248792),(106,335),(107,1017933926738583666),(110,68725584298016),(111,116010960453811),(113,9335169526507383267443),(114,1288047087694594070),(115,1040455773166362759),(120,9335174030107010637969),(121,8892389116998617612505),(122,76472712537912401219207283),(123,129754183884832),(124,116560246309013),(132,3172948079714691530758),(133,981886983951613966),(144,9335110967620351402099),(145,563016481593196636),(146,117277610963797497126060049),(147,986407629298966643),(148,127008157278374),(149,1288047087694561294),(151,532377692914555063382530179212),(152,3210102781589172961294),(153,1445717610041507888),(154,72846414685407234176819315),(155,9335043399328665411705),(156,1017933926738903154),(157,9335174030111171895410),(161,65289410679054060817121415),(167,10551749296938616569873),(168,136905372827849),(169,136354006147224),(176,3394610777814940999711),(177,27202970889757340920266758),(179,76472712272169237013012625),(181,5030631849143765083810575176638496),(182,66196695443142787321430063),(183,188022327492678),(184,122115380277620310331408456),(187,9335043359739870642208),(188,9150148073742794539040),(192,1139547609620979900),(193,1581102),(195,37783138130469271665631246),(196,2072609),(198,8634116653675893907568),(200,9335174025161289031864),(201,309519165923766780676683456544),(203,23622975520),(204,1288047087694594062),(214,1558296054712582170),(215,76473561097148644206379196),(216,1558296054712647754),(217,193520221159456),(218,1531950),(219,1053962174002225353),(220,96718677547955175890878481),(221,1139531115805270173),(222,76473745587108479151587442),(223,9335137998015013953709),(226,517967839459205205),(227,19647221500728248306376718),(229,7969961829223145652376),(230,13208332681419567013961),(231,4612194960923368349713),(235,63228026216470),(236,34156139256653304165687328),(237,188022327394326),(238,1116998270905720947),(239,5301805073),(254,222104838832168),(262,1324083581899038735),(264,9187537021625127215218),(268,126456253759655),(269,1121528814138663081),(270,76473745564587181741637746),(273,1612345298024603689),(274,65894464019798415165825139),(276,846778493143672122828983975942),(279,5030579865034943024517606068346912),(280,626464156702155485953305747592),(289,53171411951680257706899136493163708448),(298,32038452888361113923944458),(300,614090803705735664516096958635),(304,8892389103253648261258),(305,1139547611097399374),(306,1058470171138973835),(309,130868618266211813188427790),(310,60486364449180741304786930597185806368),(315,16106774560),(318,11142887365091176865806),(319,136905372786861),(322,188022327492630),(323,4169432579004432769056),(329,11142342363015744405542),(333,1558295504352788506),(334,8707921662516351344815),(337,11879440430),(341,9187564045424532250829),(346,1855549572299366432),(349,11142342353119804121105),(351,414381199000682528),(353,1012672735236750103585097056288),(355,33851841631294956146851856),(361,113260301246479),(363,62129386946608),(364,1504246261309063182),(365,36574249204354885343248415),(369,508950193300045838),(370,139103053766684),(373,2515303550009019421672902249234470),(377,1504245711217672206),(378,99517816004722),(379,1017931725836279922),(381,102266662445171),(382,98968060182643),(388,37783396339850306654568465),(389,213310893596689),(393,1121530463406276722),(394,139102986346675),(401,23623073824),(405,292759817054060569),(409,297122838540062315287765139462),(411,1044962120432033961),(414,1121523315305357481),(425,94905288935630121780789279),(430,1139547610694828146),(441,11585073224685896048666),(451,37478951172067865624117276),(453,2454461274771536372771170040635424),(455,76472675378681089593909393),(462,106115557032093),(463,11807033183448947097632),(467,16107814944),(468,623997044324473749823011897524),(479,1441187618913452064),(480,960756330244797690802749276192),(481,1441187618644951072),(482,11806479192865622065184),(483,12765561280205473407007),(484,111225787599529898595065903),(486,284758249333407423136013074464),(488,216059672625224),(494,85765866643483),(500,11843296142911737389103),(512,100953386305342292135370766),(514,63779392602162),(524,136355549880457),(525,1085494518286459078),(527,1085494517279613073),(536,35738154893344),(545,579422134970316159343226077299),(565,1035949424760234190),(566,17594266599438),(567,37782916774058281973399612),(568,414366903872913440),(569,9335038901779036323954),(574,8670956121173276352647),(579,927828394320977935),(581,11806208973589243486237),(587,27506272503542194532073478),(594,916177787583101432530488442964),(595,8892195436922919960721),(596,103375628089504463476916294),(598,118211795902578),(600,120410819158130),(602,117112149532786),(603,986406525491798130),(605,118211661160562),(606,120410684416114),(610,981901281160478835),(613,193521630052369),(624,14020088512500852293692),(627,68727597850680),(628,413),(629,8121122872),(630,12618090908207934595091),(637,37481017220918218510893084),(649,136354006220952),(650,4575337528514627559456),(654,50033617788953),(656,432),(657,420),(658,416),(659,428),(660,424),(662,8523413693780991525032),(673,563013732679770189),(685,1139527816330846322),(687,32438948806682),(689,517964540790104090),(690,17594266632214),(692,118210990121095),(693,12322888959833657434129),(694,9335169526511544615112),(695,1504253408134668358),(697,508966134742253585),(698,86441553675605619815735313),(700,123623216985036756824997898),(701,355810211233259542),(702,103375185313601849316196424),(703,655392),(704,68723839205405),(705,563012083009781840),(706,517972787932479526),(707,63779392733266),(712,129208120270962),(714,15436898419),(715,15705333875),(722,1612416773058781222),(726,9150666051479267909830),(731,4464634545524208705568),(741,7464223873909382567510261274902572),(742,297139463225581012236298698758),(750,132504641413265),(751,292766414593589277),(753,1117025214578606280),(762,9335174030111171772494),(766,8670987641972487217325),(768,129207784546474),(777,33853944816841031007174696),(778,6174548000),(785,16174620839),(788,132504909906093),(790,6174670880),(796,1657386792527921232),(797,1657386792527921200),(798,1657386792527724592),(799,1657386792259289136),(800,1058466323049865370),(802,139104932995265),(806,76171514199764863985188979),(815,75264229494198740293148786),(816,134705409581170),(818,124808731189362),(819,73753072219680453824766066),(820,134155586650226),(821,8670987648569691291822),(822,9335070435223637811314),(823,9335174018562608398450),(829,66528239034471),(832,297140974715081595626671513649),(835,139104933027954),(836,136905641074802),(837,136905640812658),(838,139104664330354),(839,139104664068210),(842,2089234281818527575651939109789706),(844,9335169523759611019379),(846,76171514199764863649734771),(850,206716307144808),(851,206716307144760),(852,206716307046456),(854,1053955569750859818),(856,9187523502581048737944),(859,1121523865060548665),(864,12323478996806590398478),(865,1711436585663037500),(866,1711436585662906428),(867,1711436585126035516),(868,193522435842080),(869,128655343083563),(870,14020088508102268911676),(871,1121525515335147634),(877,563016481593065532),(878,7583948832),(879,932353986195079307),(880,8388870173),(881,309517350985362219609727647761),(882,544997684231667760),(883,193522167316512),(884,1441187618913386528),(885,596758131850837821648973447282),(886,11806425149670160719904),(887,508956791510655001),(888,213856219643910),(890,216055242899462),(891,1121524412400894064),(892,213308745809960),(893,220457719136328),(894,222652312666118),(895,224851335921670),(896,224853617901608),(897,14905261979072161218600),(898,1049400838805782545),(899,3547451),(900,32989308665882),(902,23575750664013640577925126),(903,3318031),(905,563012083009732650),(906,1139539913106628796),(907,3186967),(908,1540340481685938263),(910,11806564761258609205280),(911,481918149437308975),(912,10551893412126692425745),(914,3383583),(917,5821333838919515698717910129434638),(918,3514655),(919,10551947470165694996494),(920,563012083009585200),(921,216057524879400),(922,4612194960923368480800),(924,3187043),(925,1139547609419415666),(926,3186983),(929,3186987),(930,35738154827808),(932,19647258394225192691040270),(933,2973999),(934,3481903),(935,34155991687194967395319822),(937,118761685901447),(938,3186995),(941,3350835),(944,3383611),(945,3416379),(948,63145347823026137274167280543772074015),(950,792339660444858289422978187312),(956,3547457),(957,3187015),(958,28110587807869520008265734),(959,3219787),(961,106115288629401),(962,222656742391880),(963,224306009833544),(964,3285329),(968,3318091),(969,181972664418344),(970,27808651491856696322809878),(972,1139547610761625714),(973,517972787932512298),(974,3481935),(975,3514703),(978,43432789884945),(983,3449175),(984,3514711),(987,27506087995559712257204238),(988,8389361696),(989,3514715),(990,26391433527334),(992,37480131907821365445066780),(994,8389353504),(996,50032946708506),(999,34156139315207796238442528),(1000,1058466323049701515),(1006,132503232192657),(1007,3481959),(1008,109118173252581696601702472),(1012,3383659),(1013,31131758528153741401669642),(1014,32989308600346),(1016,4612231017211802509372),(1017,35738087718941),(1021,13892771975),(1022,129206509461594),(1023,76171477306278366437564558),(1024,1657386792527913033),(1025,11806479223652350337056),(1026,3383667),(1027,3416435),(1028,3449203),(1032,11806208973589243494429),(1034,37782289463144991374442527),(1035,3449191),(1036,132505983885488),(1037,36573880323514957748928556),(1039,508942496047685664),(1040,292764765259038737),(1043,66496823744058005826723980),(1045,193522435358749),(1046,3039553),(1047,8121024568),(1048,708167596529302768272017711126),(1049,4612231017210392838176),(1050,517970588104056911),(1051,121510666248348),(1052,136904768463029),(1053,1080949682140225564),(1054,129758144356491),(1055,1080969473349263407),(1057,58830449360938),(1058,544759209075239204665674637457),(1060,544997681681334304),(1061,9150620967646654177296),(1062,14315218372491477352488),(1063,37783211917445566571085856),(1066,409860003831472150),(1067,8080583716077746520086),(1071,193521630044177),(1072,105558955311126),(1073,616562451916671906465533198450),(1075,563013732679901244),(1076,132506923172013),(1077,1504315530608689166),(1079,1135009371148263485),(1080,10551893412126692392977),(1081,7600923335263932358715),(1083,8486340030308973068315),(1085,1040451924875927757),(1087,138553096110173),(1089,1040451924674601102),(1091,1504311682318065678),(1092,47455983803686217311174796),(1093,130306356633800),(1094,1855545174051389472),(1095,9187564034978970435768),(1097,1585317101915709472),(1098,708177872841491411418101317646),(1100,716158662482206859),(1110,109412029908202684592807978),(1122,8855486620552029077654),(1124,10551803340134145040398),(1125,360305564456271886),(1126,747746613439932897057971732522),(1127,1585329197415661585),(1128,193521630437408),(1130,409871548636438542),(1131,5111707024243891564343202242879514),(1134,76472712258655138790621324),(1135,113808983547975),(1137,1139547608681250930),(1138,7121289985950399856793),(1139,409860003831472142),(1141,113259361591311),(1147,3408064),(1149,1139543212647940268),(1150,277330306866150151540777033775),(1151,12765664862997775466522),(1153,1067473522573025395),(1154,981890282486972449),(1155,113813010899089),(1156,28723126303),(1157,3449209),(1158,3088705),(1160,481917599077490714),(1161,119311441690777),(1162,3383599),(1165,2892063),(1166,1058466323519627465),(1167,6862999541770848927915),(1168,1040451924674600975),(1169,1585329197416046624),(1170,1139540462862172328),(1171,307042983687456023622700843014),(1172,9187451444438664429682),(1173,995415378242396298),(1174,1058466873409683663),(1175,74962256293718162583183475),(1176,113812742267015),(1177,9335174029561348718773),(1178,105565599809583),(1179,954876934080757899),(1180,3547423),(1181,111225640025577860217970735),(1182,37480722275687667310362664),(1184,11806425149669892284448),(1185,8670956116774760177821),(1186,1441218405574606873),(1187,12766061192959392145434),(1188,136905372663977),(1190,11142315338119512449038),(1192,842271545871089778),(1193,1139531664487506066),(1197,139104396075240),(1198,1139547609016713330),(1199,1139543212648317130),(1200,3121505),(1202,87421443301462),(1203,2515296122368783587787465577086982),(1204,3514721),(1205,13023964301730452537376),(1206,1414190210337841178),(1207,136352327991353),(1208,128658296430691),(1209,8154442783509445722226),(1210,120407060603014),(1211,102814874558598),(1212,3383643),(1213,1121528811856715921),(1214,2842939),(1217,1139543211641249949),(1218,1085496717980836020),(1219,87421711769734),(1220,3099395317540793450536),(1221,127008023109834),(1222,986406530055225478),(1223,1139531116141191322),(1226,120407194820742),(1227,37783396492972694723559456),(1228,123323789556871279865020458),(1229,9335174030110903435433),(1230,9335137989765589434525),(1232,1121528813870022824),(1234,3547439),(1235,139103053766856),(1236,391857152744226838),(1237,3416445),(1239,213310893555784),(1240,1040449725651321031),(1242,113812742332561),(1243,1139547610090455154),(1244,224306479620128),(1245,2892111),(1246,3416411),(1247,62569253608759576897404954),(1248,118211393167502),(1249,1139547610493419634),(1250,35737886392352),(1252,121510397894811),(1253,139104395829424),(1254,12765628834200420999194),(1255,9335174015815440072885),(1256,76473745632143375913828466),(1257,157785757630486),(1259,1053963273782313099),(1260,1540287703248683087),(1261,104580717454789895864901658),(1262,121509928083654),(1264,3481969),(1266,127007485706375),(1267,2170366398229017461856369264246802),(1268,1035948325181448397),(1269,118211392684167),(1270,1693489814769115192),(1271,626472622171535567917967384691),(1272,9335151499467107565724),(1273,37783211921949166198521888),(1274,15201202550771682639897),(1275,986406530055766216),(1276,1121528813870399654),(1277,986406530055569587),(1278,33853797224871844402069553),(1279,1040455773166624934),(1280,1139543209829310579),(1282,1540350927046369350),(1283,32340684347767820887670790),(1284,1693419988063002680),(1285,16175169585),(1286,11142315338119445266446),(1287,16107814993),(1288,13651540942794041221170),(1289,5839044630),(1290,8670960626972531286130),(1291,56630687948822),(1292,37783211921946417352228890),(1293,129207784136843),(1294,581898014790542441863391010931),(1295,33853944816850376856010792),(1296,1139543212648317098),(1297,1139544862318485724),(1298,1139531116342493384),(1300,990912328639144083),(1301,3481963),(1302,139104060407989),(1303,9335169523761758765171),(1304,1751941487941246982),(1305,3416427),(1307,87421443301514),(1308,1531968),(1309,1116998273120764071),(1310,132506990731465),(1311,131955220938833),(1312,186372858675272),(1313,1139547609218121885),(1314,1058470171944542347),(1315,118211393167499),(1316,986406529451376754),(1317,65289410557456870878118033),(1318,968390482010407111),(1319,7084252354570109820987),(1322,9335137985368885264541),(1323,139104396075177),(1326,12322780866295170981919),(1327,562985691509030944),(1328,9298280537014675341427),(1330,136903694032953),(1331,986372986628210710),(1332,9187577558973267247304),(1333,3506368),(1334,9335151511563212128460),(1336,1062978718434410635),(1338,309519769796236659144075239438),(1339,986407080079573106),(1340,124259646742642),(1341,1017933926604423282),(1343,1139547609419292786),(1344,118211594494102),(1345,79167991570447),(1346,95667175546895),(1347,8892393559564879331360),(1350,1139547061341700301),(1351,113812742463633),(1352,1540347077950365775),(1353,9335038907277064642675),(1354,986402131606552718),(1355,8080642292017880490119),(1357,8634067138824709456076),(1358,6107168797),(1359,9298280541963685781725),(1360,7505387856700126030729720984199195),(1361,13356005721448725102666),(1362,60150553536432805996773516),(1363,136905372786864),(1364,138542827675707),(1365,16174096433),(1366,1139531116678127770),(1367,1540294300586926150),(1368,76473745654659724246352064),(1369,9187460451637516640371),(1370,124259109585010),(1371,1288061931101593622),(1372,64987548258139110620332170),(1373,1040449725517127830),(1374,1558357079889764378),(1375,13892804747),(1376,113812943544455),(1377,9335174025712856965339),(1378,32039412254177976394047494),(1379,1139539913509396685),(1380,1139539913509298381),(1381,1040455772025503878),(1383,1585333594590093344),(1384,1139531116543623282),(1385,1139547610090717298),(1386,8670987639222433071242),(1387,1085496717980688557),(1388,1139543212782157992),(1389,9335169526510470668403),(1390,11806479192865622130720),(1391,11806461178465904492561),(1392,1035945575932559499),(1393,118761685926023),(1395,13893189767),(1396,1058472919313989746),(1397,8486475169637500305608),(1399,13577312604387052888111),(1400,13208413754460270772294),(1401,1040455773166624942),(1402,1121523315976634537),(1403,14020088509751536082989),(1404,8560329705974532849870),(1405,1040455772629491847),(1406,1121530463808970968),(1407,1139547610761887858),(1408,94904624852840169098043423),(1409,9187446934790850691186),(1410,1058472370632253645),(1415,1121530461929537689),(1417,616566985867709920896671506464),(1418,8707921672962785788108),(1420,98416425255046),(1422,8338896712343852466290),(1423,136905372827879),(1424,616566985867709920896671514656),(1425,8634116677871190270156),(1426,1053962173465329862),(1427,1135039612953886924),(1428,104579868404599722252656671),(1429,1842040971433844776),(1430,9187564043225643262066),(1431,1058473471284396146),(1432,9298276030114096889970),(1433,118211594018951),(1434,76473450479738995181469876),(1435,355810211233259546),(1437,131954280636463),(1438,11806997106822568337440),(1439,131949516365927),(1440,1139547609687761010),(1441,13825351712),(1443,13208386729564038815782),(1444,9187537018878160076914),(1445,1085495068377948360),(1447,75264303281175584350568562),(1448,136905372328105),(1449,35738154893343),(1450,1121525514999603314),(1451,65287861012938631364616327),(1452,1139544860908806301),(1453,9298240006267967611082),(1454,9298240006267967471818),(1455,1139547605325471858),(1457,1666466560019808338),(1458,198463056855046),(1459,76473450479738995382894798),(1460,33853797224878442478633000),(1461,626464158805286995980201558130),(1462,1540357530223042642),(1463,990912328437940362),(1464,927827294809628700),(1465,9335174018015335997554),(1469,1139547609688113266),(1470,76473745650166570851860680),(1471,120960976511003),(1472,9335174027361318961352),(1473,995415378779332754),(1474,75264524642109967228846280),(1475,136903694680181),(1476,1139543212648267957),(1477,544757697290793403921059741836),(1478,1837662170402906144),(1479,414366903872913437),(1480,8707921672960638042284),(1481,481918149437284378),(1482,7969808679346279465096),(1483,113652309244507547402813512),(1484,105556874756128),(1485,139103053611165),(1486,9335137998565105172637),(1487,37480832969660159670714408),(1489,113812943659143),(1490,8043753311868605218931),(1492,1085494518957662409),(1493,15089792453708613804042),(1494,1058472916428152946),(1495,119850727104539),(1496,8892389116448459006066),(1497,132506990485703),(1498,119859249930267),(1499,132506721984657),(1500,76171477279255118197964914),(1501,1062978720179503218),(1502,1139534964968824946),(1503,1044962121573015718),(1504,1139534962686836850),(1505,9335137998015349252265),(1506,116009685147786),(1507,1139514621117661341),(1508,1085496717980950733),(1509,7564079388915934544008),(1510,127008090284239),(1511,1630361895557636173),(1514,8486470661086043594866),(1515,9298280541962477576307),(1516,11879637135),(1518,1017928976990093426),(1519,127008761258150),(1520,1121528812595151024),(1521,1040450275608019079),(1522,9335137998014275797193),(1523,1058472920589369458),(1526,8671010164368401842290),(1527,8634112156672665083962),(1528,118207768879242),(1529,8117553798412569755763),(1530,1058466323519627468),(1531,9298240006267967209642),(1532,1044962122310992040),(1533,517973337956999210),(1534,8523377665534265466995),(1535,1135039612953878729),(1536,409868250168680467),(1537,579422437386274564424498511987),(1539,1932087675817869326),(1540,139100906021032),(1541,753696),(1542,121510733349021),(1543,1247046469598402444111371694857565554346160133588142177020594382037064),(1544,66499000730108219589451930),(1545,1139544862318362829),(1546,75264524660127114651353202),(1547,1058466323184050376),(1548,1085496717980852429),(1549,1121528812594897041),(1550,136903762043084),(1551,1121523315976560841),(1552,1139531664151781490),(1553,136903761952921),(1554,76171514199764863985320051),(1555,113809051148334),(1556,508942495779250208),(1557,5903674260600472608903),(1559,1135039612953886861),(1560,1139540462862344349),(1561,28110587807869519404285958),(1563,1612416773058781282),(1564,104576326557677776622018591),(1565,269898132273184108093777444874),(1566,616566986089566322167060824244),(1567,71032730763038616022532234),(1568,1139539913106366621),(1569,292759816450072593),(1570,235851083300886),(1571,7084346957107501006992),(1572,4612095881731566338080),(1573,8338914712448710787186),(1576,9150688560678224183411),(1577,128103306305670),(1580,53199119357155448965939336),(1581,1121511768487010418),(1582,102266595254418),(1583,1058466322848080019),(1584,76171477238713925323776114),(1585,76473745654661923538010226),(1586,1044962122311327951),(1587,1035947225669820618),(1590,9335110971468507898056),(1591,9335174029561080512725),(1592,71032915289033846801662066),(1593,113809252556943),(1594,32039633624114613744893962),(1595,921139219441970303187357958226),(1597,9150553451042148909206),(1599,986399382491603098),(1600,71032472544653680582041734),(1601,8043753311868269699187),(1604,129207784562827),(1606,127007486197961),(1608,777460801270952862130324717608),(1609,13892698187),(1610,8523364116245630296096),(1612,9335133493863415980146),(1614,129206509101195),(1615,1121520566325100658),(1616,1139539913509134509),(1617,986399381619105906),(1618,129206509478030),(1619,1135039612953886923),(1620,9187564043225576104141),(1621,129206509478086),(1622,9298280541963685626060),(1623,213311497658440),(1624,1017933926738837618),(1625,1139543212648243404),(1626,71335294367415393269940338),(1627,136354006221005),(1629,127007485845639),(1630,132504104345705),(1631,2140056527769685803014),(1632,9335174016365196017848),(1633,1139543211641364653),(1634,1121515066619011186),(1635,65894058065284569856688170),(1636,7600896314770914394139),(1638,33853944816841031007215656),(1639,544759813907237043329574289551),(1640,13892698183),(1641,1040445326933483655),(1642,990912328840241299),(1643,9187564043226314031272),(1644,990912325082046578),(1645,1044962121035858055),(1647,9335169526510537777267),(1648,134702590951592),(1649,8080646800015688802418),(1650,1121523315305160857),(1651,7504798598752878612143434870915144),(1652,1058472920589443186),(1653,626472622134709627167352127603),(1654,11806208973589042167833),(1656,409871001766641678),(1657,113812943519879),(1658,9335169526508390031475),(1659,5903674262249538740366),(1660,136347831410803),(1661,1017933926738862194),(1663,986407080079450226),(1664,1099002568590942322),(1665,9335137988668561154249),(1666,1139547610493157490),(1667,1135041810835865715),(1668,986406526230118514),(1669,1139534963089514610),(1670,1139547609687883890),(1671,9335174000970690699378),(1672,205060126621702),(1673,9335174030110165246157),(1675,8338910223695174844530),(1676,1139547610694869106),(1677,15089576277628300705802),(1678,990912327095312498),(1680,134155586912370),(1681,16912711773),(1682,120410953375858),(1685,4169342507561641214001),(1686,136349642924089),(1689,14020088505352482938909),(1691,1842004685268148230),(1692,932356187030143111),(1693,120410617364555),(1694,1747432393037717551),(1695,1139528917520367730),(1696,7969961830324536705174),(1697,1824007878944710662),(1698,626472622171607639805522198643),(1699,1819489987075645487),(1700,132506990272655),(1701,8043748803866770071667),(1704,8634067138824910782578),(1705,1302574),(1706,113809185431598),(1708,932356186829086859),(1709,981904030141407378),(1710,124259378307186),(1711,34456304550111119189278738),(1714,1040430481714544807),(1715,120960977551507),(1717,1581086),(1719,9335174026808475754610),(1720,69823546729544850863652978),(1722,76473745587107379573063794),(1723,9335174016363585175666),(1724,1878069771338743868),(1725,4243233067197262110767),(1726,108203325485551235583762470),(1728,13893156879),(1729,76473081472792229632860314),(1731,8671005662968670707912),(1732,118211392708743),(1733,1139531116342476954),(1735,132506990272685),(1738,127008760782983),(1739,8486470663288824971398),(1743,1810464),(1748,986406529988247702),(1749,117658348617751),(1751,127008023109774),(1752,977399330801049742),(1753,128107534688406),(1754,1040450275608436886),(1755,5132066190362437466743772921839648),(1756,76472638732920062094139546),(1757,1080899648723738656),(1758,1049465171377447046),(1759,1035947225669755014),(1760,14629994525),(1763,16912195675),(1767,124258908258418),(1769,102816350888050),(1770,7969961829221736317074),(1772,1085496717980590253),(1774,1630433370859986986),(1775,13577348635934797389872),(1776,1139543211104600240),(1777,1085494518957547689),(1778,1085466478122467473),(1780,1378133375638200343),(1781,1121528814205984944),(1782,1139547610761617589),(1784,1139544862318485692),(1785,12322888959833657188366),(1786,990912328639144093),(1787,9187460452737296728210),(1788,13355929156955920621615),(1790,1139539912234213546),(1793,1121524415823773900),(1795,129207314800782),(1797,8597218685024632193230),(1799,136905372336297),(1803,6125438744705404038538038238920710),(1807,5111707026057354508643886771110033),(1809,109412398870107956040917039),(1812,132506990420113),(1813,1139543212648046737),(1816,109412029908191688335450154),(1817,222659493994568),(1818,747805852612901954708832616486),(1819,747746613255447441372409577512),(1820,224308761436232),(1824,127007485730951),(1826,1058470170803527819),(1827,129207314800775),(1828,120410415939723),(1829,1751932692720738310),(1830,1121530463808970936),(1831,1085496716705767594),(1832,1085496717511073962),(1836,12765628834200420605963),(1837,921139219441970303187357696050),(1838,136905372541104),(1839,66498926925102680015872140),(1841,891425031574052344718489354278),(1843,8195009592078595304595239553302568),(1844,1823983689688825871),(1846,139104396075184),(1852,2515318405289453831147565816905772),(1854,139104597016669),(1856,13429788193594314154028),(1857,132506654941360),(1858,113812742193227),(1862,19646963250823612227272719),(1864,132506654736553),(1865,113813010628679),(1867,75264524660127115389788336),(1868,1121528813870096557),(1871,102816485367922),(1872,14942272553111431372815),(1873,9298140900131283918875),(1875,136905372278929),(1880,16107307089),(1884,25390246441301327309316143),(1888,299609599688991978583224606749),(1891,28110882955774701039091752),(1894,1121528813870317752),(1898,4612104892779514535976),(1899,16912179232),(1901,66498483964537087903039633),(1902,9187564034979037544632),(1908,132506654679185),(1909,252559414977468399692252766214),(1915,1121530463137374361),(1919,1824007880823758854),(1920,34759827421229969580310534),(1922,1139547611097522381),(1923,11584825526706189361181),(1928,74962256293718159831400582),(1935,105563720712225),(1943,1324114368828596230),(1944,76473450479738993033724076),(1949,3874104517194728964120),(1954,1058466873409659027),(1955,76171182131347190535807123),(1956,55616380669045303061651592),(1958,626446022704158281875865084041),(1962,1139531116342124698),(1965,15089729419809256800296),(1966,9335169515515353694236),(1967,9335169526511208923336),(1969,74962293200719308108980422),(1970,76473450479738993235148974),(1972,36557907971070132391120708948521549968),(1979,1049465170840576134),(1980,120960977592459),(1987,1067482319538479302),(1988,75264524642109967430238414),(1989,1121528813870399662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c40d8af705dd 0x161c32c86a50602 0x1e1467c84e70eb2 0x25c40e281cd0f82) (w 0x113c0138185114e 0x242c012857f1816 0x26ac2918809102e 0x65645488af0a4a)) (q (w 0x1fc476a83070661 0x1e143af87e5172e 0x139c352840d045a 0x22bc227854519f2) (w 0x68e24f857c8337 0x16644508b231146 0x2edc5cc41a98a32 0x1724420822b045a))) (q (q (w 0x9424184851156 0x3ac20e6c5b90b32 0x2bcc15080990c8e 0x262c4ff8daf08ae) (w 0x166445081a31146 0x189458f8cde83a3 0x1dec0e884831156 0x165c29f8caf1162)) (q (w 0x15fc29187af0a72 0x2b6a0e8c0251816 0x33e435241e19a26 0xb440e68aa7115e) (w 0x22c4719818d0fca 0x242c605853903c2 0x15fc24288410a46 0x73601286dd1156)))) (q (q (q (w 0x22bc7198cf902e1 0xf645d4803a82e3 0x28c0b887c1098e 0x118c2cc8597039a) (w 0x14e40138185114a 0x302c22785231216 0x942bf86dd1156 0x8d4154852c8077)) (q (w 0xfe463289ff08f6 0x13243f08b9683c7 0x1dec0d441f5899a 0x228c0fa87c1135e) (w 0x242c3d7844f03c6 0x165c60585230afe 0x942cc86bd1966 0x18c44508027030a))) (q (q (w 0x148c48581708353 0x18c40d488b11816 0x6a645780250b32 0x31940cd811f0a25) (w 0x2fd42dc88a90b2e 0x1f1467c88a50d4a 0x15fc60588a10b32 0x22bc291890b004a)) (q (w 0x5ac35241f58146 0x22943e0822f099a 0x113c291890b030a 0x4dc44f8849091a) (w 0x1244420851303da 0x14e445880270afe 0x9445588af1816 0x32bc3bd81a282d7))))) (q (q (q (q (w 0x302c451816b0347 0x15fc24685230f5e 0x32ba0b5c8ab004a 0x229407f815b0de2) (w 0x22045fa846d0332 0x21642cb80bf00de 0x24bc64a847b136a 0x7d40b583f91226)) (q (w 0x1cb4248848d1082 0x302c293857f0146 0x22ac45080250b32 0xe8c4f788a482d7) (w 0x3ba44518205155e 0x165c071884103c6 0x32cc203848f0812 0x5ac3d788b10352))) (q (q (w 0x148c2bf80a303ea 0x38e01380251142 0x9401d84810afd 0x5c4458416b81c6) (w 0x5ac48584811966 0x302c291857f0146 0x38c01285990a32 0x57c1ab416b8c62)) (q (w 0x7f4083824b05da 0x22a465787850e2e 0x2abc65980190812 0x90c45188ab03ae) (w 0xcbc19683291226 0x14f429d857f12de 0x14943b185230f5e 0x69c45784e90ede)))) (q (q (q (w 0x1f1445883b3113a 0x22940128c0b0146 0x10341c541a9913e 0x227c0d4882f09d6) (w 0x2274457853d0afe 0x9460580a30766 0x7a409b41a9914a 0x302c29c80270352)) (q (w 0x1f1445880a3115e 0x8320d4c025114a 0x42c2e185850aea 0xeac00d83db113a) (w 0x229c4b888a91ec6 0x2284071873d1966 0x1214247830b1156 0x2164420851d0922))) (q (q (w 0x9c09b81ef03e2 0x14f429d85390afe 0x1cb429188171816 0x22c405188af0a4e) (w 0x220401288a50f8a 0xb6c50241378352 0x10341c584fa83c7 0x20bc275822b04de)) (q (w 0x21644b7839f128a 0x227c0f188a31226 0x22bc0d48881026e 0x1f1429e87af0ede) (w 0x148c274857f0146 0x61401288a51816 0x10343e04137804e 0x7744b78a09105e)))))) (q (q (q (q (q (w 0x148c4858027030a 0x94605857f089e 0x13242c341a9915e 0x25c409a87c1099a) (w 0x22ac45080e317ea 0x21042488485091e 0x244c02681a903e2 0x4dc28c8027030a)) (q (w 0x302c2bf844f0146 0x28c0264135804a 0x38c5fa819483bb 0x210424288a101c7) (w 0x228c28981dd03da 0x4dc28c8027026a 0x4d605180250afe 0x4dc28c846301c5))) (q (q (w 0x2a4429940e38146 0x1b74455816b114e 0x244c45180e31142 0x1ebc0128c0b0a72) (w 0x4d401381690a46 0xebc0d440e3826e 0x1464051813501c6 0xc1c1c340a3826e)) (q (w 0x1bb41438273045a 0x1de42418aef1282 0x23443e689e10fa6 0x89209aca3901c7) (w 0xe5c36b89030766 0xf4c28880270aba 0x1a1209bc0a307ae 0x57c32d8709061a)))) (q (q (q (w 0x1e4397416b85da 0x1c5c0b581070de2 0x10243c289af101a 0x127c557853b0032) (w 0x1ebc2bf8c0b03ae 0x149c39685231012 0x1e6c0e688a682d7 0x22a4365841d0902)) (q (w 0x2a4c0908bf31142 0x4dc44e816b114a 0x1444350811f0afe 0xf4c01288a3196e) (w 0x157444b844707ae 0x48605180271162 0x25c401d8af31141 0x162456385890a32))) (q (q (w 0x1f0426684c90cae 0x28c0138447030a 0x302c45881210a32 0xee2918809004a) (w 0xec24681e11155 0x22c42ae80250afe 0x13201dc0a3004e 0x9c2ae81ed071e)) (q (w 0x22aa09bc0a302a6 0x4dc420849119be 0x9c2ae80250afe 0x146c673416b8146) (w 0x210c247853b1012 0x25c42bf8c0b0a46 0x1b020cac8a9004a 0x121403b81971376))))) (q (q (q (q (w 0x1b2c0ca8af31142 0x65644b80250b2e 0x25a4265821b1155 0x227c15b86e90eee) (w 0x1b5c10283690742 0x9430f8c41145a 0x225c22381950aba 0x3da0cac6a11162)) (q (w 0x1b5c1d1820505ba 0x120c45589830c4a 0x28c013855d004a 0x1b5c7538bc681ef) (w 0x6a62ae89830c4a 0x1b2c0e889711085 0x28c20e842f1152 0x1b2c5fd41cd912e))) (q (q (w 0x229c302861f1152 0x12340e6898b08c2 0x3dc45081a91156 0x5ac0ca884100ce) (w 0x1574090803b114a 0x28c44b88b1004e 0x4d201dc0250afe 0x17a209ac347004a)) (q (w 0x149451985870a36 0x946db88a51816 0x25c445486050ce2 0x2d6409a88a11316) (w 0xf4c1eb8a551156 0x115c0908185112e 0xec1cb86d70c3e 0x28c45880270aba)))) (q (q (q (w 0x124409b88408243 0x295445581210afe 0x94458803b072e 0x28c1eb83d3004e) (w 0x47c2c5819a8077 0x1bec3d484a502a6 0x22bc48586a5081a 0x148c40484470afe)) (q (w 0x1f1467c8c0b0a8a 0x28c65b84e5004a 0x16345e48b3e823f 0x12942c4811f1152) (w 0x38cc37d87d70f52 0x242c40486a5081a 0x148c2bf88a50a8a 0x33e427287c51816))) (q (q (w 0x111c01288af196e 0x2d0a08fc03b0146 0x1f1445280a3024e 0x25c2090c0250076) (w 0x28c2c48bc9031a 0x9401d87c5114a 0x229a093c1211156 0x1a84454818d181e)) (q (w 0x148c4048817023e 0x1f9409385251466 0x120437d87a91c66 0x225c090816d1142) (w 0x15142bf87c5114a 0x111c01d80251816 0x186c230411f8146 0x2104033811f0866))))))) (q (q (q (q (q (q (w 0x22ac0b688a1090a 0x15fc45285390242 0x9c01287c51816 0xee01d88970146) (w 0xea08fc2d1154d 0x2444ba41218762 0x210416881ed108a 0x14e436e84851156)) (q (w 0x246012857f1816 0x6643c381051a6d 0x1bc2a2848f03b6 0x11e4458884107b6) (w 0x10b4549890708ea 0x111c01380911142 0x48444e88810076 0x28c1eb83d30a22))) (q (q (w 0x1cb429187af1816 0x94451857f0a4e 0x26bc51888fe824f 0x57420480190206) (w 0x28140eb88e70a76 0x1ebc4de8127114a 0x302c29185250afe 0x28c22380251146)) (q (w 0x49e090889d1102 0x329432a88431151 0x11445083570536 0x1d8c0ae807b0086) (w 0x239c0378525137a 0xc2c3864135804a 0x4d437f86f11372 0x215429d80ff01fa)))) (q (q (q (w 0x94605857f11ce 0x220401d82890146 0x142442c8121113a 0x2e34458416b824e) (w 0x1ec07b86ff02db 0x2a5c07e88a111d6 0x25d40cc80e5001a 0xec05180270292)) (q (w 0x49c28488591102 0x942bf816b114a 0x149c39684e90f8e 0x191c22b8c7e801b) (w 0x241a07bc3d305a2 0x22ac36e88a1085a 0x11d207bc02501ee 0x1214450842d1822))) (q (q (w 0x15fc00680f71082 0x49c0b588a50aae 0xec0518027004a 0x25d42778cce801b) (w 0x10b454b847508f2 0x24402688a1025a 0x54c65b803b004e 0x3460585390146)) (q (w 0x11e44754027804a 0x2204473806f026e 0x1f144588121113a 0x940068027114a) (w 0x24660086f0809b 0x134420841d0616 0x14ec00888b1026e 0x239c42a87c5026a))))) (q (q (q (q (w 0x302c2bf8027114a 0x2204090889d001a 0xec1da80a3004a 0x9e18882fa801b) (w 0x2bf201dc025074d 0xb341658ecd19c2 0x2e147c48bd6809b 0x21bc52788d28147)) (q (w 0x4864d5852481ef 0x181c5fd41278d9a 0x4d629c8922825b 0x4de24882c50c79) (w 0x5ae523893708e9 0x3de07b886f1165 0x63606c87fb0239 0x364005843d08e9))) (q (q (w 0x6560c684f30226 0x3640ca87530231 0x11d20cac18d09e2 0x2a0cdc18d09e6) (w 0x66c21d80d90ff6 0xf5c0ca8b248337 0x63427884f3174a 0x12b40b541958336)) (q (w 0x5ae0ca818d09e6 0x65642088cf1155 0x2a0cdcd8108d9 0x5ac27980d91262) (w 0x1fec08d416b831a 0x2c04d847a8237 0x5ac06c811709e6 0x29aa08dc0d90236)))) (q (q (q (w 0x125407d83af188a 0x5ac08d81111146 0x20b5c4f50237 0x1e7c435418d898a) (w 0x7bc02b41a98a4e 0xb5431441cd873a 0x7763e288a483a3 0x133434041e19162)) (q (w 0x219c09384310e8a 0x78e2778dbe824f 0x32a40f4cc1d1799 0x8361568e6c83eb) (w 0x86e2c88c1917cd 0x34041ec84dd18e1 0x8962c88bb11792 0xf62117c4391315))) (q (q (w 0xcdc68242438d12 0x35dc4ae85d709de 0xe541c88359040a 0xa061098ae884df) (w 0x2bca141c5910cd5 0x247467142878b22 0xa866928439144a 0x1baa154c55116f9)) (q (w 0x3072167cc150436 0xb563438b7b1826 0x327a16dc36f1e0d 0x12ec00542dd896a) (w 0x16441008bf885f7 0x31742f2430185f2 0x56c0cc43018602 0x3f468d431780f6)))))) (q (q (q (q (q (w 0xc7e0ab8baa863b 0xcc615782b30e01 0xcd6255846b0a65 0xcde57185691571) (w 0x5fa19dc4b91b51 0x31ea0bfc5351ace 0x225a1a2c4f909ae 0x35746ba42118422)) (q (w 0xae41598b9e86fb 0x1644598438b84e2 0x7560ea8810871b 0x164453b8ac717cd) (w 0xf645f38db4871f 0x13e45f182fa8727 0x22946e382be85f7 0x186c0e88cb4857f))) (q (q (w 0x2f2c623864683a3 0x10740e882bf0386 0x180402f861b1776 0x1aac18941d18b22) (w 0x1b5c1ad8f64857f 0xafc02f81d10c32 0x84c24a8d25031a 0x2ba427f86010042)) (q (w 0x33a45f38daf0096 0xffc6ca80e717da 0x1644002800717c6 0x9646b28b908043) (w 0x227202fc5ab12b6 0x65c3e9870706a2 0x2dc38a8a3f06d2 0x96205bc601048a)))) (q (q (q (w 0x2da073c3d3037e 0x8fc09e81c3054e 0x8142e982410476 0x17c59780e71722) (w 0x13fc17382f501a2 0x54c25d82f71b9e 0x11544e882fb0016 0x2eec2178459086e)) (q (w 0xe4c1e986010c3e 0x842c88bbd071e 0x12ec58e8bb880bf 0x3c4205bc5910012) (w 0x9741808b310402 0x12b41c983d30c02 0x2dc005859117ba 0x12b427c40d18042))) (q (q (w 0x4f65f3839301cf 0x2c22b8e4501a1 0x2dc09e85910c36 0x2c02d8bbb0042) (w 0x4f43008021016e 0x2d545a7405b8b22 0x97c5658bdd09de 0x84004843704ba)) (q (w 0x16c2c8813d0c02 0x7fc48f40b780be 0x2cbc17a82a5042e 0x12ec17b865f1b9e) (w 0x8402d80b70016 0x17c2c8813d0c02 0x1484042826a80b7 0x229c24186e480bf))))) (q (q (q (q (w 0x2de45082b9115e 0x1f6041807d0de1 0x33da041c0b71155 0xcac38040b783ce) (w 0x3a8407240d19372 0x1704352413d8256 0x6fe3478204831b 0x70e59a8b671711)) (q (w 0x2ba20e8cdb3177d 0x86010802b07fe 0x3242015c3f90b59 0x1c1c37483bf044e) (w 0x1f9c2e441ff8ef2 0x283474687bc842f 0x70211dc5290e9a 0x3420f5c1eb012e))) (q (q (w 0xec401740d199da 0x8fe3228ab0805f 0xcda0e4c1c91539 0xbb44884241800a) (w 0x1ba41a6829484b3 0x1de44d2819904bb 0xa9653585210e5a 0x392215fc14d0fd9)) (q (w 0x1b6c458409d813a 0x14d429c819485f7 0x13446dc84768603 0x5ba19bc5350a6e) (w 0x19721c7c5270f62 0x10ec23a439392e2 0x392404681948733 0xe6e2938969004a)))) (q (q (q (w 0x269413e82ad1031 0x27ec1b3439d8a42 0x2524170820304f6 0xe741d585e31032) (w 0x78c1ec845b0736 0x1654522839907da 0x1429a85391316 0x234037809d112e)) (q (w 0x10ec5248e4900a6 0x14e21d85370956 0x11d41ed838f1145 0x10ec29b849500a6) (w 0x2360a7884080a7 0x14602980511c91 0x149c3968a850331 0x22c41bc87ec80a7))) (q (q (w 0x225c365886d113a 0x1447a2800a813b 0xde623481da84f7 0x2714240830d13f9) (w 0x15fc275882f16a6 0x3494299430d83a6 0x28605089ea871f 0xe665a387df0a51)) (q (w 0x98630d883d04c1 0x1ef43fc859b0c75 0xcb437c439b89d2 0x200c3a289c506fe) (w 0x1aa21cec4e90ede 0xeec1c585eb0b36 0x14a4515837106d6 0xca433f84ea874b)))))))) (q (q (q (q (q (q (q (w 0x32437887eb135e 0x124a1d8c71f1726 0x1bc43d1807100f6 0x14ec29e8caf07a2) (w 0x270c53f88c4877b 0xf46723827a8797 0x2f721f3c3ef0835 0x25f405243f58b22)) (q (w 0xbac5fd40a586aa 0xf84603852685d7 0xe8c5cd803c87ff 0x302c29c81768807) (w 0x11b418f8564881f 0x1cb418b89b9063a 0x18b218ec8a50a4e 0x1e7c23f82d90896))) (q (q (w 0x9ac3e942d98a4e 0x231c0ae88b2863f 0x106e2018204882f 0x2fe2211c5011251) (w 0x238c60e44378b22 0x4540ba833a8877 0x2e411c803e82eb 0x594413403f816a)) (q (w 0x8e654083d88173 0x2dea19dc4af0015 0x4345ea443d8a12 0x111e79d86a4821b) (w 0x34217ec2fd06cd 0x902068c4e90ede 0x272c42c85ff1966 0x1b2c15680d10c32)))) (q (q (q (w 0x1d144558245048e 0x1f14458881f0fda 0x8c2120c0251142 0x34442c803302ce) (w 0x1f14458824106da 0xecc01288a51142 0x7040b4814913d6 0x2c04781e7022e)) (q (w 0xebc44f83b5112e 0x59e30f8afe81a3 0x3461d980d11139 0x8c6220892b1db5) (w 0xf64033845b033d 0x90632386491b66 0x2b5413e82ad1676 0x34c29089a50462))) (q (q (w 0x2f546cb8595095e 0x79c0ba8007112e 0x2dc04b806f02ca 0x1b744614231822a) (w 0x7445cd4441804a 0xda410381a11c3e 0x110415c881f052e 0x944558521134a)) (q (w 0x5d41da8897075e 0x25c037816503ce 0x34c2578115016e 0x2b46cf819e82eb) (w 0x12bc06981750482 0x2dc0b281e7004a 0xed40688231022a 0x672069c3b3075e))))) (q (q (q (q (w 0x90403387dd0622 0x306c6f241758472 0x3b40778c7b154e 0x199c32440ed81d2) (w 0x6840cf8027015a 0x3840ba84d709b2 0x2dc1d981e701da 0xec08a84f902ca)) (q (w 0xebc1d9823101a6 0x45405b8097076a 0x4bc01f402781a2 0x1ae411e86b0807f) (w 0xe2056c0b518a6 0x9444f88af081e 0xebc088896f0766 0xfa068c0271132))) (q (q (w 0x22c00281e709e2 0xfe44c811100c2 0xebc0f380ad01a1 0x444030808b000a) (w 0x9e013803f1132 0x1faa01fcdbb113d 0x1dbc3de825d0082 0x10629089a509d2)) (q (w 0x2b615c826b0a41 0x34627e8db109fd 0x34e25c811509f1 0x1612070c1570ac9) (w 0x210a009c013002a 0x2bf200ac0470092 0x270a076cecd0636 0x229a077cb7b1586)))) (q (q (q (w 0x45645088a5106a 0x1b22097c36d1199 0x16440e1416592d6 0x229428e888082eb) (w 0x11b43d88378833b 0x1a920d0c57f0a4e 0x94c37841d191fa 0x8f600a81988463)) (q (w 0x672120c4b1193d 0x10bc121419d834e 0x2abc20481a28487 0x149c605857f0f62) (w 0x120452084a88347 0x1ebc3ce856f0a8a 0x148c2948c0b0afe 0x2cb426b8e5e86f3))) (q (q (w 0x1960328c1b1d32 0x1ec0cc804907fd 0x15bc24089d91e02 0x41449c87af0f3a) (w 0x148c2948c0b0afe 0xebe1f08a170a42 0x1f2447f8ac50331 0xed629387bb0e5a)) (q (w 0x1bc40fe836d0249 0x2b7c09581050dfa 0x5643e987791272 0x12143d286e702aa) (w 0x110645088eb1082 0x37ca224c3c51161 0x1e7c453884111d6 0xebc45044578a4e)))))) (q (q (q (q (q (w 0x116e246857e88b3 0x21b222ec1a31145 0x21b222fc8a5153a 0x22ba0e4c8a50392) (w 0x22ac230c8a70a2a 0x123e1b8812688d7 0x127634783a31be1 0x22ba251c2d10c8d)) (q (w 0x228c44f889d0882 0x22a424788aa8883 0x1b1a247c89f113a 0x2282254c32312c2) (w 0xde445044af80b2 0x12fe242857e896b 0xabc0ff44c39082 0x13164018d3c83ff))) (q (q (w 0x119e31684670359 0x2e72264c32f03a9 0x260c49244cb8c32 0x32cc5fe88a2899b) (w 0x14e42ae8b9b0ac6 0x134630c8bc3099a 0x344548b2909f1 0x159407d889d09af)) (q (w 0x2ed426889db1146 0x72447b89bd08c6 0x6646e3846689a3 0x13665da85270e5a) (w 0x229447b89bd09a2 0x6467844d1804a 0x331c21082ff140e 0x181431388bb040a)))) (q (q (q (w 0x118c3238e6d1d22 0x136c3e2889489b7 0x55c13582ad0566 0x2cdc418872f082e) (w 0x149c3968463034e 0x14842688897010a 0x18642664157804a 0x1bd439f820e882f)) (q (w 0x297200bc2b3002e 0x1e4437e842b0032 0x10ae14c834f1cce 0xacc1578017141a) (w 0x20c412e815902aa 0x231c47482d9166e 0x2140ab8905116e 0x1de44d284d1112e))) (q (q (w 0x1484403872d0f3e 0x16640d388f70a4e 0xb34748415788c6 0x26bc2108090859b) (w 0x149c39683171152 0x119c457853b159e 0x66404089691126 0x2065da85270e5a)) (q (w 0x55c0ba88f7137a 0x26f426c409188c6 0x2294012809111ee 0x55e25188ea8123) (w 0x50401980d90239 0x1bc6d740d9828e 0x11740068bcc823b 0x51e04888a10b32))))) (q (q (q (q (w 0x11d208ec11d11cd 0x1ca420e87af0e32 0xc5e24f872f0f6e 0x11ea048c0911141) (w 0xdb43814467937e 0x1bc437e812515be 0xc5c03784668947 0x1d6218bc49f02ba)) (q (w 0xf9a266c2f11cd2 0x2c921f3cb9b1a06 0x31426644d193ba 0xbd45e044d98606) (w 0x99457d82050016 0xbd62c88bc31bb2 0xf9e04883e70391 0x2c9423d86251a91))) (q (q (w 0x724201899c89b7 0xf9c26d83ef059a 0x2440d383b705ea 0x1cac3974091828e) (w 0x12545f88aba828f 0xbd620e806f0f6e 0x54a048c0911dad 0x262c36f847b05ea)) (q (w 0xfe45e681a71646 0xf1448686a485eb 0x191c32182ad0b72 0x2aac35243e78ce6) (w 0x208c3bc890b078a 0xf9c30286c31052 0x297a1f3c67306e2 0x229226dc52103fe)))) (q (q (q (w 0x3002048c0250122 0x24445544dd8852 0x139e45086dd09bf 0x228a15ac4910569) (w 0x1bc6d78479128e 0x57429388e70f76 0x9445284e7113a 0xae0158bcc89d7)) (q (w 0x1b9c246849708cd 0x119e27487c70f92 0x3d3224bc24f1199 0x22c44208f4903da) (w 0x1f140e482b501f6 0x34b419284e910aa 0x137c44e800b175a 0x139c1328afb115e))) (q (q (w 0x119a278c4eb0b22 0xa9403f807900de 0x212427888970572 0x137c457802b1146) (w 0x2442c8889d02ba 0x279a015c4e709d6 0x123408187871eb6 0x15fc42a87c90a76)) (q (w 0xca419688a91816 0x474451884902ba 0xac27384df115e 0x9444f88a5113a) (w 0x55400b842a8057 0x11b4293879f02b2 0xabc1598521134a 0x6ca048c2d9166e))))))) (q (q (q (q (q (q (w 0x2e3208ec47f0a92 0x23820d9c3270e02 0x152430940918122 0x19cc40186db0d86) (w 0xacc157809106e2 0x14844d2877904ba 0x297a048c4e9103a 0x1fc4708e4b098a)) (q (w 0x14843bc8091010a 0x9762c684a48123 0x1b0c3628803143d 0x1c9c39289ab0ede) (w 0x71c7ae8b888857 0x1d64288075040a 0xda41b782e50dad 0x28f420d42e58c32))) (q (q (w 0x23ac46486e716e2 0x1dbc3bb872512d2 0x1d430c82e50dd2 0xab444e8bc30596) (w 0xedc01586190c8e 0x297c4584075834e 0x15e43eb825c8597 0x1bec3c387850f52)) (q (w 0x47456781590a8a 0x26ac4b4819909c2 0x1dc43bb8725100a 0xdc433983c50ede) (w 0x228445788eb1162 0x97601585190b32 0x2f8c27c83f31901 0xca44cb42e589fa)))) (q (q (q (w 0x3ec43682e50882 0xb0421588711192 0xac0068841057a 0x22741b886310bce) (w 0x97445788b10ce6 0x23ac2f3889d00ea 0x201c04840759142 0x39b2048cb3711ee)) (q (w 0x228459b889705a2 0x288c26985330292 0x186451e89a707b2 0x2b3c0b8425d95b6) (w 0x26ac485896909c2 0xaf63b887730eee 0xb1c13881210d85 0x200c1e28add044e))) (q (q (w 0x22c41b88673057a 0x179c28c80910b32 0x29c44e825d115e 0x1664015863100ea) (w 0x1d645082771142 0xabc1868e4b1099 0x2cdc15281050566 0x682048c0850342)) (q (w 0x242090c8a3095e 0x4e409040918dba 0x228403a85910056 0x4864d383d080eb) (w 0x97655488331161 0x97415ec53907a1 0x10e4646889d0242 0x97645780750056))))) (q (q (q (q (w 0x2c25e8bad0c81 0x9742c8866b15f6 0x1d6015807500a2 0x227a12ec619145d) (w 0xc944e2407580ea 0x12c45d683f48583 0x1d2172c59114f6 0xbec4574075804a)) (q (w 0x74e0e98d9e85f7 0xc3656d89f71535 0xbee07b8d2305f5 0xc362cb8ba90619) (w 0x227443684691191 0x228c2bf816f1142 0x2b6c54d8495061a 0x1cb40e9802b05f6))) (q (q (w 0xbee03a85270f62 0x2bdc1f9c32d058d 0x22c43398add1006 0x5640aa80168837) (w 0x2142bd8a0d166e 0x20743b784bf0836 0xb2c29089a509d2 0x228445488af113a)) (q (w 0x74c0158599061a 0x3a4200bc0750c62 0xda43a28205055a 0xf5426984030daa) (w 0x2b6c4c18a9b1806 0x15fc242841a861b 0x13a440e876f0122 0x22a4457889d0596)))) (q (q (q (w 0x5c451830d1142 0xac2cc863105f6 0x941d381d300ea 0x1d041074017913e) (w 0x24603f8e691c2e 0x1a94196840d16d1 0xa94048874483a7 0x244775823a8123)) (q (w 0x246127832d0652 0x1f8c2018407172d 0x1ccc43682050ce2 0xdb41b78cf50daa) (w 0xca4196863106d2 0xf457d80a88477 0x189c2e8820507b2 0x1d1415686470c92))) (q (q (w 0x165c2cc82cd0476 0x34274881300a2 0x17b201ec17715b6 0x359c3a2841d0716) (w 0x3904774800b0476 0x225c36580731082 0x1af40bb8329007a 0x113c29080510b32)) (q (w 0x204c3e383230a72 0xf6454857f09d2 0x19cc0b8840d0d49 0x15fc191803d1162) (w 0x204c3e386310b32 0x23dc519889d09d2 0x5c03a802b115e 0xf6c24c816e807b)))))) (q (q (q (q (q (w 0x2234246847b0f82 0x13a43e3857f0646 0xf143f985270f62 0x146444184c71a56) (w 0x1ce2bf84e90ede 0x1bc04c80ad112d 0xad4194884100e6 0x22bc27488ab1092)) (q (w 0xf449788a3113a 0x5c03a85970056 0x38c44884017804a 0x362c5128149083a) (w 0x227a01ec495049e 0x1d2c5064017802e 0x11ec10385ef00de 0x174464685b5083a))) (q (q (w 0x107c6f0407387de 0x5dc194844105a2 0xb460585391aa2 0xac00b88af00ea) (w 0xcb469b89e68153 0xdc456e88031c72 0x22c42408103020a 0x1dbc45088a90342)) (q (w 0x228c605857f09d2 0xb40548075115e 0xedc00b802b113a 0x19a2054c03b034e) (w 0x9405441778b12 0x15940a48a668153 0x1b5431381be85f7 0x392c09241bf8dae)))) (q (q (q (w 0xb340df836913ce 0x210429c832d0652 0x103c08181051152 0xb445182fb0646) (w 0xbc274876f0f8e 0x69c03a83b7113a 0xac00b80a9115e 0x225c0178840859b)) (q (w 0x22c416580910612 0x40c082889d0072 0xb445182fb0afe 0xb3429089a51152) (w 0xac00b80750b32 0x2952166c0a9115e 0xdbc36a886d0d1a 0x34ac3f9430d86d2))) (q (q (w 0x3364441886d098e 0x390444b800b0132 0x40c08288410122 0xad419489a50a72) (w 0x14840358c0b05f6 0x22a445584e91092 0x14403a8599113a 0x2a401688a3059a)) (q (w 0x94457802b002e 0x2140564017913e 0x2cdc4398b928057 0x229404088a08123) (w 0x16540e185270f76 0xdbc15f4081802e 0x3d540a487ec8153 0x288c36b84d306d2))))) (q (q (q (q (w 0x2a4436855904ba 0x18645108245113a 0x97604080170b2a 0x2b3c1d2820b0761) (w 0x21f4157824f141a 0x56416c82a510f2 0x2cdc0428877029a 0x204c3e38017034e)) (q (w 0xafe29089a509d2 0x69c46d8cc90121 0x1c841f94091857e 0x122c1b980a904d2) (w 0x21b404887f3029a 0x149c39684e90ede 0x22bc45085210e0e 0xcb41a789e68123))) (q (q (w 0xda43028b5317f6 0xba433886d50da2 0x125432e865705da 0x25c404885591536) (w 0x227445388af1152 0x2b6c12e85231012 0x20631880170102 0x257c21c8c830bc5)) (q (w 0x165460c86191966 0x24418b88a28123 0x16544af8439114a 0x2460408017113a) (w 0x210c2f48c0112cd 0x324c42a88e70022 0x23dc3e4806f1466 0x2ed445489710216)))) (q (q (q (w 0x1af400b81a7114a 0x227404880810c62 0x13dc24a8aa084bb 0x4ac07d800d12e2) (w 0x2ab46dc847b00de 0x2024293872d0292 0xbb408442bf8a46 0x3142166c2db0992)) (q (w 0x21b42ac86d1145a 0x17a41298605059a 0x3ec00889711086 0x139415f85650332) (w 0x149c39684e90ede 0xfaa129c5210e0e 0x92c0b783cf0f36 0x1be43c684950a9e))) (q (q (w 0x392c69b85330f7e 0x14e428c8149029a 0x1be411885ec857f 0xafc4f3836d173e) (w 0xca419681050206 0xc8c227840f05f6 0x1af412988a30afe 0x13a43e384630c62)) (q (w 0x8c645485270f62 0x1074191853916dd 0x13a43e380510462 0x22bc00b88f71466) (w 0x204048889d04ba 0xed2048c03b0103 0x63400d42318206 0x157c29d86550ca6))))))))) (q (q (q (q (q (q (q (q (w 0x11402183c70536 0x149c3dd84e91026 0x10a200dc523102e 0x224600870b0efe) (w 0xdb473c40898e1a 0x36ec614893b06d6 0x44118801b0112 0x239c42a87c9056a)) (q (w 0x22945da88ab0b76 0x5c27487f9114e 0x2b1200dc463115e 0x158c61c81030896) (w 0x6c04840898022 0x22742f380810d7a 0x2642ac883a8037 0x16ec31c8e0707a2))) (q (q (w 0x91405488ab114e 0x10e42fc86030c0a 0x13a43fc80910cd6 0x6c4578595113a) (w 0x360200dc0170102 0x25c40858af107b6 0x148c40b81a7114e 0x6c04888af1156)) (q (w 0x26ba04cc081002e 0x2a660086f10936 0x30ea118c49711d9 0x824421836b00f2) (w 0x1b2c6dd80ad1276 0x2bc41ed8a8f112e 0x22a442089711afa 0x13a415a84630ff2)))) (q (q (q (w 0x5c2918817114e 0x24444e88af1156 0x26428c80810036 0x1b0c1968ccc8037) (w 0xdc456e88030103 0xb2c4588673023a 0x18c444e88a1115e 0x13a440e87c70ede)) (q (w 0xd4a048c5e70036 0x1d844bc89ab0ed2 0x2661b8876f0ee2 0x95208ec01b1161) (w 0x10c1348803065a 0x213c50c809913e6 0x19cc0ae853f14ea 0x474452881506e2))) (q (q (w 0x26644e88af0bce 0x52429a85390951 0x1b0c414870706aa 0x9144588cf906e2) (w 0x10e42fc86030c0a 0x5c2ca889d0132 0x19ea048c0910036 0x22f446088b90ce6)) (q (w 0x19ec4554099917e 0x2a129c673114e 0x9567a38e4700a2 0x5c4588253115d) (w 0x124a048c0910036 0x48c316860b0612 0x1e247198b8d073a 0x1d5c3ac875b0eaa))))) (q (q (q (q (w 0x63432c80cd05de 0x25a440988091006 0x13a429186310ef2 0x148433985270b0e) (w 0x230445c8bef0132 0x185a04cc8bf1176 0x392c15287ef055e 0x17aa129cb37010a)) (q (w 0x202125c24b0c1a 0x10c440e85490652 0xdc42748a5f0c2a 0x9760c689888103) (w 0xca41968af7114e 0x204c40e85490a8a 0x13a430a84310102 0x474457867306e2))) (q (q (w 0x6c04880990c62 0x200471c4081802e 0x23e436682c30c0e 0x20743fc88f111ea) (w 0x16dc479411d89d2 0x1fc412e88ee84d3 0x15242a2827104d2 0x19cc40186150d86)) (q (w 0x297c56e8227023a 0x204c40e88b106e2 0x26404084e90ede 0x6e048801b002e) (w 0xd242f58e811085 0x1c043fa880f1cb6 0x148c404836b06da 0x8ac11083988103)))) (q (q (q (w 0x162c21889c50102 0x18fc139893c8123 0xca419683bb1bbe 0x2bc1df40998b76) (w 0x6c44f40af8c0a 0x31417489e68037 0x14ca08ec5650e12 0x1b0c29c834b1422)) (q (w 0x48e0a486730246 0xdb41ef81250925 0x1e8437c89d902de 0xcb42998e4b092a) (w 0x14e422781050652 0x15fc1918a67081e 0x524453802d1146 0x1ec427487c70ede))) (q (q (w 0x6c00b86310a4e 0x2ed444e88af1162 0x5c00d846a824b 0x6ac50b4125824a) (w 0x6ac4d4422187fe 0x1b9a12ec48305c6 0x27041ec4269941e 0x3d8c1f68f5e84e3)) (q (w 0x178a14dc593177a 0x55c1db42a58822 0x22820abc1a70c32 0x125445288a9139a) (w 0x2f540ab859317ba 0x1cb40cc80fb0f76 0x8a20abc5650a4e 0xf8403d87c9159e)))))) (q (q (q (q (q (w 0x228c45288a71142 0x1ec427487c702ae 0x149c39681990022 0x55e00b801b0aca) (w 0xfb465980e707b1 0x34614d80d104c2 0x256a073c0710945 0xef2152c619054a)) (q (w 0xc8c3738ae1080e 0x11ec1528a8d088a 0x228c452810308f2 0x1bc008815701a2) (w 0x1f1c39680fb0332 0x18c427485270aca 0x225a068c01b002e 0x145445340a18142))) (q (q (w 0x34400d81579156 0x22c40928017115e 0x18645f285e281a3 0x1a346798f5e857f) (w 0x30ca161cd210016 0x22845b6807b159e 0x17740df407b8646 0x22a44f38369061a)) (q (w 0xca4196807b1c0e 0xc8c2078539089e 0x40c07388410afe 0x1ec43e3802d1146) (w 0x1cb40cc801100de 0x1dbc44e88af0a4e 0x344092856509d2 0x22bc0ab80170036)))) (q (q (q (w 0x5e45880170036 0x42203dc2bd0645 0x1fb419780c50086 0x22741b88add0e12) (w 0x2ed42b281990022 0x13a4293876f0e5a 0x10e457801709ca 0x1c243f681031abd)) (q (w 0x2b741968bb50aca 0x200c44e83710596 0x10c45184e90ede 0x5c35e801b115e) (w 0x14e41c083c08087 0x41429a86f102c6 0x285c20e80490186 0x20743b785190442))) (q (q (w 0xe72068c14909d2 0x1e473486f11a8e 0x39e274876f1006 0x125471c840902dd) (w 0x14e40d585330af2 0x564191857f14ce 0x1ec439687c70292 0xb445184e90a4e)) (q (w 0x6c00b8043113a 0xca40628d5e8087 0x22bc38487ed0aca 0x297c21882270086) (w 0x6c00b889d06e2 0x4845d98474802f 0x350200dc4390c32 0x52442b40439226))))) (q (q (q (q (w 0x5c44f410981ca 0x14fc6498794802f 0x49639c8cae8243 0xe3c24a89d91145) (w 0x5a0abc5591eaa 0x3a8c3d24017804a 0x3da20b1c8e110a6 0x3cc6118d070642)) (q (w 0xda407b86b91c9a 0x186c4e28745064a 0x9fc5538b1f055a 0x5c2e781a712b6) (w 0x81460e80ec81e7 0x9fc58f8ee90c36 0x308c52f885a81db 0x20c435c8ea30202))) (q (q (w 0x271444b832511ae 0xab4168861b1146 0x256c5538b1f01da 0x3cc293872d0b9e) (w 0xa7c17040ed802e 0x3ce13f8aa70c46 0x5c076859713f2 0x3ba41688cd68443)) (q (w 0x3dc238429f954e 0xa7c11042bd90fe 0x3b600b80ed0b2e 0x26145f38c3d1629) (w 0x2daa110c6cf0b22 0x3cc11b81291696 0x270c13f8aa71e0a 0x35e2079c5cf1a0a)))) (q (q (q (w 0x6943b8887f01ee 0x1acc19283190eda 0xaf207bc68b1072 0x7e407b83a91716) (w 0x2a9c1568c2f153e 0x2c9c1eb8b1f0c0a 0x3de2e780f30442 0x4a634583390d65)) (q (w 0x4a41028b51076d 0x69c13f816301ee 0x3b400b80f30b9e 0x69c2538aa681db) (w 0x15fc50780ed002e 0x3de000843c81db 0x1ada0b1c1590d29 0x160c4338add0b72))) (q (q (w 0x30745bd41a586e2 0xdf45bd416782ce 0x16540e181e083f3 0x88607688a104ee) (w 0x22c429c861915fd 0x5c45287c51816 0x135a110c03b0442 0x215407d85270f76)) (q (w 0x5744ed88a31142 0x227445285270f76 0x14fc0b042778442 0x22a445088b10842) (w 0x164c00081bd113a 0x14e40fc88b08003 0x164c00087c51816 0x5c1108277114a))))))) (q (q (q (q (q (q (w 0x14e4298400181da 0x5865ad853481db 0x6f62a286791a55 0xf620fcce5d134d) (w 0x2f2419a8c1d17ae 0x9d473642218b2a 0x2baa13aca211e62 0x2f5a13bc4ab0a02)) (q (w 0xf45b1427f8a0a 0x236c4d38c130b16 0x98c13a8505183a 0x297215ec897116a) (w 0x165c14f42cd883a 0x37aa14fc5cf12b6 0x134358833915b2 0x173c006899b1d9a))) (q (q (w 0x2bc6f542db876e 0xdc41928671015f 0x22c47668afd009a 0xb6c1db804d801a) (w 0xb6e44e8017034e 0xb8635c888f1c15 0xda40c0897b07b1 0x307417083250862)) (q (w 0x344a0c0c2d11396 0x98c2828c1d134e 0x13f20c0c1810986 0x107452e83db001a) (w 0x52407d81f90a6a 0x17c59b857b055a 0x23620fcc5270f3e 0x60444b81f9057a)))) (q (q (q (w 0x6062ca85231012 0xf840488a650b41 0x229c00688a912e2 0x24629188170d42) (w 0x18c422b82d11cda 0x116446c41f98d7a 0x37e40828252857b 0x22a44b8857b05b2)) (q (w 0x7e444b827505a6 0x604451889d057a 0x23dc51986310d7a 0x69c00082db0b2a) (w 0xbfc1634181802e 0x92c1118c1b0dee 0x21044b88a6114be 0x3445888a90072))) (q (q (w 0x148c40b8631114e 0x16541ec8bc90512 0x3ddc0148aa483f3 0x298427e80670bb6) (w 0x3ec420800d10da 0x2cdc2bd82ad029a 0x12fc0fc889700be 0x9fc13b83d9113a)) (q (w 0x116445340299142 0x28cc0c080291146 0x400b82db11ee 0x12545b140298076) (w 0x130c450406794d2 0x5c0d383b7023e 0x21b4192848a8303 0x7e62ac8555043a))))) (q (q (q (q (w 0x254a0c0c1810075 0x7e456989b7097a 0x22c20fcc02d113a 0x228c28c81f906f2) (w 0x164c274876f005a 0x228c1f08a17095e 0x7e645388a1005a 0x22845da8b370305)) (q (w 0x173c5db884084a7 0x9fe4508a0f090a 0x13e427e84ab1361 0x84e1098204857b) (w 0x52443685570a69 0x225c1698b371192 0x12e40058435075a 0x69c5f182bd09f2))) (q (q (w 0x149c396800d1142 0x135406c42c781f6 0x7cc6018a9b0f06 0x210466f8a011c56) (w 0x5c424285391162 0x36ac2bf83230c62 0x16640d382c70076 0x204c006889d04a6)) (q (w 0x228427487c7159e 0x15ec0c140d9915e 0x15fa06cc8a101b2 0x266206cc0d904fe) (w 0x2cdc36586051a6e 0x28cc0c1801f0c8e 0x414454803b0a4a 0x2274450859900b2)))) (q (q (q (w 0x94c06c802d1146 0xb445188a10342 0x42206cc25301b2 0x117445241099236) (w 0x7cc038884082e3 0xc9420681411e02 0x138c33886a70d4a 0xf640b784b301d6)) (q (w 0x2c21683db07de 0x1bc4f2847908f6 0x2832075c051001a 0x1cfc0c1894d1e5e) (w 0x3ac0cc81590dea 0xc8c4548539089e 0x1a40b8857f00f6 0x69c07d81050206))) (q (q (w 0x204c3e384630b32 0x1ec4396889d09d2 0x228c29089a50a4e 0x22bc06c800d179a) (w 0x284c1ed819a81d7 0x2f3445180eb0283 0x220a075c0d9001a 0x1bc37088b10d22)) (q (w 0x1ad40e6886d1192 0x69c034833f02e2 0x1cb444e84630b32 0xcf406c8bcd0a4e) (w 0x228c0a0800d01d6 0x1a606c800d179a 0x12c42be840707b1 0x14cc3c6842d092a)))))) (q (q (q (q (q (w 0x118c0a48d370a6a 0x20ac56888b081d7 0xf64299886d01b6 0x10b41f784bd19b2) (w 0x279423c847b0016 0x14e4075819900de 0x13a43e385990646 0x14429387b10e5a)) (q (w 0x156c1f7888a81b7 0x11e423d83a10dae 0xc8c3e285391162 0x1f1c03480d90392) (w 0x2294473806f09d2 0x1a406c80db113a 0x36e4518105113a 0x225c6698d590015))) (q (q (w 0x12ec3db8147083a 0x2294454806f092a 0xb402d8daf1576 0x166407d80db07f2) (w 0x36e44e806901b2 0x228c2b282fb1769 0xeb414382f481d7 0x36c075802d114a)) (q (w 0x50644e806901b2 0x15a0a3c689161d 0x1f140f788b10742 0x210202bc8a50392) (w 0x22ac00584911c82 0xc8c29c8aa719b2 0x14ca0c1c051032e 0x24840a484b10aa6)))) (q (q (q (w 0x1f4c49c812b01ca 0x10b453640e58306 0x22c41e8817f0d0e 0x2a9c191882b0a72) (w 0x21b455b87250f8e 0x36c44e81a701ca 0x504034801f00a2 0x14e4058401f81b2)) (q (w 0x1f14605845f1162 0x504034801f114a 0x10e4084807a803f 0x17446f1843680d3) (w 0x36e65b8be681b3 0x39608d8b191b9d 0x24b2084cbaf1195 0xaac3268bf50d3a))) (q (q (w 0x50621c822f191a 0x2cc62c818f11c9 0x164406c40b38066 0xb945e483d881b3) (w 0x9400f41838b22 0x1b2c38988b0803f 0x63e4b888a91156 0x11da0cbc5591861)) (q (w 0x1554037806d0826 0x21b40bf88c9134e 0x181420e8841032e 0x22ac5fd85ef0576) (w 0x1cb412788a712e2 0x28cc29089a50a4e 0x69c00f818f0a4a 0x3d419b406d80a2))))) (q (q (q (q (w 0x232407d8dab00de 0x7cc436817f156e 0x181420e8841032e 0x22ac5fd85ef0576) (w 0x1cb412788a712e2 0x28cc29089a50a4e 0x69c00f818f0a4a 0x1b6454806d00a2)) (q (w 0x2324302819710d9 0x69c45382d317f6 0x149c396806d049e 0x1b600f88a9031e) (w 0xba41c486fd0ed5 0x25b403f8079018a 0x61442a8b011726 0x22945da810b17f6))) (q (q (w 0x69c1dc88a70392 0x942908707049e 0x1af4012806d003e 0x1b6454801f031e) (w 0x12f40058c731a71 0x3d6028853718fe 0x159404980b31b55 0x7c407a814912ea)) (q (w 0xf7404e4093834e 0xe6c20e82ad0126 0x22c43038e230bda 0x28cc03681390076) (w 0xaec42088a70a4a 0x225c454824f1156 0x7c2c98521134a 0x26dc25e82f88127)))) (q (q (q (w 0x326428a88af15a6 0x229c45580930d7a 0x7c2c9889700da 0x65c6ee85348127) (w 0x94049409d8ab2 0x244426c8b928127 0x22940d3810b10aa 0x225c03688a9176a)) (q (w 0x3b2036c0250126 0x107432e86cd092a 0x4b4551834f069a 0x24e0a488a712e2) (w 0x248a036c3ad00d9 0x19ac45082d30802 0x225c0d38149176a 0x31d460086fe8167))) (q (q (w 0x9c4263845b0f0e 0x22943e480891146 0x1fc03c8ca50cd6 0x15940cc88a100de) (w 0x1e7c3dd80b3166e 0x13a429387c70e5a 0x7c44b85e70b2a 0x3d418040b39156)) (q (w 0x12bc2bd40ed8872 0x13a43e380ed1142 0x5240a68bb510da 0x3d6037847881db) (w 0x149c21c872d0332 0x9c202cc0591142 0x22c465283a10ab6 0x239c3e288a100de)))))))) (q (q (q (q (q (w 0x229444b8b370392 0x22c4058846a8273 0x72460587c50a72 0x2cc0768059114a) (w 0x7c03683ad112e 0x1b405980ed0aca 0x1b601283ad112e 0x28345a38cbd1509)) (q (w 0x5b421340b1912e 0x34dc4368797013a 0x5340ae8159176a 0x113427487c70292) (w 0x28cc12788a717f6 0x14a059c01f0a4a 0x2c410580b31c52 0x210c3028817134a))) (q (q (w 0x25c45fd85230a42 0x7c4538897049e 0x1514185857e80a7 0xdd438f83050d8a) (w 0xac408281631c96 0x2a1413e846d141a 0x207445388971082 0x2c629089a509d2)) (q (w 0x7ec1bb82f10e3d 0x8243a887590592 0x9f45068e4b0dfa 0x229c1dc81ab020a) (w 0xb4451815502b2 0x2744588521134a 0x21b400f85251466 0x2ed41278149029a)))) (q (q (q (w 0x22c405880a701d6 0x228c2928a33013a 0x5345da886d005a 0x93c00f86310292) (w 0x66204ec053112e 0x1cb40628303099a 0x149c4888b930aca 0xeb444b8053013a)) (q (w 0x228a029c06d1152 0xb342fc409d94ce 0x48c69b86050032 0xebc45140a7971a) (w 0x15ec05388af0442 0x5245da866b1142 0x22c4274881d0f8e 0x149c3cf859504ea))) (q (q (w 0x225c45385231012 0x229455e8478814f 0x2284037866b0163 0x1eec0538b370332) (w 0x9d429388b10e5a 0x1ea053c8970b2a 0x27427484af0f8e 0x29c0a48bb5005a)) (q (w 0x14c00f806d075a 0x29c0168138813b 0x14c00f806d075a 0xb7c43440b3813a) (w 0x53c02b88410f06 0x15943968dab00b2 0x29c04e80b30a4e 0x69c02983ad112e))))) (w 0x2274012806d003e 0x3f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65894058092349045755609119),(1,220453289410566),(6,1777779),(7,53174921293809348404454691480333893642),(9,517972787932028935),(10,58830448975883),(11,136352328269855),(13,1139543212648259791),(14,544999332760715296),(15,12953534495),(16,1058472920454586482),(18,33),(19,118208171581585),(20,62266764097610463937036319),(21,4169319980766203215903),(22,14698602610),(23,132505044115601),(27,963857191877173307),(28,138550947881016),(29,1966286),(30,7342858740377850935391221648416815),(31,1080969467712102432),(32,140207136345683326276755943755684906229778),(33,7933054828629254676630),(37,1058473471284658290),(38,5111783787106088881948229747826720),(39,27649605664),(40,14698537099),(45,1058472920454709362),(46,9335174030109896728768),(47,2914878324013321682975),(49,119311374590104),(50,616566985867926131068355354738),(51,7505108120034717828282571027275874),(52,71032472508556702566834198),(53,8120827936),(57,4888632705347529655972022144327722),(58,9150643533478849101855),(61,1585396276149215264),(62,1751943688910684175),(64,492749472769627473792103522737424108576808),(65,9150666050928168673327),(68,470969905621178990970224987483604441554959),(70,10552186154348875866138),(72,4036773841056080181289094187642977732065189920),(73,4237645265776174848451021378101482752611672091),(74,376862),(76,7464233779847732975262144062267449),(80,118211392626734),(81,623997044324473768516387455091),(82,284754017687187867269845041178),(84,19109498344203116817389008955421835270),(86,4169256920474808737806),(87,41377110001501482094820368448185892896),(88,12766128797534760443930),(91,5866771763054372855950),(92,66496823753066854348906636),(94,75264524646608067821510808),(96,4612194975767178207264),(103,9187564034978299248792),(104,36390151940854473623787996005227814939),(105,986407080079646867),(106,335),(107,1017933926738583666),(108,8892389116447519260786),(109,9150643533480527052914),(110,68725584298016),(111,116010960453811),(112,409845160357314579),(113,307043284812056750960048078876),(114,8338860649461973041266),(115,2535600801592744571832816499810310),(119,9335174024612539990130),(120,9335174030107010637969),(121,76473745654668519332249714),(122,13893189647),(123,76473745551076932749303922),(124,116560246309013),(132,8043140736545294901262),(133,981886983951613966),(134,8486470661086244921458),(138,1035947774888009815),(141,14161666199),(142,284758550015187177772763308058),(143,1121528813869981841),(144,512550097742839631575158874134),(146,195169555800136),(147,309521281802300121991927529504),(148,1121523862712033394),(149,1288047087694561294),(150,4612203994514123972650),(151,50180425807610790075323052444025741354),(152,3210102781589172961294),(153,1445717610041507888),(154,1585388572453232672),(155,1657386792527601681),(157,9335174030111171895410),(158,122414291183444772564230166),(160,623997044324491785664011559027),(161,65289410679054060817121415),(163,1121513417552896114),(168,136905372827849),(169,136354006147224),(171,846827459509671787422628503631),(176,76171182131347190535766170),(178,4612095881731566403616),(179,9335174026811630346354),(181,972895730905170071),(183,188022327492678),(184,8043744249686386130976),(186,76473450479741743960539250),(187,134152364900451),(188,9150148073742794539040),(192,8523323609142649946143),(193,72846451641947975134429298),(195,37783138130469271665631246),(196,2072609),(198,1693419988130259017),(199,76171182126845787716345903),(200,9335174025161289031864),(201,309519165923766780676683456544),(202,1585399019894177824),(204,1288047087694594062),(206,119852606152729),(209,4243210554148806836256),(210,53174170686215824254681170998230212640),(212,113255066943502),(214,1558296054712582170),(215,76473561097148644206379196),(216,1558296054712647754),(217,7139717689373892605146036376436761),(218,1531950),(219,1053962174002225353),(220,96718677547955175890878481),(221,1139531115805270173),(222,309520375144828891471957991473),(223,9335137989766126305394),(225,9335137998015014060238),(226,517967839459205205),(227,19647221500728248306376718),(228,14631010335),(229,7969961829223145652376),(231,4612194960923368349713),(232,62476170260689030679217748791607566383),(233,62476170260689030679271800784839778361),(234,11806208973589243469849),(235,63228026216470),(236,34156139256653304165687328),(237,188022327394326),(238,14630756384),(239,5301805073),(240,16913219616),(241,1035947225468428422),(244,1121523315238363340),(245,7637668203529170501777),(250,1121528813870309583),(252,5050889509923626730680842033823775),(254,222104838832168),(255,8782565628357388804037725246537760),(262,139104396075057),(264,9187537021624724111406),(265,1040430481513177223),(267,15053047625036465766440),(268,126456253759655),(269,8892389116448593272946),(270,76473745564587181741637746),(273,1612345298024603689),(274,8892389116448727556210),(276,846778493143672122828983975942),(280,50183103494211076549645554146947227692),(284,968390482211733654),(285,34348109859143988143104071414349613662797266640953),(286,86442144147048117584379915),(287,9335174030109829619916),(288,1121520566727778418),(289,75264672234066509316030578),(293,13356005718149585920045),(298,9298240006267967594703),(300,4243233054552072863763),(302,34155364493404955264409627),(304,1085496716705767610),(305,1139547611097399374),(306,1058470171138973835),(308,1585399024055164960),(309,130868618266211813188427790),(310,60486364449180741304786930597185806368),(311,76473745609623726764548210),(314,9335137998015013798062),(315,75264118759691102709203144),(317,1058466873409659014),(320,8671010155020405497970),(321,71032915284523648158122098),(322,188022327492630),(323,8671010164368804790386),(329,11142342363015744405542),(333,5132063720829772909830683879923826),(334,8707921662516351344815),(335,9335174030110902853747),(336,9335110967620418527346),(337,11879440430),(338,9335169526511544615111),(340,626472924366164547869290889416),(341,9187564045424532250829),(346,15200662114418351669265),(350,8523382169133892862102),(351,76473708761182573487120594),(352,101709188038688),(353,344406966280489292627176340900462405435506),(357,1134942844185083936),(359,616566986015761324875837718642),(361,113260301246479),(362,9335174030110165229682),(363,62129386946608),(366,1121520566324584562),(370,8671010166568230797426),(373,307043890308155370335036063782),(377,1504245711217672206),(379,1017931725836279922),(381,986336149297684502),(382,56826413414912540334506099),(390,626470505776502375540935073851),(393,1121530463406276722),(394,139102986346675),(398,981828151623802905),(399,106690101873919229694304270),(401,23623073824),(405,292759817054060569),(408,1842007985212497967),(409,297122838540062315287765139462),(413,968391032034115718),(418,9150580474289180573846),(430,1139547610694828146),(444,37783138125977768008663072),(451,37478951172067865624117276),(453,37480722140570882396266543),(454,76171477279255116050219122),(457,13651644583309428277298),(460,517972787999858726),(461,34156139364758386114945066),(463,11807033183448947097632),(467,16107814944),(479,1441187618913452064),(481,1441187618644951072),(482,11806479192865622065184),(484,111225787599529898595065903),(485,626472924366146531821647741042),(486,284758249333407423136013074464),(488,129207382008015),(499,72842392862798616356937760),(500,11843296142911737389103),(506,8671010161618616205426),(511,463918595677175822),(514,63779392602162),(519,1139477230540750880),(523,9335137998014610997405),(524,136355549880457),(529,1121514519010951282),(536,35738154893344),(539,8671014676762310541426),(541,9335174016915689930866),(545,579422134970316159343226077299),(547,930967483828582196073015377944),(548,11807051150018298118176),(557,7583899680),(559,14631010336),(560,9150620956651605073952),(566,17594266599438),(567,37782916774058281973399612),(568,414366903872913440),(569,9335038901779036323954),(574,8670956121173276352647),(579,927828394320977935),(583,594281948101817450320989405216),(590,9335137998011993661554),(598,118211795902578),(602,62264291909631671267803168),(603,986406525491798130),(605,118211661160562),(606,120410684416114),(612,11806461178467112427545),(613,9335137998015349358749),(616,1053963823470993606),(621,309519466605551063654891601952),(622,6693457639999320171120349900070922),(624,14020088512500852293692),(628,413),(630,12618090908207934595091),(650,4575337528514627559456),(654,50033617788953),(656,432),(657,420),(658,416),(659,428),(660,424),(673,563013732679770189),(685,1139527816330846322),(690,17594266632214),(693,12322888959833657434129),(694,9335169526511544615112),(697,508966134742253585),(701,355810211233259542),(703,655392),(704,68723839205405),(706,517972787932479526),(712,129208120270962),(714,15436898419),(715,15705333875),(722,1612416773058781222),(741,7464223873909382567510261274902572),(742,297139463225581012236298698758),(750,132504641413265),(751,292766414593589277),(753,1117025214578606280),(762,9335174030111171772494),(766,8670987641972487217325),(778,6174548000),(790,6174670880),(797,1657386792527921200),(800,1058466323049865370),(816,134705409581170),(818,124808731189362),(820,134155586650226),(821,8670987648569691291822),(822,9335070435223637811314),(823,9335174018562608398450),(835,139104933027954),(844,9335169523759611019379),(846,76171514199764863649734771),(851,206716307144760),(854,1053955569750859818),(856,9187523502581048737944),(864,12323478996806590398478),(865,1711436585663037500),(868,193522435842080),(869,128655343083563),(877,563016481593065532),(879,932353986195079307),(880,8388870173),(881,309517350985362219609727647761),(884,1441187618913386528),(886,11806425149670160719904),(887,508956791510655001),(891,1121524412400894064),(894,222652312666118),(896,224853617901608),(898,1049400838805782545),(899,3547451),(903,3318031),(907,3186967),(910,11806564761258609205280),(911,481918149437308975),(914,3383583),(918,3514655),(920,563012083009585200),(922,4612194960923368480800),(925,1139547609419415666),(926,3186983),(929,3186987),(930,35738154827808),(932,19647258394225192691040270),(934,3481903),(935,34155991687194967395319822),(938,3186995),(956,3547457),(958,28110587807869520008265734),(969,181972664418344),(972,1139547610761625714),(973,517972787932512298),(974,3481935),(975,3514703),(983,3449175),(984,3514711),(988,8389361696),(989,3514715),(990,26391433527334),(994,8389353504),(999,34156139315207796238442528),(1000,1058466323049701515),(1007,3481959),(1012,3383659),(1013,31131758528153741401669642),(1017,35738087718941),(1021,13892771975),(1022,129206509461594),(1023,76171477306278366437564558),(1025,11806479223652350337056),(1027,3416435),(1028,3449203),(1032,11806208973589243494429),(1035,3449191),(1039,508942496047685664),(1040,292764765259038737),(1046,3039553),(1047,8121024568),(1049,4612231017210392838176),(1051,121510666248348),(1055,1080969473349263407),(1057,58830449360938),(1061,9150620967646654177296),(1066,409860003831472150),(1071,193521630044177),(1072,105558955311126),(1073,616562451916671906465533198450),(1075,563013732679901244),(1085,1040451924875927757),(1087,138553096110173),(1091,1504311682318065678),(1092,47455983803686217311174796),(1100,716158662482206859),(1110,109412029908202684592807978),(1125,360305564456271886),(1130,409871548636438542),(1134,76472712258655138790621324),(1135,113808983547975),(1137,1139547608681250930),(1147,3408064),(1149,1139543212647940268),(1151,12765664862997775466522),(1155,113813010899089),(1156,28723126303),(1157,3449209),(1161,119311441690777),(1162,3383599),(1171,307042983687456023622700843014),(1177,9335174029561348718773),(1178,105565599809583),(1180,3547423),(1184,11806425149669892284448),(1185,8670956116774760177821),(1190,11142315338119512449038),(1192,842271545871089778),(1197,139104396075240),(1198,1139547609016713330),(1202,87421443301462),(1204,3514721),(1207,136352327991353),(1208,128658296430691),(1209,8154442783509445722226),(1211,102814874558598),(1217,1139543211641249949),(1218,1085496717980836020),(1219,87421711769734),(1221,127008023109834),(1222,986406530055225478),(1223,1139531116141191322),(1226,120407194820742),(1229,9335174030110903435433),(1232,1121528813870022824),(1234,3547439),(1235,139103053766856),(1239,213310893555784),(1242,113812742332561),(1243,1139547610090455154),(1249,1139547610493419634),(1252,121510397894811),(1255,9335174015815440072885),(1257,157785757630486),(1259,1053963273782313099),(1264,3481969),(1268,1035948325181448397),(1269,118211392684167),(1270,1693489814769115192),(1271,626472622171535567917967384691),(1272,9335151499467107565724),(1274,15201202550771682639897),(1282,1540350927046369350),(1283,32340684347767820887670790),(1285,16175169585),(1287,16107814993),(1290,8670960626972531286130),(1293,129207784136843),(1294,581898014790542441863391010931),(1296,1139543212648317098),(1297,1139544862318485724),(1298,1139531116342493384),(1300,990912328639144083),(1301,3481963),(1302,139104060407989),(1303,9335169523761758765171),(1305,3416427),(1307,87421443301514),(1309,1116998273120764071),(1310,132506990731465),(1311,131955220938833),(1313,1139547609218121885),(1317,65289410557456870878118033),(1318,968390482010407111),(1323,139104396075177),(1326,12322780866295170981919),(1327,562985691509030944),(1330,136903694032953),(1333,3506368),(1334,9335151511563212128460),(1336,1062978718434410635),(1338,309519769796236659144075239438),(1340,124259646742642),(1341,1017933926604423282),(1343,1139547609419292786),(1345,79167991570447),(1347,8892393559564879331360),(1350,1139547061341700301),(1353,9335038907277064642675),(1354,986402131606552718),(1358,6107168797),(1361,13356005721448725102666),(1363,136905372786864),(1365,16174096433),(1367,1540294300586926150),(1369,9187460451637516640371),(1370,124259109585010),(1373,1040449725517127830),(1375,13892804747),(1376,113812943544455),(1379,1139539913509396685),(1380,1139539913509298381),(1381,1040455772025503878),(1383,1585333594590093344),(1384,1139531116543623282),(1385,1139547610090717298),(1386,8670987639222433071242),(1387,1085496717980688557),(1389,9335169526510470668403),(1390,11806479192865622130720),(1395,13893189767),(1400,13208413754460270772294),(1402,1121523315976634537),(1404,8560329705974532849870),(1405,1040455772629491847),(1406,1121530463808970968),(1407,1139547610761887858),(1409,9187446934790850691186),(1410,1058472370632253645),(1417,616566985867709920896671506464),(1424,616566985867709920896671514656),(1425,8634116677871190270156),(1426,1053962173465329862),(1429,1842040971433844776),(1431,1058473471284396146),(1433,118211594018951),(1435,355810211233259546),(1438,11806997106822568337440),(1440,1139547609687761010),(1444,9187537018878160076914),(1445,1085495068377948360),(1451,65287861012938631364616327),(1452,1139544860908806301),(1453,9298240006267967611082),(1454,9298240006267967471818),(1455,1139547605325471858),(1458,198463056855046),(1465,9335174018015335997554),(1469,1139547609688113266),(1470,76473745650166570851860680),(1471,120960976511003),(1472,9335174027361318961352),(1473,995415378779332754),(1475,136903694680181),(1478,1837662170402906144),(1479,414366903872913437),(1480,8707921672960638042284),(1481,481918149437284378),(1482,7969808679346279465096),(1489,113812943659143),(1497,132506990485703),(1498,119859249930267),(1500,76171477279255118197964914),(1502,1139534964968824946),(1504,1139534962686836850),(1506,116009685147786),(1508,1085496717980950733),(1510,127008090284239),(1511,1630361895557636173),(1515,9298280541962477576307),(1516,11879637135),(1519,127008761258150),(1520,1121528812595151024),(1521,1040450275608019079),(1528,118207768879242),(1530,1058466323519627468),(1531,9298240006267967209642),(1532,1044962122310992040),(1533,517973337956999210),(1535,1135039612953878729),(1536,409868250168680467),(1537,579422437386274564424498511987),(1540,139100906021032),(1541,753696),(1542,121510733349021),(1545,1139544862318362829),(1546,75264524660127114651353202),(1547,1058466323184050376),(1550,136903762043084),(1551,1121523315976560841),(1552,1139531664151781490),(1553,136903761952921),(1554,76171514199764863985320051),(1555,113809051148334),(1556,508942495779250208),(1557,5903674260600472608903),(1563,1612416773058781282),(1567,71032730763038616022532234),(1569,292759816450072593),(1570,235851083300886),(1572,4612095881731566338080),(1573,8338914712448710787186),(1581,1121511768487010418),(1583,1058466322848080019),(1584,76171477238713925323776114),(1585,76473745654661923538010226),(1587,1035947225669820618),(1590,9335110971468507898056),(1591,9335174029561080512725),(1593,113809252556943),(1595,921139219441970303187357958226),(1599,986399382491603098),(1604,129207784562827),(1606,127007486197961),(1608,777460801270952862130324717608),(1614,129206509101195),(1616,1139539913509134509),(1617,986399381619105906),(1618,129206509478030),(1619,1135039612953886923),(1621,129206509478086),(1622,9298280541963685626060),(1623,213311497658440),(1624,1017933926738837618),(1629,127007485845639),(1631,2140056527769685803014),(1632,9335174016365196017848),(1633,1139543211641364653),(1634,1121515066619011186),(1640,13892698183),(1641,1040445326933483655),(1642,990912328840241299),(1644,990912325082046578),(1645,1044962121035858055),(1650,1121523315305160857),(1653,626472622134709627167352127603),(1654,11806208973589042167833),(1657,113812943519879),(1660,136347831410803),(1661,1017933926738862194),(1663,986407080079450226),(1664,1099002568590942322),(1666,1139547610493157490),(1668,986406526230118514),(1669,1139534963089514610),(1670,1139547609687883890),(1671,9335174000970690699378),(1672,205060126621702),(1675,8338910223695174844530),(1676,1139547610694869106),(1678,990912327095312498),(1682,120410953375858),(1689,14020088505352482938909),(1693,120410617364555),(1694,1747432393037717551),(1695,1139528917520367730),(1697,1824007878944710662),(1698,626472622171607639805522198643),(1699,1819489987075645487),(1701,8043748803866770071667),(1705,1302574),(1706,113809185431598),(1709,981904030141407378),(1715,120960977551507),(1717,1581086),(1719,9335174026808475754610),(1720,69823546729544850863652978),(1723,9335174016363585175666),(1725,4243233067197262110767),(1726,108203325485551235583762470),(1728,13893156879),(1729,76473081472792229632860314),(1731,8671005662968670707912),(1732,118211392708743),(1735,132506990272685),(1743,1810464),(1749,117658348617751),(1751,127008023109774),(1753,128107534688406),(1757,1080899648723738656),(1758,1049465171377447046),(1760,14629994525),(1769,102816350888050),(1770,7969961829221736317074),(1774,1630433370859986986),(1778,1085466478122467473),(1780,1378133375638200343),(1782,1139547610761617589),(1786,990912328639144093),(1787,9187460452737296728210),(1788,13355929156955920621615),(1790,1139539912234213546),(1793,1121524415823773900),(1795,129207314800782),(1799,136905372336297),(1803,6125438744705404038538038238920710),(1817,222659493994568),(1818,747805852612901954708832616486),(1819,747746613255447441372409577512),(1824,127007485730951),(1827,129207314800775),(1829,1751932692720738310),(1830,1121530463808970936),(1831,1085496716705767594),(1832,1085496717511073962),(1836,12765628834200420605963),(1837,921139219441970303187357696050),(1841,891425031574052344718489354278),(1844,1823983689688825871),(1846,139104396075184),(1854,139104597016669),(1857,132506654941360),(1858,113812742193227),(1865,113813010628679),(1867,75264524660127115389788336),(1871,102816485367922),(1875,136905372278929),(1884,25390246441301327309316143),(1888,299609599688991978583224606749),(1891,28110882955774701039091752),(1894,1121528813870317752),(1898,4612104892779514535976),(1899,16912179232),(1902,9187564034979037544632),(1908,132506654679185),(1915,1121530463137374361),(1919,1824007880823758854),(1935,105563720712225),(1944,76473450479738993033724076),(1967,9335169526511208923336),(1980,120960977592459),(1987,1067482319538479302),(1989,1121528813870399662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb4489816b0085 0x147c1ab404387b2 0x148438382e91af6 0x1fac77f825880a7) (w 0x1824212805303fa 0x28cc4b88bfb0bde 0x229c10582090a4a 0x7e00f8d6a80a7)) (q (w 0xf843eb858f1085 0xc8c1bc8e3308ca 0x149c4b48acf0afe 0x1662a68d3280af) (w 0x1b64db80df15a5 0xc8c29c83d110fd 0x210a04ec52712d2 0x202432e84951a76))) (q (q (w 0x85444b40a78a46 0x37e15388968167 0x862075c5fd112d 0x241c44b40ed8512) (w 0x4e61448c148247 0x2b520a6c28917f1 0xa24565414f8512 0x5661448b9082ab)) (q (w 0x225a0b1c2891e61 0xa246a2416b853a 0x5fe144866a82db 0x9d20cbc2891439) (w 0xa247c5419b8512 0x6ae13288968343 0x1b7a017c02f112d 0xa2461f41cd8512)))) (q (q (q (w 0x7c623e889683df 0xa1a0f9cafb112d 0xa2416741fb8512 0x47e08f8896842b) (w 0x10da10ccd8f112d 0xa2414142218512 0x36614480d8845f 0x225a127ccd3112d)) (q (w 0x8c6de404d809a 0x175466040238176 0x94e152847a8177 0x33146bb4259812e) (w 0x37c30142659ade 0xf6455984391c0e 0x16545648c1d18de 0x59c29c832284e3))) (q (q (w 0xf620b3c4e90f8e 0x9d65598c1d18de 0xda41928d0f13e1 0x9f6343881f1852) (w 0xda4192821d1a19 0x1e6213fc81f1852 0x207c13f83690c3e 0x996611826484ff)) (q (w 0x17d20f5c14903d5 0x33a141c4631592 0x108c60e8b030086 0x5ac3234043803e) (w 0x361a067c61b085e 0x16541418bf517ae 0x86630e821882d7 0x12ac0058c5f09f1))))) (q (q (q (q (w 0x11ba0f8c05103e2 0x180c2fd841d0c0a 0x1d944b486c88507 0xa8c1ea8be0850f) (w 0xa261308e071b0e 0x51e61181471db9 0x51c1a082190409 0x4820a3cc23198a)) (q (w 0xf620c3c18700de 0x86660e8bd704ee 0x2f2430c81511701 0x27c0cb41518386) (w 0x80417c838c832f 0x2ee42e884bd029a 0x354c2c882e50306 0x1d600f80751102))) (q (q (w 0x106459782330299 0x2e5451d414d8b22 0x2ec35c4145828a 0x2be457a40bb9846) (w 0xae431d41838bae 0x8066cf8a2c8387 0x8ce34e8c250a5d 0x227a13bc53f1625)) (q (w 0x90c5a4429d803e 0x3ac1ec42438626 0x39402d82dd10c6 0x8440f981ab0016) (w 0x16e2c88c1f04aa 0x2416e81ef07b1 0xf5c31781588013 0x345c17c84c10406)))) (q (q (q (w 0x307c02d800907ea 0x262c88d1904aa 0x13d2072c3d50551 0x3ae60e80e5149a) (w 0x3ac1e9842d1449 0x5666138cf281d7 0x172a0f7ca9316f9 0x2df20f9c60706fe)) (q (w 0x24ca151c9a7131e 0xa964db806d0622 0x18144b4813515fd 0x4d637681d90eee) (w 0x1e6429c86050f9d 0x4d609a83691a1a 0xf0c3bb896910bd 0xa9e622852683b3))) (q (q (w 0x265400584bd0a65 0x192401189b48553 0xb9c0bb4023812e 0xda4302871f1bf2) (w 0x8720bbc6d50da2 0xc4418a88e3139e 0x8764db806d061e 0xac61e98b4b1825)) (q (w 0x148449c80710479 0x8f64f48cac80e3 0x336a10bcb2b042d 0x2f6423c40b38166) (w 0xaee2e78aa7194e 0x2ffc6068cd90015 0x2ce2e780b300a2 0xb1e00f80171101)))))) (q (q (q (q (q (w 0x22c4452853f0181 0x7c44f889d1156 0xb366a982c68593 0x181409b81231081) (w 0x48e45584390bf2 0x66413880891145 0x2ed416488a50aca 0x1cb43dd87f90246)) (q (w 0x2274440890909d2 0xb34231801f113e 0x2266a985e70b2a 0x392c5e781c5135d) (w 0x11b40cc8195020a 0x3aa091c06f1aaa 0x28602880a1131a 0x16840c886330581))) (q (q (w 0x148c40b83db1b7a 0x11e420e85e908f6 0x56409185251466 0x228c54983d9080e) (w 0x7c44f8c6f0142 0x22a400688ab113a 0x149c4b4872d12e2 0x2242928a33114e)) (q (w 0x344463b40a1859a 0x127c081853b1cb2 0x215429188091816 0x2acc03384f881d7) (w 0x215407d80eb1146 0x28408588a50026 0x3444e86a10d7a 0x149c3dd89711152)))) (q (q (q (w 0xb342918809114e 0x472009c8810112 0xe41b880930446 0x220400988b10592) (w 0x22a4455801f113e 0x229c274881d12e2 0x148c4048817113a 0x354c04485251466)) (q (w 0x72413280368027 0x59c5828e07114a 0x8742c98881113a 0xf2a01bc2cd0026) (w 0x2fd408440678236 0x12440ec83250e76 0x37c4208dfd058a 0x164c01b806f1aaa))) (q (q (w 0x227c1668013043a 0x2204455889d003e 0xdc70382c8806f 0x4c16686a1091e) (w 0x4e00f80371162 0x4c6aa81cf1081 0x22ac44080371162 0x354c00f889f113a)) (q (w 0x1de42ac84488027 0xb140e387d310da 0x1bc6aa8841032a 0x93c13d85391c0e) (w 0x7ba01bc8ab0872 0x6f44334089934e 0xdc452f80c1034a 0x13a43b780891162))))) (q (q (q (q (w 0xdc2cb88a9183e 0x5c40068bcd1156 0x22740068881179a 0xb34231801f113e) (w 0xde6a980130b32 0x39202dcd1900b5 0x2d7c005408987ae 0x22423d83fd1b06)) (q (w 0x3bdc031408980a2 0x29b443683a3040a 0x15046868b7b1682 0x2244528c0b0a72) (w 0x3412031c6871b5e 0xb140ec83250e0a 0x227c0318d551082 0xdc02d88ab003e))) (q (q (w 0x22c2031c2cd0026 0x7c3508063091e 0xb34009803700b6 0x5aa009c025012a) (w 0xcec27c4037819e 0x229409080fb1a96 0xa0a02dc00d03e2 0x127c29f80a5048a)) (q (w 0x228c01b88a5176a 0x2274458837100b6 0xf642ca81ab113e 0x118c2fa800d17ae) (w 0x4c00f8017019e 0x29d43fe8602806f 0x165401b806f01be 0x33c2fa88b106e2)))) (q (q (q (w 0x4c440801708c6 0xde00f889f113a 0x22940a38dab030d 0x227c01b80430512) (w 0x33c2fa88b1113a 0x7c440801708c6 0x90a01bcd530026 0x1342c88211183e)) (q (w 0x118c0fa82ab0bea 0x227400f889f0026 0x5c04a4037806e 0xde00f803700b7) (w 0x182c21382e90f25 0x92c5fd85ef06a2 0xd3c5c3865880c7 0xc94113815d00c6))) (q (q (w 0x28cc1e283710dc6 0x22c401c87071012 0x148c29280710ede 0x25c427482630a42) (w 0x22a444e889f001a 0xe600f8017114e 0x2ed453d802d0479 0x87445886e30292)) (q (w 0x5c01788410072 0x7c44f801308c6 0xdc2c988a9113a 0x98c026402f812a) (w 0x4c231805b001a 0xbc44e801f113e 0x5c08f80f30073 0xbc009801f1102))))))) (q (q (q (q (q (q (w 0x1534059886c809b 0x22c413b8b13114a 0x227444f8013009a 0x5c01c802f006e) (w 0x946a9801f1102 0x13a43fc80988027 0x1cd4017cdbb1852 0x9445588af114e)) (q (w 0x4c00f889f113a 0x1e6c23040378bce 0x1c3c15a8087008a 0xdb44d281fd129a) (w 0x1484105820906d6 0x1cd415c87bd09d2 0x22bc45388a91b76 0x227401288ab0d96))) (q (q (w 0x7c00b8463113e 0x208201bc0370026 0x79c0f2884112de 0x7c44f89870382) (w 0x1f1412988b08073 0x11670388a5006e 0x2e4c38e81eb10b1 0xe4436836f0992)) (q (w 0x22bc44e801f113e 0xe600984e90ede 0xf6c42c81db12c9 0x13a4457847b13ea) (w 0xe407d85270f62 0xb1c01b80451152 0x1faa01cc01f113e 0x2fc14a8297049a)))) (q (q (q (w 0x2c15b836b06da 0x25c04d88410e3a 0x1dbc4d2803900de 0x227c16384e90a42) (w 0x4c453889d003e 0xb2c15680228073 0x11612c802703ce 0x21040dc856d1161)) (q (w 0x964022809c809b 0x2e8c274876f009a 0x2b9c6ee85e2808b 0x2e8c02286cb1152) (w 0x227429280391466 0xdc009801f113e 0x9b201bc025058e 0x1a8c0e182d708a2))) (q (q (w 0x1f643fa858d0cb2 0x202471b87010692 0xcb43b787f9134a 0x1484291836b06da) (w 0xae440f8c2909d2 0x1161b888328073 0x30a44d2836b025d 0x13615c8521103e)) (q (w 0x227400f8039113d 0xcb42278ec68073 0x1ac605824706d6 0x13440f8c2908b6) (w 0x166401c822f114a 0x227400f889f0bce 0xdc45588af0026 0x22c429c80448073))))) (q (q (q (q (w 0x4c0cb801b04f6 0xb1c44e801f113e 0x20b438e4045915e 0x19c477483690cae) (w 0x288c20b84cb0b12 0x22c429c886d0336 0x1f141e6849f0a82 0x2f344518045114a)) (q (w 0x16640098463001a 0xdc00f889f0bce 0x8bc0cd81e0808b 0xdc00980450b22) (w 0x377451740398072 0x1440058cd51ace 0x32ec1f388a51162 0x22ac29c8a330346))) (q (q (w 0x13460585251146 0x1664231800d179a 0xb1c44e801f113e 0x11600988af006e) (w 0x74a02dc0510551 0x22c40bb840f0ce2 0x16c45287c50a76 0x204c519844f1976)) (q (w 0x13a4292857f0a72 0x227c2cc804d1816 0x22bc163889d003e 0x22a401b80450026) (w 0x9401c80130d96 0x260fd8008806f 0x24d201cc5970341 0x9f2022c013003e)))) (q (q (q (w 0x4c13f82a10846 0x17c4633405b806e 0x32fc4068e5a80c7 0x1c603f80791cd2) (w 0x2dea043c30703e5 0x17d2044cd5b1706 0x4e2049c4630556 0x329c23c40958436)) (q (w 0x329c07a8748812f 0x26e2e78aa7055a 0x10204ec37109b5 0x107447f834d02be) (w 0x9d44518c9d029e 0x2b243dd836b06da 0xae416485270e8a 0x227c45588a7114a))) (q (q (w 0x11444e8037003e 0x1062ca801302fe 0x14c20e81bb1149 0x177c3de884310da) (w 0x63c36588a90572 0x7c44f88ab12e2 0x22740208013008a 0x14e02d88aa8083)) (q (w 0x22ac02dc7351161 0xa7402980a1913a 0x27aa029c0410026 0xa94458409f813e) (w 0x227c44e88ab0e6a 0x10401b8013003e 0x380a020c0530b26 0x21b46fe86b91486)))))) (q (q (q (q (q (w 0x1fcc122832506d2 0x2840268c29103e 0x227401b8599001a 0x7c44f88ab0572) (w 0xdc00980090026 0x1b2c02640098082 0x7c44f889d1156 0x4c00480410b32)) (q (w 0x118c13085f48013 0x1644364041806e 0x191c011860503ce 0x207415682b71082) (w 0x2292011c4e914be 0x22c404a82770282 0x16540bf81dc809b 0x98402140538026))) (q (q (w 0x22c4026802300a6 0xdc02280130082 0x10644e801f113e 0xc341df860507d1) (w 0x39345a5832515fe 0x16242c980730b9e 0x98c0068687043a 0x7c44f803708c6)) (q (w 0x4c45486cb113a 0x22c402881dc8087 0x3406981dc809b 0xabc1438c9080a7) (w 0x22940b28c49044e 0x1340058053005a 0x1364588371013e 0xdc4026809b0045)))) (q (q (q (w 0x10436580431162 0x4c00f889f113a 0x9401b8009008a 0x227c01488808013) (w 0x7e2009c009003e 0x220400b80010302 0x4c004801f113e 0xb5a009cd530003)) (q (w 0x3415c8c2914ca 0x4c507806b115e 0x22ac00f889f0012 0x283c03588ae802f) (w 0x4d402d40238012 0x5c004889d1142 0x22ac0118013053a 0x38cc6a34013804a))) (q (q (w 0x297c401837109c2 0x2b7415781b2802f 0x94000402394be 0xe2a014cd530003) (w 0x20443f980378652 0x107445281bb10da 0x37e42f788ad089a 0x5b44b888a90d96)) (q (w 0x28ac56780171162 0x14a43b787c7103a 0x228445388af09d2 0x4c00f889f113a) (w 0x401480090b2a 0x1ba417481d08083 0x1b5c33883690cb2 0x162451e89a70da2))))) (q (q (q (q (w 0x1664318819b0c32 0x148c40488130082 0x25a456780171162 0x13a440e876f14d6) (w 0x227c01480091142 0x4c457889d003e 0x11608882bc8087 0x8ec2638eb90dd1)) (q (w 0x14e41948ee91806 0x15fc191840f089e 0x2b6c40980410b32 0x25a456780171162) (w 0x13a440e876f14d6 0x227c01480091142 0x4c457889d003e 0x75442c40438086))) (q (q (w 0x9c022886d12de 0x5c4588adb0086 0x25a43b7881d159e 0x22bc0068a6b09d2) (w 0x7c44f889d1142 0x10400080130012 0x121403540438052 0x2284022c8af1082)) (q (w 0x41a021c0430012 0x27d438b88ff0186 0x75c65783e308ca 0x228c2bf8323155e) (w 0x1ec400f889f0026 0x1f1c56785270f76 0x22bc00488a109d2 0xda426586c0809b)))) (q (q (q (w 0x210438e8077090a 0x5c458804d004e 0x20743ce886d159e 0x14a454e876f0f8e) (w 0x228445788a509d2 0x2400f889f113a 0x4c0208001034e 0x5e01280430052)) (q (w 0x13f403b8485110d 0x228c01381111082 0x2e2020c0091142 0x4fc52580ab181a) (w 0x2c51b80e9016e 0x2f5c606404383ca 0x184444819f11ba 0x4c021808b1132))) (q (q (w 0x261c0f2800d002e 0x54404840438002 0x10c45287c51162 0x18c4020856b1082) (w 0x227400f889f004a 0x1654000800d0026 0x14a4515879d114e 0xa400488a1002e)) (q (w 0x11341c587448087 0x1b2c6fc80810bde 0x22c40cd89711152 0x21641958ced0046) (w 0x1dbc3e38a2b0086 0x18c42ca84e90a52 0x7c44f80250d42 0x22840098017113a)))))))) (q (q (q (q (q (q (q (w 0x2682021c0290012 0x3b3457e831b19ca 0x2f4026c013001a 0x7c02185cf1d9a) (w 0x10e0068013002e 0x2d5c615818b0169 0x43c0f2808f0066 0x35402040338002)) (q (w 0x186436b4041801a 0x14e42b58ecd0462 0xc1c1b4836d1162 0x18b44d2879d064a) (w 0x14a4410874514be 0xadc24280410a42 0x227c01280331082 0x5c000889d003e))) (q (q (w 0x24450800d0026 0x6a2019c0430052 0x21041ed8077090a 0x228c013811709fa) (w 0x10600488a1001a 0x4540b181690885 0x22c414f80f10b2a 0x1dbc3e380231082)) (q (w 0x1394274832b03be 0x1c01988590082 0x22744508043000a 0x94004801f113e) (w 0xa400b80010026 0x22a401e8656800b 0x1764458819b12e2 0x1ad435c86e10ce2)))) (q (q (q (w 0x16540098a9d114a 0x20242948a2b001a 0xdbc21883250a46 0x5c44e800510da) (w 0x7c44f8029004a 0x8dc05788b08047 0x19c402686b11336 0xdbc7668afd064a)) (q (w 0x227c44e800d10da 0x5c00985cf003e 0x160128023000a 0x5a40ab87b114d5) (w 0x400488a1003e 0x1f41794017800a 0x5bc65784a10a36 0x9c45183e10646))) (q (q (w 0x1e743d88acf008a 0x13a429485270f8e 0x22bc00488a1114a 0x22c41f084b48047) (w 0xb400b88a3004f 0x1400080230a32 0x5e01480091142 0x1fcc2188ec11815)) (q (w 0x8e2bf848106de 0x22bc01480091142 0x7c44f801710da 0x11200bc8a7113a) (w 0x30844c182051dd2 0x2445080130ab2 0x15a019c017000a 0x1d445888a90d96))))) (q (q (q (q (w 0x22bc00488a10026 0xf601688a30a32 0xf4019802310d9 0x227c00b80051aa6) (w 0x24450889d003e 0x163a011c001115e 0x210c5678c0b024a 0x1b2c535842112d2)) (q (w 0x140ba8d531152 0x7c00980170b32 0x445780091142 0x229476b8023114a) (w 0x229a00bc0250046 0x9410a813b004e 0x228c28c80091142 0x1400b8d53005a))) (q (q (w 0x5da011c0130002 0x28ac45886870ab2 0x1b2c0128529013a 0x46a980231152) (w 0x7c44f8005002e 0x1bdc4ad4027913a 0x22c430c82011ade 0x4c01286310f8a)) (q (w 0x4e4528017000a 0x26dc3cc831100d9 0x210c45886050b12 0x1400b87c50d5a) (w 0x22844548421004a 0xa400986cb0012 0x1fca004c027114a 0x1b2c1b7852103fe)))) (q (q (q (w 0x1400080231aa6 0x9444e801f113e 0x3702000c00910da 0x244368001004a) (w 0x160448ad28003 0x2004c3470001 0x5e44f80138756 0x229a00fc1b50001)) (q (w 0x8e45588b1025a 0x2013ce9f0001 0x96c00040298722 0xf612f80008067) (w 0x2020c9510001 0x5ec000404382fa 0x1360b98000808b 0x2029c35f0001))) (q (q (w 0xe5c000405786ce 0x16e004825680b3 0x2030c00905dd 0xd84000406d8766) (w 0x1d61b1800080e7 0x203bc3650001 0xd6c000407d86b2 0x22e6e980008103)) (q (w 0x2047c3950001 0x19b400040919946 0x27651480008137 0x37a204fcc4b0001) (w 0x37b400040a18012 0x2ae6fa8000814b 0x38d2057c7d10001 0x316c00040b38012)))))) (q (q (q (q (q (w 0x2de6858000816b 0xe1a05ccd1d0001 0x302400040bd8012 0x33e4bb80008183) (w 0x2069c9430001 0x2b5c00040d59942 0x39617b800081bf 0x32fa074cb590001)) (q (w 0x330c00040eb8012 0x38e00480e281e3 0x2079c26f0001 0x24068400185fa) (w 0x26004807081a3 0x1c606280c70725 0x349406b8c610015 0x14c2958d0c818b))) (q (q (w 0x1a7c53c89d680a7 0x33ec6808d25018a 0x22c467c8656818b 0x8c45440c792e2) (w 0x25c61b847a8047 0x2b4a07ac58b01af 0x22aa029c9b700a6 0x442b2410793da)) (q (w 0x46293872d0332 0x10e02280430015 0x22c4436854d1065 0x20c44f4109915e) (w 0x229a085c01f0107 0x227c017c8af005e 0x4c2f386bd021f 0x94088c8ab003e)))) (q (q (q (w 0xfe1b4803e822b 0xfc34c827919d5 0x4c00f81150312 0x165412a810a807f) (w 0x39a42a184dc8217 0x7f403c86730f2e 0xa5445788a50e02 0xbc15c837f06f6)) (q (w 0x14a43a6889f1b76 0x220404184631156 0x81410f810b004a 0x4c00f85e70066) (w 0xfc1228023048a 0xce11681c2805f 0xfe133860503fa 0x2fc37e8ceb0d32))) (q (q (w 0x2b4000807f00f2 0x36ec6148369060e 0x22ac27487f9113e 0x4c00f81111102) (w 0x2fda041c025005e 0x281a01fc5fb007e 0x8c45886070066 0x2fc734803f1152)) (q (w 0xc1c135800100fe 0x36ec61482b906d2 0x148444087f9113e 0x4c00f859509d2) (w 0x944558083005e 0x405f8e16805f 0x22019c2450522 0x70c1cd859d09da))))) (q (q (q (q (w 0xa4c15c84e90ff2 0x4f201fc5290e9a 0x9cc0fe87eb0206 0x14a43a68293007e) (w 0x1e440f8c29060e 0xcc15c852104d6 0x229410288a3043e 0x2b2470380d504ea)) (q (w 0x1bc03f88a71142 0x1a842ca805f04d6 0x1cb429086bd005e 0x23dc4038a6b0f62) (w 0xda4294874d0026 0xae440f8c29060e 0xce440801f002e 0x229412280c9014d))) (q (q (w 0x1c407080010aca 0x25c44548009017e 0x1af401786a104d6 0x4c47b88070a42) (w 0x207c614830706d2 0xcc00f80170572 0x6c2000c8ab1102 0x1234244841d0152)) (q (w 0x22945ae80dd0a7e 0x1e41698255194a 0x227c056806f00fe 0x29ac3dd85951162) (w 0x237c16940099102 0x2a8c148858500de 0x25c401188a9015a 0x28cc45388b1113e)))) (q (q (q (w 0x22ac004888111ee 0x94009801f0002 0x165406f88fa8003 0xdc1df40098002) (w 0x113434c83690e8a 0x1af45fd88430c0a 0x9aa017c4e90ede 0x168a019c2910516)) (q (w 0x25c429080331556 0xde45385290fbe 0x17c1358d811141 0xcc2d383db006e) (w 0x25c445788a9005e 0x14a43ef8521114e 0x227c440802f803e 0x2600080130012))) (q (q (w 0x227c01bc20d00bd 0x7c4c288810bea 0x82c2268926807f 0x1d3414c8bfb1086) (w 0xf945b240838a52 0x20c14585851cc6 0x30c00a82b3055e 0x2cdc2bd808500be)) (q (w 0x344b888a904c6 0x1a8435e8631114e 0x227c44085290fbe 0x7c0098009007e) (w 0x2282004c0010b2a 0x1244528a5d0c82 0x82c3f5859f1a86 0xa64023805a807f))))))) (q (q (q (q (q (q (w 0x196424a803f008f 0x1d0c3aa8061080a 0x30c1578d471a7a 0x179c236819904d6) (w 0x1e7c3968521113e 0x2024294874d0a4e 0x1074600403f8a46 0x39c70388a508f2)) (q (w 0xfc037807f05a6 0x33e4274876f1006 0x2204458889f115e 0x2400f8013114e) (w 0x1b0c229877c80c3 0x33407583030db6 0x82c00c85848107 0x11b40cc80150106))) (q (q (w 0x196440e85270e5a 0x204c0c685231012 0x1ffc169408389d2 0x33e4454808300de) (w 0x31c4588971115e 0x148c40488a71102 0x24000801f00c2 0x310c753884080c3)) (q (w 0x37c1028013113e 0xefc00b40859102 0x19e432c80a10606 0x13a43b782670fd6) (w 0xc3ab85231012 0x9ac44f40038416 0x8147078013055a 0x102c11585cc814f)))) (q (q (q (w 0x16141cc82970032 0x2a400180a68153 0x11b40cc8071002a 0x148445886a10c62) (w 0x14a43a685270e5a 0x25c445385231012 0x3d416940039152 0x22a400180a780de)) (q (w 0x220429487df010a 0x7c0048061114e 0x601280010b2a 0x18ea001c20317ed) (w 0x1a4c30286bb0b72 0x1af404c88af014a 0x30043f54009864a 0xdfc122841d0526))) (q (q (w 0x24458800316ba 0xb4c7038ca5114a 0x2b44a0806f00f2 0x4c44f82b9103e) (w 0x229c440800d1156 0x417f85950bce 0x1d3427487f90ede 0x210a001c01f0a52)) (q (w 0x2bc414883db1d0a 0x1bc29487df1afa 0x1074749858480c3 0x22c40118aa30066) (w 0xb4c03088af1266 0x207c056836900de 0x25c44548013113e 0xc45388811156))))) (q (q (q (q (w 0x7c29485211456 0x1d3414a40038002 0x16946c040858a52 0x1d1c05940bf8c92) (w 0x6b46008d430fd6 0x229423c853f083a 0x1e4169837f1c0e 0x9ac3a2806f00fe)) (q (w 0x179c17f8013113e 0x149c3dd85211102 0x22c400f85290e9a 0x2f841ea80d28167) (w 0x8641ff88a28193 0x21b45e480c91142 0x350c0a58049114a 0x165400f820b0fd6))) (q (q (w 0x6640618047114e 0x149c39685e708da 0x11e00f85290e9a 0x11c169828f017d) (w 0x351c69e82af0e86 0x2cc1568013113e 0x2204001800105fe 0x7c45385290fbe)) (q (w 0x1f1470388a4808f 0x4c01f806f05a6 0x33e400f888105fe 0x229c00080471162) (w 0xb4c5d9847a807f 0xab414a856d00de 0x18647368245014a 0x14a43a6803f1442)))) (q (q (q (w 0xc0008595003e 0x92403887ea807f 0x21414b846d04a2 0x148c40485290e9a) (w 0x14a43ef80a6808f 0xabc3f540499152 0x1a8400980a9113e 0x20a042c63105fe)) (q (w 0x21445780c719f2 0x6640238071002a 0xbfc458804908da 0x14a43a685270e5a) (w 0x220445385231012 0x1612024c8a912e2 0x10741ed85ef0066 0xb4c44f847908f6))) (q (q (w 0xbfc023801300de 0x229c2948a2b0a42 0xce45489711102 0x1bf43f580190b4d) (w 0x11b40cc8071002a 0x14a43ef85270e5a 0x169a00ac5231012 0x54147828d05d6)) (q (w 0x4c44f82af1a8e 0x22a402486bd0066 0x1f7c453888112e2 0x7c001803f0a52) (w 0xb4a000c00105fe 0xe00f806f1c0e 0x2c2000c0250001 0x1eec0cc806f1c0e)))))) (q (q (q (q (q (w 0x2cdc53588a10e5a 0x52400f88811162 0x288200ac0130002 0x2a00cc59500ee) (w 0x2b2413a804513d6 0xcca019c5951436 0x87c45181030202 0x2445782050066)) (q (w 0x30a440f83070132 0x1e4009889f0572 0x1fe40cc80d500de 0x159400888a10e5a) (w 0x165459b852709d2 0x220435e85e70292 0x22ac00f88a7001a 0x2600080150032))) (q (q (w 0x28418380611cb5 0x13a43b78941103e 0x10a008c5231012 0xa422289ef07e2) (w 0x2afc546847b08f2 0x44455805d005e 0x229c0068971113e 0x1bc59b88a11152)) (q (w 0x1c4734880d0eb2 0x66429188090aca 0x148449c80010292 0x1af44408009003e) (w 0x3a4c2d340118026 0x8c5518291083a 0x28cc29188171156 0x22a445389710a4a)))) (q (q (q (w 0x4406b88b100de 0x2cdc0cc88a100de 0x205c4b88881114e 0x52429085231272) (w 0x600f80010012 0xc8c01486971cf9 0x189c312820507b2 0xab47418ee90c8e)) (q (w 0x310c13589691082 0x4c44f8a6b0a42 0x2600f88810002 0x22ac00f80ad002d) (w 0x2644080090023 0x3de424a809d0015 0xc8c502816f0a72 0x1bc720847b07b6))) (q (q (w 0x13a43e388811506 0x2f3445185270f62 0x34000800905a6 0xf45384009803e) (w 0x665038298802b 0x12e430d80150015 0x3427c8be3057a 0x28c74b8232802b)) (q (w 0x200c56781d08047 0x5401188af19f2 0x25a43bc8813055a 0x1484274805f01f6) (w 0x342cc857b0a4e 0x18c400f88a11162 0x310c4204015802e 0x4400a81e08047))))) (q (q (q (q (w 0x17c40183308023 0x2e3400b85210ef2 0x149c4b48881115e 0x22c445085970342) (w 0x7c1698011074e 0x4600488810002 0x4c44f80030159 0x22c40ee801f1102)) (q (w 0x3b5419140038012 0x70c24680870b8e 0xae41e48941103e 0x14843bc852712d2) (w 0x5c30384e90ff2 0x22a445888ab0b32 0x2400f88ab0006 0x111c00e40038002))) (q (q (w 0xe041c283831216 0x42408087cb0a9a 0x34c034807b10da 0x50464688af19f2) (w 0x2f3445188b10872 0x14fc1e64015801a 0x22c42cc8015114a 0x345e688a308c6)) (q (w 0xe40bc400d8bce 0x440018631001a 0x166400488811162 0x21a000c01f0002) (w 0x13a4614881f0ff2 0x2601489328007 0x34f439e820f0031 0x16c14c400d8566)))) (q (q (q (w 0x5603f80e68023 0x34f43f587430021 0x464d2826b055e 0x31fa000c0250001) (w 0x200bc04d191a 0xe040c9400180da 0x30a445540198a9a 0x17cc4e48056803b)) (q (w 0xd0c3698027016a 0x1cec53f8b7b0182 0xb2013c35d0d0e 0x175460b402f8002) (w 0xce0c182211692 0x228400f802b1155 0xc72015c89f1102 0x22840008859005a))) (q (q (w 0x1dc72840399102 0xf66928d090472 0x7a01ccf1f0071 0x36ac45088810af6) (w 0xe60368f1f0072 0xf2c2778cab1bed 0x7c0fd811b0976 0x72a01fc0010542)) (q (w 0xfc4ae807d0876 0xfb47c3403f8002 0x37f42b083d90da2 0x1a9c33889f10102) (w 0x469f82a1115e 0x1b5c03789728087 0x9142f985f7052a 0x7c021805900ae))))))))) (q (q (q (q (q (q (q (w 0x22ba022c0010542 0x433486710d4e 0x36240468880808f 0x10c0228149019e) (w 0x10e01f801f008e 0x1b541a287fb0231 0x404586610cca 0x4dc42581c2808b)) (q (w 0x17ec02086051b12 0x1f403980451912 0x1dbc48a87250086 0x27840fd87731216) (w 0xae401f839f0eea 0x227c00f80011156 0xfe01c803f12de 0xc9409889411121))) (q (q (w 0x1de423d8d0500de 0x14443d981e3082a 0x2242678285000e 0x36ac451801f092a) (w 0x18c3cc40078002 0x2fd4003895d00fa 0x34641ae8027160a 0xfc44f80390002)) (q (w 0x2f7c1098154800f 0x2ad406a8c6d07de 0x400f85911782 0x1dcc4858106804f) (w 0xff4140403f967a 0x322406a8041040a 0x42c88027016e 0x1c4b7803e804f)))) (q (q (q (w 0xe4013801f113e 0x1e640408e4e800f 0xfe0008619047e 0x256c15f811b1b65) (w 0x9c01f86190bc6 0x217428e88c6807f 0x2a1c4574043910a 0x25bc45180430c32)) (q (w 0x1c00d803f0126 0x3cc47140078072 0x2a00dc00103d2 0x73423d80b9096e) (w 0x25a41918539164a 0x54c44f89410eee 0x2f341fc801f1156 0x6c000803912de))) (q (q (w 0x21b200dc0070072 0xfe29c854101d2 0x11c41b481af1a19 0x227c15c88a5007e) (w 0x340408d83cb0a0a 0x7c01c868715a6 0x6c2c98bbd1156 0x227a00dc001000e)) (q (w 0x6c4b7801f1852 0xb4591401b9156 0x40fa800702a6 0xfe01c801b179a) (w 0x2b4c5b984ef09a1 0x10e000805d05aa 0x32c41618b330081 0x10c14d80511a4a))))) (q (q (q (q (w 0x6c01f859301ca 0x1e00380390002 0xf64239807515a1 0x67442c401b8002) (w 0xbec440403f9102 0xfc0038dab1146 0x1e78f80071146 0x2294458831f0d91)) (q (w 0x1bc0f4887b003e 0x227c15c88811b5e 0x1c01c801f1156 0x1162c88254807f) (w 0x2a8c29c87e9009d 0x27c005858919b2 0x210400b841d1c82 0x181c2c0857310da))) (q (q (w 0x22ac45488b10572 0x7c000804500a2 0x5e01c8007113e 0x216445586ef1149) (w 0xfc00b88a31102 0xf6c4e9812a802f 0xaec04b85b500de 0x2540fa88a30b9e)) (q (w 0x36ac4408001003e 0x1c01c801703ea 0x244723800a802f 0x401fc43900a2) (w 0x2a52024c039008f 0x10460e83fb096e 0x34940728cb11baa 0x302a02bc0510002)))) (q (q (q (w 0x70c0fe85bd1c66 0x207c3fc832706fe 0x181c274801d0656 0x22ac45388a91162) (w 0x7c024889f10b2 0x8f200ec017000e 0x11c2c9824100ae 0x1c01c8001003a)) (q (w 0x1c0f04017802e 0x102c10b4017802e 0x30a419588610862 0x216445788b1105e) (w 0x7c01788a31b56 0x227c00b896f000e 0x12b428b401d8b32 0x11b407d8abb036e))) (q (q (w 0x7ec5e683f91b02 0x3a023c001003e 0x1dbc38d893900f2 0x13a4290846d10b2) (w 0x7c00e80471b56 0x227c01c801712de 0x38400a400f9102 0x229445788b108da)) (q (w 0x227c003801f005e 0x56c008401d802e 0x10c449c837b0332 0x3fc07e80e70a42) (w 0x216445388af1162 0x179c00e802d114a 0x227c4b78007003e 0x460008017001e)))))) (q (q (q (q (q (w 0x442c980c503c1 0x400b800f000e 0x1fc06580e6801f 0x22c42368565054e) (w 0x3c4518dab115e 0x5c44f8007003e 0x4c03680251102 0x35c422a8b5a800f)) (q (w 0x1c2848a15044a 0x3e00085910482 0x3c10a80450065 0x164400f8d190482) (w 0x2bc020400f8002 0x16446928cb10042 0x1d455a40118002 0x974465401794f6))) (q (q (w 0x22ac16988a1141e 0x81411a804b07b6 0x2b1c05b801b17be 0x220400f802701aa) (w 0x4445180010b22 0x22ac15c85808037 0x6c44f886d1162 0x3641ec401d803e)) (q (w 0x164400b801f1792 0x1d3c45540218002 0x7b4243883f147e 0x81c5e285b9028a) (w 0xf641fb8bdf0096 0x58421f84330016 0x1145dc804d097a 0x840a6801b003a)))) (q (q (q (w 0x3c00880db002e 0x1c000801f0b22 0x3043108798801f 0x46628a7f1aee) (w 0xfc0154011800e 0x140c01e40178002 0x2bc0058cff0226 0x1c0008d25021a)) (q (w 0x7601b801e8037 0xf8400e84b51161 0x220444f88a1114e 0x1464000801b1146) (w 0x401f8017001e 0x3c68c81e0801f 0x2c1401d40178002 0x1c00885091846))) (q (q (w 0x4600781e1002e 0xb4c50788d501c5 0x3c00f88a1114a 0x9c35e889f1102) (w 0x5e00781e11156 0x5c00f85e7021d 0x22ac0f086bd0022 0x295c0604011801e)) (q (w 0x5e30c80010f32 0x6e000802702e9 0xca410282670179 0x2a1c52b8471065a) (w 0x127402c86d70a72 0x186435e800110da 0x15b441b86d6803b 0x6142a08b8f06d2))))) (q (q (q (q (w 0x229400d8619003a 0x227c4578a0b002e 0x4400b800f0c32 0x3e012800f03c2) (w 0x308c77b85550cdd 0x400480ef0d0e 0xac46114011800e 0x40778687002f)) (q (w 0x22c200dc5cf000e 0x4415c80038006 0x7c45486a11156 0xe0459040118b32) (w 0x1946f2401d8a9a 0x173c0948aa703da 0x21b401180070002 0x6c00ec8b1003a))) (q (q (w 0x4600f889f0022 0x4fc0188c7303ed 0x50c1f8803501da 0xa8c08d809f0a1a) (w 0x22c07c88a100a2 0x26dc5698053026a 0x7c43680191162 0x904454889f000e)) (q (w 0x22ac000800f0b26 0x1642ac8d0c8033 0x13c2df8ed48037 0x1cc43fc848d0386) (w 0x22c4303812709d2 0x22ac15c80190036 0x3c454889f0d42 0x6600088a7003e)))) (q (q (q (w 0x318c28685d91385 0x6e003800115a6 0x8f445080d1166d 0x90400c801b1162) (w 0x228c0088593114e 0x400f889f005a 0x19c07b4011801e 0x2b4c04580050a12)) (q (w 0x660038001136e 0xc942dc81331281 0x181461180bb1386 0x814047879911c6) (w 0x1c00486871dee 0x7c45582b90002 0x1a8445582b90006 0x7c00788a9113e))) (q (q (w 0x5c4e140038b32 0x7400380010d0e 0x7c44f80030b9e 0x229400c8ed68007) (w 0x1402180f68013 0x1c00089b70116 0x164c00481e1001e 0x220400780110006)) (q (w 0xb4c18f82688007 0x2a002c8ab0572 0x210429c8e410172 0x140288c431816) (w 0x22bc44f801f0002 0x12ec55d40058006 0x36bc02a8c7317e2 0x1e00380011316))))))) (q (q (q (q (w 0x1fc03c8cd10451 0x148c05687af00de 0x122442080071146 0x1ac5078491091a) (w 0x22bc4558005114a 0x1600f8003113e 0x3ba41028029037d 0x310c29c884101e2)) (q (w 0x227c00280011816 0x341354005803e 0x4140818803002a 0x148417d876f0e9a) (w 0xb445184e90a52 0x227c45488af1162 0xc0078001003e 0x1852003c0050b32))) (q (q (w 0x227c45888a50a7e 0x2dfa002c005000e 0x302c1ff8b370a72 0x229c00f82d31142) (w 0x401688a3000a 0x3d7c560800a800f 0x22ac29c80b90136 0x310c28a8c0b1082)) (q (w 0x22bc453800700a2 0x164c00086bd113e 0xc002800f003e 0x5bc1ef8e32800f) (w 0x2ac13584951a8e 0x14e44368803002a 0x1b843d8876f0206 0x13a417d85210f72)))) (q (q (w 0x22bc45888a70a4e 0x1c06288a3113e 0x3c00f85930002 0x812003c003000a) (w 0x30842ad8f5f0bba 0x164455853901e2 0x1f1c22f85150646 0x229c62184e91082)) (q (w 0x435e889f115e 0x1c0018005003e 0x94440800703c2 0x1300da) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h44 h55 h59 h61 h91 h95 h104 h112 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u48 := (R (R (R Z4041 u27 27) u91 91) u112 112)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z907 82),(R Z1794 u97 97),(R Z2751 u125 125)⟩,⟨⟨Z318,(R (R Z3964 u27 27) u91 91),Z318,Z318⟩,(R u82 Z1119 82),(R u48 Z2016 48),(R Z2989 u50 50)⟩,⟨Z519,(R u18 Z1290 18),Z2252,Z3328⟩,⟨Z666,Z1516,(R u48 (R Z2458 u44 44) 48),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),Z1866,Z2788⟩,⟨⟨Z345,(R (R Z4038 u27 27) u91 91),Z345,Z345⟩,Z1161,Z2077,Z3071⟩,⟨Z568,(R u82 Z1334 82),(R Z2297 u61 61),Z3452⟩,⟨Z720,Z1542,(R (R Z2615 u55 55) u59 59),Z3689⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3901 u27 27) u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),(R Z1900 u97 97),Z2898⟩,⟨⟨(R u1 Z411 1),Z4064,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,(R Z2112 u97 97),(R Z3198 u61 61)⟩,⟨Z614,Z1440,(R u48 Z2333 48),Z3505⟩,⟨(R Z772 u111 111),(R Z1630 u31 31),Z2655,Z3745⟩⟩,⟨⟨⟨Z275,Z3929,Z275,Z275⟩,(R Z1070 u81 81),(R Z1955 u104 104),Z2947⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,Z1229,(R u98 Z2163 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z638,(R u95 Z1484 95),(R Z2377 u112 112),Z3589⟩,⟨(R u48 Z796 48),Z1763,(R Z2696 u114 114),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,Z924,(R u34 Z1800 34),Z2757⟩,⟨⟨Z323,Z3970,Z323,Z323⟩,Z1129,(R u48 Z2025 48),Z2994⟩,⟨(R Z536 u27 27),(R u18 Z1303 18),Z2259,Z3341⟩,⟨Z701,Z1526,Z2488,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z982 18),(R Z1875 u33 33),Z2795⟩,⟨⟨Z377,(R (R Z4045 u27 27) u91 91),Z377,Z377⟩,(R u95 Z1172 95),(R Z2089 u33 33),(R (R Z3096 u44 44) u59 59)⟩,⟨Z594,Z1407,Z2307,Z3463⟩,⟨Z725,Z1548,Z2623,Z3703⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3908,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1027,(R u34 Z1906 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4073,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1208,(R u34 Z2122 34),Z3220⟩,⟨Z618,Z1452,(R u48 Z2343 48),Z3536⟩,⟨(R u48 Z781 48),(R u95 Z1640 95),(R Z2670 u50 50),Z3759⟩⟩,⟨⟨⟨Z293,Z3938,Z293,Z293⟩,(R u18 Z1077 18),Z1965,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,Z1242,(R (R Z2193 u44 44) u59 59),(R u63 Z3271 63)⟩,⟨Z648,Z1500,(R u63 (R u48 Z2385 48) 63),Z3602⟩,⟨Z806,(R Z1768 u33 33),(R (R Z2721 u55 55) u61 61),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,Z950,(R u98 Z1828 98),Z2768⟩,⟨⟨Z332,Z3977,Z332,Z332⟩,Z1141,(R u48 Z2031 48),Z3003⟩,⟨Z545,(R u82 Z1319 82),(R Z2271 u112 112),Z3395⟩,⟨Z706,Z1533,Z2525,Z3663⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,(R u82 Z998 82),Z1882,Z2859⟩,⟨⟨Z391,(R (R Z4049 u27 27) u91 91),Z391,Z391⟩,Z1185,Z2096,(R (R Z3118 u123 123) u128 128)⟩,⟨Z600,(R Z1415 u27 27),(R Z2324 u111 111),Z3488⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1594 95) 127),(R Z2643 u119 119),Z3722⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3916,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1039,(R u34 Z1917 34),Z2921⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1218,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z625,(R (R Z1469 u31 31) u61 61),Z2361,Z3545⟩,⟨(R u48 Z786 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2679,Z3763⟩⟩,⟨⟨⟨Z302,Z3946,Z302,Z302⟩,(R u18 Z1089 18),(R Z1984 u55 55),Z2965⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R (R Z1259 u17 17) u27 27),Z2200,Z3317⟩,⟨Z653,Z1504,(R u63 Z2394 63),Z3615⟩,⟨Z817,Z1779,Z2732,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z965 u81 81) u91 91),(R u98 Z1841 98),Z2781⟩,⟨⟨Z336,Z4019,Z336,Z336⟩,(R (R Z1155 u31 31) u55 55),Z2067,(R Z3013 u114 114)⟩,⟨(R Z559 u91 91),(R u82 Z1328 82),Z2276,Z3424⟩,⟨Z716,Z1538,Z2594,Z3680⟩⟩,⟨⟨⟨Z185,Z3895,Z185,Z185⟩,(R u82 Z1008 82),Z1892,(R Z2880 u55 55)⟩,⟨⟨(R Z403 u104 104),Z4059,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1191,Z2103,(R (R Z3122 u123 123) u128 128)⟩,⟨Z607,Z1436,Z2329,Z3495⟩,⟨(R u95 Z753 95),Z1606,Z2647,Z3738⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3923 u27 27) u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1053,(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4108,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨Z632,(R u95 Z1474 95),Z2365,Z3560⟩,⟨Z791,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2690,Z3774⟩⟩,⟨⟨⟨Z314,Z3956,Z314,Z314⟩,(R u82 Z1109 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2972⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1282 u81 81) u91 91),(R (R Z2219 u111 111) u123 123),Z3323⟩,⟨Z660,Z1510,(R u63 Z2401 63),Z3619⟩,⟨(R Z828 u112 112),Z1789,(R (R Z2747 u119 119) u125 125),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3832,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z910 82),(R Z1795 u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z319,Z3965,Z319,Z319⟩,(R u82 Z1120 82),(R u48 Z2019 48),(R Z2990 u50 50)⟩,⟨Z525,(R u18 Z1293 18),Z2253,Z3335⟩,⟨Z670,Z1519,(R u48 Z2459 48),Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z972 18),Z1867,Z2789⟩,⟨⟨Z346,(R (R Z4039 u27 27) u91 91),Z346,Z346⟩,(R u95 Z1163 95),Z2080,Z3086⟩,⟨(R Z588 u44 44),Z1337,(R Z2299 u61 61),Z3458⟩,⟨Z721,Z1545,(R (R Z2616 u55 55) u59 59),Z3690⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3902,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1021,(R Z1901 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4067,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1200,(R Z2114 u97 97),(R Z3199 u61 61)⟩,⟨Z615,(R Z1441 u91 91),Z2337,Z3517⟩,⟨Z777,(R Z1631 u31 31),Z2656,Z3746⟩⟩,⟨⟨⟨Z282,Z3930,Z282,Z282⟩,(R Z1072 u81 81),Z1958,Z2948⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1230,Z2166,(R u63 Z3268 63)⟩,⟨Z643,(R u95 Z1485 95),(R Z2378 u112 112),Z3591⟩,⟨(R u48 Z797 48),Z1764,(R Z2697 u114 114),Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3847,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z936,(R u34 Z1802 34),Z2761⟩,⟨⟨Z328,Z3971,Z328,Z328⟩,Z1130,(R u48 Z2026 48),Z2995⟩,⟨Z539,(R u18 Z1305 18),Z2265,Z3384⟩,⟨Z702,Z1529,Z2499,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),(R Z1877 u33 33),(R Z2802 u114 114)⟩,⟨⟨Z380,(R (R Z4046 u27 27) u91 91),Z380,Z380⟩,(R Z1178 u119 119),Z2091,Z3111⟩,⟨Z597,Z1411,Z2309,Z3464⟩,⟨Z735,(R u127 (R u95 Z1583 95) 127),Z2630,Z3716⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3912,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1032,(R u34 Z1910 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4074,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1212,(R u34 Z2125 34),Z3221⟩,⟨Z620,Z1453,(R u48 Z2344 48),Z3538⟩,⟨Z783,(R Z1658 u128 128),(R Z2671 u50 50),Z3760⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3940,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1081 18),(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z489,Z4132,Z489,Z489⟩,Z1245,(R (R Z2195 u44 44) u59 59),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z650,Z1501,(R u63 (R u48 Z2388 48) 63),Z3603⟩,⟨Z808,(R Z1769 u33 33),(R (R Z2722 u55 55) u61 61),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,Z953,(R u98 Z1829 98),(R Z2776 u50 50)⟩,⟨⟨Z333,Z3979,Z333,Z333⟩,(R (R Z1151 u31 31) u55 55),Z2034,Z3004⟩,⟨Z547,(R u82 Z1322 82),(R Z2272 u112 112),Z3397⟩,⟨Z707,Z1534,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3665⟩⟩,⟨⟨⟨Z172,Z3884,Z172,Z172⟩,(R u82 Z999 82),Z1886,Z2872⟩,⟨⟨Z400,Z4050,Z400,Z400⟩,Z1187,Z2097,(R (R Z3119 u123 123) u128 128)⟩,⟨Z601,(R Z1418 u27 27),(R (R Z2325 u111 111) u125 125),Z3489⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1595 95) 127),(R Z2644 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3917,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1043,(R u34 Z1922 34),Z2922⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),Z2362,Z3546⟩,⟨(R u48 Z787 48),(R u98 Z1735 98),Z2680,Z3764⟩⟩,⟨⟨⟨Z308,Z3949,Z308,Z308⟩,(R u18 Z1094 18),Z1997,Z2966⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,Z1268,Z2211,Z3318⟩,⟨Z654,Z1506,(R u63 Z2396 63),Z3616⟩,⟨Z820,Z1780,Z2733,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z967 u81 81) u91 91),(R Z1850 u104 104),Z2782⟩,⟨⟨Z341,Z4030,Z341,Z341⟩,(R u95 Z1157 95),Z2070,(R Z3015 u114 114)⟩,⟨(R Z562 u91 91),(R u82 Z1329 82),Z2281,Z3432⟩,⟨Z717,Z1539,Z2598,Z3683⟩⟩,⟨⟨⟨Z186,Z3896,Z186,Z186⟩,(R u82 Z1009 82),Z1893,(R Z2881 u55 55)⟩,⟨⟨(R Z404 u104 104),Z4060,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1192,Z2106,(R Z3123 u128 128)⟩,⟨Z611,Z1437,(R u48 Z2330 48),Z3496⟩,⟨Z755,Z1617,Z2652,Z3739⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3924,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1058,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1226,(R u98 Z2158 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z633,(R u95 Z1475 95),Z2374,Z3561⟩,⟨(R u48 Z792 48),Z1746,Z2691,Z3784⟩⟩,⟨⟨⟨Z315,Z3957,Z315,Z315⟩,(R u82 Z1113 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2977⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R (R Z1283 u81 81) u91 91),(R Z2220 u123 123),Z3324⟩,⟨Z663,Z1513,(R u63 Z2402 63),Z3620⟩,⟨(R u18 Z894 18),Z1790,(R (R Z2748 u119 119) u125 125),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1796 u97 97),Z2753⟩,⟨⟨Z320,Z3966,Z320,Z320⟩,(R u82 Z1121 82),(R u48 Z2020 48),(R Z2991 u50 50)⟩,⟨Z530,(R u18 Z1297 18),Z2257,Z3337⟩,⟨Z671,Z1520,(R u48 (R Z2460 u44 44) 48),Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),Z1872,Z2793⟩,⟨⟨Z347,(R (R Z4040 u27 27) u91 91),Z347,Z347⟩,(R u95 Z1166 95),(R Z2086 u33 33),(R (R Z3092 u44 44) u59 59)⟩,⟨(R Z590 u44 44),Z1394,(R Z2300 u61 61),Z3460⟩,⟨Z723,Z1546,(R (R Z2619 u55 55) u59 59),Z3692⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3903,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1202,(R Z2115 u97 97),(R Z3200 u61 61)⟩,⟨Z616,(R Z1442 u91 91),(R u48 Z2341 48),Z3521⟩,⟨Z778,(R u95 Z1634 95),Z2664,Z3756⟩⟩,⟨⟨⟨Z287,Z3935,Z287,Z287⟩,(R Z1074 u81 81),Z1959,Z2958⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,Z1231,Z2170,(R u63 Z3269 63)⟩,⟨Z645,(R u95 Z1487 95),(R Z2379 u112 112),Z3595⟩,⟨Z804,Z1765,(R Z2699 u114 114),Z3799⟩⟩⟩,⟨⟨⟨⟨Z88,Z3848,Z88,Z88⟩,(R (R Z938 u17 17) u27 27),(R u34 Z1811 34),Z2762⟩,⟨⟨Z330,Z3975,Z330,Z330⟩,Z1132,(R u48 Z2028 48),Z2997⟩,⟨Z542,(R u18 Z1306 18),Z2269,Z3385⟩,⟨Z704,Z1530,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),Z1880,(R Z2804 u114 114)⟩,⟨⟨Z382,(R (R Z4047 u27 27) u91 91),Z382,Z382⟩,Z1182,Z2093,Z3112⟩,⟨Z598,Z1412,Z2320,Z3465⟩,⟨Z746,(R u127 (R u95 Z1588 95) 127),(R (R Z2641 u119 119) u123 123),Z3718⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3913,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1037,(R u34 Z1911 34),Z2912⟩,⟨⟨(R u1 Z426 1),Z4075,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1215,(R u34 Z2134 34),Z3222⟩,⟨Z621,Z1455,(R u48 Z2345 48),Z3540⟩,⟨(R u48 Z784 48),(R u34 Z1719 34),(R Z2673 u50 50),Z3761⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z3944 u27 27) u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),(R Z1982 u55 55),(R Z2963 u125 125)⟩,⟨⟨Z491,Z4153,Z491,Z491⟩,Z1254,(R Z2196 u59 59),(R u63 Z3273 63)⟩,⟨Z651,Z1502,(R u63 (R u48 Z2390 48) 63),Z3613⟩,⟨Z814,Z1777,(R (R Z2724 u55 55) u61 61),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,(R u98 Z1839 98),(R Z2778 u50 50)⟩,⟨⟨Z334,Z3980,Z334,Z334⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3007⟩,⟨Z551,(R u82 Z1323 82),(R Z2274 u112 112),Z3399⟩,⟨Z714,Z1535,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3668⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,(R u82 Z1000 82),Z1887,Z2875⟩,⟨⟨(R Z401 u104 104),Z4053,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1189,Z2100,(R (R Z3120 u123 123) u128 128)⟩,⟨Z605,Z1432,(R (R Z2326 u111 111) u125 125),Z3491⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1599 95) 127),(R (R Z2645 u119 119) u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3918,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1046 u17 17),(R u98 Z1936 98),Z2932⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z630,(R (R Z1471 u31 31) u61 61),Z2363,Z3553⟩,⟨Z789,(R u98 Z1736 98),Z2681,Z3765⟩⟩,⟨⟨⟨Z309,Z3951,Z309,Z309⟩,(R u82 Z1103 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2968⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,Z1271,(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨Z657,Z1507,(R u63 Z2398 63),Z3617⟩,⟨(R Z826 u112 112),Z1781,Z2736,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z969 u81 81) u91 91),Z1852,Z2783⟩,⟨⟨Z342,(R (R Z4034 u27 27) u91 91),Z342,Z342⟩,Z1158,Z2074,(R Z3016 u114 114)⟩,⟨(R Z564 u91 91),(R u82 Z1331 82),Z2283,Z3445⟩,⟨Z718,Z1540,Z2604,Z3684⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3897,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1010 82),Z1894,(R Z2883 u55 55)⟩,⟨⟨(R Z405 u104 104),Z4061,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1196,Z2109,Z3177⟩,⟨Z612,Z1438,(R u48 Z2331 48),Z3498⟩,⟨(R u95 Z756 95),(R Z1628 u31 31),Z2653,Z3741⟩⟩,⟨⟨⟨Z244,Z3925,Z244,Z244⟩,Z1065,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1227,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨Z634,Z1478,Z2375,Z3582⟩,⟨(R u48 Z793 48),Z1751,Z2692,Z3787⟩⟩,⟨⟨⟨Z316,Z3959,Z316,Z316⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z2978⟩,⟨Z513,(R (R Z1285 u81 81) u91 91),(R (R Z2221 u111 111) u123 123),Z3325⟩,⟨Z664,Z1514,(R u48 (R Z2456 u44 44) 48),Z3632⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1791,(R Z2749 u119 119),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,Z1799,Z2755⟩,⟨⟨Z322,Z3969,Z322,Z322⟩,Z1126,Z2021,Z2992⟩,⟨(R Z533 u27 27),(R u18 Z1299 18),Z2258,Z3339⟩,⟨Z694,Z1525,(R u48 (R Z2461 u44 44) 48),Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),(R Z1874 u33 33),Z2794⟩,⟨⟨Z353,(R (R Z4044 u27 27) u91 91),Z353,Z353⟩,(R u95 Z1169 95),(R Z2088 u33 33),(R (R Z3094 u44 44) u59 59)⟩,⟨Z593,Z1406,(R Z2302 u61 61),Z3462⟩,⟨Z724,Z1547,(R (R Z2620 u55 55) u59 59),Z3697⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3906,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1025,Z1905,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4069,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1205,Z2117,(R Z3201 u61 61)⟩,⟨Z617,Z1447,(R u48 Z2342 48),Z3524⟩,⟨Z780,(R u95 Z1637 95),Z2665,Z3758⟩⟩,⟨⟨⟨Z288,Z3936,Z288,Z288⟩,Z1076,Z1962,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z472,Z4129,Z472,Z472⟩,Z1235,(R (R Z2191 u44 44) u59 59),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z646,(R Z1498 u125 125),(R Z2381 u112 112),Z3596⟩,⟨Z805,Z1766,Z2700,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3849,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z941 u17 17) u27 27),(R u98 Z1827 98),Z2767⟩,⟨⟨Z331,Z3976,Z331,Z331⟩,Z1135,(R u48 Z2029 48),Z2998⟩,⟨Z543,(R u82 Z1316 82),(R Z2270 u112 112),Z3388⟩,⟨Z705,Z1532,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z1881,(R Z2805 u114 114)⟩,⟨⟨Z385,(R (R Z4048 u27 27) u91 91),Z385,Z385⟩,Z1184,Z2094,Z3113⟩,⟨Z599,Z1413,(R (R Z2323 u111 111) u125 125),Z3467⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1589 95) 127),(R (R Z2642 u119 119) u123 123),Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3914,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1038,(R u34 Z1916 34),Z2920⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,(R u98 Z2145 98),Z3223⟩,⟨Z622,Z1464,Z2354,Z3543⟩,⟨Z785,(R u34 Z1720 34),Z2678,Z3762⟩⟩,⟨⟨⟨Z300,Z3945,Z300,Z300⟩,(R u18 Z1087 18),(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z492,Z4154,Z492,Z492⟩,(R (R Z1256 u17 17) u27 27),Z2198,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z652,Z1503,(R u63 (R u48 Z2392 48) 63),Z3614⟩,⟨Z815,Z1778,(R (R Z2726 u55 55) u61 61),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z964 u81 81) u91 91),(R u98 Z1840 98),(R Z2779 u50 50)⟩,⟨⟨Z335,(R (R Z4017 u27 27) u91 91),Z335,Z335⟩,(R (R Z1154 u31 31) u55 55),Z2065,Z3010⟩,⟨Z556,(R u82 Z1325 82),(R Z2275 u112 112),Z3422⟩,⟨Z715,Z1536,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3670⟩⟩,⟨⟨⟨Z184,Z3886,Z184,Z184⟩,(R u82 Z1007 82),Z1888,Z2878⟩,⟨⟨(R Z402 u104 104),Z4055,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1190,Z2102,(R Z3121 u123 123)⟩,⟨Z606,Z1433,(R (R Z2328 u111 111) u125 125),Z3493⟩,⟨Z752,(R u95 (R Z1600 u91 91) 95),(R (R Z2646 u119 119) u123 123),Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3919,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1048 u17 17),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1224,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z631,(R (R Z1473 u31 31) u61 61),Z2364,Z3559⟩,⟨(R u48 Z790 48),(R u98 Z1739 98),Z2682,Z3773⟩⟩,⟨⟨⟨Z310,Z3955,Z310,Z310⟩,(R u82 Z1107 82),(R (R Z2006 u104 104) u111 111),Z2969⟩,⟨⟨(R Z509 u66 66),Z4161,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1280,(R Z2218 u111 111),Z3321⟩,⟨Z659,Z1509,(R u63 Z2399 63),Z3618⟩,⟨(R Z827 u112 112),Z1782,Z2745,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,Z1854,Z2787⟩,⟨⟨Z344,(R (R Z4035 u27 27) u91 91),Z344,Z344⟩,(R u95 Z1160 95),Z2076,(R Z3017 u114 114)⟩,⟨Z565,(R u82 Z1332 82),Z2294,Z3451⟩,⟨Z719,Z1541,Z2610,Z3686⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3900,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),Z1898,(R Z2884 u55 55)⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,Z1197,(R Z2111 u97 97),Z3194⟩,⟨Z613,Z1439,(R u48 Z2332 48),Z3500⟩,⟨(R u95 Z767 95),(R Z1629 u31 31),Z2654,Z3742⟩⟩,⟨⟨⟨Z247,Z3928,Z247,Z247⟩,Z1069,(R u98 Z1950 98),Z2946⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1228,(R u98 Z2161 98),(R u63 Z3266 63)⟩,⟨Z637,Z1479,(R Z2376 u112 112),Z3586⟩,⟨(R u48 Z795 48),Z1754,Z2693,Z3789⟩⟩,⟨⟨⟨Z317,Z3960,Z317,Z317⟩,(R u82 Z1115 82),(R u48 Z2013 48),Z2981⟩,⟨Z517,Z1288,(R (R Z2222 u111 111) u123 123),Z3327⟩,⟨Z665,Z1515,(R u48 (R Z2457 u44 44) 48),Z3633⟩,⟨(R u82 Z906 82),Z1792,(R (R Z2750 u119 119) u125 125),Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
