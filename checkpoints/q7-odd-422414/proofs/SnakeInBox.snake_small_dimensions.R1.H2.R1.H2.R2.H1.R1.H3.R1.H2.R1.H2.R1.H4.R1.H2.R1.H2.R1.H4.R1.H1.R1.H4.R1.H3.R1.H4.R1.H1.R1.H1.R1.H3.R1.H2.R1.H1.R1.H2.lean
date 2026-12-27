import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2572373 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1053937981860438154) (lf 1761367) (lf 3244315)) (node (lf 1812127763) (lf 1482931) (lf 8389369933) (lf 3473755)) (node (lf 7969714099905612644488) (lf 1679561) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 18144022470681) (lf 15906611405) (lf 68727597867123) (lf 119860592590926))) (node (node (lf 11208351879) (lf 1360113478899417126) (lf 122609976533143) (lf 3162407)) (node (lf 99516071190675) (lf 12282380438) (lf 14967070927) (lf 3359083)) (node (lf 85232590957988797898440714) (lf 7047028807) (lf 139104127639757) (lf 113260167282716)) (node (lf 105563922088088) (lf 8781650092566125297806) (lf 991319) (lf 138553095848026))) (node (node (lf 11476787339) (lf 62126769446957) (lf 136903762043093) (lf 3522875)) (node (lf 84023517546404981246148614) (lf 1414162721943142426) (lf 16242262243) (lf 3342709)) (node (lf 120409073868939) (lf 58829979639883) (lf 16040943823) (lf 133051511095326)) (node (lf 12282355879) (lf 63228026200147) (lf 16712106216) (lf 12282355879))) (node (node (lf 43433863667727) (lf 11289920813158069854226) (lf 1558295504352788506) (lf 3293511)) (node (lf 118209782145159) (lf 16980123821) (lf 1908841) (lf 3383707)) (node (lf 8117288054694580748428) (lf 981897982156300426) (lf 7852679267) (lf 113262180548666)) (node (lf 1400875) (lf 5973385299) (lf 3187075) (lf 1400875)))) (node (node (node (lf 9799024774) (lf 7315234859) (lf 5839151175) (lf 3522845)) (node (lf 5570256915) (lf 2007221) (lf 121510733455517) (lf 3375457)) (node (lf 972865490711117960) (lf 1630279) (lf 1071986469458493610) (lf 105563317338136)) (node (lf 2214846489) (lf 44535523139599) (lf 13724918087124272185396) (lf 136353267253326))) (node (node (lf 13356032135) (lf 97318524510375) (lf 999917878962077846) (lf 3408175)) (node (lf 954862087519248530) (lf 31339772813337) (lf 14966972575) (lf 3539307)) (node (lf 120407194837147) (lf 14027399367) (lf 139104396091565) (lf 131951865233436)) (node (lf 1417385) (lf 5436465229) (lf 712759) (lf 138554169589866))) (node (node (lf 13624500363) (lf 132503030849709) (lf 136903762043033) (lf 3473729)) (node (lf 87421443301511) (lf 12953542837) (lf 16040927431) (lf 3277175)) (node (lf 8043618172539944263818) (lf 12175328519691929477130) (lf 16040714415) (lf 136351119769646)) (node (lf 1384489) (lf 120410953392339) (lf 2072701) (lf 1384489))) (node (node (lf 96217938911367) (lf 133602810945683) (lf 8191345281055680184474) (lf 3244363)) (node (lf 7896026205551489900678) (lf 864793395117523100) (lf 16175145129) (lf 1425454)) (node (lf 1288047087694561294) (lf 1679437) (lf 7718199347) (lf 131953878499386)) (node (lf 10994520702001000833034) (lf 5973385237) (lf 3293443) (lf 10994520702001000833034)))) (node (node (node (lf 4764852231) (lf 11879686315) (lf 122610110882003) (lf 3473695)) (node (lf 12013707411) (lf 3825655831) (lf 139103053717661) (lf 3514795)) (node (lf 50031738724379) (lf 14430052551) (lf 68727060930667) (lf 128653061865496)) (node (lf 4362346525) (lf 1504245711217672206) (lf 136905641320629) (lf 131955757547606))) (node (node (lf 1006739467) (lf 1071953480082866318) (lf 5973401673) (lf 3244337)) (node (lf 30238650343447) (lf 66524279136281) (lf 193520221224992) (lf 3408241)) (node (lf 120407060603019) (lf 14564335817) (lf 1080994218401956012) (lf 100066161770526)) (node (lf 1368103) (lf 7583965257) (lf 8121131065) (lf 136355683172466))) (node (node (lf 112711552966797) (lf 132504104607917) (lf 1117012018828214424) (lf 3178821)) (node (lf 118207768879239) (lf 12550840477) (lf 16040878247) (lf 3187075)) (node (lf 10478164982626875817996) (lf 129207314784459) (lf 1657386792527724592) (lf 117659958689846)) (node (lf 7046897705) (lf 120410953375891) (lf 208915598770268) (lf 7046897705))) (node (node (lf 783713206178758790) (lf 133603213598867) (lf 999919527894007962) (lf 3490127)) (node (lf 48932092846101) (lf 1581121) (lf 136905372803241) (lf 1687630)) (node (lf 122606352326807) (lf 5436448781) (lf 134706483585203) (lf 117660629778496)) (node (lf 129205167038635) (lf 14832804051) (lf 3482023) (lf 129205167038635)))) (node (node (node (lf 9597689991) (lf 15906250925) (lf 119311441649815) (lf 3227941)) (node (lf 12013756563) (lf 11437233557518980268054) (lf 1135028616763703452) (lf 3309923)) (node (lf 50029859659787) (lf 14430036103) (lf 13429788191944845393964) (lf 86871887822876)) (node (lf 106113677910169) (lf 122609439662223) (lf 139104933028021) (lf 128657491050586))) (node (node (lf 5033385995) (lf 35737416622125) (lf 5973385241) (lf 3359035)) (node (lf 47830836371475) (lf 1531963) (lf 1859683) (lf 3539313)) (node (lf 102815008776331) (lf 15638012041) (lf 1974511) (lf 117658348077086)) (node (lf 100616656707719) (lf 131955422773452) (lf 66528306077785) (lf 100616656707719))) (node (node (lf 25840603750411) (lf 1080969475564863656) (lf 1558296054712647754) (lf 3293509)) (node (lf 118209782145171) (lf 16980074653) (lf 130857454813350) (lf 3416479)) (node (lf 14832345243) (lf 120410416439435) (lf 1085498367919587504) (lf 133053121708086)) (node (lf 11879653513) (lf 1089988771796639890) (lf 139104597410012) (lf 11879653513))) (node (node (lf 927837191354310790) (lf 7852171315) (lf 8389369947) (lf 3342675)) (node (lf 88520954929289) (lf 1441187618644951072) (lf 59930564976683) (lf 1966192)) (node (lf 999887088878043278) (lf 15906480331) (lf 134156727763122) (lf 133053792796736)) (node (lf 129204361715851) (lf 16443449557) (lf 3424531) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 1053944578930204810) (lf 5973401683) (lf 3375389)) (node (lf 3422740499) (lf 12148170901) (lf 6241755165) (lf 3490139)) (node (lf 972865490711134356) (lf 1745097) (lf 131407411962027) (lf 86871619387416)) (node (lf 35736342749213) (lf 15906480269) (lf 68727329415253) (lf 128656685744206))) (node (node (lf 13355835527) (lf 1360113478899417102) (lf 999917878962176198) (lf 3326247)) (node (lf 99516339658901) (lf 100617260679318) (lf 14967070879) (lf 3391851)) (node (lf 87421711769747) (lf 5973352521) (lf 139104127639725) (lf 117658213859356)) (node (lf 105563922071704) (lf 8781650092566125265038) (lf 991287) (lf 131957099724906))) (node (node (lf 13624270987) (lf 62126769446953) (lf 119311441764505) (lf 3350935)) (node (lf 87421443301523) (lf 12550824107) (lf 16040927459) (lf 3162487)) (node (lf 6862900449933387776138) (lf 50033081278475) (lf 16040943791) (lf 136350046027806)) (node (lf 11745419399) (lf 63228026216531) (lf 16712106200) (lf 11745419399))) (node (node (lf 96217938911371) (lf 102816619602099) (lf 121510733439131) (lf 3342663)) (node (lf 6715326495144419672198) (lf 16980123805) (lf 1621361843598065704) (lf 1245208)) (node (lf 1302559) (lf 1053955576194228362) (lf 7852679251) (lf 117660227125306)) (node (lf 58827026571307) (lf 7852433491) (lf 3195139) (lf 58827026571307)))) (node (node (node (lf 1006706695) (lf 3288702989) (lf 5839151127) (lf 3359007)) (node (lf 5570453523) (lf 1499191) (lf 139103053766861) (lf 3408225)) (node (lf 1269787) (lf 47834058006599) (lf 1062978719843958954) (lf 113259898847256)) (node (lf 4362346527) (lf 1504246261309063238) (lf 13724936103172250435636) (lf 138552290541646))) (node (node (lf 92919001325703) (lf 97318524477583) (lf 999917328870719638) (lf 3457327)) (node (lf 1237015) (lf 35737953558553) (lf 1004422578034032798) (lf 3244397)) (node (lf 102814874558611) (lf 14564270279) (lf 132507057627309) (lf 133051376877596)) (node (lf 1482921) (lf 5436465225) (lf 1684412238985347126) (lf 133057014022256))) (node (node (lf 7453250302387237781643) (lf 106114751783081) (lf 136903762026649) (lf 3506497)) (node (lf 100615985504407) (lf 12953542829) (lf 16040927399) (lf 3309943)) (node (lf 8043618171440365453450) (lf 120410416455883) (lf 1974385) (lf 102266795671606)) (node (lf 3825541159) (lf 133605092925651) (lf 1711436585663037532) (lf 3825541159))) (node (node (lf 113810124955783) (lf 102816619585683) (lf 999920078253867162) (lf 3359055)) (node (lf 7896026205551422750854) (lf 1135012671697354924) (lf 16712016073) (lf 1490998)) (node (lf 88521357615255) (lf 5436448843) (lf 13651113095330339110962) (lf 136351925076026)) (node (lf 102816082665643) (lf 6241820693) (lf 3326211) (lf 102816082665643)))) (node (node (node (lf 2617434119) (lf 1417387) (lf 119311441748119) (lf 3490079)) (node (lf 10403111059) (lf 3691405351) (lf 139103053652125) (lf 3539297)) (node (lf 32437673615379) (lf 14430101703) (lf 62129722712141) (lf 131951596797976)) (node (lf 4362346521) (lf 114912858267791) (lf 139104664576213) (lf 133055269191766))) (node (node (lf 1812062219) (lf 1071953480082833550) (lf 8120901719) (lf 3162419)) (node (lf 47830836387863) (lf 35737953542169) (lf 193520221159456) (lf 3457393)) (node (lf 120409073885339) (lf 15638077641) (lf 1135037413930401964) (lf 102265185058846)) (node (lf 1324087979945549830) (lf 132505178595533) (lf 8121032793) (lf 138554706460786))) (node (node (lf 94568470126730) (lf 132504104607913) (lf 1794139) (lf 3195205)) (node (lf 118209782161559) (lf 16980074677) (lf 15235342503) (lf 3219847)) (node (lf 10805813403) (lf 120410282221707) (lf 1657386792259289136) (lf 119858981978166)) (node (lf 11879653543) (lf 133605092909203) (lf 139104664527069) (lf 11879653543))) (node (node (lf 927828394254614662) (lf 837769598330101906) (lf 1810525) (lf 3539279)) (node (lf 84628054252200188107210772) (lf 175926222979120) (lf 136904835670185) (lf 1753174)) (node (lf 87421577519247) (lf 7315628109) (lf 133605898215603) (lf 119859653066816)) (node (lf 129204227498123) (lf 16443416787) (lf 3514795) (lf 129204227498123)))) (node (node (node (lf 11208302727) (lf 1417357) (lf 122609976631495) (lf 3260709)) (node (lf 14161240211) (lf 100617327796375) (lf 1135028616763637916) (lf 3211625)) (node (lf 50031738740763) (lf 963883583378350214) (lf 139104396091627) (lf 100066027552796)) (node (lf 106113677893785) (lf 8781650092566125297862) (lf 1135041812513849524) (lf 131956025983066))) (node (node (lf 9597722763) (lf 35737416622121) (lf 8120901705) (lf 3391803)) (node (lf 30238650327047) (lf 172627285393450) (lf 23757406307) (lf 3391859)) (node (lf 120407194820747) (lf 1663051) (lf 16175194319) (lf 119857371365406)) (node (lf 12282306727) (lf 131955422773448) (lf 66527500640313) (lf 12282306727))) (node (node (lf 43432789794827) (lf 1466419) (lf 12765561280206010400794) (lf 3342661)) (node (lf 100615985488007) (lf 12953493661) (lf 127558517047462) (lf 3473789)) (node (lf 10805813397) (lf 129206509461643) (lf 1085498367919390896) (lf 136351656640566)) (node (lf 15637815465) (lf 1089990970819895442) (lf 1958111) (lf 15637815465))) (node (node (lf 1204243) (lf 3825639445) (lf 6241869853) (lf 3424599)) (node (lf 119307817394327) (lf 12953460897) (lf 1630362445917470794) (lf 1982578)) (node (lf 999887088878010510) (lf 14832771277) (lf 1099011914909499570) (lf 136352327729216)) (node (lf 129205167022219) (lf 14564368533) (lf 3211543) (lf 129205167022219))))) (node (node (node (node (lf 1204359) (lf 1417261) (lf 5973401671) (lf 3391773)) (node (lf 5570224147) (lf 16443154611) (lf 8389369885) (lf 3539291)) (node (lf 972861642219094152) (lf 1745101) (lf 1071986469458690250) (lf 100065759117336)) (node (lf 2214846493) (lf 8707854109071898132620) (lf 68727329415221) (lf 131955220676686))) (node (node (lf 11208417415) (lf 1360113478899384334) (lf 999917878962176150) (lf 3309867)) (node (lf 117108525703317) (lf 12282282134) (lf 14967038159) (lf 3457387)) (node (lf 87421711769739) (lf 5436416009) (lf 130307900154029) (lf 119857237147676)) (node (lf 368681) (lf 8781650092016033906830) (lf 942167) (lf 133056611369066))) (node (node (lf 11476885643) (lf 11216124835161333661736) (lf 136903762043081) (lf 3375425)) (node (lf 100615582834835) (lf 12550824091) (lf 15638225095) (lf 3211639)) (node (lf 8043492070650799079562) (lf 58829979607051) (lf 1958095) (lf 138549069316126)) (node (lf 12282290311) (lf 63228026183699) (lf 136905574121688) (lf 12282290311))) (node (node (lf 113810124955787) (lf 133602945179827) (lf 122610245066955) (lf 3162443)) (node (lf 7895918115861830975622) (lf 16980025501) (lf 16712081641) (lf 1277980)) (node (lf 1288047087694594070) (lf 1053962173263995018) (lf 7852679219) (lf 119859250413626)) (node (lf 58827831894059) (lf 6241853525) (lf 3227907) (lf 58827831894059)))) (node (node (node (lf 1543626759) (lf 7315267629) (lf 5839052823) (lf 3408159)) (node (lf 82814444134824463330082835) (lf 3825655859) (lf 121510733389981) (lf 3473761)) (node (lf 32437673631771) (lf 1468220762355195910) (lf 1071985919098699946) (lf 117657945423896)) (node (lf 35736342732825) (lf 1504246261309063182) (lf 139104933028083) (lf 119861129461846))) (node (node (lf 109962438189190) (lf 96218744414351) (lf 1777753) (lf 3506479)) (node (lf 17044108140563) (lf 66524816023607) (lf 6241853521) (lf 3285391)) (node (lf 120407060603027) (lf 15638012103) (lf 139104127393965) (lf 136349911810076)) (node (lf 1482925) (lf 7583965263) (lf 2039929) (lf 136355548954736))) (node (node (lf 112710479093899) (lf 132503030849705) (lf 136903761928345) (lf 3522881)) (node (lf 118208171548823) (lf 12953542813) (lf 15637995687) (lf 3342711)) (node (lf 1286173) (lf 129206509478091) (lf 1657386792527921232) (lf 105565330604086)) (node (lf 7046766631) (lf 133605361361107) (lf 208915598835820) (lf 7046766631))) (node (node (lf 113811198697607) (lf 133603213631667) (lf 999920078253801626) (lf 3408207)) (node (lf 1253401) (lf 1135009372759752860) (lf 16712016041) (lf 1523770)) (node (lf 122606352326811) (lf 6241755211) (lf 134706483716307) (lf 138550948364346)) (node (lf 96218878664843) (lf 7852433429) (lf 3350935) (lf 96218878664843)))) (node (node (node (lf 4764917767) (lf 15906218155) (lf 122610110881991) (lf 3522847)) (node (lf 12013723795) (lf 3691405335) (lf 1135028616763703500) (lf 3162467)) (node (lf 50029859659795) (lf 118211393151111) (lf 68726792478797) (lf 136349643374616)) (node (lf 88521357631641) (lf 122609573945487) (lf 139104664576181) (lf 136353804124246))) (node (node (lf 5033287691) (lf 1071952929991475342) (lf 5973401625) (lf 3473717)) (node (lf 47832447000599) (lf 35737953443865) (lf 193519952724000) (lf 3482023)) (node (lf 102815008776339) (lf 15638143177) (lf 1135039063399170220) (lf 105563719991326)) (node (lf 100617059377319) (lf 132505178595529) (lf 8121032761) (lf 138555109113976))) (node (node (lf 112161730035853) (lf 864788446912544936) (lf 51133398278219) (lf 3227973)) (node (lf 100615985488019) (lf 12550774941) (lf 16040648871) (lf 3375485)) (node (lf 121506840682651) (lf 129206375243915) (lf 132506789224625) (lf 128655075131446)) (node (lf 11342766217) (lf 133605361344659) (lf 16980549869) (lf 11342766217))) (node (node (lf 927837190347636870) (lf 1089973376486105234) (lf 6241869909) (lf 3162451)) (node (lf 84628054252200188107210760) (lf 175926222979104) (lf 1117024664621220008) (lf 1785946)) (node (lf 720663361889681550) (lf 14027432139) (lf 134156727894226) (lf 128655746220096)) (node (lf 102816082649227) (lf 14295916693) (lf 3547567) (lf 102816082649227)))) (node (node (node (lf 13355786375) (lf 1941677) (lf 122609976631447) (lf 3309861)) (node (lf 14161436819) (lf 100617260679318) (lf 1135028616360984732) (lf 3309929)) (node (lf 50031738707987) (lf 1646665) (lf 132507057873101) (lf 102265050841116)) (node (lf 88521290514584) (lf 8191291231262545068174) (lf 1135043461982617780) (lf 133055537627226))) (node (node (lf 10403029131) (lf 62125695688745) (lf 5973286937) (lf 3473723)) (node (lf 47830836371463) (lf 172627285393434) (lf 23757471843) (lf 3277173)) (node (lf 120409073901723) (lf 50033081294923) (lf 16175194287) (lf 128653464518686)) (node (lf 11342766215) (lf 131955422757064) (lf 136905641238745) (lf 11342766215))) (node (node (lf 25840603750407) (lf 32439284441139) (lf 1558296054712647706) (lf 3162439)) (node (lf 118208171532423) (lf 16980123829) (lf 130857454583974) (lf 3506557)) (node (lf 14832378013) (lf 129207314768011) (lf 1085498367650955440) (lf 138550679928886)) (node (lf 15637749897) (lf 1089990970954113170) (lf 1949918) (lf 15637749897))) (node (node (lf 1543675923) (lf 7852204085) (lf 68725718605853) (lf 3359067)) (node (lf 119307280507017) (lf 12953452704) (lf 1630362445917470762) (lf 2031736)) (node (lf 999886538786652302) (lf 15906513101) (lf 133605831098546) (lf 138551351017536)) (node (lf 837765199746654346) (lf 16443482325) (lf 3277079) (lf 837765199746654346))))) (node (node (node (node (lf 1204363) (lf 3288703019) (lf 5973401623) (lf 3490077)) (node (lf 3422773267) (lf 1482901) (lf 139103053766869) (lf 3318163)) (node (lf 972865490711134344) (lf 14228750536) (lf 1071986469458690218) (lf 102264782405656)) (node (lf 35736342749209) (lf 1695823) (lf 68727597867061) (lf 133054732320846))) (node (node (lf 13355901063) (lf 1360112928808026126) (lf 972895731106496662) (lf 3359023)) (node (lf 954862087250813074) (lf 100617260679318) (lf 14967038111) (lf 3506539)) (node (lf 102815008792731) (lf 7047159881) (lf 139104396091597) (lf 128653330300956)) (node (lf 160532187676712) (lf 1712209) (lf 942135) (lf 136355146301546))) (node (node (lf 13624369291) (lf 106114751783085) (lf 119311441666201) (lf 3408193)) (node (lf 118207768879251) (lf 102816283967642) (lf 15638225063) (lf 3252619)) (node (lf 8043618172539944263826) (lf 12175256455500821782538) (lf 1958063) (lf 113261375242286)) (node (lf 819750800968704134) (lf 12470512451469814947858) (lf 16712007896) (lf 819750800968704134))) (node (node (lf 113811198697611) (lf 133603213615283) (lf 999920078253867210) (lf 3195211)) (node (lf 7896026205551489900690) (lf 16979959965) (lf 16175145161) (lf 1294366)) (node (lf 1288047087694594062) (lf 1053962173398212746) (lf 7718330419) (lf 128655343566906)) (node (lf 58827026554891) (lf 7852466261) (lf 3260675) (lf 58827026554891)))) (node (node (node (lf 2617368583) (lf 7315234829) (lf 12617969311018801217558) (lf 3440927)) (node (lf 10403094675) (lf 3825655847) (lf 139103053766813) (lf 3490145)) (node (lf 50029859676187) (lf 13893181639) (lf 1941613) (lf 119856968712216)) (node (lf 2214830105) (lf 1504246261309030414) (lf 136905641320661) (lf 128657222615126))) (node (node (lf 1138699) (lf 1071953480082866342) (lf 5973401685) (lf 3522863)) (node (lf 17044108140551) (lf 31339772715033) (lf 193520221225040) (lf 3375473)) (node (lf 102814874558603) (lf 13490512009) (lf 1135039063399415980) (lf 138548935098396)) (node (lf 12081004712) (lf 7583965261) (lf 8121131097) (lf 138554572243056))) (node (node (lf 112711552835723) (lf 132504104607919) (lf 977398781112287384) (lf 3547567)) (node (lf 100615582834823) (lf 16980123835) (lf 16040878279) (lf 3449251)) (node (lf 10478164982626875818004) (lf 113813212455051) (lf 1657386792527921200) (lf 113261912113206)) (node (lf 3825606697) (lf 133605361377491) (lf 208915598835804) (lf 3825606697))) (node (node (lf 113811198828687) (lf 133602945163411) (lf 990912328639266970) (lf 3457359)) (node (lf 31337759301653) (lf 1135012671294636188) (lf 136905372803273) (lf 1572928)) (node (lf 88521357582479) (lf 6241787981) (lf 134706483716275) (lf 113262583201856)) (node (lf 129204361732267) (lf 14564368595) (lf 3449251) (lf 129204361732267)))) (node (node (node (lf 4765048839) (lf 1450157) (lf 122610110881943) (lf 3178789)) (node (lf 14161207443) (lf 3691307031) (lf 995415378645057692) (lf 3260771)) (node (lf 32437673615371) (lf 13893165191) (lf 68726792478765) (lf 138548666662936)) (node (lf 106113677910173) (lf 113813078204559) (lf 139104933028053) (lf 138552827412566))) (node (node (lf 2885902347) (lf 1450033) (lf 8120901717) (lf 3424567)) (node (lf 30238650327059) (lf 66524816023577) (lf 1585317652275527712) (lf 3506545)) (node (lf 120407194820755) (lf 14564270217) (lf 16175194347) (lf 113260301500446)) (node (lf 11745435815) (lf 114912791199944) (lf 8120901689) (lf 11745435815))) (node (node (lf 1171471) (lf 1080961229026328744) (lf 51133398212635) (lf 3260741)) (node (lf 118208171532435) (lf 16980074669) (lf 130857454813382) (lf 3391869)) (node (lf 10537361549) (lf 129207314800843) (lf 1085498367919587536) (lf 131953610063926)) (node (lf 15637749927) (lf 981902380739747986) (lf 16980549853) (lf 15637749927))) (node (node (lf 927837191354310794) (lf 3825639475) (lf 6241869901) (lf 3277139)) (node (lf 119307280507029) (lf 175926222913568) (lf 1925227) (lf 1917034)) (node (lf 999887088878043286) (lf 14832738507) (lf 134156727894194) (lf 131954281152576)) (node (lf 129205167055019) (lf 14832836821) (lf 3383707) (lf 129205167055019)))) (node (node (node (lf 10134610055) (lf 1433647) (lf 118211661586583) (lf 3326245)) (node (lf 86321931657363) (lf 12282380454) (lf 14967070935) (lf 3342697)) (node (lf 50031738707979) (lf 5973286983) (lf 132507057873069) (lf 105563585773596)) (node (lf 105563922088092) (lf 8781587041621250719886) (lf 991347) (lf 136354072559706))) (node (node (lf 10403045515) (lf 62126769446959) (lf 8120901657) (lf 3506491)) (node (lf 47832447049751) (lf 172627285327898) (lf 16309379299) (lf 3309941)) (node (lf 120409073868947) (lf 58829174317131) (lf 1958123) (lf 131951999451166)) (node (lf 100617059360903) (lf 1728595) (lf 136905574121688) (lf 100617059360903))) (node (node (lf 43432789794823) (lf 63225878470707) (lf 1558296054712582170) (lf 3211591)) (node (lf 118209782210711) (lf 12953428125) (lf 130857051930790) (lf 3539325)) (node (lf 14832345229) (lf 1053962173398221003) (lf 1990771) (lf 105565599039546)) (node (lf 1044931881915957384) (lf 1744981) (lf 3162371) (lf 1044931881915957384))) (node (node (lf 1812111379) (lf 11363716797751741530132) (lf 8389369941) (lf 3391835)) (node (lf 720660063086346376) (lf 178126521466952) (lf 1630362445917274154) (lf 2064508)) (node (lf 1318945) (lf 14027432077) (lf 2007157) (lf 117661569302606)) (node (lf 1053944579064430763) (lf 16443416725) (lf 3490073) (lf 1053944579064430763))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ba43dbc23f0ddd 0x1eee1d6838a8f73 0xe823dec331060d 0x223dfc3a50652) (w 0x1b8430547c181a2 0x5943e2c6450f87 0x1f2637086448f8f 0x1f2e3d6843f0e25)) (q (w 0x1c23e6c11b02c9 0x17d432647cf8082 0x1f4621f86e28c9b 0x184c17c85f30c95) (w 0x1f463e886fc8fa7 0xc1a3eac4bf09ad 0x1b8431347d7888e 0x1f6e0c584b48fb3))) (q (q (w 0x5a43eec7c30d11 0x18e637086388fbf 0x1f2431347e18d12 0x1f8e0eb84f48f93) (w 0x223f2c01f0745 0xdd43de47e78086 0x1b8435747e98746 0x18562fa86148fd7)) (q (w 0x146432a86c70d55 0x7dc11a451985fe 0x1fb63ec86ae8d57 0x1ca23f7c23f05f1) (w 0x18423f8c79b08f6 0x1bf23f9c62b0d6a 0x16843d647f58b42 0x1fe605582a08fef)))) (q (q (q (w 0x62c3fdc11b02cd 0x16842d4875a8ffb 0x1e542d187508fff 0x1fa41d248018ffe) (w 0x200e0f282228fd3 0xbe425a85bb0aa5 0x16ee32286890d5e 0x18ca402c2710011)) (q (w 0x69c13086170da2 0x18ce06f817c84c3 0x201e2ee84d50851 0x5a2404c7f302cd) (w 0x1912405c1890162 0xbd415d880d8c72 0x146c2ab480f8316 0x204e0e084d89023))) (q (q (w 0x15e240ac4490b8d 0x1f140b448178b1a 0xb343b6481985ee 0xb643af481b8efa) (w 0x1a2a40dc81b05c6 0x5ea40ec6d70db2 0x3340bb481f819a 0x208e348868e9043)) (q (w 0x209e25988258c96 0xbf2337c6b50cdd 0x1a44338482984a6 0x20ae16e81ae8ce3) (w 0x20b617e821704a6 0x12ca2f7c5ef0c6d 0x1b6432346378fba 0x4c4004482f8dae))))) (q (q (q (q (w 0x4bc0044831825a 0x1b8433e412b8256 0x18fa41ac6891067 0x1b6431d48378be6) (w 0x1a0a41dc60d1073 0x20c43b24837906e 0x20cc36a483d8256 0x210641382f6907f)) (q (w 0xbb2421c1250011 0xe6a422c2fd042e 0xf4400448478626 0x122c1a5846c9093) (w 0x1f5e22187d69097 0x108a426c1c1045d 0x17c4315484f879e 0x214632482250c57))) (q (q (w 0x189e2fb86270449 0x51e0a48007028d 0x4dc0a4c13b0011 0x215612d82bc90a7) (w 0x1ed233dc6cf0cf5 0x182a42bc7970b42 0x168c3a7460b8fd6 0x1d3242dc78910b3)) (q (w 0x18ba42ec7710b52 0x16a43ae462f8bea 0x21860e082a690bf 0x1d6a431c48b060d) (w 0x1b5a432c7510866 0x17cc30946d78db2 0x184e22485c28be7 0x6ba433c1d7035d)))) (q (q (q (w 0x1940bc48698496 0x91c0d7486b8272 0x1d3c435800890db 0x21be32882fe90d7) (w 0x21c63b185a10ed5 0x21ce39c85a10e85 0x21d639885a30e85 0x17b60d385ed0c3d)) (q (w 0x9ee17f827b0cb6 0x21b230fc58d0b85 0x1f64344486d8496 0xbda43bc4b3044a) (w 0x7d40044879904a 0x194031874690f7 0x4e409a800890fb 0x22060fb850890ff))) (q (q (w 0x220e3bd859f0ef1 0x22163a685a30ef5 0x1de63b885a50ef1 0x141a443c58d0aed) (w 0x214417b4889897e 0x222e09b817690a3 0x19aa446c1c10465 0x2246344888f8dc2)) (q (w 0x1b6433f4893871e 0x225e25f857c912b 0x16fa44cc4e50f5d 0x19bc308489b8b1a) (w 0x1e4244fc38f113b 0x13a426e48a189ca 0x76c0d748a3836e 0x227e44f8168914b)))))) (q (q (q (q (q (w 0xe8c1cd804300e1 0x22a6140829e914f 0x119a455c1c110da 0x151c26e48ad86b2) (w 0x70411a48af8382 0x15241d080491163 0x1f4c0b448b380ce 0x22de337838e916b)) (q (w 0x58245cc2830151 0x1fcc0b448bb891a 0x9ac15048bd844a 0xcd42ae48bf818a) (w 0x17c435948c18662 0x84c10e85089187 0x231e1be8534918b 0xef618183050779))) (q (q (w 0xe8a350c6e10d41 0x79415f46e1862e 0x232e1ba83649193 0x15742ac837d0a65) (w 0x11c41bb8362919b 0x20bc17a48cf88d6 0x234e06b800891a3 0x3740a448d581ba)) (q (w 0x8440d741498126 0x236632282f491af 0x236e17a880d0579 0x237616382130401) (w 0x185c46fc6d10bbd 0x78c0f381a70002 0x1aee36c86ba91c3 0x22471c1e5044d)))) (q (q (q (w 0x239e03688e580ce 0xb2474c3fb0151 0x1f2417b4337866e 0x177c00048eb8446) (w 0x35400445df8bc2 0x1b5c35845e181b6 0x23b610982028d63 0x80a477c0270745)) (q (w 0x1b6431448f18422 0x23c4119463b8c76 0x5740d148f1846a 0x23d616881ae91e7) (w 0x23de15582ad0e29 0xafa47cc80d05e9 0x7943a4480d901a 0x12400447498ed6))) (q (q (w 0xed61da830691f7 0x1b522fac5f50c81 0x1ac0bd46418c72 0x114023850c91fb) (w 0x24061ab83a491ff 0x240e02080430a19 0x1922335c7eb0cd5 0x17622f8c6b30be2)) (q (w 0x1a400446b38a36 0x121e24388628fd7 0x4fc235486388ce 0x241e35a86a4920b) (w 0x242610982170461 0xaf2485c1d30461 0x79427f425f84be 0x1a8e36c86a2921b))))) (q (q (q (q (w 0xaea487c28104e5 0x139c2ab49118bea 0x1fb63f682229227 0x19d632886d10ce9) (w 0x1944332c6d10cc9 0x6ba48ac2ff068e 0x8fc37c491785c2 0x246e3dc86f89233)) (q (w 0x15da48ec5110ba1 0xac43bd491f8b3a 0x24861e784708563 0xe92491c5110aa1) (w 0x211a492c5450626 0xfdc18348478a8a 0x24a60d68258924f 0x171a495c3150855))) (q (q (w 0x76c2e3492d89c2 0x176410e8530925f 0x17dc36a85d08a63 0x446f86508bef) (w 0xa242ce465185fe 0xa9a498c5d711bf 0x9b4163493384da 0x24de10b82fc926b)) (q (w 0x1c8a49cc3f90bb1 0xc6a49dc78d0222 0x21e4258493d8656 0x1264182849a927f) (w 0x126e34886b68933 0x15d235bc3cf0849 0xf34235894187fa 0x15041ab839a9287)))) (q (q (q (w 0x10ac1958424928b 0x222629f8888928f 0x252606c80e10011 0x12c24a5c3f90b39) (w 0x11aa4a6c1650fba 0x5924a7c47106ee 0x9b42be49518166 0x255636c860c92a7)) (q (w 0xd0e19e83430ca1 0x255e199832909b9 0x17624acc83b057d 0x11c1b1495b843a) (w 0x6ba4aec46b08ce 0xe04299495f843a 0x11642fb867c92c3 0x19f612985588bef))) (q (q (w 0xeb41c68891095d 0x259628884fa92c7 0x176c4b3c4e50ab9 0x19fe4aa867e92d3) (w 0x255608d845f0f9a 0x25ae1a0810f08bd 0x15742ab821912c1 0x1a9435a868092c3)) (q (w 0xd0428084590d4b 0x25b60f681ae8d6b 0x25be0e181b70012 0x23042ac852b060d) (w 0x25c63ee84b48a57 0x4340b2497382ce 0x1294189842a92eb 0x25e623c845e92ef))))))) (q (q (q (q (q (q (w 0x1524485c90b0469 0xe8c01088a692f7 0x11c01f83a092fb 0x260641a84b092ff) (w 0x126c347498388ba 0x1a3e13685768937 0xe2a4c2c12902f1 0x5924c3c4b51122)) (q (w 0xeb42a6498992e2 0x26360fd89349317 0x12c24c7c3ab0969 0x1a2c2584991887e) (w 0x265610a81fc9327 0xbfa4cbc1b90549 0x20bc2e8465b8cb6 0x266e01681089333))) (q (q (w 0x267629a82150a19 0x5924cfc1fb1009 0xd6c00449a18fba 0x269632682f49347) (w 0x9c21249a78d26 0xeb42a849a98846 0x26b641a84b29357 0xa824d7c0bf02c9)) (q (w 0x13b42e349b1812e 0x13b40dd84d89367 0x16441328576936b 0x195632a82fe936f) (w 0x26e62a686b10b95 0x26ee26c80290635 0xc5c26f49bd89ae 0x135c3f184de937f)))) (q (q (q (w 0x270616182728fc7 0x17624e1c4e50b7d 0x46c16049c58b1a 0x16441328578938f) (w 0x272e08d845e9393 0x114201ac0350691 0x2736211842b01a6 0x15e232cc65905fd)) (q (w 0xa142ce49cf8b3a 0x16224e8c5750afa 0x8440fe49d38d7e 0x275e27881ae93ab) (w 0x12d233ac67505fd 0x1a4434148939126 0x27660a084708d07 0xd824d3c9a70961))) (q (q (w 0x276e28385050092 0x224eec251035d 0xc4c21149df812a 0x278e272855693c3) (w 0x176c0bb803f02f5 0x279e184838e93cb 0xa7a4f4c2ab05f1 0x22e24f5c2a1004a)) (q (w 0x128442548b98122 0x248624f89209097 0x246a423c4a5108d 0xff4498491b85e2) (w 0x22b625088ac9263 0x265a495c4a51255 0x17a40004997819e 0x17ae2f580008bd3))))) (q (q (q (q (w 0x22f1c5e30001 0x179c00045e58bca 0x2362fc808c8003 0x69a2f3c617034d) (w 0x186c0d345f98c32 0x69e30e81a68c2f 0xbfa13fc63504fd 0x195c17f46198ca6)) (q (w 0x186e36485aa85ff 0x16aa30ec6c50b55 0x1b342d546358d96 0x16ae36185aa8ca7) (w 0x232302c6d90c09 0x1a442ff408d8d9e 0x181e34886068bff 0x1a52304c64f0c11))) (q (q (w 0x1b4432e464f8da2 0x188636886208caf 0x199a2d5c6d10b55 0x1b4c2f1465d8da6) (w 0x186636986188bc7 0x17e22f2c6c70bc9 0x1b1c32a45f98d8e 0x199e35686968cab)) (q (w 0x185a000c6ad0001 0x1ab417f46178d5a 0x1986343866085ff 0x19622f4c6870bd1) (w 0x190c31146598d0e 0x17ae32185ea8c47 0xaf2321c8950cd9 0x85c0d746878222)))) (q (q (q (w 0x1a561c0855a8d23 0x1a5e003809b11b9 0x6ba356c5f10aa1 0x19fc0b346c384a6) (w 0x1b1e1a9846c8d8b 0x2502364c2510d85 0xfcc2be46cb87e2 0x22740b346cd8aee)) (q (w 0x1b4629c85dc8d9f 0xe6c369c04306c9 0x86429946d98746 0x117a299c5570aba) (w 0x11f408885d1107e 0x27b618487e29283 0x5824f7c58f1385 0x27c609281790076))) (q (q (w 0x13ea4f9c47d12d5 0x266417b49f58972 0x27de04b83d69333 0x15f24fcc09d07ad) (w 0x10410049fb8972 0x1ab635682f693fb 0x15e24ffc6b10b99 0x280e12d8a01877e)) (q (w 0x52a502c4ed035d 0xefc4fd4a07800a 0x35415049fb84b6 0x13944b04a0984de) (w 0x283612d82a09417 0x157428782371331 0x224ccc4e50aae 0x283e09b842b0632)))))) (q (q (q (q (q (w 0x6ba508c3190855 0xf141a14a1389d2 0x14441a085f6942b 0x285e33f845c8bef) (w 0x28662e8850f0ab5 0x10a250dc2150a69 0x96c3fc4a1d8156 0x288632c869c943f)) (q (w 0x412511c0cf0011 0xb6c0d74a25805a 0x28a61288253144f 0x95a515c2370aa5) (w 0x6ba516c2fd042e 0x1b5c2e64a2f8502 0x28ce288854c9463 0x28d619d810b08d9))) (q (q (w 0x154a51bc57f0b85 0x117251cc2f90be2 0x10aa51dc10f08fa 0x143c4fa4a3d8046) (w 0x28fe0c8893e93eb 0xea433ac675078d 0xd0422c4a418756 0x2916008830c9487)) (q (w 0x198a523c823095d 0x1092524c0110bd6 0xc1a525c4a7019a 0x261a526c4910926) (w 0xfdc49c4a4f8682 0x29460c982f49273 0x108a529c5110b95 0x1eec22c8309077e)))) (q (q (q (w 0x108c04b83da94ab 0x139c26b4a578852 0x135a52cc3110a72 0x12fc52c4a5b8622) (w 0x156c199855894bb 0xe34522838a94bf 0x1f5629f87d4948b 0x14fc530c4bf0a09)) (q (w 0x164c1e5857494c7 0x299e0dd82a494cb 0x6ba534c0970011 0xd442824a6b85ca) (w 0xd41c54a6d8a3a 0x14dc4084035871e 0x28460708a109023 0x108a34fc5ed0d3d))) (q (q (w 0x20742584a6f8622 0x12c2539c5cf14e3 0x1b2c4e84a75904a 0x29e60e282a694ef) (w 0x41253dc35d08d9 0xcec1c64a7d9172 0x2a0603a817c94ff 0x2a0e26f832d09b1)) (q (w 0x12fc530837713b5 0x2a1e18c8428950b 0x2042544c63702c9 0x22408c331066a) (w 0xa82545c0d1018e 0x27434b4a8d8132 0x2a3e136829e8d2f 0xe32548c2d7035d))))) (q (q (q (q (w 0x285c0b24a93913a 0x2a561698a90942f 0xc1a360c5ed0d81 0x286a54bc48d0912) (w 0x286e282850d0702 0x1b5c2e7857f0b81 0x26641d384b30d16 0x2a6606e8a869333)) (q (w 0x21ba4ccc4e51331 0x2a6e01a86658cca 0x174254eca2109c5 0x2a7e24284b3103a) (w 0x1762550c029038d 0x2a8426b4aa38a4e 0x7141524aa189b2 0x14e45054aa581b6))) (q (q (w 0xc4422284289417 0x2aa621685c2954f 0x279a555c53f0bb9 0x279e0be842900ae) (w 0x2ab62228441060d 0x296a557c4eb09ad 0x3845434a5b89d6 0x135c19589bc9563)) (q (w 0x113422583069567 0x2ade29b85dc956b 0x1ef255cc4e50b8d 0x11aa3dec3f706f6) (w 0x16642e0412d825a 0x2af627084d69577 0xfcc55fc4cd084d 0x34c2e385c3054a)))) (q (q (q (w 0x2b0e144859a9583 0x6ba562c4f10b8d 0x1a844b244f389e6 0x2b2617381ae958f) (w 0xa921e0c3c11429 0x9ac0044a15898e 0x2b3613181ae9597 0x20d422f4acf8376)) (q (w 0x2b4e013893c95a3 0x135a56ac10b02e9 0x16442e14ad7882a 0x2b6e46885ce95b3) (w 0x2956447883314a9 0x119a56ec0b102c9 0x271256fc38106f2 0xb7c5134ae18916))) (q (q (w 0x127c56f8aac944f 0x208c25a4ae3879e 0x2b9e1bd830695cb 0x15e2574c3ad1465) (w 0x2b82575c59104ce 0x15da570caad15c6 0x296a4fcc57513f2 0xc1a571c4bf0a7e)) (q (w 0xc4c26b4aed8a3a 0x1f942144aef8a8a 0x165c18347e5862a 0x2bce02083a095e3) (w 0xbf257ac0ab02d1 0x16042e74af7833a 0x2bee30c865e95f3 0x125a57ec2e11055)))))))) (q (q (q (q (q (q (q (w 0x90c2f64aff8606 0x2fc0b44b018482 0x2c1613b82609607 0x4fc583c1410011) (w 0x274e32c89d29613 0x1f32493c377124d 0x1b042c44b0b8c2a 0xf4c06c84248d83)) (q (w 0x2c3e2c78574961b 0xde42ab4b118796 0x14ec27288471627 0xd341cd4b158766) (w 0xece1d983b4962f 0xc1a1dac3d30849 0x204628d88111272 0xc4c42386d30745))) (q (q (w 0xe9402381788da7 0x2c6614086909273 0x19f2589cb130a65 0x9c41634b1b89d2) (w 0x2c7e12d8576963b 0x1534590c49b0969 0xd1e1a384fa9647 0x4b24dfc1c5137d)) (q (w 0xc5c26e412d87aa 0xfbc1ed4b25838a 0x10a404b89e0964f 0x25da594c313094a) (w 0x1f8a595c09b0126 0x2aba596c4d7066a 0x71a557c545061e 0xdf41834b2f83a6)))) (q (q (q (w 0x2cce27685c09663 0x5da59ac49b0aa5 0x20dc15f4b3781aa 0x2ce612d829e906f) (w 0x27ca2ccc5990b85 0x16f42ab4b3b8d8a 0x14a59ec5270bb2 0xb240d74b3f8076)) (q (w 0x2d0e1fc859a9683 0x44422e4b458b82 0x29a60128a68968f 0x24fa5a4c3150851) (w 0xfa413d4b4b88f2 0x53c0e7820b06e2 0x12144d3420b82a2 0xfa615b875a84f7))) (q (q (w 0x21025a6c0cd0e09 0x10fc5a64b4f88f2 0x1432432c75b10ca 0xfbc3f44b4d897e) (w 0xadc4d34b518852 0xb5447a4b53887e 0xbd413e85ce91eb 0x8e411d85e684fb)) (q (w 0x45408c85e896ab 0x12cc41a845a96af 0x2d6623d8a3e88b7 0x69a5adc2b305e9) (w 0x2cba5aec2390476 0x25da115c0210456 0x12e455e4b2f87a6 0xfe41f78574957b))))) (q (q (q (q (w 0x46c56884ae96bf 0x2d8e25f8b5e96c3 0xe925b2c2490461 0xfbc1eb4b6780ce) (w 0x2dae0db81ae96d3 0x1362134c2690af5 0xfbc4fb4b6d836e 0x2dbe41a845893ef)) (q (w 0xde41b04b718962 0xe321b0c50d0a0e 0x12fc4ce4b739122 0xcd4183499d94c2) (w 0x99c2c8857694c3 0x16e62dc85ca96eb 0x2d025bbc1b7045d 0x85c2ad4b418596))) (q (q (w 0x2dee08888c896f3 0xc1a5bec10f02cd 0x1bba425c84b061e 0x190448e4b7f85ee) (w 0x121c23546419192 0x2e0e0d882249703 0x2e162118a690851 0x1fb649181e50fd9)) (q (w 0x11aa5c3c375076d 0xbda5c4c30707ee 0xa04177480d901a 0xfc45734b8b842e) (w 0x9ca573c47108da 0x2e362be8575050a 0x6ba465c8cb0745 0x35c4454b8f842a)))) (q (q (q (w 0x2e461e7857c9117 0xf3c2ba82850af9 0x2e4c139857c9727 0x253c5c44b93879e) (w 0x2e560e082a49713 0x24e25cbc2150ab1 0x75c0e3493980ca 0x10aa5ccc4d709be)) (q (w 0x64c3874b5196a2 0x24ac1f784289737 0x12e42804315862a 0x1b862a286e0973b) (w 0xaea5cfc3111731 0x26542824ba18c76 0x35c0bb49958a1a 0x2e9618984de9747))) (q (q (w 0x2b9a5cec6a11739 0x2e9e1d283a10652 0x2e625d4c311060d 0x126c25b4bab8626) (w 0x121432044b79246 0x15fc4ff854e975b 0x27fe2e385c309c2 0x2d424f4c23f13d1)) (q (w 0x1f241104baf8626 0x2ec618984dc8f93 0x89a5d9c5d71585 0x8c26f4bb59742) (w 0xc445c44bb78042 0x10a25c4c42b084a 0xfbc1834bb98622 0xf641f8846c9777)))))) (q (q (q (q (q (w 0x6c459c43d993b2 0xa7c06d89de9673 0xf345c04bbd854a 0x139426c4bbf860e) (w 0x2f0e28487989783 0x1702576c8c115d9 0x27042854bc594c2 0x14842ec83770502)) (q (w 0x15dc2ba809d178a 0x16342e18b5f0b1a 0x141c1bc850c8a17 0x270603086e686f3) (w 0xeb45914bc78de2 0xeb45b984b49647 0x2f26461854e96e7 0x1d8439b810d0e41))) (q (q (w 0x1cfc08687289797 0x13b45174bcd8ed2 0x298c4ce8ab30a4a 0x10444fc84650942) (w 0x15d42858aab0a7e 0x22d2292cb5f0aee 0x29b45e2499d8162 0x2adc29b841113f2)) (q (w 0x14962ba8b5f0a4a 0x29b629b851f0a0d 0x2ace3a985a90f19 0x170a42fc85f0f2d) (w 0xeb41c645258a4a 0x2f3e11f876e978b 0x2f462a6854f075a 0x2f4e3b780610e69)))) (q (q (q (w 0x7a60f485e90c49 0xb1a312c8ed045d 0x1a40bd48ed827a 0x190c1c640698192) (w 0x2f561e189828c87 0x23f23f5c0630fd5 0x33c15348fd8952 0x84c16342a7837e)) (q (w 0x2f66541831a97af 0x137a197c32f0059 0x12fc26c4bdb897e 0x8d40f788f097bb) (w 0x2f86291850697bf 0x1cba5f1c54303de 0x1c025f2c47908f6 0x1c3a5f3c72d087e))) (q (q (w 0x6ba5f4c79f087e 0x11ec38e4beb85be 0x2fbe447838c97db 0xe2a5f8c51b0ab1) (w 0xd041c64bf38682 0x2e8e0918ba297eb 0x13725fbc54306c1 0xd0437b4bf98a7e)) (q (w 0x1c9424287a097f7 0x16043d24bfd97ca 0x41c47480fe8f4b 0x2ffe064802b11d3) (w 0x5d2600c1d901fd 0x2fda601c1350186 0x21b41194bf783ee 0x1aae2a186aa980b))))) (q (q (q (q (w 0x1cf2500c57f1401 0x941194c078a22 0x302e2ed8c09803e 0x3036152829f13be) (w 0x934607c249035d 0x29b60f78a6c9823 0xee61dc83010775 0x8ba1ddc305076d)) (q (w 0x304e2ed82150432 0x80a60ac3ad0965 0x244a60bc2330082 0x14e42ac49138a72) (w 0x11c0a14c1989ca 0x306e1a0845e8287 0x2da260ec4e510e5 0xcc15f4c1f955a))) (q (q (w 0x7943ec86390446 0x30860f284fc8067 0x1f52611c4790e75 0x1362612c3350656) (w 0xd740044c2789da 0x30ae2a285dc9853 0xe761ce85db073d 0x1c521cfc0db0011)) (q (w 0x1c32616c433086a 0x92c17e4c2f887e 0x15c404e82749863 0x30bc3ca4c33850a) (w 0xd043d44c35985a 0x1c2c21a877e986f 0x30ee142829e9873 0x1c42458c5471161)))) (q (q (q (w 0x1041174c3d886a 0xa7c04a8274987f 0x150c2ee4c41854a 0xa6014832e9887) (w 0xcbe01580d1020d 0x21d261fcc3f0465 0xfe45764c4589ca 0x2bb62e388cd0b82)) (q (w 0x311e0ed81d70465 0x2b72624c4f11199 0x171c61a41818302 0x151c2ee4add885a) (w 0x11cc2358bfc9897 0x313e0e68a9c989b 0xa62148029020d 0x9ca628c18b0dcd))) (q (q (w 0x314e04888b9059a 0x31563ab83ad0e9d 0x25ca62bc0610e9d 0x12d262cc061075a) (w 0x6444204c5b875a 0x317e182844e98bb 0x104c4fb4c618602 0x2ece1fe8bb293ef)) (q (w 0x2202427c49f109d 0x14e44f148818a86 0x18ce253863293c7 0x1bba492c4a51249) (w 0x10cc6174c6398a2 0x2c6e29c8b1a985f 0x228a4f0c4a513c1 0x150458b48a38a72))))))) (q (q (q (q (q (q (w 0x26162518984962f 0xc52445c4a71115 0x151c5bb4315894a 0x2fc629b8bf096ef) (w 0x314a5d2c5451749 0x12943f24c538506 0x24e625489388fcb 0x2eba369c4a50da5)) (q (w 0x15145d54baf894a 0x2ffe0d58bfe9757 0x2b02624c1a91891 0x12845d34ac18882) (w 0x279e25389e6974f 0x1e2632c5391331 0x3a203bc0770006 0x251203cc0e7000a))) (q (q (w 0x151436940e78942 0x1b4e2a28bae81d3 0x2a124a2c00517fd 0x64c5a94a858a7e) (w 0x2ebe0cc86e696a7 0x1cba5ffc49f1711 0x1b3448f4c67830a 0x28f600f8a3c923f)) (q (w 0x26ee3ea84bf1375 0x281a634c37d076d 0xd5c5d34a078006 0x31b641184b098d7) (w 0x8541014c6f890a 0x2502638c22f187e 0x317c1db49418682 0x1c8c54f879698bf)))) (q (q (q (w 0x31d614082a098e7 0x1bfa63bc01f0549 0xeb45274c798b9e 0x136454184f4949f) (w 0x3545468b3689eb 0x31ee0928178966f 0x177263ec47b0de9 0x121c3634c7f8946)) (q (w 0x32c0bb46c7977e 0x141402481fc977f 0x1244ea4c818a0e 0x138a4eac88914c6) (w 0x13442bb469f8d3e 0x32160e98c409907 0xa82643c2890b81 0x14d2644c5c1050a))) (q (q (w 0x137a645c50706f2 0x3545464bd997b2 0x32361a08460951b 0x512647c3410a01) (w 0x7c0394c918126 0x38a649c233187e 0xd045494c958126 0x325e61f80089527)) (q (w 0x140264cc0d30541 0xd045f746a58d4a 0x32760dd8a8e9937 0x1d5264fc3f30b35) (w 0x220628785111102 0x26a2650c3cf0ae9 0x2bc2f549a9879e 0x3296099846c9947))))) (q (q (q (q (w 0x1ac648e86b11245 0xb1c653c2d51599 0x32ae29f85089953 0x9b454780250541) (w 0x32be580865a995b 0x22658c2cb035d 0x31da604c0951812 0xcc42e34c778042)) (q (w 0x98c2cd43318666 0xfc484433384da 0x6fc11a4cb3858e 0x32de10b8c3e996b) (w 0x143265cc1bb035d 0x31dc0044cbb8a86 0x322c10c8506997b 0x33060e0829e997f))) (q (q (w 0x2b3e1508acf0549 0x173a661c1bb17b1 0x171a500c45d1402 0x127c2ee4b45968a) (w 0x69e2c381a6998b 0x2d122c3c4a50bb9 0x37c5ca4cc789da 0x139420b85c69993)) (q (w 0x2ca659480089997 0x5a2666c5110e21 0x6d41524ccf881a 0x127c252878099a3) (w 0x157429383b699a7 0x4343924cd58ab2 0x33660b387fb19af 0x1c9a66dc4e51541)))) (q (q (q (w 0xaec15e81e5021a 0x337666c860d1072 0x13c42e085d51635 0x16342e04b1b95fa) (w 0x33860f286f699bf 0x255266bc11b19ad 0x2c43864ce38682 0x63c3714ce5817e)) (q (w 0x1ec42d3875a99cf 0x167c2d1875899d3 0x46c38c4ce999d2 0x2cc3b14ceb8222) (w 0x1d42676c7070e66 0x339667287050166 0x33be3aa8bf50e9d 0x1caa678c5a50efd))) (q (q (w 0x1bf2679c72d0b3e 0x33de37d8cf58b3e 0x2e2267cc53909b1 0x213a5c4c49f079e) (w 0x213a196c32d066a 0xc1c49386cb098a 0x11ac4a78921065a 0x1f7a196c3cf093e)) (q (w 0xe4267dcc1500c2 0x7c45f04cfd80c2 0x33fe10b822e97c3 0xbda680c01f02ed) (w 0x61c17a4d03847e 0xe0c29a4d058556 0x34260e684e29a0f 0x8dc11482210dd1)))))) (q (q (q (q (q (w 0x22f2114c1b103c2 0x15fc5544d0b80c2 0x343e2e784b11a1b 0x344648c87b90eed) (w 0x15e2689c00704e5 0x140c1004d1584da 0x20dc22f42018a8e 0x20de0e08c128a07)) (q (w 0x2942609c47f0cb1 0x210c0bc4d17856e 0x120423f865a9087 0x2c7e2bf8b1e9a33) (w 0x304a4c7c43b131d 0x2e841104c138902 0x71406782a49a37 0x347e2af8c409a3b))) (q (q (w 0xc1a690c6990979 0x74434f4d239286 0x88c00781b28d3f 0xc9c25a400f8442) (w 0x34822a6c3b10a9a 0x16e42574d219826 0x10de21b86588b73 0x120423f83ad1229)) (q (w 0x7d4659491588f2 0x248c2a689149967 0x1b5c4618823123a 0xbdc32386490c96) (w 0x2a0c18349158a22 0x349e05581649a4b 0x40a694cacd053d 0x2c043314d2b819e)))) (q (q (q (w 0x14661b985189a5b 0xc32697c0670461 0x1c8a331c5eb0cc6 0x1840b34d31890a) (w 0x1b742db8c6c9a67 0x269a69ac5cf15b6 0x16c669a85b10b5e 0x1a8415f8a350a01)) (q (w 0x45c2ef49a78c72 0x28d627285c0822f 0x12fc613c1b7184d 0x4343914d358a86) (w 0x306410a88cc9a6f 0x30c09181749a73 0x15f436683d69a77 0x78411b82309a7b))) (q (q (w 0x343668685ce9a7f 0xdac1f0832313a5 0x173c25984b104ba 0x1a2415e897908ba) (w 0x1f0c41c88950dae 0x28026a0c4790c1a 0x8ca500c6d7112a 0x14f42ee4d4380ae)) (q (w 0x351e60b8b769a8b 0x177a6a4c6891829 0x15bc26b4d4b8176 0x353e19c802c9a9b) (w 0x1f400683230ca1 0x173c1b8803107da 0x59c0b284b10966 0x208c36a8151029e))))) (q (q (q (q (w 0x18fc31c86070be6 0xc60868485057a 0xdc608d84791511 0x32ba303c82705f1) (w 0x6c19b4caf875e 0x3546143810301fe 0x2d1a6a9c67f12d5 0x2ad42e34d5588f6)) (q (w 0x210a6abc52709e2 0xa3415e484380d2 0x66417e4d5985ea 0x35762768cde9ab7) (w 0x357e11082930575 0x357a295c3f90a55 0x346a6afc7d90c72 0x1914179828d051e))) (q (q (w 0xe041834d1b9abe 0x45a6afc55b1182 0x2dc6a541138226 0x45e23c85ce816f) (w 0x142a6a5c5970765 0x31b4353450b897e 0x358604e827298db 0x358e28d85370ab5)) (q (w 0x14fc25f85931a49 0x359667287389a4b 0x136a6afc3f71abd 0x88a6b3cbf90982) (w 0x46c5004d698fe6 0x35ae08d885508f2 0x14226b6c3411395 0x245427f4d6f83de)))) (q (q (q (w 0x1a840f285110066 0xce11f82f70c8a 0x1f6427fcb830549 0xbdc40c86450156) (w 0x2e0e0f282ba922b 0xafc15d80871609 0x25b64b68230810f 0x3022582c0ab0f99)) (q (w 0x7045ca829f187e 0xaf402b8ad49813 0x2b563ec8639044a 0x1f3450fca1f0579) (w 0xbdc32287c30c72 0x30fc6064d718236 0x1e4e2cf8792981b 0x24b26b9c0c50011))) (q (q (w 0x1484692492d885a 0x13ac22685c68a43 0x35d635185009a4b 0x24326bbc0610ff5) (w 0x6d4620490d8682 0x6c405582a49af3 0x17cc1138d7b82d2 0x18f631e863f0c56)) (q (w 0x794401863b057d 0x35f605182ea8c77 0xa040d58d510539 0x2bb65768558853b) (w 0x160639585810e5d 0x1ec62d085a50f61 0x35463da84790f3d 0xbba6bfc7df0969))))))))) (q (q (q (q (q (q (q (q (w 0x4826c0c2c70426 0x89a090c5e50c02 0x7842f2c1690fe6 0xa8416381b10156) (w 0x13c43ab4601853e 0x1b5c68747f3835e 0x343e3e186890c1a 0x360e5e384a10de9)) (q (w 0x1bd26c2c4f10ab9 0x102c4d04d8788f2 0x285a4d0c9830962 0x26864d08403080e) (w 0x18544478ccf071d 0x227a50bc6930d12 0x285c25a8407080a 0x285e2d486ea913f))) (q (q (w 0x329a4bdc06712f5 0x170407d82a503ae 0xb540d74ca78b86 0x360c36b8116999f) (w 0x246c17b88190c8e 0xa94055822f0dd2 0x2b340eb81db09e2 0x2d0c2e382d50586)) (q (w 0x9b41318ca70afe 0x171a653c19502fe 0xb4416a80fb10ce 0x1fd465382a1053e) (w 0x6543734867942e 0xde2433c6ff10ce 0x16943ac4ca7897e 0x13c457647598b52)))) (q (q (q (w 0x10b444c85c69b13 0x67a6c5c4b1182a 0x128c37a416d82da 0x87410b8c189b1b) (w 0xa8407d8ad89b1f 0x1bea6c8c26d1b02 0x5b46c88d938b4a 0x1bbc3fa8867142e)) (q (w 0x219e036823482db 0x12c46c8c4330df9 0x1b9424286fe9b2b 0x1d5a6cacd951b2f) (w 0x94c6c44d9989ca 0x366e11b8aec9b13 0x1bc46cec3ad0df1 0x368624286e49b3f))) (q (q (w 0x6ba6d1c26d1b25 0x171c2e181d70512 0xa8414f82cb01f6 0xa926d1ca171b46) (w 0x368c0b64da583ae 0x10cc0878bd49b47 0x1bf437286f50df6 0x369e13687b097ab)) (q (w 0x2f546d4cc9d035d 0x2f565fe82cb0592 0x42c374887b058d 0x18540b48165178e) (w 0xa840558d950d26 0x2536087894c90f7 0x33c43d84a117a9 0x5fc6d18da70542))))) (q (q (q (q (w 0x285c45f81990336 0x5b40cc86e702da 0x21ee27684dc82db 0x17041fb8335089d) (w 0xaac3714bd58b86 0x315e62b87309b47 0x36ae3c18b730f45 0xfa647b83e90e09)) (q (w 0xac647b82b10e11 0x100467280b50e05 0x23de21a86e2816b 0x28d42e383f90665) (w 0x1840b44dad89ca 0x1b9a6d8c0b31b5f 0xb640b64db38952 0x12a46dac19f0bb6))) (q (q (w 0x3042f185fa9b6f 0x12946db86f28bf7 0x36e625286f29b6f 0x36ee3d6851b0f4d) (w 0x36f637c851b0ded 0x1bf46dfc5a30dd5 0x253623d894c9b83 0x1dda6e1c2d9033d)) (q (w 0x193446182f70aa2 0x371625a86930d1a 0x26aa6e3c47b0dc9 0xd7428449ab847e) (w 0x154c49684b49b93 0x192432588c31046 0x24b611f83ad05ee 0x2dfa6e4c5db1b91)))) (q (q (q (w 0x12d45bfc6930c9a 0x113466a8d9f1a22 0x74c0eb85c7085a 0x1ba42ed82d7035e) (w 0x355c2ac4dcb84c6 0xa846e582a49aaf 0x36dc0bf8db502e2 0x372e50b85db02da)) (q (w 0x12ac0b88da70541 0x372c50b84011b6e 0x180603086009b97 0x36d66e584a31b69) (w 0x126e4d5849b1829 0x2cd61d68b351829 0x1bfa6e5c34112f1 0x373e2598dcd9b0e))) (q (q (w 0x127c3794dd18d12 0x67c25386f29ba7 0x375e6da82d51bab 0x22e26ecc23f1669) (w 0x59c3734ddb87fe 0x308e61187449bbb 0x377e394810f0f35 0x30546f0c8250fdd)) (q (w 0x12cc2728d9e9bc7 0x1d5a6f2c7c30d12 0x13846ec89d70522 0x37963748de502d2) (w 0x1ba46cf8d110c0d 0x1b9c1688de513ae 0x373437486f1178e 0x1bbc0bf8195102a)))))) (q (q (q (q (q (w 0x6546eb8db70956 0x36d46ea8db51ba6 0x275e2d186fc8c0f 0x1bca303c6071b81) (w 0x16344e14db79b6a 0x370a6eac5a70df6 0x181e3038db7094e 0x11ec6a9cd5316f9)) (q (w 0x1d5c2d387aa9b87 0x143c27c8bc29baf 0x26ac60a833b08ae 0x230c4118167178a) (w 0x192c0f087c3111e 0xbdc47586450c92 0x13e603085db047e 0x21da5e1c4730965))) (q (q (w 0xf6c55f48778362 0x9b41528ac11bcb 0x326422480d3102a 0x22fc6da86f3093e) (w 0x167c37d4db58c0e 0x379c1368c989bcf 0x36d430386fd1bcf 0x18545be46079b6e)) (q (w 0x36de08d89a09b6b 0x285c3794de99b9a 0x37b62d4874a9bd7 0x1bb26f7c4a30dcd) (w 0x43c4d04df18c0e 0x192c17b4df38e3a 0x37de6e684b09beb 0x155a6fcc7c30d12)))) (q (q (q (w 0x36f451a84e51a96 0x1bd26a5c5db0df2 0x37ee2508de99bd2 0x171c2cc84f11591) (w 0x37f62c68a349593 0x37fe48d85a50df6 0x1ba40bf8d831ae2 0x7946a54e0182c6)) (q (w 0x183412d88390582 0x3ec08d87fb0542 0x246c3dc8ac90dea 0x67c6fd8e01122a) (w 0x37ac37986e902fe 0x2b2625081631be2 0x343c12d87f912e9 0x1fe639287a10062))) (q (q (w 0x24526a5cbfd1b6e 0x38060b18bc702fe 0x34944b48c691831 0x25a670082371236) (w 0x362a634cd0f02cd 0x362e3e186891a1e 0x37ac56489690dd1 0x18e450f897492d3)) (q (w 0x2f2c17b86450f86 0x245250fc1630e42 0x31e250fca1f00c2 0x191c2e186d70afe) (w 0x2ff449f82f7085a 0x128c0bf84ab032a 0x2ff44cc4ac98dce 0x1bfc37381950946))))) (q (q (q (q (w 0x5fc2ed8ac91236 0x2b262d2872a9333 0x38063c081110e41 0xaf437281110de9) (w 0x37fc17b86450c72 0x128c0b882a104b6 0x26640bf86e7032a 0x37ac6f889691b66)) (q (w 0x76c12a49698de6 0x26660dd8c4084ab 0x25a46f8c7f50de5 0x37fe0e9855892d3) (w 0x380e15080fb1571 0x1bc24b4c9690ddd 0x200c37b4e05894a 0x1bfc6ea850b1a22))) (q (q (w 0x18ac2d386fb1a82 0x1bd408d8d770c22 0x2f1c24f8e050dd6 0x11242d684a7094a) (w 0xa946198abe9a83 0x2afe64c88150b86 0x1ba42248d4101a6 0x37560d882a49a83)) (q (w 0x36f26b5c8391ad5 0x2fea6dec50f121a 0xe9c5c3838d14c6 0x1bfc6de8a5f0ab6) (w 0x8dc11f891b1ad6 0x19bc2cf86fb09fe 0x183430886a30c56 0x381437a86fd1aee)))) (q (q (q (w 0x1bb46a08dc101a6 0x2f1c24f817f0bb6 0x129c30386e9094a 0x168c396460792d2) (w 0xcf421b4bfb8e36 0x10de4c789cb0962 0x10dc23b84750cb1 0x96c64c4437931e)) (q (w 0x181c3734dbd857a 0x181e3778969094e 0x1bea48ac18b1229 0xb4416a85a51b52) (w 0x2df24b4cdeb0de6 0x62c38d8df50be6 0x43c23d89a09beb 0x128437986f50dca))) (q (q (w 0x25a64b486f10316 0x2d0a4d0c4e10aa5 0x171c4ddc44d1376 0x381e27285db146a) (w 0x382600180050289 0x22e23c9c7930f29 0x1e5608380ff07f6 0x382e0d884ed03bd)) (q (w 0x1f0c0b380370241 0xbdc05e80b90c8a 0x38360c588eb1032 0x1be470684f11b35) (w 0x176c16a892d159a 0x53422980610572 0x62c37481330c02 0x24520a6c2d90de6))))))) (q (q (q (q (q (q (w 0x369c300491580c2 0x4cc496c6e90316 0x12ac6f5814d0de6 0x5360b18969070e) (w 0x1e52395c4850e55 0x33c4f582a50036 0x297c5c3855a8f2b 0x86c48d804b1b37)) (q (w 0xb0c48a821d042e 0x1dc2ed800905de 0x12ac583860104c6 0x62c3748163070e) (w 0x246c2788d5685df 0xb5c5668915046e 0x176c583860105de 0xe1c25586e90316))) (q (q (w 0x1e5445f816312d2 0xbbe303814d1bd6 0x2b363e186891b29 0x4fc0a087950011) (w 0x37ac177892d0c0e 0x25a41c384ab029a 0x1bb20a6c6f302c6 0x16a43a742ef8236)) (q (w 0xc1c27785c68f2b 0x35f40b044ef956a 0x62c6fd86ec925b 0xc0c052899a92d3) (w 0x2b144cdcab509de 0x25a43794b07956a 0x2946954969829a 0x265c55a84ef1336)))) (q (q (q (w 0x9542ab499b960e 0x3fa12ac5db0ab6 0x25a437840a38146 0x170c2798af092d3) (w 0x13ce55a85990b8e 0x171c30f81d71881 0x2c1e6ae899895e3 0x2bc40d74d2b835e)) (q (w 0x9d40eb8cde9aaf 0x58407b82a1054a 0x6bc4cb8009009a 0x3fa6abc4931aae) (w 0x3140d782a503aa 0x34aa6abcd57013e 0x5344b482e705ca 0x367c44f49699bd6))) (q (q (w 0x1841c3818b1336 0x306448d499b8dd2 0x1ba410e8217122a 0x6bc00d80a29a57) (w 0x6e0678997054a 0xdfc12a8d111229 0x266c246892d0706 0x34ac00d88310dd2)) (q (w 0x20c41728d568147 0x28c17384f30036 0x37ac4b483870956 0x53437981630c0e) (w 0x62c6f987648037 0x28e0c58d4b17fa 0x1bfc086848518d1 0x58c5e386ed0dca))))) (q (q (q (q (w 0x28c250818b0dd2 0x95623d8db68147 0xb9637686f50dca 0x30621bfc4a10316) (w 0xa2417443838a52 0x13cc24585270bb2 0x287c11b891b0706 0x12ac0c586e90dda)) (q (w 0x6c6f580a306fe 0x6e0a686f302c6 0x21c2051c4791b6d 0x1d243d3414d9bd2) (w 0x6e00d8df085d3 0xa44685437f9c0a 0xa5c3134383851e 0xbe4313c8b50c8a))) (q (q (w 0x1840c587498706 0x13e46328756922b 0x62c48a875308f2 0xb646fa44f98dd2) (w 0x127c48a87530eba 0x1ba424f84f900c2 0x245624f86f489f3 0x28dc56d492d8036)) (q (w 0x62c6c581690522 0x11e437585c900c2 0x30643d549698892 0x169c44c861f0baa) (w 0x1d7416b87f28bab 0x20542e182890baa 0x8dc49689690892 0x6c1bf84f9047e)))) (q (q (q (w 0xffc6f2437f8dd2 0x20542e1810304da 0x34c15282a1117e 0x127c303844906fe) (w 0x17ea1bfc6fd0036 0x167c3c344f98026 0x1fce18c8bf88bab 0x24b637585a306fd)) (q (w 0x89408c811509f1 0x19143e187d902ce 0xa8227cc2f71032 0x379c496496984da) (w 0x1bb21bfc01b06fe 0x6c1bf818b1a82 0x19146ac492d9b82 0x266e30687c31072))) (q (q (w 0x287e0698449157d 0x1bf251bc2651931 0xdfc00d892d143e 0x287e2d18752925b) (w 0x9dc5ae4abf893e 0x1a2415e82f5086e 0x1f0c41c88950c8a 0x13e408d8d770c1a)) (q (w 0x216403085a30e96 0x1294200818b157e 0x36f221bc6e901da 0x38146bb860d1072) (w 0x1ba448a86ed0236 0xdfc49684370316 0x2ce4113401b8036 0x12fc661437f8576)))))) (q (q (q (q (q (w 0xccc64c44378bb6 0xcce2248ac10b86 0x13e625084a90e75 0x13e439b84a30f01) (w 0x24562d486f290b3 0xd82496cded0de5 0x128c3a943618bb6 0x6443724abf8e62)) (q (w 0x1e4e3d887929673 0x1cfc28883ad1371 0x170c2708c450afe 0x129c2528737102a) (w 0x129c37347b18892 0x117c1e0845c98d3 0x12e46ba86288783 0x40a661c1b10442))) (q (q (w 0x2ad427785c307fe 0x1e0c288878489df 0x29605281089a57 0x31a26a0cc150f59) (w 0x1d026a5cdeb0036 0xccc3a1859f12d2 0x1c8a199c4a701a6 0x246c4284ac99592)) (q (w 0x36b416a8ac90322 0xb140ba8057159e 0xa9415081b104da 0x71443f4d578196) (w 0x1e4c13689331b02 0x355c56781ad05aa 0x1ba419986e70196 0x16946ae87408667)))) (q (q (q (w 0x1d0639c8873035e 0x1d063a080cb159d 0xb5c3a080d3159d 0x6c303833305a6) (w 0x1bc2199c6ed1a96 0x64439047418952 0x381c2728c889a97 0x1ea423c87989aaf)) (q (w 0x141c1098c809ab3 0x11244d94d758bb6 0x28545b485749afb 0x163466f861f1412) (w 0x128c3ab87ab0196 0x14a429384f2942b 0x16942d48a151832 0x362e088872c89e7))) (q (q (w 0x139455c893d09ad 0x12a42ed84c1154a 0x171c49e8d4c9b5b 0x35362728d1d146a) (w 0xa8425485db1b5a 0x147460c4dbd8196 0x285c0658dbd09de 0x181c37982371236)) (q (w 0x1b9c37985a10dfa 0x366466f44ef8036 0x36f62a585a90eb2 0x1bea6f2cdfd1b59) (w 0x152c2d284f313aa 0xae46de8de50a36 0x27e45ce86ae89e7 0x187c270844b0aa6))))) (q (q (q (q (w 0x7941a0858d19be 0x1d3c28583ad0eaa 0x12a42d48759157e 0x131c2ba4abf8946) (w 0x282466f861f16d2 0xa9437d84a30b1a 0x13cc50a8abf0196 0x28d2279c5a50b52)) (q (w 0x355c6d64a158b22 0x176c6a680cb0952 0x2afe06582a10952 0x1a2436a8d0d095d) (w 0x1eac23c83ad15aa 0x12a43c387b30f3a 0x131c4fc4ad58946 0x2e762e185c10896))) (q (q (w 0x135c2de802d020d 0xc6c56a8b9d0ade 0x2afc6928d1d0376 0xa9415081b104b6) (w 0x176c2798a170196 0x1fd425184a90b4a 0x1ba419986f309de 0x6c37386070036)) (q (w 0x278a00dc01b18d2 0xc2445b431b970e 0x6e00d86ee8667 0xde2277c5910b81) (w 0x15bc2e044f3933e 0x22de0c2871e8c0f 0x1c7a4cfc1e5138d 0x11ec4b549c788f6)))) (q (q (q (w 0x79435289ca957f 0x2b5610e85588d4b 0x2e7608c834508c1 0x1bea686c83f0b95) (w 0x76c46b425f84be 0x17042258ac29a9b 0x4340b34ac38b8e 0x1baa6d6c1851aaf)) (q (w 0x36d43424dbd8b4e 0x1846dacabf030a 0x379e6de86fa9bcb 0x1cf439380611b59) (w 0x33626d6c7670f06 0x1cec3928061030a 0x2bf26f4c7650f02 0x1e9a6f6ccdf09da))) (q (q (w 0x20026fac76b03ca 0x379c00d84a71bda 0xbec5098cd49bf7 0x109a66ac2e105ba) (w 0x6f400480c707a6 0x1541af84dd0096 0x13a418084470622 0xb8457e8cd503fe)) (q (w 0x127c416819b0bb6 0x51c00d8b1b1002 0x66c03b8801093e 0x379c00d8b1b105a) (w 0x18dc5be40559bf6 0x287c3cf414788f6 0x2fec24f814703ff 0x2f1c43a8801143f)))))))) (q (q (q (q (q (q (q (w 0x338667086ec99ab 0x2fec0c28d9f19a9 0x1546f6887505c6 0x379c374801b1bf6) (w 0x37ee0c286e480ab 0x15600d82cf00a9 0x6ba6eec6151bb9 0xbf41298251142a)) (q (w 0x381e14485769bfb 0x2dec3cf4e0d8502 0x383e3b587a70e5a 0x384620e84110205) (w 0xa2414385791002 0x85c12981af0502 0x6c6f38dfd05fa 0x1d0c08688c89bcf))) (q (q (w 0x23326fec76b0e5a 0x363c2ed82fb09ca 0x384e00d8de700aa 0x173a70acb7d1bd1) (w 0x1a2470784b10b5e 0x18343e188390dae 0x2004242849f1c2a 0x384c37f86e510ea)) (q (w 0x5fc0cd8199178e 0x154374801b1bce 0x1c03a8d3a9bcf 0x229440a4d3b800a) (w 0x85c16d8deb114b 0x28b2709c01b05fa 0x85c70982ed0356 0x1546f3801b05fa)))) (q (q (q (w 0xf5c5b480a49c27 0x319e6338744814b 0x200270bcdfb0dcd 0x10540834e139c26) (w 0x1e8a70cc4dd0842 0x1be270dc76903ca 0x1bb437b86ff0fda 0x367c70fcbc71c3b)) (q (w 0x384c25382fd046e 0x1546f386e90036 0x1db43fd87449c27 0x51c66c871c9c43) (w 0x36b46f48e210f62 0x2ff425986930c2a 0x2f1c6cf8deb093e 0x66c0cc8d9f19aa))) (q (q (w 0x6c6f38e1302fe 0x14ca3d8c0550dd2 0x94c5a04cd5876e 0x176c50988cc9b5b) (w 0x1d742d187b49427 0x1b241658a129bcf 0x1ec402a801b0592 0x284e49e84dc8d93)) (q (w 0x76c0e98e138b8e 0xb3416581af128a 0x356c25382c90bb6 0x1d42711c4a71002) (w 0x8940b48297142e 0x12d4349862f0c2a 0x2f1c6fd85c7085a 0xb240d781db1b3e))))) (q (q (q (q (w 0xb2c16682fd046e 0xb2c4528e230dce 0x1d523a8c2fd0592 0x2002452c6ff1246) (w 0x1ba43d886c90ea2 0x2f1c0a34e258036 0x2fec0ff81851b3e 0x389424f82cd0dce)) (q (w 0x1ec436487511c46 0x31e23a8c01b0dd2 0x15fc3458c798dae 0x12ac5fe86130966) (w 0x21d2711cdd31b3e 0x2f1c71186f3143e 0x66c0cc816d1b3e 0x1ec4364875102fe))) (q (q (w 0x1ba400d85db00aa 0x1b2606582a480ab 0x21c40f28ba11005 0x96c66f8bc70dee) (w 0xa7c62080d30196 0x2bf40ed81d3054a 0x1d4617e82dd046e 0x1ec60698a7d1931)) (q (w 0x299c27480f903bd 0x3ec53340f98376 0xaea0efc1af15e2 0x2ac12d81691076) (w 0x6bc0dd8a67053e 0x1ba443881e510e6 0xb740ef817f0dee 0x1d440cc8bc705c2)))) (q (q (q (w 0x77e02a801b0dd2 0x1bb434981e51221 0x32e41524751896a 0x1540ef80d31007) (w 0x77e00d82dd05c2 0x79415d863d1839 0x1d8c44f87328c7b 0x18f6374863d0ec2)) (q (w 0x6bc10e84e50ab1 0x176c7018c490502 0x77c00d805505fa 0x22a42638e0c9077) (w 0x24462ed88cd035e 0x287e14f84c7123d 0xe9c50f825b0c79 0x6b410e855b0ab2))) (q (q (w 0x176c3c980f91222 0x10b43d8463d82fe 0xedc0168751060a 0x156c52f8d1d074e) (w 0xa0417681a9043a 0x20ec31e8c9904b6 0x5fc2ed81df0dee 0xbf40cc8bc70336)) (q (w 0x18f6374801b00aa 0x385c3a8c8bd0dcd 0x6c405580cb178e 0x1ba417d88a9053a) (w 0x9440d782db046e 0x6c02a863d04a6 0x1d840308732853b 0xa940658e1e8c7b)))))) (q (q (q (q (q (w 0xbf4516823703a6 0x20ee6cf86e90336 0x28b4488c1d30549 0x297e0cc80cb05fa) (w 0x183441c81e506fd 0x1d8a1bfc6110c56 0x5a41bf8761113e 0x2ed21bfc0ab01a6)) (q (w 0x6c43768a7d83ca 0xdfc15082a504b6 0x1bdc5e38d9f0dce 0xa7441d8a5f1c2e) (w 0x6c02a86e903be 0xa9406986f283bf 0x233416481af03ae 0x176c17e82cb02da))) (q (q (w 0x6c02a82cf1b5a 0x2b94316429d83be 0x77c167801a86ff 0x1dfc2428cfa9077) (w 0x34c3c887970e46 0x1b9c5678ae58156 0x176c17e82cb02da 0x2b92578c2cd1c2e)) (q (w 0xa9414f8ac31b4e 0x95c0ed81d3151e 0xb3470b82cb0dce 0xa7441d8a5f15e2) (w 0x6c374805503be 0x34c572873880ab 0x95e51a87fe83bf 0x37aa14ec4330f11)))) (q (q (q (w 0xa2412b483b894e 0x95e17e821705da 0x20e4376825f0dd5 0x7fc70a810f0c1a) (w 0x38442bc86e717f6 0x95c379849f0c26 0xa1c14082891c2e 0x20ec5e38a2905da)) (q (w 0x20b417e82170dd2 0x20545fd42578036 0x97e17e81db1bd6 0x19bc1c7830917f1) (w 0x355c373482d8c22 0x367c12f8bc7105a 0x76c41d82e31c2e 0x2c0a12fc2fd03a6))) (q (q (w 0x1d9424f86f3105a 0x1d2c38e8733028e 0xb8c70b8d9f04be 0x74c0ed883b178e) (w 0xa7425a425f85fa 0x1e1c379868919be 0x59c2d38cd30f86 0x1cdc3908bcb028e)) (q (w 0x2f1c0ed825f0e9e 0x20ec5168d9f1c2e 0x1ba412b82fd00aa 0x383212fc01b05c6) (w 0x129c3798759097e 0x9cc44b8758853b 0x6bc0ec8d3b014a 0x128c379829d05da))))) (q (q (q (q (w 0xbf410b8055094e 0x51a052c25f0036 0x6140308dd7075a 0x15e45fd887503fe) (w 0xa0414386131c22 0x97e24f82db0512 0x7640ed81d31c31 0x176c6f5825f035e)) (q (w 0x6c37482fd042e 0x25d2052c0a504ae 0x2943784257830a 0x2fc42748afc814b) (w 0x366c462425f85f6 0x370214ec5db0a3e 0x1bb466c86ff1a1e 0x37ac24f8bfd0dce))) (q (q (w 0x97c3748bc702fe 0x154052819b0332 0x35f40ff425f8036 0xb840d786e5028e) (w 0xbee24f801b05ba 0x33643acce150e39 0x5fc17d86e6912f 0x1ba40cc8bc70336)) (q (w 0x37ac00d80a51b3e 0x185444b42fb84be 0x2ff425986e70d26 0x367c5e38deb093e) (w 0x66c0bf825f05f6 0x6c37480a50332 0x97e14e81ae814b 0xa763a585a30ed5)))) (q (q (q (w 0x362217dc10d0dc9 0xe9c2ae4a298bb6 0x2fec0ff84e9028e 0x5fc6e98bc70bb6) (w 0xb240d78a290dce 0xbf40b68d5b059a 0x28a616785db0596 0x28a2561c16d0de5)) (q (w 0x6c37480a51b5a 0x2945a0801a9453 0x12ac6be8dc095e3 0x1702581c83b15e2) (w 0x176c0ed85c71376 0x2b0c17e49bb8356 0x314a4ddc5db1376 0xb1c07f810707f6))) (q (q (w 0x59c0b4810b0156 0x2e862428c1487f7 0x41c111842d06fd 0x5a41fd80ab03c2) (w 0x1dfa1bfc2fd046e 0x1f0c41686891b2a 0x7640ed81d306fe 0x367c16782cd05fa)) (q (w 0x176c70b89bb1586 0x1b9c1678bc7059a 0x1ba402a8b03093e 0x2bc441d80a51452) (w 0x2c6415040a58036 0xdfe0cc80cb05fa 0xfee140869104bd 0x1e4a348ce0d0f25))))))) (q (q (q (q (q (q (w 0x5a2348c691097e 0x380c348482d959a 0xfec64c82fd04be 0x97e00d8055014a) (w 0x2f1c3a88a271c2d 0x2ac0d8825f046e 0x1ba41fd82a1053e 0x6c02a80a506fe)) (q (w 0x2b2428789d484bf 0x8943ec86af0aa2 0x1c843948061075a 0x8dc37486e7030a) (w 0x1a462d0878887f7 0x1c844ba84851a1e 0x18f43738d0b0f16 0x1541fd81df0ea2))) (q (q (w 0x2ac11b86e9014a 0x22a414081b10542 0xdfc41581af05b6 0x85c12f801b014a) (w 0xfec5178c9887f7 0x1b9a1fdc0a5042e 0x3ec0ef85c3105a 0xa2414082a10156)) (q (w 0xdfc5e3819b02fe 0x27ac6b940fb8dd2 0xbec37641df8542 0xe3415e876085f7) (w 0x377430686731072 0xbec3a8cbc702ce 0xcec5d781df04b6 0x87410988c51b92)))) (q (q (q (w 0x176c6cf80fb035e 0xbf40cd817f04be 0x12ac57e86e907f6 0x6c02a80a506fe) (w 0x1a245f78bca81f7 0x367c5d784b30ea2 0x2ff45e3819b02fe 0x6bc46282e10676)) (q (w 0x127c64c825b0502 0xfec17e819b01f6 0xdfc37485db04be 0x3ee00d8055014a) (w 0x77e3c580310e41 0x1d8a12fc8230965 0x77c3b042fb9a6e 0x6c5a080fa83bf))) (q (q (w 0x356c1298a5e81f7 0xfee0698a6686ff 0x29407d837f0956 0x10dc62047518036) (w 0x20b60dd829e886f 0x6ec4cb81ab086d 0x1540528751093e 0x3e417e443781f6)) (q (w 0x341c02540f984a6 0x240a081fb1b92 0x30a40d482cf01f2 0x265c45f83fb0956) (w 0x3ec1bf8077086e 0x15600d8055014a 0x190203bc5a90ead 0x13e439e873319d6))))) (q (q (q (q (w 0x29625487450952 0x2b0a07cc6d51239 0x12946f540fb8bb6 0x5b4176437f80aa) (w 0x5b62ed82fd0336 0x371c1fdcdb71be5 0x385c25082e4886f 0xb8c6d982cf0952)) (q (w 0x129437980550036 0x36cc02a42e580aa 0x1bd41fd86f28ea3 0x1d445a083fb9c2e) (w 0x12942548a2717fa 0x15425082e50036 0x20ee05582568ea3 0x1e7a3fcc7f90ec9))) (q (q (w 0x15bc4da48bf8b42 0x31046f885db0b82 0xbf40ed81d3053e 0x6ac252819b059a) (w 0x2d0c54782ec918b 0x76c0e985c70b82 0xbb24cbc1a90356 0x6ac4cb82fd01f6)) (q (w 0x369c1fd40fb8352 0x6ac0b681d3053e 0x3ec6d98bfd0352 0x1bcc25284a10952) (w 0xdfc2528751118a 0x6e02a82e50036 0x15638981930eed 0x3ee0c581890e11)))) (q (q (q (w 0x5b60c581930e05 0x1c3c3838d770e05 0x168c3d642e58e16 0x2b5c4d9437f8eae) (w 0x87453543fb8bb6 0x36dc40d4751938a 0x1dec6ae87509037 0x1de440d85a108e6)) (q (w 0x10d44a6871f0b92 0x1c2407d87710166 0x87c00d87730e6a 0x1bca3a8c4a50942) (w 0x62437147799b26 0xb3c16e8b069037 0x253439648c595fa 0x25343c649978f3e))) (q (q (w 0x26d64cb85a10e46 0x2ac4ddca6715f9 0x231461a89b513ab 0xb8c252821f0036) (w 0x1c024dac6e70942 0x1c62514c189030a 0x28be5148703031e 0x87c00d82e3136a)) (q (w 0xeb44b847518ea2 0x1a463fb86911b62 0x1841d6810d12e5 0x1c04389870b0e0e) (w 0x87c00d8c350d22 0x1e4417d8c588d23 0x6c61a86910efe 0xbec6994691843e)))))) (q (q (q (q (q (w 0x1a441298af6936b 0x6bc167821f0036 0x1a4646282e105ba 0x297e385843f0f11) (w 0x1c8466989d51299 0x94c274855c93ab 0xe9c1d687f11587 0x1f0c34484b1096a)) (q (w 0x176c4ea8061112e 0x1a4424f8afd059e 0x36ec21f87108fe3 0x1f2c129855b1ac6) (w 0x370c0a383a7075a 0x2f9c52f8be900c2 0x6c2ed8afd0fe2 0x2314348849f043e))) (q (q (w 0x87c00d8a2f0dce 0x1e242d0877e8d23 0x225e2d086f28fe3 0xb946bb843f0ed5) (w 0x1e9a462cbe914be 0x8924eac711087e 0x2b3631786151af6 0x1a423e8c7d10961)) (q (w 0x1a463a886ef05c6 0xaf23a8c8bf0f19 0x2b5e3b188bf9276 0x17d415e85a11b15) (w 0x1bb437a8af18d26 0x74c14f825b15ae 0x128c4dd817105fa 0x129c57e82cf05c6)))) (q (q (q (w 0x1b92581c6930bea 0x2c0c3e88b1998fa 0x87c00d82e30946 0x2bf416781ab160e) (w 0x2ebe67386e49607 0x87c00d8b0305c6 0x298a348c6910dde 0x37da581cb4d042a)) (q (w 0x36e43784bb588a6 0x536200814c97df 0x1bb408d89510dc5 0x1c5c21f87b497e3) (w 0x18546bb86e697f3 0x18f43ac4c1d8d26 0x307430a87598e66 0x1f4460ec4530d26))) (q (q (w 0x6c61a84a514be 0x314e2298bfd043e 0x1c5262cccd30efd 0x10042d088731b62) (w 0x2fa2439c6930c2a 0x1ce263ecc35093e 0x31646f4849f136a 0x127c6988796936b)) (q (w 0x12943c64cb997fa 0x1a4c30a89b50942 0x25424daccb90962 0x95a669c70b1796) (w 0x1d943928ce78166 0x216466984a10e1e 0x26d4349861510e6 0x21ce10f801b18fa))))) (q (q (q (q (w 0x215c669c4850e59 0x1e2a683c4010b42 0x1b9a698c721090a 0x2b34373481b9036) (w 0x27065f786931382 0x37e45f84acd976a 0x2b3420084ab1b66 0x2b36229821f0036)) (q (w 0x2fe44e084790fa1 0x87c00d8acd185a 0x1bcc5f886e69383 0x285650a86fa959b) (w 0x37323fccbfd0ff1 0x12d42588d9f0942 0x1f4423c8bf897df 0x1c5c21a8796985b))) (q (q (w 0x334e66987b49a6f 0x1e22616cc2d1769 0x2cc62c45d58baa 0x59c0b280610e16) (w 0x11bc640836298b3 0xfbc00380930a6a 0x12ac0728bd5060a 0x28d42758417089e)) (q (w 0x27ac2e185c1098e 0xa0414488a90542 0x1c4a1b1c5db035a 0x30525d0c7011742) (w 0x2e8421a87911972 0x6c57b4ba19a6e 0x6bc10b82df043e 0x87c00d83631973)))) (q (q (q (w 0x26d468384b086c7 0x26d610f801b18fa 0x26d45f28c530961 0x1f3460e8736936b) (w 0x21cc30a84530eb2 0xa8405589b50d26 0x2bda439c2db0502 0x21cc0d782df042e)) (q (w 0xd8e10f801b06c6 0x1fe625087f909f1 0x1fe44a680a50e7d 0x10b42638c8b1592) (w 0x176c2e185c1146a 0x1e4c2508bfd094a 0x1c04b81fd0af2 0xa844f580ab01ca))) (q (q (w 0xb6c14082891152 0x129410f801b035a 0x2965a08cb906c6 0x6c0528a27145d) (w 0x94c6c240a5843e 0x176c25a8bef074e 0x230453e8daa86c7 0x33b4227833b1852)) (q (w 0x1fe62ed849f08de 0x7840f283790f31 0x12ac3b282bb155a 0x15bc137815d0ff2) (w 0x2d1417e83f91866 0x74c12d85c70b82 0xa840d881d70372 0x5a408580ab054a)))))))))) (q (q (q (q (q (w 0x87c00d85db18b2 0x1b9c5e382cd0356 0xd8c34986150bea 0x29fc61c47f9814a) (w 0x19bc37a849f08de 0x21ce6cf821f0036 0x1cec21a849f0e71 0x21cc30881690e06)) (q (w 0x5740a980ab1866 0x13c417e82a5053e 0x170c2e381db03ae 0x87c00d87f9085a) (w 0x1ce60528bc7059a 0x170c2e084171b49 0x1b5c08b8e208ff3 0x21ce349868b0c2a))) (q (q (w 0x171c2788d9f1b9d 0x15fc4398bb5085a 0x1ce422984ab0ff2 0x1ce616680a5178e) (w 0xe9c05285db1585 0x6c39c8c7d096a 0x1ce463e8bef043e 0x299a3fcc21f0036)) (q (w 0x1a4c30a81690156 0x1b9c0528bc70ff2 0x1dac5ab81a68ff3 0x5a40b387fb015e) (w 0x11e42e8820d0dce 0x185436b8e2105ca 0x30b4349868b10e6 0x2f1c3fc84531382)))) (q (q (q (w 0x72410f801b0e72 0x2fba0d3c0a5059a 0x362421a80b30fbe 0x13e46c1870f0f1a) (w 0x6a410f801b0bb6 0x1bca0e4c4a50942 0x11e468742e597e2 0x1f0c34483631a6e)) (q (w 0x87c00d81c9159a 0x5343c641c9894a 0x5346fc82e4829b 0x12940e48db3186a) (w 0x6c16681a70942 0x2d120a6c0a5043e 0x6ac0e981db151e 0x7260308b7c834f))) (q (q (w 0x2bda172c72f0f16 0xbb410f801b034e 0x2940d481ab029a 0x13e664e879286c7) (w 0x6ac0a682ed093e 0x1ce61b180a50352 0x12cc5fc83a71431 0x1f0c36b86890962)) (q (w 0x18023fcc5db0c1a 0x2be4085879d04da 0x1e7c3c087a118b2 0x265c4a685808c03) (w 0x75c1528a8f0156 0x173c2e8850f0cfa 0x2ff4258868b0dae 0x1a2c36b860105ca))))) (q (q (q (q (w 0xbb437385db0962 0x94c3fc81a90356 0x53439c8bfd014a 0x19f610f801b06c6) (w 0x31f452f81c917cd 0x6c12987f90cfa 0xd8c05286e7043e 0x7260a6873917fa)) (q (w 0x12cc52f83ad0f95 0x9b4500467d8962 0x1e7639085d5021e 0x1cb4150826d0b01) (w 0x1840b48b7d0156 0x180417285cf0f3a 0x1a4c34586150dae 0x1ce45fe81c90cfa))) (q (q (w 0xbb4373821f0036 0x2940d481ab029a 0x129427c41c986c6 0x53417683630392) (w 0x206c05281a90356 0x37c2052c21f0036 0x76c15280db1c26 0x289c0a6c2fd03a6)) (q (w 0x12a425385db032e 0x15fc51a41c9814a 0x1b5c3d083638b9e 0x13e65fe84b10d16) (w 0xcec3d48b4d0f65 0x117c60d83c303c2 0x1e2c0888b47057e 0xd8c3b687970e5e)))) (q (q (q (w 0x17d441986d709f2 0x12c434986890d16 0x2ff425484a70bb6 0xd8e05284a30392) (w 0x6c1b184e515b9 0x2d0405284a7043e 0xc0c1828cd486c7 0x12fc2bc84c707ae)) (q (w 0xa044548e0d0512 0x12a425384a30bb6 0x168445f43c39412 0x287c70786ed04b6) (w 0x87410985591112 0x1e4c1e182ed042e 0x12c434985f50bb6 0x87c00d8363186a))) (w 0x128c0e48bfd094e 0x1b1cb41014a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(7,91284746309640615218200616),(13,14966702233),(20,549710667369824680283110318230),(24,4611951758295341195293),(25,37783101309038718284587040),(26,827043686533867342118183862342),(42,1080969473886650401),(52,8191142586633432539271),(59,131953610063959),(60,963870386419859607),(67,777460801234050365134383431720),(70,127242468005662085500534803),(81,4612095893826194112543),(82,9298163421981671931951),(90,6715326495140123959319),(91,1751930493697449994),(115,1058466322915647686),(116,8634058129426297249996),(124,1855551773537558620),(125,105563317084191),(137,1751932692720738310),(139,208915598835803),(144,27202970889757340920266758),(149,102814874558598),(150,8966117539901095518355),(161,7490215850328657715346),(163,3357667726979594690574),(164,986406526565703831),(166,589324143832118247225904332959),(182,86871619674145),(192,10551785325185745502233),(211,9298280512273448837289),(228,9298163421981671923759),(239,623984046342433211797788164127),(244,17531121683048928624328710),(255,136354073067610),(256,1076485117055426698),(261,47189460052425859838996917693020610586),(276,166038135464103),(277,100067437764751),(298,3357699267020460384285),(299,1288061931101593622),(303,235851418828832),(304,34456378341592113233592338),(308,9003105606938620502163),(317,4612082370932482768925),(318,114859759342597481028821024),(319,15643361422852357505044),(334,136351925583930),(339,824256600088977543),(344,1116998270905163831),(370,5801393130689613225708247631265823),(372,9150639005139001606187),(375,102260688543771),(381,7896044218846057586715),(383,220457719136328),(394,968391031765778567),(397,9187564045973751161032),(406,1094502817254269082),(407,7969961806681882173575),(408,16711819465),(409,1914139248408780814),(411,119308287025286),(417,27506161805062804009533446),(419,7343049349592778218679346689310730),(432,71032730835103358228185226),(433,623994625808580592176065798176),(440,37782289530698984778358806),(444,1071985919098724522),(447,136355549462640),(449,23878388113937700028153887),(462,936862535504150670),(463,824246153117843594),(473,132505379938511),(474,8966117537701803770003),(476,16107839694),(477,117112015798472),(478,16107872465),(480,856689267197407851383156326406),(492,4908892835657731691631724427624587),(500,1116992773347090489),(509,9187523508080687636649),(539,6862891406995440795679),(557,27808651527897041032445978),(579,139103053766856),(588,138553297944732),(589,34156139315207796238442528),(603,309519165923766793322409361440),(631,136905507012789),(633,601710798849949524908637053062),(634,9150666055327558205606),(639,11142657661718971670542),(641,3394610777814538207258),(645,1139547611231772854),(652,37480722275694266527842348),(656,9335156016812308390054),(658,9187577560622870315190),(661,74055598854023834181697709),(664,9335151511563212128460),(665,76171219038350535755956428),(678,13578388967448719728672),(707,15973671119),(716,139104932790453),(725,1751966233395904566),(728,563016480049340448),(732,940940819941246109653683372112),(733,124523824041323385426673696),(746,136355683876942),(751,213856219643910),(752,100615985488010),(753,216055242899462),(754,14206428078128464511811598),(755,213308745809960),(756,222652312666118),(757,224851335921670),(758,224853617901608),(759,3449143),(760,3023169),(761,3514655),(762,3547451),(763,37783101309053563839332431),(764,218256548134952),(765,25993897478173524536410118),(767,3514649),(770,3416349),(771,1121529913449144499),(772,3547421),(773,3023135),(777,136905573982361),(778,3547423),(779,220455571390504),(780,216059672625224),(781,1801505829296980022),(782,1765477032278016054),(783,139104933011672),(784,3186983),(785,3350823),(786,71939720181063231424741514),(787,6510814431904284138174343830298638),(789,3481903),(791,3547439),(793,968374535870169230),(794,1819520227806462006),(795,157786093256736),(796,3383611),(797,3947868970543292301326),(798,7600896314764337471503),(800,37783101309053561691562010),(801,1562793056464879630),(806,3547457),(807,3187043),(808,3099395317538511470598),(809,1837534626315943990),(810,218258695880776),(811,3187015),(812,222656742391880),(813,224306009833544),(814,3219787),(816,3318087),(817,3173164278885084381190),(818,181974812164168),(819,3285347),(821,3023183),(823,3481935),(824,3514703),(826,34457559077345613054541842),(829,3449175),(830,106394622792125097779626016),(831,2842911),(833,3514715),(835,1414180314733232157),(839,1099011914909311159),(840,1139533313552678959),(842,8892402621749313249456),(843,1053958323832209555),(847,4427691495237410521132),(848,3383659),(849,3416427),(850,264948790484262715057731133471),(853,1058448728514674830),(854,4169450593402942259232),(856,4612194984015327526960),(857,1139544862318485724),(858,32342381650910976496230442),(859,8966117539351138853014),(861,3416435),(864,36272091640008663774887976),(865,1085473625149415596),(866,1562766664964194318),(867,76473524208164645364777099),(868,100616455315609),(869,133605831188693),(870,133605831123122),(871,1508723469435748366),(872,1974494),(873,118211392749710),(875,3416445),(876,589330189051624734467613622470),(880,999913480378237063),(917,1089956880120168541),(928,14966579278),(932,195614173281016867888986054670),(936,136354073329754),(940,5801308950768048777652099260735520),(956,1982678),(969,16644980950),(970,113261912186958),(978,8929278042715825545322),(984,65289927314005407328051336),(987,105560699969583),(988,105564794134577),(989,1504264403250921542),(990,14832836817),(991,8781650092016033931406),(992,968358042658816138),(993,3383583),(994,2629919),(995,1445673074652561430),(996,1445681871819456550),(997,1117024659184681049),(998,10551947470165694996502),(999,783720354011013254),(1000,1585403418477559840),(1001,1292568830941724704),(1002,133606435258566),(1003,119311441690777),(1004,3383599),(1005,1585315452715278367),(1006,2892063),(1007,1589788262728384526),(1008,2892091),(1009,9150666055327558467782),(1010,8781623074816718921863),(1011,111610229284998),(1012,71939277598836844201033870),(1013,96217938935951),(1014,309519165923712734181814820878),(1015,11806425149669892284448),(1016,136353804828750),(1017,1058473470210654343),(1018,2031703),(1019,136355548889175),(1021,10551947470165694996494),(1022,10551947473466041819150),(1023,16644489303),(1024,16644751542),(1025,100617394946198),(1026,1094477525801844870),(1027,999917878961823894),(1028,1364608281359892494),(1029,1288059732078305294),(1030,2398342468351354470426),(1031,2398342472749937934367),(1032,1139543212648243404),(1033,1071984269831102639),(1034,136904768675993),(1035,1139547611231568050),(1036,2398292919958622093326),(1037,10604445729),(1038,3121505),(1039,8191322730618527359118),(1040,8191322730618527367321),(1041,3514721),(1042,2892097),(1043,176477790928928),(1044,132504104542368),(1045,139101174333608),(1046,12282380457),(1047,3121473),(1048,120407060603014),(1049,3383643),(1050,2892123),(1051,1067475719515660461),(1052,3416379),(1053,1288112510515535901),(1054,707150362641645626),(1055,3121499),(1056,414375150545666080),(1057,549698273850991244331344609422),(1058,9298028310144358809756),(1059,118211460325578),(1060,986406530055225478),(1061,9335038906177552965786),(1062,1071957328440713386),(1063,1094495120471548102),(1064,2398292928205429145614),(1065,120407194820742),(1066,172635338530842),(1067,138555109851260),(1068,122601586933790),(1069,136353267761230),(1070,117660630564928),(1071,138552827887740),(1072,100617260753046),(1073,9335052420824927125704),(1074,9150404803113427607606),(1075,8781582520427289559175),(1076,869293696008708268),(1077,4503157976597392033060930657566774),(1078,106114953126063),(1079,213310893555784),(1080,136353804664890),(1082,136351656951838),(1083,50476047530134692224565262),(1084,194068164771872),(1085,1121527162387898534),(1086,716150965162065966),(1087,102815008776326),(1088,500184299868763656465291255862),(1089,136355683762240),(1090,136352328237120),(1091,1139547611231699122),(1092,133606502391978),(1093,986406526632845459),(1094,1071957328440713358),(1095,3383631),(1096,2892111),(1097,3246987288378477903886),(1098,3416411),(1099,1753209),(1100,1135044010932404336),(1101,1139547611231748312),(1102,2744607),(1103,3210093800228508655630),(1104,1121524414682103894),(1105,132504440135849),(1106,911200039874571547719789625392),(1107,589326561757607511420547874950),(1108,12282405030),(1109,106115154452655),(1110,990912328639307915),(1111,127556637876399),(1112,100617059385486),(1113,8191291231261269811339),(1114,19647110820264355939139598),(1115,864776894657339423),(1116,116560246309013),(1117,66196252509633430609363084),(1118,14508844000472858901004302),(1120,1085498366644265136),(1121,3481969),(1122,389324238247498315707290765818194368397343),(1123,1135039063399211180),(1124,1414189110826229786),(1125,4827792908710909820252891741536394),(1126,76171219038350535755694252),(1127,70730351788228314701971594),(1128,209461327626272),(1129,968361341193633926),(1130,118208171532426),(1131,98967926169768),(1132,226503757856800),(1133,2398342472749937852442),(1134,8633918497494601515146),(1135,138555110105300),(1136,32340684347767820887670790),(1137,11142315338119445266446),(1138,932341339932188806),(1139,113811198722191),(1140,54407565543407564495143048),(1141,2398292928205697581070),(1142,986391134678106271),(1143,71939277558301695017074823),(1144,71939720181062681064751242),(1145,121508921090200),(1146,12550733981),(1147,10201276503),(1148,173177443909664),(1149,111611907031174),(1150,932333094467453063),(1151,1071985919098314891),(1152,71939757236704607076925582),(1153,1071985919098216587),(1154,8191345281055680061587),(1155,3481963),(1156,130853629173902),(1157,1071952929991499918),(1158,109411771653779054783848495),(1159,102266796662930),(1160,100617193595030),(1161,132506990543049),(1162,1753143),(1163,139101174399144),(1164,131945757810735),(1165,131953072807985),(1166,1711436585461702748),(1167,9298276039463032750258),(1168,1094495120404332698),(1169,13577366650333239574576),(1170,118211393175694),(1171,121510599155912),(1172,1080969475833340072),(1173,968389382498336903),(1174,117660227911738),(1175,136903694622889),(1176,16645005533),(1177,1094477526070509718),(1178,1094477526070542490),(1179,12953428128),(1180,8781582533071002132619),(1181,8043744272225300602907),(1182,977398780709625990),(1183,414379548592177184),(1184,37782916841612276182507549),(1185,8966135555399117086874),(1186,6235720160275852370055),(1187,999917328870744214),(1188,118209782145162),(1189,1135043461982658740),(1190,3357703755776613654550),(1191,999919527894032538),(1192,10551929440923711389721),(1193,1094498968359362743),(1194,27808651491856696322809878),(1195,130855911104678),(1196,157783878352922),(1197,139104597278893),(1198,70730351792736862400528588),(1199,15906275496),(1200,76171219038350535756062928),(1201,4169378540207890579470),(1202,13356005721448725102666),(1203,1121528814340014256),(1204,133603213631638),(1205,104576031414278396255133725),(1206,71937727887666724293689483),(1207,810744151671103634),(1208,157785824821280),(1209,3246987262537337356302),(1210,10551803340134145040406),(1211,118211594543254),(1212,1558314196654440474),(1213,932341341543014539),(1214,589326561757607511420547948702),(1215,8781650092566124912779),(1216,190771442155552),(1217,3394610785512663023642),(1218,986376289995956366),(1219,3246987288378746650656),(1220,3246987262537337356310),(1221,1657386792527921231),(1222,8966176068551893532811),(1223,1585333594590093344),(1224,1585333595462172697),(1225,228704593313824),(1226,71939757254709658328088714),(1228,1089973376687440041),(1229,10588723864724345978906),(1230,160949132097932079029763121166),(1231,94904624852840169098043423),(1232,1657452763560935472),(1233,1058459725509836934),(1234,238048629948448),(1235,1022605575950266458566918889514),(1236,8966117539351138852999),(1237,13577312604387052888111),(1238,190771442090016),(1239,10551929453568162258970),(1240,116010759110803),(1241,16711876777),(1243,1121529913046130869),(1244,37783212016548400826384464),(1245,139101174423702),(1246,8781695138458473447624),(1247,1071980970021150855),(1249,136905574195416),(1250,1139547611231781084),(1251,864776896603971648),(1252,1121529911972389045),(1253,12765561280205473407007),(1254,614085362801592058547415859383),(1255,76171477315273469722001586),(1256,9298276039463033012434),(1257,36272091640008665385730100),(1258,1117021360649748569),(1259,2031671),(1260,8191340772507713495179),(1261,71939794188743398680805580),(1262,1085473625149415592),(1263,98416425255046),(1264,118761685926095),(1265,136905372827856),(1266,1076448282543308939),(1267,827009236169709322316370542671),(1268,96718234826095207838384153),(1269,12282380423),(1270,9150666055327558467655),(1271,1121529914053034197),(1272,67103500276667713489895563),(1273,104576695564619044209549341),(1274,1630433372470599754),(1275,119861331779735),(1276,9003105606939157643476),(1277,133597307232307),(1278,1053937981860438159),(1279,9187451394953929654320),(1280,126039482614154373628649498),(1281,134156726722611),(1282,136904835498156),(1283,981886983818403975),(1284,133602944999571),(1285,9298280541963685699792),(1286,12282150963),(1287,549711574064378538040958828682),(1288,999917328870596743),(1289,71939646533719417836322950),(1290,136905372377202),(1291,1491031),(1293,76171182144862937690120394),(1294,999917878962077719),(1296,198467486580808),(1297,824242854582960266),(1298,65289373713508319360090246),(1299,12953387165),(1300,85772107784223),(1301,1657421977235554384),(1302,1080970025119318176),(1303,86871888822305),(1304,229256563949676),(1305,13577366650333239771216),(1306,16712106225),(1307,1094492919233421465),(1308,34155991687204313848217632),(1309,12765709898993713274909),(1310,999917328870269063),(1311,414379548592177181),(1312,34457559077345613390143506),(1313,12765628834750780817487),(1314,100957333602311148436799560),(1315,235851418894416),(1316,1472716112021020682),(1317,972895731106177177),(1318,139103053611165),(1319,34156102417220997934006304),(1320,175926222979097),(1321,14020088509751939129436),(1322,8377184876975509462031282068906058),(1323,73148203422957272563351750),(1324,132506319511753),(1325,1121527164267323593),(1326,1094507216374522057),(1327,1117005967486820430),(1328,128107668996300),(1329,133606502392010),(1330,1139544311555875029),(1331,12282306710),(1332,116009685147786),(1333,139099765014685),(1334,1085496717980590253),(1335,999917878962176201),(1336,209463139827744),(1337,563013731270459424),(1338,176477790994464),(1339,9298276039463033086162),(1340,100617260548231),(1341,8670969634721742667915),(1343,1504313881341321230),(1344,549707643542602090121847193734),(1345,130857051955366),(1346,8966180598542350631118),(1347,999917878961684615),(1348,3394561215127013769238),(1349,118207768879242),(1350,100615985520787),(1351,133603213631654),(1352,139100771745960),(1353,10588913033502559690766),(1354,16980074664),(1355,121510733349021),(1356,999917878961758343),(1357,6774587278111916776881606179225670),(1358,4427691501835755520040),(1359,563009332418183197),(1360,8781695138456325701800),(1361,1139544862318362829),(1362,12282224775),(1363,1121518367435989142),(1364,16712106073),(1365,1925342),(1366,136903762043084),(1367,136904365957321),(1368,999917878961954951),(1369,119861130215514),(1370,136903761952921),(1371,16175161566),(1372,16712081624),(1373,139104932921525),(1374,130855172120675),(1375,12765628834200219279389),(1376,1121514519010926745),(1378,136905372663977),(1379,15237573616967099367498),(1380,133055269535772),(1381,842273747645841542),(1383,102816619528342),(1384,1589821252104175642),(1385,977398780709626007),(1386,1085498367650693293),(1387,94908720584037112887296050),(1388,136905506881717),(1389,4612208486566060294176),(1390,127557711364185),(1391,1067475172176052429),(1392,9335174031209609765079),(1393,1121529913650372809),(1394,343044506874809030207643623764696435523615),(1395,8191340771957957787802),(1396,13577366650333239771215),(1397,1121529911972421813),(1398,76171514199768713013887148),(1399,127558517186767),(1400,106696853868663160093237298),(1401,71939277558301698439864459),(1402,1288112508703596558),(1405,179775788908616),(1406,16980123816),(1407,995415378108162204),(1408,1842034374364004401),(1409,1094505567106973869),(1410,10552217703737335218207),(1411,9335173999871112151209),(1412,120409073868934),(1413,15975290227836303171606),(1414,8966117537701804040339),(1415,1121529913046376658),(1416,1121529913046393045),(1417,76171219038350535755956427),(1418,1121528812796502221),(1419,8670969628123868012742),(1420,14631010397),(1421,139104932995265),(1422,1094477525197996179),(1423,133605830336563),(1424,202865801560096),(1425,4169450606598625550368),(1426,1071984268556034183),(1427,1089990971155439762),(1428,972895730904678534),(1429,118211392790675),(1430,9150666055327558607046),(1431,1094492920843780243),(1432,130306356682952),(1433,16712106153),(1434,4169432585602442068000),(1435,999899733328912531),(1436,10469515297),(1437,2535566147130843000300927109513230),(1438,626472924403076050965243756749),(1439,94568470143117),(1440,12953542824),(1441,1135041812513890484),(1442,1135044011537268916),(1444,8191327264457945694343),(1445,4612095894376352710688),(1446,1094505567106973866),(1447,4612095889978306199584),(1448,71939277589826895562850446),(1449,66526628028441),(1450,1747432393037717551),(1452,409875948964806685),(1453,1441187618443493401),(1454,1819489987075645487),(1455,133605831155925),(1456,27808651554918638796890143),(1457,133606435135701),(1458,8892402596458196713614),(1459,71939277553795349765021835),(1460,981904030141407378),(1461,98967791960231),(1462,1071984269831037097),(1463,1589821252104241226),(1464,3394610785512663367712),(1465,4169360520861242884110),(1466,1121529913046163637),(1467,96768768688297),(1468,1085498367919390893),(1469,11585037213481465929757),(1470,10551947455322220896270),(1471,194076687597600),(1472,9335052420824927109274),(1473,1414189110826254383),(1474,8191327264457341853834),(1475,114912791191752),(1476,1094495120403939478),(1477,1135012671227568284),(1478,8966135548799832473746),(1479,130304208887976),(1480,1094498968963571890),(1481,73450582456316567458594962),(1482,12282355862),(1483,8892402627794479456427),(1484,8781668101465398689926),(1485,981868287690809377),(1486,12765628834200420605963),(1487,71939425163776185630834822),(1488,58491143576035042996049501546143670304),(1489,8191322730618527391891),(1490,124259244040358),(1491,8781636581217151434894),(1492,118211728736455),(1493,8338896709048270700678),(1494,37783101309035418944249882),(1495,10470228001),(1496,1071984269093101734),(1497,16443654365),(1499,130857051480199),(1500,999917878962102422),(1501,119311173255368),(1502,100616455315594),(1503,8191178615430451511449),(1504,1121528814340161702),(1505,193528878202912),(1506,1504264403250921486),(1507,113260301246479),(1508,1914091971288039472),(1509,7600896314770914394139),(1510,8855274911783164182555),(1511,7600923311624432263215),(1512,111228776327857510518947887),(1513,7600923336362504347663),(1514,1121530462466654360),(1515,102816283992218),(1516,8781668110263102259334),(1517,1094505567106941094),(1518,1094505567107219622),(1519,71937949244090909535092874),(1520,9335124487216131694765),(1521,1139539913509036205),(1523,1116978479696125980),(1524,1117012564556595289),(1525,106114953052317),(1526,837755298839748666),(1529,12322906976431257542726),(1530,12322906976431257542670),(1531,71032730812578761746538634),(1532,1135043455740772441),(1533,136351656935452),(1534,138553096110173),(1535,986406529988247702),(1536,6530908598401405993108),(1537,6899802946929194852494),(1538,8781519472781620985998),(1539,8633787863964255625246),(1540,130854166069423),(1541,1004399485672153223),(1542,8781654582419776725158),(1543,1085466478122492072),(1544,132503232192687),(1545,222659493994568),(1546,1585329197416046624),(1547,589330187723269991831885406374),(1548,136905372827824),(1549,12765628834750780792858),(1551,9187460452737296728210),(1552,13355929156955920621615),(1553,1135026963468754974),(1554,133606435135689),(1555,1121527164266995881),(1557,1818831),(1559,117657945710681),(1560,106114617516192),(1561,134704335896755),(1562,136353804386393),(1563,9298212923638247186507),(1564,963883580156223566),(1565,134702456807590),(1566,1053925882802675799),(1567,1071953480082833547),(1568,1089973376687440038),(1569,15772401839),(1570,1085495615516033054),(1571,1071984816164249742),(1572,76171514199768713148104873),(1573,1818799),(1574,9298158927726081425501),(1575,4427691501835755520039),(1576,10603733025),(1578,1080977172481056822),(1579,7600878300365559554063),(1581,1585329197147611168),(1582,414375150545666077),(1583,8006850813222993854616),(1584,119311374590104),(1585,12886196257),(1586,9187563984943204278304),(1587,1134993977985957921),(1588,14967037982),(1589,8781708645408594673806),(1590,199567535177760),(1591,1932112965524520989),(1592,71939831077705953421156518),(1593,76170222544806106964295712),(1594,12282405014),(1595,12282093703),(1596,229265086775388),(1597,8191075032089131860107),(1598,1117015313335664729),(1599,15973703839),(1600,71939794188743396533059756),(1601,1099011915781652647),(1602,8929061901823508881577),(1603,16712007861),(1604,1121523862846480534),(1606,12765628834200420999194),(1607,13355924648408021327914),(1608,8043492070650799120522),(1609,71938687118358557056286871),(1610,6715326496793754263686),(1611,8781442908838572474502),(1612,118209782366361),(1613,15237492540077366697998),(1614,133603213631657),(1615,1135041812513841332),(1616,1099011914909573335),(1617,15089576277628300705802),(1618,8191345281055143190685),(1619,1094505567106998442),(1620,6899906535768945041562),(1621,129758144315562),(1622,133603213631623),(1623,34155253821948813988233265),(1624,106115422912680),(1625,8781492450084345192587),(1626,8781474434036232470663),(1627,1071952930192801931),(1629,1058470170803429546),(1630,100615113007242),(1631,76171182144862937689759914),(1632,12282380463),(1633,68612701957576669935296554),(1634,15973703895),(1635,1135044011536842921),(1636,118209782341791),(1637,1121528813333438615),(1638,8633760842366491402264),(1639,102816418168989),(1640,100617059377302),(1641,1135043456009175133),(1643,981870484633411611),(1644,86446239585456102966550542),(1645,75264524673635162472693928),(1646,4746623636261903210980570399236110),(1647,139104933011688),(1648,128655343083563),(1649,264946977058585753522872246294),(1650,963870386016215063),(1651,10551929455767118389273),(1652,16644980918),(1653,711654509138894875),(1655,827014676003959742973000204302),(1656,117661569540174),(1657,136355683467292),(1658,2031731),(1659,2031858),(1660,132506722255014),(1661,34155548960833047976206358),(1662,12322780866295170981919),(1663,1071952930192834726),(1664,8191075032088930541703),(1665,1441214007527989280),(1666,1441187618577702937),(1668,1621361843598065703),(1669,23878056036510077672480790),(1670,1562817797959811164),(1672,1080969475362529327),(1673,837769598330101899),(1674,1099011913835569335),(1675,175929981149209),(1676,224308761436232),(1677,2398342472200047943722),(1678,12282175623),(1679,837770148085809267),(1680,563012632228634696),(1681,73450582469829566572069018),(1682,16711753881),(1683,1288112508703596570),(1684,842273747176325286),(1685,8855491110951476633678),(1686,1472739204919623729),(1687,8781582520977380950155),(1688,1135020366264770638),(1689,10551893420373096783898),(1690,1121529913650045097),(1691,1135024764043100249),(1692,623997044324505298113033273515),(1694,8966135553199758000274),(1695,1071952928111468587),(1696,106394622792077814752993312),(1697,1071953480082833423),(1698,16175055023),(1699,589330187723269991831885389990),(1700,1855545175058276384),(1701,927827290380312609),(1702,128105185681579),(1703,128104380047494),(1704,1135043460169924701),(1705,264946977058585738679398146062),(1706,1558295504352665629),(1707,10551803340134145040398),(1708,1135035763588415581),(1709,106114684543129),(1710,139104933011625),(1711,8892402621749917253808),(1712,950361788171845811),(1714,7896026205551489368087),(1715,133056477839526),(1716,1292559484488859662),(1717,15385679000908801204255),(1718,104576031414278396255363103),(1719,8781713157803979694253),(1720,55311713847557114474790943),(1722,8707921672963121168558),(1723,86441553765684210439553055),(1724,8929061901823508865193),(1727,3246987262537337323534),(1728,76169411027718040785748122),(1729,1004389584362397711),(1731,14630756445),(1732,76171514199768710396608681),(1734,14966579290),(1735,16712081581),(1736,16643727447),(1737,1982551),(1739,16912711773),(1740,1121524412534620214),(1742,16106790991),(1743,16107814993),(1744,10470006877),(1745,83567246254135),(1748,1094477526070624428),(1751,10551893420373096783894),(1752,86441406191725022686732313),(1753,14966972446),(1754,3948013102772724670478),(1755,3394610784961363705887),(1758,1491059),(1759,1491065),(1760,2031798),(1762,72542633213039198586929184),(1765,12765709907790410670106),(1766,16913219677),(1767,1585405621929902112),(1768,1855621599572131872),(1770,12282150951),(1772,34155991741255206562029600),(1773,134702188167317),(1775,8855419025868774957083),(1776,13023910258534722691104),(1777,34155548960842945191600160),(1778,3948013102773798428701),(1779,138555109589116),(1780,708167596529302829303235035183),(1781,1753270),(1782,139104933011649),(1783,14967070750),(1784,2031830),(1786,9150639005135377129515),(1789,10469253151),(1790,777501304934935369576520441903),(1791,8892402629997260775591),(1792,8043708243427744768027),(1794,14967038030),(1795,133605830860978),(1796,981871590655615111),(1797,1121493075581009959),(1799,777501306706093033125370069039),(1800,8228216246803560079508),(1803,10604478497),(1805,8855491099955487432747),(1806,623994323982922476310088769550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572373,get4 s2572373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d443918b7b0f1d 0xf0e70785a110e2 0x1bb40f286870e4d 0x2b645b489c889f3) (w 0xaea2c0c4a70946 0x222427cc6ed09f2 0x5c4150825b0dea 0x85c10e821305fa)) (q (w 0x128c5048581035e 0x1806695878a8b03 0x32fc70d854f166a 0xbf411b82290442) (w 0x17040b884e1098e 0x22a41448c750362 0x128c0e48bfd0bb6 0x13e2114c0a50952))) (q (q (w 0x5c415086f504b6 0x87426382fd1aea 0x6bc6208b45042e 0x17d446185810452) (w 0x12c4349868d0c5e 0xd8c0e48bfd043e 0x173a114c0a50946 0x15fc27cc68b0dae)) (q (w 0x30e469b85c31742 0x87c00d8229085a 0x128c0e48bfd094e 0x8a605284a906c6) (w 0x5c42c0c2cb159d 0x8a65a0822882e3 0x1a4c2fa8af115ad 0x24ec2d08e0e8d0f)))) (q (q (q (w 0x96c69e8a01097e 0x17d43458a090d0e 0x1d4442b88710d26 0x129c3c984a3094e) (w 0x7245fe82290cfa 0xd8c05284a90946 0x8a65a0821f0036 0x5c60d3817105f9)) (q (w 0xbb40b88da90f25 0x72411481ab0352 0x2eba0b8c0a5094e 0x5c410f801b144e) (w 0x8a63fb87908393 0x5c40bf814d0391 0x176c05284a70952 0x1e2c69585d0814b))) (q (q (w 0x1a4405286ee829b 0xd045818774814b 0x29436841718676 0x367c6bf41c985e2) (w 0x30ac0e48363978e 0x29421a80b30312 0x256c415468785e2 0x16345ea86918b1a)) (q (w 0x1e76166819c8e73 0x2aaa3fbc25305fa 0x19f23fcc2f1014a 0x42c23981650fba) (w 0x289c63947dd88ce 0x1e3c3c88511075a 0x15f2415c7970efe 0x181a42bc29f09a2))))) (q (q (q (q (w 0x132442748738986 0x135421548bf8b8e 0x106426d493b854a 0x22fc2de829b132f) (w 0xf3c42b88731942 0x1f763ee8470917f 0x348a4dac42d06c5 0x26d44278311099e)) (q (w 0x277c3ee8353008e 0x24ec05588bf10ae 0x20ac1e787dd9422 0x270617880a50bba) (w 0x5a40b280611795 0x1b443fc89c09413 0x29407681890d0e 0xf3c37949c185e2))) (q (q (w 0xbb40a9815d08d6 0x6a40d5825305fa 0x286634386f282a7 0x2941e787dd0bb9) (w 0x27040a98a1905e2 0x62407682f1014a 0xbc40528c2b0d0e 0x1e3c55b879082a7)) (q (w 0x22543448c1b182a 0x11e46bb860d0f86 0x1e5c3b1877f0236 0x1f346f4477f8f1a) (w 0x1e3634986150eb2 0x19f23eec2df0339 0x171a3c6cbfd0f1a 0xa7c4fb89c18996)))) (q (q (q (w 0x132c1524a198542 0x30cc2e185c10826 0x108a50cc5dd1432 0x265a50fc5c70992) (w 0x21cc2ba8a1f0b7a 0x286449d88570536 0x37343e848738bba 0x1a244c88e0e932f)) (q (w 0x2ff430687c31072 0x37a408d89829323 0x2ff44c888c50eb2 0x247a4c8c18901da) (w 0x29f614f84d11c0e 0x264453e826517d5 0x1a1c3bf8873077e 0x17740a987f90312))) (q (q (w 0x1e324c8c2f1014a 0x2ac13281af05be 0x21cc076893b10ae 0x54c0c486870efe) (w 0x2942ee85391322 0x1f7c4cb477f85e2 0x16f426b478d978e 0x26d44d948578846)) (q (w 0xbc405286d10f1a 0x1dfc0dd82a50156 0x54e0a9818901da 0x22c21c843d0ce9) (w 0x1a244cf845d0962 0x1f0c1b58839112a 0x1f344aa83710c1a 0xdae08d84790312)))))) (q (q (q (q (q (w 0x1dfe3b6811b0f41 0x1e3617880a51855 0x1f0c6e8415382a6 0x21cc3e686f490e7) (w 0x25561bd849490e7 0x1bd23efc0570fbd 0x2d024c8c16505de 0x54c416c26d105a)) (q (w 0x28b416d819c82a7 0x1b442658b45136b 0x87c17880a50bba 0x4343204a7d853e) (w 0x3b453e4ab7890a 0x28d44da4a7d82a6 0x25413a8285043e 0xa160a980ed14fa))) (q (q (w 0x33da395c72b0f65 0x672142c153050a 0x67651689b517d6 0x6723d9cc891689) (w 0x33dc10f87b309ca 0x6760768153050a 0x1dac3da80310e59 0x1ece2cf87aa850b)) (q (w 0x12c425a83ad1a61 0x29f60308b72936b 0x2b0e3b681e50f51 0x54c4ccc1ab1331) (w 0xeb46bf419d833a 0x132c5a24acd80c2 0xd8a56bc5dd0592 0x1e745164af18156)))) (q (q (q (w 0x724076819d043e 0x1ece3d987ac8f3b 0x1e4a57bc59f0f59 0x2ac2608363174a) (w 0x6ec6638acf1556 0x6a40d582f1014a 0x6240ce879d0fee 0x1bca3cec15301da)) (q (w 0xb242cd83f3143e 0xbc405285c30bba 0x29fc23647f7885a 0x18445f4883d0cde) (w 0x5a4239847919a6 0x1845fc82b919f6 0xbc4244a7f875a 0x121423c812117d2))) (q (q (w 0x185434481670cfa 0xc241c78673111e 0x2b405784250852 0x1841d68a7f0156) (w 0x30d43d68a5f1562 0xbc405287f717f2 0xae40a9818901da 0x1e7421f842d033a)) (q (w 0x10a2090c1c90d0e 0x1e3409041538626 0x15d445f89f68243 0x132c2618739054a) (w 0x163466f861f09da 0x2946158af0833b 0xf3c49d473985e2 0x1fde1a08a7c8f3b))))) (q (q (q (q (w 0x994424c1bb122d 0x1ce639c82a1054a 0x18431e811b0f01 0x1ce245fc16902ca) (w 0x24ee09081c90312 0x1094215832b08a1 0x19bc19f8a4494ff 0x18d4308886f0cc2)) (q (w 0xa9219fc1690b56 0xcfc0558661900e 0x1e9c52f8061075a 0xa2c0ce87cb186a) (w 0x2aac21685dd0abe 0x3b417880a51856 0x10fc21e84390312 0x72409086871276))) (q (q (w 0xc4c2a287e8867f 0x6bc3ee8a2c8d0f 0x3b410f899905ba 0xcfe0e48121067e) (w 0x23123eec99915f9 0x297c0308be91526 0x201e1888a1c8fd3 0xcfa462cbed0ec9)) (q (w 0x4863738121059e 0x233219fcc6f0c7d 0x6a4129893b89d2 0x2bc60ce85dc9527) (w 0x1b9257cc1210dc5 0x2ade37f86ed156e 0x2f34394833f1191 0x1ebc3b487a3144e)))) (q (q (q (w 0xa8430a883a867f 0xc4258825b0d26 0x1ea45138727090a 0x132c2ee483b8ece) (w 0x2d062c888a90b82 0xcfc41d8a27156d 0xbc405286d11556 0x9c20c893c956f)) (q (w 0x15bc61584db168f 0x13b4152829f0b82 0x37ea5abc1bb1366 0x2d041764b7b944e) (w 0x5fc17e8217144e 0x2d5c55b8b4196ae 0x1d625d0c2f1014a 0x326412d8c2b1706))) (q (q (w 0x1a4c30a85f50786 0x2e845138bfd0962 0x2945558af91076 0x1e7441543c385e2) (w 0x28246fe85a10156 0x26d434986150bea 0x1b44615833f144e 0x2e8441d83c30bba)) (q (w 0xcfe17880a51556 0xbf41298c2b06c5 0x2ac37182ed0336 0x6ac0d481bb054a) (w 0xbc40528121067e 0x1bf40698896867f 0x1b8c5bd81bb054a 0xcfe5d08121067e))))))) (q (q (q (q (q (q (w 0x139451a82891689 0xcfc4cc8ab686c7 0x27fc2248ac88787 0x1ca43938511046e) (w 0x5fc0c28c6705fa 0x7243718a270786 0x48419f89990ff2 0xf0c0c28cf28eb3)) (q (w 0xcfc4cc8759144e 0xf0e21b879e867f 0x77a014c0d30051 0x364437941df84b6) (w 0xb41418104886f 0x227c0ef427584ea 0x132c5e38d9f053e 0xbc405285dd1856))) (q (q (w 0x10b44d98a270b8e 0x2945a081c9067e 0x34c33041df85e2 0x1d640ef86f28eb3) (w 0xcfc21681210dc6 0x1bc20efc2f1014a 0x1bcc5e38d9f113e 0x133456083bd12fa)) (q (w 0xa24620859b0996 0x87c17880a516f6 0x26cc37185c70b86 0x4840e4833f085a) (w 0xb43d841df83be 0x6ec01483110336 0x109415284290796 0x1b8c37980d31562)))) (q (q (q (w 0x29421686fd0866 0x77c19f812105e2 0xc4404e82748053 0x32645588429084a) (w 0x1b8c21986f301a6 0xa44cc842d0dfa 0xbc4052833f03be 0x14443d240298242)) (q (w 0x34c51b880283bf 0xa601486e684eb 0x294578433f85c6 0x213a219c02905e2) (w 0x59c3f486110666 0x10b43858061075a 0x2aac39c85450e22 0x43451485a10e1a))) (q (q (w 0x1c1c381833f0e02 0x2942ee81c90e26 0x10cc38a802905e2 0x1f7401441218242) (w 0x121c34841218242 0x130c225844913f2 0x187c2c684ed09d6 0x177437e833399be)) (q (w 0xa409082f1014a 0x7944ac81668867 0x1fc43c782fb00c2 0x28dc42482a485f7) (w 0xbec438444b81a6 0xcfc3fc8c2b0896 0xa417880a50242 0xbee21985a10b5a))))) (q (q (q (q (w 0x61449b82750e45 0xcfc2d082fb02fe 0x227a090c4330242 0x1eac3c38061075a) (w 0x4843ee42758b4a 0x1bf2014c6e70052 0x1602090c82d06c6 0xa4166827515ca)) (q (w 0x48417880a51856 0x4860148af9105a 0xb2416581a7035d 0x4840bf86fd05fa) (w 0x134448f41218052 0x9b454785dd0592 0xa409085ad19ee 0xa416782f1014a))) (q (q (w 0xf3c50c40298dce 0x69e1d983a08243 0x9d6669859f0e55 0x367c11b8aab1c39) (w 0x4940bc80571856 0x28b40dd82fd177a 0xa40cb821f0392 0x1be217dc2f1014a)) (q (w 0x1bdc37f8da1123a 0x367c25a868b0dae 0x1c4c21a8790867f 0x313427c84b286c7) (w 0xa7c1528c3302d6 0x29469b8add0996 0x10ce2bf802905e2 0x170c2198121143d)))) (q (q (q (w 0x30ac6cf833f085a 0xbec5d78aab0bba 0xbc40528b57145a 0x1e6a090c21f0392) (w 0x30f43c74433923a 0x30d406f86608897 0x1e3419f84d1885a 0x2aac0e480290242)) (q (w 0xbec5d782f1014a 0x1c1c21a87628243 0xcfe2888a9e85f7 0xb6c17e8c851459) (w 0x724014821f032e 0x321c5a244f98242 0x24742b287aa8cc3 0x1b5c37b85cf1706))) (q (q (w 0x12c4349868b0bea 0x1b9437f86ed090a 0x1b8c21a86f28acb 0x13341f988570d23) (w 0xa24620859b0996 0x19842b2842d0b86 0x13045d782f1014a 0x4840e484f90ff2)) (q (w 0x1bf40ef85d08997 0x12c434586d70b9e 0x1bfc5d787b304ea 0xbc405284cb09a2) (w 0x48427c87f90052 0x7145de41218392 0x2cdc65e41c98012 0x77e0bb817b007e)))))) (q (q (q (q (q (w 0x29409081990196 0x2e22090c02905e2 0x94456a42758276 0x1d459580088997) (w 0x37c0bb817b007e 0x13e6032817c89a3 0x34422b2c49f1351 0x14fc5a6459b843e)) (q (w 0x2d614580b48cc3 0x2402391c53f1605 0x151c409472b8942 0x1d662a488668e73) (w 0xfea3b1c1631b05 0x6ac66343fb89da 0x1e362a38c088f0f 0x1a1a3cec5db1819))) (q (q (w 0x6140184687894a 0x1e9658d8d888063 0x207a3d5c4bf0ae9 0x1ece0cc87b1894e) (w 0x1caa3eec1971309 0x14e466d472b8a82 0x1fc60d58b068fd3 0x9ea3fcc1851299)) (q (w 0x6140a3427b8322 0xeee18183ba828f 0xb2c3c38ad71a51 0xbc40528121105a) (w 0x48441687929007 0x306c37b48039006 0xa406f85809027 0x1bca090c8030242)))) (q (q (q (w 0xccc0ce45818b4a 0x2943bc85dd1be2 0x26ea0cec12105e2 0x4840ce802901be) (w 0x77e06f81de833b 0x23f20e4cb370391 0x444397433381b6 0x200e1a08ac68e5f)) (q (w 0x1ba240fc1110c81 0x151c27a482b8a8e 0x254072482d8382 0x21263c686e89077) (w 0x12c2283c5430a0d 0x30fc312485788f2 0x189645581c10a8e 0x35e2433c3091439))) (q (q (w 0x27940a5489f8356 0xf3c233490182ee 0x253623e8a00926f 0x207a4bec10d0579) (w 0x1cf438c873b08fa 0x674374481f8e66 0x2666267842a833b 0x1cfa4d4cc4b0339)) (q (w 0x2ee4183481f903e 0x26ee5378306936b 0x2c124f2c24b0f19 0x20e446449ff8c2a) (w 0x1e42504c11b0c1a 0x96c4cf47918b4a 0x286660b822e933f 0x305450ec8351835))))) (q (q (q (q (w 0x306a50fc11108f6 0x28246bb4a298222 0x3ec0b68734945b 0x1d7c0c9870681f7) (w 0x11e4538811694df 0x2ade1d68bf2953f 0xb1c560c1e111d5 0x1f263e482f6958f)) (q (w 0x154a564c64d0fdd 0x16d45644ad59642 0x8fc25a8ad50d26 0x154c2f887ee9593) (w 0x2b5e11f85b30b6e 0x29fa45bc8b70e69 0xf1c06083df01da 0x17ac00086790bfa))) (q (q (w 0x1f343fd800d010a 0x260c34983bf0c2a 0x1a12000c11b0962 0x46c22e80c1934a) (w 0xf7e2a483a481db 0x16d617c85b50aa5 0x1dca2fec3cb0af1 0x62c38c4679938e)) (q (w 0x1cda45bc8b70322 0x1dba4d2c76f0316 0x271e3ba8773191a 0xcde081833701fd) (w 0x18ca53fc2e9057d 0xf542be4add80c6 0x6545df43d584de 0x4060cf810095cb)))) (q (q (q (w 0xe92578c04915e5 0x11e42d84af38a76 0x1ee03d800895f3 0xe6a4d8c09d1361) (w 0x121438f4b038766 0x26c2be4b058efa 0x64c3714b078132 0x1cf460d87369643)) (q (w 0x2cde36584949657 0x36ba59ccb390ddd 0x283415e4b418156 0x15244784a0d8c7e) (w 0x24aa5a6c1bf00da 0xc56002831507b6 0xa8e5d285730545 0xb1a27cc13b09f1))) (q (q (w 0x164c2fe492b83ea 0x17f6436896c8b27 0x25b613783d30af9 0xf66003814107b1) (w 0x1f9a5abc35308cd 0x5042364b7b87a2 0x25fc236435386a6 0xf44482497f86b2)) (q (w 0x2d5e5ab895c920b 0x11a6478804508d1 0xf625d0c0b10e21 0x2d46b24bb586b2) (w 0xf601e8052816b 0x23f2029c0d70769 0x4ec53d43b58192 0xed61da800894f7)))))))) (q (q (q (q (q (q (q (w 0x31225d4cba9109d 0x1fa42728cf903a6 0x2ee608582bc8fd3 0x23f600480dd11f9) (w 0x1d5a158c2b10e99 0x19063ae87550c82 0x1ea43c58c1b0f41 0x1cbe39787a0977b)) (q (w 0xafa1afc37706bd 0x10cc3cc48f991f2 0x22545de845d0867 0x31c42ad4bcd8dae) (w 0x2fb603988f097cb 0x81c33b81cf0c2d 0xf8c1e382f704fa 0x10a2103c2f50b9e))) (q (q (w 0x2502011c023003e 0x1dd43b7877d0a22 0x185e3bb871f0ee6 0x2f3415e808b040d) (w 0x168c3d3408b857e 0x2f3608d845c9283 0x25525f7c7cd0cfe 0xeec24a4bf18776)) (q (w 0x302657c86fc97f3 0x1bdc1a089cb1889 0x1bd43e886891066 0x30360588ce28fa3) (w 0x1dca60bc18b0ee9 0x25043aa4c1d8316 0xa4404182609283 0xaf40e7824104ee)))) (q (q (q (w 0x17d417b82f50f9a 0x53436f864d0c2a 0x1e143c0876f0236 0x307439d42618e6e) (w 0x307660b873c84ef 0x20cc36a891d06fd 0xd0467585029853 0x31060c38700985b)) (q (w 0xd04622c1110a05 0x2e6e5cd87729893 0x2d2c3bb83ad096d 0xf8c28b86c0896f) (w 0xbd408b85d1039e 0x24743bb43e384fa 0xd0422c84b707c6 0x1a2441986930c9a))) (q (q (w 0xf8e258868b0dae 0xeb425bca470db9 0x982523c79b0866 0x2be439a4261934a) (w 0x20cc1a083e31396 0x81a5a5c4b10d12 0x1f345e682bf010a 0x2d2c39e87750236)) (q (w 0x18542fa88330dae 0x1a4c344868b0c9a 0x12dc48e42078962 0x12de0c5873f075a) (w 0x1ddc39a83ad16c1 0x81c60e8341096e 0x26a44a04207948e 0x1e6c6b6873e896f))))) (q (q (q (q (w 0x2d860f28c2c9697 0x307668280b10f8d 0x1252626c8551401 0x1772629c3010606) (w 0x116262cc539094e 0x7945c1850113f6 0x1a8441986390682 0x319e2c889c293f7)) (q (w 0x240ca8125177d 0x2dc421f8ab10e12 0x221406f8425077e 0x1dcc1a0877b094e) (w 0x31ce2d8878898df 0x1bbc642c5b10df9 0x2fc42398a0b18c6 0x328633f8c1a9917))) (q (q (w 0x2cda65ccc591915 0x2cde54284bf0702 0xff42fa88550af1 0x174424a86df07e2) (w 0x2156239850f0702 0x191432386391899 0x156c11b82f7189b 0x2fc4373811b10aa)) (q (w 0x32e429b8c5908e6 0x1bd43778c5918c6 0x1a561bd86948a6f 0x21560e08ab1192d) (w 0x70434a8bf917c9 0x29de25c8a7697cb 0x255650589ef12a9 0x484374824f17c9)))) (q (q (q (w 0xae437e85a30dd6 0x14dc4aa8be58a72 0x173a29bc6ff166e 0x1d3a4aac2bd163e) (w 0x129c2d1817f03be 0x157c130878918e6 0x223c1848bf2963f 0x24741df86d50846)) (q (w 0x25045fcc3ad0bee 0x5fc6044c5986fe 0x129c62c84a703be 0x30a46b64c0988e6) (w 0x26e2614c8751282 0xeb44dcc5af0b66 0x1cf439f87430a22 0x16c43458d4098e7))) (q (q (w 0x81c6398d6b0316 0x157c2008b1f1812 0x5fc6374c0988e6 0x31be253805303be) (w 0x144463789b9040d 0x1dec3ba8885075a 0x1004604876f0eee 0x26e624c855f08e6)) (q (w 0x1b6c46185b315d1 0x10cc3cf8799148e 0x11cc4dc87810f36 0x189437449b98a6e) (w 0x189642d81218242 0x482604c9a918b1 0xae43128c290572 0x11cc3128c09094e)))))) (q (q (q (q (q (w 0x1bd44dc85370572 0x13ac2e34121966e 0x26e662586e88c4b 0x116c1f383ab13a5) (w 0x152604c34107c6 0x30240bf87eb1086 0x14542bf8579077e 0x173c48e825b04f2)) (q (w 0x1b5437482bd0ba2 0x1a1441981e50bea 0x157c1a08c1b0a06 0x1a2c2fa808a9087) (w 0x305440e8c150d26 0x207642186f68117 0x116425983ab0ce9 0x191432588331046))) (q (q (w 0x9f40e786c09087 0xf9c42182f505ee 0x145428b834107c6 0x29021f3c5d10b9e) (w 0x208c22c84b307c2 0xf9c36a86dd1066 0x1521f3c34107c6 0x10041f3817f1042)) (q (w 0x12e45c64515894e 0x1a84212896501be 0x24742fb86d5077e 0xae42af83410a2a) (w 0x47437b84a700a6 0x129c029881d0216 0x1ddc5fc87748a2b 0x16b425386f10a2a)))) (q (q (q (w 0x17d404182bc8a2b 0x1a1430687cd07ce 0x2d2c08d8d6b0316 0xf9e3bb855f0e7e) (w 0x22a28bc40117f2 0x1cf408d818b189a 0x22e2af87a30eea 0x13ec57483091579)) (q (w 0x223c35088c317e6 0x14441d686d50db6 0xf9c36dc341123a 0x98404585170bb6) (w 0x100424c8b370a2a 0x16b429b855f08e6 0x343460d408b8242 0x129c54c42618a22))) (q (q (w 0x14566b5860c87cf 0x145e2df84c50ae9 0x15da1b5c0b106d5 0x1a1425c85f5133e) (w 0x46c1a08c1b0d4a 0x6240588cfa8a6f 0x1b76603873e8d4b 0x2faa409c11b1025)) (q (w 0x26cc24c85c30b22 0x1ba2045c1210116 0x24bc17e412180c2 0x22e04586f4903b) (w 0x20860c589ad1395 0x2082045c08b0dfd 0x60c62048438682 0x267e4d4885a925f))))) (q (q (q (q (w 0x11cc3b786d1163d 0x8fc35849ad966e 0x22144a08a41875a 0x6540ef86e906fe) (w 0x26b436882071896 0x10b42af84730802 0xfdc2288b370932 0x29c20efc08b18a6)) (q (w 0x1dbc385814d0326 0x27ec07c8054935b 0x2d3a07cc55f07c6 0xeb43ba823f0326) (w 0x26e407c87a30e22 0x112450589ad148e 0x11cc59b81df0b5a 0xfdc24a837b085a))) (q (q (w 0x35ac4c940f98116 0x77e3c08737134a 0x5ea1f1ca430e79 0x55606f863302aa) (w 0x117400483bf1479 0xeb4368837e892b 0x12544198689095e 0x48c37a89a910b6)) (q (w 0x3340bb810b024a 0x3e224ac19b0f66 0x2f9407c4993933e 0x12544d489931852) (w 0x3e462983f708a2 0x11cc045842d0932 0x20a451344958dea 0x2436288890c9327)))) (q (q (q (w 0x12bc34486a10dee 0x177437c882b075a 0x11cc0cb86f11326 0x18543fd86e69327) (w 0x1ba42588bc70d26 0x267e2398d451036 0x1e8c39f836b0ead 0x1a9439e436b8e26)) (q (w 0x1a8448687110eaa 0xdac1d684af0d12 0xdae2af8c4b0dd2 0x267c1b580291371) (w 0x11cc20089930de2 0x1bd42248499085a 0xa607c808b092a 0x3e63c083ad0f35))) (q (q (w 0x81a014cb370051 0x11cc20081df1916 0xa4253842d0abe 0x30c40d7436b8116) (w 0x12560cd82db05be 0x6c24a8b3706d5 0xa4629849908a2 0x15d21b5c08b07ee)) (q (w 0x81c0ef490d8b7a 0x2d2c3d141df8abe 0x264e1a08964840f 0x1cfc3ab81891819) (w 0x1cf24cfc7130f46 0x1a2441988130db6 0x176c4cf83ad095e 0x267e5ca86e89027))))))) (q (q (q (q (q (q (w 0x1bd41788813014a 0x282c0ef86f1082e 0x1004239842d0f7a 0xa4253836b0892) (w 0xa637f8b370116 0x22e0c589811395 0x63415b81e511f1 0x3804390870b0f06)) (q (w 0x1cda0c6c76f0f12 0x35520efc78117de 0xafc1df863f0d06 0x1e0c0c681e51496) (w 0x6363c08e010e42 0x7fc5fd8a291281 0x6445fd436b9066 0x1144584813910a))) (q (q (w 0x21f442d8add11f3 0xf9c0c680090dd2 0x2fec50f8940831b 0x2b5c564487d86fe) (w 0x317439687291303 0x287c3bb49ad9b3e 0x26b4514c7750e3e 0x63462586e90b36)) (q (w 0x8fc4dc49ad80a6 0x1c943cd83ad18ba 0x14c0c689ad0ee6 0xf9c62584d0831b) (w 0x6340bf881307cf 0x216a0c6c6d108e6 0x2934188842901be 0x305452a8688935b)))) (q (q (q (w 0x290e1bf89410682 0x37c21483111499 0x1c52523c4731486 0x3344328a4b8b46) (w 0x12bc3dd83090852 0x295434086890cde 0xeb41a0819308b2 0xf9c1bf88851282)) (q (w 0xefc2398a4702fe 0x26b424984911376 0x10a406f81fe87cf 0x1b441f38a4d0622) (w 0x23620c6c029031a 0xf9e442836b07d2 0xefc00085b701d9 0x34c0048425005e))) (q (q (w 0x168c3858ab1161a 0x1cdc4d28b5310b6 0x157c200876f0f12 0x1e9c5a987108003) (w 0x19f434488331836 0x1eb42db82f481db 0x20cc3268689182a 0xefc22e89830d0a)) (q (w 0x28a407680d3084a 0x22dc0008ceb10fa 0x2ac50681fe8003 0xeb460a8a891046) (w 0x1e0439d879b19ae 0x11cc36888b70002 0x201c5264001831a 0xf8a0efc47303be))))) (q (q (q (q (w 0x34c4da43e3979a 0xf8c41986890cfa 0x26ec1df81df1486 0x11cc01484930922) (w 0x21d40c5888483bf 0x2934188842901a6 0x63401481df01f6 0x2152000c6d10002)) (q (w 0x8dc11f86e90a8e 0x19344618b0d0b6a 0x3054349868d03fe 0x1dcc3cd8277075a) (w 0x1b4400087810f3e 0x3362000c473031a 0x6bc2f982491a86 0x34c0e08cd1141a))) (q (q (w 0x2d4c385801b146e 0x1dbc3c4873710b6 0x28320c6c4a70bb6 0x2d4c341870301a6) (w 0x1d0c39e88751836 0xbda0efcceb0e6a 0x6c61680571a7e 0xdac1f38db50c8a)) (q (w 0x176c5fd88851282 0x28b4055899e87c7 0x77c1f186f719c6 0x129c6758473031a) (w 0x77e0698b94831b 0x2d4c38583e38036 0xf9e3b7878910b6 0x7040d7821319fd)))) (q (q (q (w 0x6c51b80d319a2 0x3b451448078bb6 0x6341f3887d100e 0x3b62538ceb08e6) (w 0xefc34989ff084d 0x63608d89830962 0xc440c6880714bd 0x11cc39b885b149a)) (q (w 0x10fc63643e7894e 0x6c0f287030a02 0x296445784b90dd2 0x29341a0831109ce) (w 0x11cc3a1873d10ea 0x27d44894501894e 0xe9c4838a4d14b2 0xd0460d88210d02))) (q (q (w 0x46c23988851282 0x6c51689d490ab 0x139c0c688af0dd2 0x11cc28088550622) (w 0x16d46968a4489cf 0x193444788c316b6 0x1a4c344868d0e06 0xd041d68c15100e)) (q (w 0x1d0c39e873f10ea 0x140625384010e6a 0x22144a083ad1085 0x2141a145b586fe) (w 0x2f344e5805f07c2 0x18544198a890ff6 0x1f2c3498689075a 0x6342da88070cfa)))))) (q (q (q (q (q (w 0xc4427385010236 0xf9c2398a4d063a 0x318c000802901da 0x637a8001094e) (w 0x299424b418d9556 0xd0e54284bf0702 0xc0457f43e78052 0x14064c5879a89cf)) (q (w 0x20cc4618bcd0f02 0x41433e86890d1a 0xefc20e81af0506 0x15dc0eb84e10672) (w 0x174c54187d50f56 0x2974188850f0a46 0x11cc54284bf0dce 0x176c2488307094e))) (q (q (w 0x40c683e70926 0x2c8437740018052 0xce62538c628507 0xa430f8001031a) (w 0x1fbc2f88bd08003 0x12464198d48831b 0x12dc42d853710e9 0x2ebc52144b783fe)) (q (w 0x10a406681ff0de2 0xb741398577099e 0x14c4d482b908e6 0x11cc25b45378bba) (w 0x1b4429b89b91352 0x1ad225bc0290002 0xb8c25b453783ca 0x179225bc0290002)))) (q (q (q (w 0x21f40ff45b58162 0x2aac49884b68d6b 0x134c6388558896f 0x9cc04a8427098a) (w 0x125c36585930502 0x1b2e2ed824f0d2a 0x2fec42d8de510e9 0x1ba40ff87039282)) (q (w 0x1b2e15c84a70d96 0x93c70b801b0fa1 0xe0434a85570de2 0x1b2c1f8849706f6) (w 0x129c2ed800108e6 0xa41a184b70052 0x21d40c2887c8d2b 0x1b2e0ff8bfb10b6))) (q (q (w 0x1a5401484a70686 0xa400082e3096e 0x1a5608d88c8896f 0x2bf23d5cc9b0d11) (w 0x1f2e014819d13ca 0x245a3e8cceb0579 0x201e0698a3719a2 0x625b87cb0001)) (q (w 0x4745e28a491489 0x2cac1a08bf3023e 0x225bc3ad0e7a 0x1dba000c0290c3e) (w 0xdac34447cb9a96 0xdae409885b0962 0x296411b8cc309b9 0x29346af83350656))))) (q (q (q (q (w 0x14e40f283410f7a 0x204e374894110b6 0x1f2c25888231419 0x44437248439c02) (w 0x8fc5ac48559836 0x21963ba87270f46 0x12c4344883310a9 0x2efc085850290ab)) (q (w 0x7941a0885502fe 0x33ac50e84b090ab 0x1ba44328855116e 0xdac06988431896) (w 0x1144368842d08e6 0xd0c00083f709ce 0x77c3a9436b8052 0x1ba432682f5055a))) (q (q (w 0x28fc258823f0d26 0x1dcc392879b0322 0x139c228836b0f3e 0x41fb842d08e6) (w 0x4742f141918da2 0x306c008865f023e 0x223c41987bb148a 0xeb44b184af0d12)) (q (w 0x250442d837f0682 0x12c46f086e88023 0x1c2c0c982b7115e 0x47e3b787890f0a) (w 0x11cc2cd8b21127d 0x15c0aa8bd283bf 0x1dd43bb834112c6 0x47c45786e903be)))) (q (q (q (w 0xc7419a832b0022 0x10b4239840108a2 0x1b4400087d707ee 0x55601481910926) (w 0x1f5c1fb8c2508a1 0x644249800102aa 0x22bc0ff41558052 0xadc0efcde30dd2)) (q (w 0xcd41958b9b0e1e 0x1dcc3cd8a4d0fae 0x124c0aa87810f3e 0xa423986d10322) (w 0xd0c07641558002 0x55425388b70052 0x22bc37440ed8dea 0xab61f482f88323))) (q (q (w 0x74c0d78265110a 0x174c10c857909ba 0x1ef46af8557046e 0x12dc6bb81908687) (w 0xd0c008811f040e 0xcd418e85db0802 0x223c34986150c9a 0x3ec25886891066)) (q (w 0x293424987d7085a 0x1054253841101da 0x11cc014800102aa 0xa40768a4d184a) (w 0x77c3cd411f8002 0x193417c82371abe 0x1c3c25882b70d26 0x1e043cf877304ee))))))))) (q (q (q (q (q (q (q (q (w 0x29343eb8335023e 0x129c3de80ed0926 0x11cc0aa85db082a 0x3b6000842d0052) (w 0x357a08fcc251499 0x1b442ed801b049e 0xdec273845101da 0x55600083f7092e)) (q (w 0x5dc1e98999160d 0x66406685dd1202 0xae462586e90e06 0x201c36541df9352) (w 0x5540ef84a70036 0xfdc01484e708a2 0x204a0aac0ed0002 0x5540008d451352))) (q (q (w 0x204a0efc0ed0052 0x230412786e9014a 0x293417881df0bb6 0x40aa802901da) (w 0x26a4052819083bf 0xcd419581df0022 0x10040aa8a4d063a 0xbc4000842d08e6)) (q (w 0xf9c008c02901da 0x40148011023e 0xdec4f140118dea 0x441fb84970702) (w 0x380415f40ed8002 0x1a4c34485f513f6 0xeb402a411f83ca 0x15625884af0f96)))) (q (q (q (w 0x117208fc11f10c9 0x17d467587d11406 0x55634488330d26 0x3b402a811f1371) (w 0x40088449085a 0x278c02a411f88e6 0x10b408f84a702aa 0x125c1c0837b0892)) (q (w 0x4008858d07ee 0x6ba02ac4730052 0x47e16e82e11666 0x44014858d00aa) (w 0x1e6c11f884880ab 0x2944155875301da 0x12c411b86930c9a 0x10b42398773127e))) (q (q (w 0x11243878725031e 0x37b4000801100aa 0xa452680290022 0xf9c0008011088a) (w 0x40088445149a 0x37c53c40018052 0x43c5fd401189a2 0x15600086ec8053)) (q (w 0x1cda076c2b70e1d 0x340a0aac72116fa 0x377c59d418f905e 0x172a0c8c7a30e7e) (w 0x382c2da41df9a56 0x81e389873f0eae 0x93e29c81a91275 0x126213bc0d1150d))))) (q (q (q (q (w 0x704547432b82ba 0x1bfa1b5cdc10687 0x2fc450586ef190a 0x32840b343e788e6) (w 0x125e40288dc88a3 0x12de0e280e11265 0x129c0bb80cd1641 0xcac1f381270dde)) (q (w 0x43768c630932 0x27dc150432b87ce 0xcac166805487cf 0x16e4574432b8932) (w 0x1a8441186af0daa 0x139e1d685110d4e 0xefc2738a771325 0x1db43b4876b0bee))) (q (q (w 0x139e23987610ece 0xd045b9436b86d6 0x2f1c47586ee8b6b 0x784374859b18c6) (w 0x5640ae89350022 0x139c1b58dc104da 0x4600084990656 0x3ec1f48de306fd)) (q (w 0x6c253885b110a 0x107449945b98dd2 0x6bc2e9cd150376 0x16e416882d51262) (w 0x139c1b584730022 0x4600084990656 0x1da21b5c3ad0f45 0x1d843b3876d0db6)))) (q (q (q (w 0x26cc0d744e78a8e 0x13f22dccaeb05aa 0x13f63c587831a56 0x16e62dc856d0b85) (w 0x178e2a381b710f5 0x104420a8aeb199e 0x11cc2738c4b0b72 0xc640e184de8b73)) (q (w 0x151c61345f78a8e 0x2dd416a81af0d97 0x423984e70b72 0x139e24c80110656) (w 0x1d7c3b48a410dd1 0x16e63b087670eda 0x1c2c0c98a7513d1 0x1c0e3b787850e9e))) (q (q (w 0xe441c7834106d5 0xe4636e849a86d7 0x1d1c11f8d9f0d61 0x1e2c3b787830f0a) (w 0xb1c2b785c48d63 0x1bba3a3c17913fa 0x318c3e5cbc7158e 0x1d1c2e2856f0b36)) (q (w 0x42dc84ed0dd2 0x166c3e5474788e6 0x6c2e1856f01f6 0x16e43748747094e) (w 0x1dd23a3c4730002 0x33bc1a0828f05e6 0x18bc4478225071a 0x12bc34986890c9a)))))) (q (q (q (q (q (w 0x5e402b859b1b3e 0x323c53987a885e7 0xb1c2bc81e10afe 0x1f2e25886890d42) (w 0x10ac02b830906d5 0x201416180e30096 0x1a2444787cb04e2 0x340c3d1404b8962)) (q (w 0xefc5b883410eea 0x12c4349864d0096 0x12e25c82f301f6 0xbce3be8d030f5d) (w 0x104407d86070f95 0x1124381804b094e 0x5641af8747085a 0x1ba4276815d02be))) (q (q (w 0xb5416881af193a 0xcac24c84b90b72 0x139c00884730002 0x1b9c40c86ee8097) (w 0x2ac2cd8c63178e 0x15cc51e842b02f2 0x6f426e85db11ba 0x1ba402580030632)) (q (w 0xb540ae81af09da 0x11cc2dc815905a2 0x1264008832b0002 0x112452a404b89ce) (w 0x126c3578a6f0036 0x8fc1d685111246 0x1d7c3b486e90682 0x57e3b087670eda)))) (q (q (q (w 0x1ac20c7c18f1239 0x15c42e1435f88e6 0x181e5bf84b28b73 0x1be437b8bf90dfd) (w 0x333a1afc47306be 0x57c5ba835f07f6 0x2c46d7435f88e6 0x1d5c39f87130e07)) (q (w 0x105448684d68e8f 0x18a23e5c5db0822 0x136c0d8822518f2 0x15d42cd84ed0afe) (w 0x15c20c89f7035e 0x1f2c5ba817902ee 0x24743ba46298dd2 0x1b5c17987471a06))) (q (q (w 0x1a4c345864d0c2a 0x1ba431480fb0962 0xbce3588449085a 0xbcc13683e712a5) (w 0xd7c0ac82d502ba 0x44273804b02be 0xcac24c800108e6 0xb3437640118dea)) (q (w 0x2cdc24c80010022 0x460fc89488003 0x1dd2025c06108a1 0x20120acc71f1aa6) (w 0x1854354415d987e 0x5660ac877282bf 0x166c5d78d9f0c0d 0x13c466f42f38dd2))))) (q (q (q (q (w 0xbcc1afc1af0657 0x15423982d305ae 0xf9e62580011b82 0x37041f384490c3d) (w 0x178c17943e78002 0x6bc1af85c3082a 0x163423982d305ae 0x163402a83e70c26)) (q (w 0x15416780011b82 0x13ac2df42f38002 0x2934249858d155a 0xbce0008dc105e6) (w 0xd7e1a0864308b1 0x42eb8c83151d 0xbcc02a85dd04da 0x2a442eb85d287cf))) (q (q (w 0x15400083e705a6 0xa143a1400185e6 0xa1600f8cb480ab 0x1cc2179c5db196d) (w 0x9ca05acce5016a 0xf9e14081af0596 0x6ba249c47d1889 0x163c2e144e798ce)) (q (w 0x2ef4397876c89e3 0x175e2d487048ba7 0x1cec39e8b610e65 0x354c38e46078e6e) (w 0x184e3b287610ece 0x2ca2314c34b108d 0x1fba321c4a50046 0x8fc1c1823f0c4e)))) (q (q (q (w 0x219c1c7438380c2 0x10e421e865a8c4f 0x31ec46a817a8d63 0x1f2e11b88488e5f) (w 0x17b23e8c2f71a06 0x30ec2e14807856a 0x26cc49e84da9027 0x100c33a484389da)) (q (w 0x3845a4485587c2 0x1841c74865894a 0xea423b84b290cf 0x2326239891c90f7) (w 0x17aa46cc89d1789 0x14f45b24901815a 0x24360998ca8920f 0x28d2489cd6902d1))) (q (q (w 0x1c07249179876 0x72c11049318006 0xfac03f86508397 0xfae29c896680ff) (w 0x20400980370bd5 0x36bc0b382250446 0x4e03087c30fb2 0x12ca111c52916f1)) (q (w 0x8641f546519122 0x12940a9421993c6 0x224632682f682a7 0x42227fc62f09fd) (w 0x5a2499c1610f7a 0xeb4449493b8c2a 0x6660cc8176927b 0x11ec4b3c23f127d))))))) (q (q (q (q (q (q (w 0xe661cc82329307 0x24224ccc13d08d9 0x1d6447249a980e6 0x9ac04982c691cb) (w 0x232e46583de858f 0x7d4484890b035d 0x19ae335838c9217 0x12aa4d6c1c109bd)) (q (w 0x1e9a4dac135027e 0x19fc23049bb8682 0x9245cb89068cff 0xac61f482b0920f) (w 0x1fea1f4c6cf0719 0x276a4eac11b0cfe 0x30724f1c50506ea 0x8fc51c49e5830e))) (q (q (w 0x26f419484d693eb 0x27ee2ed8c04937b 0x1f424ffc5db194d 0x102c0b24a038c9a) (w 0xa2414085788817 0x6060878180943b 0x28a61528ad30b8d 0x28de2aa84c7045d)) (q (w 0x28fe27485390ab9 0x1cf2462c8c50c25 0x1ccc39f873b143e 0x18ea50fc7190e6e) (w 0x1e043c18111047e 0x1c843b0876f0f0a 0x1e3c2d487548223 0xbe414782208c77)))) (q (q (q (w 0x1d22147c64d0c5e 0x6c227462f80c2 0x290623c8c148e93 0x24a23acc1c30eb1) (w 0x239411a49298356 0x28d45a18ab891cb 0x8ae11583a29487 0x196a523cce1044d)) (q (w 0xd82524c42f0862 0x50c2354a4d897e 0x96461f414388ce 0x1f1e3e382f484b3) (w 0x29464d98b470bc5 0x1c7240fc81f0e89 0x295638c87251396 0x29763cd811b0ed1))) (q (q (w 0x1b9a110c23f0441 0x26aa537c61502d2 0x7e465d45f18be2 0x19ac2a84a7186b6) (w 0x4fc34b88ce8cd7 0x17c46814697800e 0x233e155899c8be3 0x150c11881d30d55)) (q (w 0x2f143c5454383ee 0x26761318cb08d57 0x9b44ce82cf0f0d 0x26760338a508f0f) (w 0x1e34521821704b1 0x98c136899d0a8e 0x1d2212cc7870536 0x3843bc4787882e))))) (q (q (q (q (w 0x1e6a070c26d1596 0x128437841918322 0xbdc4178116933b 0x29262f58a48905f) (w 0x9b426085391781 0x204455c4a758536 0x7ec28d8cab06aa 0x3920fdc0e114ea)) (q (w 0x290a1aacaad156a 0x7ee131826d03f6 0x1de228dc12f1951 0x1e5a408c0df04da) (w 0x22843c78771031e 0xf6e1f983da8f1f 0x3840fa82591161 0x7d45288a9483eb))) (q (q (w 0x26cc54a42598dd2 0x228620989d88f2f 0x176c5ec842109bd 0x294617b87769487) (w 0x29d63d7823f0ef9 0xf6253bcbcf0f09 0x2a5428d84991142 0xcd41bb878709da)) (q (w 0x170c2e0835507ee 0x3921ecc0031766 0x327a1fbc01b093e 0xd544d985c3152a) (w 0xc1fb835308d6 0x2c9c1ed85c286a7 0x22dc6c9878e87ef 0x13240d784230596)))) (q (q (q (w 0x17742e383f71366 0xb0c1ec835317fa 0x204412c821f058a 0x9b4135826301c2) (w 0x1b9a264c7971556 0x166c5e380a51032 0x206c4d981af0596 0x87c05584c90036)) (q (w 0x98c0fd881104b2 0x1cdc6ec87348993 0x1fe43cd478f8e7e 0x5643b747978e52) (w 0x1e3c3cb896717a6 0x10b405588b71556 0xd5418283010f0e 0xd4c5fe80030992))) (q (q (w 0x87c16282c307b2 0x3840fd881104b2 0x9b45a284e104d6 0xb2c502415984c6) (w 0x9b41318b4502b2 0x1c843fc878082b3 0x1cea3c3c797159a 0x1cfc39a87191306)) (q (w 0x56416788b70f0e 0xd4c05584c9085a 0x87c16282c307b2 0x3840fd881104b2) (w 0x566136826b04c6 0x56416c8cc71951 0x9b416182c504c6 0x36bc44e8cfc82b3)))))) (q (q (q (q (q (w 0x1e0411f882e83f7 0x9663c2878b0ede 0x1cd43a28c230721 0x392131c73f0e6e) (w 0x30ac162c01b094a 0xc1618a9512f6 0x9ac070881102b2 0xb14615815886a7)) (q (w 0x20440ac835303ea 0x38613580e10006 0xa920acc4a50ef1 0x7dc28340e181c2) (w 0x33142c3800083eb 0x99466041f78bb6 0x156c6cf42c58df6 0x127c6f84353874e))) (q (q (w 0x1e2c1d687ae8723 0xe3a1ecc5cf0966 0xeb461c44c9880a 0x22ac3c6450786c6) (w 0x1840c8419d833a 0x1e143d787290e7e 0x43c2058a3a8323 0x1b9c205c8330f86)) (q (w 0x340c39445878c8a 0x2ae42958aec8f0f 0x139417b8237146a 0x14ae2e487870a72) (w 0x174410783ed0d81 0x5440a785cf04fa 0x43c20586030daa 0x11f42d085a50dce)))) (q (q (q (w 0x54617a82f7039e 0xcec34784930ebd 0x222453184bf03c2 0x144451a8776841f) (w 0x143c2bf820f0eea 0x1dec23e85d10b9e 0x1d3439a840b0daa 0x364c2d4858702a2)) (q (w 0x28240b341518b42 0x32cc648420f8236 0x349a1f6c54710c2 0x14ac32282a10f86) (w 0x360408583ed0dd2 0x172422982d50e32 0x9b40d686ef02a2 0xb54396440b9b26))) (q (q (w 0x1bac0a885a10816 0x26c469e440b8b52 0x364a249c26d12a6 0x28d439643438686) (w 0x8fc16882890e52 0x6c40dd87c9035e 0x168449a8a8f03c2 0x1712295cd930dd2)) (q (w 0xa2463a89c913ee 0x131c09581af0e5a 0x14ac54781c50376 0x124c6c985a10686) (w 0x102c50b84011b26 0x546377815108a6 0x6ec26384ef035d 0x102e03389de8687))))) (q (q (q (q (w 0x1bb2295c0571275 0x2edc5ef415182a2 0x7042a38bd90006 0x366466f8aec8b0f) (w 0x180e2a3878d0eae 0x1ba4301878d0eb5 0x8dc10282410472 0xfe4460844e8c07)) (q (w 0xfe629c8a351572 0xdd61d283750745 0x156a070c0e1053d 0x3642154215842a) (w 0xb1a06cc31307a6 0x8044a9444f8426 0x1c1638097089e 0x32b4584420192d2))) (q (q (w 0x594306894d0f02 0x1c843c587370306 0xb546c0810b0ede 0x6740d682d704da) (w 0xe7a0c1c0ab0a8a 0xb546c081830272 0x9b40ce81ad05ae 0x320c45441838402)) (q (w 0x60c6d442018512 0x9b42ee89690402 0x2b3c20c8d668307 0x151427681bb1086) (w 0x5f2100c1a91366 0x6e4070428980d6 0xb1e29d8b028373 0x24da1cfccc10035)))) (q (q (q (w 0x129c0294419893e 0x113e2c6857480a7 0x2f72347c4a31331 0x127c48246c18a7e) (w 0x1e3e29c8a928f0f 0x2d9a3cbc4a11855 0x128427c47c98a92 0x20462538c4a89f3)) (q (w 0x2db2144c4a90511 0x12844bf482f8a8e 0x21864568b569087 0x312244ec4a11769) (w 0x61c467447d88fa 0x7d610e81f4830f 0x1342450c163117d 0x152446544d1894e))) (q (q (w 0x22b629c8a369157 0x229a45fc03f11f1 0xbc40c648c18006 0xa8e1518976831b) (w 0x171a100cc9d0401 0x151415284db168e 0x136e27681bb09b2 0x1fa23d2c1a90f49)) (q (w 0x18c48547e98a72 0x1b6e23c86da80c7 0x316a465c4490ac9 0x50449548cf885a) (w 0x4260cf810891f3 0x2e2246cc8d902d1 0xf3c24f8275141e 0x24163de884684eb)))))))) (q (q (q (q (q (q (w 0x2e12485c8610011 0x2edc18980030d0e 0xe82495cbab174a 0x108a49bc7bf1662) (w 0x27cc3d3494d8ada 0x254e3da872d0f3e 0x2b9a2f2c1e50bc9 0x25524b3c03f0086)) (q (w 0xafc56181e51ab2 0x59c30688390dae 0x2f1c37a86e70236 0x1c3a4aac6ed18c6) (w 0x12cc21a8d3708f2 0x34ba4bdc401096a 0x163c28b497f8a92 0x2ff460a81908a2f))) (q (q (w 0xafc6818e1a9307 0x18343e188390c8a 0x287c4628cd719b2 0x184e30987329333) (w 0x2ef466585b105d1 0x20e444a8a0d057e 0x335c66c860d0be6 0x22dc5fe86130c0e)) (q (w 0x67437480a5093e 0x1c42303c4a5094e 0x79430f87a7056e 0x283415f82f5082e) (w 0x20e432282bf814a 0x336430687c30be6 0x127c25288c519ae 0x277e0ce84a7116e)))) (q (q (q (w 0x7941a0847b0a05 0x1cf438c873319d6 0x181a281c7370e76 0x129c374850313be) (w 0x260a303c4a5093e 0x1a243038111057e 0x1f0c2f988390c8a 0x231466b8cd90c1a)) (q (w 0x127c25286e90a06 0x4460ce84a7116e 0x143c60c80ed0f3d 0x96c2e882371402) (w 0xaf45de82f705ea 0x20e444a86d70c8a 0x335c66c860d0f86 0x173a076c92f0c26))) (q (q (w 0x10e4018825d13a6 0x1c943a983a9087e 0x35ac19187810e1e 0x1a245de84b30962) (w 0x18343e188950dae 0x157c3778cd9033a 0x28bc3098cd717fa 0x1b9c5fe80ed04bb)) (q (w 0x1fe45d0875481db 0x1a2441986f512d6 0x319421942bf8962 0x127c34586d70ee6) (w 0x9ec077814e8a07 0x43c3fc87110eea 0xafc0ce850312d6 0x20cc3498609093e))))) (q (q (q (q (w 0x31a451784b10d12 0x25ac37b40ef894e 0x14020a7c6891066 0x337c55684e11546) (w 0x1e844e2850f0b86 0x31a40fb849f029e 0x12c4077868d1186 0x7a2077c4a7145e)) (q (w 0x202c104806100be 0x12e438d8c8f09f6 0x4641df85751a2a 0x29544e58b71022a) (w 0x1c0439283411836 0x185424f80ef0e4e 0x1a2435088330d26 0x129c6348a2f0962))) (q (q (w 0xd142f4863481df 0x1fe422f800d015a 0x1c840aa8181021e 0x3bc3c187810e16) (w 0x127c252855f0802 0x20cc34986150b5a 0x31a451784b10d12 0x240c2a1400d894e)) (q (w 0x13a441740ef97ee 0x247a0a7ca6d035e 0x7d45f18a4d1a26 0x53c0d7882d03de) (w 0x164c1834155897e 0x31c461f8527100a 0x156412783110632 0x13a412688a3036e)))) (q (q (q (w 0x1b1422e41e98bb6 0xbdc6b5864683eb 0xe9c10a82308413 0x1a2c3fd84b300ae) (w 0x85612485db0c1a 0x8c2126c5150ff9 0x155a13dc903197e 0x14744f1855b1a9a)) (q (w 0xedc51f42bf86f2 0x6bc27486c103a6 0x127c4ed83030a3e 0xd162ed8305094a) (w 0x29941a2821d0a69 0xc14252849f13b6 0x2c43a943458bb6 0x303c27a43798e1e))) (q (q (w 0x7040048a67187e 0x2c442ed896d01a6 0x28921dbc01b0bee 0x1c04a8bed036e) (w 0x6c2fb83b7171a 0xc0c25384a50bb6 0x15d41ff86cd16be 0xdfa1dbc3450796)) (q (w 0x223c42d8941156e 0xffe0ff867d0d12 0x13ee0ff84791bcd 0x13ec4428adb1bcd) (w 0x15d42bf8b110562 0x3ec532849f0796 0x2ef2280c4a7076e 0x1b5c2e787450efe)))))) (q (q (q (q (q (w 0x265c344868b1066 0x15d42bf8b11094a 0x299424f83450796 0x140e25383b701f6) (w 0x31a437480610221 0x1e84516876c8223 0x14563c587450f52 0x1d9415b81e5101d)) (q (w 0x29428a84790e1e 0x14766ac8c2301f6 0x17dc0e08a431729 0x140c6a8851d0dd2) (w 0x127c25283b70a02 0x96c5888a65094e 0x27ea1dbc3450d9a 0x1cc1ff855d099a))) (q (q (w 0xc240ce881b0776 0x31a21ddc5db10da 0xbc424f84a504ba 0x12941dd425d894e) (w 0xffa178c4a7093e 0xeee0ce878f1036 0x3b4539806114bd 0xb7c6348a2f1bce)) (q (w 0xeec0d781c709ea 0x176c27d82f10dd2 0x15d42bf8b11094a 0x129c532849f068a) (w 0x109c1848007000a 0xedc0ce8b8d012a 0x3b65af83cb0d9a 0x216c2d1887d0e95)))) (q (q (q (w 0x13345c7855903fe 0x1cc02a89fb0462 0x6c436819d1c2e 0xbc616f81a90bb6) (w 0xbc40d7820316ed 0x109c076801b10da 0x2e340028007012a 0x127c25283b7033a)) (q (w 0x2c445328b5f094e 0xd141e586cd04b6 0x27cc6678bfa81db 0x1b541bf883303d2) (w 0x216c2ed81170db6 0x25042538875094a 0x2c440ff826d1bce 0xd141e585750afe))) (q (q (w 0x1b34076826d093e 0xb3451742f194ca 0x16c438443b781f6 0x2212280c7170e2a) (w 0x2b6c3bd450396a6 0xac428085030f6a 0x1e3c4f683ba8a07 0x176c28182cb035e)) (q (w 0x6c13683b709f6 0x15fc1a280ed05e2 0x29943668b110aea 0x127c25283030796) (w 0x2d4c37740ed894e 0x2ff416586fd0a02 0x2e640db81af199e 0x176c4e8841b09be))))) (q (q (q (q (w 0x9b41db80ed093e 0x76c0ae42f1894e 0x2a440aec1b7105e 0x176c27943458bb6) (w 0x13a46ff84d88777 0x176c16b8527035e 0xc1c1dd83ff09e7 0xd145cc83090622)) (q (w 0x3b424f84a50bb6 0xbc4253826d076e 0xc1c0778b9e868b 0x176c5f083bb035e) (w 0x9b4076849f094a 0xc44596842681df 0x176c29883070ae2 0x1fdc3ab431183ee))) (q (q (w 0x1d3c39887550ea6 0x7ea27dc43f0b46 0x1e7c3d380b10682 0x13ec3ad87430f12) (w 0x1c542d1870483f7 0x1d4c527875689f7 0x10fc2d1874f0eaa 0x11ec16c872c8a03)) (q (w 0xc2427d85010f3e 0x176c18883010fc6 0x9b4071849f094a 0xc1a280c4a704e2) (w 0x3bc2808a5909e6 0xbc425383b701da 0x16f421340ef868a 0x10442dc42f18aea)))) (q (q (q (w 0x176c26b834585e2 0x129c138826d01c6 0x9643db8b3489e7 0x28bc374819117fa) (w 0x139426682f30596 0x113c2e3857f09c2 0x13cc20a841b0aea 0x20141838ccf0776)) (q (w 0x3bc1fd8a5b035e 0x129c24f84a50bb6 0xb408040ef81da 0x376c01681088203) (w 0x15d40d782cb199e 0x11242ed8a5b094e 0x402084c0ef07f6 0x10741658ccf1172))) (w 0x296c22481af0212 0x3b425385db07f6 0x10181de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(6,41377170878458387033072923854687141976),(7,91284746309640615218200616),(8,8670938089180433309847),(9,124836680667673518697349151),(13,14966702233),(17,999917878961627271),(20,9150404801460133158939),(24,562982392370028573),(25,37783101309038718284587040),(26,827043686533867342118183862342),(30,94568470241421),(37,264946977058585746925802479642),(41,1094493471136538771),(42,623996740063548215489028571168),(49,8781492451183856705675),(52,8191142586633432539271),(59,131953610063959),(60,963870386419859607),(61,9262120979),(63,28110329535413350150782982),(67,777460801234050365134383431720),(69,27808651554915339658027039),(70,127242468005662085500534803),(81,4612095893826194112543),(82,122607827943471),(90,963870386419859479),(91,1751930493697449994),(96,190769629954080),(108,8966117537151511355539),(112,136901748514982),(115,1058466322915647686),(116,8634058129426297249996),(118,8966135555948604465332),(119,4929185149990660290642806442229894),(124,1080983771161509969),(125,105563720712225),(128,5050921698480895654836625678426246),(136,40380047008000318277429281855710101583),(137,1751932692720738310),(139,208915598835803),(143,139104933019841),(144,95662813470735),(149,102814874558598),(150,8966117539901095518355),(161,549711876443407409131537268882),(163,409871548636438542),(164,986406526565703831),(166,114857251103395488465649742),(167,1085496717980631215),(168,58034269075629479643529248),(169,118761685901462),(170,5030639291597327092066838312771752),(172,16242172111),(174,601710798517732476901941125254),(175,2973983),(182,86871619674145),(184,601710797263290781109953585216),(192,10551947467966604615705),(193,1094496767792570446),(195,2398324453952106733582),(198,510065452324945916553020694560),(199,37783101309053562094215200),(200,41875550224951558840868848560834469920),(204,8191223650876633850006),(206,1581239),(211,72846562281876172924600462),(220,1121499123834757255),(228,999899733328912522),(229,11142090152090762821673),(239,940906974040069923420387377230),(244,73451135926197173148311721),(250,27808651527870649867649038),(251,133605629862103),(253,337599989572068154609869066391095255236633),(255,136354073067610),(256,75264450832594231696367750),(259,22747295568140809901790757059626116249340428419086),(260,601676641382157958592415924255),(261,47189460052425859838996917693020610586),(263,32342123247850964247633934),(266,69124744393704259852445711754502340639),(268,136905372598445),(272,11142342363015744405542),(273,1139543212849496237),(276,136355549724784),(277,589326561757607511421084901543),(294,73446855637470453929598990),(295,1135039612953428137),(298,3357699267020460384285),(299,1288061931101593622),(300,5111761497233136021677222624878624),(302,343045005903313971489617301491013009506318),(303,235851418828832),(304,309520072839559989372977274906),(305,41875550224951558841021972043314495518),(308,9003105606938620502163),(314,1094495120403980438),(315,999917878961709191),(317,623994324130717185554378997899),(318,114859759342597481028821024),(319,15643361422852357505044),(321,12886147105),(322,8781474434036232544391),(324,932332544376094855),(327,130868618297737561342558240),(334,136351925583930),(337,8966086007554462498966),(339,824256600088977543),(342,96723215973969593341706272),(344,1116998272919207993),(351,596759038692808010957141418164),(354,100617462079602),(355,8892330559207405863110),(370,5801393130689613225708247631265823),(372,9150639005139001606187),(375,102260688543771),(376,616567590404861635698158518422),(381,963872585039945786),(383,220457719136328),(392,2821381868102278128055970992037919398326329494),(394,8929206034605582499975),(397,9187564045973751161032),(405,1139547611231821993),(406,1094502817254269082),(407,7969961806681882173575),(408,16711819465),(409,932345738918355079),(411,6198826668829495689350),(412,122609976475681),(415,4612194984014521827357),(417,9187573048223659819175),(418,5050921700596626555670860381184150),(419,7343049349592778218679346689310730),(425,1071986467512123473),(426,75263639076759851607670918),(431,32342160285473544417697806),(432,71032730835103358228185226),(433,1080981568514555993),(437,100954161428869262558674958),(440,37782289530698984778358806),(442,8781650092016235233422),(444,8043600154838469697559),(447,136355549462640),(449,34155069282441135797829663),(456,16644825307),(460,71939314447281846440288422),(462,936862535504150670),(463,122607828877465),(473,132505379938511),(474,7637672709877576908938),(475,102814941642785),(476,16107839694),(478,16107872465),(480,856689267197407851383156326406),(481,614084152805609036578346500127),(490,1094498968963309715),(492,940940824627255086608374530080),(493,1103514964244193426),(495,8191286724913870004366),(497,122609976402073),(499,869294795654496402),(500,24181431311140196295327758),(501,136905372598448),(502,4422028338485680961127891546112155),(507,1121529362753675410),(508,1121528812729139352),(509,1121520566996230313),(511,41210936227059100904525029221385945120),(517,7637758287066455728262),(524,1094495670428688586),(537,114856808354507320143347802),(539,16644751449),(549,1053959970750283865),(551,1139547611231699154),(552,264946977058585738679398121486),(557,27808651527897041032445978),(564,2654107219811121707669984299500325437902733454),(574,37782879876059936313393181),(579,139103053766856),(584,1562811199279194144),(585,8966135553199758074039),(586,106114617417881),(587,73450877460084016599351430),(588,138553297944732),(589,34156139315207796238442528),(603,1094492919501873287),(612,12322825909438941618190),(613,1085498367650832557),(616,7932924206095166333062),(621,136904365760681),(627,9187573055922455806120),(631,136905507012789),(632,136905506881749),(634,9150666055327558205606),(636,986402128519151755),(637,136351656902680),(638,896344759624742151614636867626),(639,15975704609030874193934),(643,8855401038960740999249),(645,1139547611231772854),(650,5111746641952664570115418902356000),(651,9187573042178359443655),(652,37480722275694266527842348),(653,6899906535768945041547),(654,188590164203258232665126074042930474284224502192029743),(656,9335156016812308390054),(658,9187577560622870315190),(661,1950137255880548374),(665,76171219038350535755956428),(667,264948790484262719457119920175),(678,13578388967448719728672),(690,1094495120471548039),(704,1753203),(707,68312204942533886161051821),(716,139104932790453),(717,131954280636463),(725,1751966233395904566),(728,563016480049340448),(730,34156102417220997933694990),(733,124523824041323385426673696),(745,7018337715373481954060030478090332),(746,136355683876942),(747,100065759387672),(751,213856219643910),(752,100615985488010),(753,136902486646953),(754,264937001797075791917544030222),(755,213308745809960),(757,224851335921670),(758,224853617901608),(759,3449143),(760,4169450592853186437152),(761,3514655),(762,3547451),(763,124259243778183),(764,218256548134952),(765,25993897478173524536410118),(766,71938207521027039251513483),(767,3514649),(768,9298240005716868702286),(769,8965658087515878727725),(770,3416349),(773,3023135),(778,3547423),(779,5111761502069282085085689812615227),(780,216059672625224),(781,1801505829296980022),(782,1765477032278016054),(783,139104933011672),(784,3186983),(785,3350823),(786,16711876809),(787,827011049595584393299989028878),(788,986406529854464205),(789,3481903),(791,23878683261842879380979743),(793,968374535870169230),(795,157786093256736),(796,3383611),(797,128657223237738),(798,7600896314764337471503),(800,5111761502067953406028900836171802),(801,972895730904719498),(806,3547457),(807,3187043),(808,184174372323360),(809,1837534626315943990),(810,218258695880776),(811,3187015),(812,222656742391880),(813,224306009833544),(814,3219787),(816,133606435012778),(817,3173164278885084381190),(818,181974812164168),(819,3285347),(821,34156139261164601313984526),(823,3481935),(824,3514703),(826,34457559077345613054541842),(828,981890282352779328),(829,3449175),(830,106394622792125097779626016),(831,1292583126337929242),(833,3514715),(835,977399330868158606),(839,990912328102273183),(840,14362542169),(842,11585037213481465929759),(843,70730351788226114403811475),(847,4427691495237410521132),(848,3383659),(849,3416427),(850,34155548960837447029350425),(853,100954604024644386245132302),(854,4169450593402942259232),(856,224306345377817),(857,1139544862318485724),(858,5030631863654675295283713373855776),(859,8966117539351138853014),(861,3416435),(865,1085473625149415596),(867,76473524208164645364777099),(868,100616455315609),(869,136904365695145),(870,133605831123122),(871,1508723469435748366),(872,1974494),(873,118211392749710),(875,3416445),(876,589330189051624734467613622470),(877,8781213191168756244559),(878,8855491084563197567006),(880,999913480378237063),(897,86441110935733452277014553),(913,133606435012781),(917,1058466322848465038),(919,8191322730618527391886),(924,127558516924591),(928,14966579278),(931,5801363412875189371982506428325920),(932,8228225255655572308142),(936,136354073329754),(940,113811198918791),(945,1004352198081241103),(956,1982678),(959,9298140900131283918875),(963,990912328974688403),(966,12282364079),(967,1135039612953567401),(968,131955757572208),(969,16644980950),(970,113261912186958),(971,1794255),(974,1004403334030155942),(978,1121528814339891369),(981,13023883251232220504078),(984,968361891486441614),(985,968380033428299918),(988,105564794134577),(989,1504264403250921542),(990,14832836817),(991,8781650092016033931406),(992,968358042658816138),(993,3383583),(994,2629919),(995,2398328948755641090070),(996,8191286724913870004363),(997,12281323566),(998,10551947470165694996502),(999,783720354011013254),(1000,1441252493656334368),(1001,1292568830941724704),(1002,133606435258566),(1003,119311441690777),(1004,3383599),(1005,1585315452715278367),(1006,986394431937814670),(1007,1589849285690908694),(1008,2892091),(1010,8781623074816718921863),(1011,111610229284998),(1012,76171514199766513588027566),(1013,96217938935951),(1014,309519165923712734181814820878),(1015,11806425149669892284448),(1016,1139547607406141609),(1017,1058473470210654343),(1018,2031703),(1021,10551947470165694996494),(1022,10551947473466041819150),(1023,16644489303),(1024,16644751542),(1025,124826203070194478018682959),(1026,1094477525801844870),(1027,15089729417609763717145),(1028,1364608281359892494),(1029,1288059732078305294),(1030,2398342468351354470426),(1032,14429839519),(1033,1121515066753458342),(1034,136904768675993),(1035,1139547611231568050),(1036,2398292919958622093326),(1037,10604445729),(1038,1121515067424448672),(1039,5111761502069281994995005567393822),(1040,27808651518886542639063071),(1041,3514721),(1042,2892097),(1043,176477790928928),(1044,132504104542368),(1045,1957934),(1047,127558516859049),(1048,120407060603014),(1049,3383643),(1050,2892123),(1051,1067475719515660461),(1052,3416379),(1053,7896012694752607789190),(1054,707150362641645626),(1055,3121499),(1056,414375150545666080),(1057,8781641091414251659403),(1058,9298028310144358809756),(1059,118211460325578),(1060,12282363950),(1061,9335038906177552965786),(1062,1071957328440713386),(1063,1094495120471548102),(1064,2398292928205429145614),(1065,120407194820742),(1066,4206258514807447158802),(1067,1585335794418778144),(1068,122601586933790),(1069,136353267761230),(1070,117660630564928),(1071,138552827887740),(1072,8634076146574324023435),(1073,9335052420824927125704),(1074,972895730905047175),(1075,12322785372643577421855),(1076,869293696008708268),(1077,4503157976597392033060930657566774),(1078,106114953126063),(1079,213310893555784),(1080,136353804664890),(1081,76170369776458183301390358),(1082,136351656951838),(1083,50476047530134692224565262),(1084,194068164771872),(1085,1585317101915709472),(1087,102815008776326),(1088,500184299868763656465291255862),(1089,136355683762240),(1090,136352328237120),(1091,1139547611231699122),(1092,133606502391978),(1093,986406526632845459),(1094,1071957328440713358),(1095,3383631),(1096,238048629882912),(1097,3246987288378477903886),(1098,3416411),(1099,1753209),(1100,1135044010932404336),(1101,1139547611231748312),(1102,8929210537655454359691),(1103,1089973376687399081),(1104,708167596529302768272017711126),(1106,911200039874571547719789625392),(1107,589326561757607511420547874950),(1108,12282405030),(1109,579423041812259350695612891274),(1110,8892380107049778143402),(1111,127556637876399),(1112,100617059385486),(1113,8191291231261269811339),(1114,19647110820264355939139598),(1115,105563720744993),(1116,116560246309013),(1117,66196252509633430609363084),(1118,14508844000472858901004302),(1119,100617059262603),(1120,589326561757607511420547874955),(1121,3481969),(1122,4746623651378161906545765124399118),(1123,1135039063399211180),(1124,1711489362825191531),(1125,9187573043827760636039),(1126,76171219038350535755694252),(1127,1585386373429977120),(1128,209461327626272),(1129,968361341193633926),(1130,118208171532426),(1131,98967926169768),(1132,34155069322960886986620942),(1133,2398342472749937852442),(1134,8633918497494601515146),(1135,138555110105300),(1136,32340684347767820887670790),(1137,11142315338119445266446),(1138,8781582520427289559186),(1139,113811198722191),(1140,54407565543407564495143048),(1141,2398292928205697581070),(1142,986391134678106271),(1143,71939277558301695017074823),(1144,71939720181062681064751242),(1145,121508921090200),(1146,12550733981),(1147,10201276503),(1148,986391134678147211),(1149,111611907031174),(1150,7933032284789574615178),(1151,1071985919098314891),(1152,15089576277628300640262),(1154,995414829090595018),(1155,8892402627794412347534),(1156,130853629173902),(1157,70730351792736862400036998),(1158,8080516178031825715357),(1159,102266796662930),(1160,100617193595030),(1161,14508844018487257410486286),(1162,1753143),(1163,1121528810648805542),(1164,131945757810735),(1165,131953072807985),(1166,1711436585461702748),(1167,9298276039463032750258),(1168,1094495120404332698),(1169,13577366650333239574576),(1170,118211393175694),(1171,121510599155912),(1172,131954281717937),(1173,589327771199971996609405173934),(1174,117660227911738),(1176,963857191877664907),(1177,517507299247044817684809220232),(1178,1094477526070542490),(1179,71939831023677053624467598),(1180,8781582533071002132619),(1181,1950076232918024206),(1182,4169360520860974448654),(1183,414379548592177184),(1184,136355146809450),(1185,8966135555399117086874),(1186,6235720160275852370055),(1187,999917328870744214),(1188,118209782145162),(1189,1135043461982658740),(1190,74055672591455035493900486),(1191,999919527894032538),(1192,10551929440923711389721),(1193,7018337719605312672548291732955167),(1194,41875611072182788090457400008257028143),(1195,130855911104678),(1196,157783878352922),(1197,139104597278893),(1198,70730351792736862400528588),(1199,15906275496),(1200,76171219038350535756062928),(1201,4169378540207890579470),(1202,13356005721448725102666),(1203,8191340771957823103115),(1204,133603213631638),(1207,810744151671103634),(1208,157785824821280),(1209,3246987262537337356302),(1210,10551803340134145040406),(1211,118211594543254),(1212,1558314196654440474),(1213,106394770266968804477763616),(1214,1414162721943052317),(1215,932341891634380939),(1216,4464621016580431929376),(1218,986376289995956366),(1219,3246987288378746650656),(1220,3246987262537337356310),(1221,1657386792527921231),(1222,8966176068551893532811),(1223,1585333594590093344),(1224,10552519497137359413270),(1225,109412398870107956041179215),(1226,71939757254709658328088714),(1227,12987642871351694524448),(1228,326709956585053014827252274389597896835086),(1229,10588723864724345978906),(1230,14967070798),(1231,12282150958),(1232,1657452763560935472),(1233,1058459725509836934),(1234,927847086958428193),(1235,1022605575950266458566918889514),(1236,71938687113853857380253830),(1237,13577312604387052888111),(1238,1071980969417171119),(1239,10551929453568162258970),(1240,14161469587),(1241,16711876777),(1242,8228211740456965595283),(1243,1121529913046130869),(1244,1818670),(1245,9150638968849547518027),(1246,8781695138458473472206),(1247,1071980970021150855),(1248,136905238446247),(1249,136905574195416),(1250,1139547611231781084),(1251,856725237389638869256136818714),(1252,1121529911972389045),(1254,614085362801592058547415859383),(1255,76171477315273469722001586),(1256,9298276039463033012434),(1257,36272091640008665385730100),(1258,27506087995559712257204238),(1259,2031671),(1260,8191340772507713495179),(1262,1085473625149415592),(1264,118761685926095),(1266,292764214429433881),(1267,827009236169709322316370542671),(1268,96718234826095207838384153),(1269,12282380423),(1271,1121529914053034197),(1272,67103500276667713489895563),(1274,34155991687204313848209440),(1276,9003105606939157643476),(1278,1053937981860438159),(1279,1094503917034250410),(1280,126039482614154373628649498),(1281,1950159251549200416),(1282,136904835498156),(1283,981886983818403975),(1285,9298280541963685699792),(1288,999917328870596743),(1289,71939646533719417836322950),(1290,136905372377202),(1291,1491031),(1292,71939720181063231424790694),(1293,76171182144862937690120394),(1294,16309174453),(1295,4868357726708844525028054034284574),(1296,198467486580808),(1297,824242854582960266),(1299,12953387165),(1300,75264192524144450668519590),(1301,1657421977235554384),(1302,32342123337929554871451679),(1303,86871888822305),(1304,229256563949676),(1305,13577366650333239771216),(1306,16712106225),(1308,34155991687204313848217632),(1310,999917328870269063),(1312,12987070839973460172832),(1314,100957333602311148436799560),(1315,11142887365091109683214),(1316,3283912300070531317766),(1317,136349642842136),(1318,73450914515725943349526666),(1320,11806997176645314805792),(1321,14020088509751939129436),(1323,73148203422957272563351750),(1324,132506319511753),(1325,1121527164267323593),(1326,8855419042361449373723),(1328,128107668996300),(1331,12282306710),(1332,116009685147786),(1333,139099765014685),(1335,1950145502217682958),(1336,1058470171138973835),(1337,563013731270459424),(1338,9298239982621621100591),(1339,8855365002462174257199),(1341,8670969634721742708875),(1342,34155401386895302713409567),(1343,777501306705948911337808027674),(1344,549707643542602090121847193734),(1345,130857051955366),(1348,3394561215127013769238),(1349,118207768879242),(1350,100615985520787),(1351,133603213631654),(1354,16980074664),(1355,121510733349021),(1357,6774587278111916776881606179225670),(1358,4427691501835755520040),(1359,563013731203350560),(1360,8781695138456325701800),(1361,1139544862318362829),(1362,12282224775),(1363,1121518367435989142),(1364,16712106073),(1365,1925342),(1366,136903762043084),(1367,136904365957321),(1368,999917878961954951),(1369,119861130215514),(1370,136903761952921),(1371,12322934006825852985414),(1372,16712081624),(1373,139104932921525),(1375,12765628834200219279389),(1376,6309079233575879180302),(1377,9298212957725321977899),(1378,136905372663977),(1381,842273747645841542),(1382,34155401386880458299793430),(1384,1589821252104175642),(1386,4169432583403485921312),(1388,136905506881717),(1391,1067475172176052429),(1392,9335174031209609765079),(1393,1121529913650372809),(1394,8191178614880561479833),(1395,8191340771957957787802),(1396,13577366650333239771215),(1397,1121529911972421813),(1399,127558517186767),(1400,8781650092566125043851),(1401,8892330556458291216526),(1402,1288112508703596558),(1403,136355548913776),(1404,563016479982231584),(1405,179775788908616),(1408,1842034374364004401),(1410,1135012669683376192),(1411,133605830647955),(1412,120409073868934),(1413,15975290227836303171606),(1415,1121529913046376658),(1417,76171219038350535755956427),(1418,1121528812796502221),(1419,8670969628123868012742),(1420,14631010397),(1421,139104932995265),(1422,1094477525197996179),(1424,10201079841),(1425,4169450606598625550368),(1426,1071984268556034183),(1427,1089990971155439762),(1428,972895730904678534),(1429,856725236946700783730016108570),(1430,9150666055327558607046),(1431,1094492920843780243),(1433,16712106153),(1436,12886179873),(1438,626472924403076050965243756749),(1439,94568470143117),(1440,10552217697139460145183),(1442,1135044011537268916),(1446,70729798237272470224715911),(1447,4612095889978306199584),(1448,71939277589826895562850446),(1449,66526628028441),(1450,1747432393037717551),(1453,1441187618443493401),(1454,1819489987075645487),(1455,133605831155925),(1457,133606435135701),(1460,981904030141407378),(1461,98967791960231),(1463,1589821252104241226),(1464,3394610785512663367712),(1465,4169360520861242884110),(1467,96768768688297),(1469,8080642294216769265798),(1470,10551947455322220896270),(1472,9335052420824927109274),(1473,1414189110826254383),(1474,8191327264457341853834),(1475,114912791191752),(1476,1094495120403939478),(1477,1135012671227568284),(1478,8966135548799832473746),(1479,130304208887976),(1480,1094498968963571890),(1481,73450582456316567458594962),(1482,12282355862),(1484,8781668101465398689926),(1486,12765628834200420605963),(1489,8191322730618527391891),(1490,124259244040358),(1491,8781636581217151434894),(1492,8966104026902922166476),(1493,8338896709048270700678),(1494,37783101309035418944249882),(1495,10470228001),(1496,1071984269093101734),(1500,172633727918130),(1501,119311173255368),(1502,856730678146176996341057290266),(1505,193528878202912),(1506,1504264403250921486),(1507,113260301246479),(1508,1914091971288039472),(1509,7600896314770914394139),(1513,7600923336362504347663),(1514,1121530462466654360),(1515,102816283992218),(1516,8781668110263102259334),(1517,1094505567106941094),(1519,71937949244090909535092874),(1523,1116978479696125980),(1524,1117012564556595289),(1526,4827792903874025806038125906051206),(1529,12322906976431257542726),(1530,12322906976431257542670),(1533,136351656935452),(1534,138553096110173),(1535,986406529988247702),(1536,6530908598401405993108),(1537,6899802946929194852494),(1541,1004399485672153223),(1542,2170445636063934492872013892542489),(1544,132503232192687),(1545,222659493994568),(1546,1585329197416046624),(1547,1053947873034772511),(1548,136905372827824),(1549,12765628834750780792858),(1551,9187460452737296728210),(1552,13355929156955920621615),(1553,1135026963468754974),(1554,133606435135689),(1557,1818831),(1559,117657945710681),(1561,134704335896755),(1562,136353804386393),(1563,9298212923638247186507),(1566,1053925882802675799),(1567,1071953480082833547),(1569,15772401839),(1571,1071984816164249742),(1573,1818799),(1575,4427691501835755520039),(1576,10603733025),(1578,1080977172481056822),(1579,7600878300365559554063),(1581,1585329197147611168),(1583,8006850813222993854616),(1584,119311374590104),(1585,12886196257),(1586,9187563984943204278304),(1588,14967037982),(1589,8781708645408594673806),(1595,12282093703),(1597,8191075032089131860107),(1598,1117015313335664729),(1599,15973703839),(1600,71939794188743396533059756),(1603,16712007861),(1604,1121523862846480534),(1606,12765628834200420999194),(1607,13355924648408021327914),(1608,8043492070650799120522),(1609,71938687118358557056286871),(1610,6715326496793754263686),(1612,118209782366361),(1617,15089576277628300705802),(1618,8191345281055143190685),(1620,6899906535768945041562),(1622,133603213631623),(1623,34155253821948813988233265),(1625,8781492450084345192587),(1632,12282380463),(1636,118209782341791),(1637,1121528813333438615),(1638,8633760842366491402264),(1639,102816418168989),(1640,100617059377302),(1643,981870484633411611),(1644,86446239585456102966550542),(1646,4746623636261903210980570399236110),(1647,139104933011688),(1651,10551929455767118389273),(1652,16644980918),(1655,827014676003959742973000204302),(1656,117661569540174),(1658,2031731),(1663,1071952930192834726),(1664,8191075032088930541703),(1665,1441214007527989280),(1666,1441187618577702937),(1668,1621361843598065703),(1669,23878056036510077672480790),(1675,175929981149209),(1676,224308761436232),(1677,2398342472200047943722),(1678,12282175623),(1679,837770148085809267),(1680,563012632228634696),(1682,16711753881),(1685,8855491110951476633678),(1688,1135020366264770638),(1689,10551893420373096783898),(1690,1121529913650045097),(1691,1135024764043100249),(1692,623997044324505298113033273515),(1697,1071953480082833423),(1699,589330187723269991831885389990),(1703,128104380047494),(1704,1135043460169924701),(1707,10551803340134145040398),(1708,1135035763588415581),(1709,106114684543129),(1710,139104933011625),(1712,950361788171845811),(1715,133056477839526),(1717,15385679000908801204255),(1719,8781713157803979694253),(1720,55311713847557114474790943),(1722,8707921672963121168558),(1723,86441553765684210439553055),(1728,76169411027718040785748122),(1731,14630756445),(1734,14966579290),(1735,16712081581),(1737,1982551),(1739,16912711773),(1740,1121524412534620214),(1742,16106790991),(1743,16107814993),(1745,83567246254135),(1751,10551893420373096783894),(1752,86441406191725022686732313),(1753,14966972446),(1754,3948013102772724670478),(1755,3394610784961363705887),(1758,1491059),(1759,1491065),(1760,2031798),(1762,72542633213039198586929184),(1765,12765709907790410670106),(1766,16913219677),(1767,1585405621929902112),(1770,12282150951),(1777,34155548960842945191600160),(1779,138555109589116),(1781,1753270),(1783,14967070750),(1784,2031830),(1786,9150639005135377129515),(1791,8892402629997260775591),(1792,8043708243427744768027),(1794,14967038030),(1796,981871590655615111),(1800,8228216246803560079508),(1803,10604478497),(1805,8855491099955487432747),(1806,623994323982922476310088769550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c70882d713a1 0x129c66782cb1172 0x40407781af01da 0x176c077801b02ba) (w 0x20bc0ed8b7681df 0x18c45e282448203 0xf9c3b985f902e2 0xa6415582a9055e)) (q (w 0x183c30885ef0cde 0x96c0308daf1a16 0x4260588189040a 0x424252834510b5) (w 0x135c138826d093e 0x1bac2ed84df0362 0x6bc01286e304da 0x176c18c84df037a))) (q (q (w 0x3bc2fb801b0dd2 0x62c6e740ef98d2 0x42644c877d075a 0x1a240848ae90df1) (w 0x13841a084611066 0x1e6a084cbd70216 0x138408487a115d2 0x1e8c248845c8213)) (q (w 0x4243cc8d59182e 0x77a084cbd70216 0x1e2c23c845d107e 0xa4417a415d8f02) (w 0x62c0b286eb02e3 0x193430a8833138e 0x57408486b90d5e 0x15fc44384e50596)))) (q (q (q (w 0x2f5c08586e70aee 0xefc2ed841b09ae 0x129424f84a70afa 0x23fc0f88a4c8213) (w 0xa84084418b8bb6 0x2f5c16b859d0316 0x135c26f81d7035e 0x15f42bb841d0836)) (q (w 0x127c25285db01de 0xee41c240ef81da 0x1bfc5a786f48213 0x318c0c5cd9f0dde) (w 0x17f41188237037b 0x46c3b041df8086 0xe12122c7370f02 0x2e640ef83b9043a))) (q (q (w 0x75c0d78003009e 0x291a027c4df09ae 0x574030881b1012 0x57644384e50dce) (w 0x1e643b283790bc9 0x11e41af876683bf 0x6240ef42998236 0x1841d682990e1e)) (q (w 0x1b9c0ae877f14ba 0x2214cc88709ca 0x221c2fb896f009e 0x296c183841d0542) (w 0x137c26b84e501da 0x7dc2be83d30836 0x176c252849f094e 0x57414c8244809f))))) (q (q (q (q (w 0xefc027801b0dd2 0x15dc15081b10afe 0x106c26f84d7083a 0x127c25380ef0afa) (w 0x27fa027c5db094a 0x296c183804f0426 0x135c0eb81af01da 0x176c2be841b09be)) (q (w 0x57608d8c8c809f 0x43c11183a708b5 0xb9c5fd847b030a 0x25bc5158230830b) (w 0x18434086e91186 0xd041af845900ae 0x11ec1738bfa8447 0x6141bf83ad0446))) (q (q (w 0x7fc4a0885b0682 0xefc24f84a510ea 0x75c15081af09c2 0x176c20d84d709be) (w 0x35d20c2c4a7083a 0x247c0c281550a46 0x137c0eb81af009e 0x15f41e9841b09ae)) (q (w 0x3bc24f84a50bb6 0x7cc10e8888809f 0x1e04104876082ab 0x1e8c5168768830b) (w 0x5544aa41f38f36 0x6ec0d781c50012 0x67426f81c10dd2 0x13c20d83d304e6)))) (q (q (q (w 0x129424f84a701de 0x6ec0d7895b0bb6 0x106c619827309be 0x3bc0fb85db07a6) (w 0xa6c1884155809e 0x14a4296852309ea 0x2d4a111c1a90bb6 0x1e24390870b08f6)) (q (w 0x1ba408880a50f02 0x44624f84a50036 0x84c10b8889109a 0x176c2c6822305ce) (w 0x137c21082a48447 0x171a122c5db0463 0x135a14cc415099a 0xa6c14c82a985e2))) (q (q (w 0x8c2122c5db048a 0x167411181af0376 0x3bc07685db048a 0x88e0aa8575009e) (w 0x8c60bf82fd01f5 0x40437484fb03f6 0x256466c41018406 0x1cc62341fb99ae)) (q (w 0x41408085211902 0x6bc27481db03ba 0x137c18484d90b1a 0x2f1c66e88c48407) (w 0x1b9c45b822f0dd2 0xafc1708213042e 0x80c0d482e709ea 0x2a0c183858d04b6)))))) (q (q (q (q (q (w 0x12942ed84df082a 0x1407684a7093e 0x2e3404a8091000e 0x15d402780ef0446) (w 0x26a40e3420382aa 0x13a46ff4245835e 0x29641838527048a 0xc2452681008537)) (q (w 0x6dc26b801b03fa 0x176c0d481d703a6 0x1634101829b048a 0x3b424f84a50bb6) (w 0x1c00284a70aea 0x3bc0aa8223171a 0x7f62ed82a88203 0xb7c02b8bfd04b9))) (q (q (w 0x80e24f85db1212 0x1da438e810f04c1 0x1d843b2876d0ece 0x335c46d8616848b) (w 0x2ff445b8a1f048a 0x129c2ed8bec84c3 0x184385429b894a 0x98430b82ab1332)) (q (w 0x2ff440f8245145e 0x1e2c5d6872084c3 0x98412e80610f06 0x9140c88cd70c82) (w 0x12945fe881f145e 0x682122c4a7093e 0x914028816105be 0x7dc14d801b0dd2)))) (q (q (q (w 0x84c5264051894e 0xa6426c84e500a2 0x296c0d7830703fa 0x25408089d107f6) (w 0x140038b070122 0x15d42bf8223171a 0x3bc027825b02aa 0x3b424f84a50bb6)) (q (w 0x1da41268776809f 0xd82028c7af0f36 0x1e12048c5db04f6 0x1e0c3c589a50066) (w 0x8d2076c0610c7a 0x1dd2077c8f103da 0x1cf43cc8767049a 0x5562ed89068203))) (q (q (w 0xd9a077c5db01dd 0x1a241ec41ed8086 0x7f630687c30dae 0x6c1238213045d) (w 0x1c03942238bb6 0x30dc3d04245800a 0x1e2c3d786ab04bb 0x74c40a823084c3)) (q (w 0x75e25381af03ae 0x8c600d80d319a1 0xfa213dc95f1389 0x11e40254299875a) (w 0x7fc6f3885b1282 0x250214dc8750097 0x7fc6f3885b0db6 0x2b4425942a986fe))))) (q (q (q (q (w 0x13a157c3411b9a 0x2aa400642bf897e 0x12942ed82a9001b 0xaa2178c49f17fa) (w 0xee41c287d70b7e 0x242411781ed098e 0x12942ed82f10036 0x86c5c582c304da)) (q (w 0x15bc54a849f043a 0x6bc16582d503ee 0xa4025421b809e 0x22b43748c6903fe) (w 0x86c60c855b0ab2 0xb0c13684a50bb6 0x2a5424f821d1716 0xb2c25382d5116e))) (q (q (w 0x13c25f804f035e 0x7f469982588053 0x1ba4634800d0afe 0xafc08584a50036) (w 0x2f5c24f82d717fa 0x31a2006c1af0052 0x15e42bf81fd02ce 0x2448483d300ae)) (q (w 0x12942ed800d1966 0x382416b8bfd0216 0xa45eb84a7093e 0x6bc6c782d5035e) (w 0x318a006c1af0596 0x252c213404b8596 0x8bc1e984d30af2 0xb5410b81451922)))) (q (q (q (w 0x127c2ed81eb1966 0x2f5c16b804f094e 0x86c14d86e88437 0x129c252804b001a) (w 0xb5c24f8bd70216 0x3615f81af0052 0x64410c85b112a5 0x2ef42598c15074e)) (q (w 0x18343e188950d12 0x12e5fe806102ce 0x63c3c48c650f09 0x1e0c3c5870b16a6) (w 0x1ba463480a50096 0x2ff445b83ed0036 0x340ce84b70256 0x2f5c08584a7094a))) (q (q (w 0x6bc01482d7093e 0x6bc101800d857e 0x88c26385c68053 0x1ad4462404b8892) (w 0x24242ac80570257 0x91c0ce85db043a 0x127c00684a5098e 0x64602781af0096)) (q (w 0x15c0f081fb1189 0x273a0fdc233045e 0x216a101c4110886 0x12942ed81fb0322) (w 0x127c123800d033a 0x21d402781af0096 0x6bc25380290096 0x1bb2014c04f033a))))))) (q (q (q (q (q (q (w 0x1bac37186f7181a 0x1bc40c8cdcd0097 0xb7c01441fb8dea 0xa602784bf035e) (w 0x13f41288c1910b5 0x6746108c8f0a1e 0x2c4450421b83ca 0x88e39b874f0e16)) (q (w 0x21ec08e832310a9 0x2cac42b85370966 0x88c6bb87451846 0x1a9c30a86831046) (w 0x4760ce821b0d52 0x67439981910ec1 0x1e0c6ac804a8437 0x157c10d811d0e7a))) (q (q (w 0x7ec39d404b833a 0x12fc0ce84b90096 0x1294014801b0dd2 0x13c0d784a7093e) (w 0xb7c70b4029801a 0xa60d78029094e 0xa2025c4a7145d 0x2712014c1af05c2)) (q (w 0x4ac42d411d843a 0x15c2638559143e 0x87448488b7045e 0x12942ed82e70426) (w 0x127c00d8029094e 0x13c0d7811d001a 0x4ae0d7821703ee 0x1cdc3c581850edd)))) (q (q (q (w 0x1dfc15787a8830b 0x9240de41fb8f42 0x35ac3b041bd846e 0x91e17782ae8437) (w 0x86c1238d6b0ecd 0x1bd423c84b30d16 0x91c0fd878a848f 0xaa20fdc6e706a6)) (q (w 0x8bc2638559102a 0x4ac0de8213043a 0x6bc24f84a50bb6 0x6c01484a7009e) (w 0x6ba095c04f097e 0x8740fd422f837a 0x176c11784bf03f7 0x1dca117c81b035e))) (q (q (w 0x6443a9870f030e 0x12fc5e3881b0dce 0x12940c2822f0dd2 0x206c006804f093e) (w 0x64625380290256 0x6bc24f85db03f5 0x8dc095881b001a 0x12fc0c884a5094e)) (q (w 0x97414c4191809e 0x86a0fdc78b0efe 0x1a2434586a11326 0x1d943b38479182a) (w 0x2c458586a88437 0x1db43d48717191e 0x2b0c3c587a10eba 0x168c1748c8e845f))))) (q (q (q (q (w 0x183435181ff1282 0x292c37480611016 0x1d2c1078754848f 0x1ba403082470ea6) (w 0x1d6c08d89e484a3 0x36fc12cc1ff0ed6 0x47443a84fb110a 0xa40958191035e)) (q (w 0x127c25381f7001a 0x64610b878c8257 0x12fc0c882e70221 0x1ba2088c1f7023a) (w 0x1e9c6b58a2d042a 0x646632879f0f12 0x15c076888d0dd1 0x826104824d046e))) (q (q (w 0x10cc3cd8a030dbd 0x6462ed81910412 0x7040de8d4308a1 0x1dbc3ba86e90236) (w 0x176c0c880a50ee6 0x129c24f84a51b0e 0x1eba0c8c4bf0dda 0x8cc60c805703f6)) (q (w 0x1ba441b81c1037a 0x176c0c885150f6a 0x12fc253849f094a 0x6f60de878c8323) (w 0x6141d687ed0435 0x3b40808051047e 0xa843e18af480a3 0x147468b825b0c8a)))) (q (q (q (w 0x29410785b10e1e 0x1d92076c0fb0a2a 0x1843c0410195f2 0x16c46ac847901da) (w 0x1ba405285150202 0x12fc07d8191037a 0x129424f84a70dce 0xa409583e30222)) (q (w 0x3602781af001a 0xa613180510a29 0x1e12076ca670019 0x1e22080c73f03e6) (w 0x17c40c6870b056e 0xa42ec850f0202 0x2a3c374856f014a 0x13a40ed8c3f053e))) (q (q (w 0x25244d984dd09c2 0x3ec07684170842 0x12942ed82310376 0x3425c81f7093e) (w 0xa602782bf094e 0x1d4c3aa8a2d0e95 0x8ba052c74f0e62 0x137420a889b00a2)) (q (w 0x342ed825109da 0x3ec15f821f0052 0x127c253804f0972 0x14625386e7094a) (w 0x1c2c11187c513d1 0x18bc37340ed8f0a 0x1841034101847e 0x40439f8e1b04a2)))))) (q (q (q (q (q (w 0x3b402881d303aa 0x29425c821f001a 0xafc027802901f6 0x146252849f094e) (w 0x1c24058834111b1 0x1dd45e980ed8eee 0x14439a87730ede 0xafc24f84a5014a)) (q (w 0x14625380fb0052 0x2624442842d1365 0x1d7c05883ad0236 0x1d343b987770e12) (w 0x171a080c0fb0e6a 0x44627685e3082a 0x1bac52585a304b1 0x44442d88750202))) (q (q (w 0x127c25280510dd2 0x14601484a7001a 0x14400d81111b81 0x23a2028c029001a) (w 0x16d40ff4101833e 0x4ae42d837f1282 0x10b4197815b0209 0x91401581010256)) (q (w 0x8cc545805700e6 0x127c25285db187e 0xce40db8029094e 0x67a0c2c00d057e) (w 0x1054083810502b6 0x76c0ec84dd0842 0x6dc25385db030a 0x176c154415b801a)))) (q (q (q (w 0x7fc4478bf2830b 0xab4322885b1282 0x61416c83ff0cf2 0x8dc0ed84dd0612) (w 0x144014849f0bb6 0x3415f8339036e 0x6162528d9f02b6 0x31a45f3814718f9)) (q (w 0x63416c82a8831b 0x61411980570256 0x127c25285db1b3e 0xce40db80510052) (w 0x4ae0ad800d057e 0x25045fd8db503fd 0x444095415b90b6 0x3b43ba412b801a))) (q (q (w 0x3b639a874d0ee6 0x33bc0c2c8910ce5 0x31a411f83830ea6 0x3ec07684a5075a) (w 0x34120c6c49f094e 0x1d5c3a387c30c8a 0x3b40c6873f0e26 0x1ba407d82bf093e)) (q (w 0x129c014812b0036 0x1c2c11f818681db 0x1cdc3a7876f0f0a 0x6c01484a501da) (w 0x3b6253812b0dd2 0x5340c6c4790f15 0x1b5c0c0872105b2 0x27a432286470f86))))) (q (q (q (q (w 0x1cdc3c0874f0e16 0x6040308c688303 0x129c5e980fb093e 0x1843c24181894a) (w 0x3b40c081918e7e 0x144095801b0dd2 0xa415f84a7094a 0x1ba42528bc680a3)) (q (w 0x3415f805103d2 0xbe444240ed894e 0xac44cb86930c9a 0x74c26e84151572) (w 0x127c2ed824f046e 0x4ae25380fb09d2 0x13a424f8cdf02b5 0xa400d812b05b2))) (q (q (w 0xafc02881e9094a 0x3b60768c69001a 0x12e4195824710e9 0x6c07d80ed014a) (w 0x3402881e90dd2 0x129c15f804f0052 0xa409584a5093e 0xafc02881e90036)) (q (w 0xa625286f1001a 0x216c12882e3145d 0x6c16786e7033a 0x127c252824f03d2) (w 0x1e9412984a70972 0xa42ed804f001a 0x3b6253881a80a3 0x14602784bf00a1)))) (q (q (q (w 0x41421383cb0151 0x91410183190056 0x8cc54582c300e6 0x2dac5bb8111187e) (w 0x129c25285db05da 0x6c12584950352 0x351a039c00d0052 0x2a60d485db16d6)) (q (w 0x92c03982cf097e 0xa4027800d0036 0x416167802880e7 0x216a054c24b0151) (w 0x2946ae812b848e 0x1ba4171804b18d2 0x129415f81050152 0x13c25c84a7093e))) (q (q (w 0x1cc014819d001a 0x2a7c3b181de8097 0x10542bf84dd0362 0x13b44d985c1085a) (w 0x6742ed822f0256 0x1b9c252849f0dd2 0x12e424f84a5014a 0x2a4374819d00e6)) (q (w 0xa4253804f001a 0x129c039881b0096 0x7f417287a0814b 0x75c1668bfd14e6) (w 0x4442bf84dd0dd2 0x26cc2e0842d082a 0x2940d485db09da 0x3401480510096)))))))) (q (q (q (q (q (q (q (w 0x7fa006c4a5093e 0xdfc4a08de71006 0xedc4cb885b0d12 0x14425c84a5001a) (w 0x129c014819d00e6 0x294025849f009e 0x13c25f84a70dce 0x2b642088a1c801b)) (q (w 0x1e02014c00d1b82 0x1074150404b831a 0x2874006802904ca 0xeb4300400d801a) (w 0x1432014c5530a9e 0x1ba2027c505171e 0xeb43b74051847e 0xeb43b440738eee))) (q (q (w 0x32400c817a814b 0x26dc292401982fe 0x26440b40a98b22 0x2eec2bc409b8136) (w 0x4160d785950502 0x12c425a83ab1a31 0x9f410685e68223 0xbdc17a81cf0ba2)) (q (w 0x56e191820a8257 0x304206cc00d01b1 0x6063c68cc104ca 0x36f20c6c1e50f05) (w 0x67437541bd833a 0x7560dd80e083a7 0x2ca20ebc23f0aa1 0x1f9442383a30086)))) (q (q (q (w 0x12cc0ad84b083b3 0x191434482f705ea 0x56e30687c30c0a 0x1b420efc19d142d) (w 0x150463541e9801a 0x30641be83ea83e7 0x7ee2d98d0883ef 0x10920fec4bf160d)) (q (w 0x80e00683cb0886 0x346a103c78f13b9 0xc9403f420983ca 0x82e29f8bda80ff) (w 0x1f22106c1dd1a9d 0x2ca4189821586b6 0x2d8c61283068437 0x128c68089848447))) (q (q (w 0x1514592422f8252 0x9160ce86ee8463 0x6740bf833301f5 0x1ddc2cd8922848f) (w 0x93e2a289be8497 0x9461c381830ef1 0x94e1278cad0981 0x71418b820b02b1)) (q (w 0x6ba0acc25104a6 0x6fc001815917be 0xbaa128c54900da 0x9440ed889f19be) (w 0xc0ac8bdf033a 0x152403681bf0466 0x1b40df88a880db 0x6fe272823080db))))) (q (q (q (q (w 0x15bc18287490b85 0xe7425089eb06ca 0x138456a83a70dc2 0x8c412784eb0416) (w 0x91411f81c5062e 0x1b603686e90006 0xc520dfc1bf0df1 0x71400189490546)) (q (w 0x10b403681be8463 0x1e5c1188d1d048e 0x15bc2e1406d98ee 0x1b412781c5053e) (w 0x1e5c11886f31b26 0x1d143bf895080db 0x7c47741bf8e2e 0x91e0018b4c8463))) (q (q (w 0x1422127c23f15a9 0x9462a0835b15e2 0x94e3f7882518b5 0x19446a8b2f0011) (w 0x3340cc425980d6 0x19ac40887b88333 0x37344e2850f05c6 0x11245b98963175e)) (q (w 0x42a58d9f085a 0x1bcc1c385a70df6 0x187c37f425d8b52 0x169c37d845304ba) (w 0x16a440886f284bb 0x264c55586f684c7 0xf1c33b8667097a 0x258c22c83e10112)))) (q (q (q (w 0x1a8c12e847912f2 0x367c1c6866d112a 0xe1c4eb800d0a96 0x169c37d85a90de6) (w 0x169c0f486fa8113 0x29620f4c5a90de6 0x14cc1838329129a 0xc1c5718539001a)) (q (w 0x2ab44f789c31136 0x8aa0fbc4e503ee 0xc4c5778ba50aaa 0xdd4183422b8a72) (w 0x9a61e9826884bb 0x113c2bb83d3121d 0x2c43e6427d8b1a 0xa6e0068c2a8533))) (q (q (w 0x29c422800113e1 0x2ab42c88009129e 0x5cc4878579102e 0x1104224800d02de) (w 0x29e06b80dd0826 0x9820b7cc7b1089 0x12c4344888f14e6 0x323c27e417397fa)) (q (w 0x1a8437a86f703ca 0x2ff425882a38d12 0x5bc0cb816b129e 0x242778273102e) (w 0x2ab437484b90986 0x10b462585dd171a 0x29c06b80dd0826 0x275c0068aab0536)))))) (q (q (q (q (q (w 0x169c37d82b903d2 0x29e14585a90de6 0x48c0b5c2730aed 0x5be006819702ee) (w 0x5f402b838f0299 0x15ec18482730132 0x16a4379800d0856 0xae42d386fb0516)) (q (w 0x5aa139cbfd03d2 0x1b5c139416b87a6 0x12d4344868b111e 0x5ac227816f04ea) (w 0x10b40068aab0536 0x16a437982b9014e 0x169c37d89d70516 0x1bec0f4829b1b3e))) (q (q (w 0x5ae2d486f30b4e 0x5f40858a731779 0x1a24419817300ae 0x4220b7cbfd0962) (w 0x7b416f81570a5e 0x5bc0cb817702f6 0x2ab40b5857f0b1a 0x3455582750002)) (q (w 0xa6c05381e9085a 0x1bec2d486f313ae 0x2cfc1c241098b4e 0x11c1c2415783da) (w 0x55c0be803d0296 0xf416e852e807b 0x164416d82690772 0x2ab40008109035a)))) (q (q (q (w 0x2aac0f482b904ea 0x3405389d70536 0x16a437985a70df6 0x3426185dc807b) (w 0x10ac2b685c0808f 0xf402385dd099e 0x169c37d800d014e 0xf62d486f313ae)) (q (w 0x253a023c2590d0d 0x341e782750292 0x367c15184b4814f 0x166c6e2410983d2) (w 0x204428786e91b3e 0xf421681e9138a 0x11c55680a70002 0x16a437989d70882))) (q (q (w 0x1ba20a4c5a70df6 0x10b40a488110212 0x12fc22080470972 0x1bec4eb8aad014e) (w 0x4262d486f30b4e 0x1dca0a4cda305e9 0x1dd43b7827517e6 0x1a24326888f0292)) (q (w 0xc246cf84b50d26 0x35c2158aab12ee 0x169c37d800d07a6 0x275c224842d03d2) (w 0x52e01e85a90de6 0x1dd43b786db0ee5 0x19340a487770efa 0x7a46cf84b50d26))))) (q (q (q (q (w 0x1be037868682af 0x55a0b5c00d1555 0x2e4c037816b04fa 0x169c37d85470296) (w 0x1104224842d0572 0xa2c2d486f313ae 0x24aa037c109007a 0x92c3ba414b8a8a)) (q (w 0x230c0b581490efa 0x12d4349868d0c9a 0x1ba40a5827d1b3e 0x3401e810900de) (w 0x7a415c85a70df6 0x275c2208449085a 0xf614585a90de6 0x31ea037c31304b9))) (q (q (w 0x29c0a14109832e 0x108a0a4c3cf001a 0x3455683070a2e 0x5ae2a389ac82af) (w 0x281a0b7c4a71745 0x3740bd817d032e 0xe32035c06b094e 0x11ac19d84730ca2)) (q (w 0x2f0c233417388e2 0xfa43e1833b0d12 0x7b60b9810b02ce 0x92e10c84e51379) (w 0x22aa12cc0cb1729 0x1ac212ec3df0092 0x139469c42699202 0x9f62a28bb084e7)))) (q (q (q (w 0x259419d88c908d9 0xa8e18981d88537 0x382154c25b1981 0x151415142ad8382) (w 0x82e10586fa8547 0xabe23a847710dd 0x19b444a840308b1 0x12245568ba8856f)) (q (w 0x2e4437d42bf891a 0xb566b586fa8587 0x130216cc673071d 0x67427287e909de) (w 0x221c2618cde85cb 0x205c37d42e98df6 0xbb600089c485d7 0x139a177cb1d0df5))) (q (q (w 0x9143a642f18432 0xc46122885c85e7 0x2eba048c1ef0121 0xc5600d81ef859a) (w 0xc4218bcb210e11 0xc540c9c3170326 0xbf218bc00d0036 0xc960bf828310da)) (q (w 0xca617e82cb10d1 0x3240ba81271671 0x18c004432b82fe 0xca42ed87eb0656) (w 0x99c18b8271064a 0xc5c1948c6302fe 0x284a133c17f04ce 0x27c07f810303ba))))))) (q (q (q (q (q (q (w 0x2f5c6c081af045a 0x26d458e8c030186 0x12a40bf800d000a 0x49c4a240c38bb6) (w 0x8cc11a817511ae 0x1fac00481c30192 0x176c63180630186 0x2ce2031c26702fe)) (q (w 0xca2031c06305a2 0x18e0bf80630592 0x18e03181ef0505 0x18c18a801b0505) (w 0x2acc08b885e80c7 0x12bc2bf868b0dae 0x76c6e68d9f0b82 0x20a440e82fd085a))) (q (q (w 0x1bca061c19d02fe 0x64c006811783be 0x64a093c00d0036 0x30c0d74175801a) (w 0x12a400682db05be 0x2ebc2ed881b18fe 0x346f540c382ea 0x5d412c8c6282eb)) (q (w 0x30c093800d022e 0x49e36e87448187 0xb020bac11b0579 0x12fc05441938526) (w 0x70e1e786fa8153 0x1bea0eec2650df5 0x15d437d41ef8b22 0x8d62bc86fa845b)))) (q (q (q (w 0x1bea132c4bf0df5 0x157c2604267900a 0xa4e2b786fa84e3 0x1bea17ec5730df5) (w 0x163437d43158ada 0xc961e586fa862f 0xf72194c3cd0df5 0xf4c37d432b8abe)) (q (w 0x9b613686fa865f 0x1bea199c58f0df5 0x157c441426f84de 0xd1649086fa8673) (w 0x1bea1a9c9430df5 0x271437d435f931a 0xdf64e486fa86c3 0x1bea1bfc55f14ad))) (q (q (w 0x1b3437d43ab8faa 0xeee42786fa876f 0x1bea1e3cae10df5 0x2b6437d43cb93f2) (w 0xf3e5af86fa879b 0x1bea096c12d0df5 0x221c37d43d39726 0xf762b286fa87b3)) (q (w 0x1bea1efc6c70df5 0x2a3c37d43e1995a 0xf9e57586fa87c7 0x1bea1f4cb8d0df5) (w 0x2e2437d432d865a 0xfee30f86fa87db 0x1bea1ffc9b70df5 0x142c37d44039402))))) (q (q (q (q (w 0x105633086fa8823 0x1e4a20dcd350df5 0x1c8c37d441d8abe 0x108e2af85d48843) (w 0x22721eac3d50df5 0x2c1c37d44278abe 0x116e2af8ce888a3 0x1bea000c0010df5)) (q (w 0x2ea437d44198832 0x14e02986fa88c3 0x359a233c4970df5 0x24d437d44898abe) (w 0x113e22786fa891b 0x1bea248c4ef0df5 0xd0c37d41838306 0x125e2af8b448687))) (q (q (w 0x1bea1fbc55f07ed 0x180c37d44af92d2 0x12fe2af8b26896f 0x1bea260c8cb0df5) (w 0x157c1ed427584ea 0x134e28b86fa87b7 0x1bea26bcb0f0df5 0x26c37d411d823a)) (q (w 0x9ee13d86fa8137 0x1bea006c00d0df5 0x41437d40d981b2 0x93612686fa820b) (w 0x1bea0a4c1490df5 0x88c37d41fd83fa 0x11e02386fa8447 0x1bea0abc1570df5)))) (q (q (q (w 0x1adc37d44d989e2 0x80e10186fa89cf 0x1bea0fbc1f70df5 0x124c37d40a7814e) (w 0x6060c086fa8927 0x1bea15fc2bf0df5 0xbc437d42ed85da 0x18e03186fa85e3)) (q (w 0x1bea061c0c30df5 0x129c21440a98152 0x4dc1e88bfe89d3 0x13c611b82f689df) (w 0x13ce3a78b231b31 0x160227ac3bf02b9 0xec465744fb924a 0x140e1d689868a03))) (q (q (w 0x1d543ab8ab70e9d 0x36c421a89708a0b 0x14361df822c8a17 0x1456400845b0001) (w 0x192228bca310c8d 0x1476681823f1792 0xb0c228809507d9 0x129c2c043d387a6)) (q (w 0x17044ad8a048a43 0x7e4138452597aa 0x3fa0fcc00917b2 0xfac6cf402b8056) (w 0x2ae42834527874e 0x11cc60a4507885a 0x11e4288849a8a5b 0x60c213832a8937)))))) (q (q (q (q (q (w 0x2dbc2594427870e 0x14ce03389488a63 0x386c46189a104f9 0x22f448986110362) (w 0x105407d83a702d2 0x34c05581830546 0x104c43287cf00ae 0xe1c29986e90b36)) (q (w 0x129416386e7033a 0xa8c4ab8ae684fb 0x22f40d884a50a8a 0x9f401f837f18c6) (w 0x14cc37480710b36 0x12940ce80ab058e 0x15c373841310ca 0x1dcc0a3871e80e3))) (q (q (w 0xe9c0d081611032 0xfc01d80d3033a 0x1c41e483f507e2 0xa8c02b86e70156) (w 0x22da0a3c4a50826 0x12ca13ec17f02c2 0x6841d381611632 0x166c344853b0736)) (q (w 0x9f40b481470f86 0x1f2401f803b0dd2 0x34c252819d0156 0xfd41e480570dce) (w 0x25c004807107e2 0x1c6492841310ca 0x26440a3c11b0cfd 0x33d20d0c6f50dda)))) (q (q (q (w 0xd640d0818307ee 0xcec1df83871652 0x34c038819d01f6 0x25c373841310ca) (w 0x1f32038c4a50156 0xca41834147828e 0x8c41ba827112ae 0x151426f84a10e56)) (q (w 0x30d425a427d803e 0xe743e183a70d12 0x1d4443883650f9a 0xf5c19583050416) (w 0x56400f80cf04fa 0x25c055800900da 0x33e53480710dce 0x9140678a2302d9))) (q (q (w 0x67463140cf812e 0xe740c083bc82b3 0x19c04b832b07ae 0x33c03889310036) (w 0x5b402488b082db 0x33c498801b00ce 0xcec0d0416d80e2 0x1b9c0ac83bf0156)) (q (w 0x1c4067816d084e 0x1a5437a4181812e 0x264430688390dee 0x68637687c90dd2) (w 0x15041d287cf0829 0x6043e480030342 0x564195816d084e 0x1b9c067809700e2))))) (q (q (q (q (w 0x15141d240718156 0xe9c259416d807e 0x6063e485451182 0x1514349852b0749) (w 0x5b423684730302 0x56405583590942 0x1c606780710dce 0x166c5288d030ddd)) (q (w 0x37c41fd84151416 0x19ec322840f085a 0x5a4374860f0f86 0x15c1c980670082) (w 0xd64184819d077e 0x15145d340cf8de6 0x118c1ac80cf02b3 0x1dd2067c19d18c6))) (q (q (w 0x294437f89231a06 0xe9c1d983610b36 0x105442189371be2 0x1f0c46186450a8a) (w 0x1ba445b81650c22 0x22fc01f80450262 0xca4067846d0216 0x16941ac84a1033a)) (q (w 0x107c37380ab0de6 0x29fc43840cf80e2 0xfcc2e18df082db 0x25c0678b6907ae) (w 0x9c0048071083e 0x9f2038c09700e2 0x25c0758027004a 0xef41ce40cf80e2)))) (q (q (q (w 0x60410583648303 0x7c01380250006 0xc14195807101d6 0x60604b80cf07ae) (w 0x6c605855509b9 0xc1b28af3073a 0x14ec00f8027004a 0xe9c19d85308343)) (q (w 0x7c0138231074a 0x60410581a08463 0x3ac013802500f2 0xf5c182832b00e2) (w 0x2e62013c097019e 0x1504252821b04ca 0x9c209841f01a2 0x11e4118407980e2))) (q (q (w 0x82a067c6f50dfe 0x1e4071841f004a 0x1e6013809700e2 0x1f941de86b3019d) (w 0x1c41df80e31036 0xfc404b83db0a82 0x104c20f807906fe 0x86a067c027094a)) (q (w 0x1f7c5794181894a 0x246e6835b0966 0x15040c088a7074e 0x66c0b04181894a) (w 0xef44d1839a82c3 0x12941bf85410302 0xec0b041818dce 0x15041ad83a5007e))))))))) (q (q (q (q (q (q (q (q (w 0x6866318e170012 0xef41d188e7114d 0x3440d081810d66 0xf6c2a080ab019e) (w 0xdfc1f883f5012e 0x1294209841f00f2 0x29bc3494079804e 0x231c2478e170966)) (q (w 0x255c23981c70352 0x1044b3846d0a12 0xd5c2a08215007e 0x39c1d3872b00ae) (w 0xd5c00f82c70012 0x2ac03c83c90e56 0x107c2528071012e 0x29a45d2401f804e))) (q (q (w 0x7c0e182710083 0x1f240a54079804e 0x107c252807100f2 0x9c0e182710792) (w 0xd640204079803e 0x9c0e1827100f2 0x255c0374041803e 0x104c0ec8a690c86)) (q (w 0x1e62528545083e 0x8ac033825d12fd 0x2e1413884a51756 0x151436c83bd094a) (w 0xc1400f8071004a 0x1294209841f06fe 0x9c45d28041004e 0x2eaa00fc01f004e)))) (q (q (q (w 0x1bf42e183151896 0x1c400186eb0b46 0x9c00f8413094a 0x9c00f832500f2) (w 0x34dc0198708803f 0xd8c21a844b05f6 0x7c2548c2a804b 0x9e4c0875a803f)) (q (w 0x422020c01f13c1 0x104075406580ca 0x211a020c19d0006 0x1341a7819b1266) (w 0x1c401f892480e3 0x3dc07e87d7069e 0xc07180eb0082 0x237c11a4041833a))) (q (q (w 0x116c0ce82e3121e 0x110c224812f033a 0x674224851480e3 0x1340cd88bb02c2) (w 0x104c07b80710fae 0x67400180e301d6 0x26cc4eb40038082 0xc513819d0dd6)) (q (w 0x2582020c7c10007 0x1fc07a404d86f6 0x81a038c36f01e6 0x54a03ccc1905ca) (w 0x2ab403fc9e1003e 0x33e1d382f0812f 0x29ea071cc95129d 0x147c6b740e78946))))) (q (q (q (q (w 0x3de1e783ca81e7 0xc5c1fd8aa31559 0x6bc1cb8bde81fb 0x5ac1ff804f14e2) (w 0x7042a282650836 0x4be482807e8213 0x52e1db826f0011 0xc420a9c49d12b9)) (q (w 0x58617985a7001a 0x60602d811902cd 0x3f2056c0ad1945 0x13b424b40fd8002) (w 0xc8401c86628343 0x24f44b98081002a 0xeb40308a7d159a 0xe600684aa802b))) (q (q (w 0xbda0e3c7d302cd 0x19447e41d98c8a 0x37ac0da86c880cb 0x37aa103c01b001a) (w 0x170436582931982 0x178a0edc00d03b6 0xe42ed81b70732 0x6de103801b03b6)) (q (w 0x176c0dd8a2909b9 0x346f541db89da 0x3de00680f6840f 0xd5210ac85710bd) (w 0x12a4036829f012a 0x340ed81bb14ce 0x6dc0068c61040e 0x10d42eb41b79366)))) (q (q (q (w 0x86e0db8800840f 0x48c00380051501 0x34555412381aa 0x8c625384368457) (w 0xadc23c83fb0eb9 0x10b42d4863b0682 0x33c5f9427d8de6 0x16a431d84050a0a)) (q (w 0x12a413e86f3085a 0x8c425181b7094e 0x2440d740cf8a42 0x104413280a9029e) (w 0x24625181b70952 0x33e2908231019e 0x1bcc067801b040d 0x33e6c68741094e))) (q (q (w 0x9404387e110ad 0x1e343748d031c36 0xbdc11b81cf096e 0xae40ce828b05ea) (w 0x1b742548506804b 0x208c2e884b112f6 0x94323864b0dae 0x16b40068db718ca)) (q (w 0x584061847908a6 0x141c4bd4025833a 0x9437e40878962 0x3437985a10b92) (w 0x21c451a87688187 0x173c2bf87d10186 0x9145908479001a 0x1a2c36b86930c9a)))))) (q (q (q (q (q (w 0xd0c46682288187 0x42c1f18bd7098e 0xbdc20187d1046e 0x1934061826d0926) (w 0x342ed86930d16 0x2c8423c85c908a6 0x10e417f40c3848a 0x53e617861b0e1a)) (q (w 0x17240a7802502a1 0x141c25483230516 0xe9c1788363075e 0x30d42168453036e) (w 0x30c259800d0962 0x11e40ce82451642 0x365c2d283fa801b 0x367c25a84b3085a))) (q (q (w 0x962518e170942 0x30e33984c90969 0xc5c1fd8aa31569 0x942398d970b4a) (w 0x53e24f86f30722 0x6bc12485290ab5 0x81e56285db0b32 0x173c13c85a50b11)) (q (w 0x1afc10386ff0062 0xea437686e70cb2 0x10c421783a70dca 0x53c25884b3085a) (w 0x127c37986df004a 0x16b400d84a31c2e 0x1baa012c99d0722 0x96c4d780ab0542)))) (q (q (q (w 0x1b9c018810d04ae 0x1bcc37286ff0dda 0x18542518e17093e 0x16c524414f804a) (w 0x95c6ab80bd0172 0x1b9424186e70dda 0x127c37984b50966 0x18544ce84a31c2e)) (q (w 0x121c59e4025804a 0x367c103844d156a 0x176c0a78025074e 0x961c8801b0942) (w 0x1bac150825b12f9 0x43412b89af0156 0x17d437686e70dca 0x1bcc01286930c2a))) (q (q (w 0x962518e17093e 0x149a05cc4350969 0x37c458d86ef09e2 0x191434484b11b2e) (w 0x339c4c487c31b3e 0x1b9c372810d0166 0x9447b86e30dda 0x1bcc25184a11c2e)) (q (w 0x2dc1574025893e 0x2f61898b2c816f 0x53e23c882705e9 0x139a103c0c70849) (w 0x1c0014231893e 0x3ce29e80f28007 0x802124c19d121d 0x14e413941b98372))))) (q (q (q (q (w 0x95e0c4850a8403 0x2392048c5210121 0x14e412542738a92 0x1be2a2806e8497) (w 0x4ec27c801f08e1 0x49a13ec3590942 0xd8425a840702ca 0x1f0c31c882302da)) (q (w 0x340c35686450c96 0x1bbc37985a10dd2 0xe8449b83a70b36 0x42c1ac8545082a) (w 0x1be4231803f008a 0xca4098819d116e 0x1ba41c3818304fa 0x49e25081c3117e))) (q (q (w 0xfc093853b034d 0x49e19483590942 0x10544258a0b1be1 0xecc578834508da) (w 0x12842388329058e 0x5620b6c3590a76 0x21dc4ab41a786b2 0x1514187839b074e)) (q (w 0x15c033891b0dd2 0x31440b68473034e 0x12841ac846d048a 0x63c37b41a784fa) (w 0x246c4758e1b1586 0xd64236847300ae 0x9440ac86e90942 0x2b9c18388b30702)))) (q (q (q (w 0xe1c0c181a707be 0xca41228c5102da 0x12841ac846d08e2 0x15143df415984fa) (w 0x12840ac803f06b2 0x1db40c7876682db 0x18fa0d3c75f0ed2 0x42c0d382bd04be)) (q (w 0x6744318473116e 0x11445886e9082a 0xff411a825b074e 0x15141d0837b060e) (w 0x50c0b68359007e 0xe1c0c180070262 0x56409384a104fa 0x270c2d08054808b))) (q (q (w 0xff411a825b008a 0x1bcc3de837b060e 0x218c2a289250742 0x49c0a188b702da) (w 0x9f40ac8131007e 0x1c25083870306 0x13ea022c19d06b2 0x15601f804506b2)) (q (w 0x1694379812f08d9 0x15402283590942 0xd1202acdeb008b 0x1bac1ac80550b4e) (w 0x24946f54055808a 0x1541ac8045007e 0x235c0fc81dc808b 0x2e543c6839f018a))))))) (q (q (q (q (q (q (w 0x22c40e081db1a3a 0x15600d849f0bb6 0x2752093c1c308d5 0x70448b412f877e) (w 0x50e2bf850c8263 0xde15d80370579 0x12d4005811900e1 0x3d40b2880b0962)) (q (w 0x6242ff85f31046 0x9941f4400b8162 0x3d61d681ec80e3 0x56623c86370ff5) (w 0x204a06bc0d709dd 0x177a0b6cd1f082e 0x7543f84189822a 0x322448881ae834f))) (q (q (w 0xfac27282191996 0x77602f83c083ab 0x59a087c10f16fa 0x75437e41dd83ba) (w 0x127c25280390b3e 0xe9c37c81f9894e 0x6860d381a084a3 0x85c16b81f10401)) (q (w 0xb440d081af1952 0x42c08d8cf50dda 0x127c252803918d2 0x5540d741a7894e) (w 0x334467a84e50262 0x15c03080ab0dd2 0x31a40d3897302ca 0x127c25280391c0a)))) (q (q (q (w 0x12d43498615094e 0x2e1c07986e88263 0x18437b81a1035e 0x2df455f8c89063a) (w 0x7542728ccb021e 0x4c467a8b190dca 0x1a2430a88330df2 0xe412884b50d26)) (q (w 0x31a4253849f094a 0x1f440b040f39c0a 0x316c349864d033a 0x9a2079c0f31c0a) (w 0x2bea098c0af08ee 0xe3c1c6830d067a 0x4c42598689111e 0x18540c08169015e))) (q (q (w 0x4c61d6843d0872 0x90427185191315 0x1f0c32282f70486 0x11e422b869b02ce) (w 0x2fd443d84b30c32 0x19cc34986b9071a 0xeb421e84390262 0x2fcc28c85508263)) (q (w 0x68644886730d72 0x4542a9860b02c9 0x69405685eb09c6 0x195c34d830d0342) (w 0x11dc15786b10c32 0xeb421e843908f2 0x2104098805f00b6 0x8dc44641a1875a))))) (q (q (q (q (w 0x15c03086e90342 0x4c62cf85db0262 0x3c4660825b0119 0x704119823705f2) (w 0xf1430787c30c8a 0x1ba413485df02ca 0x11dc02b806100b6 0xe3a02dc43d055e)) (q (w 0x62202dc05b0d9e 0x195c186805b0232 0x15aa02dc43d055e 0xacc660858b04b6) (w 0x23611281c70dd2 0x1e343748b5b16b9 0x115c25d808d046e 0xe345fa801708aa))) (q (q (w 0x18ac3378645071e 0x183430887c30d76 0x16c02f80af02d2 0x6740b0859f0bb6) (w 0x129401c8c691c0a 0x11e420084a7093e 0x1af4157864f0cb2 0x10e421e847705fe)) (q (w 0x69c372401781e6 0x10f40ee810f0df2 0x6740b080f30262 0x129401c8c691c0a) (w 0x185420084a7093e 0x12cc34488330d26 0x2b40b24017802e 0xb043b4405b8302)))) (q (q (q (w 0x148c28481e103e2 0x1ebc4d98599035e 0x173c0fc87ad0f46 0x117c2b185690676) (w 0x225436b845d1836 0x176c02d860d1072 0x1ac41d3842d0b3e 0x4c400b84ad0752)) (q (w 0x3cc200819d02c2 0x129401c8c691c0a 0x212202dc4a7093e 0xacc17b823716ba) (w 0x5a43e1864505ea 0x45405685eb00be 0x6740b0805b0232 0x10f421c865918d2))) (q (q (w 0x381400b83a90d62 0x129401c8dbd01e6 0x127c37a84a7093e 0x224435c8552802f) (w 0x3840b6405b847e 0x129401c81c1172a 0x23600d84a7093e 0x5e04680170dc5)) (q (w 0x2361b580f9071d 0x127c2528cf50071 0x17ea00bc017094e 0x6043fd87cd00be) (w 0x129c6de803881e3 0x5e00b84a5093e 0x318c079c4951c2d 0x43e00d8017094e)))))) (q (q (q (q (q (w 0x5e08780ed002d 0x11c2076c19d1b81 0x4a43ee822f0fce 0x43e44581c3002e) (w 0x5fc00b816f00c9 0x1362032cbaf1036 0x5c39741198882 0xb7c361412982fe)) (q (w 0xd0404486f903ee 0x43c55586f50dee 0x15c16d80170b4e 0x5fc5d786f10252) (w 0x194076819d0dd6 0x99455040659036 0xc00440898a7e 0x4a60f286e88007))) (q (q (w 0x385a001c0c70005 0xac0d740c785b6 0xc032402b81a2 0x11244eb40039c2e) (w 0x1bac0bf81030263 0xe0018065033a 0x5fc00182df0055 0xe0638e1700ca)) (q (w 0x41c214801d0419 0x171c020801d802e 0xc04f817f0892 0xe0768e1700ca) (w 0x23c0d78c011ab5 0x1ec401f83b48057 0x2512020c0170332 0x10403a81af05c6)))) (q (q (q (w 0x1ec401f80cd0056 0xb7417080170332 0x1060bf80650006 0xb84034802b0011) (w 0x1ec401f80cd0082 0xc16e80170332 0x8a015c17f00ca 0x10600b87b10262)) (q (w 0x14c224894b0469 0x104004832f0132 0x1ec401f819d0dd6 0xc015819902fe) (w 0xb2015c01700ca 0x40c07f84470032 0x3340bf8017050e 0xac03281ab0006))) (q (q (w 0xe0ce86eb0b4e 0x6600b84490045 0x6401082a51b81 0x12fc215402181ba) (w 0x5ea011c01709d2 0x5fc00b80dd0042 0x8400182828043 0xae0018c628043)) (q (w 0x86001802118c5 0x5ba01fc0031671 0x86010800902fe 0x5c010812502ed) (w 0xc14180cd02fe 0x14ba001c02b007e 0x5c5a84021843a 0xfe23988608057))))) (q (q (q (q (w 0x72a020c0170de5 0x5c3484053839e 0x1a62d2804080cb 0x10204cca170081) (w 0x17b4088409f8fea 0x8ec322868916b6 0x36c440c87c30472 0x1f42063c0b300c2)) (q (w 0x26c460f40dd904a 0x5c1e6837d18c2 0x2f5408e40ff813e 0x27c00b83170207) (w 0xd6c0a58306820f 0x9942108aaf069a 0x201c32d413180da 0x1ebc28083b105f2))) (q (q (w 0xdbc23a8b5b0432 0x26246db8645074e 0x6fc3bf876d0f86 0x58c04f8065001a) (w 0xeca059c2050166 0x52e10c8a350666 0x1ba45ca883b1981 0x1b40a5879b0066)) (q (w 0x2cc3b287990f42 0x27c0988163002e 0x12ac07f81af020e 0x1040b1801702c2) (w 0x2ce04f8069036e 0xfec175809b16d1 0x2ff4258409b802e 0x25443e186890136)))) (q (q (q (w 0x6bc47a8bd70216 0x6dc020806501fe 0x1a4059826d013e 0x318419a81048137) (w 0x5c0d783cd1576 0x76a082c09f0167 0x27c2508131802e 0x52c08181048297)) (q (w 0x40e04f8017062e 0x31842e0832914c1 0x6bc1e681ef06fa 0x27a082c09f002e) (w 0x189418341318262 0xd44232822309ae 0xfe20a5c2650842 0x5b604f8017042e))) (q (q (w 0x25407282110509 0x176c5ca878d1982 0xcc3c14095802e 0x1ba406387610f0a) (w 0x58c032816d012a 0x1a404f814b0942 0x135a04ac6ff0082 0x25408240c78652)) (q (w 0x40c0b084a10262 0x41204ac09b00d2 0x128404f801703b6 0x5041f0800881cb) (w 0x9b40728bd7027e 0x1bac034809b012a 0x317a04ac0410b52 0x5c10c8ab90662)))))))) (q (q (q (q (q (q (w 0x11cc08e409b813e 0x7ac2ed8cfe81cb 0x25429086e68207 0x4c604a86e6820b) (w 0x2ce04f81ad0165 0x223c2048a350a09 0x85423c868916e2 0x1d3c1a080b310be)) (q (w 0x19400b85a90c76 0x6dc04f80a903de 0x27c08280ff0082 0x41400b80ff1566) (w 0xc2c159869e8167 0xeb4281825315aa 0x2a7a07fc7af14ea 0x2dc41df822d0afe))) (q (q (w 0xcec37480ff08f2 0x108424985870496 0x16b4032801704ca 0x3fe1028105013e) (w 0x41c07f800d0dfd 0x6dc05981af0082 0x3fe0b0809f020a 0xcec22c81430b9d)) (q (w 0x99421088330dae 0x21c00686890d16 0x3fc083804b0f16 0x2cc0d78041002e) (w 0x3604f8105036e 0x5c043c3170a49 0x138412740ff813e 0x2443748089020f)))) (q (q (q (w 0x2dc209fc09f00ca 0x18ec28283410812 0x3fc42f8479027e 0x316c1d68689111e) (w 0x343a7809b0eae 0x19400b85a902c2 0x6dc05981af0082 0x36098809f020a)) (q (w 0x26c3cd80dd18b5 0x1dcc559885900ca 0x6dc05981af001a 0x41404a809f002e) (w 0x2546d980951bde 0x1b8c00b81170506 0x3400d80f3001b 0x19603482c48083))) (q (q (w 0x2acc3a582550e35 0xf0a04ac6f30b52 0x9ca04dc6f30b42 0x1e340d7826f0422) (w 0x19404d81b71982 0x1a400b80950382 0x285204dc00d0036 0xe540aa40b380d2)) (q (w 0xe2079c21909ca 0x1e7204dc0690136 0x6bc0da8d71046e 0x1d446db8d5105ce) (w 0x19412280170b42 0x5c379800d0036 0x102c07740ff8dda 0x4246608b95035e))))) (q (q (q (q (w 0x19407f806d036e 0x3400d80690382 0x1b603480390136 0x1b404dc0171001) (w 0x3fe00b892c81df 0x6dc05980f3035d 0x24a450c40f380d2 0x2a407b85c1098e)) (q (w 0x176c0d683cd03de 0x6c034803901e6 0x3943ae40a9801a 0x1a42d480a31b6e) (w 0x1bcc05481af1566 0x3bc07f81b7002e 0x1b9c631806900da 0x1b40ce809a80db))) (q (q (w 0x67400b80948137 0x26c0db8a270082 0x106373806d00d2 0x3400d82590131) (w 0x7041f140418082 0x10400b880100d2 0xcda036c00d0036 0x140508095833e)) (q (w 0xf9c1e6801f16d2 0xe40db8041002e 0x16006806d00d2 0x7e03481b71529) (w 0x32440a2808f0129 0x17041498bd71966 0x1d642ed8103098e 0xe40db81af03d6)))) (q (q (q (w 0x3400d800500d2 0xbba047c04100da 0x40204ac06908a2 0x7ac04a80eb005a) (w 0x6c03481b7035e 0x2abc00b8041001a 0x6bc0f58759011e 0x6c1568039000a)) (q (w 0x1b40db800d0082 0x2204279400580d2 0x13842d4885f06ce 0x170403180070df2) (w 0x7bc05982d316d2 0x1bcc03483e7079a 0xab404884a9002e 0x1e006801b0082))) (q (q (w 0x1a2c3ab86d71239 0x12c42d4863b10be 0x7c6c78bfd00c6 0x33c0488007035e) (w 0x1bcc03481b7000a 0x10400d806d055a 0x6dc47a8017001a 0x16020806900da)) (q (w 0x1e00282c90081 0x674003821b035d 0x10400280690596 0x1e0128005802e) (w 0x3400d80650131 0x20c4021846e803f 0x2a5c137800905fa 0x34942c38055073e)))))) (q (q (w 0x6c03480171a3a 0x26400284a1001a 0x27c00f81af000e 0x27c0ed8a16800f) (w 0x1bcc00284a1000e 0x3142574007802e 0x9b447c82a70012 0x14006801b00d2)) (q (w 0x1600380171bd6 0x1e203840d1125 0x1bca006c0050da1 0x372c3b340178456) (w 0x7e0558b948037 0x183441c82a902e9 0x12c01f0f9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,1761313),(2,223),(3,3210093800228508590094),(5,129660651857437951351054361),(6,241),(7,91284746309640615218200616),(8,8670938089180433309847),(9,124836680667673518697349151),(10,279806186428275136117736734751),(11,15771517014),(12,1121514514984067207),(13,856725236208682401443369926682),(14,8597155634076401737878),(15,12282355735),(16,138554573168874),(17,65894390160749132589973619),(18,6752296510944224477215),(19,614073269779665566343715217440),(20,911200040096166714914433204272),(21,8781618566818373484686),(24,562982392370028573),(25,37783101309038718284587040),(26,827043686533867342118183862342),(27,172627285393419),(30,977368534273679392),(31,8634076146023963648093),(34,14698537099),(35,8006855318471955439730),(37,1135026966689980494),(38,76171219038350535756062925),(39,8781708649256550039720),(40,95665095450673),(41,1360118426701742121),(45,4169432579004432769056),(53,65894390201300223350005895),(55,8191322759209051291790),(56,8670915572832033456242),(57,1080977173152145472),(59,131953610063959),(60,76171514199767613636616366),(61,9262120979),(63,14497276111),(67,9335174015264073384050),(68,8671014649824275660914),(69,27808651554915339658027039),(70,827016490425869025852934111246),(75,136903627759820),(82,1080966170586767418),(83,986406529652744306),(86,1841989291702673418),(90,963870386419859479),(91,28110882937750955271315466),(92,1585314902959194137),(94,74962256325243360109060303),(96,190769629954080),(97,130576975418064995740811278),(99,1121520566727778418),(107,120410952949907),(108,968387731620257906),(110,1589871281359560736),(112,136901748514982),(113,4503237213224047345256951991951494),(115,1058466873409265803),(116,8634058129426297249996),(118,2031809),(120,47521746761534239977301490485610872850),(122,549711573879474204151287898126),(124,1080983771161509969),(125,105563720712225),(126,76473745654661374050680946),(131,70424098353073559821475872),(135,66196621593135342106681458),(136,15054128499941211496480),(137,1751932692720738310),(139,1753281),(140,136903627808882),(142,1139547609687761010),(143,139104933019841),(144,95662813470735),(145,67102983871424687523471507),(147,8191345281056015335538),(148,95664692748331),(149,117279825469335655615569952),(150,8191345281052122964082),(151,63774194625391914270318606),(163,27506087995559712257204246),(164,544759813907214513786699530354),(166,114857251103395488465649742),(167,4612095889978306265120),(168,58034269075629479643529248),(169,5111746643162070122198147643572380),(171,9187446938089654124658),(172,37782289530698984778358798),(173,10588845465211276337178),(174,104576031409769848825667615),(175,2973983),(181,124258102993071),(184,1441187618577711127),(185,549711573879658852288920027150),(192,10551947481160811274251),(193,999901933895303246),(194,184172560121888),(195,2398324453952106733582),(197,76171182054774999940988960),(198,8634004010904221769771),(199,37783101309053562094215200),(200,8855364983772758269967),(201,11584821020907001929754),(204,8191322748760469225625),(206,1581239),(220,9187555033275663048873),(222,1581171),(225,120410953375858),(228,999899733328912522),(233,1581110),(235,13577312604387119996975),(236,226503757791264),(239,1581143),(244,1974327),(246,549711573879325585363584671758),(247,136905640812658),(249,1058466322848104590),(250,27808651527870649867649038),(251,1121528812796248178),(253,1621353596187115559),(254,129203019341938),(255,136354073067610),(257,968391028141899890),(259,8191327264458147045523),(260,3947895998188907528239),(261,129205905178738),(263,32342123247850964247633934),(272,11142342363015744405542),(273,129207180558450),(276,136355549724784),(277,15772344434),(280,986407080079573106),(290,1499200),(291,8634008573885799587975),(292,106115355795602),(294,37783138130469271665631246),(297,34155401386890355515187232),(299,3210093800229515288601),(302,579423041812259350695613128846),(304,827020117424760862824603811854),(305,11745353783),(306,15772442738),(307,842271545871089778),(310,102816619585650),(312,15705333875),(314,986406526565662834),(315,999917878961709191),(317,9335174018562608398450),(319,15643361422852357505044),(321,12886147105),(324,932332544376094855),(327,130868618297737561342558240),(332,86441553675610017862246425),(333,7708211985079540732558256110395490),(334,136351925583930),(343,213311497658440),(344,1116998272919207993),(351,9187473964635958517874),(353,1017933926738837618),(362,15385147570105457532959),(364,1945599024791339022),(372,1139547610962870386),(374,76473745632143375913828466),(376,9187564034978768814194),(395,139104933027954),(397,9187564045973751161032),(404,120410819158130),(406,1049459124130234482),(409,136905641074802),(412,136352327688256),(415,4612194984014521827357),(418,986406529451376754),(419,7343049349592778218679346689310730),(425,8338928240844812271730),(431,8670811988389457387634),(432,1139547610761887858),(440,37782289530698984778358806),(442,8781650092016235233422),(444,8043600154838469697559),(446,1121511768218574962),(447,67103426741923787801411699),(449,34155069282441135797829663),(469,129208187142258),(476,16107839694),(477,986407080079966322),(483,9335174018015335997554),(486,136903694655602),(489,8338914727845095194738),(490,1017933924591100018),(492,1139547610090455154),(494,986407080079450226),(496,102816619225202),(497,102816619479154),(502,986406526230118514),(509,139104932790386),(511,1121520564311597170),(520,1139547610694467698),(524,990912328974811250),(526,16644751475),(529,136353267212366),(537,114856808354507320143347802),(551,1139547610090717298),(557,16644489331),(560,8080646800016024371314),(563,70729060313450380912541810),(564,2654107219811121707669984299500325437902733454),(574,37782879876059936313393181),(579,139103053766856),(580,127556637737075),(582,842273747041992818),(584,136904768397426),(585,8338910223695779127410),(588,138553297944732),(589,309519165923762284773973024800),(599,102816619348082),(607,981904029939548275),(608,9187464955233519591538),(613,1085498367650832557),(616,7932924206095166333062),(617,9187451443338951581810),(621,136904365760681),(634,104579868404599722252656671),(638,896344759624742151614636867626),(639,15975704609030874193934),(640,4169342507561641214001),(641,4169360520861243195424),(651,176480005816428),(653,6899906535768945041547),(654,4169450606597081784352),(662,1585388572453232672),(678,13578388967448719728672),(704,1753203),(716,139104932790453),(717,131954280636463),(725,1751966233395904566),(733,124523824041323385426673696),(745,7018337715373481954060030478090332),(747,100065759387672),(751,213856219643910),(752,100615985488010),(757,224851335921670),(758,224853617901608),(760,4169450592853186437152),(762,3547451),(768,9298240005716868702286),(778,3547423),(780,216059672625224),(782,1765477032278016054),(784,3186983),(785,3350823),(787,827011049595584393299989028878),(788,986406529854464205),(789,3481903),(791,23878683261842879380979743),(793,968374535870169230),(796,3383611),(797,128657223237738),(806,3547457),(809,1837534626315943990),(810,218258695880776),(813,224306009833544),(814,3219787),(818,181974812164168),(823,3481935),(824,3514703),(826,34457559077345613054541842),(830,106394622792125097779626016),(839,990912328102273183),(843,70730351788226114403811475),(848,3383659),(849,3416427),(850,34155548960837447029350425),(854,4169450593402942259232),(856,224306345377817),(873,118211392749710),(875,3416445),(897,86441110935733452277014553),(924,127558516924591),(936,136354073329754),(963,990912328974688403),(967,1135039612953567401),(968,131955757572208),(970,113261912186958),(981,13023883251232220504078),(985,968380033428299918),(989,1504264403250921542),(993,3383583),(995,2398328948755641090070),(997,12281323566),(998,10551947470165694996502),(1000,1441252493656334368),(1004,3383599),(1005,1585315452715278367),(1015,11806425149669892284448),(1017,1058473470210654343),(1021,10551947470165694996494),(1022,10551947473466041819150),(1023,16644489303),(1024,16644751542),(1029,1288059732078305294),(1030,2398342468351354470426),(1034,136904768675993),(1040,27808651518886542639063071),(1041,3514721),(1044,132504104542368),(1045,1957934),(1049,3383643),(1050,2892123),(1052,3416379),(1054,707150362641645626),(1059,118211460325578),(1064,2398292928205429145614),(1065,120407194820742),(1066,4206258514807447158802),(1067,1585335794418778144),(1069,136353267761230),(1070,117660630564928),(1071,138552827887740),(1075,12322785372643577421855),(1077,4503157976597392033060930657566774),(1079,213310893555784),(1081,76170369776458183301390358),(1084,194068164771872),(1087,102815008776326),(1090,136352328237120),(1095,3383631),(1096,238048629882912),(1098,3416411),(1099,1753209),(1106,911200039874571547719789625392),(1111,127556637876399),(1112,100617059385486),(1114,19647110820264355939139598),(1121,3481969),(1127,1585386373429977120),(1128,209461327626272),(1129,968361341193633926),(1134,8633918497494601515146),(1136,32340684347767820887670790),(1137,11142315338119445266446),(1141,2398292928205697581070),(1142,986391134678106271),(1144,71939720181062681064751242),(1145,121508921090200),(1146,12550733981),(1149,111611907031174),(1157,70730351792736862400036998),(1158,8080516178031825715357),(1161,14508844018487257410486286),(1162,1753143),(1164,131945757810735),(1165,131953072807985),(1166,1711436585461702748),(1169,13577366650333239574576),(1171,121510599155912),(1172,131954281717937),(1180,8781582533071002132619),(1181,1950076232918024206),(1182,4169360520860974448654),(1183,414379548592177184),(1187,999917328870744214),(1188,118209782145162),(1191,999919527894032538),(1202,13356005721448725102666),(1209,3246987262537337356302),(1210,10551803340134145040406),(1211,118211594543254),(1212,1558314196654440474),(1216,4464621016580431929376),(1220,3246987262537337356310),(1223,1585333594590093344),(1226,71939757254709658328088714),(1229,10588723864724345978906),(1231,12282150958),(1235,1022605575950266458566918889514),(1237,13577312604387052888111),(1241,16711876777),(1244,1818670),(1245,9150638968849547518027),(1248,136905238446247),(1249,136905574195416),(1254,614085362801592058547415859383),(1257,36272091640008665385730100),(1259,2031671),(1260,8191340772507713495179),(1262,1085473625149415592),(1266,292764214429433881),(1267,827009236169709322316370542671),(1268,96718234826095207838384153),(1274,34155991687204313848209440),(1278,1053937981860438159),(1281,1950159251549200416),(1285,9298280541963685699792),(1288,999917328870596743),(1293,76171182144862937690120394),(1296,198467486580808),(1299,12953387165),(1302,32342123337929554871451679),(1305,13577366650333239771216),(1308,34155991687204313848217632),(1310,999917328870269063),(1312,12987070839973460172832),(1314,100957333602311148436799560),(1321,14020088509751939129436),(1326,8855419042361449373723),(1333,139099765014685),(1339,8855365002462174257199),(1345,130857051955366),(1348,3394561215127013769238),(1350,100615985520787),(1354,16980074664),(1355,121510733349021),(1357,6774587278111916776881606179225670),(1358,4427691501835755520040),(1362,12282224775),(1363,1121518367435989142),(1365,1925342),(1366,136903762043084),(1368,999917878961954951),(1369,119861130215514),(1370,136903761952921),(1373,139104932921525),(1376,6309079233575879180302),(1377,9298212957725321977899),(1378,136905372663977),(1381,842273747645841542),(1386,4169432583403485921312),(1391,1067475172176052429),(1394,8191178614880561479833),(1396,13577366650333239771215),(1402,1288112508703596558),(1403,136355548913776),(1408,1842034374364004401),(1410,1135012669683376192),(1412,120409073868934),(1417,76171219038350535755956427),(1418,1121528812796502221),(1419,8670969628123868012742),(1421,139104932995265),(1425,4169450606598625550368),(1430,9150666055327558607046),(1433,16712106153),(1436,12886179873),(1440,10552217697139460145183),(1447,4612095889978306199584),(1450,1747432393037717551),(1453,1441187618443493401),(1460,981904030141407378),(1469,8080642294216769265798),(1472,9335052420824927109274),(1473,1414189110826254383),(1482,12282355862),(1486,12765628834200420605963),(1500,172633727918130),(1505,193528878202912),(1506,1504264403250921486),(1507,113260301246479),(1509,7600896314770914394139),(1513,7600923336362504347663),(1524,1117012564556595289),(1530,12322906976431257542670),(1534,138553096110173),(1545,222659493994568),(1546,1585329197416046624),(1549,12765628834750780792858),(1557,1818831),(1566,1053925882802675799),(1569,15772401839),(1573,1818799),(1575,4427691501835755520039),(1578,1080977172481056822),(1579,7600878300365559554063),(1581,1585329197147611168),(1585,12886196257),(1600,71939794188743396533059756),(1603,16712007861),(1609,71938687118358557056286871),(1612,118209782366361),(1618,8191345281055143190685),(1636,118209782341791),(1638,8633760842366491402264),(1656,117661569540174),(1658,2031731),(1665,1441214007527989280),(1678,12282175623),(1679,837770148085809267),(1680,563012632228634696),(1685,8855491110951476633678),(1688,1135020366264770638),(1691,1135024764043100249),(1708,1135035763588415581),(1712,950361788171845811),(1742,16106790991),(1743,16107814993),(1751,10551893420373096783894),(1755,3394610784961363705887),(1758,1491059),(1759,1491065),(1760,2031798),(1766,16913219677),(1767,1585405621929902112),(1770,12282150951),(1777,34155548960842945191600160),(1779,138555109589116),(1781,1753270),(1784,2031830),(1786,9150639005135377129515),(1792,8043708243427744768027),(1803,10604478497),(1805,8855491099955487432747),(1806,623994323982922476310088769550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x22c200bc0bf002d 0x91c004806704ba 0x4bc4e6402d800a 0xc04182833b00ae) (w 0xc4c07488470746 0x3640164039800a 0x44458402d8626 0x3437c4011972a)) (q (w 0x15600185808083 0x312a031c0030839 0x19e3748065800a 0x1d843b583ad1302) (w 0x1f0c32287d080d3 0x28b44cf406d8f9a 0x1c030899e811f 0x23c3d3822b0de6))) (q (q (w 0x1e241d6806d0156 0x26043e585ba8123 0x2443e687c3075a 0x26044cf409580d2) (w 0x24404a80ab075a 0x1f1a034c6f100d2 0x24608d89890b6e 0x316c4c7808510a9)) (q (w 0x1f0c44a868902ba 0x19bc13f40858c1a 0x20c03e8b010f76 0x28e4078865b0612) (w 0x16dc21f843b0852 0x168c21685b30b5e 0x11dc23a80910156 0x1f600283ad1042)))) (q (q (q (w 0xc2441984f50855 0x1f462d85030d12 0xd044108477010a 0x244055822b0eaa) (w 0xa741d686fd0b46 0x1a442d88010ffe 0x145554069800a 0x3e44c089b880fb)) (q (w 0x3400280690f3e 0xaa034c04119ea 0x83c4c480570156 0xb401c86e9074e) (w 0x10b459682650f46 0x2974114807f0626 0x1fa015c5450ed2 0x1bf42d086f3017a))) (q (q (w 0x151467a800d04ca 0xe9c4c0408380d2 0x1bcc01680390dd2 0x1bb404186fd0b42) (w 0x151467a800d0056 0x1bbc6e086f500d2 0xac0018df08057 0xea424084b28057)) (q (w 0xe63588110805b 0x1a601682b30bda 0x20e3c48d9f1301 0xd4c19481fd00e1) (w 0xa92038c00504ca 0x1244784085883e 0x2ac4ba40919162 0x4342428b9502b6))))) (q (q (q (q (w 0x70c4a48976812b 0x4b44854099808a 0x7b204fc0050137 0x28600280611b3a) (w 0x1e140f2823f1019 0x58c05087831796 0x70c247809a8143 0x70c50880a1000a)) (q (w 0x1943748897000a 0x53204dc07d0056 0x1a2c30a86d71b5e 0x2ac069867d0d26) (w 0x27c2398a97128e 0x1bcc0e18a110142 0x26c03286e90b42 0x1bf467a802b00fa))) (q (q (w 0x318c002800d0dda 0x2ec0b4409b82c6 0x1bf404d8dbe813f 0x26c04c88968137) (w 0x36fc37e802b19ea 0xbd2015c6ef0dfa 0x1448540998a2e 0x28e00280f48137)) (q (w 0x1772054cac505e1 0x208c6e740b3800a 0x347c37540bb8c96 0x141bf84cd0b4e) (w 0xac2e185990b2e 0xac2e385a50de6 0x2b5452e8972817b 0x58c374891b178e)))) (q (q (q (w 0x342708c4b1b3e 0x31600280bd085a 0x246c44886930fb5 0x346218d9f019f) (w 0x36600280bd085a 0x3641388739019d 0x10b406285a70dd6 0x2f60068d9f017a)) (q (w 0x2e5464989291a3d 0x62a062c1630382 0x36f2067c00d1236 0x2f400680cf018a) (w 0x3142a380ce818b 0x6444b940bd817a 0x1934681816314ba 0x31621687db0d26))) (q (q (w 0x33e0ac80250241 0x1d8200fc01f1311 0x13842e040a5814a 0x312c28786e90a3a) (w 0x366002831705da 0x11ec08e8a6b0e41 0x3643798db708e6 0x3e405286f9075a)) (q (w 0xfea06cc3171666 0x19437480d9018a 0x1ba40c8824c818b 0x3660b187af004a) (w 0x1e2c3e882d50c8d 0x3e405280d9075a 0x11e406e84b281cb 0xaba074c76d0ed2)))))) (q (q (q (q (q (w 0x26245448717087a 0x46c05580d306e2 0x23c06787a881d7 0xa2c2d580eb0456) (w 0x1445a7408f8802 0x7c0904025804a 0x1b43798407000e 0x46c012878b011e)) (q (w 0xac2d680e901b2 0xc9c5198034800f 0x7e32e8619063e 0x17c437811302c9) (w 0x18740618431080e 0x12cc016847f003e 0x223c46188230fb6 0x1924325864d0f86))) (q (q (w 0x1e843cd87d10c8a 0x39400387650f02 0x2f406285ad0516 0x25e2003c02b001a) (w 0x1f341c482910182 0xeb43d7899b0ffa 0x23440a6401f8236 0x266c3e680170522)) (q (w 0x29400f804b0236 0x4aa00fcc5501f2 0x27a012c1150bbe 0x5c544403580be) (w 0x60401a80250036 0x193430a88330dae 0x12cc34986890d16 0x1db43b0874b08f2)))) (q (q (q (w 0x53c14883708037 0x7c00d86eb0dfe 0x3405e86f5018a 0x5a2003c0070056) (w 0x223c34986150c4e 0x1fca00dc0050d12 0x11142e3401f838a 0xd650d846c804b)) (q (w 0x14623980dd1829 0x1be41d6805b00cd 0x15c0f6405f89c2 0x7044578011010a) (w 0xf943324011800a 0x12cc18f836d0692 0xbc433838d0fb6 0x224400486730d26))) (q (q (w 0x18411f80a307a2 0x367c37c80110dd2 0x34229805f003e 0x2bd2008c00709ee) (w 0x10b433984250c2a 0x141d6893d071e 0x22c40488468803f 0x1be4028801f00ae)) (q (w 0x7040b58309010a 0xbe00282710a8e 0x18470d859b11d5 0x34008802f0dd2) (w 0xeb402d405f800e 0x138401786e900be 0xbe008800d000e 0x1a4c62d842d0b8d))))) (q (q (q (q (w 0x1ba437c823f1122 0x4401782710e72 0x462c0800d0056 0x18e44d385671705) (w 0x1e1424387d10c8a 0xbe002878303ca 0x1ba401784eb0049 0x1402012c0051896)) (q (w 0x28cc014847f0b0a 0x230c270814d0b9a 0x191c32487390dae 0xcc28887d10dd2) (w 0x9c43c180250f16 0x442c0878500fa 0x1bb4003802b001a 0x961e383fa8023))) (q (q (w 0x2843d780950dd1 0x70c15f80510e52 0xbe01580250456 0xc04181844508c1) (w 0x151c0e0809080a3 0x28c02b80610dd2 0x3401784190df2 0x134a017c22b0386)) (q (w 0x82c54183070652 0xd741118009038a 0xf541ff804f06a2 0x16e29f826509b6) (w 0x8fc44886930185 0x1ba403086f9075a 0xbc00686f300ca 0xbe00386ed0022)))) (q (q (q (w 0x147202fc473127d 0x6bc2878abb09c2 0x8fc02f811d06c2 0x2ccc032842d0dd2) (w 0xd1a02fc31707f6 0x19a413c84bd006e 0x304c32a89d30d32 0x17342a6848108fe)) (q (w 0x1b5c4618823029a 0x192432586390d42 0x34ac3e886450c8e 0x343c2805f0f16) (w 0x4402d802f0f06 0x114c01585ad0dda 0xf1c4e14011800e 0xc241dd402f862e))) (q (q (w 0x16e0088dbc806f 0x13456f831b0831 0x70c29c84e502ae 0xf4c1328051004a) (w 0x11cc0a4404d800a 0x42c41e80931512 0x17141998461129e 0xf741dd80ab098a)) (q (w 0xf4c0e184530462 0x42c4c44065800a 0x2ab4383894f0162 0x294032842d0892) (w 0x19600286eb0386 0x1b64a7810b13c9 0x24c544803f0011 0xccc230894f0216))))))) (q (q (q (q (q (q (w 0xeec05584c50b8a 0x1413281c30462 0x5c44c4403f87ba 0x253c349810b0c9a) (w 0xfc2168aad18b6 0x140e186f9075a 0x253c2fa8bb8807f 0x26423086df051a)) (q (w 0x17142bf83330b9a 0x140e183bb098a 0x2ab4036870a810b 0x1e2c69580850892) (w 0x9940268065007e 0x70c37583d3004a 0xac02d8011000e 0x1e0088deb000a))) (q (q (w 0xae0f48d9f10e5 0xfe25a885701f1 0x232026c317023d 0x184471862d0ce2) (w 0x2ac21483091372 0x316a02dc0050dee 0x46c23c8c1b106a 0x11241bc87170e26)) (q (w 0x1bdc0ce805b085a 0x171c0cd801c80b7 0x1c2c01884490e42 0xa5c14a805b0f16) (w 0xac05580170162 0x2454376804d03d2 0x74c2d381d313ae 0x1e400f8712803b)))) (q (q (q (w 0x10ac56f84490612 0x9402881570462 0x2fc05886f30386 0x1ba403080ab002e) (w 0x169c076801d1896 0x64c471401f800a 0x1e405180651c36 0x253c56f86f70216)) (q (w 0x94028815704ca 0x20e431581c307a6 0x16a430686110de6 0x674030801f02d2) (w 0x3b400e8c4b0dd2 0x8c200fc0050b4e 0x2c4379870b0892 0x13f2015c0ab017e))) (q (q (w 0x1e40f2816502be 0x253c56f86f70216 0x1440ab84b904ca 0x6740e183d3004a) (w 0x143b08c4b0dd2 0x169c00f802b122a 0x760e9801d01da 0x15c1bc87fb0e0d)) (q (w 0x1bcc03f86d30892 0x7e05580bf0162 0x1403f844100dd 0x25dc51e80e28057) (w 0x25c0e184490056 0x77c379807f00a2 0x6f400e8163033a 0x2da015c00501da))))) (q (q (q (q (w 0x25cc0fa8b9d0762 0x183408d83bf112a 0xde44bb86f70e26 0x2ac00b80b1003e) (w 0x10b401581d3037a 0x15c58a807f0892 0x3b40ce809706ea 0x7408b83130a8a)) (q (w 0x34844b24017800a 0x7e3cd87a10762 0xec451e807b0ce9 0x11d40a387af077e) (w 0x10c37b801f10ae 0x211c58b804d0676 0x1a2425a84b1074e 0x5a430687c30d46))) (q (q (w 0x100401581bd002e 0x2c541b4807f085a 0x3b404b837500ae 0x7408b83130a8a) (w 0x1343b64017800a 0x202c3e1868910ae 0x15c00b87650e0e 0x25c216844906ea)) (q (w 0xac08b807f0626 0x15140de81d301da 0x24ea00bc005003a 0x12d408d869306f2) (w 0xc08b401d92e6 0xc48a4017802e 0x1222015c6eb003f 0x1401a40318612)))) (q (q (q (w 0x5e00b86e6806b 0x922026c0051855 0x16e1ec844f013a 0xfbc49c88d30855) (w 0x1fc189806b008e 0x1062032c0050a8a 0x1ae314834b06f6 0x25c0358065002d)) (q (w 0x275c2d485a70de6 0x321c0d7406583a6 0x1b641484e50996 0x1be00283d1040d) (w 0x170203cc00504ed 0x16c03dc3170986 0x169c4eb80050bba 0x70c053815280b7))) (q (q (w 0x24540028119021e 0x169c03289d7002e 0x1bb2042c07d00b6 0x23651389b3007a) (w 0x20cc36b891d0ba5 0x2ff460a86890d16 0x98c094847c811f 0x1da43d7879b0e52)) (q (w 0x5c378808d011e 0x1bdc032808513ae 0x275a032c05b00fa 0x14e403640859636) (w 0x674375806513ae 0xf646b0844e80cb 0x23626783ba80db 0x1fc6cf833f0dfd)))))) (q (q (q (q (q (w 0x1bcc37286ed007a 0x19400b81970b52 0x1be403e86f700b6 0x16e0028428802f) (w 0x11b2032c0050855 0x140be408f800a 0x24e00281768123 0x21aa04ac00502f1)) (q (w 0x144a74099800a 0x27e0028a10813b 0x2762050c0051561 0x145c040a5800a) (w 0x2de00281c8814f 0x329205ec00515c9 0x1434b40bf800a 0x30e00281828183))) (q (q (w 0x5ca062c00506e9 0x1414d40cf800a 0x3760028aa681b3 0x662071c0050245) (w 0x1409340e5800a 0x2160428016800b 0x1bcc24889dd03ed 0x275c27285a90b4e)) (q (w 0x1f400b80850f1e 0x1d610f8074802f 0x1ba2042c21f1329 0x87c64040e99992) (w 0x3be10f89fc81d7 0x2372078c21f09a1 0x87c23340f3843e 0x30610f80c081eb)))) (q (q (q (w 0x38a07bc2630dd1 0x87c04440e3843e 0x1bac00f80168113 0x3e63778017833a) (w 0x3aa018c1b10061 0x4ec01a40eb8a6a 0x6a4075403586ba 0xd4418384eb0112)) (q (w 0x14fc0388035010a 0x1ba01ac2650822 0xa04036406f8892 0x1b62d3828b07b2) (w 0xd82038c04700fd 0x192c28788230a5a 0x11a042cd030be2 0x11e04b807f060a))) (q (q (w 0x1fa044c017000d 0x47453540eb8892 0x169c03d80b281ff 0x22a036c9d700da) (w 0x373442386f50676 0x10b402b801d074e 0xc4c03f806b018a 0x5c00380eb012e)) (q (w 0x20ac07c806d0b4e 0x275c14585a90de6 0x1e07b86e70dda 0x1d140628057030d) (w 0x11c04b83130e2e 0x7ea00ec54501d6 0xc9c1f282211442 0x316c60a85130fb2))))) (q (q (q (q (w 0x1e2c01489ab03b2 0xa3c34986b9003a 0x1b42d387a91586 0x3e411f807d13ae) (w 0x762d486f3000e 0x1cf403582990f31 0x3ac02380970e22 0x356401b8a9a80d7)) (q (w 0xf45a7832708fe 0xeb462d8c15005a 0x2243c180290dce 0x223c461882300d6) (w 0x1914324864b0f86 0x1bcc00e82f70412 0x1bb42d3823f0b52 0x1c07c89d700da))) (q (q (w 0x2464104401d80fa 0x3e4376801d0f46 0x1e00f807d000e 0x1a00ec02f01f9) (w 0x7e375800783d2 0xbe18b8b3301fd 0x1b9a01bc0df12ed 0x5c00f804d0022)) (q (w 0xc41c7401181f2 0x545914031844a 0x7c0748010802b 0x3754110403d8b02) (w 0x7643ec807d1bea 0x5c2cf8339047e 0x7c00880df007a 0x29c5bd808e80d7)))) (q (q (q (w 0x367c5e1406d890e 0x1ee06b800901ce 0x1a4c03d8d9f1c39 0x18cc036805709fe) (w 0x2a9406f80dd10a6 0x13407c823f0022 0x1ae035803d003e 0x1b6026818d0ec1)) (q (w 0xa9401184d50165 0x1b4406407b81be 0x1b602687611c02 0x1a4c044c8cf13cd) (w 0x18cc02b84ff0ce6 0x38c03683ad151a 0x37c026807d00f6 0x13fc16c407b847e))) (q (q (w 0x3e4035807a8117 0x1604008801f007a 0x166c27f403d8df2 0x214a035c0df00ae) (w 0x1ee0e183ed013e 0x19c07c804d0105 0x14c0e689f48107 0x188c3ec800f0442)) (q (w 0x26043298df503b2 0x8fc1158083075a 0x19c01e800701f2 0x37c03d400f8802) (w 0xcc017878a80a7 0x1343b0878300da 0x2140c5402f847e 0x14c1158001005e)))))))) (q (q (q (q (q (q (q (w 0x3c07c823f003e 0x1340338011002e 0x31540134001807a 0x7e0008df0801f) (w 0x2d3c3aa80350ea5 0x3154042875d0066 0x134003874b0e9e 0x3e411f803d0022)) (q (w 0x1e2a013c01f00ce 0x1f43c1803300be 0x3e401e804d0ec2 0x17c2017c01f00ce) (w 0x1f43b380358a22 0x612029c0850eda 0x41c1d5405f847e 0xcec1c58309080a))) (q (q (w 0x14fc26d83ff009e 0x1c5a027c3ad04ca 0x2468e85f1199a 0x15c04881370276) (w 0x8fc21a84050116 0x17c0278085075a 0x7c013802f0022 0x19c00086f301f2)) (q (w 0x21e462d406d807a 0xbc11f806d00f7 0x30f2036c06701f2 0x32c03d8d370066) (w 0x17c0278085047e 0x9c017801100a6 0x437980f9003e 0x62a000c03d00ce)))) (q (q (q (w 0xbc042823f002e 0x19c02680f9003e 0x1be4000806d007a 0x400b8c628003) (w 0x2f409280b68023 0x5fc00b8b390506 0x400880070dd6 0x1e01680388003)) (q (w 0xae4000c00d0001 0x5e16480008023 0x200fc2d30001 0x504000402784ce) (w 0xce0998000805f 0x201cc13d0001 0x4d4000403d8272 0x14e1368000809f))) (q (q (w 0x202fc2cf0001 0x9ac000406d8596 0x20e16b800080f7 0x2045c0990001) (w 0xd7c000409790fe 0x27e05280008133 0x2052c2cd0001 0x2c2400040a787c6)) (q (w 0x2f654a8000816f 0x2062c8f50001 0x3d400040d781e6 0x2fe05f800081c7) (w 0x2073c48d0001 0x1a3c00040e9921a 0x306060800081e7 0x2008c01102a1))))) (q (q (q (q (w 0x1e1c00040f58a36 0x30e061800081ef 0x207cc1b90001 0x12bc00040e181c2) (w 0x3fe249800081fb 0x2080c8ed0001 0x2b2c000410387c2 0x217c0088ab28003)) (q (w 0x223c01841058de6 0x27d432284e10fb2 0x89a018c23f0fde 0x2fc38d410791c2) (w 0x3054242833b08e6 0x4263498673178a 0xce4085c1bb01c1 0x382086c19d017a))) (q (q (w 0x1a4c62d842d1382 0x2d0427f410f8166 0x8fc030810f0c2a 0x20e04181ae821f) (w 0x2cc13880f90179 0x2a7205ec07d1b7a 0xf9428981d1064e 0x12d425981d70aa6)) (q (w 0xeb434986b90062 0x1842cf87a71122 0x2f4018c423047e 0x1f40338dbd021a) (w 0x23ec07440bd8df2 0x2c143b980f7017e 0x6c60a8a4108e6 0x144400a842d0142)))) (q (q (q (w 0x6743be877500e6 0x214200ac40100c2 0x43c00a40a1847e 0x172a00ac5810216) (w 0xebc627858308fe 0xa40eb854d0142 0x224434986b90dbe 0x71418c84888143)) (q (w 0x23c02480f4817f 0x15842e584731a62 0x30400480b701b2 0x1172047c7830f16) (w 0x294c2f58563022a 0x1e0401f804b0d62 0x205438580bf011e 0xa40eb84e1075e))) (q (q (w 0x1a4c35486b90dbe 0x17402c810b0d0a 0x29dc3c186010142 0x16b43c5819d0ede) (w 0x19c0ce876f1406 0x19c6de801519e2 0xce200ac0bd00fa 0x36f400a819d0062)) (q (w 0x38200ac07d00ce 0x1c4c02d8815099a 0xa608886b1085a 0xc6033819d0b35) (w 0x1ac401480d30e25 0x16a014c02d0222 0x112440a80d3099a 0xa400981d8805b)))))) (q (q (q (q (q (w 0x19c01888910d26 0x6743bb87af0f0a 0x2f400a879115ee 0x4e00686e71b7a) (w 0x8e411d806905e9 0x89a00ac6450d12 0x188c05681b303ce 0x6cc0834029815e)) (q (w 0x2d6c11d8b550c42 0xa400386930c9a 0x36bc04080af0476 0x18400a87c302ce) (w 0x4a003c0150fb2 0x406b4013809a 0x385a014c067008a 0x1540094031814a))) (q (q (w 0x8e18c80228027 0x63a01fcac10201 0xb4070404b890a 0xb406281a2805b) (w 0x1694379810b01e2 0x36f40098067154a 0xfe02b803e805b 0x91402ac02d08b5)) (q (w 0x1a4c1d6808880b3 0x18cc03584230ce6 0x19c02dc41d01be 0x1be402a802d0026) (w 0x7cc11f803e80bb 0x11401486f90002 0x1ec150400180ce 0xdc03f80df097e)))) (q (q (q (w 0x16402e8001083a 0x602a802d0026 0x16a014c64d1a05 0x437c80db0512) (w 0x154016801300ce 0xe402780228003 0x13c004841d01b6 0x4c0008055007a)) (q (w 0xb40314001805a 0x60de800d0002 0x19c6d780ab01f9 0x95a009c0010186) (w 0x8e3b7870900e6 0xb638582ab0e9d 0xc2421683bb0ee5 0xde43384b517ea))) (q (q (w 0x4442801d00e6 0x19bc5e9807d0eea 0x1c0c3e186890c22 0x1c243b7874d0e6a) (w 0x34011403f80ce 0x19c39a803f0de6 0xdc033402381f6 0x10643b940378002)) (q (w 0x282c2168b1310ae 0x1cc054853909ca 0x221442e8037074e 0x1dd400080230efa) (w 0x18443378bd300fa 0x1cd438187c30d12 0x19c384876f0e9a 0x21437c402381f6))))) (q (q (q (q (w 0xfe0338001003a 0x19c01f8383001d 0x4012403f8df2 0xfec216800a804b) (w 0x27a432580250f02 0x1c2c3a7885b005a 0x403386f9007e 0x400e8dc08017)) (q (w 0x8c07d8deb0016 0x1be41c186ea8017 0x18bc375401d80ce 0x19c00081f7046e) (w 0x543e1880a805b 0x1842d1862f0e2a 0x740168de70dd6 0x8c07d86f100ce))) (q (q (w 0x78c03440158016 0x22d44898689056a 0x1c140b480070f86 0x18ec2d48c570e9e) (w 0x5437980b510be 0x3ec033807d0016 0x1ca003c6e70046 0x19c0308037001a)) (q (w 0x184433780010186 0x2e00987c30d12 0x8fc11281b1014d 0x18ac020800100ce) (w 0x19c03080130c22 0x3ec00ac0010186 0x1e37380070dde 0x3f200ec0010455)))) (q (q (q (w 0x21a011c0010bc2 0x1ab2016c001003e 0x94176850f1b3e 0x437c823f0006) (w 0xccc2e2402580ce 0xcb404e8307124e 0x70c1a28051000a 0x1fba01bc0010072)) (q (w 0xfe1d680030176 0xaac3aa80350eb9 0xd637c800300ce 0x1c5c388849b0e1d) (w 0x19c01b803f006a 0x1f401286f90006 0x248a01ac0070dde 0x27a432488c31b3e))) (q (q (w 0x1c2c3a7878b0f06 0xc03e8025006a 0x19c37786f9047e 0x2292016c02d004b) (w 0x94c34682ab1186 0xeb411f84350172 0xb403b87950bae 0x1bbc01286f30506)) (q (w 0x26ea012c07d00ce 0xcec0798be91302 0xc9c30c865f148a 0x28e4239837307ca) (w 0xeb46f189ab18b6 0x1914447823f0802 0x1924461864b1046 0x1c42d80030fde))))))) (q (q (q (q (q (q (w 0xac403e80670dde 0x9440086f9004a 0x23cc04a4025801a 0x84c02480ef01e6) (w 0xe401181010132 0x94029800700ce 0x37c07e40238002 0x407e402d8002)) (q (w 0x2da42e24035804a 0x6bc26381ef06fa 0x37c407f810b014e 0x178401e80e70426) (w 0x1c016803501aa 0x1340118001004a 0x1bac0238914800f 0x9603080a28047))) (q (q (w 0x28a016c05f000d 0x2cc29c86f90386 0xd6000806700c2 0x154434e823d09c5) (w 0xeb4574854d1826 0x1a2430888c30d4a 0x14440588daf0f86 0xb437c803504c2)) (q (w 0x18405985390b5a 0x19c6d786110cde 0x245403e86f70162 0x1b9c37586e30de2) (w 0x1bac4eb8007033a 0xb60268007033a 0xd64d9806d035d 0x247437f4017802e)))) (q (q (q (w 0x10b4258868b0dae 0x3437c86f7002e 0x17c052803717fa 0x1c03e802d122a) (w 0xac00381d313ae 0x9ea003c007033a 0xc5c55a8b330916 0x1c000801f07f6)) (q (w 0x415f8004802f 0x9403340058066 0x34c40c7878a804b 0x70c37c80250f06) (w 0x19c003800101d6 0x5e0068915002e 0x1600b80051229 0x26c04f83770939))) (q (q (w 0x70c03782c3004e 0x406380070982 0x1f400286ee802f 0x2ccc04140058dd6) (w 0x7e000801f062e 0x2f4c3b7801b0965 0x1c22480eb00e6 0x1df423c810500ce)) (q (w 0x1bc200dc0050ee6 0x3ac37c823f0c5e 0x7c0828067000e 0x7a4002801f0036) (w 0x1bac4eb86e70dd6 0x14c17480b2800b 0x2c3b8401b8002 0xe1c3bd87750b42))))) (q (q (q (q (w 0x5400d80010186 0x39a005c07d000a 0x2411381e1005e 0x30405381030362) (w 0x4c308862b070e 0x19c00080c300c2 0x4600886f2802b 0x3140068bfd0866)) (q (w 0x1c0708c990376 0x4c30686d700a6 0x400586ff002a 0x1a009c07d000a) (w 0x6e00080531932 0x4c00d80110ea1 0x1f400586ff002a 0x1663186e7000a))) (q (q (w 0x9d2005c0c90511 0x460038001019a 0x22a009c01d1bd5 0xa42d4885f0212) (w 0x24c04a80c900ae 0x19c3798039000e 0x217c025871a802b 0x65400dc5a90c76)) (q (w 0x3043798007002a 0x2c071401580ce 0x1bbc03b8015008a 0x19c01c80110de6) (w 0x4c00f80070002 0x25c049400b800a 0x1c066844900f2 0xe12008cdeb000a)))) (q (q (q (w 0x244021803b0042 0x80c04b830701c6 0x334224807901ba 0x7c003800100ce) (w 0x6c3794015800a 0x1bbc03383b9002a 0x1c00881950932 0x2c0028013003e)) (q (w 0x1be400280010046 0x1c44eb800e8017 0x19c06686f90406 0x2c00280070002) (w 0x3400586ef1002 0x32c07e400b8056 0x1c00080050016 0x34418c8064800b))) (q (q (w 0x3e02f80048017 0x2cc224808d002d 0x140038001014a 0x45c0024011801e) (w 0x216a008c07d0022 0x2c004802f019e 0x67400380030386 0x19c5e3807d0182)) (q (w 0x4002800d1b3e 0x67400888010022 0xf3401a4003800a 0x1c00280010892) (w 0x6002819d1bd6 0x216c0ff87ab1481 0x3c0ce86f91bce 0x1403e86f70006)))))) (q (q (w 0x46cf8067178e 0x60028031001a 0xf403a801901d9 0x143d9806701ca) (w 0x6746f58001000e 0x4d000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h59 h72 h92 h94 h95 h112 h115 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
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
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2572373 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1072 u81 81),Z2170,Z3445⟩,⟨(R u1 Z417 1),(R u94 (R u82 Z1319 82) 94),(R u48 Z2343 48),Z3738⟩,⟨Z613,(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨Z778,(R u98 Z1948 98),Z2966,Z4104⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u55 55),Z2214,Z3498⟩,⟨Z488,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 Z2422 127),Z3801⟩,⟨Z643,(R u34 Z1802 34),Z2787,Z3949⟩,⟨(R (R Z828 u72 72) u112 112),Z2008,(R u63 (R u59 Z3024 59) 63),Z4132⟩⟩,⟨⟨(R u65 Z232 65),Z1197,Z2252,Z3596⟩,⟨Z536,(R (R Z1473 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3849⟩,⟨Z664,Z1866,(R u127 Z2846 127),Z3978⟩,⟨(R u115 Z961 115),Z2070,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u115 Z961 115)⟩⟩,⟨⟨Z320,(R Z1259 u17 17),(R (R Z2302 u47 47) u61 61),Z3649⟩,⟨Z558,(R u94 Z1541 94),Z2647,Z3881⟩,⟨Z719,(R Z1900 u97 97),(R u59 Z2914 59),Z4053⟩,⟨Z1023,(R u34 Z2119 34),Z3318,Z1023⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1083 18),(R u59 Z2184 59),Z3458⟩,⟨(R u1 Z424 1),(R u94 (R u82 Z1332 82) 94),Z2362,Z3758⟩,⟨(R Z617 u92 92),Z1746,(R Z2750 u125 125),Z3925⟩,⟨(R u48 Z784 48),Z1962,(R Z2989 u50 50),Z4112⟩⟩,⟨⟨(R u65 Z130 65),Z1156,(R Z2221 u123 123),Z3538⟩,⟨(R Z510 u66 66),Z1397,(R u127 Z2428 127),Z3809⟩,⟨Z648,(R u98 Z1826 98),Z2794,Z3957⟩,⟨(R u82 Z906 82),(R u48 Z2013 48),(R u63 (R u59 Z3037 59) 63),Z4161⟩⟩,⟨⟨(R u65 Z239 65),Z1212,Z2259,Z3617⟩,⟨Z543,(R u94 Z1527 94),(R u115 Z2626 115),Z3855⟩,⟨Z668,(R Z1877 u33 33),(R u127 Z2852 127),Z4032⟩,⟨Z970,Z2091,Z3177,Z970⟩⟩,⟨⟨Z343,Z1271,Z2324,Z3665⟩,⟨Z563,(R u94 Z1547 94),(R u115 Z2680 115),(R (R Z3900 u8 8) u72 72)⟩,⟨(R (R Z749 u31 31) u47 47),Z1905,(R u59 Z2928 59),Z4061⟩,⟨(R Z1044 u17 17),(R u34 Z2132 34),Z3325,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1103 82),Z2197,Z3464⟩,⟨(R u65 Z440 65),(R u59 Z1351 59),Z2374,Z3763⟩,⟨Z628,(R u115 Z1780 115),Z2755,Z3935⟩,⟨(R u48 Z793 48),(R (R Z1984 u47 47) u55 55),Z2995,Z4120⟩⟩,⟨⟨(R u1 Z195 1),(R Z1179 u95 95),(R u48 Z2228 48),Z3547⟩,⟨Z518,Z1404,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3827⟩,⟨Z653,(R u98 Z1836 98),(R Z2802 u114 114),Z3964⟩,⟨Z917,(R u48 Z2028 48),(R u59 Z3075 59),Z4165⟩⟩,⟨⟨Z293,Z1223,(R Z2275 u112 112),Z3632⟩,⟨Z547,(R u94 Z1532 94),(R u115 Z2633 115),Z3866⟩,⟨(R Z695 u30 30),Z1886,(R (R Z2883 u55 55) u64 64),Z4039⟩,⟨(R u18 Z985 18),Z2103,(R (R (R Z3201 u30 30) u61 61) u64 64),(R u18 Z985 18)⟩⟩,⟨⟨(R Z347 u72 72),Z1280,(R Z2328 u125 125),Z3686⟩,⟨Z581,Z1606,Z2691,(R (R Z3906 u8 8) u72 72)⟩,⟨Z757,(R u34 Z1918 34),Z2948,Z4068⟩,⟨Z1058,(R u98 Z2148 98),Z3335,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1115 82),Z2205,Z3491⟩,⟨(R u65 Z449 65),(R Z1362 u31 31),(R Z2378 u112 112),Z3773⟩,⟨Z633,(R u115 Z1792 115),(R Z2778 u50 50),Z3940⟩,⟨Z809,Z2002,Z3004,Z4128⟩⟩,⟨⟨(R u1 Z212 1),Z1184,(R u48 Z2236 48),Z3589⟩,⟨Z525,Z1447,Z2488,Z3832⟩,⟨Z658,(R u98 Z1841 98),(R u127 (R u115 Z2837 115) 127),Z3970⟩,⟨Z951,(R (R Z2061 u72 72) u112 112),Z3085,Z951⟩⟩,⟨⟨Z314,(R Z1234 u72 72),(R (R Z2297 u47 47) u61 61),Z3639⟩,⟨Z554,(R u94 Z1536 94),(R (R u115 Z2642 115) u123 123),Z3875⟩,⟨(R u94 Z707 94),Z1893,(R Z2907 u128 128),Z4047⟩,⟨(R u82 Z1008 82),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z351 u72 72),(R u18 Z1297 18),(R u48 Z2332 48),Z3706⟩,⟨Z596,(R (R Z1631 u31 31) u64 64),Z2710,(R (R Z3914 u8 8) u72 72)⟩,⟨(R Z774 u95 95),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4076⟩,⟨Z1065,(R u98 Z2157 98),Z3405,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1074 u81 81),(R u59 Z2173 59),Z3451⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),(R u48 Z2344 48),Z3739⟩,⟨(R Z614 u92 92),(R u98 Z1736 98),Z2739,Z3919⟩,⟨Z780,(R u98 Z1950 98),Z2971,Z4109⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u55 55),(R Z2217 u123 123),Z3506⟩,⟨Z497,(R (R Z1391 u92 92) u123 123),(R u127 Z2424 127),Z3803⟩,⟨Z645,(R u34 Z1810 34),Z2788,Z3950⟩,⟨(R (R Z829 u72 72) u112 112),Z2009,(R u63 (R u59 Z3025 59) 63),Z4158⟩⟩,⟨⟨(R u65 Z233 65),Z1200,Z2253,Z3613⟩,⟨Z539,(R u94 Z1478 94),(R u115 Z2621 115),Z3850⟩,⟨Z665,Z1867,(R u127 Z2847 127),Z3979⟩,⟨(R u115 Z962 115),Z2076,(R (R (R Z3120 u92 92) u123 123) u128 128),(R u115 Z962 115)⟩⟩,⟨⟨Z340,Z1262,Z2309,Z3651⟩,⟨Z559,(R u94 Z1542 94),(R (R Z2671 u50 50) u51 51),(R (R Z3895 u8 8) u72 72)⟩,⟨Z724,(R Z1901 u97 97),(R u59 Z2915 59),Z4054⟩,⟨Z1027,(R u34 Z2125 34),Z3319,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1088 18),(R u59 Z2186 59),Z3460⟩,⟨(R u1 Z426 1),Z1341,Z2363,Z3759⟩,⟨Z618,Z1751,(R Z2751 u125 125),Z3928⟩,⟨(R u48 Z787 48),(R (R Z1979 u47 47) u55 55),(R Z2991 u50 50),Z4113⟩⟩,⟨⟨Z175,Z1161,(R Z2222 u123 123),Z3540⟩,⟨Z512,Z1400,(R Z2430 u112 112),Z3813⟩,⟨Z650,(R u98 Z1827 98),Z2795,Z3958⟩,⟨(R u82 Z907 82),(R u48 Z2016 48),(R u59 (R Z3042 u51 51) 59),Z4162⟩⟩,⟨⟨Z244,Z1213,Z2265,Z3618⟩,⟨Z544,(R u94 Z1528 94),(R u115 Z2627 115),Z3856⟩,⟨Z669,Z1880,Z2859,Z4034⟩,⟨(R u18 Z972 18),Z2093,(R (R Z3198 u61 61) u64 64),(R u18 Z972 18)⟩⟩,⟨⟨Z344,Z1273,(R Z2325 u125 125),Z3680⟩,⟨Z564,(R u94 Z1548 94),(R u115 Z2681 115),(R (R Z3901 u8 8) u72 72)⟩,⟨Z751,(R u34 Z1906 34),(R Z2937 u61 61),Z4063⟩,⟨Z1051,(R u34 Z2135 34),Z3327,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u94 (R u82 Z1107 82) 94),Z2200,Z3465⟩,⟨(R u65 Z443 65),(R u59 Z1356 59),Z2375,Z3764⟩,⟨Z630,(R u115 Z1789 115),Z2756,Z3936⟩,⟨(R u48 Z796 48),Z1991,Z2997,Z4121⟩⟩,⟨⟨(R u1 Z205 1),(R Z1180 u95 95),(R u48 Z2229 48),Z3553⟩,⟨Z519,Z1406,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3829⟩,⟨Z654,(R u98 Z1837 98),(R Z2804 u114 114),Z3965⟩,⟨(R (R Z941 u17 17) u51 51),Z2040,(R u59 Z3079 59),Z4166⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1226,Z2276,Z3633⟩,⟨Z548,(R u94 Z1533 94),(R u115 Z2636 115),Z3868⟩,⟨(R u94 Z700 94),Z1887,(R (R Z2884 u55 55) u64 64),Z4040⟩,⟨(R u82 Z997 82),Z2106,Z3220,(R u82 Z997 82)⟩⟩,⟨⟨(R Z348 u72 72),(R Z1282 u81 81),Z2329,Z3688⟩,⟨Z588,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2693,(R (R Z3907 u8 8) u72 72)⟩,⟨Z761,(R u34 Z1922 34),Z2958,Z4069⟩,⟨Z1059,(R u98 Z2151 98),Z3337,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 (R u82 Z1119 82) 94),Z2207,Z3493⟩,⟨(R u65 Z450 65),Z1381,(R Z2379 u112 112),Z3794⟩,⟨Z634,(R Z1794 u97 97),Z2781,Z3944⟩,⟨Z815,Z2005,(R Z3016 u114 114),Z4129⟩⟩,⟨⟨(R u65 Z221 65),Z1187,(R u48 Z2240 48),Z3591⟩,⟨Z529,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z3835⟩,⟨Z659,Z1852,(R u127 Z2840 127),Z3971⟩,⟨(R u115 Z952 115),(R (R Z2062 u72 72) u112 112),Z3091,(R u115 Z952 115)⟩⟩,⟨⟨Z315,Z1235,(R Z2298 u47 47),Z3641⟩,⟨Z555,(R u94 Z1538 94),(R (R u115 Z2644 115) u123 123),Z3877⟩,⟨(R u94 Z709 94),Z1894,(R Z2909 u128 128),Z4048⟩,⟨(R u82 Z1009 82),(R Z2115 u97 97),(R u127 Z3260 127),(R u82 Z1009 82)⟩⟩,⟨⟨Z406,(R u18 Z1302 18),(R u48 Z2333 48),Z3719⟩,⟨Z598,(R u94 Z1646 94),(R (R Z2721 u55 55) u61 61),(R (R Z3915 u8 8) u72 72)⟩,⟨(R Z775 u95 95),(R u98 Z1942 98),(R Z2962 u123 123),Z4077⟩,⟨Z1069,(R u98 Z2158 98),Z3424,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1076,(R u59 Z2178 59),Z3452⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),(R u48 Z2345 48),Z3741⟩,⟨(R Z615 u92 92),(R u98 Z1739 98),(R Z2747 u125 125),Z3923⟩,⟨(R u48 Z781 48),Z1955,Z2972,Z4110⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1154 u31 31) u55 55),(R Z2219 u123 123),Z3524⟩,⟨Z498,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u127 Z2425 127),Z3806⟩,⟨Z646,(R u34 Z1812 34),Z2789,Z3951⟩,⟨(R u18 Z890 18),Z2010,(R u63 (R u59 Z3030 59) 63),Z4159⟩⟩,⟨⟨(R u65 Z237 65),(R Z1208 u8 8),Z2257,Z3614⟩,⟨Z541,(R u94 Z1479 94),(R u115 Z2623 115),Z3852⟩,⟨Z666,Z1872,(R u127 (R u115 Z2849 115) 127),Z3980⟩,⟨(R u115 Z963 115),Z2083,(R (R Z3121 u92 92) u123 123),(R u115 Z963 115)⟩⟩,⟨⟨Z341,Z1265,Z2313,Z3661⟩,⟨Z560,(R u94 Z1545 94),(R u115 Z2678 115),(R (R Z3896 u8 8) u72 72)⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1903 u97 97),(R u59 Z2916 59),Z4055⟩,⟨Z1038,(R u34 Z2128 34),Z3321,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1089 18),(R u59 Z2190 59),Z3462⟩,⟨Z429,(R u59 Z1345 59),Z2364,Z3761⟩,⟨Z621,(R (R Z1770 u33 33) u51 51),(R Z2752 u125 125),Z3929⟩,⟨Z789,(R (R Z1982 u47 47) u55 55),Z2992,Z4114⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1167,Z2223,Z3542⟩,⟨Z513,Z1401,(R u48 Z2446 48),Z3823⟩,⟨Z651,(R u98 Z1828 98),Z2799,Z3959⟩,⟨(R u82 Z910 82),(R u48 Z2019 48),Z3071,Z4163⟩⟩,⟨⟨Z282,Z1215,Z2269,Z3619⟩,⟨Z545,(R u94 Z1529 94),(R u115 Z2630 115),Z3857⟩,⟨Z671,Z1881,(R (R Z2880 u55 55) u64 64),Z4035⟩,⟨(R u18 Z974 18),Z2096,(R (R (R Z3199 u30 30) u61 61) u64 64),(R u18 Z974 18)⟩⟩,⟨⟨Z345,Z1274,(R Z2326 u125 125),Z3682⟩,⟨Z565,(R u94 Z1551 94),(R u115 Z2682 115),(R (R Z3902 u8 8) u72 72)⟩,⟨Z754,(R u34 Z1910 34),Z2946,Z4064⟩,⟨Z1052,(R u34 Z2137 34),Z3328,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1109 82),Z2201,Z3467⟩,⟨(R u65 Z446 65),(R u59 Z1357 59),(R Z2376 u112 112),Z3765⟩,⟨Z631,Z1790,Z2761,Z3938⟩,⟨Z804,Z1993,Z2998,Z4122⟩⟩,⟨⟨(R u1 Z207 1),(R Z1181 u95 95),(R u48 Z2230 48),Z3568⟩,⟨Z522,Z1411,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3830⟩,⟨Z656,(R u98 Z1839 98),(R Z2805 u114 114),Z3966⟩,⟨Z948,Z2043,(R u59 Z3080 59),Z4167⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R Z1229 u72 72),Z2281,Z3635⟩,⟨Z550,(R u94 Z1534 94),(R u115 Z2639 115),Z3873⟩,⟨Z701,Z1888,Z2904,Z4045⟩,⟨(R u82 Z999 82),Z2109,(R u94 Z3221 94),(R u82 Z999 82)⟩⟩,⟨⟨(R Z349 u72 72),(R Z1286 u81 81),(R u48 Z2330 48),Z3697⟩,⟨Z590,(R (R (R Z1629 u30 30) u31 31) u64 64),(R Z2699 u114 114),(R (R Z3908 u8 8) u72 72)⟩,⟨(R Z771 u95 95),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4074⟩,⟨Z1063,(R u98 Z2152 98),Z3339,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u94 (R u82 Z1120 82) 94),Z2209,Z3495⟩,⟨(R u65 Z452 65),(R (R Z1388 u92 92) u95 95),(R Z2381 u112 112),Z3799⟩,⟨Z637,Z1799,Z2782,Z3945⟩,⟨(R (R Z825 u72 72) u112 112),Z2006,(R Z3017 u114 114),Z4130⟩⟩,⟨⟨(R u65 Z225 65),Z1189,(R u48 Z2241 48),Z3594⟩,⟨Z530,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z3847⟩,⟨Z660,Z1854,(R u127 Z2841 127),Z3976⟩,⟨(R u115 Z953 115),(R (R Z2063 u72 72) u112 112),Z3111,(R u115 Z953 115)⟩⟩,⟨⟨Z317,Z1236,(R (R Z2299 u47 47) u61 61),Z3642⟩,⟨Z556,(R u94 Z1539 94),(R (R u115 Z2645 115) u123 123),Z3878⟩,⟨(R u94 Z713 94),Z1898,(R Z2910 u128 128),Z4049⟩,⟨(R u82 Z1012 82),(R Z2116 u97 97),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z408 1),(R u18 Z1303 18),Z2339,Z3733⟩,⟨Z600,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2722 u55 55) u61 61),(R (R Z3916 u8 8) u72 72)⟩,⟨(R Z776 u95 95),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z4078⟩,⟨(R Z1070 u81 81),(R u98 Z2160 98),Z3427,(R Z1070 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1077 18),(R u59 Z2180 59),Z3456⟩,⟨(R u1 Z423 1),(R u94 (R u82 Z1331 82) 94),Z2361,Z3756⟩,⟨(R Z616 u92 92),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2748 u125 125),Z3924⟩,⟨Z783,Z1958,Z2978,Z4111⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1155 u31 31) u55 55),(R Z2220 u123 123),Z3536⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),(R u127 Z2427 127),Z3808⟩,⟨Z647,(R u34 Z1813 34),Z2793,Z3956⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2011,(R u63 (R u59 Z3031 59) 63),Z4160⟩⟩,⟨⟨(R u65 Z238 65),Z1210,Z2258,Z3615⟩,⟨Z542,(R (R Z1499 u95 95) u125 125),(R u115 Z2624 115),Z3854⟩,⟨Z667,(R Z1874 u33 33),(R u127 (R u115 Z2850 115) 127),Z4022⟩,⟨(R Z964 u81 81),(R Z2088 u33 33),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z964 u81 81)⟩⟩,⟨⟨Z342,Z1268,(R Z2323 u125 125),Z3663⟩,⟨Z561,(R u94 Z1546 94),(R u115 Z2679 115),(R (R Z3897 u8 8) u72 72)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1904 u97 97),(R u59 Z2927 59),Z4060⟩,⟨Z1039,(R u34 Z2131 34),Z3323,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1095 18),(R Z2192 u47 47),Z3463⟩,⟨(R u65 Z437 65),(R u59 Z1350 59),Z2365,Z3762⟩,⟨Z622,(R u115 Z1778 115),Z2753,Z3930⟩,⟨(R u48 Z790 48),(R (R Z1983 u47 47) u55 55),Z2994,Z4119⟩⟩,⟨⟨Z194,(R Z1177 u95 95),(R u48 Z2224 48),Z3543⟩,⟨Z517,Z1402,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3826⟩,⟨Z652,(R u98 Z1829 98),(R Z2801 u114 114),Z3960⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2025 48),(R u59 Z3074 59),Z4164⟩⟩,⟨⟨Z283,Z1217,(R Z2271 u112 112),Z3620⟩,⟨Z546,(R u94 Z1530 94),(R u115 Z2632 115),Z3861⟩,⟨(R Z694 u30 30),Z1882,(R (R Z2881 u55 55) u64 64),Z4038⟩,⟨(R u18 Z981 18),Z2102,(R (R (R Z3200 u30 30) u61 61) u64 64),(R u18 Z981 18)⟩⟩,⟨⟨Z346,Z1277,(R Z2327 u125 125),Z3684⟩,⟨Z568,(R u94 Z1552 94),Z2690,(R (R Z3903 u8 8) u72 72)⟩,⟨Z755,(R u34 Z1916 34),Z2947,Z4067⟩,⟨Z1053,(R u98 Z2145 98),Z3333,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u94 (R u82 Z1113 82) 94),Z2203,Z3488⟩,⟨(R u65 Z447 65),(R u59 Z1361 59),(R Z2377 u112 112),Z3771⟩,⟨Z632,(R u115 Z1791 115),Z2762,Z3939⟩,⟨Z806,Z1997,Z3003,Z4123⟩⟩,⟨⟨(R u1 Z211 1),Z1182,(R u48 Z2235 48),Z3575⟩,⟨Z524,Z1413,(R (R u48 Z2461 48) u64 64),Z3831⟩,⟨Z657,(R u98 Z1840 98),(R u127 Z2834 127),Z3969⟩,⟨(R u115 Z950 115),(R (R Z2059 u72 72) u112 112),(R u59 Z3081 59),(R u115 Z950 115)⟩⟩,⟨⟨Z300,(R Z1231 u72 72),Z2285,Z3637⟩,⟨Z551,(R u94 Z1535 94),(R (R u115 Z2641 115) u123 123),Z3874⟩,⟨(R u94 Z705 94),Z1892,(R Z2906 u128 128),Z4046⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),(R u94 Z3222 94),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z350 u72 72),(R u18 Z1290 18),(R u48 Z2331 48),Z3703⟩,⟨Z595,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2700,(R (R Z3913 u8 8) u72 72)⟩,⟨(R Z773 u95 95),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4075⟩,⟨Z1064,(R u98 Z2154 98),Z3341,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1129,Z2211,Z3496⟩,⟨Z486,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 Z2420 127),Z3800⟩,⟨Z638,(R u34 Z1801 34),Z2783,Z3946⟩,⟨(R (R Z827 u72 72) u112 112),Z2007,(R u63 (R u59 Z3019 59) 63),Z4131⟩⟩,⟨⟨(R u65 Z231 65),Z1191,(R u48 Z2242 48),Z3595⟩,⟨Z531,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u115 Z2525 115),Z3848⟩,⟨Z663,Z1855,(R u127 (R u115 Z2843 115) 127),Z3977⟩,⟨Z960,Z2064,(R (R Z3118 u123 123) u128 128),Z960⟩⟩,⟨⟨Z318,Z1248,(R (R Z2300 u47 47) u61 61),Z3644⟩,⟨Z557,(R u94 Z1540 94),(R (R u115 Z2646 115) u123 123),Z3879⟩,⟨(R u94 Z717 94),(R Z1899 u97 97),Z2912,Z4050⟩,⟨(R Z1021 u92 92),Z2117,Z3317,(R Z1021 u92 92)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1311 u30 30),(R u48 Z2341 48),Z3735⟩,⟨(R Z612 u92 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2724 u55 55) u61 61),(R (R Z3917 u8 8) u72 72)⟩,⟨Z777,(R u98 Z1944 98),Z2965,Z4103⟩,⟨(R Z1071 u81 81),(R u98 Z2163 98),Z3437,(R Z1071 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
