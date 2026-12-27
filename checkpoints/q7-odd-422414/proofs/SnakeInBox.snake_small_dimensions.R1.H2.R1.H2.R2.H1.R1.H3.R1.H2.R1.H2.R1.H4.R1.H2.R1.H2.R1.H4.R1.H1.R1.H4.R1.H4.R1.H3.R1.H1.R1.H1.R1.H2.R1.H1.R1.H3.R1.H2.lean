import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2575691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4353710855362368127014) (lf 1859683) (lf 12483166266)) (node (lf 1204243) (lf 103916399599773) (lf 8121147447) (lf 1204243)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 3178821) (lf 8117414155484147122316)) (node (lf 1400875) (lf 119311441748119) (lf 12885426206) (lf 1400875))) (node (node (lf 11208417415) (lf 66524816023605) (lf 128108407095464) (lf 1876163)) (node (lf 30238650343447) (lf 4362592287) (lf 136905574121656) (lf 30238650343447)) (node (lf 35736342732825) (lf 5436448843) (lf 9664053264) (lf 35736342732825)) (node (lf 15906250925) (lf 136903762043081) (lf 12482723875) (lf 15906250925))) (node (node (lf 2885902347) (lf 136902151184553) (lf 15906480301) (lf 15369683030)) (node (lf 963853893275631750) (lf 106115288670369) (lf 139104127525053) (lf 963853893275631750)) (node (lf 811043) (lf 62127843434513) (lf 100065759117336) (lf 811043)) (node (lf 106114751733905) (lf 14765670554) (lf 12214255662) (lf 106114751733905))) (node (node (lf 25840603750411) (lf 103366643826858) (lf 2007157) (lf 16643981414)) (node (lf 17044376608779) (lf 1679555) (lf 8658067577) (lf 17044376608779)) (node (lf 1368103) (lf 1744981) (lf 102265050841116) (lf 1368103)) (node (lf 133603213598867) (lf 16980353229) (lf 13087719478) (lf 133603213598867)))) (node (node (node (lf 1597575) (lf 101717107957911) (lf 1876195) (lf 13087801408)) (node (lf 10403094675) (lf 139101174472885) (lf 7986798679) (lf 10403094675)) (node (lf 3468267126628559306774) (lf 14564335817) (lf 3342675) (lf 3468267126628559306774)) (node (lf 102815948431499) (lf 118761685827734) (lf 14362001438) (lf 102815948431499))) (node (node (lf 84122371432583) (lf 101717107974297) (lf 15906660555) (lf 16241942642)) (node (lf 47830836371475) (lf 4228309039) (lf 1121530463204868280) (lf 47830836371475)) (node (lf 106113677893785) (lf 14832738507) (lf 13087408144) (lf 106113677893785)) (node (lf 279249568330498062) (lf 14564368537) (lf 1597603) (lf 279249568330498062))) (node (node (lf 11476787339) (lf 9150418326558640242840) (lf 576522881958805552) (lf 136353804124246)) (node (lf 101715094462613) (lf 106115489988768) (lf 139104060407996) (lf 101715094462613)) (node (lf 1859747) (lf 1728595) (lf 10201186328) (lf 1859747)) (node (lf 105564995911824) (lf 1810525) (lf 1597486) (lf 105564995911824))) (node (node (lf 9597698182) (lf 102816283967642) (lf 136905641320629) (lf 16912449648)) (node (lf 12550643867) (lf 1876169) (lf 8658034753) (lf 12550643867)) (node (lf 92370185240710) (lf 16443416787) (lf 117658213859356) (lf 92370185240710)) (node (lf 8929061900174174208146) (lf 6376054863) (lf 15369420854) (lf 8929061900174174208146)))) (node (node (node (lf 1335443) (lf 101167352037526) (lf 65427989127207) (lf 12885737536)) (node (lf 14161207443) (lf 139100905971869) (lf 4722911483303528562776) (lf 14161207443)) (node (lf 1318945) (lf 14564270217) (lf 3244397) (lf 1318945)) (node (lf 837764100167843978) (lf 66526426882073) (lf 917534) (lf 837764100167843978))) (node (node (lf 110512261177481) (lf 136902151184567) (lf 1859755) (lf 14362001486)) (node (lf 100615582834835) (lf 35738222010417) (lf 1702428837122293818) (lf 100615582834835)) (node (lf 12953329821) (lf 14027432077) (lf 9664593936) (lf 12953329821)) (node (lf 35737416622125) (lf 16711884953) (lf 1335398) (lf 35737416622125))) (node (node (lf 86321394720907) (lf 67624059232299) (lf 134706483716275) (lf 1876080)) (node (lf 119309428007049) (lf 680003) (lf 1056831) (lf 119309428007049)) (node (lf 1482915) (lf 133605092925651) (lf 10201464856) (lf 1482915)) (node (lf 63225878470707) (lf 1810589) (lf 1876014) (lf 63225878470707))) (node (node (lf 114909770817679) (lf 68723839311931) (lf 139104933028021) (lf 114909770817679)) (node (lf 1286173) (lf 1026937276964864194) (lf 3227907) (lf 1286173)) (node (lf 15637749927) (lf 16443482325) (lf 133051376877596) (lf 15637749927)) (node (lf 16443154611) (lf 14832836769) (lf 136351656640566) (lf 16443154611)))) (node (node (node (lf 1543626759) (lf 35737953558569) (lf 1908841) (lf 138551351017536)) (node (lf 7748434236364146507923) (lf 9298023808193998979228) (lf 136905641238745) (lf 7748434236364146507923)) (node (lf 18144022437905) (lf 1486229663507824650) (lf 83572547584016) (lf 18144022437905)) (node (lf 12684992683) (lf 119311441764505) (lf 376867) (lf 12684992683))) (node (node (lf 1138699) (lf 106115288703129) (lf 1941613) (lf 917582)) (node (lf 118209782161559) (lf 4722659250934043246624) (lf 4722929499901061201980) (lf 118209782161559)) (node (lf 12953329809) (lf 423382350740111374) (lf 85772107743256) (lf 12953329809)) (node (lf 62125695688721) (lf 14832787611) (lf 16241680498) (lf 62125695688721))) (node (node (lf 25839664226311) (lf 103916399648939) (lf 134156727894194) (lf 16644874360)) (node (lf 7969822190145161576584) (lf 1728707) (lf 974943) (lf 7969822190145161576584)) (node (lf 1482925) (lf 14430134419) (lf 10469228572) (lf 1482925)) (node (lf 133603213615283) (lf 14832738461) (lf 16643981358) (lf 133603213615283))) (node (node (lf 6493974569610265067656) (lf 106115557187757) (lf 9298276040562678857908) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 117661167575234) (lf 3227941) (lf 6936696433977169445004)) (node (lf 12416524425) (lf 4353854988144777773126) (lf 1335326) (lf 12416524425)) (node (lf 12685058197) (lf 14765719712) (lf 12482887738) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 4353710855362368126998) (lf 13060808269526108487714) (lf 133053390143546)) (node (lf 1812127763) (lf 139100906021037) (lf 7986896999) (lf 1812127763)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 3342661) (lf 8117414157133615890572)) (node (lf 32438747504683) (lf 118211661586583) (lf 548894) (lf 32438747504683))) (node (node (lf 13355901063) (lf 66524816023593) (lf 1941731) (lf 1597542)) (node (lf 47830836387863) (lf 4228341815) (lf 136905573990584) (lf 47830836387863)) (node (lf 35736342732817) (lf 7315497035) (lf 100065222246416) (lf 35736342732817)) (node (lf 12684992653) (lf 119311441666201) (lf 12483584058) (lf 12684992653))) (node (node (lf 5033385995) (lf 136902151184537) (lf 1135037413527748780) (lf 14362132566)) (node (lf 963870386017198226) (lf 869298094524989600) (lf 139104597410012) (lf 963870386017198226)) (node (lf 1368227) (lf 14027432081) (lf 102264782405656) (lf 1368227)) (node (lf 105564995944616) (lf 14765605018) (lf 12482723886) (lf 105564995944616))) (node (node (lf 25840603750407) (lf 103366643826842) (lf 68727597867123) (lf 16912449638)) (node (lf 32437673631771) (lf 1745091) (lf 8658067569) (lf 32437673631771)) (node (lf 56628540203047) (lf 5973385299) (lf 105563585773596) (lf 56628540203047)) (node (lf 6863008549520194945170) (lf 14832738461) (lf 12214452278) (lf 6863008549520194945170)))) (node (node (node (lf 1204363) (lf 100617327796375) (lf 1908965) (lf 12885540928)) (node (lf 14161191059) (lf 106115557073053) (lf 7986798647) (lf 14161191059)) (node (lf 3468267126628559306766) (lf 15638077641) (lf 3293529) (lf 3468267126628559306766)) (node (lf 12550774955) (lf 118211594469526) (lf 827422) (lf 12550774955))) (node (node (lf 110510650499207) (lf 136901614297269) (lf 15906660523) (lf 16643981379)) (node (lf 30238650327047) (lf 4228309023) (lf 8389615731) (lf 30238650327047)) (node (lf 10805813401) (lf 15906480331) (lf 9664315408) (lf 10805813401)) (node (lf 279249568330465294) (lf 136903762026649) (lf 639011) (lf 279249568330465294))) (node (node (lf 11476885643) (lf 9150449853405299277976) (lf 576522881690370096) (lf 138552827412566)) (node (lf 101715631349911) (lf 106115221553312) (lf 1056891) (lf 101715631349911)) (node (lf 10773348927599370633250) (lf 63227757748243) (lf 117657945423896) (lf 10773348927599370633250)) (node (lf 1466419) (lf 1810645) (lf 639022) (lf 1466419))) (node (node (lf 1187857) (lf 1548349) (lf 139104664576213) (lf 136355683172466)) (node (lf 12550627475) (lf 1745101) (lf 8657969217) (lf 12550627475)) (node (lf 1384489) (lf 14832836821) (lf 15369207836) (lf 1384489)) (node (lf 1482805) (lf 6376054815) (lf 12214648886) (lf 1482805)))) (node (node (node (lf 1597587) (lf 100617260679318) (lf 531481937547378758) (lf 12885819456)) (node (lf 12013756563) (lf 139100905906333) (lf 4722911483303528562744) (lf 12013756563)) (node (lf 18144022470681) (lf 15638012041) (lf 3252619) (lf 18144022470681)) (node (lf 4094009387) (lf 12691900403601361141784) (lf 16241279006) (lf 4094009387))) (node (node (lf 110512261243017) (lf 101717107875993) (lf 1663147) (lf 827470)) (node (lf 118207768879251) (lf 4722659250934311747632) (lf 2072701) (lf 118207768879251)) (node (lf 106113677861009) (lf 15906611405) (lf 133050571571216) (lf 106113677861009)) (node (lf 35737416622121) (lf 136903761928345) (lf 917539) (lf 35737416622121))) (node (node (lf 95118293049483) (lf 67623924949019) (lf 134706483585203) (lf 16241279077)) (node (lf 7969714099905612644488) (lf 811075) (lf 1007735) (lf 7969714099905612644488)) (node (lf 1417385) (lf 16309199059) (lf 133051108442136) (lf 1417385)) (node (lf 102816619602099) (lf 16980353237) (lf 835630) (lf 102816619602099))) (node (node (lf 114908697043081) (lf 68723570860061) (lf 9298276040563618513076) (lf 114908697043081)) (node (lf 103914654638235) (lf 1630279) (lf 3293443) (lf 103914654638235)) (node (lf 12416589993) (lf 14832803989) (lf 136349911810076) (lf 12416589993)) (node (lf 12685090997) (lf 14832771233) (lf 138550679928886) (lf 12685090997)))) (node (node (node (lf 2617368583) (lf 35737953558553) (lf 66528037642343) (lf 639043)) (node (lf 954862087250813074) (lf 4362592315) (lf 136905641238713) (lf 954862087250813074)) (node (lf 35736342749209) (lf 1679563) (lf 85771570872336) (lf 35736342749209)) (node (lf 15906218155) (lf 14564384969) (lf 1335342) (lf 15906218155))) (node (node (lf 1812062219) (lf 136902151184565) (lf 13429788191944442740780) (lf 16241279054)) (node (lf 118209782145171) (lf 106115557171377) (lf 139104664527069) (lf 118209782145171)) (node (lf 864779649611399312) (lf 423381800648753166) (lf 10200793112) (lf 864779649611399312)) (node (lf 62126769446953) (lf 14832722075) (lf 16644333688) (lf 62126769446953))) (node (node (lf 25840603766799) (lf 103916399648923) (lf 134156727763122) (lf 16913309820)) (node (lf 7969822190145161560200) (lf 1859779) (lf 974911) (lf 7969822190145161560200)) (node (lf 1876141) (lf 133605092909203) (lf 10940022812) (lf 1876141)) (node (lf 102816619585683) (lf 16980353181) (lf 16912449582) (lf 102816619585683))) (node (node (lf 7674638247921714299016) (lf 106115557187741) (lf 8121147507) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 109964519030918) (lf 3309861) (lf 8117288054694580748428)) (node (lf 15637881001) (lf 4353854988144777773078) (lf 376862) (lf 15637881001)) (node (lf 16443220149) (lf 14765654176) (lf 117660227125306) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 4353710855362368028694) (lf 1089996469384528034) (lf 136351925076026)) (node (lf 5570224147) (lf 139100906021021) (lf 7986896983) (lf 5570224147)) (node (lf 17044242358287) (lf 14564270279) (lf 3244363) (lf 17044242358287)) (node (lf 32438747488267) (lf 118761685926086) (lf 1597470) (lf 32438747488267))) (node (node (lf 13356032135) (lf 66524816023577) (lf 1941707) (lf 1597552)) (node (lf 47832447000599) (lf 4228341807) (lf 1121530463204868280) (lf 47832447000599)) (node (lf 35736342700049) (lf 7315529805) (lf 102264245534736) (lf 35736342700049)) (node (lf 15906349229) (lf 136903762043033) (lf 12885426211) (lf 15906349229))) (node (node (lf 9597722763) (lf 136901614182553) (lf 576522881959002192) (lf 14362214486)) (node (lf 963870386017198214) (lf 106115490054320) (lf 139104597409980) (lf 963870386017198214)) (node (lf 1400995) (lf 14027399313) (lf 105563317338136) (lf 1400995)) (node (lf 97318323159184) (lf 120960373571738) (lf 12885426222) (lf 97318323159184))) (node (node (lf 43432789794823) (lf 103366643761306) (lf 139104933028083) (lf 16241279088)) (node (lf 10537361555) (lf 1679561) (lf 8658067521) (lf 10537361555)) (node (lf 100616656707719) (lf 14564368595) (lf 13087506460) (lf 100616656707719)) (node (lf 8929061901273753084066) (lf 16980353181) (lf 117659958689846) (lf 8929061901273753084066)))) (node (node (node (lf 1335435) (lf 101167352135846) (lf 1941733) (lf 117660629778496)) (node (lf 10403111059) (lf 139101174472877) (lf 7986667575) (lf 10403111059)) (node (lf 3468267126628559273998) (lf 14027399305) (lf 3318163) (lf 3468267126628559273998)) (node (lf 11611234443) (lf 1777753) (lf 1875998) (lf 11611234443))) (node (node (lf 92919001325703) (lf 106115288719529) (lf 15906463915) (lf 16644595832)) (node (lf 47830836371463) (lf 4228243487) (lf 8389615675) (lf 47830836371463)) (node (lf 106113677893777) (lf 14832771277) (lf 117657408552976) (lf 106113677893777)) (node (lf 279249018239107086) (lf 16711885001) (lf 1335374) (lf 279249018239107086))) (node (node (lf 13624369291) (lf 1531963) (lf 1990771) (lf 1876070)) (node (lf 101715094462601) (lf 581699) (lf 1056887) (lf 101715094462601)) (node (lf 1384611) (lf 12470512450370236071954) (lf 15369175064) (lf 1384611)) (node (lf 32439284441139) (lf 1810637) (lf 14362001454) (lf 32439284441139))) (node (node (lf 114908697059469) (lf 35738222026797) (lf 139104664576181) (lf 138554706460786)) (node (lf 12550627467) (lf 1876173) (lf 3162371) (lf 12550627467)) (node (lf 11879653543) (lf 16443449557) (lf 10469818396) (lf 11879653543)) (node (lf 12416622771) (lf 6375989279) (lf 12214730806) (lf 12416622771)))) (node (node (node (lf 873787397950750854) (lf 1515577) (lf 531481937547378726) (lf 133053792796736)) (node (lf 14161240211) (lf 7084401006900703232156) (lf 4722911483303528431672) (lf 14161240211)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 3187075) (lf 18144022470673)) (node (lf 7315365933) (lf 14564384981) (lf 16643981342) (lf 7315365933))) (node (node (lf 756688309946753158) (lf 136901614297257) (lf 15235375275) (lf 1876046)) (node (lf 100615582834823) (lf 4722659250934311747616) (lf 4722929499901061333084) (lf 100615582834823)) (node (lf 10805780625) (lf 423382350740144198) (lf 136349106503696) (lf 10805780625)) (node (lf 35737416622097) (lf 9150562459341049888920) (lf 1335408) (lf 35737416622097))) (node (node (lf 918828892453707914) (lf 4501284810151336230938) (lf 133605898215603) (lf 16242221170)) (node (lf 7969822190145161576596) (lf 1630403) (lf 1007711) (lf 7969822190145161576596)) (node (lf 1482921) (lf 14295916691) (lf 136349643374616) (lf 1482921)) (node (lf 133602945179827) (lf 14832803997) (lf 917550) (lf 133602945179827))) (node (node (lf 114910844559501) (lf 68723839311901) (lf 9150688575524852891828) (lf 114910844559501)) (node (lf 103914386186389) (lf 56630687948871) (lf 3326211) (lf 103914386186389)) (node (lf 11879653513) (lf 9003002018649834406036) (lf 138548935098396) (lf 11879653513)) (node (lf 12416622741) (lf 14765719760) (lf 105565599039546) (lf 12416622741)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 136904835670185) (lf 1597518)) (node (lf 954862087519248530) (lf 4362592311) (lf 136904835801273) (lf 954862087519248530)) (node (lf 35736342749201) (lf 13758980235) (lf 9663922192) (lf 35736342749201)) (node (lf 12685025453) (lf 16711885015) (lf 12214255651) (lf 12685025453))) (node (node (lf 2885804043) (lf 136901614280857) (lf 16980484301) (lf 16643981390)) (node (lf 118209782145159) (lf 106115557171361) (lf 139104664527037) (lf 118209782145159)) (node (lf 352291) (lf 1712209) (lf 10939990040) (lf 352291)) (node (lf 62126769446929) (lf 14161633435) (lf 16912449571) (lf 62126769446929))) (node (node (lf 43432789811215) (lf 103916399583387) (lf 1099011914909499570) (lf 917606)) (node (lf 1269787) (lf 11953940565911115726914) (lf 778303) (lf 1269787)) (node (lf 1876149) (lf 16309182611) (lf 10469359644) (lf 1876149)) (node (lf 133603213631667) (lf 16980353237) (lf 102266795671606) (lf 133603213631667))) (node (node (lf 7674638256168252850312) (lf 139101174472891) (lf 8121147495) (lf 7674638256168252850312)) (node (lf 8117414157133615939732) (lf 117661100425350) (lf 3162411) (lf 8117414157133615939732)) (node (lf 15637749897) (lf 4353854988144777674774) (lf 12214255646) (lf 15637749897)) (node (lf 1499191) (lf 14497218720) (lf 15369453626) (lf 1499191))))) (node (node (node (node (lf 1335431) (lf 4353710854812276670486) (lf 827491) (lf 138550948364346)) (node (lf 10134659219) (lf 106115557138589) (lf 7986896951) (lf 10134659219)) (node (lf 2287540397372235497486) (lf 15638012103) (lf 3293523) (lf 2287540397372235497486)) (node (lf 10994520700901422022666) (lf 118761685926038) (lf 639006) (lf 10994520700901422022666))) (node (node (lf 7305658333200028598407) (lf 106115288719541) (lf 1941675) (lf 16241279043)) (node (lf 30238650327059) (lf 4228341791) (lf 136904768684216) (lf 30238650327059)) (node (lf 88521223381137) (lf 14027432139) (lf 105562780467216) (lf 88521223381137)) (node (lf 279249568330498086) (lf 16711885013) (lf 12886237248) (lf 279249568330498086))) (node (node (lf 11476770955) (lf 7084382990303170461848) (lf 576522881959002160) (lf 133055269191766)) (node (lf 1253401) (lf 106115490054304) (lf 139104597278908) (lf 1253401)) (node (lf 1466531) (lf 114912656949392) (lf 13087473688) (lf 1466531)) (node (lf 105564995944592) (lf 14094516378) (lf 548910) (lf 105564995944592))) (node (node (lf 43433863667727) (lf 846779546229620890) (lf 136905641320661) (lf 16643981424)) (node (lf 10537361547) (lf 1745097) (lf 8658034801) (lf 10537361547)) (node (lf 100066833784994) (lf 14832804051) (lf 10469621788) (lf 100066833784994)) (node (lf 8929043885775664726162) (lf 139103053717661) (lf 12214640694) (lf 8929043885775664726162)))) (node (node (node (lf 1597579) (lf 101167352135830) (lf 2007269) (lf 15369502784)) (node (lf 12013723795) (lf 139101174472861) (lf 2039929) (lf 12013723795)) (node (lf 3468267126078467915790) (lf 15638143177) (lf 3309923) (lf 3468267126078467915790)) (node (lf 12550758539) (lf 48934106603545) (lf 835614) (lf 12550758539))) (node (node (lf 110511187435657) (lf 106115288719513) (lf 1859787) (lf 16913031292)) (node (lf 47832447049751) (lf 1581121) (lf 8255332411) (lf 47832447049751)) (node (lf 10805813393) (lf 15906513101) (lf 9664512016) (lf 10805813393)) (node (lf 1450033) (lf 14564270233) (lf 14362632278) (lf 1450033))) (node (node (lf 13624500363) (lf 33539064487979) (lf 134706483716307) (lf 917605)) (node (lf 119309428007061) (lf 614467) (lf 1056863) (lf 119309428007061)) (node (lf 1417379) (lf 14430150867) (lf 10201382936) (lf 1417379)) (node (lf 32439284424723) (lf 2072797) (lf 827438) (lf 32439284424723))) (node (node (lf 97317584773263) (lf 35738222026781) (lf 139104933028053) (lf 138555109113976)) (node (lf 837755303000948874) (lf 1876181) (lf 3187075) (lf 837755303000948874)) (node (lf 12416524455) (lf 14564368533) (lf 10469900316) (lf 12416524455)) (node (lf 12685058227) (lf 14832836817) (lf 133053121708086) (lf 12685058227)))) (node (node (node (lf 1105927) (lf 35737953558581) (lf 531481937547149350) (lf 136352327729216)) (node (lf 14161436819) (lf 9298010295745849426076) (lf 4722911483302723125304) (lf 14161436819)) (node (lf 35736342749213) (lf 1663051) (lf 3244411) (lf 35736342749213)) (node (lf 11879686315) (lf 136903762043093) (lf 16912449566) (lf 11879686315))) (node (node (lf 900812294115631238) (lf 136901614297241) (lf 129757540335786) (lf 835662)) (node (lf 118207768879239) (lf 4722659250934311682080) (lf 4722929499901061333052) (lf 118207768879239)) (node (lf 12953329817) (lf 423382350740144142) (lf 138548129792016) (lf 12953329817)) (node (lf 62126769446959) (lf 14832787659) (lf 16241279011) (lf 62126769446959))) (node (node (lf 1171471) (lf 4501284810151336165402) (lf 134156727894226) (lf 16643981413)) (node (lf 7969822186296669536392) (lf 1663171) (lf 1007679) (lf 7969822186296669536392)) (node (lf 1876137) (lf 16309215443) (lf 138548666662936) (lf 1876137)) (node (lf 102816485367955) (lf 16980353229) (lf 16241279022) (lf 102816485367955))) (node (node (lf 114910844559497) (lf 106115557187765) (lf 9298262528114529304756) (lf 114910844559497)) (node (lf 121508719730837) (lf 118210990497927) (lf 3178789) (lf 121508719730837)) (node (lf 15637815465) (lf 1761367) (lf 286750) (lf 15637815465)) (node (lf 16443187381) (lf 120960776274080) (lf 13087752250) (lf 16443187381)))) (node (node (node (lf 10134560903) (lf 66524279136281) (lf 136355080077480) (lf 14362894422)) (node (lf 1237015) (lf 4362592303) (lf 136905574121688) (lf 1237015)) (node (lf 18143888220177) (lf 1663115) (lf 10939924496) (lf 18143888220177)) (node (lf 11879686285) (lf 14564384921) (lf 12215148598) (lf 11879686285))) (node (node (lf 5033287691) (lf 106115288604825) (lf 16980484269) (lf 16912449614)) (node (lf 819738705199775878) (lf 106115557105825) (lf 139104664395965) (lf 819738705199775878)) (node (lf 417827) (lf 62127843434573) (lf 10200924184) (lf 417827)) (node (lf 106114751766673) (lf 14765670602) (lf 16912769148) (lf 106114751766673))) (node (node (lf 43433863553039) (lf 102816351084699) (lf 133605831098546) (lf 16241279078)) (node (lf 17044376608787) (lf 1646787) (lf 576527830432333886) (lf 17044376608787)) (node (lf 1026919682631073954) (lf 8929188018558074372242) (lf 100066027552796) (lf 1026919682631073954)) (node (lf 133602945163411) (lf 14832803997) (lf 105565330604086) (lf 133602945163411))) (node (node (lf 7674638256168252833928) (lf 139100906021045) (lf 8121147479) (lf 7674638256168252833928)) (node (lf 8117414157133615939724) (lf 1646665) (lf 3350935) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 4353854987594686316566) (lf 12482723870) (lf 8560118009301034123400)) (node (lf 31339772698647) (lf 120960776274080) (lf 12483084346) (lf 31339772698647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1712338c3570709 0x149a339c1b9037a 0x19ce3398521036e 0x104a33ac30905e1) (w 0x19cc225467788fa 0x19ee0de82b88cf3 0x124233ec3a305e1 0xae233fc41b08fa)) (q (w 0x6f42254681844a 0x1a16150810c8d07 0x802343c47d09bd 0x19d2100c29d043a) (w 0x144c2884689864e 0x69a21dc43b09f2 0x6dc15c44f982c6 0x1a2e05b83888a23))) (q (q (w 0x1a3623e847f0c85 0x1a3433084890c91 0x176423f85cc8d1f 0x11fc24685f08d23) (w 0x192424085e48d27 0x12042f546958d26 0x122c330469788fa 0x19e234bc6970be2)) (q (w 0x78400a46798836 0x7dc23c4699828e 0x1a760db81a68d37 0x1a7e18183090711) (w 0x125a350c41b082d 0x28408646a38836 0x1a9e0f681e28d4b 0x1aa60cc819b0989)))) (q (q (q (w 0x1a22355c3cf0c31 0xf041fc83fb06ca 0xe9425346ad8786 0x1ac615082b68d5f) (w 0x1ace30c827b0c0d 0x17d235ac23902bd 0x1ace359828f050a 0x1ade30f85af0029)) (q (w 0x12a235cc29b056d 0x103c32c82430762 0x18bc00a46bb8816 0x169c00a46bd8b7e) (w 0x168c00a45a78c12 0x67414b45a38bee 0xbc235fc2c70596 0xb22360c3e107ba))) (q (q (w 0x1b0e14684c90342 0x19f235ac23f0d69 0xfac31843998732 0x4c077467d8b0e) (w 0xfa42c446c5801e 0xefa33ec67d07da 0x130a363c2d705b2 0x1a24364c40d081e)) (q (w 0x1b2e1e783fb077e 0xbc423a832f0985 0x17842cf80148d9b 0x179410e86488b3f) (w 0xe9425146cf8c1a 0x1b4e0b8815e8da3 0x12e236ac3cb05e1 0x16bc0af46d78956))))) (q (q (q (q (w 0x51c13045af8c82 0x103c26246d9828a 0x1b6435a86db881a 0x196c2df815e8d6b) (w 0x162423f85948b7f 0xe7c1d886948db3 0x1b7e23284a28dbb 0x982370c0ed04c9)) (q (w 0x1b8e13c82c5032e 0x129c20784690da5 0x1162369c1430946 0x9f413146e5881e) (w 0x50c0a382128dcf 0xb5416c838a8dd3 0x10ee21d814a8dd7 0x127a376c46508b1))) (q (q (w 0x13ac30b46ef88ca 0x5dc0af46f189ce 0x67425184a703f6 0x50c0a3820c8de7) (w 0x123c1d886bb0de6 0x8bc09b82c70596 0xdcc07b809c8d77 0x4342bd40f783f2)) (q (w 0x15ec1f585cc83f3 0x1bd604380f68de7 0x1bde2bd82a70b85 0x1bdc15682a50afd) (w 0x172c1f6857a854b 0x164c0ee857e8df3 0x1bee2cb84ab095a 0x1bf6138826f0ae9)))) (q (q (q (w 0x176a37fc4ab09bd 0x15ea380c55d04ea 0x1712381c581053e 0x1c0e38182a1055a) (w 0x1c162ca83ed0c79 0x166e2cd85c90029 0x1ba637586e90029 0x16b630e85ad0029)) (q (w 0x1c1e204840f08ad 0x5a2384c2ad0355 0x120c32341698286 0x38c2b6470b8912) (w 0x982386c5ff0b1e 0x1282387c27703a6 0x83a388c40b081e 0x110a389c0b103b6))) (q (q (w 0x125238ac40d065e 0x9d415a449588c6 0x54c0ac82488e2f 0x1c6e0e882548e33) (w 0x59a38ec41b0889 0x7cc131471f82de 0x744103472183da 0x1454276472382c6)) (q (w 0x52c00084f70e4b 0x1ca623185948e4f 0x165a395c1af0355 0x13b400047298e52) (w 0xcf422444ed89de 0x1cb610f820489df 0x1cbe10d821d0aa9 0x17120b3c14302cd)))))) (q (q (q (q (q (w 0x812398c5c1043a 0x1024202473382c6 0x9bc15a44058292 0x1cde10e85808e6b) (w 0xf1a39cc6c1077d 0x11d239dc0eb06b2 0x58c0d5473d86da 0x80e0e882028e7f)) (q (w 0x8123a0c3b904c9 0x3ac1e04743813e 0x13240fd84c28e8b 0x1d261b4835e8e8f) (w 0x13223a5c4390991 0xb641e3474d86e2 0x9f4263474f85ae 0x17540da85308ea3))) (q (q (w 0x1d561c884968ea7 0x1d4a3abc1b70ea5 0x19cc22447538ce6 0x1d6e10f86168eb3) (w 0x1d7630583ed0b01 0xbc23afc357078d 0xf341df4761879a 0x1d9613985628ec7)) (q (w 0xe2a3b3c41b0925 0xbc23b4c021004a 0xdb4178476b86d6 0xe541cd82f08edb) (w 0xbc23b8c3870edf 0xca41e04773875a 0x129c0fb84768eeb 0xf2c3b04777893e)))) (q (q (q (w 0x124e23184928ef3 0x71e0e48153038d 0xf1a0bfc41902fd 0xc7c1e141c9863e) (w 0x1df620d84468ef7 0x127c251817b0841 0x1e060bb84a68eff 0x1e0e107816f02d1)) (q (w 0x14f400a47858426 0x7cc164453d8a8e 0x5640e287878596 0x1c94280478982aa) (w 0xb1a280c2dd0002 0x1c9635381e303de 0x7360e681cf0e4d 0x73e25f81fb08f1))) (q (q (w 0x1c9e1c3836707f1 0x9220a6c14d0029 0x1e2e16482c702e6 0x1e3624f840f0eed) (w 0xfe23c7c1dd0425 0xed43c8c3fd065a 0x6aa3c9c2e505d6 0x1e5e29687958372)) (q (w 0x1e661fd868907f1 0xb1a3cdc1dd04d1 0x9e4132479d845a 0xb2c0ce82c68f3f) (w 0xfec18483f88f43 0x1e961b684c28f47 0x127a3d3c4650985 0xc417847a9883a))))) (q (q (q (q (w 0xd5c1c3403182ae 0xf5c18d83c28f57 0x1a2e1cc868a8f5b 0xf043d7c37108ad) (w 0x132c15a47b186a6 0xf3c26347b389ae 0x10741d0849e8f6b 0x127c0bd84a28f6f)) (q (w 0xe2c18283868f73 0x1ef602d85228f77 0xd5c33247bf8b82 0x135408447c1895e) (w 0x1dd63ba83c68f87 0x1f16049825b01dd 0x1f1e1f580a30211 0xfea3e4c1dd08bd))) (q (q (w 0x137a3e5c1390686 0x38c3e347cd88f6 0x1f461ce83868f9f 0x11d238bc4e50e2d) (w 0xad23e9c1f108a6 0x4bc1a347d589d2 0xbac17383f507f2 0x10d621a82688faf)) (q (w 0xbc23ecc129058d 0x1dca3edc3af0752 0x7ec1304773874e 0x17408547dd83e2) (w 0xa9c07181088fbf 0x146408a85388fc3 0x1f9633982b88fc7 0x4323f3c1dd08b1)))) (q (q (q (w 0x17434247e980ba 0x17523f6c5c50fd7 0x2bc1be47ef89ce 0xaac05781088fe3) (w 0x1fd60c7879a8fe7 0x137a3fbc1c10595 0xbd41be47f9854a 0x59411982108ff7)) (q (w 0x1f6613d87d88467 0x137a16ec50305b9 0x5e41654503895a 0x1ffe15585c08ffb) (w 0x42233fc67f0ba9 0x106c33b48018222 0x201605c853e9007 0xd1a403c42308ad))) (q (q (w 0xfd41fc8809826a 0x203620084129017 0xe1a33fc67f0ba5 0x172a407c3850046) (w 0xdc4403481185ea 0x1112403c425077e 0x4dc1634813867a 0x203c17d8384902b)) (q (w 0x206624484de902f 0xfd240dc39d0efd 0x840b4481d873a 0x2086106820f103f) (w 0x208e29f80a306f9 0xa9415581dd0b81 0x83c0aa881e904b 0xcac1df481f841a))))))) (q (q (q (q (q (q (w 0x201c17888278666 0x1dfa403c5d10b92 0xbd41bc482986d2 0xccc19783f49057) (w 0xd441ce82f1105b 0x20be1c6837886a3 0xd24199832f07ea 0x20a2418c6f30b9a)) (q (w 0x20c2414c2f10ee6 0x20462e684891022 0x20a2415c6f31055 0x172440383511022) (w 0x15ea1a8c5d30ba2 0x20ac2e648118556 0xfd42e5838d06ae 0x176423e88070692))) (q (q (w 0x14fa414c32f0666 0xd44414482b826a 0xd9c1fa48298ba6 0x17442e482f106ca) (w 0x106c40988071052 0x17643f784390baa 0xa921a8c5d306a2 0x832403c70304fa)) (q (w 0xe7440b4813845a 0x20c605081089053 0x1d8a419c6c10f4d 0x5c421047638636) (w 0x15ea41bc4a7106b 0x1d8c178483980ba 0x1e9a41dc5d10b92 0xc6c1df483d87c2)))) (q (q (q (w 0x2106112853e907f 0x115c22f81f108f1 0x19de17a86769087 0x211611281210569) (w 0x106c23e84e70921 0x212640c85cc908f 0x10bc3bf836b077d 0x213607683c69097)) (q (w 0x119c22b85d11095 0x172440b484b9076 0x106c1c88490909f 0x11f440585d50a7e) (w 0x1764175884f0b9a 0xdb423085d31096 0xefa248c83b06e2 0xdac22b880b885e))) (q (q (w 0x1c0a427c4911076 0x20942bd4851826e 0x173420d8676904b 0x17242e588170baa) (w 0x100442585d90ba6 0x1246427849108ae 0x201233bc7ff0af5 0x1cc62e28731044a)) (q (w 0x1ffe23583dd0985 0x176424884e10bb6 0x12461a8883b1096 0x20161fd836b07f9) (w 0x130a41dc27b04c5 0x4e4381484b8d82 0x214e27184de909f 0xae242ac2250fa9))))) (q (q (q (q (w 0x28c1bf48578436 0xfe4428853f0af6 0xbd4244882f079a 0x14843ef857a90a3) (w 0xfd41fc83430222 0x214441780dd079a 0xbd418d83cd0786 0x173437982f10912)) (q (w 0x17242e8835706a6 0x172c2e984910692 0x214611884a2905f 0x7a2202c2db0809) (w 0x103c23a41e9828e 0x11de207847688eb 0xbe217ec2d505f9 0x51c0f342f985aa))) (q (q (w 0x6460a2819083cf 0xbea1afc2d906bd 0x103c23942fb85aa 0x7960a381e488e7) (w 0x1a6a0f1c14703c5 0x103c23c469b881e 0x1a2616b868888f3 0x108220fc40b083d)) (q (w 0x103422144218816 0x1a9e0a386a68887 0x1c7a3a9c2af0ea5 0xb643a4471f8286) (w 0x1cf6207873c8e93 0x73a3e9c40f0fa5 0xaa440841cf86e2 0xabe15787029023)))) (q (q (q (w 0x61a18cc2cf0631 0xb441a6413d827a 0x5060a08402830f 0x1c92119c0b50465) (w 0xb5c3cc42d1828e 0x100e1ef87d6869b 0x1f3a151c2a3040d 0xfb43ef42a7854e)) (q (w 0x1e6624687f08e4b 0x7e2366c6c90d99 0x13cc00041f98df2 0x13d627a800089e7) (w 0x52a000c4f10001 0x13ec0a544f189ee 0x12c628b84b08297 0x227bc51509f9))) (q (q (w 0x143428340018a26 0x13f6286850a89f7 0x13d2279c50d09e5 0x50c00a44f589fe) (w 0x5460a880148287 0x520a4c1490029 0x51c00a4145828a 0x53e0a78014828f)) (q (w 0x5227fc5790029 0x16e400a45078b62 0x14362da80148a17 0x52289c55b0029) (w 0x147c00a45158b76 0x1e003815e802b 0x57a006c00d02bd 0x16a40af40118022)))))) (q (q (q (q (q (w 0x101c169814082bf 0xb4e1b487d28283 0x5220e7c40f039d 0x18840af414985b6) (w 0x101e2c284fe82bf 0x142a27fc6230a0d 0x189428645078c52 0x14362b285128a17)) (q (w 0x52289c62d0a29 0x120410040158a52 0x145613e86b48403 0x19e228bc3eb0fe5) (w 0x44c153451f89ce 0x156e1f58798854f 0x51a2bcc2090d4d 0x1e122d4c00d000e))) (q (q (w 0x1ae22d8c0050122 0x9f43da45b584e2 0x16ee1b387ae8b73 0x188622c836908bd) (w 0xad233cc69109bd 0x28c3f046b5844a 0x19cc38082b68f33 0x1f3e14582c88f5f)) (q (w 0x1f4e29f86730d01 0xf8c1a1812f07f5 0x1f7e24084de8faf 0x3400880070b35) (w 0x1fce08d87c68fe3 0x132242cc317066d 0x2bc086485b84fa 0x2ec05e859a90bb)))) (q (q (q (w 0x9c407485c290bf 0x218638b82b50aba 0x2184431c11b0af5 0x5b41064861844a) (w 0x3741a483c090cb 0x1c0425c486786f6 0x45439248698b8a 0x21b638b85c490d7)) (q (w 0x174411d82410fe1 0x17242e886d490df 0x21c621c84448dab 0x9ec07f80750591) (w 0xe44051837a80eb 0x12e2439c53f0af6 0xda4263487584ea 0x4ac3e985c490ef))) (q (q (w 0x27c1c447d38262 0x21ee35185d290f3 0x213c43ec34707e9 0x174a43fc6d507f2) (w 0x17642eb8463108e 0x16e42ed48818baa 0xabc2e282a51102 0x20bc43f838d06da)) (q (w 0x16e62e485d105e2 0x20261c888090a7d 0xe1c407808d0b35 0x21fe1df83c1009a) (w 0x17441788881869e 0x1f1a441c6d50b92 0x14fc433c0a310ce 0x11ec1a381350af6))))) (q (q (q (q (w 0x2024088882f0bae 0xfe41fa88830b9a 0x20262dc85d90daa 0x19fa439c13710e5) (w 0x12bc26f467f88c6 0x1ed413e85c31107 0x19fe23d867f0bb6 0x1ed413588630569)) (q (w 0x218611288610bb6 0xf04430867f0b89 0x218608c87c68cff 0xdb429f838d0cfd) (w 0x16e440483650752 0x1b542e485d105e2 0x16e641785d70bb2 0x16e233fc1c50589))) (q (q (w 0x6740e245b98df2 0x1c5a404c2cb058e 0x9d442a47318e62 0xe9c36a83f890ab) (w 0x17242e882f10b72 0x213c1d3887c90c7 0x174417885b90daa 0x1fc2431c8630b92)) (q (w 0x130c263843f03e6 0x174423787b90946 0x221e051810c910b 0x22262e9848309bd) (w 0x1734242886309bd 0x22142ed84ab1102 0xbc436a85b9074e 0x20bc2eb85c90ba2)))) (q (q (q (w 0x221623784c290c7 0x1712445c0dd0a2d 0x220437947e58fca 0x17242e882f1074e) (w 0x16e636a85b910c6 0x1f4a2d8c0970b61 0x7ec23a46d58222 0x1b5609786d48de7)) (q (w 0x22607f80890135 0x1bce26186f30991 0x1e923e9c5d10fe1 0x11623d2c6f306d6) (w 0x6427a47f188da 0x142419c8335007e 0xde41be8085030e 0xfe1ab887e8033))) (q (q (w 0x1d7a042c1990321 0x3b40e4450981ce 0x1dee076877a8393 0x207a431c27d04c9) (w 0x79a40fc4790d36 0x9a4132887f83de 0x223617b82f09103 0xd7a447c25b0991)) (q (w 0x1d8c448c3c3012a 0x224e17583cd0636 0x208e1c683af1045 0x21123d7c7af0b89) (w 0x1eba380c55d0e02 0x14842ae85c50246 0x1ebc380882a8f5f 0x147c2e947018b8a)))))))) (q (q (q (q (q (q (q (w 0x147e417833d068a 0x125a36ac6d50e01 0xd143d74701871a 0xebc42087009057) (w 0x174c20d882b07fa 0x20bc2ec87a307a2 0x1752415c5c50baa 0x20aa420c5d910f6)) (q (w 0x19e425585d70d22 0x1bd406d482b8bb6 0x15ea37ac2c701b2 0x992422c0dd10d6) (w 0xce2435c2790316 0xd14290887b9072 0x1f4a44ac3fd067a 0x170413b81dd10ca))) (q (q (w 0x87c16382cb0f42 0x14fc2ec8841042a 0xbd444a838d075e 0x1a442e6882b0ba6) (w 0x175c41784ad0b86 0x1a462ed86790956 0x1a442ea86d50bb1 0x28c02e81f89057)) (q (w 0x4e42bd853f0a42 0x1a44088882b026e 0x12ac3e646918b9a 0x20ae2ec85db0bae) (w 0x175428f86d507ed 0x20ac417839b0bb2 0x147c1fe43f78d22 0x20bc1cd85d90baa)))) (q (q (q (w 0x157228fc6911056 0xd5c1e883870e62 0xe6c2e285db0bb2 0x444348882b105e) (w 0x19c21fbc3f70a3e 0x147e1cd83fd0606 0x1b56348882b105e 0xd5c1c3809f0219)) (q (w 0x4e42bd852100ba 0x20bc1cd86d50222 0xfde34883f71056 0x16e419782eb0de5) (w 0xfdc1e787a307f6 0x1b5621e86f28d23 0x1cc62dc82eb07ee 0xefc23a842d0fb9))) (q (q (w 0x21cc13e83490f6a 0x137c25785c30eb2 0xfd42ea833d068a 0x1a442ec85d708f6) (w 0xb9c1fb86f30872 0x11ec433482b8e62 0xebc29f81110af6 0x1a44415838d0e62)) (q (w 0x1a462e685d70bb2 0x11d40aa81f70cfd 0x170c13e843f0f6a 0x10e43ac84df095e) (w 0x17642eb847b0de6 0xd142ea833d05ce 0xfdc348839b07ea 0x19fe1fb83cf0e62))))) (q (q (q (q (w 0x208a348c1dd0419 0x21c04e473185ea 0x19e2043c0d901b6 0x19e206dc67f007e) (w 0x19fc41780db0736 0x174c17a887a81b7 0x20bc1a28521067a 0x173233cc3f50cfe)) (q (w 0x19e633f8679007e 0x36c26987310af5 0x20bc33c839b0b9a 0xfdc1e785d30cfe) (w 0xf641ea82f081b7 0xfde44485d687ab 0xb1233cc2f70711 0x7b40f4467f8462))) (q (q (w 0x992398c2130422 0x37408547598982 0xd2c054837e9047 0xe841cb82f08697) (w 0x20ae0258190872f 0xeae1d983ab05e1 0x1dda420c2430595 0xcb433a486786e2)) (q (w 0x11dc251432d86d6 0x21ce44883be8ceb 0x128243dc28f0991 0x1322444c4710456) (w 0x131a448c43f0506 0x10da44ac47104fe 0x1eb421e84c904ba 0x24c0f348978636)))) (q (q (q (w 0x12f444cc26104ca 0x11142ea489b884e 0x101444b44458832 0xb9c1858776913b) (w 0x85443787e4913f 0x22442ea83f90222 0xfd41a284af0b86 0xf3c44985b901b6)) (q (w 0x175c1fb84ab0bb6 0x224c2dc830b094e 0x12ac2ed83cf07ea 0x228606d85d707ee) (w 0x27c43787ed0af5 0xd1434f84a70a42 0x228444e85b90616 0x22441fc83f50222))) (q (q (w 0x12bc2ed85c3079e 0x36c2eb83f70956 0x1dcc1ce889287ef 0x36c2e885c907ee) (w 0x1fb60ed821287ef 0x1322450c1fb08ed 0x16e2451c43f0526 0x20722dcc2e705d6)) (q (w 0x11da452c3270652 0x166a453c42102aa 0x12242e948a983b6 0xc1c1c248ab8b9a) (w 0x117a248c3570922 0x69426348ad86ba 0xd5c4138396915f 0x22ce0ee82629163)))))) (q (q (q (q (q (w 0x22d623481d908b5 0x20f61cb88b11079 0x2122458c2f50ba5 0x21b42ae48498ce2) (w 0xeb442448b78272 0xfdc41785d3060e 0x2114290484981b6 0x22e6437813910d6)) (q (w 0x128c10a88bb90da 0x36c1fb882f075a 0x100421b48bd8222 0x22fe19a8413062e) (w 0x2082460c2790589 0x10e422248c383ba 0x11a43e9818b117e 0x107420c85db117a))) (q (q (w 0x12442e682f507fa 0xfd41e8855d0ba6 0xfdc41783ad0616 0xe3c280444581b6) (w 0x105c01d80df0036 0x28c3e3810d06fa 0x148409a857b0a7e 0x1574222833f0682)) (q (w 0x173408883d105ea 0x170c24883fd07ea 0x174c42484d3095a 0x171c2e784190616) (w 0x20bc1d682ff0b32 0x6e2ed80db07ee 0x122c2e0823110d1 0x176c01f83d10ba6)))) (q (q (q (w 0xeb4253849f08c2 0xfdc00d88ab105e 0x21b201dc4df01b6 0x15741fe88b90222) (w 0xfc33883d10606 0xcfe10a882f075a 0x4441e888bb0ab9 0x170c10a83fd07ea)) (q (w 0x20bc1d684a7095a 0x6c2ed803b01b6 0x20e4290438f87ee 0x22c419c838f068a) (w 0x12b42e1833f0b9a 0x36c41783ad094e 0xfdc00d85db0076 0x2114435886e8077))) (q (q (w 0xcfe290855d0f5e 0xe3e08881310fc9 0x148408883d1116d 0xcf41a083fd07ea) (w 0x6c25382150076 0x36c1fb882f075a 0xe3a00dc5d50bb6 0xee1fa83f9068a)) (q (w 0xfc2e688190ba5 0x20bc1d6801b0792 0xcfa01fc0db07ee 0xfc25685c30076) (w 0x129c10a83450bb6 0xf242ea83f50616 0xfdc41783ad0036 0xf3c1fa401b81b6))))) (q (q (q (q (w 0x119424f830b0077 0x36c1fb882f075a 0x11bc3bf401b8036 0x10fc262403f85ce) (w 0xcfe185849e81b7 0xe3e360888505e1 0x1b5a1fbc6d505e1 0x9f4130444588c6)) (q (w 0x140609682c68923 0x1daa2aec231058d 0x3b43fa45998652 0xd6c05d83868b87) (w 0x1b560f082688b9f 0x21ca36bc3d107f5 0x1ebe3b9839d079a 0x172a1fbc6c107ed))) (q (q (w 0x11c4251401b8036 0x20661d686c08fcb 0x131a41cc3fd07f6 0x119419f484588da) (w 0x138c2ea433f905e 0xe7441788929093 0x17442e483ad0ee6 0x1fbe3f785d890d3)) (q (w 0x176a434c01b10d2 0xfd41e788499092 0x6a436c8690036 0x12c21b48499092) (w 0x9f41ac80ef080a 0x132443983c3077e 0xd1c175882d064e 0xfe409c81310616)))) (q (q (q (w 0x7e219fc33f079e 0x129c11885c10142 0x14fc088886d067e 0x172c2bd805d026e) (w 0x13ac2e281390a42 0x21241e783f90baa 0x6c3f7801b10d2 0x7e613b87d28037)) (q (w 0x11da19fc8250bad 0x1fbe25085c586da 0x712412c1fb0941 0x33c081484982da) (w 0x84048814290d3 0x21be0c081a890db 0x17c2442c39f0711 0x12b42ee48ab844a))) (q (q (w 0x22de033810a9163 0x220a45cc1b7056d 0x7bc13448bb8906 0x3a413248bd84ca) (w 0xdb41b28456917f 0x231e14284c8918b 0x1d82464c1ef098d 0x2541df476186d6)) (q (w 0x76413048cb8786 0x70411f82ca919b 0x1f3e0df87ce919f 0x22b2468c287058d) (w 0x234e2f0859f0d32 0x2356132809304c1 0x6aa46bc6c10781 0x219c24f48d982c2))))))) (q (q (q (q (q (q (w 0x1ddc453877e90cf 0x236e0f881e6914f 0x23761c2886d0711 0x237e178836b0781) (w 0x78a470c08f028d 0x238e22f845703e2 0xe2c1c3830505f5 0x117a473c35911cb)) (q (w 0x7c422f48e986ae 0x117a475c35708ae 0x23ae1ab88eb03c6 0x16d246fc77511bd) (w 0x137410248ed837a 0x9dc0f348ef89b2 0x110a478c26504d2 0x7a410748f38666))) (q (q (w 0x1cc40b4815502de 0x23de0dc852491eb 0x13c247cc7110cb1 0x6dc42b44f789ee) (w 0x23f60b1841691f7 0x23fe18783070711 0x91a480c05f0355 0x128c3dc81f3057a)) (q (w 0x241625f88a09207 0xc6c1e18333086d 0x24260d28442920f 0x13ba485c4770941) (w 0xd9c1e144ef8872 0xd7a486c84d06be 0x21dc46b490f86ce 0xf4e3a782e707a6)))) (q (q (q (w 0x78a396c0a50e59 0xca40f7843704b2 0x21de21e84c3098a 0x13141db8259086d) (w 0x13043a049118986 0x131c12d83c28e83 0x244421284270e82 0xbc418784a10d4e)) (q (w 0x115c04b887705b2 0x1d06462846508b2 0x574206891103c5 0x116422b80970e82) (w 0xa0c262474188ca 0x7b420585a9087e 0x128c3dc849f0d4e 0x115c16c80970e82))) (q (q (w 0x1a0a3a0c46508b2 0x140a341c4eb0682 0x19c28e487789c6 0x16c295491180be) (w 0x6a489c9110b0e 0xe7433e49158df2 0x24661e683c2922f 0xb64462830f05e2)) (q (w 0x9a48dc40b08ae 0xec41ce80c305f2 0x24761a0844a85f3 0xbc412f831b1235) (w 0x78c20582d9118a 0x25c187842102aa 0x15f248dc45908ae 0x43248fc2ad0552))))) (q (q (q (q (w 0x241c178492180ce 0x115c16c88c5061e 0x221c32249238816 0x249633e85910aa2) (w 0x160429d84eb11f5 0x221c2a048fb8216 0x249447d85e50afa 0xec417cc2f900ae)) (q (w 0x19f40a3870306a2 0xd5c1dc877b086e 0x5540f182d90636 0x37422c8457012e) (w 0x23ee1dc83fa86a3 0x78c12d82c506a1 0x127422c809702aa 0x5f40bb891b1246))) (q (q (w 0x23141788421106a 0xc3c205845705b2 0x5f408888fa82fb 0x5f622b891b1246) (w 0x81a1a8c31b1231 0x122c0b1849d814a 0x19342a686410552 0x5e417c48fb8bd2)) (q (w 0x247c22080070482 0x97c0888147086e 0xd441fd877b01ba 0x23ec3b987610636) (w 0xeb41d8871f105e 0x245c0f682d90396 0x25c0be84a10d4e 0x5e622b835708b2)))) (q (q (q (w 0x17e42c380e30acd 0x1644071856e82fb 0x5640c842f98c02 0x10dc025825f03c6) (w 0x1dcc344832f0786 0xec41f7882f11f6 0x25c16c81cb06ae 0xc24462845908ae)) (q (w 0x13ac334417982f2 0x1c7e1ab845683c7 0x182a47dc3b707e9 0xee41fa4917836e) (w 0x23ec21b81a504ca 0x16a40c5877f0616 0x127c35381ed0816 0xb640bc84a30f72))) (q (q (w 0x5e622c8457012e 0x1602353c90904c9 0xcfa47dc60b00ce 0x1c283433f855a) (w 0x168a48dc655001a 0x248e2fe800d000e 0x1a492c58d0019 0x249420349278b1a)) (q (w 0x444914925924e 0x247e48f86769247 0x1d9c2c74927845e 0x163400889249253) (w 0x13141b88474924b 0x9a2496c4c91257 0x442d3492f81d6 0x24c63078007001a)))))) (q (q (q (q (q (w 0x24ce22c86210d35 0x124a493c9270e05 0xbd430644938836 0x7cc13049358c22) (w 0x10fc4958890926f 0xa0c44c492b8506 0x1d363a684749273 0x24da457c8af0985)) (q (w 0x1d34239493783da 0x1d360f987b488e7 0xf8c1fd83310205 0x24f61ad88e49277) (w 0x24fe498829f0fa5 0x25062f282a90b99 0xce24a1c4650989 0x137417a834100be))) (q (q (w 0x1f41988054928b 0x9dc163494780f2 0x252e12082ca9293 0x2fa4a6c3c90d59) (w 0x10524a7c387101e 0x16144a644158836 0xd14178494d8b1a 0x1b0426449518686)) (q (w 0x128c187883492a7 0xb9c41b49558942 0x20de4aa847706da 0x255e18f80e70785) (w 0x25662c685850ef1 0xb124adc285117d 0x134077495d84fa 0x11c413f84c492bf)))) (q (q (q (w 0x258e120895c92c3 0xf024b2c235094d 0xa44263496781d2 0x15fc256859692d3) (w 0x25b611888c092d7 0x150a4b7c2310419 0x129a4b8c6050722 0x8b416549738462)) (q (w 0x25de04b81e892eb 0xd1a4bcc1f108a6 0x105a4bdc2e705d6 0x25e4107441782c2) (w 0x25f61188851070e 0x25fe1c28307102d 0x844106808f03d1 0x260e23e858e9303))) (q (q (w 0x11224c2c4e10ecd 0x44c4184987837a 0x262612188149063 0x262e1c28307094d) (w 0x263607181130215 0xff24c7c3d10d59 0x25440e249918ede 0x265603385e29327)) (q (w 0x21b24cbc39b0ec1 0xdc4482486d85b2 0x20d62058834920b 0x1662467c133119d) (w 0x13942da459985ae 0x16a600885a88b6b 0xd2a222c4e10889 0xfac42e434b87d6))))) (q (q (q (q (w 0x24ae0ac892a90bb 0x1f0a4c5c3a11315 0x2434547c389ae 0x210e38388428d17) (w 0x23b201fc2ef007d 0xbbc1e948ed89d6 0x2556388895487a7 0x12e23e6c4e10f99)) (q (w 0xa7c0d4499989ca 0x215e14e88569337 0x221a14dc29b0a05 0xfa41bc43eb87d6) (w 0x1ebe1d387ae86f3 0x1442443c74f11bd 0x1406248df853e 0x57c2d440c38186))) (q (q (w 0xd2e242834a818b 0x225a2d4c2ab10b9 0x12ac3e6489787ae 0x1d609680748f9b) (w 0x227214dc4e50535 0x13ac46f489d87ae 0x248e2fe892291bf 0x2676310847908b1)) (q (w 0x3be001800501dd 0x181c4cfc2751331 0x129c10a87169343 0x215430249a38542) (w 0x4441e786071346 0x150c2bf83f50542 0x4bc09a85f50ac2 0xc1c18183050272)))) (q (q (q (w 0x215638c82c48543 0x268e11382890589 0x21424d2c2270589 0x9cc22249a78ee6) (w 0x8b411387d29353 0x7a400281689357 0xde617a8378935b 0x26be31f82f50cc5)) (q (w 0x26c6006815f0285 0x26ce26e84db0ff5 0xd044dac1390a39 0x198c20d866e936f) (w 0xbac1b3887c9373 0x934152487d85ce 0x12840f8820e9377 0x197c20d866a937b))) (q (q (w 0x340088512937f 0xe1a4e0c659000e 0x23405f49c386d2 0x271e36084c6938b) (w 0x101a4e4c08d04c5 0x83a4e5c59b055a 0x217c10849cd8172 0x274619f8260939f)) (q (w 0x174a4e9c1dd1265 0x176a2e9c58f055a 0x13222edc597055a 0x62c13049d5879e) (w 0x275a4ecc1dd13af 0x22a410749d7867e 0x217e4e7885f02ca 0x174a454c41b1239))))))))) (q (q (q (q (q (q (q (q (w 0x176c2ea84db130a 0x269c1728420930b 0x1b8c0ee84770942 0x13442dc85c90ba2) (w 0x273e118815302b2 0x5b40bb86911215 0x4e4163490b82aa 0x242c3e981c504ee)) (q (w 0x8c426885b9139e 0x96c1af877493b7 0x5c41ce820d03b6 0x11dc25089a710a2) (w 0x13442dc85c90ba2 0x1b4a2e4c2770462 0x1724348882f075a 0x19fc4b682770fa6))) (q (q (w 0x174a2e8c23113b6 0x26740b08401082a 0xa9426d81dd0d22 0x166a20ac5d9123e) (w 0x26ca369c08d01da 0x217c2e6882f8722 0x27c3698269031e 0x110c21b46d3841e)) (q (w 0x166c221c31f06a2 0x1b4c0ed825b04b2 0x174c20281650b96 0x166e2ec891f054a) (w 0x8340c7825b0885 0x28c3fd444390be 0x172c22185cd0722 0x10142ec84dd09b6)))) (q (q (q (w 0x15ec48f82a50ba6 0x1f4c29f84150b36 0x23041658277026e 0x261410a85d5058a) (w 0xa9448f85d10bb2 0x134448e85ca8887 0x17542e9841b035e 0x247c2e885d90886)) (q (w 0x5b4348459b854a 0x7e416345d39186 0x148409c81c1037e 0x261410a84430b36) (w 0x247c15285d10bb2 0x1f4c4d5894883f3 0x26aa221c1c1037e 0x148616582c904f2))) (q (q (w 0x2742221c1390886 0xaec2ec819708c6 0x175a2cdc2311356 0x242c34885d908c6) (w 0x14842cd880902da 0x242c4e781c48a43 0x148416084630bb2 0x166e26885b90886)) (q (w 0x984131804b10d9 0xcfc348845b041e 0xb0415f859b0bae 0x16e4221852108c2) (w 0x255420a433f89a2 0x175448f82a50d22 0x172423185d8882b 0x9dc3e984150bae))))) (q (q (q (q (w 0xcfc23082c51182 0x247c2ed857b03f2 0x118c4eb433f854a 0x8c44d582bd0bb2) (w 0x7e42218521067e 0x247c2ed857b0b72 0x5220fcc4d1054a 0x1024003800d0022)) (q (w 0x10560e980c4867f 0x34221c0110285 0xda423b452182be 0x16e61b888a68b37) (w 0x203a2e4c27b117d 0x3a41e145d186ae 0x163425988368bb3 0x26ec2bf81d303ba))) (q (q (w 0xa0413245db923e 0x10da140c269082a 0x70420a46d3880a 0x77413047d3837e) (w 0x1a44010820e8ff7 0x1054107485f83ba 0x108245fc02102ca 0x128c460c177061e)) (q (w 0x1c0c13c8231058a 0x1472485c9bb0afe 0x7dc22c4985923a 0xb4c1dc84c69357) (w 0x1bac182876a9367 0x24aa182c3870716 0x1dae13c818b0ff6 0x15fc11389250462)))) (q (q (q (w 0x1344494492b9376 0x16542c8821509b6 0x9e43fd85930e52 0x62c11889bb0afe) (w 0x15fc11389251256 0x1c0a494c7031376 0x24a648f8929045a 0x24ae004800f080d)) (q (w 0xbc420e843f0829 0x24a42c684a7087a 0x23544958261123e 0xf3c26484c708de) (w 0x1eba4e7c9bb0afe 0x16344e787730656 0x2354495891f0ff6 0x26ec2bf83cf0992))) (q (q (w 0xc2c18484a69257 0xe741d880c0939f 0x24ae403892a93a3 0x83c4de81dd0b89) (w 0x12841ce83b10182 0x247c49489bb0afe 0x74c23b49bd9256 0x22fc10649d783ba)) (q (w 0xdb42e289d702b2 0x16344de885f0942 0x247c49489bb0afe 0xfc41e049bd9256) (w 0x252c12d83a706be 0x242c4928177058a 0x84405e885f0e06 0x12644aa820d03a6)))))) (q (q (q (q (q (w 0x26ec2bf891f1252 0x27441084499937a 0x242e24c891f1252 0xec406085db041d) (w 0x165c48f8929073a 0x126648584991256 0x96c48283690781 0x1a44106867f08ee)) (q (w 0x15fc0aa817102ee 0x214449589291376 0x126448f870312e6 0x242e07684068bb7) (w 0x1b8c4eb82e70841 0x25cc2ed870f124a 0x15fc24c870310a2 0x24ac48f89291376))) (q (q (w 0x163413b88368933 0x176e49489bb0afe 0x76c107808d04d1 0x24a44dd857f0932) (w 0x76c4974499923e 0x1c3e4dd857f123e 0x83410780211215 0x9a43878929123e)) (q (w 0x161a387c9bb0afe 0x24ae20d890b930a 0x2162497c1b91239 0x213c4db86d31226) (w 0x111425b894d0872 0x165426e84d709a2 0x16442bd85930932 0x1ca42cb85870e06)))) (q (q (q (w 0x96c40384990b26 0x26ec2bf870f03ba 0x164225bc26b123e 0x126624c85950836) (w 0x1472394c439088d 0x24a4162484f8372 0x1f4c48544b7896e 0x16342c084b7035e)) (q (w 0x26ec2bf891f09a2 0xabc24c85910e1e 0x23420344998b1e 0x97c106820f0042) (w 0x24a44dd857f0096 0x101a25bc499123e 0x15fc1078021031e 0x247c10684991376))) (q (q (w 0x20bc2ca470f9252 0x10c43e485870bb6 0x2ec048853b0b12 0x201c2c7870f0e26) (w 0x83c131809f0e06 0x24a44dd857f041a 0x12de25b8499123e 0xb140cb87d31091)) (q (w 0x16222edc2590e06 0x163c2c380bd128a 0x176c108818f080e 0x14740ed857b0b22) (w 0x96449482c50fa6 0x15fc2c684b70932 0x966381891f1376 0x25ca24cc0bb041d))))) (q (q (q (q (w 0x138c2c844b78fde 0xbd42c3457b8b2e 0x6617a80188bb7 0xb2c1fc81750de9) (w 0xda44074175826e 0x98a2e2c5c508ee 0x13c3af470f84fe 0xfb429d404f8096)) (q (w 0x4429e47138a92 0x1534003854d001a 0x4400381448a7b 0x8b419f899c900f) (w 0x1c2d6482f8462 0x216631a8011001a 0x242e31b81630bc5 0x6a12bc9bb04ad))) (q (q (w 0x16c38446f78dee 0x251623284a09253 0x1c6a4a6c68910e5 0x17c31d471b895e) (w 0x276e245865e937b 0x277605780a10a95 0x150c2bf80a30bf5 0x150405185e493bf)) (q (w 0x1c27f49dd93ba 0x2786326800d0022 0x246a4f1c289058d 0x58c384491b8022) (w 0x14942ff857f00b6 0x17c40b1866093cb 0x1dd418283c093cf 0xc3c33849e986ae)))) (q (q (q (w 0xc2433849eb860e 0x16644bf49ed8606 0xf043a7875f13d6 0xfb419d459986ae) (w 0x21de4dd887693df 0x27c617a80670675 0x9524f9c0e31061 0x6dc15942559376)) (q (w 0x1cb24fbc26b13eb 0xbcc01349f982c6 0x86c08d82b493f7 0x27fe033870893fb) (w 0x191a500c2ad04b1 0x127a501c487091a 0x184a502c40f0816 0x199a339c7570ce6))) (q (q (w 0x1f6a3abc4eb09d2 0x19042b483e30c3e 0x46c2c74a07873e 0xb8c4214a098a9e) (w 0x20aa505c2db05b2 0xed2415c437112e 0x6fc1644a0d86da 0x284617a8338941f)) (q (w 0x1622509c05b0215 0xf409e4a1580b6 0x17ea01ec1a70356 0x9ac159413d8b6a) (w 0x1b860c786e0942f 0x190a50cc21511bd 0xec42514a1b8916 0x287e0718568943b))))))) (q (q (q (q (q (q (w 0x12b4510c9bb09bd 0xfe41ef89509447 0x1f5c3ed8a2587fa 0x23b608e88ec944f) (w 0x45c2968a270ad1 0x187c3208111023a 0x16ba514c11b0a96 0x8fc2d74a2b8516)) (q (w 0xf4409886ac945b 0x190406e80e30ad2 0xa1c5154a2f8c3e 0x11a411d84a29457) (w 0x28ce4a883fc9463 0xfe2055c0ab09d9 0x106c32144ed8fb6 0x190421e84ec946b))) (q (q (w 0xcbc3ed44ed8c3e 0x28e627582b8946f 0x15a251dc4af1441 0xdbc08149f393e6) (w 0x1c6e4dd871a8207 0xfe41fd83a912a1 0x28fe23284c6947b 0x191a520c2391029)) (q (w 0xa342d74a43895e 0x191c21f8942948b 0x6dc2da4a47895e 0x18c603386309493) (w 0x190a053c0a70155 0x138c32240ab82c6 0x192c25689bb09be 0x286c2f24a4b8bf6)))) (q (q (q (w 0x286c33e8a4a9437 0x29363b983fc9497 0xfec1fe83e30ee5 0x29460db8644949f) (w 0x2912529ca1b1441 0x1842794a458512 0x291c2d7406180c6 0x18e11d8241148a)) (q (w 0xaca279c46b098d 0x291e27489bb14a2 0x26ec1278a51034d 0x58c1008a4702c6) (w 0x173432486cf0c86 0x69e2fd85e50c1a 0x137a100c9dd0b11 0x26ec32284e70cfa))) (q (q (w 0x93e2fd86950c92 0xfec1fc8a370f49 0x19f451046cf879e 0x291e09b86ce946f) (w 0x15a2529c67d14a5 0x9ac1378a3f07ca 0x295e275864494ab 0x294e2fd860d14a6)) (q (w 0x1ed252cc2431439 0x296e2328241148a 0xeb452ec43d1095 0x119452d86df0ee6) (w 0x93c525861f0c82 0x1c6c2f24a5b94a6 0x200238dc589145e 0x80c10a82c71376))))) (q (q (q (q (w 0x1c6c135898913ba 0x16245178a37099e 0x191c50185e51376 0x17ec1278a5314b6) (w 0x2ac2f242038bca 0x108c3d3424f8b9a 0x12bc32381a70e82 0x17ec1018a4b079e)) (q (w 0x4c44f9854a834f 0x125a38dc9bb026e 0x1c6c1fc838d146a 0x135426984cb0bca) (w 0x19241018645079e 0x125e2fd8a4b034e 0x1b2c146844f1055 0x212c26487db0d12))) (q (q (w 0xfe43d183fb0ffe 0x190409b84ed0d5a 0xf3c25786470c3e 0x87c24b858889db) (w 0x13b42a585e50c92 0x17ec5258203034e 0x1b7c21e8772892f 0x69c24b80630f4e)) (q (w 0x80c2578647079e 0x17ec30f86411496 0x69e0ea882080c7 0x20da101c9bb1175) (w 0x17ea24bc95503e2 0x7cc26244ed8d72 0x11ec323471b83ee 0x1b7c46089448fff)))) (q (q (q (w 0x22ee18784a29003 0x230644484710842 0x8323f8c1d50fe1 0x18324f9c1ef03e6) (w 0xd1a09ec64b027a 0xfec3d18a27087a 0x152c1f2812b0992 0x9ac13782250ad2)) (q (w 0x187c32086b90572 0x280e52884e91376 0x2602456c1df1159 0xfe2517c1ab02c2) (w 0xfec1a18a358ee6 0x292e0db85cc946f 0x4f6322860d027a 0x1b02501ca030c91))) (q (q (w 0x20e451b8a51868a 0x17ec50185cc946f 0x28f2501c60d027a 0x13ac2764a3d826a) (w 0x294e212887289db 0x1ed42648a5b88de 0xf3c1358a5514bf 0x191430685fb09da)) (q (w 0x191209ec13d1406 0x4f6306813d1496 0x13b63068a290b11 0x283c2d7413d827a) (w 0x4f4113822d1456 0x7045154a0380c6 0x4f450182c70596 0x16bc5228a0e9407)))))) (q (q (q (q (q (w 0x18c09e8227045a 0xb2c0e08a449453 0x28a609e8a29058e 0x28ae23f84850cd5) (w 0xa02522c05b0b51 0x6d4358428181d2 0x114c22a8178836b 0xbc420e84a682f3)) (q (w 0x292e03385a888a7 0x43252ac05b0219 0x29862c0801b11f6 0x128a531c37113ad) (w 0x12242f54a65920a 0x86c3d94a67891a 0x26564ca857c8f67 0x22ae39788ab0a81))) (q (q (w 0x1cbe397875b0a89 0xddc4ee80a50a75 0x57c00688068eb7 0x29a620684c4900f) (w 0x29162ef8a450a4d 0x1952535c21d0a21 0x195448d4a6d8e0e 0x29be2d485ec9237)) (q (w 0x1324169842d0789 0xa1407484c704c6 0x9d433443c587b6 0x244c2d44a718ade) (w 0x29d617a88fc94e7 0x29de03380e30215 0x266a53cc0e30a2d 0x14445384a7b8302)))) (q (q (q (w 0x10543874511856a 0x3ac2d6470f801a 0x12ac2994a7181da 0x12b43004a7d8a6e) (w 0x11bc2514a7f8cd2 0x2a0e257863a9503 0x2762542c16313fd 0x13a45354a878506)) (q (w 0x275e4eb84a289d3 0x1ffe51587ff0c91 0x163a515c0b1080d 0x11a42514a6b8916) (w 0x4c27f4a89847a 0x299c50d4a8b801e 0x1c008850c9437 0xa444914a67801a))) (q (q (w 0x121432f42918526 0xada385c70b0c86 0x260c2ca42b7853e 0x1c008850a951b) (w 0xfc2294a8f801a 0x2a4623484a088a7 0x17d2549c1af13fd 0x65c4034a95895e)) (q (w 0x121c24185ea952f 0x2a644ed85ee9533 0x18043b3860493b7 0xa2419f4a9b8bfe) (w 0x213c2c84a9d851a 0x2a7e0718724909f 0x5640e24aa18a6a 0x19c2bf4aa382aa))))) (q (q (q (q (w 0x23dc3004aa58bf2 0x18e40dc852a91ef 0x2aa62578592954f 0x15f2281c5030cd1) (w 0xbe43924aab94d6 0x16fa556c5310b22 0x19b2557c923095a 0x180a558c4af095a)) (q (w 0x2ac655886070956 0x17ea559c9130215 0xc7c0a64a1f943e 0x9e45074ab585ae) (w 0x2a3e3288a8e956f 0x1f9255cc06707d5 0x201c2484abb8456 0x2afe36d8415157b))) (q (q (w 0x17ea560c05b0a49 0x432561c64b095a 0x28c52a4ac59226 0x1f1c02d851894ab) (w 0x284c2c44ac78216 0x1a4425b4a138a5a 0x8b40aa816d02ee 0x2b2e3e6891a9593)) (q (w 0x16fc19f89c113a6 0x2b364f9898093a7 0x3e407f83730135 0x2b3e47c80c481ff) (w 0xb0e09681bf0585 0x137a568c05b07d5 0x2b562568ad39402 0x140256bc8770b21)))) (q (q (q (w 0x3143764501851e 0x1b5421887c88ddb 0x30436ac5b1011a 0x2b660ee885f041e) (w 0x208256dc27913b1 0x9447247d38fa6 0x5f256ec2110716 0x2b7e086810900ce)) (q (w 0x10bc34d8371077d 0x280a34dc93308b6 0xe842104933825a 0x280e11888510942) (w 0x10dc0d281a10589 0x3144174ae1831a 0xa2c1614ae3844e 0xb1c14389b08587))) (q (q (w 0x402161c2c3025a 0x4b43e7405380a6 0x17fc23e86048203 0x20be113882e8f9f) (w 0x26c605d80bd0291 0x2702562ca011589 0x197a565c5bf1596 0x2b7a572c47b08fa)) (q (w 0x120c3354adf9402 0x125e388849695cf 0x9447a4ae98422 0x1982575c5b10e62) (w 0x19d2572cae515ce 0x12dc21082e7061e 0x19d6118882103a6 0x18ea573c4830cb9)))))))) (q (q (q (q (q (q (q (w 0x1e12576c6370906 0x110a577c0c5000e 0x110e006815f000e 0x2bc654e84230991) (w 0x180206dc28d01b5 0x11944aa47c18f82 0x20840b682c495e7 0x7c40f44af5841a)) (q (w 0x36a501c8211406 0x11ce146843f08e6 0x5a4410800503d1 0x128c238898102e2) (w 0x270c23a41e992e6 0x4b407e49c38e7a 0x8b442f814481fb 0x1f2440382d90b62))) (q (q (w 0x1b6c56d84310fe2 0x1fec0ee82630096 0x7043e947f184fa 0x440a1896e8fa7) (w 0x2be60d081c495ef 0x284e5008a1f1425 0x137a57dc7ff15a5 0x7ec33f4afd9562)) (q (w 0xa5c33f4aff9546 0x2602580c15302ee 0x2082581c711106e 0x12b43434b0583de) (w 0x7040d38296960f 0x69e16382cb0f42 0x26b641089ad1301 0x154c584c4830a9d)))) (q (q (q (w 0x290e52185fa9617 0x2c363bd890f0391 0x2c3e48d86ff0b7d 0x1fda588cae515a5) (w 0x12ac2df47f78266 0x299a58ac91b1627 0x12ac3254a678ad6 0x2c6623e864c962f)) (q (w 0x2c6e32e84890c89 0x2c762b684890ad1 0x2c7e25b8aff0941 0x16624dec9bd0a65) (w 0x7f43ad440b8816 0xa4614282908b33 0x28423adc9330279 0x564239493387d2))) (q (q (w 0x272604789c888e7 0x27c2418c2ab1061 0x8fc0ba49f187d2 0xa7614e89fc82eb) (w 0x2c323bec4e70ef9 0xba444f49fd8016 0x7e650081f8913f 0x1cb243ec36510f9)) (q (w 0x49c513472d8902 0x2846154873e824f 0x13a20dac11d0369 0xa7c15944e98552) (w 0x4fe09f81cc8567 0x81a0e6c3ed1241 0x8c425b49218552 0x289e1dd8264896f))))) (q (q (q (q (w 0x214a41bc711106d 0xfa400c48538956 0xfa64fe8ab08033 0x29d2184c309113d) (w 0xab40e6489f8912 0x20ae21e882a93fb 0x201a00cc4890031 0x31455e419b8336)) (q (w 0x248c51d891a94eb 0xa2455189a49477 0x25d60e08974957b 0x2b724f1c22713c5) (w 0x2bba4bbc20f12ee 0x25dc11682bd14d2 0x244c1f549779386 0x2b4c25585970aae))) (q (q (w 0x154a534c7ff1402 0x29a42c9853314aa 0x1bfc3234a699402 0x1ffc5008a690c96) (w 0x155452a864894d3 0x2b7650085950a6a 0x44409c813714d1 0x20ee074883a961b)) (q (w 0x2c8656d882f15b1 0x15fa2edc5db0b1d 0x2b4c25686fb1642 0x77459046fb8b2e) (w 0x17fc17a85f89643 0x12b459089de9647 0x2b14592c0a30aae 0x4e409b86fb15a6)))) (q (q (q (w 0x17ea37dc111161a 0x192c56984ad1642 0x1a3c09b8b0d0df6 0x164445485868df7) (w 0x4e428e858f109e 0x25ec1fa4ac58b2a 0xf3c3da873d08ea 0x9f4590cabd161b)) (q (w 0x1492593c1390df6 0x150a594c533095e 0x2cb62a98b2b895e 0x28045698b2914aa) (w 0x4e409b8b271426 0x295656281110262 0xf041df81df12bd 0x2b7a597c45f164f))) (q (q (w 0x2a7c2a44b318146 0x2cc429c85190a86 0x4dc3f88a131402 0x2b1452a81310272) (w 0x1bee34786fb0222 0xfd252ac05f1265 0x1dcc4d3834714c6 0x76c06080091126)) (q (w 0x5c420e896f0422 0x8c43888b1f0cea 0x2bf437d86bb0272 0x296c42d46759402) (w 0x19d413e83cf0f6a 0x1b1c1c74a5b8df6 0x5b433f84bd1126 0x26b44aa83ad07e2)))))) (q (q (q (q (q (w 0x1c4452d898103d2 0x4e437d8abd0462 0x8c456c41e98cea 0x165c56b857e8ceb) (w 0x1aec592810c94b7 0x4e437d89130222 0x296c5698ac31402 0x1bec35d81e90cea)) (q (w 0x298e16c845694b7 0x130c21e84230ee6 0x296c36f846507e2 0x1bec118871103d2) (w 0x1c2252dc70b03d3 0x12242c74ac38372 0x1c345634ac58b12 0x2b145098a010912))) (q (q (w 0x7a409c81310222 0x1bec35d8a5b0cea 0x19d6113894883d3 0xed237dc9b90ea9) (w 0xd1c3aac3fd100a 0x288430048058f26 0x165408c8adc9427 0xfe252dc5350aaa)) (q (w 0x146a081c3df0206 0x1f8c29d4ac78232 0x165c08985748fc7 0x29a43f187cd15af) (w 0x7140cb879f01d2 0x7a416382c9045a 0x15ba52dca5b1402 0x2b5a56cc5910226)))) (q (q (q (w 0x9ec53487e30dfe 0x1bfe50087ff14b6 0xb2411381bf1595 0x2c3a52dc975058e) (w 0x1ffc52d827904ee 0x28040f486ff12ea 0x14cc08c8a688dff 0x246a534c5930aa6)) (q (w 0x296c565c27904ee 0x7a437f8a6912ea 0x25341fd46ff9402 0x18bc222862c929b) (w 0xea44a683c90ec2 0x2c3c0ab8175075e 0x9dc13c826b0ffe 0x253252dc22f058e))) (q (q (w 0x5d41d783a90ec2 0x296c32a86291236 0x8bc163827904ee 0x1bfe50081e90dfe) (w 0x1bfe37f8ab115f5 0x1d863f18113158d 0x2b3c003800d15ed 0x123c13b8ac902be)) (q (w 0x296e0ce82310e22 0x29a60aa8177096d 0x260400380110585 0x1c444048b05052e) (w 0x29a42ae8a5b033a 0x1bfc0f482310596 0xf3c3d188048023 0x440f489750587))))) (q (q (q (q (w 0x1b0436683fa8dff 0x2016362874e8d9b 0x5d41d783a90d9a 0x9f414781570dfe) (w 0x7a400889e3058e 0xf3c3d283f88d9b 0xa343668a3a8dff 0x444f182c704fa)) (q (w 0x1242366c7ff03d2 0x24b421f819b082a 0x1cf4263419b8db6 0x278c1e7841587f2) (w 0x28ea39ec1e90022 0x8b439e827d051a 0x7a400889e30d9a 0x5b422146cd8ffe))) (q (q (w 0xb2c13e828d1302 0x1b3411887110aba 0x460f4801113c6 0x20ba366c1e90f39) (w 0x1cf60ee87fb032e 0x16fc54788771245 0x22a42fc479d844e 0x181430085250bfe)) (q (w 0x24ca454c9bb0fff 0x247431f492d8682 0x12b451dc5371372 0x22a43ff850309be) (w 0x1cf40d7879d037e 0x1b340f482c9058e 0x21da366c68f0022 0x1ffc51d873d8d1e)))) (q (q (q (w 0xaec2e981e912ea 0x140c0d780110d9a 0x7a44ba87ff1376 0x1b3415d85d3035e) (w 0x2b4a281c0110d1e 0x140c41081d5155e 0xaec0ce85d30d1e 0x20ba281c6cd0022)) (q (w 0x17fa2e9c1dd04f2 0x17ec30289710d46 0x1bec2ab46a38d1e 0x1bee347873d0c96) (w 0x1a8c37d88770cdd 0xb2c2e9822f042a 0x1a3c36681e90a06 0x288c30046a38022))) (q (q (w 0x174c34786a30cd2 0x440f485030596 0xf3c36145038d9a 0xd1c22a882a8ba7) (w 0xf0c1fd86c70e72 0x8cc1d783cf156a 0x204c0ef82c302ea 0x8b44ba82cb02da)) (q (w 0x440f4815302ae 0x174c0e242338a06 0x11561e783fa8587 0x1ed4207846b1326) (w 0xb2416181bf02be 0x140c00881e913c6 0xf3c36442c38466 0x73c1a684368d47))))))) (q (q (q (q (q (q (w 0x3143108459097a 0xa3454e86a3100e 0x278c00882330586 0x51a008c1e90a06) (w 0x118c2ab41cf83b6 0x6e0fc801a83d3 0x44c2c741f98022 0x1e642c742338ada)) (q (w 0x190c2ff854f0ada 0xd3656c85508587 0x14cc4df891d0c75 0x140c2558a3a8a07) (w 0x188625586688a07 0x12ac33746cd8cca 0x2b4c28186cc8df7 0x6bc39ecae50272))) (q (q (w 0x2c544ba85028f33 0x1e8413b8b110d9a 0x1e660d78799058e 0x1b343cec1b914f9) (w 0x280439e813909be 0x1cf657287990596 0xfe23ccc1190a69 0xb5c1dd831b0ede)) (q (w 0x65c0d0886b086e 0xb045888b1502b6 0x8b411381f9080a 0x1e7428147ff8e7a) (w 0x140e09c8b110d9a 0x140c164827913a5 0x89c11687ff1402 0x50a00dc01b0e7a)))) (q (q (q (w 0x217c34884990b86 0x7745058adb105e 0x21e200dc1f90036 0x5b44d6450385e6) (w 0x2b943fc46cd9302 0x1b3239ec01b1562 0x23dc48e479d9546 0x18043fcc1390a4a)) (q (w 0xa5a3ffc6f70bf2 0xb1c0d387a10f12 0x17fc20d87fe834f 0x22dc31b47ff8c02) (w 0x44423e89830e1a 0x204c43b8a129027 0xa940d387ff095a 0x1ffe00d873d0dee))) (q (q (w 0x26ec331847d15f9 0x29dc2cb48138c0e 0x69c37b863f0222 0x181c2ba89bb1026) (w 0x2a6a0d3c01b0ffe 0x2b9410a860308c6 0x2b9443b81a70036 0x6c5588ae51426)) (q (w 0x38c392863e8fff 0x44409c85970a6e 0x80c33648139376 0x6c3ff86630c0e) (w 0x17e420d87f88fff 0x1c3455947f98bfe 0x21dc23e81391306 0x1dc23fcc1110ff2))))) (q (q (q (q (w 0xd5c34d87630412 0x205a34dca0b0bfa 0x1dc61ab87630ede 0x11f4326882f8a3e) (w 0xa943fc869b10ee 0x1bdc0fc8a0b034e 0x2ab20d3c01b0ffe 0x18023fcc1110272)) (q (w 0x69c454c65d160e 0x20ba0d3c01b054a 0x196c30385751026 0x7e43ff8a0b034e) (w 0xa9434341a78036 0x2ac45728a210bfe 0x247429246878036 0x248c2fc841b0382))) (q (q (w 0x21da3ffc1af0bfe 0x464086481388fa 0x704108852f013e 0x27842c7806702da) (w 0x1ffc409854f0c6e 0xb1c14382a50dee 0x9444247ff8596 0x2e4108816d02d2)) (q (w 0x180423e8ad482d3 0x1e840b487ff0cba 0x5a637b81310596 0x3fe2e7882301fd) (w 0x1dbc1f180891275 0x40c2c7811901fe 0xb24297819f00be 0x18dc4f0828b0202)))) (q (q (q (w 0x1a6c409864d0a9e 0x8bc11386f71416 0x4c40fc82a5045a 0x69c0b482a51152) (w 0x22600d868703f2 0x16fc0e0891d0a6d 0xb2c3d08287035e 0x247207fc131058e)) (q (w 0x4041648537035e 0x3fc1168ae30516 0x19a44dc863f0262 0x69c34380890cb6) (w 0x4e455085948113 0x20bc31e89bb0222 0x181431686590ae6 0x22400d873d03f2))) (q (q (w 0xf443d187708037 0x18b439e801b0262 0x6e0fc80890cb2 0x15c2044c357077d) (w 0x1c9a07fc5530226 0xd0c37589510ede 0x40e11388d08203 0xd5c59785bb1085)) (q (w 0xb043e98b2082d3 0x69e00d827d0db6 0x25744d2822d157d 0x6c13e8473034e) (w 0xb1c116819a834f 0x6c13e81a70cea 0x1e720cdc01b0fe2 0x2b4a0d3c2c10272)))))) (q (q (q (q (q (w 0x8b4491891b095e 0x2b940d382c5134a 0x6c0cd86f708e6 0x2784101891a834f) (w 0x278c163822d1246 0x6c239819b034e 0x6e427783f4834f 0x21f43e083810de6)) (q (w 0x2ca41e78ab5077e 0x2f405d813909be 0xaf44bb82a5135a 0x1bdc008847315ca) (w 0x6c0d382890336 0xb0636682ca83f3 0x8b449188831235 0xa240fc82a50582))) (q (q (w 0x6c5728473034e 0xf3c59741a78336 0xb06432882083f3 0x163a0fcc35703f1) (w 0xd0e2c885951256 0x4c43da845103f1 0x4400d82c50582 0xf8e0d3819b0dee)) (q (w 0xcfc20680c508b1 0xd0a239c0db098a 0x2bc40fc4343909e 0xf8c1168131079e) (w 0x69c0cd86f70022 0x202c0fc43e38036 0xa3c277c357079e 0x1bdc00883e30ceb)))) (q (q (q (w 0xf8e00d81a70336 0x1f8c2ac811f0a39 0x19d416346878ec2 0x1bdc008801b07c6) (w 0x254233ac1a70336 0xfec4518af902be 0x24920afc3e50992 0x6fc29e8a670226)) (q (w 0x57c277469b8d0e 0xb24239840f08d6 0xf8c33a822d13c6 0x66c37b8011034e) (w 0x19c4c640118036 0x248c29e8a67124a 0x44147828d10b2 0x19d4117822d054a))) (q (q (w 0x6c37b83e313c6 0x2aa42bf40118336 0x248c257891a82bf 0x69e25785fe8337) (w 0x12bc300422f8cbe 0x1812239c66507c7 0x14f633584ef895e 0x18044dd81310ff1)) (q (w 0xf9414784148ceb 0x1c9e1468a0e882b 0x237a24cc1db0931 0x1e0c3c7473d844a) (w 0x241c353476183ba 0x3b418f818f0da6 0x1e0c3f646a7880a 0xa0c387478383b6))))) (q (q (q (q (w 0x624387479d84ca 0x29ec134470f8f3a 0x3b4075850a8f3b 0x1f8e54185f88fa7) (w 0x23d23f6c3db0781 0x7c446445b18b62 0x1fe649a860a8fe3 0x1ffe4d784ad1645)) (q (w 0x117a405c1f30529 0x18fa04ac093012a 0x2a940338813895a 0xc5c4f7482392d6) (w 0x213e05d89e8905f 0xbc4453882d12a5 0x21f6002873090cb 0x219443e825b0425))) (q (q (w 0xd3c01282f7140a 0xe741c385d10712 0x2196004867d017a 0xbdc17888a51231) (w 0xe1c1c48a05069e 0x2433e80bd073a 0xfb431a486590ca 0xd3c446487d8b1a)) (q (w 0x243b7880f0712 0x164439e853a9107 0x163c1f68636911b 0x22a608d8548914b) (w 0x22de2c883ed0c71 0xd5c3b187071105 0x26c145893a9193 0xbac098810315de)))) (q (q (q (w 0x234433981aa91a3 0x5840b288851226 0x1cc457587d70df2 0x220c1a8876301de) (w 0x232400284dd10fa 0x220a398c67d017a 0x1104369488390fa 0x2f410788bf04be)) (q (w 0x1c04416444185da 0x84412f82150da6 0x221626c84cf0426 0x11041c482150e01) (w 0x1c1420d8885004a 0xd4418d88a5116e 0x136426787311106 0x19f405e88c910ca))) (q (q (w 0x1c061728a5c8883 0x1cc626a89a10ac1 0xbc2432c6fd1331 0xfb42d648839316) (w 0x129c4214885880e 0xf043d8876f079e 0xd5c383840b0eea 0xf2c44181688817)) (q (w 0x39c1df81f9079a 0x2214007840b009a 0x117c3e488e50412 0xd5c3838441115a) (w 0x165c1f6863e82d3 0x102e432873083f3 0x207c26a89730eba 0x39c0e4845b08c2)))))))))) (q (q (q (q (w 0x7e44f583c90ebe 0xefc1e783cb05e2 0x11042e78149063e 0x5a416d87630ede) (w 0x1cc633e83570e0e 0x82425288030e09 0xbcc200873108a2 0xbc445b88a513d6)) (q (w 0x52418f83bf0796 0xe1c33884410b9e 0x5a416d87630ede 0x5a633e83570e0e) (w 0x2432228c41d12c9 0x239a252c00b01da 0x110444285cf8176 0xa4c02947318cfa))) (q (q (w 0x4ec04d800d01ce 0x2c4b9888912ca 0x107c01a831480a7 0xa5c36682c4806b) (w 0x1ec61ce8a048d9b 0xe043b7831d077d 0xfb431d431d801e 0x133c25a481f8b26)) (q (w 0x1c7438244b589aa 0xcf44a8830b00a6 0xbc405c83f507f2 0x10e421e85b10ede) (w 0xf0c1a7804b0da6 0x133c1e7877b077e 0xc7c00781690882 0x1cc445b88a510fa)))) (q (q (w 0x85424940538cfa 0x4ec1848ae10e0a 0x20b44a8871505e2 0x2e418e83f507f2) (w 0x39c02586d30b62 0x1dec1df83c3069e 0x101422084d9099e 0x229443e831f001e)) (w 0x7e40b4881f116e 0x39e33e873100a6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1116998822741934174),(10,657604719695413264),(12,2312449737063961360003637638086690),(13,9298276011972355948638),(24,7822338328240803946633),(26,5030572434674144652301118462886022),(29,16980312272),(30,90067261218790183321042982),(31,139104932790485),(39,133605092581515),(41,16980041823),(48,122406174417886809864421391),(49,117660227911766),(58,66498631687124958158471313),(66,103916332474506),(67,534854176828936409132123234440),(68,133605428486346),(74,133605830647955),(83,117570471175457090184601610),(85,963817602948653095),(97,117659959230615),(98,1026919683100868776),(109,139104597057709),(115,14765449311),(119,102265051635847),(123,121508719665298),(126,66498041368780108440174737),(127,8928926776787827171359),(128,8412683686441143943313),(129,869295345544462493),(147,1026927378205712529),(158,117660630597718),(159,2028404386284037923462673126735878),(160,23757471843),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110310195234),(166,873791246241448070),(167,873793445264703622),(168,873797843311214726),(175,133053390217246),(179,12215189671),(180,16308953183),(186,118760209195161),(188,1121529912039489715),(190,102265051004955),(191,6789194545579405934697),(195,1522279351851835410),(200,102266125508746),(205,8929061900173704495227),(211,102262836715622),(218,4722659249833927499793),(227,12886352016),(228,14094393483),(230,2914864812663677116438),(231,7158178974346951868550),(241,138547123159105),(242,1089973376620331187),(243,1089971177462849682),(244,9297843626821280489496),(252,16912449631),(256,963870386016665623),(257,576523981135003707),(279,133053390217318),(281,85768752341017),(295,117659958689831),(298,549472143847866394),(299,549472143847800858),(300,516126),(320,8412557571358597644445),(328,1139514620849135674),(333,563014830916116539),(334,4722659249834464370713),(336,7416487436222473576506),(337,4353697344013394558998),(338,1523775),(339,391845605254864921),(343,532543),(345,4722659249834531618863),(347,4722659249833994739744),(352,101167352135857),(353,64684394240823192399364128),(360,7121280982050149761170),(361,136355885244595),(366,15052993570294320398402),(380,102265051283483),(381,13423403142),(382,14362927238),(386,8412710711340798935190),(388,1135044011537080521),(396,181424519471114),(406,1026942225639678146),(415,124806650757288),(417,1116971881015402526),(421,517961790601289747),(422,85772108431393),(424,1679514),(431,1089988771796639890),(444,4353895520541424107599),(455,76473745632148872733720770),(459,9187505488733838868674),(460,8412692696941886718105),(469,9187505488733100589209),(482,1139547057717338269),(489,139102516641946),(490,1026942224498704541),(497,102262836715632),(500,1135040161366761595),(501,3210012709596625575950),(507,76473708765682323615711426),(513,14497259677),(514,1982691),(515,80273610948638),(517,5111627780967554308788867589439553),(522,76473708765663080014413981),(523,752166015937077318),(527,16644907176),(528,15638003880),(538,1022428728394137754),(541,307042076661049923723839471650),(544,12282028127),(545,1026919682631073959),(546,563016481593065532),(552,1121515067961434281),(553,626472923923361617059356541097),(554,16980246688),(569,133053390217328),(570,1117027414004367540),(571,1135041812513849524),(572,1135043461982617780),(584,1139516821147631786),(586,38690238458686994794610744),(587,9298280542510085726375),(588,968376736571383955),(590,35666521691353802938302489),(594,1089988771125354635),(600,1783493630414962746),(602,563013732344258652),(603,76171514204269011489185972),(628,4464621008333423632416),(630,117660629778465),(631,1116994970424639603),(632,14315123789751604543522),(633,1139544311153205436),(634,15089733908562725388294),(635,11031603344631304355874),(636,3800308532600855978026),(637,3318099),(638,3318105),(639,80273610948710),(640,1139516820946133137),(641,118761684787223),(643,1089951383434608754),(644,1094492920508293259),(645,80273610948720),(646,702641815480746012),(648,623968932629455880021015388192),(649,1116972981198831736),(650,9334921798841869369497),(651,391843406298734618),(655,133605092827296),(656,8412526040113757872262),(670,1117025760978100344),(685,396364600662482975),(686,1121502422705299616),(700,837771247530205330),(701,16912490526),(716,83568722632727),(717,1135041812513841332),(719,819735405792378934),(721,837749804301860922),(723,864771402066083904),(724,391843406298734606),(726,80273610948686),(727,963869287847886934),(728,8929174493463661691014),(730,562985691509030944),(732,623997044472097261801946415304),(733,133605831188693),(735,1135006073687965820),(737,133603213631627),(738,9298262528113656627335),(740,106115422830749),(743,118209782112390),(744,133605160050823),(745,139101174341792),(748,120959836577949),(749,5839052830),(784,138546720432240),(792,963817602411651087),(824,133605160050886),(825,105562780344367),(826,869296993469333583),(827,12214329390),(828,972895730502123655),(829,38689795484596856347164689),(830,1753183),(831,1121502422705299632),(832,38690090632502035163119641),(833,508963937799643153),(834,3468280637427441385486),(835,85772108693537),(836,1026940026280878283),(837,8412683683694915035271),(838,14362288247),(839,16644751479),(840,1094477526137757862),(841,136351656632407),(842,136353804632183),(843,16644489335),(844,8965991420966902775942),(845,58337312421501896609693729),(846,4169256928722152669222),(847,118211527385238),(848,4464643552723060965414),(849,2072805),(850,28412044404924499361996814),(851,138554706976907),(852,139104596893867),(853,121508920787008),(854,1026941674339958938),(855,1121523864993988761),(856,4722659249833994616863),(857,851266649557827642),(858,38690090632502035968426009),(859,963850593868234838),(860,4722659249834732945440),(861,136902151168153),(862,1134987379708313724),(863,76169447916704787734986908),(864,1139536064882999490),(865,1139531664957218976),(866,107214867234971),(867,1802435),(868,16980418780),(869,9335029898978499510432),(870,5111766441436768884851984964092060),(871,76473708765682322407424153),(872,1121530462063755417),(873,133056746307754),(874,1094477526070386835),(875,13959954589),(876,136353804115998),(877,16980418748),(878,119309226680439),(879,1139547611231617208),(880,12617998475),(881,869297544769192109),(882,133606032556210),(883,1139516821147631770),(884,7932924192900087103622),(885,14430003350),(886,626472924476817994559859818664),(887,1139547611231748312),(888,136352327802993),(889,9335169527061367455956),(890,66801121396443998319747208),(891,12483018798),(892,778286),(893,1135043453794582643),(894,1134992872366907451),(895,1139547061408858272),(896,1139544861445824706),(897,1572927),(898,16643981407),(899,16309330130),(900,216198623187427342),(901,16242098295),(902,102265051201563),(903,76472970648196653763477643),(904,16711983288),(905,10201325592),(907,4611978786491785805853),(908,1116994424628682904),(909,139104060121269),(911,134156727894231),(912,102816753819802),(913,292188609688972200265315115030),(914,2914864804417272758289),(915,1139516820207960209),(916,1067423488015138864),(917,797171222059466766),(918,4464503913093844484121),(919,1116998270905163831),(920,12282052703),(921,35667111987164711735386134),(922,38688024583653332080656413),(923,864757652734271518),(924,9335079437474352136386),(925,118211057508499),(926,4464621008332886638617),(927,3800308532600855977998),(928,1139547611231699126),(929,5571448169104933314598),(930,120960373448851),(931,139104060407989),(932,1103514963975757970),(933,139102986403949),(934,139104596992181),(935,1597594),(936,1139544860908855483),(937,9664208945),(938,9150548945242827260056),(939,16644055105),(940,9335119975917305544858),(941,963872585375948886),(942,12885680192),(943,133605092835482),(944,1094477526070378630),(945,1720525),(946,7084252354570109820987),(947,38690090871222506590363704),(948,118211594215559),(949,9335169500120043937965),(950,9039931536143424225474),(951,1026940026482163906),(952,1094500068206641346),(953,1121521666105114818),(954,14094540954),(955,76171514204269013838266580),(956,125359158264002),(957,14765482123),(958,544997684567400496),(959,1121530462936432840),(960,1121515066820534441),(961,842273745699758214),(962,100617260548230),(963,106115020226720),(964,106115020095632),(965,74960522106096258303393944),(966,9298280542513307254996),(967,1094477526070509718),(968,14497194144),(969,1117010369090683032),(970,4169243409676329164814),(971,529881862313000388621442007054),(972,9150233644879191466009),(973,1094477526070542490),(974,56523849801464234482458638),(975,869297544030929050),(976,106115221528736),(977,14765596832),(978,9335169527061367455961),(979,1139547611231781084),(980,1121530462131003561),(981,133605160050838),(982,16980222106),(983,9187568545176070209730),(984,16711983319),(985,4538191809097368862745),(986,16980541628),(987,1121530462063894697),(988,136905573990569),(989,118211594494102),(990,6715263390866586460175),(991,819734300642762767),(992,968389930844643440),(993,553960348433203222),(994,851278746333962378),(995,3210012709596625584153),(996,1094498968359362743),(997,120960037953681),(998,563016481593081918),(999,136351925067834),(1000,136903627784342),(1001,102814740168816),(1002,4464404833902378024992),(1003,13758603409),(1004,869297544769020057),(1005,1026940025743884441),(1006,134702725243050),(1007,4722915988550946635831),(1008,3468253615829677219862),(1009,133053390217294),(1010,1139547609419415733),(1011,1099011914909311159),(1012,28412671625748202878320657),(1013,28412671639259001760432145),(1014,139102315061402),(1015,76171514204269013099806900),(1016,139102986346675),(1017,3210026236888182112281),(1018,1094477526070411403),(1019,869295894494912657),(1020,117660629655616),(1021,1094478076094898346),(1022,869291496448458889),(1023,1135009368933851207),(1024,1139547611231355057),(1025,544997684231815238),(1026,13087752348),(1027,1026919682631098536),(1028,869295894427861136),(1029,7084401006901038776476),(1030,1022381993579307078),(1031,118761685926023),(1032,516151),(1033,138546720129083),(1034,106115490054297),(1035,972895731106513090),(1036,9335174022963406774466),(1037,1121530462936424648),(1038,136903963369680),(1039,16241279071),(1040,101167352135848),(1041,1135009368933523471),(1042,1121523863249158325),(1043,15906521293),(1044,1121514518809739458),(1045,9335070427526318096539),(1047,914274159763382286),(1048,3468235600881277681689),(1049,76473745663678469782438082),(1050,15638003879),(1051,9298280542510085734567),(1052,9335174022962534170784),(1053,106115422896285),(1054,76473745663674070997852354),(1055,14765670605),(1056,1121502421899804825),(1057,9298276039463033012434),(1058,1139544311153000629),(1059,544999334170386520),(1060,97318323150992),(1061,9335151509363786055874),(1062,115462278439051),(1063,8966144558747664728211),(1064,1121530462130938039),(1065,4612217506412920291390),(1066,74960522106096258035064984),(1067,4722659247085215547417),(1068,98967590600782),(1069,1139540462862344379),(1070,3210012722241076453390),(1071,1094477526137757831),(1072,3210012709046534217745),(1073,1139516821147566234),(1075,76171514204269013838307544),(1076,544759208448090440205664985228),(1077,106115422855322),(1078,116009685147786),(1079,770149624362426382),(1080,1067423488015138896),(1081,1089992070465749194),(1082,38690238463189493366661149),(1083,563014832191422523),(1084,118761685827607),(1085,1139540462862344349),(1086,1876063),(1087,1089975025887764626),(1088,8929066404872709161106),(1090,80273610948703),(1091,1026940026146586778),(1093,698105774689484831),(1094,5608355169699897802782),(1095,9335115471767922434203),(1096,139102986395821),(1097,16242098381),(1098,1139547609687875765),(1099,139103389196475),(1100,8929070911221921120426),(1101,76473598085222827482857652),(1102,139104462938299),(1103,3837386685927263756335),(1104,1135041812513849533),(1105,139102986281117),(1106,835679),(1107,76171514204266814009671880),(1108,684590028676145183),(1109,1116992773347090489),(1110,133605830877331),(1111,139104597278893),(1112,837769594638655542),(1113,1094478076094898330),(1114,1121529911972421813),(1115,917599),(1116,38689795484596856615723040),(1117,1121530463271854264),(1118,102816485294234),(1119,68915671629080378624761991),(1120,9335173998771600531624),(1121,1094477526137757864),(1122,133605831155925),(1123,1139540462862295197),(1125,14765605011),(1126,1094478076094881962),(1127,106114214731921),(1129,73450582312183234219262006),(1130,103366643761299),(1131,9335079437474217869466),(1132,752135225852944398),(1133,1103514961828012178),(1134,7969961822627082592394),(1135,508942495779250208),(1136,873796744135131270),(1137,8966135548799832473746),(1138,118211594076294),(1140,133605831139506),(1141,8966135551548611543186),(1142,4612194960923368349713),(1143,427872754617073686),(1144,73147133372170714242826386),(1145,138554371711148),(1146,8929061901821495361670),(1147,837748699420827695),(1148,15369437304),(1149,105557411618831),(1150,4353900032386247614511),(1151,128107534688406),(1152,2914864813214439620625),(1153,75264635255000071962632344),(1154,134706416558269),(1155,124258572648602),(1156,138554371571901),(1157,100060793004071),(1159,1089992620221554834),(1160,79170139185167),(1161,9664061455),(1162,507950),(1163,864753256096997423),(1165,1089970077414260850),(1166,4722875446807444717585),(1167,1491007),(1168,4353679326865904680982),(1170,98967590600734),(1171,12416393279),(1172,216198623187427345),(1174,4169428079254035374094),(1175,4722875446807444709393),(1176,864790096045736000),(1177,463918595744325646),(1179,102816753819818),(1180,76473487157030168680571050),(1181,923341288442667156),(1182,1094492917018550406),(1183,864790096045735999),(1184,117659958689855),(1185,1139547611231781052),(1186,1139547611231748280),(1187,435806883542358030672054009992),(1188,869297544769216672),(1189,1121502421899878560),(1190,73148424792893906021417120),(1191,7969961829223346929810),(1192,1026937277300359313),(1193,9335115476166841483452),(1194,136905573728423),(1195,14765236363),(1196,14832697374),(1197,139100771664029),(1198,1139516821147680944),(1199,914332989407846546),(1200,1139547610761617589),(1201,9335174003719671251113),(1202,1121523865061089449),(1203,120960373448861),(1204,1139544860908757149),(1205,138550948356126),(1206,9187347846252058771629),(1207,1121502422369714342),(1209,1121523865061171383),(1210,869295344739156113),(1212,134704335896755),(1213,14295900304),(1214,75263602232830543892242582),(1215,1049457474863251650),(1216,8929061902373466046630),(1218,43526052381573457734139934),(1219,4722875449006535221265),(1220,136902151209113),(1221,1121514518809747640),(1223,1026927378407071898),(1224,8412683685894341279904),(1226,100059182391311),(1227,1026942225639727298),(1229,292760367212609550),(1230,9298276039463032750258),(1231,4612235521359776063517),(1233,1139516820879220912),(1235,75264635309051514633855159),(1236,4612231017210392829981),(1237,1094498966681591986),(1238,8929061902373466046632),(1239,138546787311687),(1240,1022435325195247754),(1241,9335169510015715664027),(1242,106113676853264),(1243,7121168354119737008158),(1244,1135043453861634153),(1245,516155),(1246,1089950282311655439),(1248,1116991675178483832),(1249,9150688575523980214422),(1250,819740354534367366),(1251,9335151504963860447420),(1252,103366643605651),(1253,80273610948671),(1254,968375087236792473),(1255,136903225057464),(1256,1121515614361501830),(1258,16980476092),(1259,623997043402050974995499638963),(1260,1094478076094898349),(1261,16241836151),(1262,963870386016215063),(1263,963872585039691799),(1264,98967590600806),(1265,1139516820879220896),(1266,6862837345655823138863),(1267,1116992771199459367),(1268,1094500068206264470),(1269,133606300901577),(1270,133605092892873),(1271,355825057190371342),(1272,3800421135787424604191),(1273,103916131229862),(1274,38689795484596856615796783),(1275,57126467852216594332057647),(1276,299617156619161784526542594073),(1277,6124994650490130194503),(1278,355810211233259542),(1279,355810761995763743),(1281,5050919219275164144885384816689298),(1282,16711983320),(1283,995414824928854044),(1284,83569729347617),(1285,138555110088899),(1286,9150688561780017922200),(1288,463901001410535438),(1290,963817602411536399),(1291,6973445756352803045424),(1292,833228057832972320),(1293,14362787959),(1294,136905573728409),(1295,7896044218846057586715),(1297,576529479699775547),(1298,8412688181794434162833),(1299,995407130697097386),(1300,9335016373882610393174),(1301,6752197464743073595422),(1302,64684652625860011387723862),(1303,4908803693395658425343438026563598),(1304,1121529912375124149),(1305,8412688191692320538769),(1306,9187505490382368030880),(1307,9335174022961594368145),(1308,4169256928722756698144),(1310,1026941674339901585),(1311,1139547611231649980),(1312,106115490029721),(1313,1089988770051088470),(1314,475423986523432632772171399199),(1315,76473708765682322407694489),(1316,4612194960923368480800),(1317,3210089283435748392991),(1318,9187505483785298264224),(1319,9187505483784626897053),(1320,9335079443522135802001),(1321,1090001416717254868),(1322,3800421136337515962385),(1323,117656401920065),(1324,136905573802137),(1325,76171513983568989845381297),(1327,9335174030659921035452),(1328,7083973097857973747734),(1329,134156727894211),(1330,9187568541327712297144),(1332,76171514204247570341306537),(1333,7986405406),(1334,15369650290),(1335,6715119293819445829646),(1336,102814740168782),(1337,5313054136635656241183),(1338,76472970675220451356410024),(1340,3209999211442194341917),(1343,138550948356208),(1344,1139547609419653304),(1346,3800385093794521276447),(1347,1139544308938367149),(1348,1121529912375025817),(1349,13087326310),(1350,16643973150),(1351,98967590600816),(1352,1121529913448792245),(1353,797180567908302879),(1354,864793391291850816),(1355,1026919682966642856),(1356,12214788211),(1357,74960263581428060059549752),(1359,23878572599384038466363409),(1361,12148154512),(1362,102258474082319),(1363,79170072092719),(1365,12214788126),(1367,9297996781647895527547),(1368,138554706968699),(1371,869297544030847121),(1372,26297051441430848226975769),(1373,1139547609419407541),(1374,1139516820879220880),(1376,6862837345655286128655),(1377,4169175850733646520334),(1378,14362271774),(1381,8929093430319905046642),(1382,8929075414271926919334),(1383,6789212565475876470904),(1384,26296424184570101287297041),(1387,1134992876326101017),(1391,56220806419595459647758358),(1394,16644980855),(1395,7986897008),(1396,76171514204242622538997910),(1398,16241320014),(1401,1139547611231355047),(1402,869298094525046962),(1404,130304007536784),(1407,9187582036731216961680),(1408,5111783784686835339746356487331996),(1409,76171514204243722117767348),(1412,83570870607896),(1413,133051108483096),(1414,9335169527058145902736),(1417,9297969755651815989363),(1419,1135024762096869462),(1420,15368921207),(1421,14362271856),(1422,117658214129692),(1427,73450361054839343177687196),(1428,1089973374069727248),(1429,837753101829955608),(1430,1089973374606598168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575691,get4 s2575691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec0aa822d0d99 0x13542054035806a 0x4e41c18034863b 0xc74025875d078e) (w 0x12d421c86d3031a 0x1dbc1e883c907fa 0xf2c00783cd05e2 0x1a9c47a80b910fa)) (q (w 0x110418f80e70016 0x5a440f870508c6 0x19f4398805303f2 0xfb40be8106806b) (w 0x254434389130686 0x3c26e84cf006a 0x1be41e883cb10fa 0x1a9c47a80b9013e))) (q (q (w 0x14c39880e70016 0xd633e844102d2 0x1ea083c2311405 0x11c024818d0386) (w 0x11c39486d2808f 0x41c3ae813b036e 0x106420e831307fa 0x2e401a88670612)) (q (w 0xbc437c86a711ea 0xf341e583d10ede 0x21f445b805301ce 0x5a422084cf063e) (w 0x1cc4005800f0cfa 0xb6416a8384806b 0xbac1958872808f 0x14e18382fa8093)))) (q (q (q (w 0x221203dc3590e89 0x15fa073c00f0026 0x1472083c5f907da 0xefa0b4c52b07da) (w 0xcbc3d2417d863e 0x178a0c6c39d0ede 0x70e01a857d07da 0x7e2073c00901cd)) (q (w 0x133c1fb82fb892a 0xe541c6881f09b2 0x87c43e80e70736 0x1c141fa839f0e26) (w 0xc760e1867d103a 0xbea195c7671149 0x1c4c197821f0f4a 0xe741cf876f0e0a))) (q (q (w 0x19f426c84cf071a 0x39c0e1881f10fa 0x23444242fb863a 0x203c1c383c102fa) (w 0x4dc3ae43438cfa 0x70c10f821d0e26 0x1c14231832b0707 0xfe440f84d9099e)) (q (w 0x229a1f6c2fb116e 0xd0c1a783ed0612 0xc7443e867d05f6 0x6e439f42fb8966) (w 0x1be445289130373 0x22dc1a7895102d2 0xbec0fc818d0686 0x21f433e84dd063a))))) (q (q (q (q (w 0x22da0b4c0e70386 0x166410042fb8ece 0x1d8c3b783428403 0x5a436383570e0e) (w 0x1c8c08341698cfa 0x229404f82630df2 0x228423b88ff03e2 0x262c25184a70772)) (q (w 0x13741fe83830e0a 0x70c40f83cf09b2 0xf3407382f10ede 0x85443e81690796) (w 0x133c17d88a4820f 0x7e4231810709b2 0xbee40f8169079e 0x229404f87330df1))) (q (q (w 0xbec382877711fe 0xf3c0e184d909ba 0xf3407382f10ede 0x41c43e81690796) (w 0x262c065894e820f 0xd44748843011e 0xf3c28f876f060a 0x1c1c1e583cd05e2)) (q (w 0x245201ac16906ae 0x262c10a88ef02c6 0x100445b88030e0a 0xc1404f84dd006a) (w 0x19c445282f30386 0xf3407382f10ede 0xd5c38381690796 0xe740234035820e)))) (q (q (q (w 0x1c4c37a875c8197 0xfcc10a821f043a 0xf34178830d07de 0x1c14231832b0796) (w 0x207c26c84cf0612 0x22dc1e781f90386 0xf2c1e680e705e2 0x39e01a887d02d2)) (q (w 0x27b4023870705e1 0xd41f780e706ae 0xd60b483cb079a 0x19f2073c2010409) (w 0x16e43bf4035806a 0x1dbc1ab8762820f 0xe5436483f702d3 0x7e645582b88387))) (q (q (w 0x5740ab82470e21 0xc761cf83f885f7 0xcae2328903147d 0xbc2181c3030709) (w 0x238a1a1c6510c4a 0xe0e16d82d90026 0x1b4a1f6c26b0565 0x1f7a1f9c82b0332)) (q (w 0xd426f440b806a 0x118e39785de8883 0x11de27384e10cd1 0x199a249c0b90275) (w 0x146a24ac4e109c6 0x14da25ac11d022e 0x2843f544cf80ba 0x4bc2fa85430a4a)))))) (q (q (q (q (q (w 0xd408881310256 0x18f423e863689ab 0x1514089858089b3 0x46c29c44dd8ac6) (w 0x138601a887689bf 0x184228fc11b0c11 0xff22ccc61708fa 0x122c2f145b9868a)) (q (w 0x23c2bc467d8c6e 0x138c27286128af3 0x1a9e0988a4e89cb 0x1b3632e848b0bd9) (w 0x1be612087811295 0x137a23bc4770cdd 0x122c22044df822e 0xd1409a83fc8e0b))) (q (q (w 0x161c08e852a826b 0x1d5c30947078c16 0xbdc34546f18de2 0x42601a81088d17) (w 0x19e2389cb190cb1 0x139c31c4679817a 0x139c2c847158c7a 0x45400a471d8b2a)) (q (w 0x16e609c85b88e47 0x1cbe33084e70cb9 0x1cc627383410a69 0x1562399c1c11295) (w 0x137426f853b0242 0x15d408b861889bb 0x1cfe14f88b889bf 0x148a23bc49508ed)))) (q (q (q (w 0x1c9224ac52f02c6 0xd4085475781ba 0x18623aec0dd0217 0x163a0f1c4e503c6) (w 0xdac40b44e5823a 0xd4418436786ce 0x1d9e033810a86d7 0x1a923bbc0350fd5)) (q (w 0x19cc48046a5806a 0x2840e6477f8a4e 0x1564091851c8f03 0x1e263c4878a8fbf) (w 0x1bb23f5c1731001 0x1f3c54d46ed867e 0x22cc02587fa9007 0x12d625a87de903f))) (q (q (w 0x120624084870cd5 0x12042f7847b0be1 0x43601a810c8903 0xdf2087c035021d) (w 0xd41bf437d806a 0xdee01a837a86ff 0xce219bc035066d 0xd419a4339806a)) (q (w 0xcee01a833a866b 0x1f32342c0350d09 0xd43f047cd806a 0x80e01a82028fbf) (w 0x1bda14dc0350535 0xd442946f7806a 0x20b601a8a228fc3 0x1fa2418c03514c1))))) (q (q (q (q (w 0xd416147e9806a 0x214e01a8ade8587 0x6a008c0350021 0x38c085401b806a) (w 0x219616d8a62806b 0x15f243bc7630ee5 0x2b3a100c9dd0402 0x27942ee487d83aa)) (q (w 0x2216052837c9107 0xcd2444c1631241 0x27c08648a1862e 0x22de268810c914b) (w 0x9ce2b682730bfd 0xefc45cc317066d 0x163c15385fe9193 0xdf2153c54f0ada))) (q (q (w 0x29941fa48d185ea 0x23be1ce838491cf 0x14b2480c05b0219 0x138c2df490d942a) (w 0x28434245bf951e 0x24860b087089233 0xce2491c1270ae1 0x6f435845038a06)) (q (w 0x24ae0fb82468d63 0x24d602e81190219 0x276a4a5c77907f1 0xf441fc497183fa) (w 0x260e3bc881c92ef 0x15c24c5c0dd0211 0x67448d498d87a2 0x4e44ba855d0596)))) (q (q (q (w 0x9f452d49938462 0x6bc48e85329333 0x13342ae867f0272 0x25cc20c863b0cca) (w 0x1c2c1ce89710bde 0x264c49785329343 0x10642eb89a103f6 0x17bc266897310a2)) (q (w 0xe7431d866512e2 0x254429949738e16 0x10644bf8369125e 0x195425184a711ce) (w 0xe7433284cd0c52 0xaca473c63b0e16 0x13340db88e7042a 0x9ac4b986150cca))) (q (q (w 0x254a159c4db122a 0x273c45382f1065e 0x15c2473c6290caa 0xf3c1e8866d10ea) (w 0xda4473881d0792 0x128c253846112fe 0xe7426984cd0c52 0xacc4b986150e16)) (q (w 0x19b438b857090eb 0x136c24d87b507a2 0x154c08d82150566 0x25c42f78875046e) (w 0xace4b986150b26 0x195415983cf10cd 0x1dda159c70b073a 0xd1434f8533013e))))))) (q (q (q (q (q (q (w 0x254433d85328937 0x126c414881b06d2 0x154c08d82b3103a 0x185443a8215046e) (w 0x164c31d870b12e6 0x136c26686290caa 0x2b9433289710bde 0x126e03383388567)) (q (w 0x136e001800b0181 0x13d233dc0670c75 0x6a4041801d0082 0x19c0e6810b0356) (w 0xc1c41a8210803b 0x1102020c389094e 0x8e448d44f58566 0xcb403f4777847e))) (q (q (w 0x15c087482981a6 0x21d6273844090cf 0x239e1fc85b907a9 0xab44a9c067021d) (w 0x25c606e863b0bae 0x2642ad89fb0a0d 0xa1c48d81e502de 0x3ec07e805100e6)) (q (w 0x254403a836f06ca 0x1dbc323838d07f6 0x19ac27380110bde 0x1f5c08888e70ee6) (w 0x25c41e886550c52 0x139c00880c30e32 0x164c3b786470146 0x239c3b9866b0aa6)))) (q (q (q (w 0x195431487d70222 0x37408740518cca 0x1d608886d680e7 0xcb41b7807301f5) (w 0x15c03a895100da 0x154c32380a300a2 0x19942738011123e 0x239c3b9866b0ede)) (q (w 0x44432a86290fae 0x139c27a40518b26 0x2ac202bc66b0cca 0x247c02b806d92ce) (w 0x19ac33284e70022 0x254419683650a02 0x1f5c08888e70ee6 0x14436b86550c52))) (q (q (w 0x26ec22040518222 0x14cc08c859280af 0x19b2028c55300a2 0x139c271866b146e) (w 0x1d608886290caa 0x14602880ff0b25 0x19aa04cc77907f5 0x224c3ed40c390ea)) (q (w 0x2ac427a40fd873e 0x15c427387d9082a 0x175c08a866b055a 0x7040ba85330762) (w 0x164c332805102aa 0x15a07fc1110596 0x180c3368ab109c6 0x3fc48d8acb0512))))) (q (q (q (q (w 0xacc16582c7033a 0x15c202bc6650222 0x6fc49d8533022a 0x1f6c3bb81110576) (w 0x14406786290caa 0x14cc4148a3c81ff 0x68c1458571022a 0x33c06880ff0592)) (q (w 0x164c08886290caa 0x34602880570eee 0xa3407fcab10881 0x26320f2c2b304f2) (w 0xb240df8533022a 0x139c06883f903ca 0x249c12187770cd6 0x1994028811100ae))) (q (q (w 0x1cc07c40578b26 0x14cc08a805b0ae2 0xaec0df819f0bae 0x1ddc493809f0b26) (w 0x14408880570192 0x14cc433807880e7 0x180c2b880e3022a 0xb2413c81a30516)) (q (w 0x249c3bb80cd00e6 0x27c2c980510222 0xa2407f405780ae 0x175c48d8acb055a) (w 0x45429980750382 0x164c33282b30ae2 0x15c16582c7033a 0x138c27a40738222)))) (q (q (q (w 0x180c558866d1376 0xb1c03987d9051e 0x1994028811100ae 0x15e19786d280a3) (w 0x14430a81231319 0x45c49140738a66 0x18a402886150b26 0x28f2039c65500e6)) (q (w 0x1ce03986290caa 0x1cc299811d0b25 0x164a039c0510c2a 0x185403985530236) (w 0x1f1c323405180a2 0x135c1d483950aa6 0x1443f680dd0b26 0x1322039c36500da))) (q (q (w 0x10cc1344075887a 0x154c051837a80f3 0x1b444983490fb6 0xe3415986290caa) (w 0x1fb2036c6470b26 0x21841bd80dd0692 0x4ac29985530146 0x191c03683fb025e)) (q (w 0x164c26b838d0566 0x1b603986550d12 0x2452064c73d0cc9 0xc6c1cb40cd839a) (w 0x3e618d876e81a3 0x1b6314865500da 0x154a07fc5d91561 0x18a432a83990192)))))) (q (q (q (q (q (w 0x67e03685d88193 0x442f787810c75 0x10f41cc83970aa6 0x195414784c90bae) (w 0x135c26580510c52 0x1b443980ff0b26 0x32433541a380e6 0x3263148655072e)) (q (w 0x644064843d0da5 0x68c30a88a30bae 0x1b407f819f10e6 0x1b64ab805100e6) (w 0xbc421e83f30991 0x1b041df83c3069e 0x27ba039c6550c52 0xcf41fa40c980ce))) (q (q (w 0xc8c00e82dc81ff 0xcdc22584490602 0xd841b280ff0936 0x135c0db805100ce) (w 0x194c31385b70996 0xc5c43786d2803b 0xcdc2248439055a 0x68e13a873e833f)) (q (w 0xce200dc6bb0035 0x8a410741e58682 0xa1e3b389148453 0xefa145c44d1125) (w 0x13443f442bb9142 0x91411e880685bb 0xc8e49b88988603 0xce654784eb1261)))) (q (q (q (w 0xeb4378436f83e6 0x183c30482f087e7 0x16021a1c34309d6 0x183220ac59109d6) (w 0x22ac231449b94ae 0x182c275863888c7 0x10f43d388928a03 0xe9c1a183e1073a)) (q (w 0xd0e0f183f30de2 0xfce1f2812f07f1 0x2544293805d066d 0xc5c19e86090c1e) (w 0x78c25986ab07ea 0x1ee41b743378686 0x11bc1e988af0946 0xf0c3788343066e))) (q (q (w 0xdbe0f184b30d56 0xfe408884d10211 0xd0c0f184b30d56 0x21ca2adc36f01ba) (w 0x8dc4bd86df066e 0x2bc2a285df147a 0x1bc424d855b0146 0x1aac1fa86090c1e)) (q (w 0xcde1a181e30966 0xd3c4a887250a4d 0x182430784d1077e 0x1aac1fc811107ea) (w 0x3741a181e30966 0x169a24dc33706de 0xef41c3880f011a 0xdbc19b849b009a))))) (q (q (q (q (w 0xb72026c4150686 0xa0c19c43378146 0x1bc40f18895098e 0xdbe238874c8673) (w 0x22e224dc7570785 0x134420a849b00ba 0x14c41fc8111067a 0x18941fa865112a2)) (q (w 0x1361a1804d09d6 0x128c3dc83391015 0x100c23787b5115e 0x1bc41a181e3009a) (w 0x187a026c1e3079e 0xf3c26141e3808e 0x13602685008673 0x11021a1c05b0215))) (q (q (w 0x12242204415809a 0x26ec25784408937 0x22bc1db84368a03 0x5ec42c843f0d52) (w 0x119422b87410456 0x1a720bdc6df0dde 0x135c0c085cb1216 0x172c4fb88988ab7)) (q (w 0x258426b82150ab6 0x129c31d84af0bf2 0x13442c841d12ca 0xe3c4b086390c16) (w 0x17e444b86350c3a 0x156e0bd863b095e 0x22441418a27086d 0x12bc2fc855b0316)))) (q (q (q (w 0x21622adc17b0c76 0x1b043d484a3126e 0x10fc31a861d0976 0x216422882f08b6f) (w 0x131c44a846f11b6 0x187413088d50b6e 0x98621f88970c6a 0x17e2228c11b10ad)) (q (w 0x5ec31d84af04c2 0x9fc3dc885884c3 0x12bc2fc8261097a 0x156c21f817b0c76) (w 0x250a0bdc55b084e 0x1340db8729142e 0x85420284d70c16 0x1b7c37785cb0832))) (q (q (w 0x5ee31c817b080a 0x18fa130c11b0f65 0x4c4081455b89c6 0x152c08985888207) (w 0x152a2dbc569047e 0x15a403181130036 0x1624322864b09c6 0x6e088875b1452)) (q (w 0x44c2b480e90e41 0xb1c11c854b0b12 0x189e088801b04ee 0xb24165827b0b6d) (w 0x2adc31385af0382 0x6e27681110036 0x18c13d88690fb1 0xcc432284e70022)))))))) (q (q (q (q (q (q (q (w 0x1f6c503864907f6 0x444320861f0762 0x474306897701e2 0x6c29681110b12) (w 0x15a408a858889db 0x13b600d852d09da 0x13b42a581190b11 0x27200dc01b0a5a)) (q (w 0x7cc412437386e6 0x152e11d8a9089db 0x16de13b82790b5d 0x189e24f892b094d) (w 0xb1a228c1b708a1 0x16de16581c10b6e 0x18c62e686310b11 0x28422dbc1390b6d))) (q (q (w 0x17342f2860d036e 0x1e5c31880630b6e 0x25042f281630c62 0x12ac22045b78b9a) (w 0x191e04b81e68c63 0x4d22dbc5b70c85 0x28f43608135875e 0x14b448687948ca7)) (q (w 0x6844a183228d53 0x8e45164197832e 0xc8e09986a88473 0x2adc0d7890d1421) (w 0x190c2e683230592 0x8e403189410bca 0x17342f280ab0b6e 0xc8c12780e68647)))) (q (q (q (w 0x8544a08a1b0bca 0x39c2f2424f8b6e 0x8e410a89411436 0x16dc127806304f2) (w 0x18e2e685e50156 0x85403188df0c19 0x18e00d85cd0b6e 0x2ae13f87dd0989)) (q (w 0x1f52073c3ab0951 0xee422f421d843a 0x18c322423984c6 0x93e3df810c80c7) (w 0xc8e2918a9f0abd 0xb241638173152d 0x18e403385d482e7 0xeb423b45b78b22))) (q (q (w 0x194431283cf0ef2 0x24d22e6c3fb07fa 0x1322f2c4d10146 0xcf42e646a98f42) (w 0x70e1cd81c28b9b 0x16dc088810b0b21 0xb4c13145b789a2 0xf3c13e87510782)) (q (w 0x16dc06e82f90d57 0x1342e6813108ee 0xefc4af83c08b6f 0xabc08b87348ddf) (w 0x1bc608d810c855f 0x142a38cc7ef094d 0x15ca05dc0bb017a 0xb2a394c617022e))))) (q (q (q (q (w 0x1cd6118855d14b6 0xaca1c8c3911109 0xd8c0c3474d8906 0x2ac20c3c37d06fe) (w 0x138c3324757879e 0x6a412886b88eb7 0x1520d4c4cb00ce 0x11603e807f008a)) (q (w 0x1f64dd81b70351 0xbdc43c80510f85 0x19541a7825185e2 0x1b406e843d0c52) (w 0x1d603a82f08d73 0x1d223b3c3db0bb1 0x1954363836904a2 0x164c1df88cb00da))) (q (q (w 0x10f41ed83c301ba 0x7431d406d8da6 0x1ae41af86650bae 0x1b4263828f0c2a) (w 0x141c1e185930da6 0x761ed83bf1196 0xf6c00e88a30321 0x13241478614803b)) (q (w 0xf6c2eb842500fa 0x199431d860300a2 0xaea00ec01d0b26 0xdb4201406d85ea) (w 0xf6c363807484a3 0x94426340758bfa 0x7425783db00ea 0xf6c21283c280eb)))) (q (q (q (w 0x290c3f98b2c84a3 0xef41ba876f0fb6 0x17f41ed86c709ae 0x9440af80dd05d6) (w 0xefc1b283f88577 0x94407a80f30576 0x12cc35983db097a 0x9461b484c281eb)) (q (w 0x3d41c780f30dfd 0xbac2fe83db0d8e 0xaec12887ec8577 0x12bc03a83db01ea) (w 0x64436940f5803a 0x3d4178843d0636 0xf6c36380750526 0x1d600e84af0bfa))) (q (q (w 0xf6c03a80f30f45 0x24404580d681e7 0xeac12286af06be 0x107417382e50066) (w 0x17741d689648117 0x10740458b2d04c2 0xb9c25785fd0de6 0x1acc13580750d8e)) (q (w 0x3cc3f682910966 0x57c00e84af07b6 0x1e8a079c3db0992 0x3d603a83db0256) (w 0x2ca42fa81bd0d01 0x1e8c09781110262 0x132c29e80f5165a 0x18041ed807509ae)))))) (q (q (q (q (q (w 0x17720c8c01d095e 0x25942fc815f09aa 0xf6c36387a30ee6 0x66c20e82e50bfa) (w 0x1d4451819108e2 0x64600e84af07b6 0x14f2122c2e50d15 0x135c26587b70d6a)) (q (w 0xa445298b2d0236 0xf6c259826b0d66 0x12bc079807505ce 0x131c07a8191003a) (w 0x2ca200ec19107b6 0x740af4075930e 0x132c033819e803b 0xb1c0f6817281e7))) (q (q (w 0x135c3ae879c81eb 0xebc1fb4191836e 0x10f4073419f8752 0x39e11e896108e2) (w 0x946275811d0d61 0x1102130c2ad0219 0xc3c4eb42918e9a 0x77438c842105ce)) (q (w 0x32c06042bb83a6 0x272c22043698d76 0x76c0a38369009a 0x97e12f874e86d3) (w 0xdd636383cf0c5d 0x12f628383af8956 0x12f41b4874d1515 0xda60ed814703ba)))) (q (q (q (w 0x192a25ec9850b21 0x138c2cb8557066e 0xd942514337925e 0x154a26ac59b06be) (w 0xaca283c5570956 0xaea29ec441090a 0x10941df459b94d2 0xf02345c4c90d03)) (q (w 0x135412d841d0ef2 0x25741628acf096e 0x1c4405e848f12da 0x76c0e982090012) (w 0x166a25bc1dd06d2 0x12dc10484d583ba 0xf3c3a4868a8b37 0x7740ed859b0f6a))) (q (q (w 0x12dc4cc8369017a 0x1f5c0978a34896f 0x27f431c459b87aa 0x17542a886130236) (w 0xda425b80b5013e 0xbc44e7803a8bab 0x1c440048773007e 0xc9c02b468b9126)) (q (w 0x1abe2ea859080af 0x7741b480bd1125 0x20c40db85d48d63 0x100c26e8703122a) (w 0x2435882f10ee6 0x1c6415d841d0e22 0x77404f80bd0d16 0x2d425b81d30412))))) (q (q (q (q (w 0x6dc2c045d586d2 0x24542ea86b38b22 0x1aba2eac4b70e06 0xfd419e85d50896) (w 0x10743588773020e 0x1a2c38c82bb0832 0x2f400481d303ba 0x12dc02682090e22)) (q (w 0xeac060410786d2 0x9d40da42bb872e 0x1844331856d0a5e 0xe044264369809a) (w 0x12de37081068703 0x175633481b70c31 0x1292345c9170c71 0x128c15d83290702))) (q (q (w 0x1c440078003120a 0x82408384b70ef6 0x2a02001c1dd03b6 0x6d42974107874e) (w 0x76e02686110b1e 0x774062823515d1 0x165a104c00303a6 0xaee3038575006a)) (q (w 0xca62ff84ad0cc5 0xe060b687eb1301 0x28ca252c9130e11 0x1c8440344b7940a) (w 0x204408746af82de 0x157413e87348d63 0x1ae63b984a68d6b 0x96612c82ad0b95)))) (q (q (q (w 0x25d4165819d0a41 0x2b340ce887c8b97 0x123c4ba855d0596 0x2b3a370c96f0462) (w 0xe744be46f3833a 0x2b442b446ff8022 0x14e62ac851b0a72 0x1c66098828f0ab9)) (q (w 0x25d439389e3159d 0x5b440447358272 0x7bc37947498596 0x123c2ae82cb12ea) (w 0x244c01a41ef8462 0x44409885670b0e 0x96448a85f90de7 0x95406e80fa8ebb))) (q (q (w 0xf5425686a70662 0x1dcc04d863f052e 0x77c4a283a7075a 0x2b340ce81770df2) (w 0x1574404874904d6 0x187411887110eba 0x72c00886bb0bf2 0x96437982ca8137)) (q (w 0x26a07dc5f90462 0x245400880fb1546 0x12942c3409b84b2 0x26c4b781610663) (w 0x96448a8011154e 0x269c1e687ca8137 0x25d40ce885903f6 0x26c09c855d0596))))))) (q (q (q (q (q (q (w 0x4411887110c3a 0x278c2e5855c8137 0x18e4271863f0272 0x83c01082310e22) (w 0x8604d823112de 0xe9e54784e71381 0x4e44ba89e30e4e 0x6fc33f45cb88ee)) (q (w 0x4e40f746a7851a 0x8604d85cb0042 0x8440b680fb1229 0x3ee116802104b2) (w 0x7be48a8aa70661 0xcc6010825902c2 0x17e42b387df0b0d 0xb2c1628111051e))) (q (q (w 0xcc44c0894502ee 0x8b40aa80fb013e 0xb14098829681f7 0x54c0aa816d0e92) (w 0x156c31c4331845a 0x1c5404d80fb0ab7 0x1c5404d40fb8136 0x84404f87de8de7)) (q (w 0x250c4d647278462 0x2164146867f15f2 0x8c407d8021157a 0x14844c040218de6) (w 0xc3c41a40fb800e 0x754518854b12de 0x26c010855a8a43 0x89c4f982c68043)))) (q (q (q (w 0x14e601a85388137 0xb02379c75b0cd9 0x89e4d181d3044e 0x8c433f84d515e9) (w 0x135638a80108583 0x25bc3adc0030421 0x8c424b475d8462 0x4e412c81ee892f)) (q (w 0x13543ae81610d6a 0x8e426440218042 0x8e6454858683df 0x664357833f0dc9) (w 0x7cc0b781dd0f36 0x52416c87c889ab 0x1fec4e486af828a 0x84c26a88b28dcb))) (q (q (w 0x1d8226ac1dd041e 0xfb236ac0050daa 0x18e430587fb036e 0x13412c89150862) (w 0x77410782150042 0x6941de843687db 0x1c3e484d504ba 0x5bc22c81f7081e)) (q (w 0x27640ee8213041e 0x103c109816f000e 0x774107845903ee 0x974076814284bb) (w 0xb6410984d50daa 0x9760ee83ed0f92 0xfb63cd87f50d5d 0xfb407686d50b59))))) (q (q (q (q (w 0x27d430543ed8daa 0x8402682590c72 0x217c12c8915042a 0x7ba12cc26b07da) (w 0x8d4218899d084e 0x7be3fd81dd02aa 0x92e12584311355 0x92c11589d910b1)) (q (w 0x1b9442f80b503de 0x97412c881f0ff6 0x24e20f7c02103ba 0x19c0c8424b82b2) (w 0xb9c23789c684b3 0xfb63ad820c84bb 0x10c6173834f11ad 0x1d6e17883970cf1))) (q (q (w 0x1e060b2823507d9 0x11541b6818d1299 0x135c392479787f2 0x1b9640f86e48f3b) (w 0x158c2c081150a4d 0x19dc48a44b5896a 0x1e8605a8a2a8cef 0x173a2e5c5cb0099)) (q (w 0x13ac39f45cf800a 0xaa615484f88e7f 0x97201ac9bb0069 0x11c46e425d85de) (w 0xbb6176870089f3 0x1e0a024c3330091 0x1a6c26e4701800a 0x68e27581a28d37)))) (q (q (q (w 0x1a723c1c11b1231 0x1ad4370469d853e 0xbbe17784308dc3 0x25fa218c047102d) (w 0xc6c41547a9808e 0xd9e17383668f67 0x2222156c2ad1201 0x26ec0d447b78916)) (q (w 0x114627584508353 0x22a0cbc19d032d 0x574073408b82ae 0x67e1d8819e81cf) (w 0x14420e6c2ab0399 0x2814453429f853e 0x13ae381877e8557 0x2322288c0470ef1))) (q (q (w 0xb8c12e477f8d82 0x1a8623e86a084bb 0x912170c2e105d9 0xb8c1b3424585d2) (w 0x22e16f808a85db 0x70a1b3c22b1181 0xfbc0c641c3873a 0x1f0e1cf85d0831b)) (q (w 0x24523eac3a50ba1 0x292c31f47d980ce 0x1fce0b1872c8fdf 0x98c3a883b908b5) (w 0x9fc19f47fb84fa 0x1cdc2be480b8506 0x205e09883f88e6f 0x207e00883cf08ed)))))) (q (q (q (q (q (w 0xaee08881310575 0xe9a412c4770021 0x1dae41280110ed6 0x8b40a6885f1619) (w 0x3b40758abd0ed6 0x2094363827d0d56 0x1cc42db414d903e 0x15cc07186048b6f)) (q (w 0x14c2355c2f909ce 0x1c94398c53509ce 0x4426880210d56 0x4e40a681310222) (w 0x1d24169820c829b 0xcbc365822d0986 0x172c1a3897b074e 0x1b0c1fc89e30f46))) (q (q (w 0x2094363801108aa 0x53438e422d903e 0x2452008c011045a 0xa24422414d9586) (w 0x163c2ed86a0845b 0xb4e2c485950b22 0x172e13e86db14e9 0x1aae30084e70c09)) (q (w 0x6ac4d6816107d9 0xb1448a81af1002 0x13440088231051a 0x14da361c15302b2) (w 0x4e42ab85970bca 0x138c00880210d76 0x8c435486c30bcb 0xfac28c46c38022)))) (q (q (q (w 0x13440108341136e 0x4e400886bb0222 0xfb4424895c8e93 0xe023b5c0110462) (w 0xe060aa80110462 0x1d2601087491265 0x278c400838101f5 0x23e43a486b50596)) (q (w 0x3ee0088231091e 0x1d260fd89550135 0x179435a855d0d7e 0x4411886c301f6) (w 0xfac2cb45e581e2 0x179427186628d87 0x28c08888b6903f 0x832412c58f0a9e))) (q (q (w 0x123c47c8acf0886 0x2092106c0110462 0xd9a412c0110d76 0xe04106482982aa) (w 0x20c6165882b93c6 0x8c440f88250d6a 0xfb22f2c5e50022 0x44118881f91b2)) (q (w 0x6bc4a18a2f09a2 0xa34162891515f2 0x54c0ac84d10d4e 0x209600882310bca) (w 0x209435d86c30aad 0x8c42f286a90222 0x179627184d10022 0xfb40b084d10299))))) (q (q (q (q (w 0x27520a6c0110462 0xa344ae81a18342 0x44118864b0ed6 0xc1e18388348d87) (w 0x82c0c484910b2d 0xe2427c800d029a 0x129c57f8171060e 0x1ac361839d10a2)) (q (w 0xfb4271848f11f2 0x102035c0110462 0xe743b586e30006 0x8c409c86c30a6e) (w 0x106271806b0022 0x2aec36f81771359 0x44118839d094e 0x17ec01a858880d7))) (q (q (w 0x1794020811100d6 0x219417089a680d7 0x123c47c898108ca 0x53600889a30462) (w 0xe742968ac30b11 0x5840b8891512ca 0x268c146820d029a 0x104268806b0cfe)) (q (w 0xaec09c80110bca 0x179427184d10082 0xe740fd88508083 0x1ad4118864b0d7e) (w 0x1aa441580110aba 0x179402086b50596 0x138c07880110462 0x1a9c48889148083)))) (q (q (q (w 0x2452035c0110042 0x165a0c4c1391226 0x6220fdc139099e 0x8c4418418989a2) (w 0x19c2cb420b8022 0x1aa410589150577 0x4411880210312 0x172a0c4c4e309a2)) (q (w 0x2574035816d044e 0x6241f686b503f6 0x8c401084e30082 0x2452020c4d10022) (w 0x1f642c8406b80be 0x16420c4c4d10042 0x18040c48111006a 0x1cac48a41fb8082))) (q (q (w 0x7ec1f6895d02c2 0x134400882310312 0x135424b41898082 0xfb404f80dd041e) (w 0x8c433a810d0216 0x14c402e81110022 0x6242c880210272 0x6aa0c4c04109a2)) (q (w 0x19c2c841fb89a2 0x26c0b0891503f6 0x1aa40d7820b0d7e 0x1040c486b50596) (w 0x44118802101e2 0x138c2b7404189a2 0x834081809b8aea 0xb2c354816d0416))))))))) (q (q (q (q (q (q (q (q (w 0x10400882310d6a 0x3ec1ce856881e3 0x8340b8856d12ca 0x8428d805d0022) (w 0x4c42ba8abd0ab2 0x3c409c84e30082 0xb14549891481f7 0x15642ba80fb051a)) (q (w 0x4411880210262 0x3c40b0804109a2 0x4c42b740fb89c6 0x3c602080f101f6) (w 0x26041628af91285 0x5640a9828d0d4e 0x3ee008875d0462 0x82c08882dd0ab1))) (q (q (w 0x1c6407d87350a36 0x25bc020848f0042 0x3c4108809f0eba 0x24b207dc0110462) (w 0x192c331818980be 0x19720fdc4e30a6e 0x14c42e6864514aa 0x1be448a839d03f6)) (q (w 0x4c437084d10042 0x3c402080fb0136 0x1aa410640f18022 0x26c098810301e2) (w 0x44118804101f6 0x6743a4820c8083 0x4411882cb0aba 0x26ec256849a8137)))) (q (q (q (w 0x180433486450cba 0x126c311887681e3 0x44118848f11f2 0x1d8c317877281f7) (w 0x187c43b4103895a 0x123c47c810301f6 0x25bc0bb84a112f2 0xe7411882cb02da)) (q (w 0x4435a809b0df2 0x6242fd40fb8082 0x3ea081c5250bfe 0xe7407881031376) (w 0x26c4ba86f90dee 0x10400880210d6a 0x12844bc86ee8137 0x844162808f02ee))) (q (q (w 0x54c198829712de 0x4c409c823102aa 0x3c604d83f10022 0x25e40f88b271605) (w 0x3c421088210942 0x441d681310462 0x2c02078c09b07e2 0xc2c15584210a42)) (q (w 0x4411884a712f6 0x40e24482c281f7 0x5de48983770a71 0x1bdc0bb83371369) (w 0x106401081110d76 0xddc0088231094e 0x3c404d81390262 0x1c34392858e82ef))))) (q (q (q (q (w 0x229437f419d8a5e 0x4c40888a1f03e3 0x444010805d0e4a 0x20d44f5874c83f7) (w 0x146c29687270882 0x67411884a703f6 0x4e409880f102ee 0x44020809b0222)) (q (w 0x24bc48a419d8042 0x129c20c819d136a 0x10404d80f10462 0x260a0cec0210022) (w 0x12b4402864b13d6 0x3ec0bb819d1562 0x123c47c80f1094e 0x4c409c80110462))) (q (q (w 0x1040f840f18136 0x1fa207dc09b0222 0x15fc02e80fb13be 0x1aec01080f10a4a) (w 0x26c09c81110022 0x3ec58d40f1854a 0x26ec02e84ad0882 0x180429886690b22)) (q (w 0x4e4020802101e2 0x9dc10640218136 0x106008896d0cfe 0x3c601082c10021) (w 0x259410786d513a1 0x22fc104883702e2 0xafc13c82770082 0x26c01083ed01e2)))) (q (q (q (w 0x44118848f11f2 0x21b404688868043 0x123c47c84db13a2 0xe7435d83ad02ca) (w 0xa34106817112ca 0x25740a689a30cfe 0x10600882310042 0x23d42d88093110d)) (q (w 0x5941d68041041e 0x834579817112ca 0x268c4ae828d029a 0x8c424788f90cfe) (w 0x26b2020c0110042 0x8c4400838106ce 0x684106409b8022 0x9f44aa816d08e2))) (q (q (w 0x8c4020809b07da 0x76a008c0110042 0x15e422d40218912 0x150c11286048083) (w 0xd6c0f0845e8137 0x3ee05089fc81e3 0x1652040c08111c5 0x22342ca414d8e6e)) (q (w 0x5c61b6847882db 0x5de3818011123d 0x6762ee848b0bfd 0x68651f81a50f4d) (w 0x76e2c881bd0a39 0x7c62c880670c71 0x1bf42b082750c0d 0x826236896883f7)))))) (q (q (q (q (q (w 0x82e1e1890f078d 0x7cc0cd82410529 0x177425785ee841b 0x55c0ad819a844f) (w 0xf5c439423182ba 0x1ca13cc2eb0636 0xe5c1d084050636 0x9e43b940738c52)) (q (w 0x8c4558862900e6 0xf6c4ab801c80e7 0x10f41cb401d9562 0xd9402588730da6) (w 0x9e618f83bf0786 0x10f426480850da5 0xf5c13c80858636 0x17dc1188ab10ee6))) (q (q (w 0x212039c073095e 0x1b4c1eb87ad0096 0x12e18d8ab1087a 0x2162fb84af0c51) (w 0x2ac4039836f0fc9 0xc2c438838e84f3 0x132c3ab83f5067a 0x12c03982311562)) (q (w 0xa5620c8473010a 0x66414bc7570991 0x2ac413c819b087e 0x743ab86ee8333) (w 0xb9c17e800506be 0x9e40cd843f071e 0x8c4042804b1562 0xd643a18386854b)))) (q (q (q (w 0x134c15282f7029e 0x214025838f00e6 0x664369831f0462 0x2ac448a8163087e) (w 0x89c26b82790336 0x2dc31342a5845e 0xd64264814f051a 0x53e1c48385076e)) (q (w 0xcd419e875707e9 0x290c3f182f5062e 0x1cc11782a5029e 0x1b4c18f8295010a) (w 0x9e40cd843f0332 0x18520a7c2151562 0x13220ccc5f5095e 0x135c265875713ee))) (q (q (w 0x4448a81991562 0x10fc23984d7029e 0x85455882790336 0x53e14a8073094e) (w 0x1d20cdc2971561 0x132c1fa8345067a 0x1cc23984c90872 0x54c106825d05e2)) (q (w 0x2140258ab1003a 0x53c12081990462 0x127c25d819a8097 0x54c106829500e6) (w 0x12c558801d029e 0xce01980868097 0x1cc14a804b094d 0x1ce45885f28097))))) (q (q (q (q (w 0x18a035c4d700d5 0x13b203ac13d0022 0xc12043c1550842 0xc3c36f413d86ae) (w 0x155c2568542829f 0x61c1a480808333 0x12c22684d306fe 0x20626984fb101a)) (q (w 0x20428781410825 0x294269804b089a 0x2061e7807500e6 0xff4088885312d5) (w 0x135c48a830b061e 0x27c20b8210830f 0x6641e88081030e 0x1ffc194841909a6))) (q (q (w 0xf3c02589eb00ea 0xdf41b183928103 0x13f406b809f06fe 0x504456850f013a) (w 0x134c1e884130802 0xbfc173844d091e 0xca4189830f0832 0x11a44f580750ffe)) (q (w 0xf3c45d8081018e 0x23f448a40818096 0x20403984d309ae 0x27ac19480750ffe) (w 0x2061e7804b0832 0x17e204ec31f0a11 0x20435c40c79026 0x20616f82e505d2)))) (q (q (q (w 0x35e31784ad0bed 0x1de20a0c2430331 0xf3c256865b01ae 0x45425b8536830f) (w 0x19c403a419b8222 0xa72106c2f30ffe 0x4d430c819903f6 0x66c3ce85370b72)) (q (w 0x35c265896b01c6 0xf442ba80c705ce 0xf3c0c383ad095a 0x2454090829e8337) (w 0x4411b86190332 0xf442ba819b00e6 0x12b41e784d70996 0x61e0c38081042a))) (q (q (w 0x4f20a0c1410be9 0x16a40868075013e 0x1cc11b89de827b 0x2b0448a419b93d2) (w 0x17d2117c4d70b72 0x181c26b822f0e2e 0x27c0cd422f92d6 0x42c086813d01ba)) (q (w 0x8bc4b5804b09ae 0xf442b08081042a 0x35c3bc83cd0ee6 0x4f61e781870bfa) (w 0x1494091811f0281 0x20409e8111096e 0xf2c3bc87730ac2 0x61c2fe83d1079a))))))) (q (q (q (q (q (q (w 0x2aba040c3cf01ae 0x47e0ae815702b6 0xd2426983790651 0x31c1c687730ec6) (w 0x14da09ec0d7023e 0x2220a0c525095a 0x12c09e807501a2 0x34608f80d70102)) (q (w 0x2384046814908bd 0x203c18f83870782 0xcd209ec08906ae 0xc5c068808101fe) (w 0x1ffc03a40ff818e 0x20406b80d1027a 0x15d207fc0ff0096 0x7920c3c561095a))) (q (q (w 0x29fc0a080c700d6 0xfd41df835312a2 0x20406b80d1023e 0x34410680ff0096) (w 0x1dcc3dc406b8096 0x10f423288650d92 0x204025806b0f4e 0x13b40a7808681a3)) (q (w 0x1b2406886ed03e6 0x20403581a1147e 0x3e409e404b8096 0x1ae311864d0112) (w 0x51c34b83970ba1 0x1dd418f808f1362 0x95406e875f13d2 0x118422b845b0396)))) (q (q (q (w 0xd5c03583c90972 0x133425686230c9a 0x14ec112859480d7 0x21e10a89cd0103) (w 0x1372068c85f0ec1 0x263a06bc27d050a 0x4d43bc40f981d2 0x16340a7ca3d01ff)) (q (w 0x443c5419b8b0a 0x293c1a2859a841b 0x26609a8098845f 0x1db2118c40312a1) (w 0x9761f283f30f46 0x1f5c4c8876f0461 0x444cf85808463 0x122c24f857d08c2))) (q (q (w 0x27ac2ac858f151a 0x1de41e885970736 0xf242c2858d079e 0x287213ccac509a6) (w 0x1c8c2864295846e 0x2400780130b0a 0x1f6c01986c0852f 0xf940aa8157047e)) (q (w 0x14aa019c3e107ba 0x227a11fc52f1266 0x7d4069429d8836 0x2bc35840d981b2) (w 0x704018804483eb 0x11623287b88063 0xa7e2b281170c11 0xa962ef811d0a45))))) (q (q (q (q (w 0x712155c0450dd9 0xf3c44841c58272 0x8e611c860a857f 0x2522160c0051279) (w 0x7cc37642c38476 0x28fc36f8045140a 0xb761f384f283e7 0x23320d0c1a103e5)) (q (w 0x1fac4b141f384ee 0x11943fd81f3018a 0x153c07f852e85cb 0x193431181210246) (w 0x15b41e786630346 0x15f207fc65d07a2 0x45c2b54123854a 0x4044ac860f054b))) (q (q (w 0x44409a83fd07f2 0x40626e839f096a 0xa9630782a50b19 0x4426e80b90201) (w 0x169c08b850c8203 0xba609a894a85cf 0x7ea17ec47b0fc1 0x15ca17fc26b04ca)) (q (w 0xe741fe42fd85fa 0x10602084a2860f 0x1aa181c3030861 0x198c09e83d104e6) (w 0xe743e8804108ca 0xacc246806306ae 0x7f434b824d090e 0x8c2020c48b0c46)))) (q (q (q (w 0x1bcc220406b825e 0x4440885ee8463 0xc3e27a82738e06 0x1ddc16387f71595) (w 0x197a099c133156e 0x17bc13986650372 0x14cc02d85330022 0x4ce2c985d70266)) (q (w 0x442f782730d49 0x1f2c3b941b98aa6 0x6e42c9431387f2 0x164a099c0510266) (w 0x4ce2eb81330cf6 0x5d20dcc05b0d49 0xd42b843318762 0x130c1b28680866b))) (q (q (w 0x1e5c3d183f707f2 0xcde558804b0eae 0x12433287730185 0x11541fc84c3031a) (w 0x18a432a83cf0f2e 0xcdc11882730566 0x9cc32a86290266 0xcd42c940c38566)) (q (w 0x30c09c8131137a 0x4cc30185d700a2 0x30c026830e8187 0x9cc40f804a8267) (w 0x237c33242318bae 0x30c30a80510bae 0x19c0db823084e7 0x8542eb863b0cca)))))) (q (q (q (q (q (w 0x86c2f782250cd6 0x30c30a855304e6 0x15c2118c5930266 0x1441e881a38346) (w 0x175c06186150cca 0x4ac0d142738cda 0x144336827307f2 0x1954314823101fa)) (q (w 0x175c06186150cca 0xcf4079863a80a3 0x1441e783f50b26 0x18542eb8665036e) (w 0x8c409980fd0186 0x10ea028c6550c52 0x8dc10740c3864a 0xfdc0f4884681e7))) (q (q (w 0x15342a381688267 0x1534099805082d3 0xe340b485550a8e 0xe742a783950736) (w 0xd3c3bf41338aa2 0x1504008870282d3 0x1d7c02841a39022 0x8c64f6877883d3)) (q (w 0x1372139c3e507f1 0xace099811112ee 0x2c24028804d0a01 0x1eaa187c54300a2) (w 0x152448a89fd013e 0x68c159853b064b 0xc3e18782b38266 0x1340d182910a9d)))) (q (q (q (w 0x137419242918a0e 0xf4409981a30a76 0x5a2148c3cf0522 0x15243ec85470a9a) (w 0x151c2a68951068a 0xfd419e853b0346 0x1d2a0b4c1330522 0x4ec19e8987050a)) (q (w 0x5a41fa83f90a32 0xc3c1488545009a 0x105209dc1330aa2 0x4f428341698346) (w 0xacc585430f8a8e 0xa4409d830f02d2 0x1743ca413b8266 0x153c2a4853f02c6))) (q (q (w 0x4ec00885410346 0x16e44a541698aa2 0x4cc2a3854d0272 0x5a429d41338276) (w 0x226a099c1330a32 0x216c3a8832b112a 0x1fa20b4c3cf0022 0x2fa0d1c05d0a06)) (q (w 0x36c155429181de 0x142159ca3108ca 0x23a4028430f8e82 0x440c5824a864b) (w 0xb240cb878a8657 0x56413e8011058e 0x28fc57c8854832f 0x54c13e801110b6))))) (q (q (q (q (w 0xcac0cb8139079e 0x65c09b85d2832f 0x1d0421582e4832f 0x9f436d80111286) (w 0x10b443942e5832e 0x22643a8846f10b6 0x225413e82e50022 0x109c3ee42e5879e)) (q (w 0x443a8885b1136 0xcd600887888657 0x146429a84950e59 0x163a19bc26100b6) (w 0x14ec2be85950fe6 0x93c0088337068b 0x19dc48f8201068a 0x9f403183350222))) (q (q (w 0x24da127c01105ca 0xb1c3c5871b084e 0x9f4008824f0272 0x2942f6424f85ca) (w 0x9f440a42e58aa2 0x65e0cb824f0a2a 0x14c2127ca050a21 0x17b219ac53709c6)) (q (w 0x13400885f309c6 0x18bc2718624866f 0x8040508132868b 0x17b427385f086b7) (w 0x155a1b1c04d0022 0x138c32e436789c6 0xf3c1e0436d8cc6 0xa9e3db82a686df)))) (q (q (q (w 0x1421bcc93300c5 0xf3c363437d88be 0xb9405283668703 0x29619b804d0022) (w 0x3741e783810d59 0xb1c0e282c485cb 0x71602683a703ee 0x7de19a805b0af5)) (q (w 0xe0c51f88190565 0xe740f143678022 0x2944189439380c6 0xe9a1d0c1391072) (w 0xf760ae815702b6 0x1341468289074d 0x55c0ad85be8513 0x133424e43e182ba))) (q (q (w 0x7440b1839309a2 0xb4422f80510c46 0x4c16c82db0bee 0xb4602680110bc2) (w 0x65a1c9c39d0861 0x134168834511de 0xb462a382d505b2 0x152c51883ad0841)) (q (w 0x1e3216ac04d02aa 0xbb428882310616 0xbb61ce83f907fa 0x130c41c83ef0555) (w 0xb54204842301b6 0x134008874108ca 0x103419c83e081b7 0x1a243d742d5881e)))))))) (q (q (q (q (q (q (q (w 0x11541d083f912f6 0xb5402680db079e 0x156c1c688d081b7 0x156a185c4cd07f2) (w 0x293419a833d14aa 0x1de41e683ad0b72 0xbb403180a50616 0x4416a80db06da)) (q (w 0xab2052c2d1009a 0x4cc28c853b0402 0x13409c81110022 0x1a942bd40db814a) (w 0x5a20fbc4d103ee 0x2940268197073a 0x4447b888282d3 0x2341b742ad809a))) (q (q (w 0x443e8894f05a3 0x13409c80db03ee 0xb561ce80a50222 0xbc41e182910d3d) (w 0x2074264843d084a 0xfc16a83cf06b2 0x4c4008839d0196 0x36c0fb81690db6)) (q (w 0x13405281110272 0xa441e78a5e8523 0x7dc0b486db06ce 0x29409c811101b6) (w 0x12fc4814291809a 0xb56026801107e2 0x1e9c02881d1054d 0x18c08882ad03ee)))) (q (q (q (w 0x74602680110402 0x108c212874110e5 0x5a4098801103a2 0x7dc16a82bd020e) (w 0x444026813901b6 0x1ecc1a84107814a 0xacc1a3840503a3 0x41c40e839d139e)) (q (w 0xa3415e871105aa 0x4e406d81f70522 0x36e0528111009a 0x1efc0b480350bb9) (w 0x36c19b855f0afa 0x4c409c81110022 0xb12052c0a5009a 0x139c2a840db83da))) (q (q (w 0x18b42738624820f 0x5640e287b482d3 0x71605284770512 0x58c39889290e39) (w 0xb1439781af037e 0x9241b18289074e 0x13400880a5038a 0x11da0dfc0a508ee)) (q (w 0x41c2aa41c5814a 0x6e60dc871c820f 0x4fc39880590355 0x18ac32b81af0382) (w 0x81410a821f0596 0x5ac02684d1099a 0x60c0c2836302c6 0x133426582a304ae))))) (q (q (q (q (w 0x9ac1b1872f02c6 0x1e2c13e86ab05ca 0x55c0aa804d0022 0x1660e280a5037e) (w 0xd8c02c80a10e39 0x6e43984059814a 0xd8c02c81110272 0x41c052804d09a2)) (q (w 0xe7c1bc4059814a 0x4dc008803307f2 0x1c542db873100be 0xf7423b8653009a) (w 0xce397816900b2 0xa241648af913a9 0x194c02681370066 0x5a402c83dd08ee))) (q (q (w 0x7c07b80d48067 0x1dc1868037000a 0x5d41fc83fd0dea 0xec409b89891082) (w 0x13402c80330486 0x1c441cb8452803f 0xde1cb87e48067 0x7e268801f1229)) (q (w 0x1102026c1890c7d 0x4c407c4059803e 0x1de160805080bf 0x11fc39483b105d1) (w 0x444126810100ea 0x12d415286090b02 0x1b7417440a589ba 0x12d41528111014a)))) (q (q (q (w 0xba2052c60909ba 0x29422040d5873e 0x194c30c84ad0e06 0x137425a82a50c12) (w 0x78c06a40a5803e 0xa7c17440d586ee 0x44415284b509ba 0x3dc2c282e881ef)) (q (w 0x137425a82a50222 0x41e4a8809881ef 0x12d415281110b0a 0x4fe26e80f70752) (w 0xea409f829f020d 0x12d4152811101ee 0x47430840f789ba 0x2942fa41078a5e))) (q (q (w 0x147408d8518814b 0x49408e853a827f 0x7c2804125827e 0x1614033861c827f) (w 0x65c21e803682d3 0xde11d815d12c2 0x102a0b5c01f0c61 0xd5c0284183803e)) (q (w 0x6e60ea8050830b 0x1420dfc1d900a1 0x116c02841c588b2 0x76622e805083ab) (w 0x1420f1c44d08e9 0x113c02841ed8d32 0x87e00f82b883ef 0x1420f3c44d03cd)))))) (q (q (q (q (q (w 0x11ac028423b88ca 0x95e1a980508493 0x14213ec44d06bd 0x7c223428986ba) (w 0xa4600f84b8851b 0x1420eec1dd00a1 0x784028429f88ce 0x77e0ef805083c3)) (q (w 0x112a151c01f0569 0x113420242a5803e 0xab63e48050854f 0x142159c84300a1) (w 0x1e3c02842b58fea 0xaf62dd80508573 0x142160c67100a1 0x113443942c9907a))) (q (q (w 0xb96226889c85ab 0x142176c44d0611 0x11341fb43099186 0xcd622687a48617) (w 0x142101c01f0405 0x23ac0284337918a 0xd1622688f08673 0x24121a9c8d300a1)) (q (w 0x7c48e4357889a 0xd7e4ce805086bb 0x1421b1c5d100a1 0x217c02843678e3e) (w 0xde63f3805086db 0x1421d0c69100a1 0x282c02843a79286 0xf7622685c48753)))) (q (q (q (w 0x1421f0c8b500a1 0x20cc028404f809e 0xfbe4f6805087cf 0x1b4a1f8c9e900a1) (w 0x113436743f7889a 0x100e51f80508803 0x20b2202c6df00a1 0x7c0da440b803e)) (q (w 0xade00f82b6836b 0x1c2a206c44d1131 0x7c4014413889a 0x105e2268ae4882b) (w 0x2bb2210c44d1385 0x7c4974423889a 0x10c62268ab0884f 0xfa221dc77100a1))) (q (q (w 0x1d8402843e9889a 0x12622680488883 0x6320afc44d02bd 0x213c028418d889a) (w 0x25604a8050888f 0x7e2225c44d0901 0x22402841f9803e 0x113e54380508113)) (q (w 0x142229c44d10fd 0x5e402843838706 0x115e3cd805082f3 0x1d5a157c01f055d) (w 0x7c24d4459889a 0x112600f844888b7 0x14f2045c44d0115 0x14222ec44d003e))))) (q (q (q (q (w 0x1abc02841ef83de 0x119626a805088bf 0x12f2233c6e500a1 0x113402b4469803e) (w 0x11ae226888080af 0x1420cfc44d033d 0x1134283446d8faa 0x11ce36a805088df)) (q (w 0x82a125c44d0495 0x9e4028420b889a 0x11d62268a4684f3 0x142155c2ab00a1) (w 0x8b4028413d827a 0x8261048050845b 0x142113c44d044d 0x113400e4045808a))) (q (q (w 0x27604e8050803b 0x142078c0f100a1 0x113404240d181a2 0xb7616e8050810b) (w 0x1c120f9c1f300a1 0x1f0c028401f803e 0x3f622680fc88ef 0x1420d0c1a100a1)) (q (w 0x1eac02844798b86 0x1206226864688f7 0xcaa118c23100a1 0x2a24028432b889a) (w 0x1136241805880a3 0x162247c4610521 0x1f342f94495923e 0x126e48f87cc892f)))) (q (q (q (w 0xe6c1ca830b092d 0x17c448f85e10bd2 0xf5c16a4497873a 0xb52175c2eb0636) (w 0x80216ac3bf06ca 0x125c2f085e901fa 0x374084857c81fb 0x4841bd83490782)) (q (w 0x121411381970bbe 0x1642a083cf00c6 0x17a419a80490fb6 0x247c2af838d0bc2) (w 0x125c1e78063090a 0xbac3b940fd81fa 0x125c2f085e901fa 0x4860b585f281fb))) (q (q (w 0x125c031848501fa 0x117403140fd923e 0x126c2f8816b873a 0x231a1bdc4ab123e) (w 0x247c0b5801d0092 0x17842f4839d0ee6 0xdec2f980fd07ca 0x9f404b82668093)) (q (w 0x70c4b3842d07a6 0xcd414280e90bb2 0x12520b5c3e5003a 0x17cc024816b0896) (w 0x1262f080fd06f6 0xc9c17883950279 0x194a07ec08907de 0x15f20b5c5e10bd2))))))) (q (q (q (q (w 0x5ac2a0855f0226 0xa3c12e84c684fb 0x15f408d85df0fae 0x17a40b5854104fa) (w 0x5ae1e781110bc2 0xb1c3ed80cf1275 0x464147854107f2 0x17842f4857d0246)) (q (w 0x5ac29183cf0222 0x157c08a857c819f 0x33e0b58523019e 0x4542a08a3d0a45) (w 0x17842f4857d0226 0xcb417441238abe 0x148c08885e10bd2 0x2640898541022a))) (q (q (w 0x45429185e90246 0x157c2be81130a82 0x49a04cc1110bc2 0x48e04c85e10bd2) (w 0x25da0b5c07300b1 0x17aa12ec0990222 0x9741cf8063125a 0x148c2be85ed0f7e)) (q (w 0xfea091c5e30246 0x46c2be425d8222 0x9f609185410bbe 0x44411786950929) (w 0x2642f485e100d6 0xba402f807285d3 0x33c2f085e904fa 0x4642be40738132)))) (q (q (w 0x1cc09185410a46 0x2660978a2480e7 0x25441b2832d12cd 0x33e2f485e10132) (w 0x17742f684e10be5 0x177c23182a28247 0x48c16e826b051e 0x247c0398951019e)) (q (w 0x4bc1178695024e 0x178404c804900d6 0x26609786d70bd2 0x1cc2be891f07d5) (w 0xc6c04440cf80c6 0x17842f480cf0ede 0x48e1e885410092 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(1,1121499123834839191),(3,1026919682631073927),(6,1026919682631073931),(8,1581239),(10,657604719695413264),(12,2312449737063961360003637638086690),(13,14362001441),(14,102265118482547),(15,67077122015287),(16,7084198308077589987375),(24,35228761134636006231303454306778448017),(25,76473745537560085748187305),(26,265729972281516046),(27,9335174004269829808309),(29,16980312272),(30,90067261218790183321042982),(31,139104932790485),(32,7986438199),(34,1139547609419292786),(35,14497276099),(36,119309226369078),(37,16711630971),(38,76166901937215306555842577),(39,118208976740466),(40,1121515066619011186),(41,15637995654),(43,114912723812467),(44,8188248126),(47,1026927380621910173),(48,122406174417886809864421391),(49,14362787926),(53,1026938925560864913),(54,8117513204984638472271),(57,12214255649),(58,14362820694),(59,118207567519858),(60,111612981035162),(61,120960708993171),(62,304567404733485990960005644319),(64,1116976274834137118),(66,107214866964595),(67,74961333740315296645193758),(68,120960709116018),(69,9187428918740993122419),(74,124255217016946),(76,100066095407158),(77,9150422813657874776121),(78,118208037216370),(82,864793393506025505),(83,117570471175457090184601610),(85,1139540460647653546),(93,968374535333167216),(97,307042076661072441721976324130),(98,1026919683100868776),(99,138550948356174),(100,355825057190502431),(101,16711868611),(102,355818457570467862),(103,963870379439497230),(104,842274297670189170),(106,8412688193339306221713),(107,1139514622124163105),(108,7969808679346279465096),(109,869298094323687600),(115,76473745614115781385560217),(119,102265051635847),(120,1017931725836279922),(121,1121496924475826326),(122,8412584595705744941216),(123,12886179873),(124,1026927380219035805),(125,2914833287466285522969),(126,8412706207741104373874),(127,121502880505903),(128,118209782186017),(129,64684394240823193540157472),(131,864770300137709599),(132,279240771163602966),(133,279240771163602958),(134,279240771163570190),(135,279240221072211982),(143,138553834553467),(144,9297978733160699510838),(145,8006706669443990601742),(146,83572547919905),(147,1026927378205712529),(153,14429650968),(154,13490135185),(157,118210386133016),(158,990910679707304050),(159,7919788091),(160,1135009370343432208),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110310195234),(166,1116998272918429726),(167,125357345939601),(168,873797843311214726),(175,102262836715550),(179,12215189671),(180,13086613519),(181,9297996782743782408246),(182,9150269643440580198430),(184,1135043461982658740),(185,8412584595705812050080),(186,118760209195161),(187,63),(188,1121512317907263602),(189,9335174016364390080590),(190,14765670539),(191,6789194545579405934697),(193,67078329974839),(194,14430134386),(195,1135009371148738588),(196,4169428079254035619857),(198,76472970783322237522428019),(200,3793251339715486174726322009661454),(203,139102583791803),(204,1135009370880303128),(205,10268844062),(206,102266796171322),(207,9335079441322105577587),(208,1139547609688113266),(209,534855079685923435325660848145),(211,102262836715622),(212,304557128347483404903075020831),(218,292766964282286097),(220,100617462112370),(223,102816485367922),(225,1139531666568175810),(226,134155586650226),(227,12886352016),(228,14094393483),(230,2914833287466285522966),(231,7158178974346951868550),(232,139103389196460),(234,134154512908402),(236,1099002567986659442),(237,79169199677470),(238,102816619585650),(239,100617327632498),(240,102816350888050),(241,1117027411990839411),(242,508950193299922958),(243,819754100241612915),(244,118211057238130),(246,7158178972145177116786),(247,102816619053134),(248,7516577807),(249,869297544567799922),(250,391843406231584782),(251,134705409843314),(252,74960116115532720757932064),(253,1135009371148263485),(256,117659959230487),(257,7718363195),(260,1139531664151781490),(261,963881381267652723),(262,9150454358654194024600),(270,4464404833902378016800),(271,292768064398032928),(275,837769594504372278),(276,824258249557745814),(278,1139531664957284466),(279,9187505476085763776657),(280,8412710711340731744370),(281,85768752341017),(284,105563317452833),(285,139104933027954),(287,648566180465999886),(290,118210990121095),(292,139104664330354),(293,9334894774494520754291),(295,1121517817747398856),(296,508942496047554577),(298,549472143847866394),(299,14295916658),(300,3793251339715486237786613404139551),(302,14765654049),(303,107214934532267),(304,211686776753012750),(313,139102717739165),(316,121504021757982),(320,8412557571358597644445),(323,355818457570467866),(324,14161174642),(325,14362976371),(326,62129655578672),(328,563017031415988284),(330,136905573720217),(331,107212853870625),(333,68727396114491),(334,36574175471421786570547247),(335,136905641074802),(336,7416487436222473576506),(337,292768064666533920),(338,62129386946608),(339,1859699),(340,463901001410535466),(341,76473745596113477034147954),(342,1017928977057505394),(343,292766415130451997),(345,9298276030116244635762),(346,842273745968128114),(347,292766964349526048),(348,842273746773524594),(349,1134975281120272399),(350,124259646742642),(351,16980074669),(352,118761685827698),(353,1121502422638174368),(356,76473745596114029138952306),(360,139102315012243),(361,136353803452446),(362,990911229396074611),(366,1139527816330846322),(368,16980541645),(370,139101979762803),(371,58034195383254618657267743),(373,139102583890035),(374,1135044009322422387),(375,1139528917520498842),(380,102265051283483),(381,1121522214183026840),(382,74959156763271189135605788),(383,9297924710858509262909),(384,9187505471138766872729),(385,118761685926097),(386,8412710711340798935190),(387,136903627767968),(388,842274297670336626),(389,76473708702623131934146675),(391,1139547610090487922),(393,75264044977206861283721361),(396,181424519471114),(398,120960708771993),(401,3691784828681105426750080773521439),(402,124259243802738),(404,138550948356198),(405,1139531664957333619),(408,136902151053465),(410,9335169523761758806131),(411,124259378307186),(412,8338896697503398379634),(413,43435675926542),(415,124806650757288),(417,2287607951916737445905),(418,58337570698438026057629811),(421,517961790601289747),(422,85772108431393),(424,1679514),(425,68311208710241123220471862),(427,134705007009907),(429,819738698756382743),(430,508963937799503889),(431,9298276030114096889970),(433,118761685311602),(435,134155586953330),(436,76169410888086656026796063),(437,247715023881977881),(438,842274297670066290),(439,16980263066),(441,995394484165582994),(442,1597564),(444,1099002566443196530),(446,124258908258418),(447,531472590289027094),(448,2072771),(449,107214867447922),(455,76473745632148872733720770),(456,4464643538427195088921),(457,136903627784392),(459,9187505488733838868674),(460,8412692696941886718105),(464,842274297670320242),(467,1139547610761625714),(468,138555109695602),(469,9187505488733100589209),(471,13087236211),(482,1139547057717338269),(490,1026942224498704541),(494,9298262513267900473459),(496,1121511768487010418),(497,102262836715632),(499,76473745632148872465236082),(500,1135024763170676851),(501,3210012709596625575950),(502,1121499123901980838),(504,1026938922876452978),(505,139102717714577),(507,129755929460851),(512,76473708702613233644806259),(513,1139547609687883890),(514,1139547609419415666),(515,80273610948638),(517,8389574715),(518,6936818044912748806259),(521,14362271859),(522,1116994969954369592),(523,16643973235),(527,16644907176),(528,9150688560678224183411),(529,7986896974),(531,508963937799495697),(536,138550948356211),(538,1022428728394137754),(541,1026938925963821170),(544,842273745699651698),(545,1026919682631073959),(546,563016481593065532),(547,8412683672147090104434),(548,62129655382064),(550,67077927657534),(551,1139513522344271986),(552,4169256924873861881881),(553,851280397144834163),(554,16980246688),(555,842273747041992818),(556,121508518125683),(557,67077122220094),(558,67077927526462),(559,56524034345510701504708722),(561,1116998272919207993),(562,842273745968218226),(563,6936818045460558168178),(564,648575526247989278),(565,6899902032168378056819),(566,1121514514984001650),(567,1134990677236408344),(569,102816619323506),(570,76473708702613235859398771),(571,118207768748146),(572,102816619257970),(573,118761685434482),(576,950359589014364275),(583,1103450636370542652),(584,1139516821147631786),(585,64986847178257875573334160),(588,968376736571383955),(594,648544737774845983),(600,1783493630414962746),(602,105563586428961),(603,9187451442788121706641),(620,16643973198),(622,105563586494497),(623,9298023790048297885727),(626,56079455363089),(628,4464621008333423632416),(629,7084198286085813821478),(631,1116994970424639603),(632,14315123789751604543522),(635,11031603344631304355874),(639,80273610948710),(645,80273610948720),(649,1116972981198831736),(651,391843406298734618),(655,878307482668359705),(716,136352327721024),(719,819735405792378934),(721,837749804301860922),(723,864771402066083904),(724,391843406298734606),(726,80273610948686),(727,963869287847886934),(730,562985691509030944),(732,118760746262673),(740,106115422830749),(743,14429905043),(746,1135012667535532079),(748,120959836577949),(749,5839052830),(784,138546720432240),(809,1139536063070675089),(825,105562780344367),(828,972895730502393991),(830,12214788174),(833,508963937799643153),(834,292751570045681678),(835,85772108693537),(837,105558351159343),(838,14362288247),(839,16644751479),(841,136351656632407),(843,16644489335),(845,6641625096038930120737),(846,508942495175229478),(847,118211527385238),(848,544997684231585830),(849,2072805),(854,1026941674339958938),(857,105556404985886),(859,963850593868234838),(862,1134987379708313724),(866,107214867234971),(867,1802435),(869,9335029898978499510432),(870,12214788208),(872,1121530462063755417),(876,136353804115998),(883,1139516821147631770),(884,7932924192900087103622),(885,14430003350),(888,2398355969803246813198),(893,1135043453794582643),(896,102816619348115),(899,105562780581921),(900,216198623187427342),(902,102265051201563),(903,76472970648196653763477643),(905,16644874359),(907,4611978786491785805853),(912,102816753819802),(914,2914864804417272758289),(918,4464503913093844484121),(921,1121502421430042769),(924,9335079437474352136386),(925,118211057508499),(926,4464621008332886638617),(927,508942496047685664),(930,120960373448851),(931,139104060407989),(935,1597594),(937,9664208945),(938,9150548945242827260056),(940,9335119975917305544858),(941,616563056268892237742038507655),(945,1720525),(946,7084252354570109820987),(947,139101778436253),(948,118211594215559),(951,1026940026482163906),(953,1121521666105114818),(954,14094540954),(956,125359158264002),(957,14765482123),(958,544997684567400496),(959,626466576398653790503398137870),(960,1121499123834757255),(961,292764214429425678),(962,100617260548230),(963,106115020226720),(965,74960522106096258303393944),(968,14497194144),(969,1117010369090683032),(972,9150233644879191466009),(974,4538254844097378598929),(975,869297544030929050),(976,824242854582894622),(977,14765596832),(980,128107601912018),(982,16980222106),(984,16711983319),(985,1139534964297400475),(986,16980541628),(987,463901001544753174),(988,136905573990569),(989,118211594494102),(990,6715263390866586460175),(991,819734300642762767),(992,968389930844643440),(994,851278746333962378),(995,3210012709596625584153),(997,120960037953681),(999,136351925067834),(1001,102814740168816),(1003,13758603409),(1005,1026940025743884441),(1007,265729972281516054),(1012,2914864804417272725521),(1014,139102315061402),(1015,76166901820095325280665631),(1016,139102986346675),(1020,117660629655616),(1022,869291496448458889),(1023,1135009368933851207),(1026,13087752348),(1027,1026919682631098536),(1028,869295894427861136),(1029,1139535512979595432),(1031,118761685926023),(1032,516151),(1035,120960776151197),(1037,1121530462936424648),(1038,136903963369680),(1040,101167352135848),(1041,1135009368933523471),(1043,15906521293),(1044,139104932520117),(1047,914274159763382286),(1050,15638003879),(1053,106115422896285),(1055,14765670605),(1061,9335151509363786055874),(1068,98967590600782),(1070,3210012722241076453390),(1073,1139516821147566234),(1077,106115422855322),(1085,1139540462862344349),(1091,1026940026146586778),(1093,698105774689484831),(1095,9335115471767922434203),(1096,139102986395821),(1098,1139547609687875765),(1103,3837386685927263756335),(1105,139102986281117),(1109,1116992773347090489),(1118,102816485294234),(1119,68915671629080378624761991),(1127,106114214731921),(1135,508942495779250208),(1136,873796744135131270),(1138,118211594076294),(1142,4612194960923368349713),(1145,138554371711148),(1147,837748699420827695),(1149,105557411618831),(1151,128107534688406),(1155,124258572648602),(1156,138554371571901),(1157,100060793004071),(1160,79170139185167),(1161,9664061455),(1162,507950),(1167,1491007),(1168,752127529204310030),(1170,98967590600734),(1174,4169428079254035374094),(1176,864790096045736000),(1177,463918595744325646),(1183,864790096045735999),(1187,435806883542358030672054009992),(1191,7969961829223346929810),(1192,1026937277300359313),(1193,2914864812663609966614),(1196,14832697374),(1197,139100771664029),(1198,1139516821147680944),(1200,1139547610761617589),(1202,1121523865061089449),(1203,120960373448861),(1205,138550948356126),(1211,14496825501),(1213,14295900304),(1217,9187505487633857446082),(1221,698092029250625558),(1223,1026927378407071898),(1226,100059182391311),(1227,1026942225639727298),(1229,292760367212609550),(1236,4612231017210392829981),(1239,138546787311687),(1241,9335169510015715664027),(1242,106113676853264),(1244,1135043453861634153),(1245,516155),(1250,819740354534367366),(1255,136903225057464),(1256,1121515614361501830),(1264,98967590600806),(1267,1116992771199459367),(1271,355825057190371342),(1272,3800421135787424604191),(1276,299617156619161784526542594073),(1278,355810211233259542),(1279,355810761995763743),(1282,16711983320),(1284,83569729347617),(1286,9150688561780017922200),(1288,463901001410535438),(1292,833228057832972320),(1293,14362787959),(1299,995407130697097386),(1308,4169256928722756698144),(1310,1026941674339901585),(1312,106115490029721),(1314,475423986523432632772171399199),(1316,4612194960923368480800),(1317,3210089283435748392991),(1319,9187505483784626897053),(1324,136905573802137),(1333,7986405406),(1334,15369650290),(1335,6715119293819445829646),(1336,102814740168782),(1337,5313054136635656241183),(1340,3209999211442194341917),(1343,138550948356208),(1346,3800385093794521276447),(1350,16643973150),(1351,98967590600816),(1354,864793391291850816),(1356,12214788211),(1361,12148154512),(1362,102258474082319),(1365,12214788126),(1371,869297544030847121),(1372,26297051441430848226975769),(1378,14362271774),(1387,1134992876326101017),(1395,7986897008),(1417,9297969755651815989363),(1419,1135024762096869462),(1421,14362271856),(1422,117658214129692),(1429,837753101829955608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c091805d0af9 0x482091c5e30132 0x1122090ca99123e 0x89c14284c90872) (w 0x177c19e81bd00b2 0xfcc40b83f50a46 0x247c2f6812107ca 0x1fa2090ca990092)) (q (w 0x23b42be42278402 0x100c135825084fb 0x15f413e85f307ca 0x94604c85230242) (w 0xfe41d8839d044d 0x4c4291891f00e6 0x15f404c82510bbe 0x17742f683d10bc6))) (q (q (w 0x1c9404c852284a3 0x18c0c283c101ba 0xf4448f857d00e6 0x1a4c0b5427d8242) (w 0x178c128891f04fa 0x10f43ed416b8966 0xa3c40b878b0992 0x742128c3e50262)) (q (w 0x13243bf81f70526 0x1f6c19e832f0986 0x1e8c1fc83fb0246 0xf942f185e10bd2) (w 0x17cc04c87bf0242 0x15020e8c57d02d6 0xddc0e8812b019e 0x33e2be80990f7e)))) (q (q (q (w 0xf9409180fd07e9 0x17840b585f30242 0x3f606780630bd2 0x18c07e812b0639) (w 0x5ac2f983e5019e 0x17842f480f8819f 0x1cc0fc40cf819e 0x177c0de812b123e)) (q (w 0x148c2f680cf0262 0xe740d140fd8132 0x247c2be807301fa 0x148c2f685e30682) (w 0x4ac2f182270132 0x1cc04c8523019e 0x176204cc91f0afa 0x12c02c40cf8636))) (q (q (w 0x4862d4806281fb 0xc9404a808f07e1 0x223c3ba40958672 0x1dbc15983cd104e) (w 0xcdc1928185073a 0xd8c0e4859e8247 0x6142f08775072e 0x17a404a832503c2)) (q (w 0xd4c091836282d7 0x2542f0812381da 0xf3c15941bd8bd2 0x6f40c282bd02d6) (w 0x5ac09183c082d7 0x6142f485e1012a 0x178c4fe85c08247 0x5ae2be8073013e))))) (q (q (q (q (w 0x178c2e0899513dd 0x15f40b5838b05e6 0x5ae0c28089062e 0x5ac2f085e9132d) (w 0x6f63ef855e82d7 0x72404e85dd0afa 0xa420e8c08d0b3e 0x7440f441f98792)) (q (w 0xd8c23d809f085e 0x1cc0c2812302d6 0x5ae03989fc8247 0x1cc04c814f0645) (w 0x8044dd85e90bc2 0x17742f185c102d6 0x1d9430c416b8246 0x20442f441d183f6))) (q (q (w 0x5740ab893e844f 0x1ec4320427d82b6 0xa3e4f087130912 0xa4617d83b11409) (w 0xa3a149c3d112cd 0xa3e0ad815702ba 0x278215ec27d00b2 0x194431a82e9853a)) (q (w 0x17a41488659122a 0x47c1b383790b5e 0x102435182bd1626 0x56c0ae8157081e) (w 0x604154411f84fa 0x1964174865084fb 0x29b41b381790b5e 0x10243518b13038a)))) (q (q (q (w 0x245431a85e9081e 0x55c08f8011044e 0x89c02c815d02b6 0x47e147811f0022) (w 0x55e36283d10d8d 0x56e08f83810ca5 0xa320aec12f12ed 0x7ec2fa4179836e)) (q (w 0x1040ce41c583a2 0x1ae08f806a8083 0xe620cec11f05e1 0x47c35641d1823e) (w 0x89e08f876e83f7 0x1dca147c11f1035 0x47c3ed4291823e 0x3608f800c8553))) (q (q (w 0x212a003c11f000d 0x47c1c742bd823e 0xbc608f839685d3 0xf52164c11f0591) (w 0x47c18542fb823e 0xc8e08f83aa8617 0x221a062c11f0189 0x47c39c432d823e)) (q (w 0xcde08f8950865f 0xc1219cc11f117d 0x47c1f34305823e 0xd9e08f83f086cb) (w 0x293a1bbc11f0801 0x47c0934379823e 0xdee08f8806824f 0x1c3a1c7c11f0875)))))) (q (q (q (q (q (w 0x47c0c64395823e 0xe5e08f8446831b 0xc021ccc11f0ef1 0x47c51e4301823e) (w 0xa0608f82808757 0x194a0b9c11f02e5 0x47c4c143cd823e 0xf5608f844287a7)) (q (w 0x67a1ebc11f131d 0x47c3ad419f823e 0xfbe08f847487cf 0x3e2155c11f0555) (w 0x47c11740f9823e 0x3d608f80f4845f 0x53a189c11f0625 0x47c06a414f823e))) (q (q (w 0x8c608f823081ab 0x94202fc11f00bd 0x47c04a4251823e 0x47e08f8996812b) (w 0x564115833907d9 0x326064858282b3 0x322115c4190519 0x171c30d82cf059a)) (q (w 0xa363b182268193 0xffa166c781000d 0x3b423542cf87a2 0x994484843687e3) (w 0xfce0c7831f120e 0x15d42cb8117050d 0x10c426b80dd01d2 0x12ac31f80110c32)))) (q (q (q (w 0x9a400186fa850f 0x1af4237818f044a 0x4430c80bd0172 0x85424c82870956) (w 0xce40a244018862 0xada19cc18f0316 0x4430c82ff0baa 0x126420082110672)) (q (w 0xa1c255862f042a 0xa9c1f942ff8862 0xbfc14081650d7a 0x126420082110672) (w 0x10c4255862f042a 0x237c3104211850e 0x84425580110c32 0xd3c19b83fe8423))) (q (q (w 0x14dc1cf829307a2 0x40408d811d0aae 0x18bc21882110222 0x165c25580110c32) (w 0x40626b89150956 0x1ea108c11b01f5 0x11ac0478481060a 0x4042188269117a)) (q (w 0x89c40742818636 0x1af41de831b0c5e 0x12ac218831f01d6 0x4041f842818502) (w 0xa1e21882810e76 0x135c1a286f10c31 0xa9e23784310956 0x19c15380dd12a5))))) (q (q (q (q (w 0x18fc04f89150b2e 0x67417b82450712 0xa1c35e880f069e 0x12ac080862f09ae) (w 0x91621882810e76 0x3a42ba836b0b2d 0xa1e21884ab01ba 0x9140e8846f08d6)) (q (w 0x12ac08085f30c5e 0x91621882810e76 0xa1c2ab839f07e9 0x17cc02b83330786) (w 0xa041fb84ab0202 0x58c3314057848a 0x135c48a81010be6 0xaec31f41018956))) (q (q (w 0x24540c08101035a 0x15e02b84ab09ae 0x46c56b805f0c31 0xedc182405f8c5e) (w 0x135c55289148203 0x19c2034245895e 0xba41c4817b05ee 0x2ac261842105e2)) (q (w 0x10cc212832b00f6 0x15c26b8101122a 0x1ee18d82d7048a 0x2ae0ce834f065d) (w 0xbdc01582270629 0x244c004869f11fe 0x245400482e50156 0x15c122807b09ae)))) (q (q (q (w 0x101c03385ac8157 0x1ec39d89150156 0xb4203dc4d7048a 0x15c25785a306b2) (w 0x238403c873a8157 0x19c0b485ad14e2 0x1cec04780788203 0x2454080840701d6)) (q (w 0x2ae03d84d70156 0x40621983cf0785 0xe141fa834f066d 0x2402b83cf0386) (w 0x8c26b89151226 0xfda011c07b0156 0x3b43bd807b8eb2 0x8c18f8245031e))) (q (q (w 0x4642c0402380ae 0x2ae09285450a4e 0x4962c2851f0a8d 0x165a122c7cb044d) (w 0x6433142818236 0x6741c6833d06c2 0x1e8c1fc83fb0c7e 0x17c1e887cb0862)) (q (w 0x16f42cb81190a6e 0x186432581110c5e 0x17e56b80c90502 0x2b5c08c806b0a6d) (w 0x17e02f862f0b2e 0x4f60c2828d0279 0xb32140c35d0a49 0x5dc22d428782b2))))))) (q (q (q (q (q (q (w 0xa9e0bb8058851b 0x62c21f83bb07ed 0x1e040ac80071122 0xad64c582b4800f) (w 0x46c04e82f90211 0xad40bb86130b22 0x164408d80bb013e 0x2e42a880110c26)) (q (w 0x63c03d409d82ee 0xf8c076831f0ef6 0x2ec04e807b8c42 0x1e140c28768813b) (w 0x2e604e81dd0572 0x2e43e087bb071d 0x164205cc09d0c4a 0xe2c19782f3105e))) (q (q (w 0x2ee31c86250f76 0xc6c0ce839b0cf1 0xf8c03d8625039e 0x1c4d942b58172) (w 0xad43b383c30f8a 0xd3c03d8625039e 0x18841f180230176 0x18841e780b9013a)) (q (w 0x70c1c440078172 0x18843128025079e 0x27405c80070426 0x942e78142804b) (w 0x2e403d80070426 0x1912003c625013a 0x85415740258a2e 0x2340088613041e)))) (q (q (q (w 0x3ac30085910126 0x16203dc0e50ade 0x1ec36680eb07c6 0x23403b409382ee) (w 0x17b42c880dd004a 0x14c2012c09300f6 0x16441a68115029e 0x39401280778ade)) (q (w 0x2b9c1cb40258026 0x1ee0128b1b0d9a 0x2360bb80cd0b21 0x18e404683d100ed) (w 0xf040098367013e 0x162046c289004a 0x1dc53c409380f6 0x164430083d10ade))) (q (q (w 0xa2401283c10026 0x123a046c08d0c8a 0x77c30981d504e2 0x27633482890022) (w 0x272046c08d0bd9 0xf241e7860114fe 0xa2404680250782 0x7b421a837c811b)) (q (w 0xf1c0468013000a 0x23600580250512 0x24a04ec17708b9 0x2e60bb808d07c6) (w 0x2172049c1770125 0x2ee0bb859103e2 0x25c049836f0c41 0x29ba049c08d004a))))) (q (q (q (q (w 0xf1a04bc59103e2 0x1e6049802500f2 0xf3c1e1842d0985 0x1884012809304d2) (w 0xd42b740cd811a 0x4c47088e481cb 0x98a005c0050016 0x1542012c0250126)) (q (w 0xbac0ce808b1572 0x1dc0bb89150c8a 0x9fc0f18a8f0b22 0x188406682850506) (w 0x9431c808d0026 0x16403c835506b2 0x9605c817700f6 0x87202cc17713f1))) (q (q (w 0xcdc1a3407982ee 0xff43c889cf053e 0x4dc1d8824314b2 0x22e0bb810880f7) (w 0x6aa046c0b3070d 0x5dc0d6409382ee 0x2e60bb821e8167 0x42a066c1770219)) (q (w 0x5dc087410982ee 0x4360bb82048217 0x81a087c1770545 0x5dc3e3414382ee) (w 0x6b60bb87168357 0x2452000c0c90001 0x5dc1f541df82ee 0x7b60bb872c83c7)))) (q (q (q (w 0x6201ec1770079 0x32403040198192 0x29e06480a680c3 0xd0a064c1771471) (w 0x5dc0c1420582ee 0x7e0bb801e8307 0x68a103c17705f9 0x5dc22641a382ee)) (q (w 0x3f60bb80fc8427 0x115a0bbc9fd03bd 0x94285421d81d2 0x1f4c0278268843f) (w 0x5d45474285843e 0x1dd405f879f03a2 0x7840c287d3009e 0x1894142821f037e))) (q (q (w 0x1f4c1b3404f8022 0xdac2a8404f809e 0x13c00885ed08ee 0x164407480dd0ade) (w 0xd8c08f83c082eb 0x18940278175030a 0x45c0bb8638809f 0x184c0c282930ade)) (q (w 0x13e2c8809f009e 0x5d623d811f0279 0x102027c625009e 0x11fc1c8404183fa) (w 0xa161c086ca83c3 0x70a144c38106ed 0x32c1e941c3823e 0xa7e1c083ee8527)))))) (q (q (q (q (q (w 0xc202cc47d00b1 0x2c74153403182a6 0xd414685fe8547 0xa9a01ac0750546) (w 0xd607b8035158a 0xa9a146c417054d 0x6141e042a39532 0x18641e88816855f)) (q (w 0xad608a811d0aea 0x205a15dc62f029d 0x4742ba861907be 0x165c15d8537022a) (w 0x14da15dc62f0552 0x18bc1548597056a 0xaec317819d026a 0x8bc0c1866e826b))) (q (q (w 0x442f9805f0c5e 0x2b5c08d85370c32 0x44409a85570232 0x1044049405f8b2e) (w 0x19c0ef4135854a 0xaee34782a6856b 0x1bac023839f017d 0x52412f837c808f)) (q (w 0xa9a05fc14505b2 0x2fc2418145075e 0xe4c31640bf89fe 0x122423e807504bf) (w 0xb3627f82d905be 0x169c166829b06e9 0x80c2d183830022 0x13fc0a280bf0b46)))) (q (q (q (w 0x51625582a6817f 0x122423e825f0d6d 0x97e27f82d905be 0x1d3a14dca1b054d) (w 0xf6c402415782ae 0x19406642cd8d8e 0xb460b9840c80cb 0x43216fc96b054d)) (q (w 0xbb412742e982c6 0x161408c8528849f 0x2400980468233 0x1f2a023c01100d6) (w 0x16141cd822712b2 0xfe42dc895885d7 0x15941cc42eb85d6 0x4cc08882eb0226))) (q (q (w 0xe6c2dc42ed808e 0xbb412283f885e7 0x44417581130aca 0x11e099804705e6) (w 0x91602383d10d0d 0x8b2175c7990b29 0xe740088251031a 0x63402b8088831b)) (q (w 0x89c19382eb0306 0x9141fc83fb073a 0x4cc02386870232 0x11e00880730222) (w 0x15ba08cc39f12ed 0xb42099c575040e 0x14940c1c26b1482 0x14d429b89a9088a))))) (q (q (q (q (w 0x6360088111022a 0x26a422281830afd 0x4cc0c685950b2e 0xf3c1e483fd049e) (w 0x11c08c839f07f2 0xfe20c1c1110022 0x6361cf83fd0462 0x11c08c82970306)) (q (w 0xe7c06a41838222 0x11e08880470306 0xc9206ac057054d 0xd7a0c1c149028e) (w 0xa9a0a3c149028e 0x10415341498f9e 0x44408f83fc840f 0x2aa08fc25d0012))) (q (q (w 0x8c626e822d80d6 0x12d41cf82fb07f1 0x2402381110156 0x137208fc11f061a) (w 0x11c08f802900d6 0x11c11840298012 0x44408c811f8012 0x4641b983f88233)) (q (w 0x2dc1cf80d901a6 0xa40028111023e 0x4ec1cf815c8053 0x101c08e811b002a) (w 0x5601480470b4e 0x8b41e881110639 0x560238015001e 0x137425a800f029d)))) (q (q (q (w 0xb9c20340b7808e 0xa40238015016e 0x13740a784b4802b 0x2de00980470053) (w 0x1ac1fc839f0155 0x5400980b707a2 0x165a00ac0470222 0x45c2bf404789be)) (q (w 0x742578a950ac2 0x34e0a88146816f 0x45e00085050631 0x163a08cc0ed0729) (w 0x5aa08fc51d0312 0x10f41b2413b815e 0x15120a3c3b30646 0x71403c415183c2))) (q (q (w 0x576205861880f3 0xea20b5c36700e9 0x56c2a8422d859a 0x8c60ef81b70ea6) (w 0x91620b84ef054d 0x1df415281950185 0x106c11082230562 0x12bc04d84148187)) (q (w 0x10c422c84c708c2 0xf343418524832b 0x10c42fc826b032a 0xf8c20d84af010a) (w 0x8c41404195834e 0x43c04d8225079a 0x17e41f1841b032a 0x12bc0d38431010a)))))))) (q (q (q (q (q (q (q (w 0xa32042c245051a 0x1d52042c085152a 0x1ac09783370f46 0xaea035c3e5079a) (w 0x19bc2b983db055e 0x1c3204dc0e301ba 0x11f40c286630fda 0x26c15380dd0d1a)) (q (w 0x77a04dc0850292 0x77a0cac5f913e2 0x19400041a780fa 0x38406f84b10bf2) (w 0xd9c3f6809f0ac2 0x181c2d080dd030a 0xf0c18b81948003 0x17fc30380dd079e))) (q (q (w 0x21404d800100ea 0x18f40d386668003 0x27f4051823080cb 0x152206fc1df0352) (w 0xf5c0ef873d0256 0x1d406f86390ace 0x1d3c032836f030a 0x31a032c0e301ba)) (q (w 0x194063c669034e 0x6000809b010a 0x19604f80af02d5 0x14ba04dc51700e9) (w 0x136206fc54f079a 0x6e411440e1856a 0x6561e7813c82d7 0x415380e10211)))) (q (q (q (w 0x42455281de81c3 0x52c136873e834f 0x88c04580a900c2 0x16ac0ef88df0442) (w 0xad431e86390c66 0x8b40ca80750212 0x60428001034e 0x38400080c70c0d)) (q (w 0x2f418f85a28003 0x1861b381e90b9e 0x45a054c1770bf1 0x24cc19d83210086) (w 0x414056c0ad0087 0x1d43ff80a90106 0x168425980dd00c2 0x77a030c5f90bfe))) (q (q (w 0x52403081091046 0x18604280010966 0x1c32054c31f0a25 0x2a4153847d07a2) (w 0xd9c0f482af017a 0x21415d80dd072e 0x2a60008061095a 0x75423081f90279)) (q (w 0x61425682550396 0x2a415d8271045a 0x40428061095a 0xabc1e8807880c3) (w 0x181404280010966 0x2a606e80610bba 0xf041a487ff06fd 0xa9c03c80af07a2))))) (q (q (q (q (w 0x12cc06e80a900ea 0x177430286970002 0x2a6045807980c2 0x28423d839f0a85) (w 0x177404280a9013e 0x177403c809b00c2 0x18434b840b00c2 0x1740f140018002)) (q (w 0x4ac09785450a4e 0x37407181fb0ac6 0x6ac2a2405d8c12 0xa9c3ce852702b6) (w 0xf3c0ca807500ba 0x57430585f50c12 0x42cc85f5010a 0xf041e885628003))) (q (q (w 0xaea02ec0dd01c6 0xa2030c001002a 0x1e608882cd07ae 0x1eca042c0df0651) (w 0xa1404dc2e103ee 0x9cc451897b033a 0x50422a87a300f2 0x3dc1e881570222)) (q (w 0x95c03640a9816e 0x56c035833d0472 0x5400d811108aa 0x662036c0f707a2) (w 0x3dc054806d024e 0x1840ab8085016e 0x186000811d0236 0x62042c09b0ec5)))) (q (q (q (w 0xe34042819d06c2 0x1e413988a3067a 0x12b430c84550f46 0x182c1e882a7016e) (w 0x54347801b0222 0x18442fa85a50c12 0x60008061014a 0x6610c81bb0171)) (q (w 0x1860db8135054d 0x152203cc601154a 0x19c030409b8646 0xb243d4849e80c3) (w 0xa6a052c1850476 0x16e41cc40a98246 0x4c41eb40b987f2 0x2e609c80b8817b))) (q (q (w 0x158414f81131655 0xe6200ec01d0862 0x31e05c8313075a 0xa8a070c3db10f5) (w 0x2a6409f41058022 0x46e4858142822f 0x2a208bc011022d 0x45e10381170022)) (q (w 0x159a091c0dd00c9 0x334033882307b6 0x19c08d4127855e 0x134c09380750b52) (w 0x48c12980e301ba 0x3842ab40e3895e 0x22441f842903a2 0x2392044c18505f6)))))) (q (q (q (q (q (w 0x11ec3dd808901de 0x440328095030a 0x1d404f86eb0142 0x45c25684af015e) (w 0x77c00880e30116 0x22600a829a80cb 0x150a045c8230215 0x27fc07d88f7029e)) (q (w 0x17742fc81df02c6 0x25600885f70bfe 0x55c09d817500e9 0x81c05440a1813e) (w 0x282054c011020a 0x10a40ec40a18022 0x95c0be83bf0f8a 0x28341da87b5057a))) (q (q (w 0xf3c0fd83f90f46 0x2a4032809481c3 0x19404c81bc80cb 0x25425780a10022) (w 0x82412840658152 0x19204ac01107ca 0x72044c0110112 0x2240258065095e)) (q (w 0x25406e808a803b 0x1cc00d80af017a 0x54044804b0022 0x662045c01d00ca) (w 0x22c07081870226 0x12c03280150222 0x149200ec01d0112 0x2862ff85f90312)))) (q (q (q (w 0x2a612987b70e19 0x42a05ec1150ad9 0x22c03b80a10152 0x2bc00e814f1226) (w 0x19403980150036 0x55c0ef80890022 0xa9a032c57d003b 0x226243801d02be)) (q (w 0x77a045c3590119 0xbd40f0408d884e 0x1d40c481de8143 0x16141e6851d031a) (w 0x382054c01d0b1e 0x22404a80a9032a 0x742c885850b0e 0x26d404685868113))) (q (q (w 0x16442c7841b0112 0x6a044c01d0b2a 0x22416f401b802a 0x29ac07e801d14d6) (w 0x760088065003a 0x163a032c2030afd 0x7e00e8001003e 0x92403581db0191)) (q (w 0x9ac13787b50ab2 0x2262c28591021e 0x15fc00f896b02be 0x74000814d0b02) (w 0x9cc07b401f83fa 0x2141a3408d8222 0xf5c45187a300da 0x25ac07b83cf08aa))))) (q (q (q (q (w 0x7c08882a7016e 0x402085850b1e 0x1fe40a8401f803a 0x2ac3eb84dc8083) (w 0x21604683b10522 0x21404683b10249 0x16445248596810b 0x7c0258206811b)) (q (w 0x12e097822e803f 0xf5204ac88b00c5 0xe9404540a982de 0x4741178536816f) (w 0x4443178597008e 0x38612b83c0808f 0x7400080650b1d 0x38e0e2873e80cb))) (q (q (w 0x14ba077c0fd00c9 0xcf41a783370346 0x3fc1ce881d0606 0x104c211858f0c22) (w 0x7403280ef0906 0xf3423440ef83be 0x106c0db80890102 0x16042c38591011a)) (q (w 0x42ca858f0afe 0x3f407781df003a 0x740008a8c8113 0x61402e8108811b) (w 0x23ec308848900ea 0x17600e85f50b02 0x17fc292834100f1 0x1e60ef86010bf2)))) (q (q (q (w 0x100c03a826b0041 0x12c1e8801d014a 0xc0c40e4021811a 0x198a07ec39d030a) (w 0x1d424485b50042 0x12c339807901fa 0x234269801d07a2 0x77c077808900ba)) (q (w 0xe7415082c08043 0xcf403a8293060e 0x17fc03c80610912 0x134c300857f0bf2) (w 0x3bc044805d011a 0x294071404b83be 0x40c03a4061803a 0x39203ac08d00c2))) (q (q (w 0x12c01081df03e2 0x53c48980348097 0x74025806100ea 0x22402e808d09a6) (w 0x8601081df01de 0x8413c80fd1589 0x860778089011a 0x187412f807d054d)) (q (w 0x18242fb86250b0a 0x84004800f0026 0x1472009c1df003a 0x1b4009402183ca) (w 0x19400e80010b1e 0x4c00a86d905be 0x8201ac01d0002 0xd4010c5871226))))))) (q (q (q (q (q (q (w 0x4c00d85db03be 0x42c8801d0002 0xdc425b4001803a 0x13741d882950756) (w 0x4088801d045e 0xd600f801300e6 0x25ec4e787910339 0x2ac1bc83b1046e)) (q (w 0x4088801d096a 0xd400f801300e6 0x4e126800182ae 0x200ec0230211) (w 0x1724000401f878a 0x12e0e98000806b 0x202ec1d70001 0x9dc0004061837e))) (q (q (w 0x1b613f800080cb 0x203ac18b0001 0x3b40004079831e 0x226075800080fb) (w 0x2046c0e90001 0x9ec00040e384b6 0x3a6132800081cb 0x2075c2670001)) (q (w 0x9a400040ed84c6 0x3f60ee800081df 0x2081c2830001 0xae40004105855a) (w 0x43e3bd80008217 0x208bc2e50001 0x21ac000411b8612 0x48e4488000823b)))) (q (q (q (w 0x2092c8950001 0x218c00041278e8a 0x4c61a98000825f 0x209ac95d0001) (w 0x256c000413b92c2 0x4fe3908000827b 0x20a0c1c90001 0x4c01e41438742)) (q (w 0xf61f080008027 0x20a4c4910001 0x2adc000414b944e 0x55e220800082a3) (w 0x20aec7010001 0x7bc000415f881a 0x5f6405800082df 0x20c3c3ed0001))) (q (q (w 0x117c00040038006 0x63e23280008317 0x20ccc4670001 0x39c00041a388d6) (w 0x6460c8800081cf 0x20d3c2590001 0xafc00041a98496 0x3e607c80008357)) (q (w 0x206bc0d70001 0x34400040f181e2 0x6e60f9800081a3 0x20ddc6e70001) (w 0x20ec00041bd88f2 0x65e0cb8000837f 0x20e2c2c30001 0xdc00041c9917a))))) (q (q (q (q (w 0x72e2278000806f 0x20e8c36d0001 0x56400040cf819e 0x73e0e7800082b3) (w 0x20e9c2870001 0xce400041d5843a 0x76e239800083af 0x2027c04f0001)) (q (w 0xf2c07040018232 0x114c06d81e681c3 0x8041ce847a81b7 0x1ec3434119813e) (w 0x44407c80f7018e 0x106020861683bb 0x312043c0870b11 0x6a607781a90392))) (q (q (w 0x2a0e4c33d0549 0x6ec0cb81e70902 0x198c02685368017 0x15c58b84ab0c42) (w 0x5ca026ca99054e 0x4b602680e5025a 0x5ce09c87fd128d 0x2e41a882270415)) (q (w 0x77c005804d0866 0x4b4034817283c3 0x1340e081e1000a 0x77c03c807506f6) (w 0x28431f400b8016 0x12ac23785f30cc6 0x2a6446782a70df6 0x3bc04788e500c6)))) (q (q (q (w 0x13609781a3000a 0x14dc31f89af03c9 0x244c15384ab0c42 0x23c4728063009a) (w 0x3bc06280050902 0x2a640ef811d0346 0xcb2002c00b025e 0xd5c25087b9083a)) (q (w 0x1204120804d824e 0x57c0d180ef018a 0x160058005023a 0x198c4dc889f0c7d) (w 0x2c5c25586210be6 0x1a6153800b80ae 0x23e08081df1532 0x1512050c9951335))) (q (q (w 0x77c2ef80fb02b6 0x182c0b184eb0203 0x142c086110bbe 0x13a40ef411d83be) (w 0x279c4ff863c824f 0xea093c1b7024e 0x1204077403b867a 0x2a64034808f06de)) (q (w 0x13dc009406983be 0xc0401940138326 0x1c240ef408f80c6 0x19c04d817a81df) (w 0x6dc3d6845101de 0x7fc130409b83be 0x26c485806711be 0xa8c08e8069000a)))))) (q (q (q (q (q (w 0x604050409b83be 0x26c0ef811d036e 0x18c50c80328143 0xec499403383be) (w 0x178c4ca81a90066 0x26c2f580490142 0x77c08e87ad00d2 0x4740db827c8067)) (q (w 0x77c019857d0b1e 0xadc13580e88067 0x47401981df036e 0x1544057808e8067) (w 0x18e40f8821104c2 0x16440348075151e 0x1eb400286130bda 0x940d1803303be))) (q (q (w 0x2a1431f40338066 0x17cc2ea85970cc6 0x77c01982a30956 0x11c30c4033800a) (w 0xa8c25580850077 0x1600280690066 0x5e42a7841901cd 0x10e411584a88067)) (q (w 0x30c2f8813b08e2 0x8542f3859d0966 0x10e43c18032808f 0x77c01b813b0c22) (w 0x1bc01340338cba 0x2a8c17b802b013e 0xb140ce80bf04c2 0xbbc02e80f500f2)))) (q (q (q (w 0x65c0dd812f027e 0xae3d6806d03be 0x198401584e90c21 0x77c0aa81670066) (w 0x19c31b40338cba 0xce2c7803303be 0x198a01bc13f0269 0x27fc31f40338066)) (q (w 0x77a02ec4ab03be 0xf342a440699422 0x14ac31c860b08a2 0x8c033805b032e) (w 0x77c0b1805d00d2 0x5341e7812480b7 0x8c0cb858111be 0x16c2c8859700d2))) (q (q (w 0xa8c255803303be 0x1fbc58b4033800a 0x182a02dc4ab00ae 0x6bc01b86730202) (w 0x1b44090405d83be 0x18e41088551047a 0xc52034c1df08e2 0x142c17b802700e2)) (q (w 0xe8c01780d90072 0x7342a8809f014e 0xbbc0ce86390422 0x1a420f85a900c6) (w 0x16cc327802509e2 0x1740db81b30362 0x1eb40aa816703d6 0x77c0d780370ce6))))) (q (q (q (q (w 0x94033868a804b 0x14151805b006e 0x9601981af03be 0x942cb80370d65) (w 0x140ef8033035e 0xaa012c2a30956 0x237a013c1970046 0x177c2f682b7008e)) (q (w 0x17cc02481df004e 0xdc2ef40278956 0x17b401381af036e 0x942f5857d0be6) (w 0x5540b382a30956 0xb1a012c1df000a 0x2a013c065027e 0x9c15384ab0076))) (q (q (w 0x9408880051532 0x10b4075400b83be 0xf0c03687f10e8e 0x16002800b079e) (w 0x2c5c2cb87ef0be5 0x77c15184ab00ae 0x1ccc0a888588017 0x9e0a28596804b)) (q (w 0x6bc0c080db0291 0x12015c0930166 0xa8c06e801d012a 0x224015401d800a) (w 0x140cb82a30046 0x742c781630016 0x4c39f400b83be 0x85c0db80190d3a)))) (q (q (q (w 0x2c2c0859111be 0x15dc2c5858f02c6 0x422005c1df003a 0x77c005857d132a) (w 0xfda005c00501ba 0x92009c31f00f2 0x7c09e4019838a 0x3a40d288f2803b)) (q (w 0x43c03e80790026 0x1ba44b28000803f 0xfc1c483e700a6 0x45c0c882f10006) (w 0x77c2e78023000e 0x4c26080e88003 0xe03c810f00fa 0x173c00880010b4e))) (q (q (w 0x61c20e88348003 0x2782003c23512ca 0x6ac0e980010426 0x61ce80071052) (w 0x56433c83dd051d 0x84c27f4013873a 0x402b801f0026 0x124c34f40018b9e)) (q (w 0xc0c1a7830b066e 0x70c1e783f507f2 0x4009c011003a 0x420b80d50016) (w 0x52c1fb40018016 0x1d4081843f0246 0x5ec0d38930803b 0xa4410f81cf000e))))))))) (q (q (q (q (q (q (q (w 0x440ef828b0006 0xa9c0d581d31052 0x7e00084130016 0x5c1a580430211) (w 0x26bc03381a7039e 0x198c2de863f0c32 0x12ac3108b1707d2 0x7c15381df0022)) (q (w 0x5e00084130016 0xc5c19e82d507e9 0x183400fc9f11266 0x77c308860b11f6) (w 0x8e1e7800b0022 0x10e419e833507e9 0x190c20d8179054a 0x5fa012c1b70c92))) (q (q (w 0xf340168683038e 0x237c2a780df042a 0x77c03386850146 0x3140b28025003e) (w 0x19c0d3804b039e 0x77c1e781ab0022 0x67c0e483f4804b 0x18f420d873d0a92)) (q (w 0x8c0db80250c6e 0xc00b800103be 0x1972011c3cf0016 0x7c431c8645003e) (w 0x40ef83cf0046 0x7e0008413054e 0x1cf429b814f08dd 0x18644d7806703ca)))) (q (q (q (w 0x188437d8b170c7e 0x7c15381df0956 0x440008413002e 0x13407640018016) (w 0x8d4044815d0122 0x74c4928407039e 0xe0018829003a 0x176c29d819b0041)) (q (w 0x165400985890e7a 0x442c085910006 0x9c00081df0016 0x6000858f0906) (w 0xe04182f50159 0xa24005c0f909b9 0x400a8111032e 0x155c0a785368027))) (q (q (w 0x76145805e802f 0x4a00fc2431011 0x3d2009c001010a 0x860df803501ca) (w 0x31c3438331003d 0x51400b401f8222 0x7c0998113022a 0x1400d8485011a)) (q (w 0x5e0008015032e 0x14000808d0051 0x12ac00e4005802e 0x61a00bc2a7002a) (w 0x4c00b401d846e 0x4e000801b090a 0x272002c0050022 0x540cb85970956))))) (q (q (q (q (w 0x4c00080050036 0x149c0c486128003 0x55a002c60b0c22 0x76c05281d30182) (w 0x3aa009c0010396 0x18401e842b0772 0x6840be8247098a 0xc3c11d8405008a)) (q (w 0x5c1708290802f 0x4e000823b0026 0x182a00bc8df012d 0x7e2c085df01f6) (w 0x1512011c0010329 0x118c00b801f803e 0x35c16e806a802f 0x9600080f70156))) (q (q (w 0x77c0118063002e 0x237c0ef40178026 0x27c06e818e8047 0x5bc0ef89fd0212) (w 0x160447d80278002 0x4c012802983be 0x19c013402b802e 0x9e000816f03be)) (q (w 0x2482016c0250045 0x854040814300ce 0x13c01581b7005a 0x5c00081df02de) (w 0x78c306402b8026 0xb62c0854511f6 0xac016802702d9 0x77c0098017004a)))) (q (q (q (w 0x152410d85e28027 0x14ec10d857c802f 0x7e00f81de804b 0x17cc04c81ad0abd) (w 0x77c033868506b6 0x19f41ad810c8057 0x4c01585e31216 0x802009c01f03be)) (q (w 0x58c086809f02ea 0x4c2be8aab0b1e 0x5da009c1df0002 0x5c45580010232) (w 0x4c012801f0026 0xba45044013803e 0x286c11784630082 0x3dc03980ab0402))) (q (q (w 0x4c08880150036 0x5e014801383be 0x274200fc0230b21 0x3440e8800703b6) (w 0x7c10a80810236 0x40098017004e 0x1c088800a800f 0x2e4ca80cc800f)) (q (w 0x4e2c780590b29 0x27140f4842f01e1 0x4423d8363129e 0x5e0008185000e) (w 0x150200fca4b0a91 0x18f2011c99503c6 0x15f2012c90b03da 0xe6c00b40238046)))))) (q (q (q (q (q (w 0x6200bc001071e 0x5dc2d489130272 0x5c100806303be 0x31a00cc0070022) (w 0x16440c4851d136a 0x77c00c85870b1e 0x1c008801700c6 0x64005857c8033)) (q (w 0x4400b820103be 0x5dc012400b800e 0x804005806303be 0x7c0038011002e) (w 0x4400b806303be 0x4c29d4019800e 0x5c03181df0032 0x8c00580070022))) (q (q (w 0x440ef801700c6 0x40ee400b800e 0x15403f40138016 0xc4188800d0d36) (w 0x4c3c98337033a 0x1a1c0a880b9002a 0x1c00581110042 0x5e119854e801b)) (q (w 0x70416582150219 0x38407181d9067e 0x8340b8800d04ae 0x4c100801b091a) (w 0x54405c8015032e 0x8400b81630d0e 0x2c03980010222 0x360ef80070022)))) (q (q (q (w 0x1e1c0dc81af04f9 0x2c03981110002 0x340ef80070022 0x2c0888021002e) (w 0x10fc1d34007800e 0x14402282ab02fa 0xc3c0a380070002 0x77a005c0070002)) (q (w 0xf64067400d8176 0x2dc0a081828027 0x4003846d030a 0x77c47d85a8802f) (w 0x54c0ea82988033 0x66441081d702aa 0x8dc00e80b1016a 0x407e800701e6))) (q (q (w 0x18c00c85de803b 0x4ac1fc4019802e 0xec40ef80ff06d2 0x129200fc007029e) (w 0x1c0a781df0ce6 0x7e0ef801f02c6 0x1a1410280030bc5 0x16742f585230f7a)) (q (w 0x53c0ef8019003e 0x5c031800b000e 0x2e52281de8007 0x360ef81270019) (w 0x148c2f6892d0bc5 0x244c00680198bd6 0xf340ca80630016 0xc003800103be))))) (q (q (q (q (w 0x1c0a784ea8017 0x77c2ef861102c6 0x504069400d8c16 0x11dc1cf81850116) (w 0x29ca00fc0070002 0x8e0ef8007029e 0x9d40a781b50a45 0x8c2f980990abe)) (q (w 0x7c031800703be 0xe001800b001a 0x161c005c1890b21 0x18a006c1df0a3a) (w 0xf340ca851d0016 0x42c7800703be 0x3403140238b0e 0x163c0038017029e))) (q (q (w 0x3400f82d2801b 0x15f42c781630046 0xa52001c1df0006 0x3600380010476) (w 0x3449980870191 0x163c2c8851d0682 0x244433980270b02 0x5bc07e8007079a)) (q (w 0x360ef80010006 0x42c2ed81610d41 0x6f400f87a10b12 0x42c88595000e) (w 0x3400e80270b1e 0x2d40c540038006 0x3600380010162 0x42c107816b0151)))) (q (q (q (w 0x75403c8075001a 0x36003800101fa 0xcf411f893309c9 0xde43838911000a) (w 0x6c08881df045e 0x41a002c00301ee 0xcdc38389111266 0x38415482cf067a)) (q (w 0x4440ef808d0026 0xc07b80070036 0x58c16940138002 0x1cc00280130b1e) (w 0xc00a80f7001a 0x6242b3400383be 0x161c005858e800b 0x4a4010400b8a3a))) (q (q (w 0x482006c003000e 0x4dc0c689130022 0xc003814f0002 0x64031401383be) (w 0x409b814f031a 0x560018011000e 0x244c00a80130015 0x53c0c6806303be)) (q (w 0x440038001026e 0x2f4297400b8006 0x14d414e852a8027 0x53c0c6806300f6) (w 0x440038001026e 0x1200ac1df0006 0x18c0ef8015022a 0x1cc0008137031a))))))) (q (q (q (w 0x2c00980770022 0xc0068007029e 0x1408f8586800b 0x340ef800b00ee) (w 0x4dc0a7818d00c6 0xc00880070002 0x2001c2db0003 0xb6400040058012)) (q (w 0x261718000800f 0x2005c00f0001 0x4142f0400d85ae 0xc00384830916) (w 0x7d430f400f8002 0x18bc25582b30196 0x41e3838101ba 0x340048003000e))) (q (w 0x18bc25581050262 0xc2c281690702 0x4003800b000a 0x4311800f054e) (w 0x3be 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h95 h109 h111 h112 h117 h123 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2575691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1363 u155 155),Z2488,(R Z4061 u120 120)⟩,⟨Z406,Z1534,(R u63 Z3025 63),Z406⟩,⟨Z722,(R u34 Z1802 34),Z3632,Z722⟩,⟨Z1023,Z2200,(R Z3966 u79 79),Z1023⟩⟩,⟨⟨(R u65 Z128 65),Z1407,(R (R Z2696 u115 115) u120 120),Z4090⟩,⟨Z518,(R u63 Z1563 63),(R (R Z3119 u123 123) u128 128),Z518⟩,⟨Z789,(R u34 Z1906 34),(R Z3900 u87 87),Z789⟩,⟨(R u82 Z1115 82),Z2257,Z3985,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1438,(R u117 Z2789 117),Z4117⟩,⟨(R Z560 u79 79),Z1649,Z3223,(R Z560 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2021,Z3923,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1225,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4017 u87 87),Z1225⟩⟩,⟨⟨Z314,(R (R Z1495 u95 95) u125 125),Z2965,(R Z4156 u115 115)⟩,⟨Z620,(R u98 Z1731 98),(R u63 Z3265 63),Z620⟩,⟨Z917,Z2117,Z3945,Z917⟩,⟨Z1280,(R u112 Z2369 112),Z4037,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1370,(R u98 (R u82 Z2577 82) 98),Z4066⟩,⟨(R u65 Z437 65),Z1539,(R u63 Z3035 63),(R u65 Z437 65)⟩,⟨(R Z747 u143 143),(R u98 Z1836 98),Z3706,(R Z747 u143 143)⟩,⟨Z1057,(R (R Z2221 u111 111) u123 123),(R Z3970 u79 79),Z1057⟩⟩,⟨⟨Z172,Z1423,(R u117 Z2732 117),Z4098⟩,⟨Z525,(R u63 Z1571 63),(R Z3123 u128 128),Z525⟩,⟨Z815,(R u98 Z1936 98),Z3905,Z815⟩,⟨(R (R Z1153 u55 55) u151 151),(R u112 Z2262 112),Z3992,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1444,(R (R Z2883 u55 55) u184 184),Z4122⟩,⟨Z594,(R (R Z1656 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),Z594⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,(R Z3928 u103 103),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1233 u87 87) u120 120),Z2329,(R Z4021 u87 87),(R (R Z1233 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R (R Z1499 u95 95) u125 125),Z2995,(R Z4164 u120 120)⟩,⟨(R u109 Z654 109),(R u98 Z1737 98),(R u63 Z3271 63),(R u109 Z654 109)⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z2151 98),Z3950,(R (R Z966 u87 87) u115 115)⟩,⟨Z1286,(R u63 Z2399 63),Z4043,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1392 u95 95) u123 123),Z2603,(R Z4073 u115 115)⟩,⟨(R u65 Z447 65),Z1545,(R Z3092 u188 188),(R u65 Z447 65)⟩,⟨Z777,(R u98 Z1840 98),Z3813,Z777⟩,⟨(R Z1070 u87 87),Z2233,(R (R Z3977 u79 79) u120 120),(R Z1070 u87 87)⟩⟩,⟨⟨Z186,Z1427,(R u119 (R u117 Z2739 117) 119),(R Z4103 u103 103)⟩,⟨Z541,Z1617,(R (R Z3149 u45 45) u53 53),Z541⟩,⟨(R u112 Z819 112),(R u98 Z1944 98),(R Z3914 u120 120),(R u112 Z819 112)⟩,⟨Z1184,(R u112 Z2268 112),(R Z4006 u115 115),Z1184⟩⟩,⟨⟨Z275,Z1456,Z2947,(R Z4146 u120 120)⟩,⟨Z611,(R u34 (R u1 Z1668 1) 34),(R u63 Z3236 63),Z611⟩,⟨(R u82 Z903 82),Z2093,(R Z3936 u120 120),(R u82 Z903 82)⟩,⟨Z1248,(R u112 (R u109 Z2359 109) 112),(R Z4027 u87 87),Z1248⟩⟩,⟨⟨Z388,Z1504,Z3004,Z388⟩,⟨Z671,(R u98 (R Z1745 u66 66) 98),Z3321,Z671⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3958,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R u112 Z2474 112),Z4048,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1399,Z2647,Z4078⟩,⟨Z455,Z1552,Z3111,Z455⟩,⟨Z782,(R (R Z1877 u45 45) u53 53),Z3895,Z782⟩,⟨(R u82 Z1107 82),Z2253,(R Z3981 u87 87),(R u82 Z1107 82)⟩⟩,⟨⟨Z194,Z1432,Z2753,(R (R Z4110 u103 103) u120 120)⟩,⟨Z548,(R Z1631 u160 160),(R Z3200 u190 190),Z548⟩,⟨(R u112 Z823 112),(R (R Z1983 u55 55) u167 167),Z3918,(R u112 Z823 112)⟩,⟨Z1192,(R u109 Z2309 109),Z4012,Z1192⟩⟩,⟨⟨Z306,Z1478,(R (R Z2960 u123 123) u125 125),Z4150⟩,⟨Z616,(R u98 (R u65 Z1694 65) 98),(R u63 Z3242 63),Z616⟩,⟨(R u82 Z910 82),(R u109 Z2103 109),(R Z3940 u79 79),(R u82 Z910 82)⟩,⟨Z1268,(R u109 Z2364 109),(R Z4032 u87 87),Z1268⟩⟩,⟨⟨Z400,Z1528,Z3017,Z400⟩,⟨Z718,(R (R Z1793 u103 103) u115 115),Z3491,Z718⟩,⟨(R u82 Z1010 82),(R Z2191 u171 171),(R Z3962 u79 79),(R u82 Z1010 82)⟩,⟨(R u82 Z1331 82),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z4053 u103 103),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1364 u155 155),(R Z2513 u53 53),Z4062⟩,⟨(R u1 Z417 1),Z1535,(R u63 Z3029 63),(R u1 Z417 1)⟩,⟨Z723,(R u98 Z1826 98),Z3641,Z723⟩,⟨Z1025,Z2211,(R Z3967 u79 79),Z1025⟩⟩,⟨⟨(R u65 Z129 65),Z1412,(R u119 (R u117 Z2727 117) 119),(R Z4092 u115 115)⟩,⟨Z519,(R u63 Z1566 63),(R (R Z3120 u123 123) u128 128),Z519⟩,⟨Z791,(R u34 Z1911 34),Z3901,Z791⟩,⟨(R u82 Z1119 82),Z2258,Z3986,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1439,(R Z2805 u120 120),(R Z4118 u115 115)⟩,⟨(R Z561 u79 79),(R Z1653 u95 95),(R (R Z3224 u125 125) u128 128),(R Z561 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2052 112),Z3924,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1230 u87 87) u120 120),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z4018 u87 87),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨Z317,(R (R Z1496 u95 95) u125 125),Z2966,(R Z4157 u115 115)⟩,⟨Z621,(R u98 Z1732 98),(R u63 Z3266 63),Z621⟩,⟨Z935,(R u34 Z2119 34),Z3946,Z935⟩,⟨Z1282,(R u112 Z2370 112),(R Z4038 u103 103),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1381,(R u98 (R u82 Z2583 82) 98),(R Z4067 u103 103)⟩,⟨(R u65 Z441 65),Z1540,(R u63 Z3036 63),(R u65 Z441 65)⟩,⟨(R Z748 u143 143),(R u98 Z1837 98),Z3730,(R Z748 u143 143)⟩,⟨(R u117 Z1058 117),(R (R Z2222 u111 111) u123 123),(R Z3973 u79 79),(R u117 Z1058 117)⟩⟩,⟨⟨Z174,Z1424,(R u117 Z2733 117),Z4099⟩,⟨Z529,(R u63 Z1572 63),(R u63 Z3125 63),Z529⟩,⟨(R u112 Z816 112),(R u98 Z1937 98),(R Z3906 u103 103),(R u112 Z816 112)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2265,(R Z3993 u103 103),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1446,(R (R Z2884 u55 55) u184 184),Z4123⟩,⟨Z597,(R (R Z1657 u95 95) u128 128),(R u63 Z3232 63),Z597⟩,⟨(R u18 (R Z900 u2 2) 18),Z2080,Z3929,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R u112 (R u109 Z2356 109) 112),(R (R Z4022 u87 87) u103 103),Z1235⟩⟩,⟨⟨Z353,Z1500,Z2997,Z4165⟩,⟨(R u109 Z663 109),(R u98 Z1739 98),(R u63 Z3273 63),(R u109 Z663 109)⟩,⟨Z970,(R u98 Z2154 98),Z3954,Z970⟩,⟨Z1288,(R u63 Z2401 63),(R Z4044 u115 115),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u179 179),(R Z4075 u120 120)⟩,⟨(R u65 Z449 65),Z1546,(R Z3093 u188 188),(R u65 Z449 65)⟩,⟨Z778,(R u98 Z1841 98),Z3854,Z778⟩,⟨(R u18 Z1081 18),(R Z2249 u48 48),(R Z3978 u79 79),(R u18 Z1081 18)⟩⟩,⟨⟨Z187,Z1428,(R u119 (R u117 Z2742 117) 119),(R Z4106 u103 103)⟩,⟨Z542,(R Z1628 u160 160),Z3177,Z542⟩,⟨Z820,(R u98 Z1948 98),Z3915,Z820⟩,⟨Z1187,Z2269,(R Z4009 u120 120),Z1187⟩⟩,⟨⟨Z281,Z1466,Z2948,Z4147⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R u63 Z3237 63),Z613⟩,⟨(R u82 Z906 82),(R u109 Z2096 109),Z3937,(R u82 Z906 82)⟩,⟨Z1262,(R u109 Z2361 109),(R (R Z4028 u87 87) u115 115),Z1262⟩⟩,⟨⟨Z392,Z1510,Z3013,Z392⟩,⟨Z700,Z1746,Z3325,Z700⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),Z3959,(R u82 Z1007 82)⟩,⟨(R u82 Z1325 82),(R u112 Z2476 112),Z4049,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1400,Z2652,(R Z4079 u103 103)⟩,⟨(R Z509 u66 66),(R u63 Z1557 63),Z3112,(R Z509 u66 66)⟩,⟨Z783,(R u117 (R u109 Z1886 109) 117),Z3896,Z783⟩,⟨(R u82 Z1109 82),(R u112 Z2254 112),(R Z3982 u87 87),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1433,(R Z2778 u53 53),(R Z4111 u103 103)⟩,⟨Z554,Z1643,Z3220,Z554⟩,⟨(R Z824 u79 79),(R (R Z1984 u55 55) u167 167),(R Z3919 u79 79),(R Z824 u79 79)⟩,⟨Z1200,(R u109 Z2311 109),Z4014,Z1200⟩⟩,⟨⟨Z308,Z1479,(R (R Z2961 u123 123) u125 125),Z4152⟩,⟨Z617,(R u98 (R u65 Z1695 65) 98),(R u63 Z3243 63),Z617⟩,⟨(R u82 Z912 82),Z2106,Z3942,(R u82 Z912 82)⟩,⟨Z1273,(R u109 Z2365 109),(R Z4033 u87 87),Z1273⟩⟩,⟨⟨Z402,Z1529,(R u63 Z3019 63),Z402⟩,⟨Z719,(R (R Z1795 u103 103) u115 115),Z3495,Z719⟩,⟨(R u82 Z1011 82),(R Z2193 u171 171),(R (R Z3963 u79 79) u87 87),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4054,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1366 u155 155),(R Z2538 u115 115),Z4063⟩,⟨(R u1 Z421 1),Z1536,(R u63 Z3030 63),(R u1 Z421 1)⟩,⟨Z735,(R u98 Z1827 98),Z3665,Z735⟩,⟨Z1037,(R (R Z2217 u111 111) u123 123),(R Z3968 u79 79),Z1037⟩⟩,⟨⟨(R u65 Z130 65),Z1413,(R u119 (R u117 Z2729 117) 119),(R Z4096 u120 120)⟩,⟨Z522,(R u63 Z1568 63),(R Z3121 u123 123),Z522⟩,⟨Z794,(R u34 Z1917 34),Z3902,Z794⟩,⟨(R u82 Z1120 82),Z2259,Z3987,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1440,(R (R Z2880 u55 55) u184 184),(R Z4120 u120 120)⟩,⟨(R Z563 u79 79),(R (R Z1654 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),(R Z563 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2055 112),Z3925,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R u109 Z2327 109) u125 125),(R Z4019 u87 87),(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨Z318,(R (R Z1497 u95 95) u125 125),Z2992,(R Z4162 u120 120)⟩,⟨(R u109 Z651 109),(R u98 Z1735 98),(R u63 Z3268 63),(R u109 Z651 109)⟩,⟨Z951,(R u98 Z2145 98),Z3948,Z951⟩,⟨Z1283,(R u112 Z2371 112),Z4039,Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z4068⟩,⟨(R u65 Z443 65),Z1541,(R u63 Z3037 63),(R u65 Z443 65)⟩,⟨(R Z749 u143 143),(R u98 Z1838 98),Z3756,(R Z749 u143 143)⟩,⟨(R u117 Z1059 117),Z2223,(R Z3974 u79 79),(R u117 Z1059 117)⟩⟩,⟨⟨Z175,Z1425,(R u117 Z2736 117),Z4100⟩,⟨Z530,(R u63 Z1573 63),(R u63 Z3128 63),Z530⟩,⟨Z817,(R u98 Z1942 98),Z3907,Z817⟩,⟨(R (R Z1155 u55 55) u151 151),(R u112 Z2266 112),(R Z3994 u103 103),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1447,Z2912,(R Z4142 u115 115)⟩,⟨Z599,(R u34 (R u1 Z1663 1) 34),(R u63 Z3233 63),Z599⟩,⟨(R u82 Z901 82),(R Z2089 u45 45),Z3933,(R u82 Z901 82)⟩,⟨Z1236,(R u112 (R u109 Z2357 109) 112),(R Z4023 u87 87),Z1236⟩⟩,⟨⟨Z383,Z1502,Z2998,Z4166⟩,⟨(R u109 Z664 109),(R u98 Z1740 98),Z3317,(R u109 Z664 109)⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),(R Z3955 u115 115),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),(R u63 Z2402 63),(R Z4046 u120 120),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1394,(R (R Z2616 u55 55) u179 179),Z4076⟩,⟨(R u65 Z450 65),Z1547,(R Z3094 u188 188),(R u65 Z450 65)⟩,⟨Z779,Z1850,Z3866,Z779⟩,⟨(R u18 Z1094 18),(R u112 Z2250 112),(R Z3979 u79 79),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z188 u66 66),Z1429,(R u117 Z2745 117),(R Z4107 u103 103)⟩,⟨Z546,(R Z1629 u160 160),(R Z3198 u190 190),Z546⟩,⟨(R u112 Z821 112),(R (R Z1979 u55 55) u167 167),Z3916,(R u112 Z821 112)⟩,⟨Z1190,Z2273,(R Z4010 u120 120),Z1190⟩⟩,⟨⟨(R Z298 u66 66),(R Z1470 u157 157),Z2958,Z4148⟩,⟨Z614,(R u98 (R u65 Z1689 65) 98),(R u63 Z3239 63),Z614⟩,⟨(R u82 Z907 82),(R u109 Z2097 109),Z3938,(R u82 Z907 82)⟩,⟨Z1265,(R u109 Z2362 109),(R (R Z4030 u87 87) u120 120),Z1265⟩⟩,⟨⟨Z395,Z1516,Z3015,Z395⟩,⟨Z703,Z1763,Z3327,Z703⟩,⟨(R u82 Z1008 82),Z2166,Z3960,(R u82 Z1008 82)⟩,⟨(R u82 Z1328 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4050,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,Z2693,(R Z4080 u103 103)⟩,⟨(R Z510 u66 66),(R u63 Z1560 63),Z3117,(R Z510 u66 66)⟩,⟨Z785,(R u109 Z1887 109),(R Z3897 u79 79),Z785⟩,⟨(R u82 Z1113 82),(R u112 Z2255 112),Z3983,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1436,(R u117 Z2787 117),(R Z4112 u103 103)⟩,⟨Z558,Z1644,Z3221,Z558⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,Z3921,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1202,(R u109 Z2320 109),Z4015,Z1202⟩⟩,⟨⟨Z309,Z1481,(R Z2963 u125 125),(R (R Z4154 u115 115) u120 120)⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R u63 Z3246 63),Z618⟩,⟨(R u82 Z914 82),(R u109 Z2109 109),(R Z3943 u87 87),(R u82 Z914 82)⟩,⟨Z1274,(R u112 Z2367 112),Z4034,Z1274⟩⟩,⟨⟨Z404,Z1530,(R u63 Z3023 63),Z404⟩,⟨Z720,(R (R Z1798 u103 103) u115 115),Z3517,Z720⟩,⟨(R u82 Z1012 82),(R Z2195 u171 171),(R Z3964 u79 79),(R u82 Z1012 82)⟩,⟨Z1341,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4058,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1367 u155 155),(R u34 (R u18 Z2551 18) 34),Z4064⟩,⟨(R u65 Z434 65),Z1538,(R u63 Z3031 63),(R u65 Z434 65)⟩,⟨(R Z745 u143 143),(R u98 Z1828 98),Z3704,(R Z745 u143 143)⟩,⟨(R Z1048 u53 53),(R (R Z2219 u111 111) u123 123),(R (R Z3969 u79 79) u103 103),(R Z1048 u53 53)⟩⟩,⟨⟨Z139,Z1421,(R u119 (R u117 Z2730 117) 119),Z4097⟩,⟨Z524,(R u63 Z1569 63),(R (R Z3122 u123 123) u128 128),Z524⟩,⟨Z814,(R u98 Z1932 98),Z3903,Z814⟩,⟨(R (R Z1151 u55 55) u151 151),(R u112 Z2261 112),Z3988,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),Z1441,(R (R Z2881 u55 55) u184 184),Z4121⟩,⟨Z565,(R (R Z1655 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),Z565⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2060 u103 103) u120 120),Z3927,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4020 u87 87),(R (R Z1232 u87 87) u120 120)⟩⟩,⟨⟨Z320,(R Z1498 u125 125),Z2994,(R Z4163 u120 120)⟩,⟨(R u109 Z653 109),(R u98 Z1736 98),(R u63 Z3269 63),(R u109 Z653 109)⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z2148 98),(R Z3949 u103 103),(R (R Z965 u87 87) u115 115)⟩,⟨Z1285,Z2374,Z4042,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z4072⟩,⟨(R u65 Z446 65),Z1542,Z3071,(R u65 Z446 65)⟩,⟨(R Z750 u143 143),(R u98 Z1839 98),Z3773,(R Z750 u143 143)⟩,⟨(R u117 Z1069 117),Z2227,(R (R Z3975 u79 79) u115 115),(R u117 Z1069 117)⟩⟩,⟨⟨Z185,Z1426,(R u119 (R u117 Z2738 117) 119),Z4102⟩,⟨Z531,Z1606,(R u63 Z3137 63),Z531⟩,⟨(R u112 Z818 112),(R u98 Z1943 98),(R Z3912 u115 115),(R u112 Z818 112)⟩,⟨Z1182,(R u112 Z2267 112),Z3996,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1452,Z2946,(R Z4145 u120 120)⟩,⟨Z607,(R u34 (R u1 Z1666 1) 34),(R u63 Z3235 63),Z607⟩,⟨(R u82 Z902 82),(R u109 Z2091 109),(R Z3934 u115 115),(R u82 Z902 82)⟩,⟨Z1247,(R u112 (R u109 Z2358 109) 112),(R Z4026 u87 87),Z1247⟩⟩,⟨⟨Z387,Z1503,Z3003,Z4167⟩,⟨(R Z665 u79 79),(R u98 Z1742 98),Z3318,(R Z665 u79 79)⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),(R Z3957 u120 120),(R u82 Z998 82)⟩,⟨(R u82 Z1319 82),(R u112 Z2472 112),Z4047,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z88,Z1395,(R (R Z2619 u55 55) u179 179),Z4077⟩,⟨(R u65 Z452 65),Z1551,(R Z3096 u188 188),(R u65 Z452 65)⟩,⟨Z780,Z1852,Z3869,Z780⟩,⟨(R u82 Z1103 82),Z2252,(R Z3980 u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1430,(R (R u117 Z2751 117) u125 125),(R (R Z4108 u103 103) u115 115)⟩,⟨Z547,(R Z1630 u160 160),(R Z3199 u190 190),Z547⟩,⟨(R u112 Z822 112),(R (R Z1982 u55 55) u167 167),Z3917,(R u112 Z822 112)⟩,⟨Z1191,(R u109 Z2307 109),Z4011,Z1191⟩⟩,⟨⟨Z300,(R Z1471 u157 157),(R (R Z2959 u123 123) u125 125),Z4149⟩,⟨Z615,(R u98 (R u65 Z1692 65) 98),(R u63 Z3240 63),Z615⟩,⟨(R u82 Z909 82),(R u109 Z2102 109),Z3939,(R u82 Z909 82)⟩,⟨Z1267,(R u109 Z2363 109),(R Z4031 u87 87),Z1267⟩⟩,⟨⟨Z398,Z1527,Z3016,Z398⟩,⟨Z716,Z1781,Z3488,Z716⟩,⟨(R u82 Z1009 82),Z2170,(R Z3961 u79 79),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),(R u112 (R Z2483 u111 111) 112),Z4052,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1404,(R (R Z2695 u115 115) u120 120),Z4082⟩,⟨Z512,(R u63 Z1562 63),(R (R Z3118 u123 123) u128 128),Z512⟩,⟨Z788,(R u117 (R u109 Z1898 109) 117),Z3899,Z788⟩,⟨(R u82 Z1114 82),(R u112 Z2256 112),Z3984,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1437,(R u117 Z2788 117),(R Z4113 u103 103)⟩,⟨(R Z559 u79 79),Z1646,Z3222,(R Z559 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2014,(R Z3922 u87 87),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1222,(R (R (R u109 Z2323 109) u111 111) u125 125),Z4016,Z1222⟩⟩,⟨⟨Z310,Z1490,(R (R Z2964 u123 123) u125 125),(R Z4155 u115 115)⟩,⟨Z619,(R u98 Z1730 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z619⟩,⟨(R u82 (R Z916 u66 66) 82),Z2114,Z3944,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1277,(R u112 Z2368 112),Z4035,Z1277⟩⟩,⟨⟨Z405,Z1533,(R u63 Z3024 63),Z405⟩,⟨Z721,Z1799,Z3613,Z721⟩,⟨Z1021,(R Z2196 u171 171),(R Z3965 u79 79),Z1021⟩,⟨Z1349,(R (R u112 Z2487 112) u128 128),(R Z4059 u115 115),Z1349⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
