import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576342 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704490090) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633859947400709554314) (lf 16443482325) (lf 8658034801)) (node (lf 96217938911367) (lf 12416622771) (lf 123709890978005) (lf 86871619387416)) (node (lf 101715094462601) (lf 12684992669) (lf 136905372803303) (lf 15033720928)) (node (lf 18144022437905) (lf 14027432139) (lf 1099011914909499570) (lf 15705071722))) (node (node (lf 11208302727) (lf 61026049810471) (lf 53332287348821) (lf 3309875)) (node (lf 1204243) (lf 279253416822489110) (lf 6376087639) (lf 10201563160)) (node (lf 50031738740763) (lf 1728707) (lf 129758144315562) (lf 123156980039726)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 1990839) (lf 16107044942))) (node (node (lf 900812294652559497) (lf 16174669969) (lf 123709622395033) (lf 3162467)) (node (lf 99516339626131) (lf 12416639129) (lf 15101264080) (lf 136349911810076)) (node (lf 120409073868947) (lf 56630687948871) (lf 7584210991) (lf 12214640694)) (node (lf 56628003266567) (lf 1008921229187940496) (lf 1121530463204868280) (lf 15369715802))) (node (node (lf 95118293049483) (lf 100617462112403) (lf 120960977617098) (lf 95667175669776)) (node (lf 100615582834823) (lf 103916399583387) (lf 2007269) (lf 133051511095326)) (node (lf 846763051944411276) (lf 15638077641) (lf 132506990739664) (lf 126456320278586)) (node (lf 15637881001) (lf 120410953375891) (lf 4722929499901061201980) (lf 15705350250)))) (node (node (node (node (lf 1597575) (lf 136355683172466) (lf 1597575) (lf 1597575)) (lf 7315234859) (lf 423386749323591750) (lf 3195139)) (node (lf 783713206245908614) (lf 12416622741) (lf 121510733389981) (lf 102264782405656)) (node (lf 972878684850667668) (lf 4228341791) (lf 9150634525732254580904) (lf 15704809578)) (node (lf 53328528777241) (lf 15906513101) (lf 68727597867061) (lf 16241942642))) (node (node (lf 13355835527) (lf 4058562945234340462606) (lf 66526426882073) (lf 3350935)) (node (lf 10403094675) (lf 12416639127) (lf 6376054815) (lf 100066027552796)) (node (lf 102815008792731) (lf 1679555) (lf 68727060930667) (lf 128654538260526)) (node (lf 1417385) (lf 44535523123217) (lf 1117025763931635894) (lf 119861129461846))) (node (node (lf 10403029131) (lf 1974441) (lf 9150593986187843240088) (lf 3309929)) (node (lf 954862087519248530) (lf 136901614280857) (lf 106993846205060452603936802) (lf 100066161770526)) (node (lf 8043618171440365453450) (lf 118210990497927) (lf 7449927759) (lf 131953610063926)) (node (lf 100617059360903) (lf 1728595) (lf 8389615675) (lf 133055537627226))) (node (node (lf 918828891648401546) (lf 133603213631667) (lf 120410617757850) (lf 9664315408)) (node (lf 100615985488007) (lf 103366643826842) (lf 495453140528414758) (lf 11678277678)) (node (lf 990895282651824268) (lf 15638012041) (lf 64329148424243) (lf 136351925076026)) (node (lf 58827026571307) (lf 8929206032956583854226) (lf 1056863) (lf 16643981413)))) (node (node (node (lf 1335443) (lf 11611234445) (lf 14564384979) (lf 3326229)) (node (lf 114908697059469) (lf 9002857885867424759956) (lf 1008927827197329564) (lf 119856968712216)) (node (lf 1269787) (lf 1548473) (lf 4501501009324950700106) (lf 1335420)) (node (lf 319523) (lf 61028331806795) (lf 1103514964915290292) (lf 1597564))) (node (node (lf 7305658333200028598407) (lf 96218677297294) (lf 123709622509769) (lf 3260741)) (node (lf 14161207443) (lf 31339772813337) (lf 4722803383716721393696) (lf 117658213859356)) (node (lf 102814874558603) (lf 1876169) (lf 110016382146554406048989228) (lf 11677958190)) (node (lf 1876141) (lf 62128917192781) (lf 66527500640313) (lf 126458199326806))) (node (node (lf 11476787339) (lf 32439284441139) (lf 4501428942933745877066) (lf 3252619)) (node (lf 47832447000599) (lf 9150418326558640242840) (lf 8929278099347788546210) (lf 10603839518)) (node (lf 3394471143134332141580) (lf 5973286983) (lf 4722875450107926216784) (lf 12482797626)) (node (lf 1384489) (lf 63228026216531) (lf 8255266907) (lf 126458870415456))) (node (node (lf 25840603766799) (lf 8929043885775664726162) (lf 68725718605853) (lf 15369109520)) (node (lf 7896026202252887867526) (lf 68723570860085) (lf 15503777959) (lf 12483584058)) (node (lf 87421510402190) (lf 58829979639883) (lf 549502933931802674) (lf 14362001475)) (node (lf 102816082665643) (lf 7852499029) (lf 1007679) (lf 128658296356966)))) (node (node (node (lf 2617319431) (lf 1941677) (lf 118211661586583) (lf 3309861)) (node (lf 9731940489) (lf 31339772698647) (lf 6510338139) (lf 128653061865496)) (node (lf 32437539397651) (lf 680003) (lf 130307900334251) (lf 13087653934)) (node (lf 1368227) (lf 4058707078566841499662) (lf 2040023) (lf 827470))) (node (node (lf 92919001391241) (lf 11745435793) (lf 136904298930389) (lf 3277139)) (node (lf 15944596496403) (lf 66524279136281) (lf 123709823844560) (lf 126454307012636)) (node (lf 120407194820755) (lf 1026937276964864194) (lf 1080994217999302828) (lf 12214452278)) (node (lf 30239724216359) (lf 123709085556881) (lf 576527279736946744) (lf 136353804124246))) (node (node (lf 13624500363) (lf 63225610002451) (lf 121510733439179) (lf 83572547584016)) (node (lf 118207768879251) (lf 4501284810151336230938) (lf 958565) (lf 15369224222)) (node (lf 121506572230805) (lf 14027399367) (lf 132507057856721) (lf 119859250413626)) (node (lf 1515689) (lf 102158438020455122562727954) (lf 68727329366077) (lf 136354475212896))) (node (node (lf 87420906365067) (lf 7852171315) (lf 53332555702301) (lf 133050571571216)) (node (lf 3246879176145877778440) (lf 12685107381) (lf 66527500755017) (lf 14362001443)) (node (lf 87421510402190) (lf 981896882577490058) (lf 16443662515) (lf 1876163)) (node (lf 129205167055019) (lf 14295916693) (lf 576527829895462974) (lf 15436054630))))) (node (node (node (node (node (lf 1138823) (lf 133057014022256) (lf 1138823) (lf 1138823)) (lf 8633913990596238000266) (lf 14832803989) (lf 8658034785)) (node (lf 711647915559436422) (lf 12685058227) (lf 123709890977997) (lf 10939990040)) (node (lf 119309428007061) (lf 851282596235411612) (lf 132506789404873) (lf 1876131)) (node (lf 53328528793625) (lf 14832738507) (lf 2007157) (lf 16107044931))) (node (node (lf 13355786375) (lf 495430047025676326) (lf 53332287348809) (lf 3211577)) (node (lf 1812111379) (lf 101717107957911) (lf 6376087631) (lf 86871887822876)) (node (lf 50031738707987) (lf 1859779) (lf 1062978719843958954) (lf 11677769774)) (node (lf 1384611) (lf 62127843434573) (lf 1892567) (lf 16241279054))) (node (node (lf 1138699) (lf 1417361) (lf 136904298930329) (lf 3309923)) (node (lf 99516339658901) (lf 16711622839) (lf 123709823844560) (lf 10469998620)) (node (lf 120409073868939) (lf 47834057990151) (lf 7449960551) (lf 15369420854)) (node (lf 56628540137479) (lf 1080978823225868432) (lf 8389615731) (lf 126458467762266))) (node (node (lf 95118293082253) (lf 102816485367955) (lf 990912328639266970) (lf 100065222246416)) (node (lf 118207768879239) (lf 102816351084699) (lf 1892455) (lf 136350046027806)) (node (lf 990878240020267148) (lf 14027399305) (lf 1990771) (lf 128655343566906)) (node (lf 15637749897) (lf 133605361344659) (lf 4722929499900524331068) (lf 16108003440)))) (node (node (node (node (lf 1204363) (lf 16241361010) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 423386749323591702) (lf 3293443)) (node (lf 1187857) (lf 16443187381) (lf 123709890928797) (lf 13087473688)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 9150666052578913616040) (lf 16107462768)) (node (lf 53328528777233) (lf 14027432077) (lf 112434676543674628493180980) (lf 16643981379))) (node (node (lf 11208417415) (lf 11745452199) (lf 66526963769369) (lf 3178821)) (node (lf 12013707411) (lf 12282290327) (lf 6375989279) (lf 102265050841116)) (node (lf 120407194837147) (lf 1745091) (lf 68727060930637) (lf 131953073193006)) (node (lf 1482921) (lf 62128917192783) (lf 2039929) (lf 123159664394326))) (node (node (lf 11476770955) (lf 1974417) (lf 9150562459341049888920) (lf 3244397)) (node (lf 1237015) (lf 12416524441) (lf 133606435250403) (lf 102265185058846)) (node (lf 8043618172539877081226) (lf 1035937878814244998) (lf 7449927727) (lf 133053121708086)) (node (lf 127005338427527) (lf 50033618231379) (lf 8255332459) (lf 136354072559706))) (node (node (lf 918828892453707914) (lf 133603213598867) (lf 1810525) (lf 117657408552976)) (node (lf 118208171532423) (lf 103366643761306) (lf 495453140528185382) (lf 12214255651)) (node (lf 1302559) (lf 8560262142083443769480) (lf 67627683307571) (lf 12483264570)) (node (lf 32438747488267) (lf 1744981) (lf 1056831) (lf 16644874360)))) (node (node (node (lf 1597587) (lf 15906218155) (lf 119311441748119) (lf 3326241)) (node (lf 9731956873) (lf 1499191) (lf 1008927827197264028) (lf 123155503644696)) (node (lf 17044376608787) (lf 1540280) (lf 4501501009324950700074) (lf 100067235512366)) (node (lf 352291) (lf 61028331806791) (lf 1117027413064843444) (lf 14362001486))) (node (node (lf 40133852274697) (lf 1433773) (lf 136904298930391) (lf 3293509)) (node (lf 12013756563) (lf 66524279136309) (lf 4722803383716721328160) (lf 119857237147676)) (node (lf 120407060603019) (lf 1745101) (lf 132507057873101) (lf 102266795671606)) (node (lf 1876149) (lf 53331750395921) (lf 576527280542384216) (lf 128657222615126))) (node (node (lf 13624270987) (lf 63225610018867) (lf 4501428942933745877018) (lf 3162491)) (node (lf 47832447049751) (lf 1531963) (lf 827491) (lf 117658348077086)) (node (lf 3394471143134332092428) (lf 7047028807) (lf 576522882093252712) (lf 13087752250)) (node (lf 3825541159) (lf 50033618214931) (lf 8255266875) (lf 128657893703776))) (node (node (lf 43432789811215) (lf 8929061900174174208146) (lf 68725987057749) (lf 126453501706256)) (node (lf 7896026205551422750854) (lf 68723570860077) (lf 1044962122311188646) (lf 1597603)) (node (lf 10671571094) (lf 50033081278475) (lf 549502383035138098) (lf 14362894422)) (node (lf 129204361732267) (lf 6241820693) (lf 909407) (lf 131956831289446)))) (node (node (node (lf 4765048839) (lf 12684992653) (lf 14430134423) (lf 3326245)) (node (lf 114908697043081) (lf 279253966913945638) (lf 6510338135) (lf 131951596797976)) (node (lf 50031738724379) (lf 811075) (lf 129207851638955) (lf 11677581358)) (node (lf 1400995) (lf 4058707078566841466894) (lf 2039991) (lf 1876046))) (node (node (lf 110511187435657) (lf 16174669993) (lf 123709622493337) (lf 3293523)) (node (lf 29139004497941) (lf 11511308765289616048152) (lf 123709823844560) (lf 128653330300956)) (node (lf 102815008776331) (lf 1630279) (lf 7584211051) (lf 117659958689846)) (node (lf 56628003282983) (lf 132506252353737) (lf 16712114361) (lf 14362312790))) (node (node (lf 7453250302387237781643) (lf 63225878437907) (lf 121510733439131) (lf 85771570872336)) (node (lf 87421443301511) (lf 4501284810151336165402) (lf 1876195) (lf 126454441230366)) (node (lf 121508719730843) (lf 14564270279) (lf 16175177961) (lf 123157785346106)) (node (lf 1384585) (lf 120410953392339) (lf 68727329235005) (lf 15033401440))) (node (node (lf 87420906365063) (lf 4094107701) (lf 68725987057693) (lf 136349106503696)) (node (lf 84122774184073) (lf 12685107373) (lf 66528037642313) (lf 14362632278)) (node (lf 18144022470681) (lf 1053954476615417994) (lf 16309313747) (lf 15435874371)) (node (lf 129204361715851) (lf 14832836821) (lf 8658067577) (lf 131957099724906))))) (node (node (node (node (node (lf 1204359) (lf 136355548954736) (lf 1204359) (lf 1204359)) (lf 8633913991695749628042) (lf 1761367) (lf 8657969249)) (node (lf 783705509597364358) (lf 12148170901) (lf 123709890977949) (lf 95667712540696)) (node (lf 828746454143238280) (lf 4228341815) (lf 136905372803241) (lf 15436374118)) (node (lf 53328528793617) (lf 15906480331) (lf 68727597867123) (lf 16107724912))) (node (node (lf 10134610055) (lf 495430047025676302) (lf 66526963769431) (lf 3277113)) (node (lf 5570453523) (lf 12416639155) (lf 6376087583) (lf 10940022812)) (node (lf 87421711769747) (lf 11953940565911115726914) (lf 129207784521898) (lf 15369355310)) (node (lf 1417379) (lf 53331750412361) (lf 1892535) (lf 16643981390))) (node (node (lf 2885902347) (lf 1974445) (lf 136903761928345) (lf 3342691)) (node (lf 117108525703317) (lf 12416622745) (lf 1859683) (lf 10940039198)) (node (lf 6862900449933387776138) (lf 56630687883271) (lf 7449960527) (lf 126456051843126)) (node (lf 88859811084653856798556166) (lf 1080987069898653840) (lf 8389615723) (lf 128657491050586))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 120960977617050) (lf 102264245534736)) (node (lf 100615985488019) (lf 846779546229620890) (lf 57731273252903) (lf 10604216350)) (node (lf 990895282651873428) (lf 15638143177) (lf 67627817787475) (lf 131953878499386)) (node (lf 1400875) (lf 8043744303020015894674) (lf 1056891) (lf 16241279077)))) (node (node (node (node (lf 1335435) (lf 16644014200) (lf 1335435) (lf 1335435)) (lf 1417387) (lf 423386749323493398) (lf 3326211)) (node (lf 360305563516649480) (lf 12685058197) (lf 123709890863261) (lf 10201186328)) (node (lf 972878684850667656) (lf 4228309023) (lf 1925227) (lf 16241680498)) (node (lf 53328528744465) (lf 15906611405) (lf 134706483601589) (lf 16644595832))) (node (node (lf 13355901063) (lf 11745452175) (lf 123709622509781) (lf 3195205)) (node (lf 10403111059) (lf 828762948696850582) (lf 1843297) (lf 13087506460)) (node (lf 102814874558611) (lf 1679561) (lf 68727060930605) (lf 133052584837166)) (node (lf 1876137) (lf 53331750412305) (lf 66528306077753) (lf 14362124374))) (node (node (lf 13624254603) (lf 1080959579624636560) (lf 9150593986187843141784) (lf 3285391)) (node (lf 30238650343447) (lf 16711622825) (lf 8634112179769926238370) (lf 10603749406)) (node (lf 1286173) (lf 1646665) (lf 7449731119) (lf 136351656640566)) (node (lf 8486285992611741450374) (lf 63227757764691) (lf 8255332443) (lf 14630748250))) (node (node (lf 1171471) (lf 6863008549520194945170) (lf 68725987057755) (lf 119856431841296)) (node (lf 118209782210711) (lf 102816283967642) (lf 495452590436827174) (lf 12215148598)) (node (lf 87421577519247) (lf 1663051) (lf 549502933931933778) (lf 639043)) (node (lf 58827831894059) (lf 6241820755) (lf 1007727) (lf 1015909)))) (node (node (node (lf 873787397950750854) (lf 1548461) (lf 14564384967) (lf 3178789)) (node (lf 114908697059465) (lf 31339772796967) (lf 995415378645057692) (lf 15369175064)) (node (lf 32437673631771) (lf 581699) (lf 4501501009324950503466) (lf 102266258800686)) (node (lf 417827) (lf 61028197556295) (lf 2040051) (lf 14630469710))) (node (node (lf 92919001325703) (lf 16174669997) (lf 123709622509721) (lf 3342661)) (node (lf 14161240211) (lf 31339772715033) (lf 4722803383716452892704) (lf 123155772080156)) (node (lf 120409073885339) (lf 1876173) (lf 132507057873069) (lf 12214362166)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 576527280542384184) (lf 131955757547606))) (node (node (lf 11476885643) (lf 32439284424723) (lf 4501428942933745811482) (lf 3187075)) (node (lf 87421443301523) (lf 33539064487963) (lf 860261) (lf 119857371365406)) (node (lf 86322065875085) (lf 7047094345) (lf 576522882093252688) (lf 12482887738)) (node (lf 7046897705) (lf 63227757748243) (lf 8255135803) (lf 131956428636256))) (node (node (lf 43433863553039) (lf 8929061901273685835922) (lf 53332555767837) (lf 128652524994576)) (node (lf 1253401) (lf 68723570860061) (lf 1908841) (lf 639011)) (node (lf 10671571086) (lf 129207314784459) (lf 16443662563) (lf 14631329882)) (node (lf 129205167038635) (lf 14564368595) (lf 909375) (lf 133056342933606)))) (node (node (node (lf 9597689991) (lf 15906349229) (lf 972895731106496662) (lf 3211559)) (node (lf 14026940553) (lf 279253966913945622) (lf 6510338127) (lf 133051108442136)) (node (lf 32437673615379) (lf 1630403) (lf 129758144512202) (lf 117659421818926)) (node (lf 1466531) (lf 4058707078016750108686) (lf 1990887) (lf 15435874382))) (node (node (lf 900812294115631238) (lf 1433745) (lf 136903762026649) (lf 3244381)) (node (lf 10182981059645284720658) (lf 12416639157) (lf 15101296856) (lf 131951865233436)) (node (lf 120407194820747) (lf 47834058006599) (lf 7584211047) (lf 119858981978166)) (node (lf 30239724199943) (lf 123709085524113) (lf 16712016089) (lf 123159932829786))) (node (node (lf 15944059559947) (lf 92487031319405306755432466) (lf 121510733373595) (lf 86871082516496)) (node (lf 100615985504407) (lf 4501284809600976371738) (lf 1908965) (lf 128653464518686)) (node (lf 121506572181645) (lf 13490512009) (lf 16175177937) (lf 12483076154)) (node (lf 1908905) (lf 133605361361107) (lf 4722929499901061333084) (lf 15436914790))) (node (node (lf 96217938927759) (lf 3825639445) (lf 68725718556701) (lf 9664692240)) (node (lf 101715094462613) (lf 12685107357) (lf 66528037642281) (lf 14630469667)) (node (lf 18144022470673) (lf 6241787981) (lf 16309313715) (lf 15436636262)) (node (lf 129205167022219) (lf 16443449557) (lf 8658067569) (lf 133056611369066))))) (node (node (node (node (node (lf 1335431) (lf 16107143280) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 52232641470487) (lf 3162371)) (node (lf 783713206245908618) (lf 12685090997) (lf 121510733455517) (lf 100065759117336)) (node (lf 972861642219094152) (lf 4228341807) (lf 8855486620552901755048) (lf 15704342563)) (node (lf 18143888220177) (lf 14832771277) (lf 68727597867093) (lf 16241279043))) (node (node (lf 11208351879) (lf 495430047025643534) (lf 53332287348761) (lf 3326265)) (node (lf 10134659219) (lf 12416639143) (lf 6376054863) (lf 95667980976156)) (node (lf 87421711769739) (lf 1646787) (lf 1941613) (lf 126455514972206)) (node (lf 1482915) (lf 62127843434569) (lf 1761463) (lf 1015886))) (node (node (lf 9597722763) (lf 1384593) (lf 9150593986187843240136) (lf 3211625)) (node (lf 954862087250813074) (lf 16711622837) (lf 63229100089443) (lf 95668115193886)) (node (lf 8043492070650799079562) (lf 98531217785703672605851654) (lf 7449960495) (lf 128655075131446)) (node (lf 100616656707719) (lf 1080987069898621072) (lf 8389615707) (lf 131956025983066))) (node (node (lf 112711552966797) (lf 102816619585683) (lf 120960977551514) (lf 13087408144)) (node (lf 118208171532435) (lf 103366643826858) (lf 495453140528414790) (lf 11677319203)) (node (lf 990895282651873420) (lf 14564270217) (lf 67627817787443) (lf 133053390143546)) (node (lf 32438747504683) (lf 8929188018558074372242) (lf 1056879) (lf 16242221170)))) (node (node (node (lf 1597579) (lf 12684992683) (lf 423386199232135190) (lf 3350935)) (node (lf 9731956877) (lf 16443220149) (lf 1008927827197329612) (lf 117657945423896)) (node (lf 972878684850651272) (lf 4228243487) (lf 59930565173323) (lf 16644333688)) (node (lf 10625756950164884619280) (lf 14832738445) (lf 1117027414004498644) (lf 1015875))) (node (node (lf 13356032135) (lf 11745419407) (lf 119311441764505) (lf 3227973)) (node (lf 12013723795) (lf 1515577) (lf 4722803383716721393744) (lf 10469621788)) (node (lf 120407060603027) (lf 1745097) (lf 68726792233005) (lf 136351119769646)) (node (lf 1482925) (lf 62127843434513) (lf 66528305946681) (lf 15369683030))) (node (node (lf 10403045515) (lf 1466419) (lf 1794139) (lf 3309941)) (node (lf 47830836387863) (lf 16711622809) (lf 8929260084949279064226) (lf 13087522846)) (node (lf 3394471143134332141588) (lf 5436416071) (lf 1974385) (lf 12214829110)) (node (lf 8486322021408760414342) (lf 63228026200147) (lf 8255332411) (lf 15369764960))) (node (node (lf 43431850270727) (lf 8929061901273753084066) (lf 53332555816989) (lf 123154966773776)) (node (lf 6715326495144419672198) (lf 1548349) (lf 15504007335) (lf 12482723875)) (node (lf 87421510402190) (lf 50033081294923) (lf 549502933931933746) (lf 1597518)) (node (lf 58827026554891) (lf 7852433491) (lf 1007711) (lf 1876092)))) (node (node (node (lf 1105927) (lf 1417357) (lf 14564384919) (lf 3195173)) (node (lf 14026940559) (lf 34638441930775) (lf 1008927826794610844) (lf 126454038577176)) (node (lf 50029859676187) (lf 614467) (lf 130307900334283) (lf 11677491246)) (node (lf 811043) (lf 4058707078566841499718) (lf 2040039) (lf 15033172046))) (node (node (lf 110511187370119) (lf 1433769) (lf 119311441666201) (lf 3162439)) (node (lf 14161436819) (lf 66524279136297) (lf 123709890961617) (lf 15369207836)) (node (lf 102815008776339) (lf 1876181) (lf 1067481769849749676) (lf 13087719478)) (node (lf 1368103) (lf 132506252353741) (lf 576527280542253112) (lf 133055269191766))) (node (node (lf 13624369291) (lf 63225878470707) (lf 4501428942383386017818) (lf 3219847)) (node (lf 100615582834835) (lf 4501284810151336230954) (lf 893029) (lf 123155906297886)) (node (lf 103914386186389) (lf 5436416009) (lf 576522882093219920) (lf 117660227125306)) (node (lf 1384615) (lf 63228026183699) (lf 114248065300118170422165562) (lf 133055940280416))) (node (node (lf 43433863667727) (lf 1482805) (lf 68725987057741) (lf 131951059927056)) (node (lf 3246879176145877778452) (lf 68723570745373) (lf 66528037642343) (lf 1335374)) (node (lf 10671538318) (lf 129207314768011) (lf 16443662547) (lf 15033983072)) (node (lf 102816082649227) (lf 14832804051) (lf 778303) (lf 136354877866086)))) (node (node (node (lf 10134560903) (lf 1433647) (lf 1777753) (lf 3309863)) (node (lf 936828446616682632) (lf 279253966913847318) (lf 6510338079) (lf 136349643374616)) (node (lf 32437673615371) (lf 1663171) (lf 129758144512170) (lf 119858445107246)) (node (lf 1859747) (lf 1712209) (lf 1990871) (lf 15704342606))) (node (node (lf 900812294652502150) (lf 1974447) (lf 136904298930377) (lf 3318163)) (node (lf 86321931657363) (lf 12416639145) (lf 15101296848) (lf 133051376877596)) (node (lf 120409073901723) (lf 56630151028807) (lf 7584211023) (lf 123157516910646)) (node (lf 56628540203047) (lf 132506252353681) (lf 16711884985) (lf 14630559834))) (node (node (lf 24740957921293) (lf 102816619602099) (lf 120410684874907) (lf 10939924496)) (node (lf 118208171548823) (lf 103916399648939) (lf 1941733) (lf 131951999451166)) (node (lf 121508719730837) (lf 14564335817) (lf 16175145169) (lf 15369453626)) (node (lf 12416524425) (lf 133605361377491) (lf 4722929499901061333052) (lf 15704342629))) (node (node (lf 96217938911371) (lf 7852204085) (lf 105181121517887267174711324) (lf 85772107743256)) (node (lf 119307280507029) (lf 12685058205) (lf 108807456308923179341512744) (lf 14631067738)) (node (lf 53328528793629) (lf 7315628109) (lf 16309182643) (lf 15704342595)) (node (lf 6862972516324592599178) (lf 14564368533) (lf 8658067553) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac29f849d072d 0x14f429f879c901f 0x204e1af83389023 0x20563f985410e4d) (w 0x205429e854b0e55 0x205e0388224902b 0x1a5a40cc1bf09d9 0x10ac34d481b8856)) (q (w 0x1f4240ec8050faa 0xba240dc7f71036 0x10dc19c481f8222 0x208e27b85b29043) (w 0x19ca412c49f0969 0x17e2413c7f3076a 0xc8c28e48298a7a 0x14c00a482b863e))) (q (q (w 0xe04409482d804a 0x20c60fc8230905f 0xb9a419c1bf0445 0x2b40ba483584d2) (w 0x7e4365483782ee 0x36c0bb48398d8e 0x20f627a85b29077 0x20fe1da818d0969)) (q (w 0x21062e885d30eb1 0x210e29d85430fe5 0x12d2422c1ed0449 0x9ac00a4847884a) (w 0xa2c2c94849833a 0x213627b84ea9097 0x17ec427c4f70b71 0x207e177881e90a3)))) (q (q (q (w 0x20ba429c28104d9 0x119425e84bf07ea 0xb140da485588ce 0x2166221810e90af) (w 0x5da42dc4410981 0x37c0b9485d81be 0x2186363871d10bf 0x5cc06e80df0e75)) (q (w 0x1dcc37d801490c7 0x10d406f810690cb 0x21a603f801490cf 0x21ae38987370dda) (w 0x1c443c888690e61 0x21b61dd84c090d3 0x1b52437c49f0965 0xc1436548718942))) (q (q (w 0x1d642e3876a90e7 0x1dd437f801490eb 0x1c443c880148dff 0x1c043bb801490ef) (w 0x1d4c378801490f3 0x21f610a830290f7 0x183c31a487f8626 0x215a440c61b064a)) (q (w 0x10bc41048578596 0x128c25387a8885f 0x1e5c24d87929043 0x127425387aa9107) (w 0x1e4a443c883110b 0x512444c6d10952 0x1b4a0a2c00f0026 0x222644484ab094e))))) (q (q (q (q (w 0x52381c7030029 0x1182445c139027a 0x52446c31f0642 0x412447c7370dda) (w 0x1d32448c2c101ba 0x224e39f873b084a 0x68431186570c2d 0xbe411b81b48c47)) (q (w 0x1d0c3768713112b 0x1c72376c2150e66 0x1d5c3d786fb112a 0x1c4442b4895842a) (w 0x6d244bc2fb0fde 0x1fbc38887310466 0xc2c11987149133 0x1bc43af873310ae))) (q (q (w 0x215e2e185e08de3 0x226644c82370e61 0x1bee3d786fb0369 0x6d244dc62b0649) (w 0x2262388c7ef0e22 0x1b4244ec74f0616 0x186a44fc6df0a7e 0x1192307c1a10c1e)) (q (w 0x1fc0ba461b8162 0x228e06a81729143 0x83417348a5826e 0x4fc0bc48a785f6) (w 0x1c840fb88789153 0x22b603f871a9157 0x4fc09d81370dfd 0x4ec03f8178915f)))) (q (q (q (w 0x4ec09b80149163 0x22d6265851e9167 0x5245bc13902e5 0x126c25948b98272) (w 0x22f62fd86e49177 0x216245fc3d108a5 0x17ec3ec4859859e 0x17f434d48c18bfe)) (q (w 0x57c06448c38d42 0x1f12462c28d0806 0x210642087630baa 0x2312463c40d0e39) (w 0x43425e88c9814e 0xc2438a48cb821e 0xc1c36548cd8d8e 0x322466c8cd061e))) (q (q (w 0xa34467c0a902ae 0x2244465817307fe 0x232e160831301ba 0x1ea2438c8710da5) (w 0x21c643884a9094a 0x234636f853b0db9 0x234e36d85490da1 0x23563fa83d10f85)) (q (w 0x1e9246bc5c30bf1 0x5246cc6e30956 0x32246dc6e90e32 0x2376054840302b2) (w 0x237e3c985490f61 0x23863b786f70029 0x238e37084c70db9 0x732472c30f044d)))))) (q (q (q (q (q (w 0x14f43fd41cd8332 0x97c17348e78a86 0x151c39548e985f2 0x14ec39448eb8ff6) (w 0x1cba475c8eb0a82 0x1f4a476c71d084a 0x1ef2477c7210a8e 0x23c635a87db08e2)) (q (w 0x23ce26f83890a71 0x16ec47ac1d905a1 0x16142db45bb8516 0x23e6068829e91ef) (w 0x23ee17a81ed05b5 0xb6247ec4290b6d 0x17bc2b748ff84ae 0x1f44481c4c71203))) (q (q (w 0x1f643ed85850fa6 0x241e2948512920b 0x1542484c13f02e5 0x1072485c52909ee) (w 0xe0c1bd490d87b6 0x1e54487c46508d2 0x244e02881749223 0x245618e83210839)) (q (w 0x1f0a48bc0e702e5 0x16da48cc73d037e 0x14a42ee491b8856 0x247e12b856e923b) (w 0x93c2b749218bde 0x127c24e86d09247 0x11a40958496924b 0xc84194832b111a)))) (q (q (q (w 0x4dc0b94927863e 0x24ae14383029253 0x24b607580e70029 0x1fd2497c4df0a6d) (w 0x1eda498c5a30b3e 0x24ce49887b10b3a 0x242e2f985e91215 0xb4249ac2f505b5)) (q (w 0xa1c17449378b4e 0x3ac45749398502 0x22da49dc17702ea 0xbd42f148b781ce) (w 0x24fe09f8174927b 0x17dc2f981ed0451 0xbb410782009283 0x128c3de494385d2))) (q (q (w 0x195430349458f2e 0x68400086150c0f 0x7a60f481ef128f 0x7be36b84ab0f2d) (w 0x1b42fb85f3044d 0x252e2c286e29293 0x243a4a6c92503dd 0x1ef443c813907c2)) (q (w 0x128c442807f0102 0x243e3bb87970e42 0x238409c83e11221 0x22b43ca871b0102) (w 0x12744418795124e 0x220e4a6890f0932 0x6fc441490f9292 0x101c14e4883921e))))) (q (q (q (q (w 0x101e2fb85ef0ae2 0x168c442c8850f2d 0x1e4a487c8830fa2 0x1e72488c49b093a) (w 0x243c488849d0b46 0x165c3dc48839106 0x24cc3dd87b10b0a 0x25262d38738921f)) (q (w 0x5ca4a7c49d1106 0x254e09c895181ca 0x127424d894f0f25 0x25562d38884929f) (w 0x220e441894f0e7e 0xbe44a7c3ff0191 0x255e1898105021a 0x1ee24acc3670079))) (q (q (w 0x1ec24adc7f70b46 0x256e4ad85970b32 0x1e944aec5850f4d 0x252e4a586e492bf) (w 0x25862ca85990f6d 0x2584404859f0f71 0x25962cf87a292c7 0x259e39d85a10f6d)) (q (w 0x259c2d3859f0e95 0x25a617a885692cf 0x5d24a4c9490f25 0x93c150496b8256) (w 0x246e15c891a92db 0xc4a4b7c5290bc5 0x16142b8497185de 0x17dc2f782da92e7)))) (q (q (q (w 0x17dc15c829e92eb 0x80e106820292ef 0x8c24bcc02b02ed 0x93c14e497b8406) (w 0x6640cd823092fb 0x1cba4bdc97b12ff 0x1e8a4c0c76903da 0x1ce24c1c7d7093a)) (q (w 0x1e924c2c73f093a 0x1f6a4c3c7d9093a 0x11924c4c7a7093a 0x246c346498b827e) (w 0x26362c285e9093a 0x21e44c7c05908d1 0x5e407580e70836 0x95c3ad813f05da))) (q (q (w 0x21744c68905049e 0x260c4c289871312 0x168c2cc85a71106 0x1e52441c8870b3e) (w 0x221e4a28499093a 0x221a482c5851201 0xbbc2f048839106 0x260e0df829e928b)) (q (w 0x16da4c2c88303dd 0x24944c249878572 0x95c16e48839106 0x8a24c2c5f70bde) (w 0x11ac2ee498d837e 0x264e29385e29323 0x17a423d82f50bc1 0x39c47049958bde))))))) (q (q (q (q (q (q (w 0x12740288173004a 0x263c00a4997924a 0x3ac073898f8836 0x2494493899702f2) (w 0x4443c988870336 0x79424d849d130a 0x265e0588172930b 0x266649289171221)) (q (w 0x1e74040898d0e35 0x5e40368051002a 0x79424e85f70be6 0x249c0cd89110b46) (w 0x263a4c6c999124a 0x24444cc898d01d6 0x263649289270336 0x12744c6813f0ea9))) (q (q (w 0x25244438985124a 0x24424a4c49b093a 0x25244b2c49d12ca 0x67c26d84ce9293) (w 0xf844c88464930b 0x147c29385ef0bd2 0x12742cc87a50b0a 0x24442d189851312)) (q (w 0x25242b18925124e 0x5ca4c6c9651106 0x127437b898d105a 0x24442d189850a4a) (w 0x25242b18925124e 0x24b40bc89651106 0x14941bb849d0dee 0x25942b185a3130a)))) (q (q (q (w 0x249c48888831292 0x265435746f7924a 0x1bdc09f812b0eaa 0x16644c487a50b0a) (w 0x2594492849d1222 0x20b623d85dc8def 0x149237bc6f7110d 0x23fa488c05500ae)) (q (w 0x177a492c5f70bde 0x167c44249278a4e 0x249637b89250fae 0x1cfa4a4c6f712a9) (w 0x1ad417a8949124a 0x1f6c09f812b0eb6 0x7bc08888870dee 0x24b40b941ef8dee))) (q (q (w 0x1e5c25586d70e02 0x249637b877703de 0x252602880530a49 0x168c2cf8985124a) (w 0x249637b87771106 0x101e12b8585080d 0x249637b89251109 0x1bdc0bc841b1109)) (q (w 0x221c0f78469124a 0x24b44424955929a 0x25340bc895506ee 0x1c0444381ef124a) (w 0x7be44186f70eee 0x10237bc2570535 0x1054018836703b6 0x10561da85568083))))) (q (q (q (q (w 0x1f62380c3690b81 0x1cea441c73f0b36 0x15ca442c59b0b32 0x154489457384ae) (w 0x165c2ca84ce910f 0x16842d284ce924b 0x25360df8226925b 0xae44aac0cd0539)) (q (w 0x10bc06c841c92cb 0x95c14e49898026 0x263e11f86de931b 0x127e390849f0d8d) (w 0x73a4c8c14108c9 0x265611881d70056 0x25ec4ccc0550461 0x267628185609337))) (q (q (w 0xbb214dc24f0535 0xc84234499f827e 0x1e3445c49a1863e 0x20447048b98f96) (w 0x13c3ca81390e36 0x250a4d1c17702e6 0x16e24a1c2ed0336 0x17a442749a58852)) (q (w 0x26a61ef8468934f 0xce24d5c5290aa9 0x120c23049ad8906 0x26c627b85b4935f) (w 0xfec19c49b38572 0x15840ee8508936b 0x17dc2f78934936f 0x10b42188338926b)))) (q (q (q (w 0x26ee21f83389373 0x13024dec5850ad9 0x26e420e49bf9372 0x270e1c184649383) (w 0x15844e2c5270bb9 0x27261c084be938f 0x26b249ac1ed1269 0x1d411249cb8902)) (q (w 0x273e0df84e8939b 0x154a4e8c2570ae1 0x6fc4bb49d389ee 0x27560fd823092ef) (w 0x15424ebc37708d1 0x86447949d98a52 0x1a2c341801491e7 0x1e6c25187c08d07))) (q (q (w 0x6ac0d7824c93b7 0x91c01f809e93bb 0x181c315403f80f2 0xc4a303c3250002) (w 0x18ae429826d0506 0x9461288255128d 0x164a12ac4f7139d 0xc040b04853851e)) (q (w 0x128c3e5406180c2 0xbf424a49cf8f4a 0x9562f9825493bf 0x23820d1c1a30029) (w 0xc4a4f0c6ff0946 0xeec19c48f591ea 0x279603c817493c7 0x279e39e84a30e71)))))) (q (q (q (q (q (w 0x27a634684a30d21 0x27ae26083870979 0x27b619683330896 0x20843ca84a10f25) (w 0x27be27b85569043 0x27c63d784a70f35 0x27ce47084a710c9 0xc4a440c8810341)) (q (w 0xebc2aa49f5842a 0x12fc1af84bc93ef 0x1dcc253876e93f3 0x1e7c25387b293f7) (w 0x1c6c253871c93fb 0x1ed425387a093ff 0x280e1b084c09403 0x28163d4811b0d61))) (q (q (w 0x281e38e84a10e3d 0x1332504c4710bc5 0xccc24944cd89b6 0xed425a44918922) (w 0x282e2ca872e8927 0x17bc2f284270961 0x1c4c0388662941b 0x28462f7840a941f)) (q (w 0x11a2509c46b0961 0xee425f49c39386 0x285e2ff85f8942b 0x133e2cf85a3099d) (w 0x28661b783730c0d 0xdea50dc11505b5 0x2876232846100ae 0xba229bc38d0a6d)))) (q (q (q (w 0x146c1764a1f827e 0x288e09f84691443 0x171429d85290a21 0xf4c1e586068a23) (w 0x110421d8338944b 0x26ee21c89ba944f 0x14da4f1c3b713c5 0x12d229bc5610432)) (q (w 0x5f433f4a29875a 0x75c1184a2b8cb2 0x28be2a685f8945b 0x1542518c8150bf1) (w 0x3442064a338756 0x103251bc685146b 0xe7c1cb4a398196 0x28f62fd87309477))) (q (q (w 0x1b1c51fc0d30819 0x290e2e387309483 0x10ac2584a458bf2 0x292623684b0948f) (w 0x1a9a525c1d70399 0xd042064a4d82fe 0x294623685dc949f 0x7fa529c47b0961)) (q (w 0x17e252ac8490426 0x29663938a578a92 0x1cc252dc46d0e61 0x2976521858314a2) (w 0xc9252fc2fd0625 0x17242fc46358c6a 0x121c52684b094c3 0xc343894a4d88d6))))) (q (q (q (q (w 0x299651f871294c7 0x2054533c4f709cd 0x149c5284a698e56 0x294639885c70b06) (w 0x2552534ca690e4d 0x171c2fc4955861a 0x14940288a5494d7 0x84c2924a558afa)) (q (w 0x128c2fc4a6d8a72 0x29c60fe884894df 0x149453783050e2a 0x168438987190b02) (w 0x29be2a48a6e94e7 0xc1438a88b305d9 0x15f428c8a6f14eb 0x171c51f86c714e6))) (q (q (w 0x29742d087130e62 0x149c38c86e911da 0x1c741a084a30a92 0x29be23886a694bb) (w 0x12f2539c54914cd 0x29a253bc3fd0802 0x1c945368a79898a 0x24440ba4a7b8666)) (q (w 0x149452a8a7103fe 0x128c5224a558b02 0x146453a8a718a92 0x28fc3638a550afa) (w 0x128c53b8a7b0a6a 0x2974390872f0682 0x1c642cf871d0b2a 0x1c4c393871f0e36)))) (q (q (q (w 0x29ca52ac6e90b42 0x1c943958a6d098a 0xf4c50c4a6d8666 0x152418685f894e7) (w 0x15742604a758946 0x295420f8a6d14fb 0x16543978a5d0e42 0x1c6c2cf871d0682)) (q (w 0x293252ac7270e3e 0x127c2cf859511da 0x118436384810e42 0x1ba452a84691116) (w 0xd041cb449f8e32 0xe7c38d8549149b 0x294439084b914ab 0x1c7c38e836d0e4e))) (q (q (w 0x10041fe859f140e 0x29b625e872094bb 0x152438d4a7f91da 0x2a0e02981749503) (w 0x1b1c38a88b31092 0x1c64374830d060a 0xae414e48b38e26 0x2a1e1cf8550950b)) (q (w 0x22cc5228a810e4d 0x1c7c5038a5d0b02 0x167c2d0849f0a2e 0x1ba44458a409167) (w 0xc14530488b8e32 0x16044248a458e2a 0x29fa52ec7190802 0x11944458a7f883e)))))))) (q (q (q (q (q (q (q (w 0x1cc44ff871d14ba 0xddc38d85490682 0x1654389871d1166 0x127c28b85a10b3e) (w 0xd0438d449f8e4e 0x1c52459ca691117 0x294438f4a5d94c2 0x2a06214898694a3)) (q (w 0x10041fe8a5114d9 0x1b1c06988c694a3 0x23b4522871d027e 0x1c741a085490e62) (w 0x28ec25c48c78e4e 0x15241a088c70e42 0x11941b6871b13fe 0xff42008a5108c2))) (q (q (w 0x1c742d087130e4e 0x1c6a463c5950b3e 0x13dc2a88a518756 0x1c9c293872b102a) (w 0x36c0b94a6d8e42 0x99412481b49513 0x2a3612586609517 0x11b438d84af075a)) (q (w 0x281c4768a6d0e62 0x1c842cf85950e5e 0x222c53d4a6d8e3e 0x1654397871d0e4e) (w 0x2a2c2c0488b8b3e 0x1a9a53dc7250dd2 0xbb417781291412 0x29ec2be851905ce)))) (q (q (q (w 0x28fc36385350a4e 0x1c4c39885c70682 0x28262cf871d0b42 0x282438a830514e1) (w 0x1c4c393888b0e36 0x281c38f88c70b42 0x74083488b8b3e 0x29d436380db02ee)) (q (w 0x1c6c2e384bd0806 0x107c21486850e62 0x168438987271116 0x127c2ca872f0e3a) (w 0xde4536859f0e3e 0x127c00183330e32 0x231e20f84bc9117 0x1b1c09f8a89146d))) (q (q (w 0x23b45228713147e 0x2902504c71d0e26 0x231c5228713027e 0x2824390848108ca) (w 0x27fc2a483410e62 0x1c4c38e888b0e36 0x127c2d0859f0b2a 0x282a24fc59d0e4e)) (q (w 0x127e24f888b947a 0x1032505c4330971 0x17f45194a45819e 0x28cc25f87209467) (w 0x1654397871b09ee 0xe342938727102a 0x1cc4299872b0712 0x1c9438c849f0672))))) (q (q (q (q (w 0x484229449f8b3a 0x29b61a084089467 0x12642284a718e36 0x1c5409f86c694eb) (w 0x2a262c1882294f7 0xc92545c1851519 0x29fc536462f8c5e 0x1c9c1c6871b13fe)) (q (w 0x11b453a4a7f8e3a 0x1494398836d0b8e 0x29d639285390426 0x29d43908a870971) (w 0xf741fa83f70e3e 0x205427b8a7f0672 0x149c38c87250e56 0x1c9c24f857b0792))) (q (q (w 0x1cbc51e859f0b3a 0x23b45384a758b2a 0x1022538c71d0e4e 0x1c8438d8341118e) (w 0xf741fb8a0714e2 0x1c7453a85330672 0x16742cf85950e4e 0x1c64392849f0792)) (q (w 0x29c623584ae893f 0x29d6182830d14f5 0x29ee1d5849b095d 0x26ba53fc11108a9) (w 0x18cc19249af86ea 0x171c25285f88c67 0x29a43974a87861a 0x13dc30085b2951b)))) (q (q (q (w 0x2a4630184ae951f 0x11a2549c0730735 0xd044074a958286 0x139a54bc36d0e36) (w 0x1152273c5490682 0x147254cc5d50236 0xc1438a4a9b94f2 0x2a7e0c584b0953b)) (q (w 0x147c28e805906f1 0x1b1a53cca791543 0x296c5484a6394c6 0x92412281b49523) (w 0x1c642278a789547 0x1c9c38d83410666 0x2a961a08a3e94f3 0x2a94363813f14b9))) (q (q (w 0x120423288c714ea 0x16843898a790e3e 0x127c39885950e5e 0x167c38e871b0a92) (w 0x29cc2294a798e4e 0x152427681c308aa 0x4a45374a738682 0xbe4174811114e6)) (q (w 0x13e41248245036a 0x1c5c182871509ce 0x1c9439186e90dce 0x2a1c36385c707d6) (w 0x17e4389871b0a92 0x171c55084c50afa 0x1cbc2d08719089e 0x152439883330b2a)))))) (q (q (q (q (q (w 0x139e2cf871d0e36 0x1204230836d072d 0x26dc1cf84e70e3e 0x1c6c2a4834114f2) (w 0x167c38e87270e4a 0x1302273c49f0b2a 0x2a4227cc4bf07f6 0x23b4395871b0756)) (q (w 0x1c842cf85950e5e 0xbf41744a6f89ce 0x2a4253cc12914e7 0x139c39088ed073e) (w 0x16544db859f0e5e 0x29be5378725093e 0x2a3254bca9708d1 0x167c38e83410b2a))) (q (q (w 0x282400a4a8d8e4e 0x160448880b30e62 0x1ba41a08a8d098a 0x1cac54b88150e32) (w 0x1c9c2cf871d0b2a 0x139c390871b0b42 0x1192546ca6f0e3e 0x2972538ca7514e2)) (q (w 0x15f455286c71446 0x1654476871f14e2 0x1684389859f0e3a 0x2bc0b94a5d8a92) (w 0x5436380b314e3 0x16425a8a091516 0x297428f851d0b02 0x23b42d087190dd2)))) (q (q (q (w 0xd042a4871f0b2a 0x1c6c393859f0e3a 0x2a344db839f0e62 0x1c94273872114de) (w 0x2a6a273c595093e 0x1c6c1a088c70706 0xe0c4e44a098e4e 0x297653484c50a3a)) (q (w 0x29a6393871b0682 0x127c53489e3136d 0x1654397859f0e3a 0x1c9438c84e70672) (w 0x296c53d871a94d3 0x22ca537c72b0e3a 0x1c7c1ba851d098a 0x22ce38e872714de))) (q (q (w 0xe1c2308a910e3d 0x22cc4db839f0702 0xce4534872111da 0x127c38c872509ce) (w 0x139e2ca872f0b3e 0x29dc19c8a091045 0x1c9c38c87250e56 0x160c2ca872f0e3a)) (q (w 0x127c2cf89ff09ce 0x22cc52a89b69167 0x165438e87270e4a 0x139c2ba851d06da) (w 0x22ce24f859f13fe 0xe0419c858d1545 0x23b4544872b136e 0x15d428e88b30e42))))) (q (q (q (q (w 0x1c6439286e909ce 0x16543978727093e 0x1cbc51e859f13fe 0x5da273c59d0b2a) (w 0x1c4a2bac173009e 0x1ba653a858d8586 0x1332459c3231309 0x67413944cd833e)) (q (w 0x163e270858e84e7 0x16421f2c32107c9 0x67c268459189c2 0x9c60ce827089a3) (w 0x7fa1f4c32107d1 0x66c10041ff8336 0xde618f83788403 0x73a1f3c32107cd))) (q (q (w 0x67413a41cf8332 0xd2e18e834a84eb 0x9b2137c19d04dd 0x1384425426d833a) (w 0x164e27085929097 0xdea102c19b0409 0xc7c417437b863e 0x141e26e8506905f)) (q (w 0x14e2285c4dd0a15 0x1374284453989be 0x24960cf89248a13 0x24b2101c19b0405) (w 0x1004429492d833e 0x133e0cf84ce90a7 0x13fa4c2c30b14e9 0x13642c544ff89aa)))) (q (q (q (w 0x9760ca825c8b17 0xf62298c4d70a61 0x6440e243d98632 0xd1e18a8346838b) (w 0x246a0cbc1970991 0x1fc4ea44c98c06 0x20fe302883e9237 0x2652378c2c10de1)) (q (w 0x1c3c45c497f92fe 0x18ae0ce862a9173 0x23ea4cac6050925 0xc1415048fb8b92) (w 0x2826186896493ab 0x1020c9c19303d1 0xc3414e4041882e 0x28f624d840c83d3))) (q (q (w 0x286a50cc3171431 0x12ac5144a1b8612 0x292624c8a489453 0x114a512c3191449) (w 0x12ac5494a558932 0x182e305800094d3 0x2306c60d0001 0x18540d040018c12)) (q (w 0x185630b81a08c13 0xc920d0c6190341 0x18c419246178c5a 0x175e32985d6864b) (w 0x18da30cc6550c81 0x19542eb462d8caa 0x632b80008baf 0x185a30ac6570c29))))))) (q (q (q (q (q (q (w 0x194431746178cae 0xc9632683248c5f 0x182a318c63f0c75 0x18fc319460b8c7e) (w 0x184631486108c67 0x189a309c6290c25 0x18a430646278c52 0x6660cc80148c1b)) (q (w 0x520d3c1a70029 0x66c00a419f833e 0x6760ce80148337 0x520d2c1a50029) (w 0x1c1400a46298d8a 0x18ee38680148c6f 0x5231fc70b0029 0x1c3c00a46418d4a))) (q (q (w 0x194638480148c9b 0x6d200ac65f0029 0x340da4007800e 0x4600881b4801b) (w 0x65a0dac6f30369 0x1c0a0cbc4d30636 0xc8c26644d38ef2 0x134626d84d08ca7)) (q (w 0x24b232ac3231249 0x138442946578646 0x133e19184ce89c3 0x6d20cfc323033d) (w 0x1b3c31441b58ef2 0x18de3be86368c53 0x18fa31dc7890c75 0x1ab4320463f8f0a)))) (q (q (q (w 0x19363c6864c8c83 0x52328c7810ca1 0xc1c47d40158cce 0x1a960c28a288cbf) (w 0x28fa356c5ff1491 0xfd425e46c58952 0x1c9438c833907ee 0x26dc52e46f389ce)) (q (w 0x147438d83810682 0x16542bd871d0e5e 0x1c9439386f30b3e 0x127e2ce84e7093e) (w 0x1cc2379c3711499 0x150c27b85510a52 0x1bca381c49f0e52 0x1c1638d86f38a86))) (q (q (w 0x8644974709873e 0x1632386c9b70e17 0x1c0c395458d860a 0x34003819c8e07) (w 0xe7c1db87028e1f 0x214e2e885f88e07 0x80247dc02501e1 0x207c229492580aa)) (q (w 0x29a4363481f8bc2 0x281c382871c925b 0x127c394871f0b3e 0x1c9419c84f9073e) (w 0x4a40b247058e32 0x1c14393492f85fa 0xf7424f8a1c8e0b 0x1c6439283390902))))) (q (q (q (q (w 0x28e40b947058e0a 0x1b1c20f8a7f1453 0x1684389830d13d6 0xdc423585d1140e) (w 0xd0424f87290e3e 0x167c38e87050e36 0x1c9c2a185f90e4e 0x1c7c2e8859f140e)) (q (w 0x12fa51cc49f0e52 0x1c743938a390e12 0x1ca438f859f140e 0x261442a449f893e) (w 0x28e638987250e32 0x12fc2ca87030e5d 0x1c14445849f0906 0x34c0f4449f8e4e))) (q (q (w 0x1c162a288528e07 0x1582429c5450bf1 0x214c394470b8e16 0x5d402381629117) (w 0x2c41f24a3f824e 0x29c14680c69493 0x29760b9816302ce 0x802537c48d1429)) (q (w 0x29de17d8a7580a2 0x29ee0ba82e905da 0x34008800711b5 0xb2c16282451513) (w 0x522546c7250626 0xdb41cc4a91800a 0x2a5e1c084609527 0x282224fc59d093d)))) (q (q (q (w 0xf5c50c4a9b849e 0x1c644e28aa087af 0x1cb439785850b9a 0x1c224e2c71f1166) (w 0x29ea384c71b0946 0x1b1c38a8a7f1246 0x169c389830d060a 0x1c141b887090e3a)) (q (w 0x11ac4e28729098e 0x127c39685850b9a 0x1c6c25187270e62 0xce4240871f0e5e) (w 0x16d2382c7190e4a 0x13e419c49238572 0x1c1638287190e4a 0x173455084c50ad9))) (q (q (w 0x11ac2ee85290e52 0x168c38e83d10b9a 0x1614382872b11e6 0x120438f872f0e62) (w 0x1cb438c87250672 0x1c9419c84f9093e 0x23f434249c58e32 0x25141898a8d055e)) (q (w 0x168c38e85850b9a 0x2516398871f08d6 0x271253fc2af0625 0x12043978705128a) (w 0x1cb438c87250672 0x1bcc3944705893e 0x1c7c38c871b1542 0xe7c2cc871d11e6)))))) (q (q (q (q (q (w 0x120439388b309f2 0x127c38c87250672 0x1bce38285970e0a 0x12043798599140d) (w 0x1c1438c87250672 0xb1c1668a888de7 0x14d42e089458e4a 0x1c243948aa10ab2)) (q (w 0x165c393871f0e32 0x12042cc871d09f2 0xfec37985971166 0x1c6439283390802) (w 0x1772379c49f0e0a 0x143e228856d0a1e 0x114a2b6c58d0e29 0x93c2b8458d8236))) (q (q (w 0x102a382c5cd103e 0x147240fc429019e 0x84c29c49c58a4e 0x2a8e37984bc940f) (w 0x17e2552c5cd0bf1 0x11c43984aa78a7e 0x169453687269553 0x2aae38d89870e26)) (q (w 0x107c55585850e61 0x1c741e8843b0d0a 0x1c643928339085a 0x1c9a555c49f0e5a) (w 0x261c2a487130b4a 0x2a8a556c5850bf2 0x1c9a555c72f1556 0x17e4557c5490b46)))) (q (q (q (w 0x29b61e88a6c9563 0x2a3a559c07b02ed 0xf242044ab58b0a 0xe7c526871a956f) (w 0x169439385f5097e 0x1c74230836d1472 0xce425e842d07ea 0x1c7c37987190e4a)) (q (w 0x2a9c3954a399556 0x1cc42e18aac949b 0x10ec555c6850e36 0xce451c8aa3083e) (w 0x1cb439787190e4a 0x14a42ef4a39893e 0x12f421689fe955b 0x1c6439283391472))) (q (q (w 0x11c44b446f38de6 0x14b429588809473 0x14b62d685568a57 0x16b618982150499) (w 0x14b62d9852d0b71 0xce437984391545 0x1cc2440c7190e4a 0x11c42294aa38b86)) (q (w 0x17345534ab9822e 0x2af64f588809577 0xbf455fc2c10625 0xc3446687131583) (w 0x76c1264ac382d6 0x232c1608313042a 0x14cc41e8560958b 0xd0c303483d8b0a))))) (q (q (q (q (w 0x2a263928a888687 0x1772563c1d509fd 0x82c2984ac98b0a 0x26da105c5dd10ae) (w 0x2a2c36345318b46 0x215c1778a8c9517 0x2aec39587310b0a 0x2b2e397842b0d0a)) (q (w 0x192c31783cf08a1 0xe441d283a10416 0x1cc425785850a8a 0x2aec39787170e46) (w 0x15ba105cacb154a 0x296c1054451832e 0x192e1628a888417 0x167452c4a5b8596))) (q (q (w 0x82e105872d1577 0x139a565c4cb0a39 0x1c9438c833907ba 0x2b3e0958464959b) (w 0x2b1e2d98ac70b6d 0x1c8c30bc6170c8e 0x161423b854f0e2e 0x11940958a8a8c8f)) (q (w 0x10241e488ed096a 0xe9419e88ed0e3a 0x23b438e846b0c8e 0x11ec353872f0e5a) (w 0x1c9c38f859d0e62 0x1cc2105c20b14ae 0x11fa105c20b08e6 0x293223fc62f0c7a)))) (q (q (q (w 0x161430b420b8416 0x14cc1ba851c8c2f 0x82e557820a8c5f 0x17e231ec2ff0019) (w 0xf34204420b8416 0xe4c1d283a10c2e 0x1c8c39884af0a92 0x1c742fc872f0e2e)) (q (w 0x1c9a105c20b154e 0x1cb42a483a58b3a 0x82e55885f90416 0x82e1058ab111d9) (w 0x119a30bc5851239 0x712323c14306ee 0x2a8c396461f8c3e 0xeac25a491d8416))) (q (q (w 0x2a2e2ce891c94af 0x2abe38a85c90e61 0x2992568c32f0b25 0x119409f86c70b42) (w 0x2a2c55787270682 0x82c38e88ed123a 0xd045148a4094cb 0x2a2c39385a10e26)) (q (w 0x125c09a871d11da 0x1ca4273832d065e 0x12b4532891d0b8a 0x82c39885c90e2a) (w 0x2a2c3938341156e 0x1c7a514c8ed0e3a 0x82e514820b1486 0x132c56583831541))))))))) (q (q (q (q (q (q (q (q (w 0x290614182709453 0x29961768a4385d6 0x82e105859f1239 0xbaa407c36d101d) (w 0xf9a48ec1fd0262 0x26bc545c467016a 0x2abe199848306ea 0x12e420f84411555)) (q (w 0xcbc392871913c6 0x1bcc3978a4d1557 0x1a9a379c20b0e42 0x1614235848512d2) (w 0x1bcc10587210e5e 0x1cb41058721155e 0x107c41e46f38e62 0x220439783b7157a))) (q (q (w 0x293441ec20b0e42 0x2ade4f184be92d3 0x1c8439889f912d1 0xb542f049698416) (w 0x25a4235857108a6 0x1c74379871f07a2 0x1cbc398872d0b0a 0xd9438542d59116)) (q (w 0x2aec16a87148de7 0x222c41e872c85ab 0x1c84555872e907b 0x271a4b4c72d0416) (w 0x16a24e3c3bb0a06 0x11741748a8904be 0x149c28e82450492 0x22cc42b85dd05de)))) (q (q (q (w 0x1c844b4846b138e 0x1cbc39685850416 0x97e16a8731107a 0xcbc3928719156d) (w 0x1c124b4c20b0e42 0x1c7c1e8896908d6 0x1cb42c2871d04be 0x1cc416a883d0e5e)) (q (w 0xd0451a425f9116 0x97e55d825e85ab 0x1c4c2ce82d50e4d 0x7d429c42d58b42) (w 0x97e12f8a4c8e0b 0x130420f8441146d 0x1684389849f0776 0x1c742ce87270682))) (q (q (w 0x1cc412f85c30e5a 0x147241ec20b0e42 0x43a382c5250e0a 0x222e189810d1192) (w 0xbaa464c13f1259 0x222a496c2fb03ea 0x10a4296496994b6 0x232449689690d0a)) (q (w 0xe7c1de83630cc2 0x1c844fc872f0982 0xb5434248c98416 0x13dc464841f0882) (w 0x1cbc2ce87270682 0x171439485ed0e3a 0x171c38f85c90e2a 0x97c2e1872d093e))))) (q (q (q (q (w 0x1cac10587210e62 0x10b425e420b907a 0x2ac4105425f956e 0x167c398872d0b86) (w 0xdec233420b8416 0x43c05380c885ab 0x11ec259483d821a 0x25a62cb8a589193)) (q (w 0x1c9a4e3c11105b1 0x25a41054a358b2e 0x1224243833892d3 0x14941c68a06890f) (w 0xeac2594a078a3a 0x29362cc871c946f 0x5d252cc2cf1115 0x2a8c4b44a5b80da))) (q (q (w 0xf2423049698e5a 0x11cc21084ae9547 0x111421e83389557 0xfec1c38812887b) (w 0x204e2998560888b 0x1192545ca8b08c1 0x2cc1384ab1825e 0x164255dc2e705d6)) (q (w 0xccc4404591851e 0xf3c1eb4abd865e 0xf5e4f18812879f 0x25a2409c46b0bc5) (w 0x1022105c20b0b2a 0x82c38d496987a2 0x2b4e10981fe8417 0x2b561da818b0965)))) (q (q (q (w 0x2b2256bc1db0079 0x161442b4ac98b86 0x2b6e161831295b3 0x11a21c1c3831369) (w 0x9b256ec3e30282 0xa3c189426d8506 0x2b862c9884b15bf 0x192a571c26b05d9)) (q (w 0x24c01e464b8486 0x2ac61f18ab095cb 0x102a573c59b0e25 0x192c3424ae987a2) (w 0x5c609281708c97 0x12fa575c585130d 0x17fc3984aed892a 0x1152578c72115df))) (q (q (w 0xbe438a4af388de 0x10cc536871c95eb 0x28d42fd872f083e 0x1cbc21f849f0e5a) (w 0x1c6c38f84c10bf6 0x28d6105873115e2 0x2a8439487091499 0x156428087271166)) (q (w 0x17ec39787190e3e 0x28d41dd83b7093e 0x1cc42fe872b15e2 0x14d455045018416) (w 0x1c242e08729128a 0x1c9c38e84bd0802 0x14042cb85990caa 0x28d44f183b70872)))))) (q (q (q (q (q (w 0x17f42fd872b0e5e 0x1c7c39287190e62 0xa72280c20b15e2 0x2bbc10545598196) (w 0x28d612b89d48e13 0x2ada526c3f51439 0x1cbc4dd84390906 0x1c642fe85fb0e56)) (q (w 0x1c2439087310e4a 0x1c82384c5010416 0x1c241058aef0982 0x278c24084bc95df) (w 0x17fc2fe87210e56 0x82c39287190e62 0x82e57787090a02 0x2b9a280c2f91511))) (q (q (w 0xbe4384c715060a 0x1a9c23d8a9e95cf 0x91c330870905fa 0x2bbe0c586a6953f) (w 0x17ac10a8a9f1511 0x82c573841f0e62 0x2b9e23d85e0953f 0x2a7e3908a9f0625)) (q (w 0x1a14121883f0cc1 0x1cac54f8945059e 0x215a54fc41f0e42 0x1c9a42bc6a708f6) (w 0xc1438985a51046 0x215c2f582fd0e2a 0xbbc10585eb0b0a 0x91c20a86609047)))) (q (q (q (w 0xc1438a82f91512 0x1684393871309ee 0x17ac411872d0b3a 0x107c10a820b0bea) (w 0x105639787210626 0x1caa274c4c509d1 0x90c3304415882a 0x1a1415e883f1512)) (q (w 0x82c1868ac30e26 0x40c0b4482383b2 0x12bc342846b10af 0x85c33083b5107e) (w 0x23da561ca890486 0x29e438a4af18bd6 0xaf41408713060a 0x17ac41186c71586))) (q (q (w 0x2b0e10581d9083e 0x107c10585eb0b71 0x192c3304af7855e 0x11ec258818b0312) (w 0x17ac0ec8ac30d4e 0x1c4a325c41f0416 0x1c545448305057e 0x2b0e14382fd0602)) (q (w 0xe9257cc5eb15b1 0x2be43968af709ee 0xbbc56186a708f6 0x1cbc20a820b0c96) (w 0x1c84398872b153e 0x10560ee850a874b 0x161c295464b86ca 0xc1457a45898b12))))) (q (q (q (q (w 0x166c0ee87131512 0x2a7e18982150b82 0x82c2f58a51095d 0x31c1fc846294a3) (w 0x9446d8a3f00a6 0x1c4c0b9895101ba 0x2334182896b0256 0x1a9c17e82ff0e2a)) (q (w 0x11ac236847b0e3e 0x19841da84b29587 0x2a24353824702fe 0x1b1c46682f905fa) (w 0xc4c56182150bd6 0xbf45774af58416 0x19841da87090966 0x2a7c1478a89048e))) (q (q (w 0x82c18982150bd6 0x76c04985ac8e13 0x37c54fc10d02ee 0x1cbc476842b0d0a) (w 0x2b0c5288af50e12 0x1cc4395820b0626 0x2512384c3a50e42 0x59a2b6c56d05f6)) (q (w 0x1ba64a286e9042e 0x59c10b808f0499 0x208c363812b12d6 0x2b0c38f86a703b2) (w 0x2944235846d08f6 0x12ca411c72b0416 0x1a1433083b5031a 0x17ac4a282cf0486)))) (q (q (q (w 0xfe40644a518416 0xa400e841d020e 0x5dc094813b11b6 0x1b1c06f8861114a) (w 0x1c4c182830d0e2a 0x109434282c50582 0x1b1e39788ed0856 0x11ec38f86e90d4d)) (q (w 0x15b4528846b08da 0x1cac10588230d8e 0xe9439087310e12 0x1b1e236874e874b) (w 0x1cf2374ca1308cd 0x17242e38733027e 0x208e0f282248e13 0x1a1a430c53f0e71))) (q (q (w 0x62c35448ed81be 0x29460fc82ec9427 0x1d34449842b11d9 0x132c29248ed895a) (w 0x13ec27e852a8997 0x26ae29d89aa9587 0x1cca577c1fd05d9 0x17144b74af58b92)) (q (w 0x47408f860c92df 0x12342458338823b 0x2bde09f84688c1b 0xbac57dc28305d9) (w 0x44006888e95fb 0x4d41754aff8e86 0x14fc11f87489603 0x1c4a581c54d0e26))))))) (q (q (q (q (q (q (w 0x2c0c39c4b05847e 0x29562378a549607 0x158257fc00715fd 0x1b1c39e4b078b7a) (w 0x218643087488d8f 0x1c4a584c1f905d5 0x73c1184b0b8a82 0xfec4d64b0d945a)) (q (w 0x2c3e2cb8744935b 0x2c4621c83d71375 0x1192589c12902e9 0x292258ac3fb07ea) (w 0x23dc3a74a4987ea 0x13342c085a8962f 0x2c6e13282e69633 0x223a58ec4710e9d))) (q (q (w 0xde258fc13b026e 0x2c86292851f070a 0x1126224832f0899 0xc4a226c74315fd) (w 0x2c8e17f8aff858a 0xc4a592c26b05d1 0x22143a64b2785fe 0x1132594c42b084e)) (q (w 0x73a595c30105fe 0xbe422644f189e2 0x2cc1734b2d85f6 0x86c0344b2f85d6) (w 0x1d2a10dc16302ca 0xebc3314b318b3a 0xdc422a4b338e92 0xb14165844c966b)))) (q (q (q (w 0x152451d84be966f 0x17242c54a3b8682 0x9e4310864f04ba 0x9e60c586a284bb) (w 0x6722c5c1b7044d 0x21e2310c0af004a 0x2bc0ce464f81d6 0x2cee26384ec9673)) (q (w 0x11a259ec1f714c9 0x161426444198832 0x66c0cc8230967f 0x3ac07386fe8333) (w 0x2d0e2ae88f29683 0x14725a2c0eb02ed 0x1a0a569c52515a6 0x5d25a3c68f01ce))) (q (q (w 0x6ec4a34b49827a 0x149c29041c18382 0x13aa5a6c36d1697 0x7b416b44eb837e) (w 0x2d4610e8538969f 0x2d4e09c80b102f1 0x2d5607480e510c9 0x2a541f383f708cd)) (q (w 0xc00580f096af 0x2d6e2148a8e96b3 0x1f425aec3f707cd 0x1b41134b5f837e) (w 0x1f242c287cc96c3 0x2d96141827296c7 0x251a5b3c12702e9 0x149202ec05d00be))))) (q (q (q (q (w 0x29a21c2c51f070a 0x1dc32e4947875e 0x1c43344b6980ea 0xe6a5b4cb690da2) (w 0xebc2ab4b6b8682 0xc3c18586c896db 0x2d7e5af873e96df 0x102a52bc60514ad)) (q (w 0x120c2334b7181a6 0x4a40b94b7386ea 0x2dde29a851e96eb 0xbaa5bcc5fd0aa1) (w 0x2d461c2851f16a2 0x2bce2fb85f115e5 0x2dee399859b0ed1 0x18ea5bec23d0cf1))) (q (q (w 0x2dfe3f3800d000e 0x2e0611b8233000d 0x2e0e11b82330e1d 0x1d7c006800710f5) (w 0x2e1e182887a970b 0x36c5c4c08102ed 0x2e1e5c3888e9717 0x2e363ac83050e79)) (q (w 0x228a439c8730d91 0xc2c54e4b8f8272 0x17dc2f88454953b 0xbec1858a889723) (w 0xc243994b93965a 0x445c24b95861a 0x2cdc1198712972f 0x2e661608305060e)))) (q (q (q (w 0x4dc0b7822d165d 0x6741724b9b81aa 0x2e2c0ba822d00fe 0xb9a5cecb9b036a) (w 0x2e7e09d819b033a 0x2e7a579c37115e5 0x6d45cd8b9d1716 0x443144b9b8466)) (q (w 0x2e6c36c8b81001a 0xb04119844d061a 0x1bc418882cb058a 0x2dbc5314b9b9732) (w 0x74220810694c7 0x2af40bb849f0192 0xb9c13883a501b6 0xbac09d812911b6))) (q (q (w 0x2a3453185f70bd6 0x2a36544820d165e 0x1d1a5b7c9ef0e89 0x2e441b683710a42) (w 0x1aa458e87390616 0x44409f81290e7a 0x2cdc106821905d6 0x2e6c5318a8d0616)) (q (w 0xb041888b990de2 0xbaa378c2cb058a 0x2e544394a8d8276 0x15c61e885709733) (w 0x2e6e22d83f707d1 0x1b64003800d0c51 0x2e7e4d886da973b 0x2e725d0c3af1355)))))) (q (q (q (q (q (w 0xb9a5cec6d90022 0x17ac4d84ba3854a 0x2e9e2f58ba0974b 0x2ea606a813702f1) (w 0x2eae03f8081034d 0x12ca5d6c0dd02e5 0x8741734baf875a 0x7d432b82a50a3e)) (q (w 0x2ece2388af89763 0xb9a274c4f709d1 0xfdc1f24bb5850e 0x11a44e1837a976f) (w 0x2ee601b810686f7 0x2eee11881f312f5 0xbaa5dec08102f1 0x2ed25dfc1f1042a))) (q (q (w 0xed43d04bb58502 0x11bc3614bc1875a 0x4dc43c4bc388da 0xe6a5e2c75b0276) (w 0x2f262fb8bc78bea 0x6243424bcb8682 0x17c452a4bcd8d4e 0x2f3e38f86a714ab)) (q (w 0x2f462fb85f108a5 0x2f4e360842b0cfd 0x5e25eac3af0735 0x2e1a5ebc07f1332) (w 0x11325ecc08100fe 0x1d7a5c2cb85060a 0x2f6e008844d060a 0x73a41fc42b107d)))) (q (q (q (w 0x1540ec82310b46 0x5d407380eb170e 0x169c183871302ee 0x17ac5b741cf860a) (w 0x1d241d785a30bea 0x1ce42cc874d047e 0x1c4c0e7807d0cc6 0x73e2d38305060e)) (q (w 0x1daa5b7c23705a1 0x17ac2cf876711ee 0x16643b4842b055e 0x2f7637881cf0d12) (w 0x16dc2c2859f0ecd 0x16640e78769055e 0x2f7e0e7876b0bd6 0x13dc5f0c5a30ec1))) (q (q (w 0x266e4cd817497c7 0x2e1c5f2c05512fd 0x5dc0ba80e701d6 0x142c3258a0297cf) (w 0x155a0f0c1e1047e 0xe7c2fa85eb17c6 0x73c2cc87690982 0x192e09289168a17)) (q (w 0x1d92501c59916dd 0x1ccc54e823f0a16 0x1d6c2d38bdf083e 0x5a20e7c1cf17ba) (w 0x142e24684bf0716 0x3ac09d823d0029 0x73c0bb817501ce 0x245e09b891696df))))) (q (q (q (q (w 0x20403e807f0029 0x73c48b8b6f17bb 0x2f7e579866896df 0x2f8e35b8af30f9d) (w 0xdea5f4c0eb1779 0x2fa40cd8beb87c2 0x7e40fb813f1342 0xb1c166800697d3)) (q (w 0x22ac20b84c097db 0xca43b78af30786 0x1944320823f064e 0x2d0408881290336) (w 0x8b40bb817501d6 0x7dc0fc8be9122e 0x2dbc045821f039e 0x22ac5da8a029157))) (q (q (w 0x22ae0e785a70de2 0x24e4176859f04e1 0x2d0609f82ea9407 0xb0c226830b1289) (w 0x1cf24a2c2cd058e 0x66a5b7c71f0616 0xc2c4474be980b2 0xc2c39f48db91b6)) (q (w 0x11ec5234bef8e42 0x1acc23d87cc948f 0x2bcc3ff4bc39786 0x1e8a5f8c7a50d82) (w 0x161433c495d92ba 0x17ac2db4bf38cfa 0x2fde2158af097eb 0x236a5fcc41f0b6d)))) (q (q (q (w 0x1441754bfb8b4e 0x24da5fec13b02ea 0x1bc45da893783b2 0x1aa25ffc1cf0b32) (w 0x2fbc5e7830b14aa 0xf242088b9b097a 0x169c5b7859f0222 0x1d3c578896694ab)) (q (w 0x1cb2578c2af0e9a 0x1a14398872f167e 0x2bc63788af10616 0x10c44dc850907ad) (w 0x107c5788bef085a 0x168c0d98a55083a 0x1bc449b85a70b3e 0x93410081d9080a))) (q (q (w 0x22ac5ff81d9041a 0x2400189170b32 0x4fc0bb802900f6 0x73c07581730252) (w 0xe94218849e926f 0x1cbc5d9872c94ab 0x1252578c6a70e62 0x280a59fc4bd13d6)) (q (w 0x5cc076817500a2 0x22ac49b8bfb0276 0x1d2a49bc1cf122e 0x1aa43a6874f1766) (w 0xb92501caf10616 0x17ac5754bb38502 0x2f342584aeb8852 0xcbc59f8bef179b)))))))) (q (q (q (q (q (q (q (w 0x11c42fb85eb09ce 0x2bac39684290d4e 0x1a14398872f0e26 0x2af45f74bfb96de) (w 0x2fec1e483e5179e 0x1d2a1f2c5eb0e3a 0xf442c0872d0616 0xc2c3954bcf8792)) (q (w 0xc2c38e4bfb8e92 0x28ec2244bff8e76 0xd3424a8a1907ca 0x1c9c38d832d065e) (w 0x146c3968acb09ce 0xf441e583d30a32 0x2ffc2fb83c9179e 0xf96373872316de))) (q (q (w 0x1a9c1f28aa917a1 0x293c39c43e596de 0x146c3a58acb0e8a 0x2f445e783d10a32) (w 0x1aa43a68429163a 0x8041f2830b0d0e 0x2d640658bff0bee 0x4fc5b781290222)) (q (w 0xf9605680f1002e 0xb9a224c3d117a1 0xa2c163893907ca 0x24dc37881af0502) (w 0x1a9c2388bd087cb 0x28ee39881110252 0x2f3e0ba862105c9 0x18860ba862105d1)))) (q (q (q (w 0x2af424f843f167d 0xb445448245074a 0x1bc42fb85eb03b2 0x8345444c01889e) (w 0x300413882e703b2 0x2d6431080ad0252 0x1c6437883e5126e 0x2dbc09f86209803)) (q (w 0x1bc45ac87191802 0x1d41cd4c01926e 0x17d41a083af1807 0x16541384c058bee) (w 0x2f3c17380ad180f 0x764168844d041a 0xf94600830b0e6e 0xf9649b86f116b2))) (q (q (w 0x1d225e7c3410e71 0x17dc2fa824517aa 0x17d41d4839a97ab 0x289420443a98bee) (w 0xea45c8837306de 0x2fb43a68b1d0852 0x1a1c2fb834117aa 0x1d0437587430de2)) (q (w 0x2c7422943a9802e 0x1d142ce874b07a2 0x2ffc2fb85f10752 0x1aa458f8111126e) (w 0x298c09f873d0252 0x1b403d87390cc6 0x298c58f83e502ee 0x213c3a443a98622))))) (q (q (q (q (w 0x280c2ce87450492 0xbf417782af0bd6 0x25143a68429165a 0xea40b983e505f6) (w 0x24dc5ff86f10d0e 0x16043a54a0394c6 0x11ac270851b15f2 0x264423482ed14f6)) (q (w 0x2c43a68a0316de 0x3c459c874f128a 0xf9401282ef05f6 0xea40b9817516b2) (w 0x1cdc3788a63126e 0x17ac2138bcc8753 0x2ffc37886850bee 0xea41858129126e))) (q (q (w 0x12544fc494594c6 0x2614094849f065a 0xea418585eb157a 0x11243964a0394c6) (w 0x44449b8bff1406 0xea44c28b6f0616 0x2aa4531894517de 0x26140948b6f0d4e)) (q (w 0x11261d4830b14c6 0x92424a89f90749 0x29ec273832d065e 0x2ce454480b115e2) (w 0xbf417d82f901e2 0xf9401282ef0ada 0x17dc0b9817516b2 0xc2c38c8a63126e)))) (q (q (q (w 0x113c22486f10752 0x2be42c0872c89cf 0x2644511846b09c2 0x1cbc39880b114f6) (w 0xbbc2b680f11672 0x5d45ac83e5004a 0x1124273871f02e6 0x24dc1d4830b0e32)) (q (w 0x29921d4ca630de2 0x2121f2c8db00a2 0xf940058449848e 0x298c0b98175004a) (w 0x139e17c82fb1512 0x2b342c0859515a1 0x2b8c4e18a7b0a36 0x5cc058826b15ba))) (q (q (w 0xbb42bf8a948adb 0x236c0288053128b 0x9417c84e70ada 0x139e531817302ea) (w 0xf922b6cbfd0c41 0x2c0288053128a 0x298c0b98175004a 0xc2c5968247010a)) (q (w 0x2684012856d09ce 0xf96531817302ea 0x139e2fa85eb0aad 0x1124310c2f91725) (w 0x298c46d80130ada 0x298a4a2ca6302e6 0x298a4a2c94502ea 0x940ba498582e6)))))) (q (q (q (q (q (w 0x259a4c2ca63130a 0x16743a28c050ac6 0x198c39c82ed04e2 0x1445fd800b0e26) (w 0x1884124824702ea 0x298c4c2894505f2 0x295422080f09323 0x2cfc1768271093e)) (q (w 0x264418583a5157a 0x17ac124817500a2 0x2c1f28a630bee 0xbe417e8985128a) (w 0x5cc1d483130c42 0x28944b343e594c6 0xdcc3a086eb079e 0x17c4229873906de))) (q (q (w 0x1d124a2cb910bee 0xcf419f8bff0b46 0x11c41d789450736 0x17d435486630e72) (w 0x5dc0368bfb0bee 0xcc046433f94c6 0x29545ff4033875e 0x17dc1e78a250e5a)) (q (w 0xdbc1b986e70e46 0x1a140c3803308a6 0x32459f8b91020a 0x198438d8471157a) (w 0xcfc18586a7074a 0x17c42f5817700da 0x5c5b78a630bee 0x2e42046cbfb113a)))) (q (q (q (w 0x11c41e983cb1432 0x1c8c37386a71476 0x4fc5b781290222 0x4ec09b88db002e) (w 0x114a19fca6307ca 0x2e441b9836f144a 0x1bac3a086a908e2 0x17dc2f8833f0616)) (q (w 0x3ac5ff889d002e 0x9241238b6f011a 0x4fc17c862103b6 0x236c1d481110252) (w 0x298c1f2813b026e 0xdbe03a8662867f 0xdce330830b0cc5 0xf2e39c830b0e35))) (q (q (w 0x1aa434381870065 0x1cb2019c30b00ea 0xe9451d849f07a2 0x17dc19f834d0066) (w 0x3ac5ff80db17f6 0x76c1248b6f011a 0x444094813f05f2 0xf9409d813711b6)) (q (w 0xea4123837314c6 0x412019c3cb0c42 0x36c01a810d129e 0xea40198312811b) (w 0xcfe17c83128067 0x7e434c8b350d19 0x1a8401584710462 0x44409f86910cfe))))) (q (q (q (q (w 0x17c40ba8b8b02ee 0xdce01980810bee 0x1bc41d4c6ed0625 0x87c16983cb8d0e) (w 0xcfc5c043cf8066 0xc3434086f10db2 0xdce0198373079e 0x8cc1e7c33f1739)) (q (w 0xcc34086f1046e 0xf4c18683ca87a7 0xf2e019821f05a6 0x5d21e9c1db0209) (w 0x6d40cc43e58276 0xc4c11b823305f2 0x2ea424fc03307ca 0x67417646218de2))) (q (q (w 0xc4c17c81b50dcf 0x1fc1198237045a 0x1c8e5d388688ddb 0x8b431f8b210ca2) (w 0x2384376813f047e 0x1bc410f8bdd033e 0x1884452803300fe 0xbe413182e48c43)) (q (w 0x8b411982370022 0x1a0c34a813705cb 0xf2c310803300fe 0x4dc0ba486986e6) (w 0x18841f28682913b 0x227443483730796 0x1a0a1b9c3cb10d2 0x5d4040807f05ca)))) (q (q (q (w 0x1a5418686810252 0xb961b980330d0e 0xf2e5ce830d0899 0xb943788a5f06e5) (w 0x5941c7806885cb 0x8b4175437382c2 0xcc09482fd02ea 0x18860fc8b2087cb)) (q (w 0x5cc07888ab0dd9 0xb9407a80330102 0x25e441846ed82ea 0x236e5da831290d3) (w 0x7e4292494585f2 0x25e64a28b80929f 0x2c82434c08110d1 0x21a60fc8869033e))) (q (q (w 0xf244c2c59d1631 0x11c45758bd10ffa 0x16ec5f687ff1002 0x1e043a380f50626) (w 0xb8c17287b30fc2 0x3ac4bc81f105c2 0x1f843e2808102ee 0xcc43486bb0ca2)) (q (w 0x4fc09d811107ca 0x2e843ed45bb8dda 0x17ac3cb87d50cde 0x155429487cc90d3) (w 0x19b43e38795075e 0x17d42f589f692f3 0x167426884f29323 0x7843d388510f3a))))))) (q (q (q (q (q (q (w 0x26544c887970f4a 0xabc019850d0bee 0x13cc2d449918626 0xf2422b44d189a2) (w 0x784268859d1632 0x1e9c1b88af30fb6 0x17c44c885290d86 0xc4c28680330bee)) (q (w 0x2cfc19783c29323 0x2fc24e1c9ed0982 0x29244c249f78856 0x3d40f089c309a2) (w 0xcc11f823d05ca 0x2bcc3ea41e18626 0x2642268c6bd0f42 0x1434172818d13ee))) (q (q (w 0x8fc11e84d110d2 0x2f7c33744d18066 0x25e40f084d10cb6 0x17ac0bb802d0056) (w 0x4fc08883e50bea 0x242dd850d0dda 0x24dc11f823d0102 0xa2c140823317da)) (q (w 0xcc5c082f90626 0x7860688a3c805b 0x2bb2268cbe30f35 0xcdc3e084d10786) (w 0x8fc0168331066a 0x4fc08883e5047a 0xb601985bb0dda 0x5b407888ab093d)))) (q (q (q (w 0xb417280f50066 0x1c8c47043e58dda 0x8fc00a863f02ee 0x16ec019821f047a) (w 0xf94376813b005a 0x12fa1f2c89d005b 0x265c1bd449f8716 0xcbc24a44d18016)) (q (w 0x2f0c47845bb865a 0x1c8e2dd89f88ddb 0x21a619c83c309f1 0xf96019822d07c9) (w 0x4dc1f28a7105d9 0xc3436f402d805a 0x131428943e58e92 0x17c42f585de913b))) (q (q (w 0x167426648ab8a52 0x2d4597858103f2 0xdca266c013164a 0x1b6a478c00b025a) (w 0x10a427b86d30b46 0x1b844a585b70b6a 0xb1c14586e3099a 0xc4c13182f9055e)) (q (w 0x8fc1f282e50bd6 0x8cc11b83cb05f2 0x17724bcc02d0066 0x1d1c39e8529163a) (w 0x2cbc17481f90282 0x1d3c2c285f10bd6 0x23c43a586a9061a 0xa2c144874d099a))))) (q (q (q (q (w 0x98c17c83e5058e 0x8dc1e58979061a 0xb411e8233047e 0x25e418683a90066) (w 0x1336019821f05a6 0xcc10f82d30751 0xebc39c43a9861a 0x14a42fa85eb0aaa)) (q (w 0x198c5da81f90e8e 0xcc11f83e5047a 0x11ac46348f1805a 0xc34478874e918f) (w 0x17ac52343a98752 0x8dc1e548f18bee 0xb401983a90466 0x167c22d8bb68753))) (q (q (w 0x1b8444e89798b02 0x17c42f5846b0c2e 0x227636e85290bea 0x27e402089ed0785) (w 0x24e444e84bd097e 0x1b5c145828101ea 0xb9416386e3107e 0x66c115822d0bee)) (q (w 0x7940fb86cf099a 0xf2c17c83130dca 0x8fc1f28233046e 0xea4019823d0cba) (w 0xc4c14082e7005a 0x8cc11b83cb05f2 0xb9a020c02d0066 0xc4c14080411072)))) (q (q (q (w 0xbe41d4821f05a6 0xcc11982370796 0xef419c402d805a 0x7cc5bb40338772) (w 0xddc09984668083 0x8ae2a0855683e7 0xa2e1e2832d078d 0x1b942e389cb0da9)) (q (w 0x1632172c6d90d9e 0x238c2b743c58baa 0xf2e1e883c4878f 0x27621f2c13508c9) (w 0x15042fc44cd8bfa 0x20fe2cd86e28b1b 0x227636585c90dc9 0x20324c8c5fd1559))) (q (q (w 0x230646087db0c06 0x1a224cbc6f10211 0x1c724e1c7690852 0x166c2d3872f0852) (w 0x27de38989d98d0a 0xe7c3fb8b6b0f49 0x5dc26085a500da 0x10a43ec874d0dc6)) (q (w 0xe6a501c41f084e 0x1a342608341073e 0x109403686970d26 0x1a1c34f81770b4a) (w 0xc2420f8a030d02 0x169c3474a03860a 0x2d0c5504a258d0e 0x1ea45c883710f66)))))) (q (q (q (q (w 0x44443287930272 0x5dc0b9808100fe 0x28ee23585a70ee6 0x291e48d807f1335) (w 0x12f451d82ab16aa 0x10ac3d589eb0982 0x169436987b91166 0xf0a51dc41f0b4e)) (q (w 0x8fc45b8b2b0e46 0xc4c5ec807d046e 0x1cfc4f584c117ce 0x2e6459485a3039e) (w 0x158c5128a3b0e76 0x1a1a0e7c41f12ce 0x1932512c74d0852 0x39407482ab148e))) (q (q (w 0x17d421486e31406 0x27dc0e78a250bee 0xc141698309060e 0xaac52386829477) (w 0x1a0450180e501d2 0xb4c0e78a251476 0x27dc18485f70bea 0x281a0e7c307060a)) (q (w 0xc4c595814908ba 0x266c5f68237047e 0x2b40cc802b1776 0x16640bb817516b2) (w 0x1d0c2ca85971166 0x1ce24cdc59b0e6e 0xe7c4cd806d16d6 0x2ca439f84c1097a)))) (q (w 0x22143a286871732 0x27dc0e785970b36 0x17dc2fa82d3083e 0x1a4a0e7c305060e) (w 0x4cdc4250852 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(22,12550848575),(25,8412728724089973784721),(31,515043508500448168123758108806),(32,1085496717980590253),(46,16616688715103144019930474951534026758),(48,779209057533853835),(70,455616342354618254502495666311),(142,123615100291544634567647238),(162,878304192523108507),(184,716158662482223246),(201,2170465435547780508135207559380998),(203,194620672491619),(204,7158124910807975280774),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,14905419600110310195234),(209,873791246241448070),(210,873793445264703622),(211,873797843311214726),(218,107214464712872),(224,17115838850114959986196219847254360074),(226,10847144907794660253702),(230,1035923583082487942),(231,83568856916027),(240,3579064714900315496473),(244,252231819058208790),(247,1835103),(249,1058466873409249419),(255,837765199746654346),(256,1053937981860438154),(257,128655344099466),(258,1053944579064422538),(261,95663820357678),(269,66498447057536491931697290),(277,576522881690370095),(296,16616688732438838669006218255830958086),(298,36574175471427834958241839),(302,122106046207103513397714962),(303,8892357587952868188354),(310,851282596369686674),(311,1089973376620331187),(312,1089971177462849682),(313,1089973376486105234),(314,1089973376620322962),(316,5829873742162616893457),(325,131956429430928),(333,806178421918326822),(362,8634067138824306376842),(370,8302030238648714092574),(402,14794739153262386675778),(415,12550865077),(417,136127403826747570550662301185919206703114),(419,12027736546106405347334),(421,126457260597382),(439,6715263404610951700495),(441,56825859908998741122744458),(444,119860459298954),(445,1053962723422060682),(449,8412710712439840768194),(450,129207784546474),(466,1080987067548942382),(468,102816551526431),(482,3468402267056396263453),(483,4908922527779161203376510739038238),(485,34760085716187645504610333),(487,6899911040468084047902),(489,828755250437603476),(491,596758131887771846590951170242),(492,12470512453668838203410),(498,990912328639144093),(499,1089988771796639890),(500,1089990970819895442),(515,309521584070567438007828676663),(522,136355549880520),(524,8080642289268698595479),(535,8412692696941886718105),(542,9187505488733100589209),(546,1026942225639678146),(548,783719253492711558),(550,819754099772031030),(552,106994436563929452900040754),(575,2515266406971510306941989988876316),(579,8412710713539151020189),(584,123160135155868),(585,38689795628729638756548625),(591,123709823754381),(612,544999333096251417),(613,1094503917571096746),(614,4612194985665601798224),(615,15302680791),(616,1053962719999508627),(617,125903880405126),(624,136355885326525),(627,62129386946623),(628,8375366807148838051878),(629,4058752127206894788655),(632,896316392680513670),(636,15101239504),(639,13282160193960348811304),(640,6973711528661584511022),(643,1080992019110232232),(644,1117020816129196200),(645,1013422628717961364),(647,21270183535851543102898591488895836242),(648,563012083009732682),(661,20771479616325677961960456857401491490),(662,38690090848701209314525264),(664,74962293209725407650775240),(667,8892384613399460028624),(668,131957301805228),(684,680077632351952946),(694,7158183480144260448407),(696,4501528034769931788338),(697,4501523521823851372599),(698,10671538315),(708,20771641895413477735266988153133924386),(709,752161615071535118),(710,4722915984152900124719),(711,136355885498580),(712,134706416484541),(713,136355885252788),(726,1080965077316993168),(733,121510666248348),(747,117572611304058400652607546),(771,2028448957264014187361744988487686),(772,14315123789751604543522),(773,14942159955973048975366),(774,8412728729037172129949),(775,15089887040847405711394),(776,3350805),(777,3350817),(778,14499591230488700059682),(779,316950433490470860305430569052),(780,3187043),(781,990912324880752787),(783,14905428604010761609222),(784,8670987648018593210506),(785,11548112178695171801122),(787,3350841),(788,711649014735487006),(789,102266796662930),(790,3187015),(791,1085496717980950733),(792,3318099),(793,14942313105852063088706),(794,15052993570294320398402),(795,1035908187906162790),(797,1089951383434608754),(798,8412566572510404124811),(799,1080944184179867760),(800,702641815480746012),(803,1058466873409495179),(805,118208171581587),(806,1116972981198831736),(807,67707778714526292569571424),(808,1053922586415644778),(809,15705358563),(810,16711975139),(811,15302680759),(815,4612167936026263920666),(833,684627416971264024),(850,4722803380417313628177),(854,563003285842886688),(866,396364600662482975),(867,981884780835217462),(883,58639802099289691192901766),(884,542278793643060787966607294496),(886,123159933321309),(888,12416393279),(889,8892384605151780503753),(891,4243030392569445408806),(893,963869287847886934),(895,981864992377716826),(896,9187577545777181294729),(897,391843957598208031),(898,8855495625551522644155),(900,6715331000391569465398),(901,1085496168627699916),(902,614091105900292577526392914120),(903,68915929865480813025755282),(904,98967590600828),(913,123709689503900),(1031,914292853273387078),(1032,15435964527),(1033,8154037410059590139964),(1034,131956831797359),(1035,4058562945234340405265),(1036,4058747620858488348719),(1037,9150621011629736509529),(1038,9150666047626010296409),(1039,4464535452036943306777),(1040,14631485535),(1041,770176013581017102),(1042,4722803380417380745247),(1043,8855473062466563088465),(1044,4722915984153504366654),(1045,15839617219),(1046,38690238463189494440665117),(1047,1026940026280878283),(1048,1058448728514674830),(1049,4058747601066272350250),(1050,1094478076094898346),(1051,10671513742),(1052,8670739917045080899614),(1053,87421443227783),(1054,65289816507438526236926088),(1055,100615918125086),(1056,128657491705979),(1057,131956831281259),(1058,4058765615465050267662),(1059,38690090776634818042658848),(1060,8965991420966902775942),(1061,136355885252793),(1062,4464621033075656671270),(1063,4722911480553876947000),(1064,4612231016111619637304),(1065,4722915980854365380670),(1066,8412728728488691384474),(1067,66498926812511039862808716),(1068,1121520012542247048),(1069,123709018415257),(1070,118208171548814),(1071,118208171557017),(1072,131953610055734),(1073,716157013415608374),(1074,963850593868234838),(1075,8302003194510626160776),(1076,72543961905597441805664400),(1077,55011991514685236757053486),(1078,132506252411081),(1079,4722803382616404000799),(1080,119861130018911),(1081,837769596852756510),(1082,119859250683962),(1083,80273610948732),(1084,1008886590141939808),(1085,837749804301860922),(1086,103916332548252),(1087,102266930888860),(1088,8301953677456122576942),(1089,123153356161078),(1090,16710811702),(1091,11476918411),(1092,14362591327),(1093,995414277253963912),(1094,14765744323),(1095,819735405792378934),(1096,824246153252077704),(1097,9150593984536427307062),(1098,963874229877948462),(1099,851283146326614140),(1100,12080611374),(1101,14315123807345938333762),(1102,102265185591326),(1103,131951999442974),(1104,96217939001483),(1105,87421510426771),(1106,102815008759955),(1107,12550815917),(1108,986391133402873998),(1109,4612208498113751015484),(1110,716150965162065966),(1111,842260551895662682),(1112,842269348257251467),(1113,16242229475),(1114,1094504467595583658),(1115,120410952949907),(1116,74959267578856266007511130),(1117,4722803382616874156064),(1118,86870076629022),(1119,36876480672772091640733722),(1120,16644833409),(1121,131951596937240),(1122,121508719665298),(1123,15100256345),(1124,38690238350587407248916509),(1125,1013410532143865992),(1126,102266259619903),(1127,954867036932235413),(1128,1080992564033478686),(1129,126454441304094),(1130,8929260079443331440723),(1131,4722929496052367867966),(1132,136350046027871),(1133,103366643851434),(1134,121508115734677),(1135,126458199400534),(1136,80273610948686),(1137,8929278060856559296542),(1138,495421800084398094),(1139,131957099716711),(1140,102816619602090),(1141,131957100232815),(1142,74960116147105199498666038),(1143,1053965469784858720),(1144,37783396411906800039993369),(1145,16108069073),(1146,1116996073896181912),(1147,4722929499351238246456),(1148,3210012722792375828505),(1149,7896026202252887867535),(1150,4722911482202070384665),(1151,36876480528639309231087642),(1152,522480785271021618),(1153,4280162597888548659250),(1154,4612231017210795778098),(1155,37783433377478385054007338),(1156,120409073901718),(1157,37783396483988588099002448),(1158,8080646800016091431062),(1159,117655596744790),(1160,129207784136843),(1161,94018915745931),(1162,118761685803158),(1163,118210050646163),(1164,8486484158686758821927),(1165,1058442130840871051),(1166,1058449279075721355),(1167,4501528034770401321015),(1168,4280162592940209168439),(1169,4722911482203211227161),(1170,1053937981860438171),(1171,8744333220418295857212),(1172,102815008735379),(1173,851282596570955932),(1174,129205167038618),(1175,990894733030301844),(1176,14429339750),(1177,7651246166),(1178,37782879894063338901184538),(1179,118209916428351),(1180,102816753819802),(1181,968376734893326426),(1182,38690238463185095320100893),(1183,120409073901710),(1184,3948031106177191690254),(1185,8633918497494601515146),(1186,12550840490),(1187,4169459600052776591377),(1188,129207784038539),(1189,1116979576859156510),(1190,4058747601066272350222),(1191,1058470170803527855),(1192,100615985512595),(1193,120408805466259),(1194,252231819058208793),(1195,56524071171448703609356424),(1196,977373487780929670),(1197,8053899350),(1198,133049028091982),(1199,136347294523470),(1200,16711041110),(1201,8053997654),(1202,4464391319254533922841),(1203,7651115062),(1204,4243174525351855054918),(1205,120407194837134),(1206,806178421851078678),(1207,4722929494952654897212),(1208,1507389),(1209,4612235524110098776114),(1210,427874953908797466),(1211,36573806500493921026777110),(1212,73753441132047226266411154),(1213,8633913992245169733770),(1214,806178421918326806),(1215,8486322025257252348046),(1216,9150422825756194070571),(1217,3800308533151081553942),(1218,5030641769895663112414069523923122),(1219,4722911482202137485337),(1220,68916704763853643288092819),(1221,990912328639144095),(1222,4243030392569445408790),(1223,96217871548446),(1224,4612235521361185693756),(1225,8744333220418295660604),(1226,4169401061505165950993),(1227,972861642219094079),(1228,788221204657979531),(1229,1008889887535603799),(1230,1085497268072218825),(1231,986391134678106271),(1232,14698438810),(1233,716154810164428846),(1234,4722911475605000618009),(1235,4464621029226829250616),(1236,1094495120404332698),(1237,576529479364337744),(1238,68917073748282960992862402),(1239,1058469622188753101),(1240,4722911482203815600184),(1241,38690090862213657396699161),(1242,8412710712439907877058),(1243,74962293209726508034818248),(1244,8412728726839155589314),(1245,9187505493132019597506),(1246,4612235524110098907218),(1247,8412728725739174199490),(1248,564568667924532548025408045206),(1249,9150422813659485626426),(1250,129207784521837),(1251,5719040136093387677746),(1252,123709823754443),(1253,8412728729038447247554),(1254,4058639514674678546449),(1255,136354072559711),(1256,4501528034769327579191),(1257,4722911480554346872935),(1258,265742617940377622),(1259,1058466323049431179),(1260,824254399521693742),(1261,15369715807),(1262,131953543463056),(1263,8154442781860312883387),(1264,981864992377716831),(1265,8892357587952331268290),(1266,87421510361227),(1267,119858982019126),(1268,119856968753176),(1269,15101264077),(1270,1117016417008984216),(1271,4722911480554346831952),(1272,15369683039),(1273,963850593868234847),(1274,1507501),(1275,783709904019308590),(1276,15101296841),(1277,14362894431),(1278,128657222615135),(1279,117659421892654),(1280,131955757547615),(1282,8043744272225300602907),(1283,1080993118353596618),(1284,544965794837291033),(1285,1121520017039089872),(1286,4538335941879778246681),(1287,6715398548333900587023),(1288,553991138517336086),(1289,6715317457702084681745),(1290,123709823754385),(1291,4612235518061576962110),(1292,2028466290842674116885172300431366),(1293,4501275802401184669725),(1294,8634067138824709439682),(1295,986391685037965471),(1296,8670992143371883397274),(1297,71032767710572707816292511),(1298,9150404799260976144438),(1299,8412728726838417309849),(1300,73450951463264434129682626),(1301,5756068777307792465944),(1302,96218677321870),(1303,4722915973706533027887),(1304,72544035462848368970809406),(1305,36875705900513246224801823),(1306,517946396431925270),(1307,38689795628729639025369120),(1308,38690238436167345779466269),(1310,436897548205604886),(1311,990879339733221515),(1312,1089975025887764626),(1313,73146911988722182323912850),(1314,3468384250458057990169),(1317,126455515504774),(1318,70730278001255868624634050),(1319,3800452665933491200022),(1320,1058448728716075162),(1321,38690238350587407785787421),(1323,4169401061505166336032),(1324,1121517817746890888),(1325,10671570959),(1326,66498742214450520209424524),(1327,12550865053),(1328,4722929493302514794555),(1329,100067236364351),(1330,8929066404872709161106),(1331,4464621033075656900678),(1332,4058644027621698166801),(1333,4722929493302515032126),(1334,34760417766588171598618703),(1335,123708816728209),(1336,98416962257043),(1337,102816283861146),(1338,1053937981860438159),(1339,8633927509641658720399),(1340,102816283877533),(1341,8633918497494601556122),(1342,132507057791192),(1343,1540153),(1344,4722911482202070376473),(1345,111611101790347),(1346,4464391319254533873686),(1347,4722929493302313410591),(1348,810743601982406702),(1349,8929215044004330766538),(1350,846779545692659851),(1351,544999334170386520),(1352,8043618171440365387911),(1353,7489873541567504572430),(1354,986403780672577675),(1355,990912328639324365),(1356,3468402267055859392541),(1357,806210857444040729),(1358,102266258841655),(1359,72543518999075592628019350),(1361,120960977551443),(1362,4722884457306241327166),(1363,4722915984152900263998),(1365,38690238350587407719112784),(1366,38690238463189494776291388),(1367,8929282601297611768013),(1368,1094495670428213395),(1369,87421241925767),(1370,4612231017211802476632),(1371,8892357587952868163778),(1372,37783433291899545095233565),(1373,8929070911221921120426),(1374,1013427025824710702),(1375,12617965721),(1376,102816619405465),(1377,20771641885508748347590385332159676450),(1378,72543851035965319772577936),(1379,891355518376336011034943488072),(1380,4722929499351238410332),(1381,1094504467595583690),(1383,990912328638914717),(1385,8670987639222433071242),(1386,38689795628729639024959505),(1387,109960827576454),(1388,4722929499351238279228),(1389,16711647415),(1391,16443179189),(1392,16645005524),(1393,1094477525197996179),(1394,900812294048522374),(1395,38690238463189493702164509),(1396,4243174525351855054870),(1397,37783396492984789552783385),(1399,1058448728715903115),(1400,614091405917804850639836512302),(1402,837769594638655542),(1403,986403780672577695),(1404,4612231017210392862780),(1405,851283146058317978),(1406,102816485294234),(1407,12617949337),(1408,986391685037899933),(1409,12214722614),(1410,132503365402670),(1411,1121528814205870288),(1412,1058449279075868826),(1413,819750797277257782),(1414,8486322025257252274310),(1415,136901412306998),(1416,616566986015765833424005963970),(1417,102815008792718),(1418,120411087610010),(1419,55010847703947279830810678),(1421,1094478076094881962),(1424,1058470171877130378),(1425,12147990681),(1427,12349513885),(1429,851280396406726710),(1431,103366643761299),(1432,127005807755318),(1433,8855256889683039871030),(1434,36876185524866912287842330),(1435,833265998165647414),(1436,873796744135131270),(1437,4243246591742992498726),(1438,73146911988719982226849931),(1439,1013429777423040668),(1440,986391685037899935),(1442,118208171458695),(1443,48060409819999336426815512),(1444,120407194714251),(1445,129206173646957),(1446,129204025663563),(1447,36876185380734129878220847),(1448,8855495625550381531290),(1449,986404327542382734),(1450,7896030709700805869654),(1451,599229175598864247485581377675),(1452,963870386017198219),(1453,4464634545523806363673),(1454,1089992620221554834),(1455,8486511180284925698087),(1456,644075224014643238),(1457,1089990964712218714),(1458,1089975026156200082),(1459,87421711663243),(1460,86871082655759),(1462,4722875450107657576465),(1464,3468384250458863493151),(1465,1058469622188712090),(1466,102815008792726),(1467,1085496717980573866),(1468,4612194985665668907088),(1469,102262634922038),(1470,133052651946000),(1471,8929034874177625145458),(1472,125356406595719),(1473,8412589094907325833362),(1474,56221766037665589102788671),(1475,6863008530825745580095),(1476,96217938968711),(1477,96217938993287),(1478,981886985562701887),(1479,120407194804371),(1482,102266795712543),(1483,8412553066109837049914),(1484,102266796490815),(1485,1089992620019769490),(1486,810742502202261534),(1487,569500175364061186509813252126),(1489,846779546699489450),(1490,4464634545523806167096),(1491,4612194984014454972433),(1493,7158151948349799022735),(1494,100615985512601),(1495,38689205319407381053177873),(1496,8670996638175283568813),(1497,6936818046562083356826),(1498,102816753819818),(1500,7969898747490334834823),(1502,788217356300238983),(1503,102816082665626),(1504,131947905556497),(1506,8264857502583775559738),(1507,3468348217262992777230),(1508,360331405597073422),(1509,3800421136337516093454),(1511,819711762869313590),(1513,9150287705671201398812),(1515,788221204926480523),(1516,56221766015140442663936063),(1517,56221766037665589102796863),(1518,788217355763310608),(1520,118209983070266),(1522,69519950030899164897984651),(1523,569517404697087759541811134527),(1524,914337388460916870),(1525,8634062633022300250250),(1526,1121521663957368967),(1527,1008906383766847551),(1529,1089950282781990928),(1530,544999332492337208),(1531,37783396492990287110930457),(1532,977351496004698168),(1535,963870387493060671),(1537,33248928387619565297066001),(1539,1121496374854443154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576342,get4 s2576342 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576342 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266c34f84270fb1 0x1eac215868e9337 0xcbc19983c29407 0x266c50187b89477) (w 0x280e1b888009337 0x291e34684270f25 0x29263e984270d31 0x295634e84270fad)) (q (w 0x85414681db1511 0x3744cb810d0626 0x2a86378841f0e26 0x43c47687010079) (w 0x1134146828f132e 0x1c06378841f0e7e 0x2a40ab832f0191 0x4340b9828d007a))) (q (q (w 0x2e2c38080dd132e 0xc4c11b8233047a 0xc14183841f1542 0xf2380c1cf0de2) (w 0x8dc11e88ed86c6 0x2e2c26084bd1116 0xd8c2604aa18de2 0x27ac46583391553)) (q (w 0x1c643928713157a 0x17ac20f87011542 0x1c060e78305060e 0x43c0708aa90079) (w 0x8f45ce828d132e 0x1bc418982370466 0x1b8c21286d2932f 0x265c36b859b0b4e)))) (q (q (q (w 0xc2443981cf083e 0x73e1698701119a 0x1c0618082ff1739 0x21ce1968a2710d9) (w 0x265e12482451739 0x2e72550c3bf16d1 0x1b82554c2cd058e 0xb3c1894acd8b3a)) (q (w 0x34008865095a3 0xb3416387e117da 0x2bb61a08a3c95bb 0xba417581f71671) (w 0x11ac23286ec95e7 0x2c761678a5e9633 0x113258fc35d0079 0x1ce2592c249048a))) (q (q (w 0x1132594c7490756 0x2152596c243048e 0xcc1264b43890a 0x45416c4b6b93c6) (w 0x30c0874b6f85ea 0x2e4e03b87389723 0x21125d0c5470bf1 0xb245c848458a8e)) (q (w 0x10c44d642c9887a 0x129c4f3873b1753 0x2ede0f787430e6e 0x2eee06a80db111d) (w 0x195a32ac4db0ca9 0x136c267465789b6 0x16462008590899f 0x2e6a1d4c3a91729))))) (q (q (q (q (w 0x3b45aa4b95816a 0x2cde1608b3696ab 0xe0a017c02f09e1 0x3745dd4383863e) (w 0x2e6e2fe89aa89e3 0x972387c0110e1d 0x17ec56c425d8ace 0x25be2fe896e95b3)) (q (w 0x2ba25b8c4a916e1 0x36c5594bbb8942 0x2f365ec8b989787 0x2ae25c2cbdb1709) (w 0x126c5554ab9894a 0x29b62518a6c9557 0x2ec21d2c1ef0749 0x181451b4bb18362))) (q (q (w 0x2db629f8b6c946f 0x14c25e8c88d1439 0x172c30b45318b32 0x2360d5808c97ab) (w 0xb22268c13909a1 0xc01f42c98366 0x2f662fd85f8807f 0x207a5edc605154d)) (q (w 0x135c295481f8952 0x2f7e25084568a57 0x2b9a561c4d51585 0x135c2c44ae78bfe) (w 0x7060c881c089af 0x2e62254c4a91489 0x14ec266458997ce 0x29162a18b3a899b)))) (q (q (q (w 0x293a59dc6030969 0x18042964be3894e 0x2f9e24c84b08a5b 0x21e04380030111) (w 0x147428f805906f1 0x1c3e0da870e8113 0x2aaa55cc5c71571 0x12844b44aab8bfe)) (q (w 0x25a624e8a368943 0x295a51bc60117a9 0x2c59e4a57893a 0x236002808c967b) (w 0x2f6a5eac5c317b1 0x17fc464449d893a 0x16262d185889193 0x300a543c5fb150d))) (q (q (w 0x2f6e24d8341075a 0x1b0a5f8c2f90b25 0x2e5a5fdc7db02fe 0x14f45334b978ebe) (w 0x2ff627b852c94cf 0x22142d1874d0e8a 0xc140e785f50e76 0x2cc659887449803)) (q (w 0x16743a28341178d 0xc144b385f70e96 0x2f1e182873900da 0x2c1258bc2af162d) (w 0x2c5a582c305060e 0xc140e78bc70bd6 0x2b6423e852a9807 0x9dc23ec6a90e9e)))))) (q (q (q (q (q (w 0xbbc2aa80111656 0x300c1898233046e 0x1d0c2f58bc9067a 0x1ce403686eb0e6a) (w 0x13f41838713179a 0x2f1c58287490a5a 0x30040e785f5060a 0x14ae1828b050e92)) (q (w 0x165c4428bcb0e89 0x1ce4036852b0e9a 0x11c456c452b860a 0x14ae169852a960b) (w 0x1d3411f8bfd0e91 0x17d42ce85950e8a 0xc141838713039e 0xbbc17f847c978f))) (q (q (w 0x11f613b86eb0e6a 0x13f423e8b170625 0xc140e785eb09f6 0x2abc00489ba88fb) (w 0xa3c0a48b870b82 0xc4c59380550406 0x1d342cb82c712fe 0x15545c284f508fa)) (q (w 0x17ac11982370aae 0x5d405687430bea 0x16245e3874b02ee 0xc1c389852b1732) (w 0x8fc3a482d3060a 0x11f618283070e26 0x624354896b0d8d 0x198c5958a1289eb)))) (q (q (q (w 0x1bc4189823d046e 0x12bc25a84f50d0e 0x17ac295847d0e7e 0xc1c38981cf0bee) (w 0x11f618282d31732 0xbfc060812506e5 0x11ac23240c18016 0x13d60018a9086e7)) (q (w 0x11f411e823f1665 0x1ce418283070e26 0x16e43974305860a 0x11f62f582af0586) (w 0x1cc42fb85eb14a5 0x1e9c1d6867c89f7 0x196c1d686ae89fb 0x162617a8ad88a57))) (q (q (w 0x1b1e2fb85eb095d 0x136c19a84df0111 0xafc15e8a889427 0x1e9c1a087f89523) (w 0x6ac2d281cc962f 0xab42d08b649667 0x25425b2c005004a 0x32c51e4bc7824a)) (q (w 0x2f2e2d283049793 0x2d54206834111c1 0x293a600c0cb01ca 0x13dc4064c038bee) (w 0x1fc5b34c058ff2 0xbd42c28ae69813 0x302e2d386d295cf 0x7fa606c47112dd))))) (q (q (q (q (w 0x303e28f851d00b2 0x2b2c02c820d03fd 0x2a441894059916a 0xc140e7847c916b) (w 0x223438f447d860e 0x1c942358471156e 0x1cb439785850bc2 0x1cc417785a10b36)) (q (w 0x17c42f58abd0626 0x9245448b270d4e 0xc1c18282451522 0x62c0e784fa9823) (w 0x2c9c3538c110e42 0x91454882491512 0xc1c1258661060a 0x1cbc27b847c89f7))) (q (q (w 0x29b438d447d8586 0x1c7c2d0872d039e 0x1c9c18285a70e3a 0xe92548c3071796) (w 0x212608c30709f6 0x232c52e8b65008e 0x75c242812b12d6 0x2a24181824703b6)) (q (w 0x11ac56c4c13842a 0x2dac2d084bf0e5a 0x166c3978c130356 0xc4c17782150e62) (w 0x2af423e87190e4a 0x13ec3958a911822 0xb4c46683050bd6 0xc1e1838bcb0e4e)))) (q (q (q (w 0x66223ec07d02ed 0x13ee0bb80e501d2 0x5dc41b80e90029 0x20dc07488e09523) (w 0xebc3cb4c1182ee 0xaac4cc4c138cde 0xc1403f817702ea 0xebc6084999860e)) (q (w 0x12843364a919522 0x19e44a881390682 0xebc00a866b0ce6 0x305615e82ac9823) (w 0x3944a880110166 0x30443cd88e1182f 0x73c5488081045e 0xc142d385a10b4a))) (q (q (w 0x8dc119823d1332 0xf445ef4999860e 0x73c4a58a8e9523 0x168437085a50db6) (w 0x2664182859b0dc6 0x27bc37149998612 0x2f7e2d2859b0db6 0x2f7a608c7010625)) (q (w 0xc1418485f50bd6 0x7ec27d4bdf9332 0xe1429c44fb845a 0x195c27d8c198a3e) (w 0x1fd427b88089837 0x306c18f851c983b 0x13dc3ff4c1b8cae 0x149c5cd8c1b0fe2))))))) (q (q (q (q (q (q (w 0x17ac2ab8555180a 0x26642a783070bea 0xc142cd85a517be 0x8bc60082ac9837) (w 0x73c2fb807f0102 0x306a600c307060a 0x440cc4c1b835e 0x6660da8b81001a)) (q (w 0x18da60fc233046e 0x1c3c0088c1f1802 0x16945ef8b81001a 0x8dc1198c1b060a) (w 0x2ff43f54c01860e 0x73c2fa8c010fba 0xc142cd85a51332 0x300605982ac97fb))) (q (q (w 0x18da273c99909cd 0x8cc5c0800d0022 0x27bc3264c1b846e 0x26642fa85eb0c6e) (w 0xaa45eb859b0b4a 0xc145fe82a7060e 0xc1c1548b8917be 0xa9e5ef830517fa)) (q (w 0xaa63ee82bd1835 0x2ff415484f709cd 0x139e18283070b4a 0x1fac11982bd0021) (w 0x2ff40ec82a709ce 0xa9e18383050b36 0x1c00680110c99 0xaf416184e78fd6)))) (q (q (q (w 0x1eea4ccc1d90466 0xc1a4f7c7b70b0a 0x98460a4b899142 0x305c31f42618022) (w 0x2e240ba8081045e 0x1f8c11b8233060a 0x2e261538307047e 0x8bc0b682610c7d)) (q (w 0x1f8c11b82330102 0x29b4401422f847e 0x4e42d087b50f8e 0x1fcc0e7863f0b4e) (w 0x8fc5c487a11796 0x9861828307054e 0x72411884fb12f5 0xb4c11782610012))) (q (q (w 0x2e241538307060a 0x72403f81768393 0x293c3da41c9860e 0x1e840e480cb01da) (w 0x17dc5e5823f0fe6 0xa9c1838305039e 0xc2418382a7131e 0x73e2158bf48393)) (q (w 0x2a22117c3710a29 0xba2130c997061e 0x249417442a7815a 0x2b40e682ac860b) (w 0xaf41894307800a 0x233427dc2f90613 0x982492c23f14c6 0x249411f82450492))))) (q (q (q (q (w 0x1b6c187872684c3 0x1b941878730924b 0x17ac4fb85b6931f 0x298a4fbca630526) (w 0x2db24ecc0f513b2 0x27245454a4f89ee 0x2be4578846b0e3e 0x20f43968435144e)) (q (w 0xbf454481db0b42 0xc4c177821505f2 0x2af438c87250de2 0x23344fb85ab0bd6) (w 0x2e6a4e4c98f14c6 0x169453149f7875e 0x20f420f8a8e95e3 0x17ac55e831305fa))) (q (q (w 0x24944ec8a8e9713 0x298c2cd872f15e2 0x6824ecc2610e56 0x276434241a185ee) (w 0x24940d581db1712 0x27241578af10e56 0x2334531859b0e5e 0x147c39442f784c2)) (q (w 0x83410c85530a52 0x17ac45982f7049a 0x2bc449284f70bea 0x298c4c7859b0e5e) (w 0xbde04582610e56 0x91c12185010625 0xabc2d082f70cc2 0x23342cd872f1392)))) (q (q (q (w 0x161439642f794c6 0xbdc2cd85a10e5e 0x1fba17bca63131e 0x14063f587e70b0a) (w 0x193443b858516fd 0x1404003800d0022 0xafc2d082330a03 0x154e17b82bd0586)) (q (w 0x1f7217bc23305ed 0x19862f587e31362 0x193431b8ba50c7d 0x1ca6003800d0022) (w 0x98439486610fd5 0xafc16182bd055e 0x67a17bc2f70aa6 0x136c003800d0022))) (q (q (w 0xbde2d282f68aa7 0x1e8a330c96f0ffd 0x200a394c679075e 0x1f2a466c8070b0a) (w 0x2e62492c6c108e2 0x16143a6498f805a 0x27664a586e09393 0x301a512ca250e75)) (q (w 0x1c12531c2e7165e 0x1c16191831f0652 0x53c05c80bb00b9 0x17ac56a405d82a2) (w 0x71c15640b98bee 0x166c4ec40bb849a 0xddc54a41518b42 0x276645586dc838f)))))) (q (q (q (q (q (w 0x144a54ac99b0961 0x14a42fa85f111c6 0x7d4289c6e50dba 0x98415e86df173a) (w 0x16942d086db057e 0x238e0f281c90d96 0x2ed415f82fb1739 0x263c15288e305ce)) (q (w 0x302a152c1c90d96 0x2eea471c6810852 0x30644ec4ad58852 0x2bc62cd898e93b3) (w 0x98417d89d90dbd 0x263c32b86e502a2 0x5460e486cb05de 0xbbc13088ab0dbd))) (q (q (w 0x54417348ab8b0a 0xf1a4ecc1c90d96 0x54441a86e10be2 0x93c0e486cb131e) (w 0x86428f43c793b2 0x22cc1e389d99832 0x263c0a8883509c6 0xf1e13081c90d96)) (q (w 0xf1c5c4c5a50db5 0x20d4370894b131e 0x1b2c4c7815115e2 0x16844c741518392) (w 0x20d61528312878f 0x83c17c81d71739 0x5440e486cb106a 0x238e4718a8e906b)))) (q (q (q (w 0x1b6c13086df01ae 0x166c4a586e30b4a 0xf241b940d7931e 0x18a407088e286e7) (w 0x98436f894b01ae 0x1b6c15683c70dc2 0x20d42cd86e30b4a 0xc4a06bc98f054a)) (q (w 0x72436580d705be 0x1b8206bc151054a 0xba437285a11156 0x7f436e8055131e) (w 0x5440e486cb01ae 0x169428986da854b 0x7f413086df03ca 0x5444c7826901ae))) (q (q (w 0x20fc15281c90d96 0xd0436840d7931e 0x98621284b082a3 0x2b32134c5c70bc1) (w 0x76c44542a58b86 0xae447c42df897a 0x2ed40ec8552878f 0x72401686888a27)) (q (w 0x20fe26081ee906b 0x22ae09e8a8308d1 0x1a544e080eb168e 0x5ca471c68f0d16) (w 0x1a04471845b0836 0x120419c83590956 0x1a2c0f786950906 0x1a34253868f13d2))))) (q (q (q (q (w 0x120c34789b9107e 0x7bc34689e9094e 0x2d1a20dc68b0d2a 0x1a0a471c40501d6) (w 0x1a3247cc0e501d2 0x4434149c18a7e 0x1a540038695001a 0x3400386509507)) (q (w 0x66a578c7e10022 0x23825a3c011000e 0x1e6c008800d000e 0x1e740df8738974b) (w 0xb6e0e482da9797 0x2f5e2a585470fe1 0x1c5610581c90e29 0x2d3a5efc1c91089))) (q (q (w 0x151c28a4b4f8392 0x1cca28ac5d303da 0x23fa5fac1c90616 0x6fc37b48ff8b9e) (w 0x301e5cb8bfd8616 0x1e8a605c23f1511 0x3343474c1580ea 0x7b43a34c1781a6)) (q (w 0x180c2fc4c218e66 0x4400388789847 0x62c00a4c25801a 0x62432c4c278c82) (w 0x1240344c298316 0x1bda034c16902ca 0x48435146f78392 0x12943684c2b8236)))) (q (q (q (w 0x33c39d44a58946 0x19ba067cc170d0e 0x5260bc1810306 0x1f3c6124c2d801a) (w 0x309603a83988f9f 0x44617c0070c6d 0x2dfa618c7dd001a 0x6fc4724b7f8022)) (q (w 0x30d60f785f89867 0x16843ab80d30e65 0x12ac1ce4c378b3e 0x30ee069829e9873) (w 0xb9a61ec1c905b1 0x794111429b8536 0x31060df83c6987f 0x66a621c02502e5))) (q (q (w 0x2392622c0d901c6 0x163a623c54d00ee 0x152c2fc4c4987fa 0x31360f788d69897) (w 0x35a4e8c3d113a1 0x25401e4c4f861e 0x6fc3f8409586c6 0x211611388450e8e)) (q (w 0x31462a685470f3d 0x1ac42468773144d 0x1d52629c4350f5e 0xe6a62ac1c9005a) (w 0x1b4a1cdc3410a92 0x49c4324c5780e2 0x15b40b94c5982ea 0x18d262dc1290adb)))))))) (q (q (q (q (q (q (q (w 0x149262ec47708e6 0xacc3074c5f86ee 0x4b443242b3856e 0x318609288a2856f) (w 0x17243db89ef123d 0x1f40ba491f8f76 0x319609389e498c7 0x11a262dc2fd18b5)) (q (w 0x146e1f185810a36 0x1302633c1c914c1 0x14ec4834c69944e 0x7242fc49078b92) (w 0x17240e48c3498d7 0x12f4245803298db 0x29bc5138c6f8982 0x237e2ce88de98e3))) (q (q (w 0x5d20b8c0d502e1 0x2f644b149c7938e 0x2f662b185c90392 0x1ac2639c3010df5) (w 0x1ebc08881151686 0x237c5ec4c758ee6 0xa2403448df8eae 0x2c8c17f8b2713da)) (q (w 0x222446f4bd9890a 0x1ed429f879291bf 0x31d416c4c77847e 0x8dc11986fa98f3) (w 0x8fc3da4c7b9646 0x21c42fc85fd18fb 0x31b2438c5c90392 0x285c3d54c6d8bfa)))) (q (q (q (w 0x31e42e481c903de 0x21c412b85c90392 0x1edc39d86d318ee 0xb1c5ec4c798eae) (w 0x1ed437d8c6d0626 0x8fc11b823d0466 0x31e417a86b105de 0x21c63ab8c7710e2)) (q (w 0x21c25ecc2ff18e5 0x16743d8487191be 0x48463a87a891bf 0x30d62fe8c3498db) (w 0x13dc2fe8b6d0f25 0x19ac2ce87b112c6 0x8f411f87b50ac6 0x25be17a896e96db))) (q (q (w 0x2752639c99b0b6d 0x17e263ac1b70196 0x3045d5896b1042 0x319a63cc6fb0ee6) (w 0x24143dc4c7f8bfa 0x134460c84c50caa 0x8fc3b9822d1756 0x271c11b82330df6)) (q (w 0x1ac417a8c7f1042 0x21c42e481c918f2 0x17f411b8233047a 0x1edc12b823f0f6a) (w 0x31dc3ab873b16da 0x24165a187a890e3 0x271e2e481c916dd 0x8dc11982810df5))))) (q (q (q (q (w 0x85c0b04b6d8626 0x31de51384bc96df 0x424082802112b1 0x1ec2010c287051a) (w 0xcc2614c798b2e 0x2adc21c84bc98ff 0x23fe0e488fe9903 0x12f425f843b0065)) (q (w 0x21c643887ba9907 0x256a642c1c91895 0x256e2d5871d0a96 0x1e4a28ac3710a29) (w 0x322638e8c878a9a 0x172443881c90bf2 0x278c24088209917 0x237e2a588de991b))) (q (q (w 0xb5a647c8711911 0x17fc53042d78392 0x7240f787bb0f56 0x23fa530cc8f0eae) (w 0x17ec6454115822a 0x22243ab87bb0f72 0x323e2fd8c669917 0x7ac0de81b904a1)) (q (w 0x2b44067425183ce 0x322e2ca8c8a9923 0x323e4448c8f0f75 0x7246488a7f1319) (w 0x31b416c82ef0e76 0x95c3dd85c90392 0x1cec64787b90f6e 0x298464586d31912)))) (q (q (q (w 0x1a3a16cc8710eae 0xa7c43282b901b6 0x5d406580ad027a 0xabc37b4c6d82ee) (w 0x321c2fc4c898626 0xb1c1894c878392 0x2f64647c6fb1917 0x319a648c249048a)) (q (w 0x5d2633c5fb11be 0x319c3dc4c9396c2 0x1d5c438871d0f76 0x7246364c679042) (w 0x1ec40df8c6716c2 0x1ee446f81c90b3a 0x1cec438871d05b2 0x26ec43648df8eae))) (q (q (w 0x7b40e4822298cf 0x32564dd84c098db 0x12fc260848d1375 0x237e2ca88de992f) (w 0x321a64cc4e30b51 0x321e3dd85fb0b92 0x30f42f981111925 0x1eec2e481c9190e)) (q (w 0x1ac2649c7b704ae 0x1ebc08c8123120a 0x240208cc1110ee6 0x4643058643032e) (w 0x1be43b882d703d6 0x1edc2e488ff04ae 0x95c2e48b4e8233 0x6f408c8c868247)))))) (q (q (q (q (q (w 0x1edc64c81231926 0x1ee44f787bb0e76 0x1edc1778c888233 0x247c5d081968247) (w 0x1eec2fd85c90392 0x5cc09588208c17 0x183c322860b0ab2 0x1ac45fe81230372)) (q (w 0xbd417982f114fe 0x1eb43dc811905de 0x95c3dd81c90df2 0x23ca08cc73b0f6e) (w 0x26ec25e84c1191a 0x1dcc3d7851f070a 0x172416b8c8503ca 0x6fc63687b30f76))) (q (q (w 0x2141df84c08247 0x2abc4a480251376 0x444502817502e6 0x32443ab87730f5e) (w 0x48c2fe87b5187a 0x6fc4598c6d0f66 0x95c3dd85c909c6 0x4644ad873b0f6e)) (q (w 0x29843ab871d11be 0x46463c887105b2 0x1d5c16c8a6111be 0x1552091c8710e3a) (w 0x65c2fe856f0bb2 0x1ebc3b98c97073e 0x6e430486191356 0xe7c2fe86f7037e)))) (q (q (q (w 0xabc6488c970f6a 0xbcc17883130d62 0x256c09182ef05ea 0x237c3db82570232) (w 0x1eec2e482d914c2 0x1dcc37c87af0f5a 0x21c438e873b0eae 0x48e03b82288233)) (q (w 0x1b4a0cbc3bf097d 0x2d44bc42d9819e 0x9143da45598b02 0x18262a68c6a8bb3) (w 0x241a305c2ef11fd 0x13dc1154619898e 0x1bde0e488288c87 0x20a656c88c7151d))) (q (q (w 0x12e2438c485097d 0x72455248c7944e 0x24062d287b091bf 0xee4482c9bb0979) (w 0x278c64b43b9897e 0x4ac0b949078916 0x6ac01082ac923f 0x239c3f8495b8506)) (q (w 0x15143d148439086 0x171c3e248e78ffa 0xeb445d49798b8a 0x22ee25884250f4a) (w 0x1f2a4d5c5c30f91 0x1cf2502c80d08da 0x32c5dd4a618d5a 0x2e862128a52969f))))) (q (q (q (q (w 0x2ff618a8319081d 0x2dc2636c3b5100d 0x9a263cc3d1083e 0x171c4d5426988da) (w 0x17142e187fc9357 0x321e1a08818990b 0xcf619e84231479 0x1e5a508c3c91421)) (q (w 0x109433d4c898a9a 0x1e8245dc8bb0962 0x211a646c5450a76 0x211a648c6c10a56) (w 0x324423d880d09fa 0xda401e48479176 0x19a41d5867686d3 0x173440548bb9782))) (q (q (w 0x1e724d5c9ab0f9a 0x32462a68bc18a96 0x1f4a05cc47b0171 0x17143a74c938b8a) (w 0x326e2fe87d49933 0x2f0264ec9950f8d 0x1b225e0c5f9145e 0x3443404b939726)) (q (w 0x2dda64fc405019e 0x345a34b7783ea 0x340a34b47836a 0x34c5dd41478022) (w 0x328e5eb85f89943 0x29124a6c54b1299 0xb9a522c1bf0682 0x1f9c5bf4305860a)))) (q (q (q (w 0x15342a087a096ff 0x19f4236866c994b 0x32a62e187b6994f 0x51e5a3814705d9) (w 0x15c2275c34109d5 0x17243e645718bda 0x136426a85b29957 0x13660fa8aba89ab)) (q (w 0x51a15bc131056d 0x50447041478e1e 0x446164cad8286 0x170c33c4c2d800e) (w 0x140a54caf8cfa 0x17243b24cb18006 0x17546554cb3900e 0x26064c087fe9957))) (q (q (w 0x21e265ac41f1775 0x8aa096c131025a 0xe40824ac39586 0x32e606d88e0996f) (w 0x32ee40385c50ff5 0x25e43e685d11001 0xfec201810692f3 0x32fe13282e8997b)) (q (w 0x330600780130c6d 0x330e40385c70f8d 0x1902662c44502c5 0x331e00680070022) (w 0x3400380110c7d 0x200423687c49993 0x188e31182ba9997 0x2d1a4b6c96d05cd))))))) (q (q (q (q (q (q (w 0x172c4004ccd841a 0x10941a086c4999f 0x1fec4d887fe99a3 0x109451e49b18fe2) (w 0x174c3654a3d8682 0x61432d4cd38dba 0x17243b14cd582fe 0x13f4529852a99af)) (q (w 0x17143b54cd9896a 0x17fc4034cdb8ba6 0x2fec3724cdd8c0a 0x1b742e286e499bf) (w 0x335413c865c99c3 0xb45fa871484f3 0x338e2e786e097eb 0x1c4243accab10e9))) (q (q (w 0x202a655cb970b92 0x1d9a672c5cf0b92 0x3396672876b0b86 0x1f0a673c5c70cd9) (w 0x339c33e4ce98b8e 0x33ae0be86b499cf 0x18fa676c9c70d5d 0x17543b34cef8a82)) (q (w 0x173c3e44cf18b9a 0x1a22679ccf10eb2 0x24e267ac6910baa 0x1c37f4cf78252) (w 0x2a0a67cc011001a 0x6140c186590486 0x60c0bf867e99f7 0x1a040c486a299fb)))) (q (q (q (w 0x1f8c6644cfd99fa 0x1a3421587a49993 0x2cd62e88b3499ff 0x30ba67cc7c119f1) (w 0x10ac32c4c2f801a 0x12cc67f83ad0cf6 0x6343354cff8962 0x19c46164d018d1e)) (q (w 0x19fc0c6865a9a07 0x6246634c299852 0x10ac4064d059506 0x11ec3604d078d42) (w 0x201c23d86bc9a13 0x1a8421387ba9a17 0x90c1258cc89a1b 0x3426684880c9a1f))) (q (q (w 0x34460c2818d0d01 0x344432e81830cb1 0x344e5cd8af09a23 0x34563ca80750cd9) (w 0x345e34681890d5d 0x634348846d0d41 0x266c45d84af194e 0x2f545bf4d19895a)) (q (w 0x1a6c0c486bc9a37 0x347e09482ea9a3b 0x341454181890d6d 0x1ee44f785e09a0b) (w 0x30a42584d218f76 0x100c0634d238dda 0x2dfa692c16102ce 0x336c66b4d2785fe))))) (q (q (q (q (w 0x34a662785f899af 0x20525c4c54b1711 0x2e245ea4d2b8b4a 0x2e2662785a10dc2) (w 0x34b625485a5162d 0x32762368c9d194d 0x17e2697c3410951 0x34bc3fa4d319a56)) (q (w 0x2f042e18d338f46 0x34b62138d2d0b4a 0x32166428ccf1015 0x333e2d08c4f1a59) (w 0x335e66d8cd71001 0x31b25b7c30116dd 0x12d42588ca7193a 0x1c4468d84e698db))) (q (q (w 0x18f6180863c993b 0x329e3d183ad0cf1 0x1ed43d889ef151d 0x336e3dc899b13df) (w 0x346e3b581ed1001 0x1ec4696c5c31895 0x169c2d289670f76 0x333e6678c4f0526)) (q (w 0x1ffc4c086191009 0x1da440688090fee 0x169c2cd87b88c33 0x19dc5f98a8e9a6b) (w 0x1b925f9c67b104e 0x333c2cd86e31712 0x168446b86e09713 0x313c2d286db0a96)))) (q (q (q (w 0x2c8c1808cc8999f 0x19c45918c2c9a6f 0x19d2616c18519aa 0x271c35e4cd58496) (w 0x34ee67285f89a73 0x2b0e2a08ac30aa9 0x20125a5cb4b0aa9 0xed41154d3d8b1a)) (q (w 0x1724625422b89ee 0x313c34486a10d2e 0x249c6074d3f9712 0xc0412487110a02) (w 0x2c8c493c31305de 0x1fda6a0cce5043e 0x1fe43fa86b915ce 0x3394694854b0ec2))) (q (q (w 0x195c6728a311a82 0x313c10f8d3f0b42 0x274a518c59b0b4a 0x19f433a86770a52) (w 0x1fc42c28aac95cf 0x34fe3f987f90fea 0x335c2d28c4f1945 0x312c34b4a319462)) (q (w 0x1a242e48c4f0b4a 0x28c45c482c10d42 0x312e1238cc69463 0x87c651c8151a51) (w 0x202469687f69a83 0x313c2d0859b101a 0x235c34e4d2d8b4a 0x1a5c2a58c4f0b42)))))) (q (q (q (q (q (w 0x2e242d286a11712 0x191c5ae81c69713 0x1c42323c9ab190a 0x35165bf8d438b86) (w 0x7941128071195d 0x313c2fc8d4511d2 0x92c51882450b42 0x1ae45d087b0995f)) (q (w 0x34b4657854b0ff2 0x28c45c482c114be 0x331a5d0c5a70b4a 0xed46854caf8d6e) (w 0x2fce25884b517e6 0x10943da8c350f75 0x30d62d584ad17e6 0x87c2d28ba11945))) (q (q (w 0x331e0fa89d89947 0x3214663833f1a89 0xb045188ba11946 0x16942d088b31712) (w 0x211a651c2491743 0x170c3dd4d0b8b56 0x259e68589671a8b 0xccc1ba8a071515)) (q (w 0x20544b38c349a17 0x169c5d082471946 0x87c1498a5f0b42 0xb046968a31189e) (w 0x9e24b3c5a51712 0x2e244b382c114be 0xbec6254ba19462 0x1ade35b831305f2)))) (q (q (q (w 0x259c5d0817f1582 0x259e5188b890582 0x333a518ca5f0d6d 0x259e4b386e512ce) (w 0x1dac35588f10ed1 0x249a478c1c90d12 0x22cc672821f164e 0x23c46728bc0924f)) (q (w 0x16942cd89271852 0x11ec29548f18b42 0x11ec5e9452b89fa 0x30a466c8cff1a0e) (w 0x2b066358b96924f 0x2c9c18983010492 0x2f5c2cd892719ca 0x23c62d085a511e2))) (q (q (w 0x2e2632d83b50d79 0x12d2524ca490f65 0x1d5a5d0c8bb1a32 0x2e225e9c689084e) (w 0x201a5c4c4b514a6 0x266c5c4867d0926 0x312e61484ad0927 0x1e820ffc88703fd)) (q (w 0x34fc573822b17b6 0x12b440a8ce519b6 0x7fc60c821f0c32 0x75c156859b01da) (w 0xbbc18085a50cae 0x2c9c18985ad04e6 0x23c44b3821f178e 0x8ac32c40ed8b42))))) (q (q (q (q (w 0x34f440d881d0856 0x12b42d2859b17e6 0x30a42d08ce511e2 0x2e43b2422b81da) (w 0x7243b586650d56 0x3b647880ed0456 0x2aca115c0791691 0x2ad431b481b81d2)) (q (w 0x166c2d2864d1336 0x18ec31f88770b4e 0x12b41258bc718ca 0x16844b380ed1036) (w 0x221e23d8ad8903b 0x18ec43b86410c9a 0x1aac582875891e3 0x190417a88f095cf))) (q (q (w 0x345a478c87b10ee 0x2fce2588d1d093a 0x7243b58ae70ecd 0x23c411586ed17e6) (w 0xa0c30c82ad01ca 0x92c18181ff1832 0x266c0e682ef0486 0x166c2d286570626)) (q (w 0x339440e82470b4e 0x87c076881b0b42 0x292a076c967095a 0x2c8c13982ad004e) (w 0x3740bb8bc70b4a 0xc4c4ad887c903b 0x21f606e85a1103a 0x16940e68c0111e1)))) (q (q (q (w 0x168440e82470b36 0x5dc027887d1786 0x87c07680dd02e6 0x7245ea40ed92ce) (w 0x18ec326887b10ee 0x1d9c5fb8768839b 0x20760e486890ed6 0x32720e6ccef0399)) (q (w 0x32941808b970392 0x49c0ba80471a4a 0x30ba43ecbc7039a 0x7242fc854b0fba) (w 0x259c5e38245172e 0x169467282bf057a 0xb0c49380ed0b42 0x2e82478c0ed0582))) (q (q (w 0x21f407481730256 0x169c4cd88f11896 0xb0415e8967095a 0x168407682bf0586) (w 0x343c2a08c9c90fb 0xafc43e881d0486 0xb0416185a1057a 0x1bfa076c0ed055e)) (q (w 0x32c31d8b5515d2 0x1d43d2481d81ca 0x305433c487d8cf6 0x25600e809491e3) (w 0x23e2471c0df11c5 0xa4c64f48f981ba 0x292e1238d0e924f 0x306a16ec1c905b9))))))))) (q (q (q (q (q (q (q (q (w 0x129c1cd4ba18fba 0xf5e19a83d68737 0xa9a013c02716c9 0x15345ed42a7815e) (w 0x3060d780c096cb 0xb7a439c32710e5 0x17fc41642df8596 0x274e30089d2905b)) (q (w 0x321a010c1ab0041 0x2c3234bdb8a92 0x24f62e4893c8c8f 0xc1a17bcc4f05ed) (w 0x17344e843078166 0xa1e143895a8b9b 0x25320cac19504a1 0x152427542518616))) (q (q (w 0x253630185b689d7 0x21124adc54d0449 0x17fc13448458392 0x27462558a2e84d3) (w 0x2a9a24cc49915d1 0x126c4234a2f8956 0x211e6428d3e8937 0x172553c5fb1585)) (q (w 0x17dc5fa405d830e 0xf5e19483d69587 0x30ea439c33110e5 0x7244c64ae9861a) (w 0x274e29e89d2931b 0x339259ac4a31669 0x2f5c42246478c8e 0x274618789d0908b)))) (q (q (q (w 0x2d5a5fac62f1a15 0x137c3874b5780a6 0x23a6474851f05ce 0x2dfc2738887195d) (w 0xbf417c82490e22 0x221e122831305de 0x2cdc273850118e5 0x221c15782bf057a)) (q (w 0x12b42d0859b0526 0x221e2d380ed048a 0x140465785291059 0x32145788cc90e22) (w 0x3a4072819a905b 0xfdc19982d497ef 0xb565ab837b07ce 0x306417180bb0335))) (q (q (w 0x16944598705198e 0x1e1c25087708177 0x233447e44a1862a 0x1c1634d88050f6a) (w 0x12b40b980dd0925 0x12b444384929803 0x30564438c6c8927 0x74326842510c9)) (q (w 0x5dc60a841f021a 0x4ec09b849301ba 0x221c07689671802 0xbac1068a748927) (w 0x300609482fd02ea 0x4fc0ba895105a9 0x309c00e895685ab 0x22940b981770276))))) (q (q (q (q (w 0xb542498c2901ba 0x3b44b3821f1802 0x266c40e44938b36 0x5d40b9807901ba) (w 0x18ea40ec81b095a 0x194431f88770c2e 0x207409d81370c9a 0x190230bc81b190a)) (q (w 0x254403c88f90312 0x23e640d817502e6 0x300416a86ed0c2d 0x87c249859b095a) (w 0xb5644380ed12ce 0x1bb40b980dd1529 0x2e2443b4493895a 0x2ea30bc1370276))) (q (q (w 0x87c4cd861701d2 0x124c09b813b095a 0x3b44b3888705aa 0x219421286168177) (w 0xb5609b813b0c9a 0xb5430bc08d0b59 0x259c10f84930176 0x1b9a05dc88701da)) (q (w 0x25440128b5717ee 0x4fc4d0817502e6 0x4ec30b8c2685ab 0x30a406e88a502e6) (w 0x124c2cd80ba8927 0xb544438a5f043e 0x219205dc96701da 0x4ec09b864d04c2)))) (q (q (q (w 0x18ea130c81b103a 0x4dc4578865117e 0x98447c81110276 0x206c25686ed1356) (w 0x297c16a80bb0b36 0x2ee2d080ed12ce 0x2f1c69282170499 0xaf415f812905fa)) (q (w 0x87c69184938582 0x12b4160899b110e 0x259c16a80bb0586 0x90c682461781da) (w 0xafc25686ed04c2 0x2ec16082c3057a 0x259c30b80ed05aa 0x29e4151817284c3))) (q (q (w 0x3b44b382610252 0x2ee2d385a10176 0x2a7a076c213168d 0xb0420f899b01ba) (w 0x14a43e942139336 0x82610482d684c3 0x1632151c5c30a1d 0x2c5c25442c38b86)) (q (w 0x2022287c6e50d42 0x313c402880d0586 0x35042e1850e8b1b 0x1b9e1a087a28c2f) (w 0x185c3708d330d39 0x185e2c685a513de 0x1a7435082c30d35 0x1ed240ecc4f0852)))))) (q (q (q (q (q (w 0x20743dd87b70586 0xb0e627858d0c2e 0x15342a585a50f39 0x170c2d2850e8b1b) (w 0x1fd2287c58d1a52 0x1fd22c6c5a50dce 0x163425446178b4a 0x143e28786e10d3a)) (q (w 0x1a5a2c6ca390d21 0x1a8446b854b0b4a 0x313c28784290d3a 0x1b9e2388d208a1f) (w 0x17e440ec54b1201 0x143c3dd87b70b86 0x16943fb450f989e 0x23e609a8a72910f))) (q (q (w 0x1d520a8c1510db5 0x19d2480c7610682 0x1f424f7c67d0b8a 0x235c3ed4a738b4a) (w 0x2a5605d88d78fae 0x239254fc0750735 0x14a44e94b5780e2 0x1f641098a8e93a7)) (q (w 0x1f5c3ed85850faa 0x2ec10f8a730fb2 0x2e2662687da8427 0x1f3a5fbcc6510f1) (w 0x3006124824509f6 0x1f442a581c91711 0x1f5c05d8c010eb6 0x84e10985a50176)))) (q (q (q (w 0x2ad435e8b050f8d 0x1a62423c8471713 0x1a5c34d8c0193a6 0x1982423c8470852) (w 0x2244238805124a 0x198629c82ef1166 0x27b4330878910d1 0x14b2330c2d50e46)) (q (w 0xce421484f9073e 0x20343508807180a 0x6b439186610f22 0xc4c2d682fb05fa) (w 0x27b410f881505aa 0x300434b46618426 0x211e38288f70852 0x33e42388af917a9))) (q (q (w 0xbbc17d8caf09ce 0x9341068ba290d3 0xafc40a82d510d2 0x87c3308493057a) (w 0x269660289a490d3 0x2be640686a1100e 0x200c2148c1d0b71 0x21a434e8ba39012)) (q (w 0x198633082af15f2 0x297c17786e70d61 0x1ea43dd89ab0626 0xaf45d886fa8dcf) (w 0x274c3d986e7057e 0x1eec3dc87b10f6a 0x112a330c2d50cc2 0x1982373c4c109f2))))) (q (q (q (q (w 0x84c10f8ac50b4a 0x18dc4e986508cc3 0x27b41e186e690d3 0xcac51f81a295f3) (w 0x12f44fc844b07fe 0x1a8456a87cc9763 0x2f7c3fe4c0195b2 0x274c3d94c158ece)) (q (w 0x306e3dd87b10f6a 0x305460d84851801 0x11ac0ad817500da 0x186406580e91762) (w 0x2f1c1398c0f055a 0x27740eb85390606 0xc4c2d682ef042a 0x19841098ac513da))) (q (q (w 0x18620adc21f1166 0xabc60d821f108e 0x18641098ac502b6 0x1a82139c661043e) (w 0x186413987bb134a 0x19840ad82af0e0a 0x9ce10f8213158a 0xafc126820d13b1)) (q (w 0x56c10f88b304e6 0x1a745d187b6849b 0x2b140ad82af049a 0x19fa0adc21f0426) (w 0x161421489c30b1a 0x9ce17a8b04849b 0x2f642c6cb050d61 0xbbc3dd87b90f52)))) (q (q (q (w 0x1c162a082268cc3 0x33e20adc5a502b5 0x2dfc38884e7160a 0xbf417c86b7108f) (w 0x1ade121831305de 0x140427388fd0df5 0xabc15e89a59506 0xb5412386b7158b)) (q (w 0x5da35bc15b0486 0x24e06e88cb0126 0x25444f288690c7d 0x31944344ba39036) (w 0x1fc2434c3031992 0x2e241cf87f31736 0x2c9c391824d0dce 0x87c5d1830710d2))) (q (q (w 0x85417780931036 0xc1e12383130cc2 0x1daa330c11b0d85 0x339430c830718d6) (w 0x84c0ad80930d6e 0x303a183c21f102a 0x274c3fe48699166 0xc1c40588030fea)) (q (w 0x1adc10f88690c32 0x27b418982150a72 0xc1e109815b0126 0x1f2c49283cb0ed1) (w 0xc1e2d283068797 0xc1c11589530399 0x56c04986b71036 0x339456041cd8426))))))) (q (q (q (q (q (q (w 0x90c5258541060f 0x1adc12381cd057a 0x56e109815b0126 0xbf417c8847195d) (w 0x736562831305de 0x5dc00e80930079 0x92406e88731196 0x91416a81cc8127)) (q (w 0x26920e6c0930492 0xc4c15782bd048a 0x84c0ad80930492 0x1ade2a68ba48c33) (w 0x33e45cb81c9154a 0xd0a423c2150492 0xdfc37e879507aa 0x102c206804306a6))) (q (q (w 0x13542ef8bbb17fa 0xcac1f581a70b66 0x2b6423584bd0896 0x9342c280cb01ca) (w 0xa0c59982ac8087 0x1dac46f87cc81cb 0x2032021c7230086 0x392126c6c10796)) (q (w 0x10e12682ef0086 0x396074802702ed 0x2574126ca390d5d 0x1e943d387550f2a) (w 0x339410f80430a9a 0x1ee42c687a88087 0x211c59380430f76 0x186407282ef0126)))) (q (q (q (w 0x10e109815b039a 0x10c3b386090f45 0x84c0ad81cd19ca 0x10c18886188087) (w 0xffc51f80848087 0x121425e89f90896 0x22ac0d3434392d6 0x13e437383e7064e)) (q (w 0x5d4029846286ff 0xfd419581a7027a 0x1e221e5c4bd0896 0x278c3c8878d15b2) (w 0xeec1e5846b0902 0xd0c18181b306fe 0x39417782150496 0x254c049821f0626))) (q (q (w 0x91435b83068687 0x7340218343057a 0x10e109815b0492 0x1b5433681810d21) (w 0x7360c0865a82b7 0x10c627821f1a61 0x10c69442139356 0x10c6278a948687)) (q (w 0xf2e515868086ff 0x1636372817b0d85 0x139a161c0430585 0x2dfa304c2fb05f2) (w 0x2a2a30cc2fb05f2 0x1e3235bc4bf105e 0x11ac4d6879115b2 0xb7c220843b0d6e))))) (q (q (q (q (w 0x16943ee4847835a 0x12f4641841f151e 0x14040da8ad908d6 0x16b42738cc90e22) (w 0xbe417d82ef108e 0x1ada423c2c10626 0x110421d8869935a 0x1f9c3c48b7f05be)) (q (w 0xc4c17d82f9108e 0x87c1bf82c30582 0xbf458042138426 0x87c69582128587) (w 0x84c67283428427 0x3272109c21f1a56 0x143c2734343857a 0x9141a1831305f2))) (q (q (w 0x10c62782130492 0xf2c0bd81cc8687 0xdfe021850e839b 0x10c62783431a75) (w 0x2e945498a8a8687 0x33e41cf8aa10876 0x11ac23884bf097a 0x2dfc38884e715b2)) (q (w 0xbbc52f82f9195e 0x12f421d8ab68a1f 0x8542878d3a908f 0xc4c05d88d70492) (w 0x313c10983430582 0xdfc44340438086 0x2e921a1c0430a96 0xc4c10a824905f2)))) (q (q (q (w 0x9343ca437f8582 0x1f32126c5850eaa 0xce2126c24d1776 0x934628876f155e) (w 0x10ec20f80cb0366 0xa1c070803d021e 0xdfc181828d10e6 0x207405d821514e6)) (q (w 0x9242a6854b0626 0x10c1a182c10496 0x10c2a586170426 0x9365918ba48177) (w 0x85412680bb110d 0x152c1a182c10626 0x84c12480430a9a 0xe7c1cd40438b36))) (q (q (w 0x84e67985f88177 0x1dc2126c3af0735 0x87460c434397fa 0x1ecc2148698843b) (w 0x10e2d0804286ff 0x1cc43538b050e3d 0x73c541450f8e5a 0x2ad43e841cf8a02)) (q (w 0x185e3ed87d70faa 0x1d6a353c1f911d1 0x7243b28665132a 0x1d5c212875a903b) (w 0x20760e4881d110f 0x20443f985490f41 0x2eea455c5f91023 0x16145ad48d7884a)))))) (q (q (q (q (q (w 0x1c74393868511bf 0x1cb4395872f0e62 0x1d844e18ab48e4f 0x1d5c3b587670eca) (w 0x23a663587688e57 0x1d9c3b288df0ec1 0x1da434487570ed6 0x199405c86aa91bf)) (q (w 0x7243b587650eb6 0xbec0fc8c188173 0x34244b487a4924b 0x2ab46644995900a) (w 0xbec57885010e22 0x269664282ef05f2 0x32144d28c6b0e55 0x1824474472b9086))) (q (q (w 0x1cae64288430e56 0xbe417d89251511 0x72467288aa91d3 0x22cc39588e911be) (w 0xbe417d8a888e57 0x15243cb48df8e2a 0x73c3e748e98fa2 0xaf44cc8843193a)) (q (w 0x22cc18986a7055e 0x26920e7c233046e 0x8dc0e786a7924a 0x20b43e741cf9166) (w 0x8cc11b82f9124a 0x22cc0e782c10626 0x214466441cf874a 0x8cc154899b1132)))) (q (q (q (w 0xabc15e81d91332 0x73c17e8313157e 0x73e02183a50b4a 0xaa4183853d1991) (w 0xc1e1198237057a 0x185c61488111869 0x265205ccce50172 0x8f405c87d91852)) (q (w 0x20742fc40b99336 0x33ac36b461799ca 0x185a40ec2790cde 0x1f6230bc81d1022) (w 0x37440e8617132a 0xb041898303050e 0x8f411985a50172 0x14045478ba08173))) (q (q (w 0xc4c17f8cc909ce 0x8dc05c899b060e 0x2a3a30bc5a50466 0x139c2808ba1084a) (w 0x31ec5918d370f9e 0x8cc2d28617157e 0xe940e780b9046e 0x10c39340b98086)) (q (w 0x1bec2148850839f 0xaa444c8a831992 0xc4c15782bd1332 0x1a9c154c233046e) (w 0x10c45981cf046e 0x21a428741cf8b4a 0x2af446f82df0882 0x10c38c87250e5e))))) (q (q (q (q (w 0xb0418982ef0172 0x24944e98af0874b 0x8dc66488b31742 0x18242d2821505f2) (w 0xbe444c83a5046e 0x10c0e782c10626 0xbdc1218492839f 0x76415e820b1512)) (q (w 0xbdc2d282a885ef 0x73c17e8313157e 0x1caa0e7c0b90086 0x16941838313046e) (w 0xaa60e780430e2a 0x1dac3b38ab50ec9 0xc1e0e488aa85ef 0x43a17bcce505ee))) (q (q (w 0x1d821d2c4c111da 0xe9420f82f7060e 0xc0c146828701c2 0x8cc11e823719ca) (w 0x2dfa143c2c10626 0x22645d085011052 0x2e414382ff1a6e 0x1c542d28233046e)) (q (w 0xc4c1778043039e 0x2dea05cc2a90582 0x2e440287f70dee 0x73c67282930b4a) (w 0x8fc46f88b48173 0x2e412281cf8492 0x10943dd40438086 0x168402140b98fb6)))) (q (q (q (w 0xa1e2e188068087 0x2024154c5c31019 0xbde2e189d08583 0x14042da84f71861) (w 0x5ec35f43039992 0xaf459343078d3a 0x143e2a2879c8927 0x1b8a021c5a70085)) (q (w 0x1a9e36f8617973e 0xf2c35181870cb9 0x14f43b041cd839a 0x338c36543cb8eca) (w 0x1d6c2e787d68def 0x1c662e787648e2b 0x20143da84250fa9 0x1c9e44387688e4b))) (q (q (w 0x1cae3ad85d30fa5 0x3062397c11b1669 0x4a432048298336 0x175437f482d826e) (w 0x7ec62f486990f6 0x4244ac8104910f 0x1d942ea87c69157 0x1da42e4880c916b)) (q (w 0x4dc09d864c91bf 0x143e28787f091db 0x143c2a185490f3d 0x1d842a487548a1f) (w 0xd6c1ae810a924b 0x265665487ba92b3 0x240658b85c91201 0x1e524ccc5c90f4d)))))))) (q (q (q (q (q (q (q (w 0x129625286d50956 0x9144d2c55d181d 0x117425f89f915f2 0x206c2cd800315a6) (w 0x7446580810cae 0x206e0f780e902ee 0x7b44ba82f50f4d 0x1d5a4bac7550d5e)) (q (w 0x27f44ba84a717be 0x1b404089ff1036 0x3a4088812b02ee 0x168416a80e902e6) (w 0x12ac3cd42d59112 0x12ac3ce47578db2 0x12ac3d0481b8db6 0x12ac34649758dbe))) (q (q (w 0x169c16a49d38d02 0x128c3ce42d59042 0x128c3d047c38f86 0x128c5b14a2b8f8e) (w 0x29ce2db8a3992ba 0x238216ac5a705a9 0x1e9a544c6290956 0xf9a545c6e50956)) (q (w 0x7bc23484670902 0x2a4e25587a2951f 0x2a5636e84ab0f3d 0x2a52549ca930dc1) (w 0x169c4444aad9216 0x3c009863e956b 0x1ee425387a4957b 0x2b164a98ab49583)))) (q (q (q (w 0x2b144f98b491569 0x14c5474b0185aa 0x2b144f9813d1602 0x169c55a85a105aa) (w 0xb542d3882085ab 0x1c2c26e870c85ab 0x1c3625f81ee8e17 0x137626e84df0ac1)) (q (w 0x240e176824f1205 0x2a3e3aa84a30eb1 0x2ad63e684a30f4d 0x2a2600780131511) (w 0x1c6e38d84a30e3d 0x2b1635784a30d65 0x2c065e8837708c1 0xb5436484ab0e71))) (q (q (w 0x2a260048a888957 0x2a4c2f488f71515 0x10d44e982b9083e 0x7bc50588d90972) (w 0x287247bc4ab1112 0x278c4ba49d3952e 0xe7c4e98aad07b6 0x2a243ab81ef11ee)) (q (w 0x168c40d859911b2 0x26ba1edca8b1112 0x7ba47bc9b90822 0x287647b8a0b897a) (w 0x22243ab8a8907b6 0x22242cf84a503de 0xb6649382d887b7 0xf6c2418a89137d))))) (q (q (q (q (w 0x1d1a493c75703de 0x1e3419c4a97946e 0x2ab621984310fd6 0x6b40d883030fd5) (w 0x222c20d43038366 0xd8c25b82af0572 0x7bc24084830672 0x3114491841a9667)) (q (w 0x147c22c8377083a 0x149c2948a95140e 0x206c2c284f716f2 0x133c2cc85a311b2) (w 0x278c19c897506b2 0x2a4c2558a891516 0x120c2f985e90eae 0x249c25b839f0902))) (q (q (w 0xf6e2cf83db03de 0x107c51389870835 0x2222255c1ef0bd2 0x10c426043db87b6) (w 0x206e2f485b48eaf 0x20121edc3db0949 0x20343ff867b13ee 0x4c4f044a58f4a)) (q (w 0x15b2444c009001e 0x3ac55948d9827e 0x2972493c3db1247 0x17a45394975824a) (w 0x2edc39c4a73883e 0x21446604a8985aa 0x26b40048abd0f22 0x107c2f4870b0606)))) (q (q (q (w 0x1492181c1ef0906 0x11741818ad3045a 0x5dc0b9813f027a 0x133c2cf85a3082e) (w 0xf6c2418aad0572 0x7bc21a841b085a 0x1c2e25187c48607 0x1e7a4d6c0eb02e5)) (q (w 0x2144515470b8e16 0xe342d185310f86 0x222415c89b9156a 0x2a2418189db139e) (w 0x107c21a870d0836 0x22dc269430383de 0xc0e181883e89a7 0x12fa298cb9502e5))) (q (q (w 0x21464fd870d9396 0x7bc18189f11042 0x21464f888508607 0x1a32545c4a70f4d) (w 0x13841894a938852 0x2ab651b8650952b 0x20a2559c0eb0839 0xd245594829834a)) (q (w 0xcbc1ed83e913c2 0xd260f788210862 0x128e3d184a30f91 0x1d5e0f787570605) (w 0x67c4144ab39042 0x25242bd84689053 0x2a2c3dd4abd86ee 0x1ac425386ae9517)))))) (q (q (q (q (q (w 0x1ae10b806a9693 0x2d6e3db84a70f45 0xcb419384ab1511 0x146c57144ab8662) (w 0x3c459c84d10a37 0x5cc2708b59004a 0xb5409f856d02ea 0x264c2b04b6387b6)) (q (w 0x17be23585ef0bd2 0xbd42f789a71401 0x464253879d0eaa 0xc9c16a859d16c6) (w 0x106c15c8365083e 0x2b0441f8a8910b6 0xc0c4fc84851692 0xd963ab8ab303de))) (q (q (w 0x12aa2f7c8d907b5 0x27e41b28b5b0b0a 0x2b0418181ef107e 0x5e2181c7571516) (w 0x129c39c43659672 0x1a3a255c2d50e76 0x20823abc68d094e 0x10cc410483f8b32)) (q (w 0x264e18181ef0982 0x130421f843310a1 0xc0e4c981ef0606 0x252428c8a107b5) (w 0x2174433810903be 0x7bc25b83db01be 0xa420e41df8606 0xf6c075886782ee)))) (q (q (q (w 0x5d402889029327 0x245c4c989e10276 0x28e41fb8921151e 0x22244ed83db0672) (w 0x7bc25b82d513ce 0x131c4e78303070e 0x1f0c385859f0946 0x1072544c8210b46)) (q (w 0x7bc25b83db0a62 0x2f9442845318606 0x2ace1ed82d500fe 0x37c38d897713d1) (w 0x32c07383491566 0x1f0c54483590a62 0xf6c4e7859f0b46 0xc0c16a89e71042))) (q (q (w 0x12f21a4c8210b32 0x242c515471b886a 0xc0c1cf81ef04be 0x273c44489db1042) (w 0x1c6c0f7490b956a 0x168c48587c28e37 0x16641a4870b1042 0x4ec31f43499042)) (q (w 0x3c40bb470b826e 0x272c12f490b906e 0x2a2618181ef0776 0x161426389210ea5) (w 0x1e24660888f027e 0x3c3c687811342 0xd241ed82d50012 0x2de620889d296c7))))) (q (q (q (q (w 0x240c31f8b3d14ed 0x3ac09f85ef1276 0xd6449085310eca 0x22dc22783031396) (w 0x1fcc26382d50e92 0x1fec2cf88030b46 0xd240f783db1512 0x24865bc8a0a9207)) (q (w 0x2a2440288cd1206 0x167c18185a316c6 0x240e1a483db116e 0x240c3c88a89100d) (w 0x29d417649038692 0x25043af813f1276 0x1d42d187dd037e 0xefc11f86711102))) (q (q (w 0x1d0c3f087e304e2 0xcc40d883350f36 0x167c45b89030366 0xf6c16a81ef0bd2) (w 0x22061a4844f0606 0x240e1a4885503dd 0x25dc09e88510e59 0x1d2c40489310c76)) (q (w 0xf6c45b859f05aa 0x28dc4d848518692 0x24ee2c2854f0bd2 0xc0c49d8b33152d) (w 0x129416a834908d6 0x3ac06f841b10a2 0xcc1ac85310196 0x153c18184811396)))) (q (q (q (w 0x7bc45b8b631102 0x167c2d1834907b6 0xf6c45b8b631242 0x168c2cf83490606) (w 0x1cc45598876894b 0xd64298825501d6 0x167c18181ef1396 0x1fe416a874f0f22)) (q (w 0x24841ed88b70b46 0x200440587f9098e 0x168c2528791101a 0x22041a483030b3e) (w 0x8ac49384d2894b 0xcc419a83c307b6 0xc0c440854f094a 0x2802252c5990692))) (q (q (w 0x27ec4f889e31736 0x12944fe8a8b0902 0xc0c0f78349073e 0x101e203875489a7) (w 0x112c06d89351345 0x1d5450589f907ea 0x4645a489f3094e 0x4fc09c812b027a)) (q (w 0x7bc4e989030222 0x113c18183db05aa 0x27f44fd84d30692 0x129454584a513e2) (w 0x2146068898c89a7 0x278c5a4896f1401 0xc0c2358481090a 0x27f44fd81ef0692))))))) (q (q (q (q (q (w 0x1ada440c4a513e2 0x220425e84390b2a 0xd244f88a8b0eaa 0x129408c84a709a6) (w 0x23ea35bc1ef05aa 0xb540ba817309a2 0xd241ed813f094a 0xd8c52c46b78d6e)) (q (w 0xc0c4fd89f10672 0x12f424089eb094a 0x7bc35b84d30886 0x167c41043498692) (w 0xbd456c84a2894b 0x2ad42358ac5094a 0x23cc26780888947 0x2a3c251860d0776))) (q (q (w 0x20844ed8889139e 0xc0c1c381ef0692 0x134e2cf89fa8947 0x1e7235bc0eb17d1) (w 0xae42148a01134e 0x46456089e3094e 0x134c2ce84ab13e2 0xc0c16a81ef0b3e)) (q (w 0x147c35b8a0689a7 0xf6c45b84cf0a62 0xae420345318692 0x4645608b5b094e) (w 0x101e16a84ab1516 0x278c1ac88f30a61 0x7bc24083031396 0x6b4168887e8a63)))) (q (q (q (w 0x8fc50346b78366 0x14c4007831f15a6 0x134c20384cf0d6e 0xb542518481090a) (w 0x106e20d81ef0692 0x147c012822d0109 0xddc479817302ea 0xcc32a8a0708ba)) (q (w 0x16644fd89f113c6 0x7bc20d883f0902 0x106e1a4830307b6 0x129451c8bf91415) (w 0x106c2f489cf0572 0x128e16a89e713d2 0x208425184330979 0xf1a251c41b03de))) (q (q (w 0x17dc11f89ff1796 0x134e25384ab05aa 0xf0c12a823d13fd 0x160426284d31402) (w 0x1e7409c83dd0c56 0x21544fc844b07fa 0x7bc505859d13da 0x12ac446830307b6)) (q (w 0x4642538ac113e2 0xb5420d84a30b3e 0x1ada12ac59f0eae 0x282c47b8411159e) (w 0xf6c16a81ef080e 0x106c2518349111a 0x1a5450e425584aa 0x22340f782550eae))))) (q (q (q (w 0x95620d84a30692 0x2abc48244078b2a 0x7bc1a4888d0b32 0x12ae2cc89f08823) (w 0x128c12a84070822 0x212428d42558836 0x942cf8b5901e2 0x17bc0b9817509c2)) (q (w 0xf6c09f89a105aa 0x20bc50544078692 0x119423389f107ba 0x129409f84070b3e) (w 0xf7612a830307b6 0x101e488894902e9 0x278c1fb899313c2 0x1f0c40d84f71456))) (q (q (w 0x12dc48b85a3099e 0xd241ed830303de 0xae444489db1042 0x282a208c2d513ce) (w 0xae451c841114e6 0xb544f489e7139e 0x66a208c3dd04aa 0xb5452082ed03fa)) (q (w 0x7e4042441b8692 0x2bc4f882ed0066 0x9420d800b01ce 0x12042f7817302ea) (w 0x4fc4d0830303de 0x251c34907b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,6973684503214254375056),(19,6973707030560253272199),(22,12550848575),(23,109413622153383),(25,8412728724089973784721),(31,62871522033746114272919691),(32,1085496717980590253),(33,136351723815006),(44,8966180598543021457582),(46,136128234229114510654125435729395507666950),(48,779209057533853835),(52,66498447197157976588845200),(53,112160656171146),(67,95668115996815),(68,1062978719844090060),(70,6789163014883785252999),(73,1085491217536639129),(74,114910240563337),(92,1008923972597653593),(93,941308952808382478),(96,815238954265763984),(103,963870386016215063),(107,10603716638),(114,6973707030560253403271),(118,1067478468093370536),(138,4243021385370123362333),(140,117660227911766),(142,123615100291544634567647238),(145,33248374904214966652682271),(150,8264983604474263158880),(162,878304192523108507),(163,564566551271195428713596698780),(168,1035914781552861214),(173,8043492068451037167649),(184,716158662683549838),(201,2170465435547780508135207559380998),(202,247607957310063223079140941863),(203,132506252443793),(204,8412526041763293757582),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,1000293334364073782189368819741),(209,873791246241448070),(210,873793445264703622),(211,873797843311214726),(218,107214464712872),(224,2089335797133173826439968242941962),(226,10847144907794660253702),(227,1058466323049701515),(228,516155),(230,711654513233231905),(231,1085468127053725742),(239,995413725417734239),(240,3579064714900315496473),(244,252231819058208790),(247,1835103),(249,1058466873409249419),(255,837765199746654367),(256,1053937981860438154),(257,128655344099466),(258,1053944579064422538),(260,4501496479333822644269),(261,95663820357678),(265,73148055704841109252063294),(269,66498447057536491931697290),(270,8855504637700055998634),(277,120407194738827),(279,36876296268389995665547306),(294,4169428079254035374094),(296,56628540203022),(298,12483493983),(302,14905523218638552064018),(303,8892357587952868188354),(304,8634085101539662078048),(308,563013731606028348),(310,851282596369686674),(311,1089973376620331187),(312,1089971177462849682),(313,4612231017210325721117),(314,1089973376620322962),(316,711654512695975969),(323,131949650665584),(325,131956429430928),(333,56826413369817163855487014),(337,2596457949340327161232015558926418),(338,1040418383730794526),(339,103366643605651),(340,136347697217651),(345,123617129618052973334986786),(347,7896048723000072126550),(352,136355683197048),(353,120409073991837),(356,75263159416390583672053896),(362,1499231),(363,549472143847866410),(364,7896026205551489114135),(365,549472143847800858),(366,549471593488007194),(367,123709555024025),(370,8302030238648714092574),(379,4722929496050287108127),(385,1704031),(386,8633923006042299809964),(387,8928926776787827171359),(388,12617965749),(402,14794739153262386675778),(414,436896997912944662),(415,12550865077),(417,117654052954134),(419,12027736546106405347334),(420,1917023),(421,126457260597382),(434,58639506901844915670564998),(436,1049431081818857606),(439,6715263404610951700495),(441,120406858768467),(444,119860459298954),(445,1053962723422060682),(447,8634040080387332194393),(449,1026942225639629000),(450,129207784546474),(461,463918595744325646),(466,557138306461838821665126088838),(468,12214329375),(476,9187505493132220842129),(482,3468402267056396263453),(483,4464503913093844484121),(485,1080990366889271354),(487,6899911040468084047902),(489,828755250437603476),(491,8892389116998885998797),(492,12470512453668838203410),(493,1294431),(494,136355750543455),(498,990912328639144093),(499,1089988771796639890),(500,1089990970819895442),(515,129207784169611),(520,136354072821855),(522,136355549880520),(524,8080642289268698595479),(525,599221618890086880230872498271),(535,8412692696941886718105),(542,9187505488733100589209),(546,1026942225639678146),(548,783719253492711558),(550,819754099772031030),(552,106994436563929452900040754),(574,96217938968721),(575,2515266406971510306941989988876316),(579,8412710713539151020189),(584,123160135155868),(585,12282405021),(588,4243188036150737166358),(589,74959156848846727807688736),(590,549501283456376894),(591,123709823754381),(592,1089988763675459651),(593,1089992620556902495),(596,396364600662286361),(597,16711983199),(612,544999333096251417),(613,1094503917571096746),(614,563012083009781840),(615,1859799),(616,128657558593683),(618,70376865177688),(619,2535600817311215543840439949131810),(620,73148682903179255057121453),(622,16175112400),(624,136355885326525),(627,1116991675178483832),(628,8375366807148838051878),(629,3837386685927263756335),(632,716156463526002742),(634,981886983818403975),(636,15101239504),(637,12550856885),(638,79173159493713),(639,13282160193960348811304),(640,9150675030637351862389),(643,1080992019110232232),(644,1117020816129196200),(645,1013422628717961364),(647,15705358447),(648,563012083009732682),(649,1022419932166848682),(650,3984978655114472939567),(653,604188190085763268651303256211),(661,702640713217318993),(662,4464621033075723927632),(667,8892384613399460028624),(668,131957301805228),(681,124806650757288),(684,9003105606939358675099),(694,873801694353547418),(696,4280162600086766542898),(697,4501523521823851372599),(698,10671538315),(708,4612231017210392829981),(709,752161615071535118),(710,711654511353274393),(711,136355885498580),(712,134706416558269),(713,136355885252788),(726,1080965077316993168),(733,121510666248348),(742,4280162589091381600311),(747,117572611304058400652607546),(748,117659354923094),(759,986394983640031327),(771,2028448957264014187361744988487686),(772,1116996623987441784),(773,851243555451494426),(774,8412728729037172129949),(775,15089887040847405711394),(776,3350805),(777,3350817),(778,14499591230488700059682),(779,614087778549924109351291125790),(780,1089975026223218802),(781,990912324880752787),(783,14905428604010761609222),(784,8670987648018593210506),(785,297135834677144667480610062360),(787,3350841),(788,711649014735487006),(789,102266796662930),(790,3187015),(791,1085496717980950733),(792,3318099),(793,14942313105852063088706),(794,15052993570294320398402),(795,1035908187906162790),(797,1089951383434608754),(798,1026924630164873355),(799,1080944184179867760),(800,702641815480746012),(801,4722911480553876881455),(803,133055269396603),(805,118208171581587),(806,1116972981198831736),(807,67707778714526292569571424),(808,1053922586415644778),(809,15705358563),(810,2040035),(811,1859767),(815,4612167936026263920666),(816,702629717698109467),(833,684627416971264024),(850,4722803380417313628177),(851,614090803520939407124495532062),(854,563003285842886688),(866,396364600662482975),(867,436899747296051263),(883,9150598488137800417432),(884,542278793643060787966607294496),(886,123159933321309),(888,12416393279),(889,8892384605151780503753),(891,1089973375009251358),(893,963869287847886934),(895,981864992377716826),(896,851272699154243614),(897,391843957598208031),(898,508940845907755022),(900,6715331000391569465398),(901,8855279415932480438384),(902,8412728727938197422274),(903,1026919683100868776),(904,98967590600828),(906,1089994267609227360),(908,1080966173405634672),(909,120960708714591),(913,123709689503900),(914,9150666047630171045977),(915,9150593984536695742522),(916,1089950282312196177),(917,1053965470590263392),(919,3948017612972643278877),(999,1008905284121591904),(1031,914292853273387078),(1032,16108011631),(1033,8154037410059590139964),(1034,131956831797359),(1035,4058562945234340405265),(1036,4058747620858488348719),(1038,1008893188419747873),(1039,544983389170819097),(1040,14631485535),(1041,770176013581017102),(1042,4722803380417380745247),(1043,8855473062466563088465),(1044,8855495607955443761286),(1045,15839617219),(1046,6899798441129537486876),(1047,1026940026280878283),(1048,1058448728514674830),(1049,4058747601066272350250),(1050,100065759191064),(1051,10671513742),(1052,8670739917045080899614),(1053,87421443227783),(1054,65289816507438526236926088),(1055,16711893087),(1056,128657491705979),(1057,131957100691567),(1058,8634112154469883305998),(1059,8892357587952868016281),(1060,8965991420966902775942),(1061,136355885252793),(1062,4464621033075656671270),(1063,4722911480553876947000),(1064,4243142982560129671193),(1065,4722915980854365380670),(1066,8412728728488691384474),(1067,66498926812511039862808716),(1068,1121520012542247048),(1069,123709018415257),(1070,118208171548814),(1071,118208171557017),(1072,131953610055734),(1073,716157013415608374),(1074,963850593868234838),(1075,7969961829221803409543),(1076,8043618165941666365563),(1077,55011991514685236757053486),(1078,132506252411081),(1079,4722803382616404000799),(1080,123709756670109),(1081,132506252288153),(1082,14631256187),(1083,80273610948732),(1084,1008886590141939808),(1085,837749804301860922),(1086,1116971880478531599),(1087,102266930888860),(1089,123153356161078),(1090,16710811702),(1091,1058470171944280203),(1092,14631329887),(1093,995414277253963912),(1094,14765744323),(1095,819735405792378934),(1096,824246153252077704),(1097,9150593984536427307062),(1098,963874229877948462),(1099,851283146326614140),(1100,12080611374),(1101,14315123807345938333762),(1102,102265185591326),(1103,131951999442974),(1104,96217939001483),(1105,87421510426771),(1106,102815008759955),(1107,12550815917),(1108,986391133402873998),(1109,55616786497414924738887814),(1110,716150965162065966),(1111,842260551895662682),(1112,842269348257251467),(1113,16242229475),(1114,1080983769819603056),(1115,120410952949907),(1116,74959267578856266007511130),(1117,131951059804241),(1118,86870076629022),(1119,36876480672772091640733722),(1120,16644833409),(1121,131951596937240),(1122,121508719665298),(1123,68917073743773313179074713),(1124,4612122919273658318877),(1125,1013410532143865992),(1126,1090003059340124272),(1127,954867036932235413),(1128,1080992564033478686),(1129,126454441304094),(1130,8929260079443331440723),(1131,4464630033127280664598),(1132,986394983640031391),(1133,103366643851434),(1134,121508115734677),(1135,136351925100664),(1136,80273610948686),(1137,968361341193633816),(1138,495421800084398094),(1139,133056611369071),(1140,126458870489184),(1141,131957100232815),(1142,9150427321111833264248),(1143,1053965469784858720),(1144,1089950282311655439),(1145,16108069073),(1146,1116996073896181912),(1148,120409074057373),(1149,7896026202252887867535),(1150,4722911482202070384665),(1151,517946946456313882),(1152,1035930177131700295),(1154,9187505493132220924098),(1155,75264524628598619060584605),(1156,120409073901718),(1157,7896026206101245640838),(1158,8080646800016091431062),(1159,117655596744790),(1160,129207784136843),(1161,94018915745931),(1162,118761685803158),(1163,118210050646163),(1164,8486484158686758821927),(1165,1058442130840871051),(1166,1058449279075721355),(1167,120407194837142),(1169,118208171483271),(1170,126456320352314),(1172,102815008735379),(1173,851282596570955932),(1174,129205167038618),(1175,990894733030301844),(1176,14429339750),(1177,7651246166),(1179,118209916428351),(1180,102816753819802),(1182,4722929492202868924445),(1183,120409073901710),(1185,8633918497494601515146),(1186,12550840490),(1187,4169459600052776591377),(1189,1116979576859156510),(1190,544999333096521784),(1191,1058470170803527855),(1192,100615985512595),(1193,120408805466259),(1194,252231819058208793),(1195,56524071171448703609356424),(1196,7416487435122425118868),(1197,355818458577190926),(1198,133049028091982),(1199,136347294523470),(1200,16711041110),(1201,8053997654),(1202,4464391319254533922841),(1203,6752219970094074937391),(1204,508960090381475872),(1205,120407194837134),(1206,56826413369817163788238870),(1208,1507389),(1209,4612235524110098776114),(1210,66498742214450520075165836),(1212,15705260155),(1213,8633913992245169733770),(1214,806178421918326806),(1215,8486322025257252348046),(1216,9150639005139001606187),(1217,3800308533151081553942),(1218,5030641769895663112414069523923122),(1219,4722911482202137485337),(1220,68916704763853643288092819),(1221,990912328639144095),(1222,517946396499173398),(1223,12215107647),(1224,4612235521361185693756),(1226,133055269265494),(1227,132503232036894),(1228,8255029307),(1229,1117015867252736089),(1230,1085497268072218825),(1231,986391134678106271),(1232,14698438810),(1233,716154810164428846),(1234,72846451619424478499815596),(1236,1094495120404332698),(1237,16242131067),(1238,118208171556999),(1239,1058469622188753101),(1241,38690090862213657396699161),(1242,8412710712439907877058),(1243,74962293209726508034818248),(1244,8412728726839155589314),(1245,9187505493132019597506),(1246,4612235524110098907218),(1247,8412728725739174199490),(1248,83570467921944),(1249,9150422813659485626426),(1250,129207784521837),(1251,562982392370028573),(1252,9150404784419448447030),(1253,8412728729038447247554),(1254,4058639514674678546449),(1256,576527827814703135),(1258,265742617940377622),(1259,1058466323049431179),(1260,131957167767722),(1261,15369715807),(1262,131953543463056),(1263,8154442781860312883387),(1265,8892357587952331268290),(1266,87421510361227),(1269,15101264077),(1270,1117016417008984216),(1271,128652525133840),(1272,15369683039),(1273,963850593868234847),(1274,1507501),(1275,563012083009576977),(1276,15101296841),(1277,14362894431),(1281,1053910488633172043),(1282,1117012562409168989),(1283,1080993118353596618),(1284,544965794837291033),(1286,4538335941879778246681),(1287,6715398548333900587023),(1288,950327147246575638),(1289,15772459226),(1290,123709823754385),(1291,4612235518061576962110),(1292,2028466290842674116885172300431366),(1293,4501275802401184669725),(1295,986391685037965471),(1296,8670992143371883397274),(1297,71032767710572707816292511),(1298,9150548930945954291766),(1299,8412728726838417309849),(1300,73450951463264434129682626),(1302,96218677321870),(1303,4722915984151893491743),(1304,102816686415900),(1305,36875705900513246224801823),(1306,517946396431925270),(1309,131955691233424),(1310,4464575989931483717654),(1311,990879339733221515),(1312,1089975025887764626),(1313,73146911988722182323912850),(1314,34760565381070958293868591),(1315,963853889651286094),(1316,8634085150470546735193),(1317,12080783472),(1318,70730278001255868624634050),(1319,4722911480553876873233),(1320,1058448728716075162),(1321,38690238350587407785787421),(1322,8929233021562488823895),(1323,508960090113040416),(1325,10671570959),(1326,66498742214450520209424524),(1327,12550865053),(1328,65893172346843405939556384),(1329,9187325328253854843050),(1330,8929066404872709161106),(1331,544997684231815238),(1332,4058644027621698166801),(1333,4722929493302515032126),(1334,4243215057748501389391),(1335,123708816728209),(1336,98416962257043),(1338,1053937981860438159),(1340,102816283877533),(1341,8633918497494601556122),(1342,132507057791192),(1343,1540153),(1344,4722911482202070376473),(1345,810742502202212376),(1346,4464391319254533873686),(1347,4612231014461546618911),(1350,846779545692659851),(1352,4501523517975896342554),(1353,684613669787197518),(1354,136355885326520),(1356,3468402267055859392541),(1357,806210857444040729),(1358,102266258841655),(1359,3800421136337515962385),(1360,8892344068353730928655),(1361,120960977551443),(1362,4722884457306241327166),(1363,2535600816101219682461846952337442),(1364,1121498023584841758),(1365,563003285574426704),(1366,4746445367458847277376869625634908),(1367,8929282601297611768013),(1368,1094495670428213395),(1371,8892357587952868163778),(1372,562999986703556637),(1373,8929070911221921120426),(1374,8966176086142133330059),(1375,12617965721),(1377,12215238719),(1379,891355518376336011034943488072),(1380,4722929499351238410332),(1381,1094504467595583690),(1382,127004197142558),(1384,16711647385),(1385,8670987639222433071242),(1386,4464630029828476837910),(1387,109960827576454),(1388,563016481593065532),(1389,16711647415),(1390,1121524962492252266),(1391,16443179189),(1392,16645005524),(1393,1094477525197996179),(1394,900812294048522374),(1395,539798077934985047591614906426),(1396,391843957598109727),(1397,37783396492984789552783385),(1398,3800466176732373311510),(1399,1058448728715903115),(1400,1053941280395296874),(1401,58639839069350577686372486),(1402,837769594638655542),(1403,986403780672577695),(1404,74962256266689966742110352),(1405,851283146058317978),(1406,102816485294234),(1407,12617949337),(1408,990912328639283339),(1409,12214722614),(1410,4612231017210325729309),(1411,1121528814205870288),(1412,1058449279075868826),(1413,819750797277257782),(1414,8486322025257252274310),(1415,136901412306998),(1416,616566986015765833424005963970),(1417,102815008792718),(1418,120411087610010),(1419,126452159406151),(1420,1008921775722152029),(1421,1094478076094881962),(1422,136901748301977),(1423,896308694488260742),(1424,1058470171877130378),(1425,12147990681),(1426,132503366434870),(1427,12349513885),(1428,1080963972637270070),(1429,851280396406726710),(1430,100067638911030),(1431,103366643761299),(1432,100063209373750),(1434,481935743771074586),(1435,101716369547318),(1436,873796744135131270),(1437,4464548966684519170080),(1438,8929066404873044705419),(1439,1013429777423040668),(1440,986391685037899935),(1441,8412728727937257545882),(1442,118208171458695),(1443,1026919682631098536),(1445,71031845152647555654205520),(1446,129204025663563),(1447,680106771759169623),(1448,8855495625550381531290),(1449,986404327542382734),(1450,824246153117778006),(1451,495421800084398097),(1452,963870386017198219),(1454,1089992620221554834),(1455,8486511180284925698087),(1456,644075224014643238),(1458,3800466176182080364561),(1459,87421711663243),(1460,86871082655759),(1461,564568667813847574484354433192),(1462,963873686364217430),(1463,95118293155988),(1464,396364601467789343),(1465,1058469622188712090),(1466,102815008792726),(1467,1085496717980688557),(1470,133052651946000),(1471,1089970077414260850),(1472,125356406595719),(1473,8412589094907325833362),(1474,6863008549519725232191),(1475,6863008530825745580095),(1477,96217938993287),(1478,981886985562701887),(1479,120407194804371),(1480,7969822201690302128264),(1481,819741997224288271),(1482,133055739748507),(1483,837768498281513018),(1484,102266796490815),(1485,68727060914256),(1486,810742502202261534),(1490,98967590600782),(1491,4612194984014454972433),(1492,68917073748282960992985282),(1493,7158151948349799022735),(1494,100615985512601),(1495,38689205319407381053177873),(1497,6936818046562083356826),(1498,102816753819818),(1500,7969898747490334834823),(1501,517963990832963606),(1502,788217356300238983),(1503,102816082665626),(1504,8486078801735215202351),(1505,87421443252359),(1506,8264857502583775559738),(1508,680096875953184838),(1509,1035927975088218151),(1510,6863008546769201127487),(1511,819711762869313590),(1513,7896044216647773003834),(1514,4612231017211601076286),(1515,128658296397871),(1516,963874235381686358),(1517,3800470679781707800623),(1518,788217355763310608),(1519,58827831894030),(1520,118209983070266),(1521,463919145969901590),(1523,4722803382617142657056),(1525,8634062633022300250250),(1526,1121521663957368967),(1527,1008906383766847551),(1528,1117027411990913211),(1529,39880004305818107918126074114742091838),(1530,8929282601847367581901),(1531,67705712670180088998838368),(1533,1008892086759727135),(1535,963870387493060671),(1537,3800425643785434161174),(1538,1117019159747502185),(1539,3772973896683362303161559100612655),(1540,96217939026059),(1541,1085466477786890286),(1542,4612194984015260254237),(1543,8707921672960638042284),(1544,828754701017391134),(1545,1008885488952279121),(1547,1008885483583037465),(1548,1080993118353195178),(1551,125356406595726),(1552,8633913996085943459883),(1553,4501550550019692281918),(1554,33248928387619565565501457),(1556,702645114417979425),(1557,711654509138894875),(1558,51990009038567735256424479),(1560,1035926881885814886),(1561,4058747597217444651022),(1563,1094476967924981783),(1564,4058639521273291726862),(1566,549472143847866394),(1567,770176013581017126),(1568,36573806464468972835561497),(1569,87421510344839),(1571,43433863725087),(1572,136355885498585),(1575,10603716655),(1576,15704383535),(1577,8302030247994227081244),(1578,12214452287),(1579,7895918079570966880271),(1580,64683398121143515860746326),(1581,106665178554525),(1582,123315045737123898500644930),(1584,87421711753363),(1585,96217939001489),(1586,87421711687819),(1587,75264524628598617919791298),(1588,8412728721890614984857),(1589,576527829895462971),(1591,8412728726287990104209),(1592,8412728714190879137937),(1594,752184154858643506),(1595,8412728728487684751513),(1596,8006404891980710993951),(1597,963866538062061654),(1598,117659489140822),(1599,68917073743777711762456721),(1600,9187564041576979857602),(1601,8412728728487013326993),(1602,16242262139),(1604,123152752181295),(1605,16711647413),(1606,16107036779),(1607,9187442422393251102806),(1608,15435948079),(1609,1053965466496622688),(1610,9187505493131415617730),(1611,9187505493131415535773),(1612,100063813394486),(1613,1080987064529297504),(1616,4243161012903638130719),(1618,16107036719),(1619,1089950282312065105),(1621,837768498281513083),(1622,986391133134307406),(1623,810742502202245148),(1624,981886983952621703),(1625,131953878589552),(1626,977344347165614102),(1627,6789163011584847675537),(1628,5866753749205552021582),(1629,131957099815024),(1630,995412625906122888),(1631,1094478076094881946),(1633,131956026073200),(1634,564566249851460306447029665932),(1636,1080962878159519856),(1637,1053962166686457949),(1638,125356406562984),(1640,36573806509518714615291935),(1641,1053944577990287390),(1642,132506855489552),(1643,15704998011),(1646,16107184225),(1647,1008893188419584033),(1648,128653464657950),(1650,16241868923),(1651,119856432111632),(1652,1035947769452257382),(1654,5755947143835714732063),(1656,133053390217307),(1657,133055538217083),(1658,981886983549706264),(1659,842274847291859101),(1660,981883686357368922),(1661,6641584554842230366239),(1662,711654513232846881),(1664,7895891089862395871265),(1665,810742502202146832),(1668,1116978477548707933),(1670,963853891463290969),(1672,711652313672720417),(1673,70728802050033845432885328),(1674,981863889644150799),(1677,1053944575707963435),(1679,846779545692659869),(1682,56826155056903920744022156),(1683,8929075406574271570034),(1687,3800425643785433899033),(1690,12281905238),(1692,72541305124040277894774815),(1697,810742502201974899),(1698,117655999504470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576342 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc25e841302e5 0x104e1ed813f08ca 0x128c20989f110a9 0xf74208813f1342) (w 0xf7612a83db03de 0x268442a44118b2a 0x104441f813f0946 0x7bc12a83dd0956)) (q (w 0x100c0ef425587b6 0x7bc18189e304be 0x27ac1bc8a0687bb 0x5cc02784cf0e36) (w 0x7bc21a834902ee 0x22241ee83db01be 0xf7612a882113b6 0x69a208c71b04a9))) (q (q (w 0x77c20e88dd0052 0x5dc0b9804f08b6 0xf6c06f8915171e 0x95420881ef086a) (w 0x4f455e817483bf 0x2d82208c34907b6 0x36c4d181771796 0x17dc2ce841111c2)) (q (w 0x2e3c22782d50be6 0x4f44eb441387b6 0x2372251c34907b6 0x5cc083810d0512) (w 0xd8c25188e101b6 0x12f424089cb07ce 0x2e3c2098aaf144e 0xf6c12a83490606)))) (q (q (q (w 0x129c4f889fb03de 0xb541ee81df0232 0x43414480c883df 0x10444f9410d820e) (w 0x22940b980db0836 0x27ec0f7813f0bde 0xf6c12a83dd03be 0x1aa20f7c5f903bf)) (q (w 0x9563a787470cbe 0xb5630085fb100d 0x1fea181c6610f99 0x1d821a4cc8d0a7e) (w 0x20121edc73304a2 0x28ca1eec5fb0bfa 0x1cc33e43e783be 0x1a4c60b86d68823))) (q (q (w 0x30b43e744139a22 0x128e0ef84b28837 0x2a62252c2ff1915 0x77c25844a783be) (w 0x12c60758b388957 0x123a269c86d0c19 0x2eba247c32d065e 0x309433e453183be)) (q (w 0x13f60ef87a709fa 0x1f4a2f4c1df18d5 0x26da2f7c797166a 0x285a2f9c387071a) (w 0xd243cf45f783be 0xef426045f9991a 0x1a5610781fe8cc3 0x1c4235bc2d51019))))) (q (q (q (q (w 0x1a8412182471646 0x9843ea471b8cfa 0x1e541d587c684c3 0x114e0ef84528eaf) (w 0x1f0e3cb85450fa5 0x206e05f80d9020d 0x521f3c5d507cd 0x8f4209482182fa)) (q (w 0x17546158c3c907f 0xf761ee86b69103 0x1ade3578ab90da1 0x222629485fd0bb9) (w 0x217a47bc8491285 0x17fc3d349038252 0x9843ed49158f2e 0x24860fb819a84c3))) (q (q (w 0x1f6a493c1df1781 0x14c249accdd1936 0x77c611493b830a 0x25264ee88f49283) (w 0x12ca4aec95d0f49 0x77c22a81df0722 0x10260ef84088723 0x1152259c1df0969)) (q (w 0x77c257445583be 0x10360ef840c895f 0x102a207c1df081d 0x77c22b440b83be) (w 0xe660ef839888af 0xe721cbc1df072d 0x77c5ea439d83be 0x25be0ef8aa4896b)))) (q (q (q (w 0x82a464c1df1191 0x77c1e2420b83be 0x25de0ef8b3a878b 0x214a4c9c1df14d5) (w 0x77c4b3485383be 0x22fe0ef88be92cf 0x294a109c1df0425 0x77c0e749a383be)) (q (w 0x269e0ef8bf2839f 0xa8a1a1c1df0685 0x77c02142a383be 0x77e0ef86e88087) (w 0x1152374c5ff1015 0x165c3fa49b186da 0x26ec1c68b06939f 0x1e243f384c1097e))) (q (q (w 0x9142528b7e93a7 0xe6c4b149d78492 0x1e8c2d585970fea 0x82a4edc9d3073e) (w 0x276c03a89e1847e 0x17ac4e983bf0cf2 0xb6436449d38f46 0x11c425340cf819e)) (q (w 0x129e068840c85b3 0x1b9216cc37105b1 0x274a4edcb170952 0xdb41cb49d38b2a) (w 0x27a61a0840e93cf 0xe624f8c88d1901 0x157c2e049f386da 0x27c44fdc4c10b22)))))) (q (q (q (q (q (w 0x27f64e985630626 0x3c29b82f915a5 0x272c1c184b7036a 0x27c41248245047e) (w 0x27f42de843f0626 0x6d44e543838caa 0xb1c4f8886d048a 0xe0e1c185bf059a)) (q (w 0x19c41058a9f0f35 0x1ebc125823f073e 0x165c1c187dd09ba 0x129a1c1c5eb0b32) (w 0xf4435b44b78682 0x14de3c987a70f2a 0x1c422dfcc570cd5 0xb1c338ccc90bfa))) (q (q (w 0x17f440546b7859a 0x27f6039839a93e3 0x5dc07580e70c75 0x39c0bb49ff96ce) (w 0x2b6c10a8b7e9403 0x28c3034a0b848e 0x1e431d40a387e6 0x15040f743f380f6)) (q (w 0x202412889ce8c0f 0x316c6724a179282 0x374561874b142e 0x1cb43d1869d0a9a) (w 0x19e4036807f031a 0x285e3c48c6516ce 0x287606d80d50c75 0x92c401849d0f45)))) (q (q (q (w 0x7244b58cf31457 0x28ce0ba81290ece 0xbfc51bc24716fd 0xfcc5194a398602) (w 0x287434e818d0cf2 0x23c0b04a33942e 0x2b40ba8a3914a7 0x63433c8a33014e)) (q (w 0x285e50b8a1d0d3a 0x28ce0e486050c0d 0x33c43b381c91455 0x8ac0ba87c90276) (w 0x1a7433c8a1d00f2 0x285c35f81890316 0x30c1218a36942f 0x92c51988029457))) (q (q (w 0x1d9c6798b7d0e5a 0x28ce33c81310266 0x43c52cc2c516fd 0x5a42228243048e) (w 0x1e243f38a2b013e 0x113c518814a94d7 0x9d462482908297 0x43c0a587c9026a)) (q (w 0x91c5bf82c50592 0x1940318a390f12 0x29620a5c6bf02aa 0x52c53541558596) (w 0x94070801f1472 0x1a740568a330c76 0x9d20a5c6bf0cf2 0x163c14880af1462))))) (q (q (q (q (w 0x2e444b3816507f6 0x181406182ff0592 0x264396880316fe 0x55411e824b048e) (w 0x1afc3c4806300ca 0x28ac51c816080c7 0x19e40a586bf00c6 0x60c0c2817f0d3a)) (q (w 0x28da031ca170dc2 0xe4693414b8186 0x554515810502c2 0x26408242758486) (w 0x90c0aa82750296 0x6140bf86790d7e 0x26603181730dc2 0x41401c8b2316fd))) (q (q (w 0x1cb201cc14b02aa 0x90c01c414b8c0e 0x9d665b8b7e8073 0x5fc33c80390d7d) (w 0x202a01cc063030a 0x1cb43d1854d0bee 0x1d9c67980810392 0x494094812b0c76)) (q (w 0x7ba148c177009e 0x127440142c99182 0x1d9c67981c90496 0xfcc3d181370272) (w 0xa4435f818b0cf2 0x26401c86e102ee 0xfcc0bb403980c6 0x1afc04cc173024a)))) (q (q (q (w 0x6340c486e10cf2 0x18c01c869d0306 0x90c5938a368073 0x23c188816080c7) (w 0xa462fe81ee811f 0x5b41f980a7011d 0x18040f740a780c6 0x200c396854102db)) (q (w 0x724404824b047a 0x18ec3b38cf317da 0x29c4b588371626 0x3194121809900c6) (w 0x7ba031c7e70dc2 0x8f40a5409999ca 0x29e25f84851356 0xfce404816d1005))) (q (q (w 0xfcc67283e51355 0x200c30080430752 0xfd43d1853f1012 0x31bc4dd8033088a) (w 0x1e2401c87d714de 0xea405388030fce 0x92c40186010086 0x18c63789bb1012)) (q (w 0x1f5c3c487e714de 0x7240a540638072 0x52e2f48766814f 0x2c4c0a543a985fa) (w 0x23d44ee80c11756 0x12144d580430752 0x325c404854f05aa 0x1b8425f87e70f12))))))) (q (q (q (q (q (q (w 0x1a7403186790302 0x1e8a16ac0390fae 0xb5616a83a98a7e 0x12941f2c23716fd) (w 0xd7c57c43f38466 0xe2c4ba863a8b1f 0x26e4216807f0102 0x1f5c1f9858f13fe)) (q (w 0x19e40c086e10072 0x11142a7869d00c6 0xfce3f3878905aa 0x10c3a582511261) (w 0x10cc03688090c02 0x1b8401c87d713fe 0xfcc396869d0302 0x84a2c7c0630cf2))) (q (q (w 0x28fc497821b0256 0x27b4225860107fe 0x1b8401c87d71012 0x1e24222869d0302) (w 0xea416a835f0fce 0x84e2c780630cf2 0x7fc1d4c5210ff9 0x1d9c285830117be)) (q (w 0x29740928129018e 0xe041c4838b11e2 0x1f5c25289bb0872 0x1a740c086e10072) (w 0x1f9c3c482d5088a 0x18c33c83f30e5a 0x7244978766818f 0x31c225821307fe)))) (q (q (q (w 0xb54222835f0b1e 0x60437087890fce 0x31e34e80630cf2 0x2dfa109c54d03dd) (w 0x1a417f82d58492 0x97c55b89ed07fe 0x275c12287890fce 0xe43eb80c71006)) (q (w 0x84c3d1406380c6 0x1cb418585fb07e7 0x17ec021874b047e 0x121421cc80b1356) (w 0x200c4eb880900c6 0x18e01c87d7018e 0x1214063c9ab03dd 0x1f5c40585fd0b1f))) (q (q (w 0x181e3d1853f0072 0xb43fec59b0085 0x17f430381c90ece 0x12f4269880b1006) (w 0x1f5c3c487e700c6 0xb43b340638072 0x181e0f784d38392 0x91c30c48f18086)) (q (w 0x26ac09f856d125f 0x61c33c878919ca 0xc1c370869d0d7e 0x14fc478430780c6) (w 0xc4c17c814a91e3 0x181a0a5c53f058e 0xc1c478814b1416 0x1a7435f81870cf2))))) (q (q (q (q (w 0x27c43d1853f00c6 0x52c12588028297 0x18c35f81870cf2 0x10e440440638d3a) (w 0x130425f84431396 0x1f5c43987890fce 0xe920a5c0630072 0x552183c10901b6)) (q (w 0x1b8416f8307048a 0x183420186bf02fa 0x278c33c843b097a 0x1f9c439814b077e) (w 0x18c01c87d70f12 0x10e629f81ee8297 0x237408346078f46 0x2e6c1d448dd897a))) (q (q (w 0x10ec41788031016 0x1f9c1cf809511ba 0x8640b981a9035e 0x1f5c0bb8063041a) (w 0x31a0d4c14b0072 0x6a442d84bf1396 0x1f9c119872d0a82 0x1bc401c87d70f12)) (q (w 0x18c16788090c02 0x307a0d4c14b1006 0x150429f820b115a 0x191c0f74219835e) (w 0x6a406f8a1d0432 0x1bc416788090c02 0x52c40180630fce 0x4ec57741a993ea)))) (q (q (q (w 0x37426986068433 0x191c0a588030c02 0x37603180df143a 0x14a41cf8813097d) (w 0x37440443a99736 0x231404e830681bb 0x12f426082df1116 0xc4c06a80dd0886)) (q (w 0x1f5c03181a902aa 0x25444540dd8072 0xc1e25e84c105be 0xa34082801d15c9) (w 0x233c08244d396fe 0x10ec26981ab03b6 0x5dc0b983070882 0x6a40aa831301ba))) (q (q (w 0x37603180390fae 0x180452f8ce507e5 0x5f4404830f0d7e 0x8dc33c84430e5a) (w 0x200c031824705be 0x1f5c06e86e10296 0x2df405341a98072 0x202c672817d0bfa)) (q (w 0x186417f87670d7e 0xc4c10a81a916fe 0x374370814b1006 0x19e40be86be814f) (w 0x55418882430a16 0x1f5c3c487e7144e 0x1b8403181030072 0x1afa0d4c0a701ba)))))) (q (q (q (q (q (w 0x19e42a0817d0b1e 0x12f411982430e5a 0x55440486010352 0x1f5c05386f1059e) (w 0x52c40180630072 0x26aa01cc0dd0dc2 0x2132031cc85155e 0x175c44d40a7837e)) (q (w 0x52e036839c81bb 0x320d4c39f072d 0xc1e0fb8a2d177e 0x2d42269c0d115a9) (w 0x1c0a2c7c51f0a6a 0x44416e45d784ae 0x204e4e584bc8c8f 0x2aea426c5e714d1))) (q (q (w 0x195428f485b976a 0x160432b8984915b 0xce01984be919f 0x41a478c0730731) (w 0x16643b949318192 0x21361a0884c92cf 0xf6a22bc12108ad 0x150c3e943db908a)) (q (w 0x14741c080888a87 0x25d667487f8908b 0x1e9a4c2c0291061 0x32940f749d78bfa) (w 0x282e56a876893ff 0x285e0c38aff0d1d 0x1eec2fe88850085 0x1ed408c88858526)))) (q (q (q (w 0x13ec37d4a2b8496 0x13ee5158243048e 0xce41cf83eb154d 0x1be43b987230dce) (w 0x27b43dc87af0ee2 0x9dc12587b50f76 0xb1c162823d0e3a 0x28ac17c88d90626)) (q (w 0x4a404746f98ee6 0xc4c14486f91626 0x1eea047ca2b05f2 0x8f438e8541150e) (w 0x4d43d487b90f6a 0x1b4c0bd86b11272 0x1a3c125873b011e 0xbe418982c7058a))) (q (q (w 0x1b4a047c4fb1456 0x6240c186b119ee 0xb14347808f0f56 0x23e51582f90626) (w 0x90c04782470df5 0x1b4c0b88c58811f 0x19ac0c586b1030a 0x13ee04787ab1a02)) (q (w 0x46437cc2fd05d5 0x21940278051175a 0x6143698c6109f6 0x3404335818b0d62) (w 0x2afa27dc08f0f56 0x7408c889102ae 0x36c0b981770252 0x61435886d309f6))))) (q (q (q (q (w 0x19ac3d5818b1a02 0x232c08c44fb811e 0x5dc0b9801d0252 0x297a448c4fb01b6) (w 0x10c08c82fd10ae 0x2adc1c587b50c02 0x289c62987b9097e 0x1ebc3b984430876)) (q (w 0x264a42bc14d09f6 0x1ea43dd83dd194a 0x2f64242824515a2 0x215c16f84bd0df6) (w 0x31ec591871d189e 0x1e4a42bc4fb1122 0x171c3dd48918426 0x9143da86011122))) (q (q (w 0x2bfc16587b90df6 0x464016831315a2 0x1bec165808c9457 0x1ea451582f905f6) (w 0x744658119027e 0x2e2c0bb81730e3a 0x1ac40be86d301b6 0x13ec047866b10ae)) (q (w 0x4a46218b1290af 0x1bec30085d89197 0xafc2ecc7b90086 0x464249831315b6) (w 0x1ac40c086d31196 0x19ac42b868f030e 0xafc0134a2b811e 0x2d540bb8a2b17b2)))) (q (q (q (w 0x1ac436988cb0232 0x215c34781870302 0x9e047866b0006 0x215e12488850f69) (w 0x24c2cd83dd0ff9 0x5f40c386d30d1e 0x19ac42b8bd90d62 0x176242bc4fb011e)) (q (w 0xc4c56d82bf057a 0x347c36942bf90ae 0x33340c381810d62 0x1ebc16782c70d1e) (w 0xafc08c808f0cd6 0x21922ecc31303b2 0x46401388a5151a 0x1ac415b82ea90af))) (q (q (w 0x333442b86d302fa 0x23c33587af11ea 0x76415f8119004e 0x3c22ecc5d90626) (w 0xadc36981730182 0x285c34786b10302 0x19ac18985d9058a 0xafc08c8027011e)) (q (w 0x1ea42e388908183 0x1e4c4fb87b316e6 0x289c09d87b507ba 0x219444a82490886) (w 0x1b4c34788a505be 0x1bec3dd817d030e 0xbf417c82fb0d62 0x46401682d30182)))))))) (q (q (q (q (q (q (q (w 0x19ac3d78773057e 0x9e01384fb011e 0x23e439860d108d 0x3312060c2cb14bd) (w 0x100c06440918122 0xcbc1af8930856f 0xcbe1da84a2857f 0xed617c82fb0df5)) (q (w 0xa4227dc5c51321 0xed418942918b8a 0x26540f745d9848e 0x1eec2fe89928cd7) (w 0x16fc0ba813f0f52 0x1b438e85410bb2 0x1eea2dfcbff0232 0x16fc11345d98bfa))) (q (q (w 0x15045ff873b037e 0x170c0f745bf8e3a 0x1c742a08bff0d1f 0x16fc3d8859d0f6e) (w 0x9c22dfc7bb0bb2 0x110433046b1816e 0x1ec42ce866a8883 0x15045ff873b037e)) (q (w 0x1ebe3dd85fd0e3a 0x1c742a08bff0445 0xa6c39d48578f5e 0x4642df82af17fe) (w 0xc4442b81e50f5e 0x14f40f7429b8b7e 0x1ebe01681188b7f 0x1ecc29d82910f75)))) (q (q (q (w 0x26ca42bc7af0523 0x14f427448858c02 0x16743d88c1912c6 0x8cc0fc854f0ac6) (w 0x13a608c829b10ae 0x15ba448c2370769 0x93c27184c5121e 0x7e42a78c1905ce)) (q (w 0x265460c88b30466 0x22440fc87b70466 0x153c14d885709d2 0x265451744c58232) (w 0x1b4c2ec830d0f26 0xb9c5978bab04ca 0x8cc11b88950df6 0x1cec3b981f91062))) (q (q (w 0x46414d821f05a6 0xa44262c4c5036e 0xa4639d86d3061a 0x14ec2ec87af03dd) (w 0x1ecc09f87a90ba2 0xa461488119098a 0x4641488b6d05d1 0xa6c10f88950536)) (q (w 0x31f4148c11905a6 0x15345ff866a8537 0x131614d871d0f26 0x91412483b5191d) (w 0x13143dd85fb0f72 0x131614887b50232 0x8be2a285d1045d 0x24cc274c54b1065))))) (q (q (q (q (w 0x1bec13282e703ca 0x1cec1248245076a 0xa443da84c50ac6 0xa6c38e8bff0232) (w 0xa4645e86e28233 0xa6e3a685fb0e9d 0xed619c89cb1499 0x1cca262c3bb0de5)) (q (w 0x18d22ecc1c9005a 0x18d2335c4210846 0x33321d1c3a70746 0x268a1d3c31303b2) (w 0x17fc3a746f38bfe 0x1c762a481ee8df7 0x2d1239dc3e306f5 0xeec4e547738102))) (q (q (w 0x130421983dc8f27 0x1fcc25b87a08f53 0x1ed42cd87490b2e 0x110c34d87a9083e) (w 0x1f541cf83dd0982 0x1ebe2f587fc8f53 0x20ce40084710d75 0x215e10c81fd1485)) (q (w 0x1f6a448c98f03dd 0x138423248958b8a 0x15e42bb88bd85d2 0x165446045778b2a) (w 0x15bc2c287da8af3 0x14ec11a87d48adf 0x220a47ac7d311de 0xb9c149824f0ade)))) (q (q (q (w 0x15be2b181af1576 0x1f42164c8f50591 0x16ac2cb888309d2 0x15bc3ad81ed0592) (w 0xb2610682150fa6 0x1cfc3d58bdb0f2d 0x16742d0859f0fa2 0x2fba164c2c90fae)) (q (w 0x7ba2b7c5eb0ffa 0x1f423d5c56f11ea 0x23043eb8597098e 0x1f4c16487ab0af2) (w 0x2254119856f0e42 0x1b412842c98fa6 0x15e62fe85be8adf 0x12aa253c429094d))) (q (q (w 0x34c20745bf884a 0x1eae47381ee881f 0x17ec40189d31011 0xc3406b48838bfa) (w 0xb5612282d4912b 0x13be41884ef1165 0x2c820ebc1d71061 0xa041d348f59166)) (q (w 0xd9c4da490f8626 0xc4a498c1050212 0x8d4387493390b6 0x20540f7470f8476) (w 0x1e5c17b87da9323 0x196217bc6d70fae 0xdcc2054659884e 0x170c34e43738956)))))) (q (q (q (q (q (w 0x29bc48249958d42 0x235420549058c1a 0x304c3ea48d58e3a 0x7e428f48bb9176) (w 0x335c28781ee9347 0x1d842e487f89367 0x17562ea87bc936b 0x285e0b5889503dd)) (q (w 0x28ae3448bd303c1 0x1daa518c2930059 0xa4c62a4a339736 0x28dc3d785d8946f) (w 0x275e4eb87a0946f 0x139c51cc5fb0e21 0x220e441880a89cf 0x1ee23fec8c10ff9))) (q (q (w 0x1e92254c69f0952 0x166c0218a438bf6 0x28e43044a4d8f4e 0x139c1848a3985f2) (w 0x296621284b28613 0x29ae0a081430c75 0x1072537c5970ffd 0xdfc205445988b2)) (q (w 0x137c076437f8f66 0x29ce2d08c8481db 0x73253bc5951909 0x4fc1628305047a) (w 0xb9c1d3820d026a 0x2bc2543c31305d2 0x87c44c82370b8a 0x2a2e17d82f91513)))) (q (q (q (w 0x338453dc13f14f5 0x2bc4123867502fa 0x2a3666b89790d76 0x19f40be8a7b0dc9) (w 0x17143618711048e 0xbec17e8a8b151a 0x29ee66b897905f2 0x8340d98a890609)) (q (w 0x25e453d82e7150e 0x8ac328430599ae 0x21da53dcb8f1786 0xf5a543c6510b8a) (w 0x4ec41643d78666 0x13a618584e8905b 0x1cea197c605065d 0x166c53146058016))) (q (q (w 0x137626e89b68e77 0x28da4dbcba7146d 0xc3c1124a639806 0x2a2e1878228844b) (w 0x17ca186c30d053d 0xc3c40b45f3865a 0xafe1b182be861f 0xc1a321c6010c85)) (q (w 0x2c42b43078276 0xe462f38390902f 0x25ca35bc6b707b9 0x180442748578b86) (w 0xcd619a85f2909f 0xc1a2f9c5fb1591 0x7e42c7430780fe 0x25ce2cf81188b1f))))) (q (q (q (q (w 0xd8c467884b1115 0x130422d84811396 0x2e421486a1097a 0x2a1c0048c85083e) (w 0x335c4bc81430282 0x212e40687ef080a 0xd1a546ca950979 0xa8427284ff14ae)) (q (w 0x18e431683d9014a 0x18cc192889b0c92 0xd4c255847907da 0xc4c1fe8bf086a7) (w 0xd4c3ed83ed951a 0x16cc2db81d5055e 0x10341e488cf0b06 0x1794406884b0816))) (q (q (w 0xc1464285630be2 0xd0c00b8009089e 0x34c0a18141150e 0x335c09a86c3080a) (w 0x32142ca87ed12f2 0xbec1d382e683ab 0x1a1a9c7e1035e 0x233a1fec2cb058a)) (q (w 0x1a641e488fd0b06 0xabc1a983fd06fe 0x10140048c850bca 0xd4e3ff87e101a6) (w 0x107c2128a8d0fa5 0x109425e87d286ff 0xf2422d8b71083e 0xdfe1bf87fe88b7)))) (q (q (q (w 0xdfc37983ed0fa5 0x1ffc1a9845b119e 0x7542e286bb14ee 0x2409a8305190a) (w 0x25e40a18141150e 0x1d1a0eac40519ae 0x22f446743059932 0x1e444bc8cd7190a)) (q (w 0x222c1b189ca86a7 0xba425e84c1112e 0x1a821bfc7910fde 0x107c05c837f103e) (w 0xd4c1e4840516e2 0x101466b8979101a 0x1654539830503aa 0x15dc2c04353990a))) (q (q (w 0xf244f4879e86ff 0x321432987f106fe 0xd4c2e280d312f2 0x335c539830503aa) (w 0xd4e2128a6e83ab 0x756642859d03a9 0x25ca1f6c5e5130d 0x7565398c8503aa)) (q (w 0x1f6a22dc0db1779 0x134454344e59926 0x4fc0ba8173004a 0x7546708cd712f2) (w 0x338409f82ed1226 0x75666b897903aa 0x13fe3ff85c51019 0x4dc45785d10ca1))))))) (q (q (q (q (q (q (w 0x1dd42e887808b03 0x1d2452b873e8b07 0x174659183a68b67 0xf743fe84c50981) (w 0x91427344c58086 0x18e61ee8313057a 0x131619c87930989 0x1e4424184810fde)) (q (w 0x1ff402183dd0bf6 0x1fac3c684c49097 0xf7424184811096 0x73a262c7fd0086) (w 0x1694459821f0082 0x3a40b940418b42 0xddc22e887701d3 0x276c0ff89530a4a))) (q (q (w 0x107c35082450612 0x104260824910e6 0x1e443dd89cb13c6 0x22cc24085fb0fde) (w 0x13142d385a10b4a 0x1063fe804307ba 0xddc22e80e90c99 0x1b8c0ff89530a4a)) (q (w 0x1824122823f0952 0x9244398639083e 0x169c2d088b30982 0x12043c689e31396) (w 0x1fdc69a83410fd6 0xf7426285a50082 0x10652687fd0086 0x4ac45c892b01c9)))) (q (q (q (w 0x1b8c58a8b01048a 0x113c52687f7109a 0xe7c199825f0f72 0x92431c860907ea) (w 0x12f425f83bf0cf6 0x10402183dd156e 0x16943fe878d0fd6 0x1eec1cf884c81cb)) (q (w 0x1e443f7825f097e 0x3a41df867c81d3 0x1fe452680e9897e 0xf7407285a50bf6) (w 0x12a63fe80430082 0x24c4f683b50979 0x17ec3f7879104be 0xf7402089f901ca))) (q (q (w 0x26921dac7fd0086 0x91445981cf043e 0x1b9425f83b50b42 0x17ec1ee80410952) (w 0x16943fe804301ca 0x12a609f8854876b 0xed425480e90521 0x1fbc3c885a50ff2)) (q (w 0x29341ee80e50bf6 0x10602087fd0086 0x3963e585fb0f99 0x3a633e85fb0cf5) (w 0x3a21dac24b07b9 0xed452681cf00ea 0x1d411a820a898b 0x17ac52684c501d2))))) (q (q (q (q (w 0x8d602183dd076a 0x20021dac4e70085 0x1ffa262c6c30e5e 0x13142fd86c105b2) (w 0x1da42fd876a898b 0xc0c2fd86c08c13 0x1312181c0e50236 0xaac01044c59066)) (q (w 0x1ec43d681c08043 0x22045dd822704b6 0x79c0f5841f0942 0x32c07082db074a) (w 0x16844418021055a 0x1ff42d380930b4a 0x73c2a6824b046a 0x3942f585e5149a))) (q (q (w 0xa0c14682bd04ee 0xc0c273863905de 0x91412483090c12 0x1822010c0410086) (w 0x15744224093898a 0x1c8c01085a70dce 0x18245ef80930ffa 0x3941248309046a)) (q (w 0x9140e780430082 0xed2010c657149a 0x91412480210926 0x1060238d248043) (w 0x1b5437183d110ad 0x10c01083dc8127 0x104437240218b36 0x1b0c2fe86bc8087)))) (q (q (q (w 0x70603a824c81c3 0x17f433e87bb0ff2 0x1ed454f87f2839f 0x73e0e786770f52) (w 0x79e25985f71a19 0x7ae3ed85c90eb5 0x8d6259852b0955 0x96e2f681170721)) (q (w 0x1d52155c5c70e9d 0xab636887950242 0x1f3215ec0cd0619 0x98411743099406) (w 0x8be3de87970fa6 0x1e943ec8a571009 0xe46010898e84c3 0x206a1dac0211731))) (q (q (w 0x171c4484411885e 0x1e9a249c6d50dca 0x171c3ed44a188da 0xaac48c44c58f7a) (w 0x1b92155c975037e 0x1e52295c6d50b8e 0x15243fb44a18942 0x9ac28d46398f4a)) (q (w 0x167c4d5451b8282 0x119c5ae84688caf 0x1ea6591881c8e5f 0x14920d0c27b0341) (w 0x12ca3d6c51d01da 0x151c2f447b9831a 0x1d1406986da8bd3 0x1d4c2e787888ffb)))))) (q (q (q (q (q (w 0x20ce57a874e9037 0x1a22425c0210231 0x1d52426c6a10b92 0x17243a948559332) (w 0x17b44a348578f22 0x36c00e81769103 0x19942e4867c9123 0x1aac2e486c2912f)) (q (w 0x6940d38caa9173 0x233e2ca8ce4917b 0x10245b88bcf0ff9 0x102620481510816) (w 0x24123fec1351685 0x7ba482cc97077a 0x11043864913990a 0x24ae0e582308e1b))) (q (q (w 0xa424a3c0d70e39 0x23440f7495393a6 0x1b7c2fe82e501ae 0x15044b748d18dca) (w 0x2b6417782e71072 0x20e636585fd01ae 0x1b4c41c824f0125 0x165c37182730b46)) (q (w 0x1a8c4e586d508d6 0x1b942ce86e10c1a 0x1b7c46886d90d9e 0x12d42a686d08127) (w 0x1b8c06b823f0416 0x167437080930b2e 0x149c26e40938dca 0x2a8412844dd8be6)))) (q (q (q (w 0x35c11f84dd0416 0x1b9404986db08d6 0x1a9c36486e10dc6 0x1b8c04986810572) (w 0x1b24370894b0522 0xbbc53f85b489bb 0x16d637084f715b2 0x265a2f9caff132d)) (q (w 0x16d436f85f305f2 0x11ac13986cb09ba 0x1a8c37289cb0daa 0x1b8c04986db0c1a) (w 0x1b64367894b0522 0x1b7a26ec0210dc2 0x1b9417280d70af2 0xf3a2bcc0930db6))) (q (q (w 0x1b2c12482451552 0x166436983d1078a 0x1a8c4e586d508d6 0x1b8436c86cf0c1a) (w 0x7ba1e2c57909ba 0x254c17280d711a6 0x15e404983c50ac6 0x35e2a4868c8127)) (q (w 0x1b3c172c8210c81 0xf3e004800f0026 0xd861b0855f0a0d 0x198a26ec363021d) (w 0x840164507965a 0x16d61eb89b88af3 0x179c1a281c309d9 0xc8c18f8524868b))))) (q (q (q (q (w 0xb1c19f45f383f2 0x321413281d48d4f 0x1d8c26387608da7 0x1b561d689fc898f) (w 0x1492051c3570145 0x152c40c4357899e 0x206630684be8db3 0x12ea410c54d0969)) (q (w 0x212452844bb8176 0x234622089ca9073 0x2c6a469c2f9197d 0x78c1b4495385f2) (w 0xda62e3894083c7 0x25aa3dcc3ad0f71 0x25da4b9c12b1886 0xfd40834987884a))) (q (q (w 0x185e4a58616931f 0x1ec43fb8a590fa1 0xfe61fc898e8f63 0x1a822eac5d50eb5) (w 0x20024c7c6910b8e 0x6ec26b49998bfe 0x110622088128377 0x7bc26bc53f0d5d)) (q (w 0x204e36085c30c02 0x2bea10ec21d0a3d 0x2696579830703ee 0x3ac471818d0029) (w 0xc0400848e381ce 0x20443d49db85fe 0x17624fec1751142 0x845614a03953a)))) (q (q (q (w 0x36c27a816e949b 0x62c255416f8102 0x29342f5823d0cca 0x1c9a52cc1c908da) (w 0x12b40e48a590b2e 0x2966010802d080a 0x72452c802d0ec1 0x15e45f04a598042)) (q (w 0x840e48a590232 0x16dc14b8bba94b3 0x17ac3b487270b0a 0x843998119095a) (w 0x7243b385970392 0x7242bc87610b3a 0x5dc0758b86852f 0x192c4fe8bcd024e))) (q (q (w 0x296414b85790d56 0x293401083910392 0x2c340fd887a852f 0x840e48bcd168a) (w 0x2806500839094b3 0x11b42f5818b0a61 0x192c3554a6f946e 0x280403e866514de)) (q (w 0x29341c881c914b2 0x28da500c29709c6 0x2aac50c4a6f8736 0x28dc1a085f5072e) (w 0x28642118a6c9433 0x28dc1d68a6f00de 0x286611e866480df 0x1bbc14b8a4d00de))))))))) (q (q (q (q (q (q (q (q (w 0x280408c81c90eba 0x28aa037c0a10042 0x165439340a18392 0x8f433283ad0d8e) (w 0x12b4526806f0ece 0x28dc50081c908da 0x43c0f185c080df 0x1294146828f02de)) (q (w 0x107c3938313183e 0x28437886c70ebe 0xe44227808b075a 0x724399846d095a) (w 0xa5c50081190682 0x840378bcd146e 0x29340e48a19149a 0x27644a988b280df))) (q (q (w 0x2860fc823f183e 0x1be010802d00dd 0xc4c57f893716b1 0x21643b4416f8042) (w 0x1aac01080f1160a 0x28b40938723007a 0xa34177823d03f6 0x21ec60f817702de)) (q (w 0x1d6c1c88175106e 0x113c03785790ebe 0x168c037ca4d0392 0x15e40e4859d0ece) (w 0x1294505868882df 0x13d45c5811903c7 0x1d9c0b78b451702 0x5d43af80210b3a)))) (q (q (q (w 0x29342bc81770196 0x5be1c881c9089e 0x2e0427a8b8b03c5 0x32c0ba875f00de) (w 0x5bc52c811902ee 0x29340e48579106e 0x1be010844f0722 0x66c5c589c314c5)) (q (w 0x1d9c2ca897f03f6 0x1d8452c811900de 0x5dc41b80cb02de 0x29342bc87530042) (w 0x1d92037c3910392 0x1d840b7c23f149e 0x17ac2ca859d0ed2 0x78e0e48665146e))) (q (q (w 0x1bc408c8aeb0d11 0x78c3b38733126e 0x1bc1c8807d0042 0xa3e52685790392) (w 0x8dc17789db15cd 0x1d7c3b4828f0626 0x845e681e30ece 0x724037839100fa)) (q (w 0xa3e2278a4d0af2 0x113c116859711e9 0x1f40f1828f00fe 0x29341c8857900de) (w 0x78e2cc811880df 0x293411e89b70cc9 0x1be0e4806f0ec6 0x2934037823f0ec9))))) (q (q (q (q (w 0x84016806f8392 0x1a4c1e387d8851f 0x18c41ec42978e7e 0xf66052825d84ba) (w 0x55416282fb09b1 0xae415e44d98042 0x18c644181ee857b 0x2d2a363c1f913b1)) (q (w 0x1e8c39488f106da 0x17b44d58b410dc2 0x285c37046ef83f2 0x1e8c118853f0102) (w 0x1d2c40585fd0396 0x28bc3d141cb8042 0x67c09d86e10722 0x8f45be86ef0396))) (q (q (w 0x8dc30c8b2f05d6 0x7e4401880b0bfa 0x1d9a0e5c6c71166 0x1d2a377c1c90af2) (w 0x2bc49446f18042 0xc4a394c02104e2 0x1ca417c875f8502 0x1d9e37781ee8e53)) (q (w 0x1d7e520875f04e1 0x202415081bf139d 0x23c606689550572 0x23d6010874b0dde) (w 0x414084836715ad 0x200c642816c9253 0xb3c122892d1012 0x23d434e892902aa)))) (q (q (q (w 0x1cb437787a30a9a 0x1439486e1049e 0x2ce05580af0166 0x9d20b6c24302a9) (w 0x1a720b6c16d0486 0x2ac059816d11e2 0x1cb437780af04c6 0x1b8412780210e96)) (q (w 0x109437940b38e52 0x84059875e82db 0x11ec4b487a28167 0x10d40318a2684eb) (w 0x1f5c189861905be 0x1e243f3803904ea 0x7bc4058c8509b2 0x202437785410c02))) (q (q (w 0x174417340638e5a 0x9d617e80b30fce 0xbe403182d51005 0xe9a031c2750d7e) (w 0x1f9c03182e715fe 0x24bc18940638166 0x23213ac24302aa 0x55617d861902aa)) (q (w 0x1fd409d856f02e9 0x22940aa85970c76 0x843a5872d0626 0x55603182cf163a) (w 0x165c3fa88151865 0x1d2c18986190492 0x1b8403882cf0042 0x18c13a867902aa)))))) (q (q (q (q (q (w 0x150447240638e5a 0x2941f7825c82ab 0x168c3db881f11fa 0x165c40482b912aa) (w 0x113c0aa81bf0fea 0x1d2c37781ef1356 0x2962a0869d0042 0x5d430c80250891)) (q (w 0x86409f8a1f02e6 0x7bc0598c851356 0x29437085410dde 0x18e40180630e5a) (w 0x18a052cc8b074d 0x1d9a031c80313e2 0x24fc4d541559356 0x1ba43b3825d80da))) (q (q (w 0x220c3b342758a82 0x9d43eb825d05ab 0x18c39688030a82 0x1b8403b87a284bb) (w 0x18e396806304ba 0x1cb437789ab07e5 0x9d6125806284bb 0xb9c37081e5061d)) (q (w 0x1cb41248619143e 0xf62031c0630166 0x18c12e40b38b0e 0x1e8c13a86790a9a) (w 0x220c3eb40638e5a 0x18e031825d8dd2 0x84a13ac44305bd 0x3394374872d0dde)))) (q (q (q (w 0x1bbc04c43d980c6 0x21cc4e588468133 0x33942a6863087df 0x1cb403183d90fae) (w 0x319c4e540638dde 0x1d9a1eccc810906 0x18c3d143f38dd2 0x11ec23a80dc80c7)) (q (w 0x321428687e50f0e 0x19e206ec9ab089e 0x295c3dc88030482 0x295437480630f46) (w 0x12b401c80eb0f6e 0x19e2224ca1d0d3a 0x29543d187b918c6 0x18ec09b80e70f6e))) (q (q (w 0x18c50e869d0892 0x2692224c6e9095a 0x1f9c00180630f12 0x2992224c4490276) (w 0x18c0fb800b0042 0x11bc12d87a288eb 0x26ac3e486bf03de 0x1bbc23a8a6b0262)) (q (w 0x112437086e90072 0x1bbc3d540398006 0x200a12dcc850dd2 0x9441842418482) (w 0x2b452844498056 0x1124056c63b1672 0x18c3c4803904b6 0x11243c480ac8073))))) (q (q (q (q (w 0x96e23a80ad80c6 0x96c02784ef1221 0x239c056c063015a 0x321401c87d705aa) (w 0x32143b34039815a 0xe601c8098815b 0x18a04cc25d0ecd 0x96e67281cb8396)) (q (w 0x18c65383ab0481 0x18c17c83e48483 0xd4406e42d5842a 0x24ec53486a508f2) (w 0x2d0437082d30dd2 0x2c2409a86bf03f2 0x26ac0318c8505aa 0x18a06ec24107e6))) (q (q (w 0x33943d180dd16fa 0x8fc40140dd87e6 0x37403187a30a7e 0x9062a487a281bb) (w 0x1bbc40486010c0d 0xd463918af885ab 0x3394401859705a9 0x8fc03141cb8396)) (q (w 0x1eaa0e5c1cb05ab 0x72c64286ef04ba 0x1f5c44180ac8397 0x296c12640ad81ba) (w 0x554503896108ba 0x72c45987f51012 0x19e43d183bb1006 0x1f5c4fc825d077a)))) (q (q (q (w 0x11740b943e581ba 0x72c4598a070072 0x1544293808887e7 0x1fd41f284f707e6) (w 0xe7c19681cb1166 0x27e412e83bb1006 0x5521f2c0dd0fae 0x11642d4415584ba)) (q (w 0x16ac0aa8a070072 0xd641af81cb1166 0x97406e87d70776 0x1fd412689608073) (w 0xe440488030396 0x27e41f286e100e6 0xef433c87a30776 0x2b414980dd0fae))) (q (q (w 0x107c15c884e8073 0x202463484c10d3a 0xe416a8803192a 0x1f5c3c487e7065a) (w 0xe60e587f501ba 0x272c12d825f0b51 0x1f9c2d580991356 0x72c06e87d70f12)) (q (w 0x55601c80ad0526 0x1e8c25c83410351 0x258c1c2836d1376 0x233c4e581f9129e) (w 0x1fd43c487e71356 0x18c05681cb1166 0x1f5c0aa88090072 0x1fd4120809901ba))))))) (q (q (q (q (q (q (w 0x5d201cc6f10396 0x167c01c40418082 0x7242bc868880c7 0x167c4ca81ee8133) (w 0x26434f86a10bf6 0x168c2cc869701ae 0x2b62ce80388133 0x3194491864b0d05)) (q (w 0x3762ca803881af 0x168c41f89951321 0x1a842ff88350b3e 0x92c06b80210d26) (w 0x1a844ca85f682ab 0x1a3434289a90a9a 0x4ac34188a100a6 0x104c4b988b712d6))) (q (q (w 0x8441a869302aa 0x248c45b868282ab 0x55467e8c290456 0x180c2f441558d26) (w 0x25fc34f86990d0a 0x168c26785991222 0x1540bb80210d26 0x1e40ba813b0d12)) (q (w 0x72e2ff86a08353 0x5d409d8cf50351 0x1e6491868300f2 0x8f434d85410d09) (w 0x23fc01c41a98496 0x1a14109868c8483 0x39c67a817700fa 0x20d467e8079122e)))) (q (q (q (w 0x55434981cb0042 0x198c039873880f3 0x72e0e5869280e7 0x1b8c33d81850fb1) (w 0x19bc54f879684b7 0x97645d87210fa2 0x25b216ac0211291 0x6fc2a58a8b03ca)) (q (w 0xa5e5af829686bf 0xe1634d80d10e91 0x274c2b189fb0625 0x26643e98443059e) (w 0x26643e98443097a 0x275406881188777 0x1a643f881bf0b32 0x274c12b83bb0b2e))) (q (q (w 0x26643e980210e8e 0x17ec68d43bb8ff6 0x87c3b183bb1302 0x2bc456e833e8777) (w 0x17ec3ff8249048a 0xeee3fd83bb1002 0xeee1dd85fd1001 0x7b43ad85ff1a35)) (q (w 0x9404243e58776 0x840b9817516b2 0x1e442fd878c87e7 0x6cc0d684e688b3) (w 0x139c51c88da88df 0xf74122824908eb 0x139a23cc1e50866 0xf7412284d98492))))) (q (q (q (q (w 0x3444c18c3089df 0x914541844d0b2e 0x143622180210bd6 0xe142a8c97d05cd) (w 0xabc01085eb0e92 0x1a8406885508adf 0xbec2b785fd0e9e 0x110c166850d0ce2)) (q (w 0x25142f582af09de 0x79401084790232 0x275c2cb81ce89df 0x73e2568671048e) (w 0x165c61884b71749 0x73c1248b251506 0x4644a2841f0886 0x27d40f2802108f2))) (q (q (w 0x13641ee41cf89de 0x251427789f5039e 0x290c3d341cf83ca 0x11d6122847488f3) (w 0xb1c2268a451861 0xd8426044d98042 0xd8618985910b82 0x340c61880750976)) (q (w 0x1364189824b05f2 0x12ee4e98563048a 0x165c25d86a71749 0xeec0f2824908ea) (w 0x24ca23ac1cf048a 0x92412280211472 0x11d408c85990b3e 0x1cea23ac1e50042)))) (q (q (q (w 0x170225dc1af05f6 0xc4c1b0859103ba 0xf742cb84bb0d6e 0x19f42fe86768977) (w 0x1d3c2fe874889b3 0x12ec25e44ef8042 0x11d41ee859503ca 0xd140c941cf839e)) (q (w 0xa8415882b504b2 0x1d742f580d1053e 0x64e0df81ed0ea2 0x1d5426180750175) (w 0x110c12583610cca 0x9240c98689059e 0x1d8430489d30ac6 0x165c26381e303da))) (q (q (w 0x18242fe876513a6 0x840e78c211a36 0x1c420c9c3bb03da 0x1a9c0e7c7cf0bfe) (w 0x24d446082450492 0x1e120c9c19307ca 0x1b7a0f1c7910bfa 0x1fe20f6c6e50bfa)) (q (w 0x1a7a158c7d10bfe 0x73a15ac6a10bf6 0x1bec39f434585f2 0x2564011803c8777) (w 0xd12085c41d0216 0x2eec01c434585f6 0x841dd43e58b2a 0x11d618780e88777)))))) (q (q (q (q (q (w 0x201a25dc5fd0d41 0x17f43f944c3938e 0x8414d44c78ff2 0x165c27482b08537) (w 0x14361dd81931182 0x1fda2a8c2d90e71 0x1e722b7c7f90bf6 0xc4c17f86b905b2)) (q (w 0xb1c3fc87f10ec2 0x165c12282491862 0xb1c1ec8919067e 0x924618877d0fba) (w 0x842868597048a 0x1ccc2a886a885b3 0x246418982f905fe 0x2c943a783d9058e))) (q (q (w 0x6fc3a187370e8e 0x84286859705b2 0x64c2f585e70446 0x17ac2f389cc8447) (w 0x88c12580e90326 0x16a2111c22308f2 0x17f43e342d98ac6 0xe1406884ba8a1b)) (q (w 0x19c225dc4ef0042 0x15460d981ad0362 0x64c2cb84e9098d 0x64e11184ef07ba) (w 0x5d2111c59706c1 0x1daa0a4c8370292 0x2b4a2c8c7650bfa 0x3c1918193043e)))) (q (q (q (w 0xbe405245a9863e 0x91429281b50bd3 0xc7c3bc83230492 0x16a60c985a903c6) (w 0x275a286c50d0f99 0x842cc811913d2 0xe41e884bb098e 0x165c01085990232)) (q (w 0x2f8a2fdc5950a1a 0x17f625e89d7083e 0x13641cf8a9f13ad 0x120c21f8661192a) (w 0x46425d85fd1396 0x165c2a884c70b32 0x12ee2d480210bf6 0x14d4076800d1641))) (q (q (w 0x27ac1b08089058e 0x165c45983830492 0x2c42044c9d30ac6 0x284c64080890b7a) (w 0x16a40c984bb0706 0x3b623583e68113 0xf742f3824b08e9 0x139c16889f486c3)) (q (w 0x89c03a84788707 0x17ac2f3824b01d2 0x182223ac08907ba 0x168c22544bb85ce) (w 0x22426084f9133a 0x168c2698118898f 0x1e4c51480e50072 0x64c22c8021098e))))) (q (q (q (q (w 0x131e04482b50536 0x131a269ca290071 0x6fc2b784c78366 0x12ea26cc0890536) (w 0x25540f2824f04ae 0xd8601c829b06c2 0x11642548bbb01c9 0x263430444bb8366)) (q (w 0x46420f80d10976 0xd84148825f097a 0xae40d984590042 0xe404482b50536) (w 0x6fc2b7859d09b2 0x4621b0c0890536 0x1164010825f10a2 0x1824263829b0572))) (q (q (w 0xad40d9836105f2 0x6fc2b7859d0072 0x1b9a1b0c0890536 0x168c2ae84c106b6) (w 0xbe4173435b89e6 0xa6c12782570c12 0x26fc08c80d1053a 0x116425dc0210bd6)) (q (w 0x22415a829b0366 0xd6c28c855d0072 0xd84299859d0ab6 0xad40c981b70572) (w 0x11d414d81bf0ade 0x6cc25d43618112 0x39225dc55d0536 0x107c1fa8bbb08c2)))) (q (q (q (w 0x2adc12f84bd0232 0x44402e40e58042 0x18244e3829107e6 0xc4c36082ef05f2) (w 0x26e412580e9164e 0xad40d98459043e 0x2243f4878b101a 0xa540728a7d08d6)) (q (w 0x145c25d82af0532 0x6dc0d9845906b6 0x6f40dc82b50322 0x11d414d81bf0ade) (w 0x64c299808906c2 0x39619d8c3880bb 0xd6a02ec55b00b9 0x6dc02e85190ab6))) (q (q (w 0xa6c0df856f0326 0x15bc056808908ea 0x22423a829b037e 0x168c2af86e680bb) (w 0xa6c0df856f0a06 0x179c41140e98112 0x27cc29041b98bd6 0xe7c23c887d0372)) (q (w 0x17412580e90ac2 0x64c04485e706c2 0xe0c04483dd08ea 0xf7202ec0890042) (w 0x176044805d0492 0x91451c8aff09cd 0xc0c02c82408113 0x87c57f8b2305de)))))))) (q (q (q (q (q (q (w 0x92404486090536 0x64c22c83dd07de 0xf7412484e700ba 0x11ba02cc3dd048a) (w 0x157463440898362 0x22402c85330112 0xf7402e819308b2 0x43c00f83a480b3)) (q (w 0x100c27382c50212 0x211c51383390496 0x91443982490112 0x1164439850907ae) (w 0xf7412480590326 0x2314084405980ba 0xd8c01e8005003e 0x12f4260888b013a))) (q (q (w 0xb3c2218ad105be 0x2b7a00fc05d00b2 0x17fc3c84059858e 0xb1c0e7405d8eee) (w 0x1640e74089859a 0x16600f82450492 0x14cc5fa88450ac1 0x303c1a28312813b)) (q (w 0x22432a821f0492 0x2452074c193003e 0x137c21e81cb096e 0x195408c809d01d2) (w 0x170420f85990b2a 0xac402e81930042 0xeec02c80890b2e 0x30fc4564059803e)))) (q (q (q (w 0xac40df80590ab6 0x64c2f585e70b2e 0x24d4122801f0776 0x7e00f88c1003e) (w 0x7c105823f07b9 0x2e2c1d240598bd6 0x19c42218ad1051a 0x8cc11e893503da)) (q (w 0x82c167823f046e 0x17602c85eb003e 0x1642ca82230979 0x34420f83e48113) (w 0x16449a84330232 0x118a04ec4ef0042 0x12fc0b983810162 0x27428689cb0272))) (q (q (w 0x15440f189bb1756 0x19c435b8089087e 0x8fc49a82370466 0x1642f5801f0416) (w 0x242c0158230813b 0x224219809d02ee 0x24d446181ed0d6e 0x8411f82370466)) (q (w 0x1642f5801f0416 0x7c4f0402b80ba 0x1adc593405d8bd6 0x8dc02e82330ce2) (w 0x2762f5801f0416 0x1642074c59500b1 0x13bc17782f9022a 0x27407082330ce2))))) (q (q (q (q (w 0x8dc07480390056 0x1742f5801f0416 0x82c11986b70626 0xae02e85eb003e) (w 0x83c35b82370111 0xac2f5801f0416 0x15440524089926a 0x17402c80890056)) (q (w 0x5dc5ac814880bb 0x3842c88a1b03da 0x179417782ff05f2 0x110c010802b03ca) (w 0x22602c805d126a 0x7b404ec13d1141 0x3845578a1b0406 0xc4c17782ff0112))) (q (q (w 0x3a40f285e50b22 0xac11b8b47045a 0x78c4dd82330d6e 0x17449a84330aa2) (w 0x7c105823f00b2 0x15445a385e90bd6 0xac11f82370466 0x17ac00f820b00b2)) (q (w 0x2a241d48af0803f 0x1c442a98cc90d8e 0x8cc11b82ef05f2 0x27dc5d2402b803e) (w 0x332468186c715e2 0x17638880598aa6 0xb1c1408a1f06a1 0x8f4015831300ba)))) (q (q (q (w 0x7ba015c2370466 0xaac14f405d803e 0xabc02e89ab0b3a 0x2a9c3a44089994a) (w 0x1bac39a874f0e9a 0x32c5b583eb0112 0x25c48581770012 0x287c39186e7073e)) (q (w 0xbe418982c70502 0x6bc0d9827713ba 0x3d4015820b0356 0x1c72044c021005a) (w 0x1f043cd8c310b8e 0x29410685970fde 0xb44188802d05ce 0x22400f802103b2))) (q (q (w 0xdba070c0f5029a 0x3a60108739165a 0x76407a873b05a1 0x53404483110042) (w 0xb8c3bc856c822b 0xc440708115014a 0x3d40a6808905a2 0x2682052c02103b2)) (q (w 0xc4405288d9027e 0x165c12887dc814b 0x3c400883310dce 0x91c04b807b00da) (w 0xfcc0b98175165a 0x84016820b027e 0x171c38e87dc81c3 0x1e6c59f844b0b2e)))))) (q (q (q (q (q (w 0x3d419b87ef0f82 0x27fa08ac01f0e46 0x7043d34193803e 0x72e2ca89aa8373) (w 0x82c59f844b0326 0xc4c17d80e10e46 0x29407a802b0112 0x73e010802d029a)) (q (w 0x25c12380071215 0x4540e784f91476 0x29418982fb01c2 0x3d40158021005a) (w 0x2032044c14d0112 0x1f62052c7cb0b8e 0x1e345c140e1940a 0x1fac57e82ed15c6))) (q (q (w 0x4540108a40822b 0x7ba0e7c2eb000a 0x454160801f0c72 0x73c3268267005a) (w 0x73c3d78b3c839f 0x26ac02e41d9822a 0x78e08a863903b2 0x221c3ff8c8510a5)) (q (w 0x1e940e781d903c6 0xbb400f81151166 0x14fc11f8804822b 0x7544248c84839f) (w 0x214a0ecc00b000a 0x2b8c01c41e3803e 0x7be00f899283db 0x84a101ca510415)))) (q (q (q (w 0x1714350420d803e 0x17143cf42138d32 0x17143f842238f4e 0x88c1a08b170463) (w 0x1be037876a8483 0x2e72133c1c9171a 0xe6c4ba4291985a 0x7c29f8556852b)) (q (w 0xa6e00f84388533 0x2742158c01f142d 0x7c29842b5803e 0x33e41218d148583) (w 0xc462cf8aba8607 0x25e4628830b00b9 0x11c422a43319682 0x3a46668330866f))) (q (q (w 0x4a419b8cae8663 0x1fbc2e281b10222 0x2364181817506e2 0xcc43bc879b0fc2) (w 0x3034657433180da 0x292c19882ef05fa 0xc0c121871115e2 0x14545cb4331848e)) (q (w 0x14a45d283030662 0x91c3888a4b15e2 0x197c5cb43318486 0x32bc0ba8111027e) (w 0x1b4578833112d6 0xcc612182470e22 0x5d409f81ff1831 0x154c125806d043e))))) (q (q (q (q (w 0x7fe19882470486 0x2e740ff89930605 0x153403a80771a06 0x3a41858ba50e22) (w 0x171c3d340e9803e 0x1b3c03b876e83ff 0xcc600f868e8607 0x253219bc01f124d)) (q (w 0xf7c01c433b92ba 0xd462d08038868b 0xe2132c2650071 0x15ec01c435b9092) (w 0xdbe2be803886c3 0xfa2138c56304e1 0x7c25943838ac6 0xeee00f84aa8753))) (q (q (w 0x16e21ebc01f0b6d 0xf8c01c43dd803e 0xf8e2bf803887bf 0x17721f2c01f0aa9) (w 0x7c2f143e9803e 0x10e600f85de87eb 0x12ba21ec01f0945 0x7c2f0444b803e)) (q (w 0x9be2b1826e88ab 0x21ba135c26b0071 0x158c4594459803e 0x11be00f882488c7) (w 0x2a0223ac01f158d 0x7c4b74479803e 0x12ae56580388947 0xe2257c563155d)))) (q (q (q (w 0x7c5f344b39562 0x12ee2b18b3c896f 0xe2263c5631729 0x158c46644d98ab2) (w 0x13be2b1850089cf 0xe2280c01f11f9 0x132c01c4503986e 0x135600f84d48997)) (q (w 0x2aea24dc01f0935 0x158c67245098ac6 0x145600f893c8a1b 0x2fd228bc01f134d) (w 0x7c15145198ac6 0x14a62b187148547 0x1bda0efc01f03bd 0x23dc01c45318ac6))) (q (w 0x14d62b1885a8a67 0xe22a8c5770071 0x7c38e45558c0a 0x15662b188168aaf) (w 0x2afc01f0b7d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,129),(16,183),(19,14362001441),(21,594279228830384587738602242200),(22,12550848575),(23,109413622153383),(25,8412728728488221622417),(28,1982578),(31,62871522033746114272919691),(32,465519862299957406928664150155),(33,711647914283884559),(44,594267742780665606905001017469),(46,8188182590),(48,779209057533853835),(49,1761394),(52,66498447197157976588845200),(53,112160656171146),(55,102260688805946),(57,819734300642762767),(60,67707778701016043375304728),(67,95668115996815),(68,72543851175584055045627929),(70,6789163014883785252999),(71,8892357587951122882713),(72,4624926718783162830414067023356047),(73,1013431425616298014),(74,114910240563337),(76,14429650968),(78,120408268595339),(80,8671005667914660831374),(81,136128400686889749762659555718424179056646),(82,136354072584312),(83,36574175502955779451183151),(86,1892466),(89,309522188754937268244220370995),(92,1008923972597653593),(93,941308952808382478),(96,102815679881369),(99,1089990965181923390),(103,963870386419859479),(107,7932816110357723619352),(110,2039922),(112,1117015867520909405),(114,7342299580731087904782),(116,810742502201352207),(118,995345550931353631),(133,4381532852081048213366829793575056),(134,65289816381322892860866696),(138,74961887160650264221007992),(140,14362787926),(142,123615100291544634567647238),(145,33248374904214966652682271),(150,8264983604474263158880),(162,878304192523108507),(163,564566551271195428713596698780),(164,8043618173089699971210),(165,644075225155715142),(168,1035914781552861214),(170,8265127751547974066200),(173,8043492068451037167649),(182,4612231007314452414493),(183,460566589841681077343575556113),(184,716158662683549838),(201,131949583122479),(202,247607957310063223079140941863),(203,132506252443793),(204,8412526041763293757582),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,1000293334364073784938147889181),(209,873791246241448070),(210,873793445264703622),(211,873797843311214726),(212,83572615405592),(218,107214464712872),(220,4575301493668549353489),(221,170161290407227209607417847414915835682850),(224,4169428079254035619857),(226,10847144907794660253702),(227,1058466323049701515),(228,516155),(229,16711893115),(230,711654513233231905),(231,1116988922909286479),(234,15704932475),(235,1058448728514699406),(236,1053948977983152251),(239,8080583716078418067488),(240,3579064714900315496473),(241,67077390590014),(243,4340812027643527954999690524082208),(244,252231819058208790),(245,123157785567328),(246,842266599142613106),(247,68726859456574),(249,1058466873409249419),(255,8255135822),(256,1053937981860438154),(257,8670811985640677687342),(258,1053944579064422538),(260,4501496479333822644269),(261,11677450286),(262,67075511402543),(265,128653062004760),(268,1058448728715944075),(269,66498447057536491931697290),(270,1080993118353334442),(273,15704481870),(274,495421800352833550),(277,120407194738827),(279,8855491120853322301482),(280,1053968765031506022),(282,5756032739718975914016),(288,1053968764896993351),(294,4169428079254035374094),(296,56628540203022),(298,70728875764892618084179994),(301,9150593953747551846433),(302,72544035688053640583184471),(303,8892357587952868188354),(304,9150666047623862616096),(306,102816485367922),(307,119859251167295),(308,563013731606028348),(309,102816350888050),(310,851282596369686674),(311,837769598330101875),(312,819754100241612915),(313,4612231017210325721117),(314,136904298537113),(316,711654512695975969),(323,131949650665584),(325,131956429430928),(327,8389353535),(328,445710404151797989648034963489),(330,69521277962247903201845262),(331,5030607101830246737927361733836847),(332,62129386946639),(333,67077793243198),(337,37783212025555049519997010),(338,1040418383730794526),(339,103366643605651),(340,136347697217651),(341,8486484158688973414439),(342,981886983951990811),(344,67077591719967),(345,123617129618052973334986786),(346,67075511279647),(347,995394484165582994),(350,544965794031984665),(351,63173790476715710720688274),(352,436899746691678225),(353,120409073991837),(356,128657894252640),(362,9150666027836277719184),(363,549472143847866410),(364,1117019165787865203),(365,549472143847800858),(366,549471593488007194),(367,123709555024025),(370,47153494062834282639138847),(379,8929233024861963288623),(385,107212987293711),(386,128655075270710),(387,8412557569709665673355),(388,1053962167894270027),(390,252231818252902422),(391,495421800352833553),(392,7932946731241605333162),(402,14794739153262386675778),(407,508960090381090833),(408,68727195156542),(410,1117025214175879373),(411,126452024983599),(413,74962329585227571386761272),(414,436896997912944662),(415,12550865077),(417,14361845782),(418,120410953375858),(419,12027736546106405347334),(420,131957099716687),(421,126457260597382),(424,1499250),(425,8634116616290619301975),(427,129207046324394),(429,7158178972145177116786),(431,3813556026193334270990556856500238),(432,15235440754),(434,58639506901844915670564998),(436,4612231014461949567038),(439,15235178610),(441,542264285573855104046893105174),(444,119860459298954),(445,1053962723422060682),(447,73450582456313818746601626),(449,981901281160478835),(450,8855256894083166822423),(456,1294399),(459,495439944778072134),(460,495439944778072078),(461,463918595744325646),(462,495439394686681102),(465,123314603015258981840576578),(466,557138306461838821665126088838),(467,125356943507627),(468,53332220182560),(474,12483543103),(476,9187505493132220842129),(477,53332488683552),(482,8929237563101039280158),(483,4464503913093844484121),(485,1080990366889271354),(487,878288799226003489),(489,828755250437603476),(491,66528238829624),(492,9187564041576979849410),(493,8634112156677160951822),(494,66527433523256),(495,120410684416114),(497,14161436786),(498,62129789829200),(499,414381199000559647),(500,563017031416119388),(502,4538444041465041969177),(503,8892357587952800907417),(505,7895990177304360976528),(506,563017030879117372),(508,959382729375531144),(510,1026922431410020487),(515,129207784169611),(516,8486322015905900060754),(517,48384350765078),(518,48384350666774),(519,391858252256043039),(520,564565645204083058395279679624),(521,1008893188151312417),(522,136355549880520),(524,8080642289268698595479),(525,554651545608169671683456901151),(535,8412692696941886718105),(540,563017031416119356),(542,53332488618016),(544,68917073739274110926790801),(546,1026942225639678146),(548,1058448728514551943),(549,53332488683600),(550,819754099772031030),(552,106994436563929452900040754),(553,549489738181656602),(554,563017031415988284),(555,4501415426636164587551),(556,436899746758787103),(557,788217356300263559),(561,15436898419),(567,436897547735531551),(570,108807788399861599707005000),(572,544999332425162777),(574,96217938968721),(575,2515266406971510306941989988876316),(579,8412710713539151020189),(583,123160135155913),(584,123160135155868),(585,8043600158139555364894),(588,4243188036150737166358),(589,9150287701273154871328),(590,549501283456376894),(591,123709823754381),(592,119853277749326),(593,63229301317694),(594,16711590045),(595,544983388365709337),(596,68917073743779359821881503),(597,1062978720179503218),(599,8670983144970533838963),(600,7932973748439779303562),(601,990912325082046578),(602,563016481593212990),(603,436899747497443360),(605,6899902034917157068915),(609,8854941590977798987805),(610,123159933050976),(611,121510196109427),(612,544999333096251417),(613,1058472919582457970),(614,563012083009781840),(615,1859799),(616,128657558593683),(617,71335294367430789385699442),(618,8121000024),(619,85769491177500),(620,9003029042994028437618),(622,7969934802677914607764),(624,136355885326525),(626,128657893843040),(627,1080930438875078768),(628,56628540203050),(629,3837386685927263756335),(631,9150395803062139527283),(632,716156463526002742),(634,981886983818403975),(636,15101239504),(637,563013732679901244),(638,5313220800061794500655),(639,136355146326136),(640,544999332425170969),(641,837732206746263575),(643,100067638165520),(644,6936818044912748806259),(645,1013422628717961364),(646,12483256435),(647,15705358447),(648,563012083009732682),(649,1022419932166848682),(650,563009333223710749),(651,594258372572307193384124743742),(652,8670987648570161209459),(653,9003105611887026856083),(660,1008908579367706720),(661,119857371635742),(662,4464621033075723927632),(664,837756400364838942),(665,579414578187675272741955616882),(666,6936818046562150465651),(667,8043744273329510309966),(668,131957301805228),(673,1053965465556934752),(680,1103502317779632242),(681,124806650757288),(682,1053962719663906930),(683,67077122154558),(684,71031291804385585078034547),(687,544988887400505376),(694,873801694353547418),(696,4280162600086766542898),(697,4501523521823851372599),(698,10671538315),(700,1531967),(704,70729060245896936257798267),(705,128657491779707),(708,4612231017210392829981),(709,752161615071535118),(710,711654511353274393),(711,8670987630975357657242),(713,136355885252788),(726,1080965077316993168),(729,72543814137926288356589600),(730,596758131887771846591286796482),(733,121510666248348),(742,4280162589091381600311),(744,1026924080610386073),(746,1008926175781675104),(747,4243142982560129671199),(748,12214329398),(759,8634085085595334041626),(761,129205704024239),(763,563017031013376062),(764,16108044399),(773,851243555451494426),(774,8412728729037172129949),(775,15089887040847405711394),(776,3350805),(777,3350817),(778,14499591230488700059682),(779,614087778549924108801535311902),(781,990912324880752787),(783,14905428604010761609222),(784,8670987648018593210506),(785,297135834677144667480610062360),(787,3350841),(788,711649014735487006),(789,102266796662930),(790,3187015),(791,1085496717980950733),(793,14942313105852063088706),(794,15052993570294320398402),(795,1035908187906162790),(798,1026924630164873355),(799,1080944184179867760),(800,702641815480746012),(801,544997684231667759),(803,698125016411553834),(805,118208171581587),(806,1116972981198831736),(807,67707778714526292569571424),(808,1053922586415644778),(809,15705358563),(810,2040035),(811,14631493755),(812,5608458770086332391440),(816,123709555286161),(821,123314123386405015691821122),(842,851282595832750239),(851,16711639221),(854,563003285842886688),(856,1089987120515678387),(866,396364600662482975),(867,1080993118353318063),(873,128655411290235),(874,3800466176182080233489),(876,463924642386993199),(883,9150598488137800417432),(886,123159933321309),(889,563003285641101341),(892,102815746990234),(895,981864992377716826),(896,851272699154243614),(897,391843957598208031),(898,508940845907755022),(900,6715331000391569465398),(901,8855279415932480438384),(902,68917073739269712880279697),(903,1085492866602918063),(904,98967590600828),(908,1080966173405634672),(909,86319984476176),(913,123709689503900),(914,9150666047630171045977),(915,9150593984536695742522),(917,1053965470590263392),(919,8929210537655118545042),(939,1080983763846643793),(953,118209245339783),(980,8264956583426120613921),(982,1058470170803470504),(984,614087780985281643245237567520),(993,128657893744736),(999,1008905284121591904),(1022,8412728727937257791645),(1031,914292853273387078),(1032,16108011631),(1033,74959156763271189135605788),(1034,131956831797359),(1036,8412728721890346549405),(1037,133053994713211),(1038,1008893188419747873),(1039,544983389170819097),(1040,4612231017209520439343),(1043,8855473062466563088465),(1044,8855495607955443761286),(1045,15839617219),(1046,842260551895662620),(1047,1026940026280878283),(1048,1058448728514674830),(1049,102266796204086),(1050,100065759191064),(1052,601709890642776143012215996550),(1053,87421443227783),(1054,65289816507438526236926088),(1055,1008902534402867233),(1056,128657491705979),(1057,131957100691567),(1059,8892357587952868016281),(1061,1753174),(1062,102264782938136),(1063,544997684231733304),(1066,12483256398),(1067,13087752315),(1068,1121520012542247048),(1070,118208171548814),(1071,118208171557017),(1072,131953610055734),(1073,716157013415608374),(1074,963850593868234838),(1075,7969961829221803409543),(1076,8043618165941666365563),(1077,55011991514685236757053486),(1078,132506252411081),(1080,123709756670109),(1081,132506252288153),(1082,14631256187),(1083,80273610948732),(1084,1008886590141939808),(1085,837749804301860922),(1087,102266930888860),(1088,4538407992325849735185),(1090,4464634545523806101529),(1091,1058470171944280203),(1092,4612235521361185693788),(1093,995414277253963912),(1094,14765744323),(1095,819735405792378934),(1096,87421443186823),(1097,9150593984536427307062),(1098,10603716663),(1099,102264246067216),(1100,12080611374),(1101,14315123807345938333762),(1102,102265185591326),(1103,131951999442974),(1104,96217939001483),(1105,87421510426771),(1106,102815008759955),(1107,12550815917),(1108,986391133402873998),(1109,55616786497414924738887814),(1111,842260551895662682),(1112,842269348257251467),(1114,1080983769819603056),(1115,120410952949907),(1116,102265051373596),(1117,131956428898385),(1118,58639765196789945935642747),(1119,4501523518525920698394),(1123,68917073743773313179074713),(1124,563003285104230429),(1125,102815008792711),(1127,16711630971),(1128,68917073748282959448973457),(1129,133603213615258),(1130,40213812366483092295593058017282080790),(1131,4464630033127280664598),(1132,986394983640031391),(1134,68010047157495888950247560),(1135,136351925100664),(1136,80273610948686),(1137,64985629549024475609833505),(1140,126458870489184),(1141,131957100232815),(1142,9150427321111833264248),(1143,1053965469784858720),(1145,16108069073),(1148,120409074057373),(1149,7896026202252887867535),(1151,517946946456313882),(1152,1035930177131700295),(1153,968376734893449369),(1154,9187505493130475708561),(1155,75264524628598619060584605),(1156,120409073901718),(1157,7896026206101245640838),(1158,8080646800016091431062),(1159,125356943499435),(1160,129207784136843),(1161,1089999761274945598),(1163,118210050646163),(1165,1058442130840871051),(1166,1058449279075721355),(1167,120407194837142),(1168,7158178969948368552070),(1169,118208171483271),(1170,126456320352314),(1172,6789090952341408055430),(1173,1040427732599685255),(1174,129205167038618),(1176,564567458592812495182448738452),(1180,102816753819802),(1184,549505682375450686),(1185,8633918497494601515146),(1187,5829747655121643888670),(1189,1116979576859156510),(1191,1058470170803527855),(1192,100615985512595),(1193,133603213615274),(1195,56524071171448703609356424),(1197,355818458577190926),(1199,136347294523470),(1202,4464391319254533922841),(1203,16711704662),(1204,508960090381475872),(1205,120407194837134),(1208,1507389),(1209,120407194837127),(1210,126458467934310),(1211,544988887132012576),(1212,15705260155),(1213,8633913992245169733770),(1218,8670866033785418596487),(1219,544988887064903712),(1220,68916704763853643288092819),(1221,990912328639144095),(1222,517946396499173398),(1223,119856968982552),(1226,133051108515864),(1227,132503232036894),(1229,1117015867252736089),(1231,986391134678106271),(1232,14698438810),(1233,1062978719843836079),(1237,16242131067),(1238,118208171556999),(1239,1058469622188753101),(1240,914297800740266010),(1241,1053968769125187646),(1242,126456320450662),(1244,8412728726839155589314),(1246,4612235524110098907218),(1247,8412728725739174199490),(1248,83570467921944),(1249,9150422813659485626426),(1250,129207784521837),(1252,9150404784419448447030),(1253,8412728729038447247554),(1260,131957167767722),(1263,8154442781860312883387),(1264,16173744174),(1265,8892357587952331268290),(1266,87421510361227),(1267,914291202865094726),(1269,15101264077),(1270,1117016417008984216),(1271,128652525133840),(1274,1507501),(1275,563012083009576977),(1276,15101296841),(1278,6862977012776253407290),(1281,102266796621887),(1283,1080993118353596618),(1284,544965794837291033),(1286,4538335941879778246681),(1287,6715398548333900587023),(1288,950327147246575638),(1290,123709823754385),(1295,986391685037965471),(1296,8670992143371883397274),(1297,71032767710572707816292511),(1298,9150548930945954291766),(1299,8412728726838417309849),(1302,96218677321870),(1304,12549873719),(1305,837731660279185466),(1306,517946396431925270),(1307,639039),(1309,131955691233424),(1310,4464575989931483717654),(1311,990879339733221515),(1315,963853889651286094),(1316,8634085150470546735193),(1317,12080783472),(1318,1425471),(1320,1058448728716075162),(1321,6936682921528617214095),(1323,508960090113040416),(1326,66498742214450520209424524),(1327,12550865053),(1328,65893172346843405939556384),(1330,8929066404872709161106),(1331,544997684231815238),(1334,4243215057748501389391),(1336,98416962257043),(1337,15704973435),(1338,1053937981860438159),(1339,16712024187),(1340,102816283877533),(1341,8634062602235907547242),(1346,4464391319254533873686),(1347,1053922586415644795),(1348,1053941280596656251),(1349,4058495388490882342926),(1352,4501523517975896342554),(1353,684613669787197518),(1357,806210857444040729),(1361,120960977551443),(1363,2535600816101219682461846952337442),(1364,1121498023584841758),(1366,4746445367458847277376869625634908),(1371,8892357587952868163778),(1377,12215238719),(1382,127004197142558),(1385,8670987639222433071242),(1387,109960827576454),(1388,563016481593065532),(1392,16645005524),(1394,900812294048522374),(1396,391843957598109727),(1398,3800466176732373311510),(1400,1053941280395296874),(1403,986403780672577695),(1404,74962256266689966742110352),(1406,102816485294234),(1407,12617949337),(1409,12214722614),(1410,4612231017210325729309),(1412,1058449279075868826),(1413,819750797277257782),(1414,8486322025257252274310),(1415,136901412306998),(1417,102815008792718),(1419,126452159406151),(1420,1008921775722152029),(1422,136901748301977),(1423,896308694488260742),(1424,1058470171877130378),(1425,12147990681),(1426,132503366434870),(1427,12349513885),(1428,1080963972637270070),(1429,851280396406726710),(1430,100067638911030),(1432,100063209373750),(1435,101716369547318),(1436,873796744135131270),(1439,1013429777423040668),(1440,986391685037899935),(1442,118208171458695),(1443,1026919682631098536),(1446,129204025663563),(1447,680106771759169623),(1448,8855495625550381531290),(1449,986404327542382734),(1451,495421800084398097),(1452,963870386017198219),(1455,8486511180284925698087),(1458,3800466176182080364561),(1459,87421711663243),(1460,86871082655759),(1463,95118293155988),(1466,102815008792726),(1467,1085496717980688557),(1472,125356406595719),(1474,6863008549519725232191),(1477,96217938993287),(1479,120407194804371),(1481,819741997224288271),(1484,102266796490815),(1485,68727060914256),(1486,810742502202261534),(1490,98967590600782),(1492,68917073748282960992985282),(1493,7158151948349799022735),(1497,6936818046562083356826),(1500,7969898747490334834823),(1501,517963990832963606),(1503,102816082665626),(1505,87421443252359),(1506,8264857502583775559738),(1508,680096875953184838),(1509,1035927975088218151),(1510,6863008546769201127487),(1515,128658296397871),(1518,788217355763310608),(1525,8634062633022300250250),(1531,67705712670180088998838368),(1533,1008892086759727135),(1538,1117019159747502185),(1539,3772973896683362303161559100612655),(1540,96217939026059),(1541,1085466477786890286),(1544,828754701017391134),(1551,125356406595726),(1556,702645114417979425),(1560,1035926881885814886),(1566,549472143847866394),(1568,36573806464468972835561497),(1571,43433863725087),(1576,15704383535),(1581,106665178554525),(1582,123315045737123898500644930),(1584,87421711753363),(1585,96217939001489),(1586,87421711687819),(1588,8412728721890614984857),(1592,8412728714190879137937),(1594,752184154858643506),(1595,8412728728487684751513),(1596,8006404891980710993951),(1599,68917073743777711762456721),(1600,9187564041576979857602),(1601,8412728728487013326993),(1602,16242262139),(1604,123152752181295),(1608,15435948079),(1610,9187505493131415617730),(1616,4243161012903638130719),(1618,16107036719),(1621,837768498281513083),(1622,986391133134307406),(1623,810742502202245148),(1624,981886983952621703),(1625,131953878589552),(1626,977344347165614102),(1628,5866753749205552021582),(1629,131957099815024),(1630,995412625906122888),(1633,131956026073200),(1636,1080962878159519856),(1637,1053962166686457949),(1640,36573806509518714615291935),(1641,1053944577990287390),(1642,132506855489552),(1643,15704998011),(1647,1008893188419584033),(1648,128653464657950),(1651,119856432111632),(1654,5755947143835714732063),(1660,981883686357368922),(1661,6641584554842230366239),(1665,810742502202146832),(1668,1116978477548707933),(1670,963853891463290969),(1673,70728802050033845432885328),(1687,3800425643785433899033),(1692,72541305124040277894774815),(1697,810742502201974899),(1698,117655999504470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576342 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23521b9c01f06e5 0xbda2b0c01f0ac6 0x79a17bc01f0ac6 0x158c53241e7803e) (w 0x15de2b189aa8adf 0x26522bdc5631909 0x7c4d9457d8ac6 0x8d600f82348aff)) (q (w 0x1cba1bfc37f0071 0x7c4a345918ac6 0x7c2b180c68b2b 0xf162b183c4818f) (w 0xe2249c01f0925 0x158c40d451b8a36 0x5be00f816e8b3b 0xe22cfc8d30071))) (q (q (w 0x7c3d845a192a6 0x16de00f86168b53 0x1ac201cc8390071 0x7c48945b98ac6) (w 0x158c19d401f8ac6 0x158e4688c828677 0x1b1a2dec65700b9 0x4ec0cf85bf847e)) (q (w 0x8dc2a945dd826e 0x7e42ee8afd0466 0x1722dfc7730b7e 0xa3c3a745df9022) (w 0x17e402e45e18e7a 0x1fc0168917150e 0x16fc010877302ea 0xa3c02e45e3847e)))) (q (q (q (w 0x22bc43b85e58a8a 0x23842df86510b02 0x178c09b87730276 0x1fc0fd8b0c8b03) (w 0x151c10541fb8006 0xa3c38f45478bea 0x1d62147c7310416 0xeea037c1c900de)) (q (w 0x248c5fb45bf88d6 0x1aec0bf86dc8bc7 0x1764581805c8bcf 0x17ae475805c8bd3) (w 0x1aa439985890e9d 0x128c39e812b027e 0x1d34581846b0bb2 0x17f653687448bf7))) (q (q (w 0x17fe0c38a150cc5 0x1d12300c47b0b11 0xe6c3a246038aae 0x2e3c115888e8c0b) (w 0x1a1c3318bc30c0f 0x5fc0c4818b0d92 0xbd446c87328c13 0x1d3a30bc73705de)) (q (w 0xcc658185d90662 0xe2e19c838b14b9 0xffc5ac80910435 0x5cc1c58333085a) (w 0x12144fc84bf02ea 0x12ac3a340918256 0x9a6134873c8717 0xffe08c80ad0c09))))) (q (q (q (q (w 0x2b408c824d0e89 0x133427b8b308c0b 0x12ac3a384cd8e9e 0x1d3429684f70e8a) (w 0xe241c087490886 0x2c0c1988687073e 0x17fc25f8ab7083e 0xccc39b874313d6)) (q (w 0x7bc3a7452d8d52 0x2c2c3a445ff8bb2 0x1cf42ff824b047a 0x1b24303cbc30c0e) (w 0x1a1c0c5866302fe 0x1aa4296873f0312 0x18660f7873c8a5b 0x8f413b8aa70e25))) (q (q (w 0x1d241cf874d165a 0x65c25f83b907d6 0x1a1c0c4873f0066 0x1d0c39a86eb0c0e) (w 0xce354874f0e6e 0x62c3438c770e7d 0x1d0c0198663030e 0xce29686a90e6e)) (q (w 0x1a1c39f8c830cc5 0x1b240bd817f02fa 0x1aa439b87430066 0x1cfc30484908067) (w 0x1d220cbc6a90066 0x176463483bf0536 0x1cdc2b1873d0b8e 0xa6e39c874f0e86)))) (q (q (q (w 0x11542c383a3154d 0x9dc57f871305de 0x92c596823d0e92 0xa6c4f584430e9a) (w 0x1cf430985c70e72 0x1d0407a8563031e 0x1cdc3a187350dd6 0x12b4019846b0e9e)) (q (w 0x63e045819702d6 0xcc403180dd13d9 0x2a9a14dc18f032e 0x12541f584f9073e) (w 0xcc3a787350dd6 0x92c3a4829b032e 0x8f43898b2d04ee 0x6ec3a242778e9a))) (q (q (w 0x2b4113851508aa 0x1bac04487331066 0x1d3430b8ad90e6a 0x17643a787490a82) (w 0xd9c218809f00da 0xd3433083bd00d6 0x1d0c13b89cb0456 0x1aa4019846b0e6e)) (q (w 0xa6c0c78687032e 0x1ae11e87130496 0x242c4e580030291 0x166435383bd012e) (w 0xa6c596806b192a 0xcc39b8743031e 0x25441d406b832e 0x13044458363007a)))))) (q (q (q (q (q (w 0x22613a8443059e 0x9543a284a30995 0x1d2438986430a82 0x2cdc2ec8b250466) (w 0xb7c01e888b058a 0x1cdc3a1839f088a 0x44406d80890e9a 0x4ec399805700aa)) (q (w 0x13c409e85bb0e7a 0x198c0c3868702ee 0xcc0cb817500d6 0x134c3a3403d8d52) (w 0x1ce42ab85e50e8a 0xf4634838d0662 0x13c4384813d0e7a 0x1cdc3a1817702ea))) (q (q (w 0x61c343874f0bb2 0xcc0cb806b0cc6 0x2c0c30c403d8d52 0x1d0c634848300ab) (w 0x1a1c3a785d90e6e 0x65c0358663030e 0x1ce202bc6a90066 0x35406d886b041a)) (q (w 0x113c2e38b3f197a 0xb7c04a874f0bb2 0x1cdc02b8445007a 0x198c0c386870e86) (w 0x1aa4019819700d6 0x1d1c2558744812f 0x2b6402984cd0736 0x1d2447982bf09e2)))) (q (q (q (w 0xfbc30b8b8f0e72 0x46404b873d1396 0x2243a6846b0e9e 0x222c162839f00da) (w 0xf40cb82df012a 0x1cdc0198057088a 0x198c0c386870e86 0x218a04bc6a900d6)) (q (w 0x25c20280df11ba 0xb7c04a888b058a 0x1a1c01e8057088a 0x1d0c0358663030e) (w 0x65c35480330e6e 0x1cf429f81ee807b 0xefc22087390e92 0x176439b8743088a))) (q (q (w 0x1a1c0be86630e9e 0x1c3402a405782f6 0x198c3a1803300ae 0x1b240bd868702fa) (w 0x65c39b86a9007a 0x2cb2019c5d90e9e 0x31fa01ec0331646 0x231a02ac0c502ba)) (q (w 0xec30680650136 0x76c278810480af 0xe7c1ff406b947e 0x12fc19884350e72) (w 0x614507873f097a 0x2cac11b806b0d92 0xf433180330626 0xc0410b816880d7))))) (q (q (q (q (w 0x1ae019806b166e 0x190c3a284b50159 0x2cdc3a682330e26 0x14fc1b1810f10b2) (w 0x17643a4828b0786 0x11141cf803d0e9e 0x1ac1c387430e6e 0x91459b40958e72)) (q (w 0x23c1e08363021e 0x111401e8033012a 0x1ac1c387430e6e 0x25e2468c68812b) (w 0x1d243a6824d161d 0xbf441982491282 0x11c2a681611656 0x2d9c389886300da))) (q (q (w 0x1b242ec8c09024e 0x25c39f8739030a 0x1cdc019806b012a 0x11e01e86630e86) (w 0xb3c2fd8063088d 0x123c0828107197a 0x5cc0bb891f003a 0x318402384f1111e)) (q (w 0x25c39f81850d92 0x1cdc3a1806b012a 0x11e01e86630066 0x1d3425e83690e7d) (w 0x176418982cf0206 0x223c5c587130a9a 0x5640ab8739017e 0x1cf43a78173008e)))) (q (q (q (w 0x1ae01984f1123e 0x165c0f989c904d1 0x27dc3a28747015a 0x92439f8749049a) (w 0x222c1778b2b097a 0x3ec07f80fd0626 0x1c4c03a817310c6 0x1d3c0358c09024e)) (q (w 0x11c01e86630066 0x4844d8406b8e72 0x171c043873300b6 0x174439e823305d6) (w 0x5740ac8485089a 0x12f416f846b02be 0x1cfc02380c30e9e 0xcc03586c9030a))) (q (q (w 0x16e01e86630e86 0x16c19884350c09 0x1cfc047874900e6 0x198c03586c9030a) (w 0x1d0c39b8033007a 0x162c018405b8e72 0x3f41198713010e 0xc4c1ac8363166e)) (q (w 0x12f4260815f0c1a 0x1d2429f80730bb2 0x1b240c2873f011e 0x1ce43a1873700d6) (w 0x16c447803d0cc6 0xc60198047017e 0x9343a289f70715 0x46425f8389105e))))))) (q (q (q (q (q (q (w 0xcc45138435091a 0x1cfc04787490062 0x1ac364818500e6 0x1d3c39b87430e72) (w 0x11c062803d0cc6 0x15408340318066 0x1cf201ec065144e 0x17a441985c70ffa)) (q (w 0xcc3a787370e86 0x1562a0805c808f 0x11c39f818d0a0d 0xda202dc0310d0e) (w 0x12943a6874f0bb2 0x1c4c2a0803300b6 0x198c1258749047a 0x1cfc0188687031a))) (q (q (w 0x4ac529896a80cb 0x1ac032873c80d7 0x1b2417f8b270512 0x1cfc0c681830cc6) (w 0x16c01886870066 0x17643014031808e 0xcc4019c833015a 0x171c2ab40478e72)) (q (w 0x16e39e85e10e9e 0xfd2032c7c300b9 0x4c208406b8a5e 0xb14165800c80e7) (w 0x21e40c28014810f 0x25e11b8b9c812b 0x2d140bb88e310f1 0x27e073864e8137)))) (q (q (q (w 0x19b435981870d21 0x8ac45b8878818b 0x6a402e40ff9246 0x32ba081c021106a) (w 0x19d2090cd030316 0x5d20a4c6bb0316 0x12ec10c856f14ea 0x64c10541598276)) (q (w 0x65e2e78054831f 0x59414280ab04e1 0xa0c13741a985d2 0x86629f87648377) (w 0x11e212ac30b0bc1 0xcec3d242698b0a 0xc42d9873884ef 0x1f3425a87ca8507))) (q (q (w 0x1a7a142c0d11776 0xa6e34686a11042 0x15343d2895f08f1 0x224c1414285850a) (w 0xd601a81048507 0x1e5a19dc0811255 0x1964337434d948e 0x19441b888e086b3)) (q (w 0x44409b88af1522 0x4ec45043678af6 0x1bb44cd844a86e3 0xac2cb822f1176) (w 0xd9c19d8b8b03ca 0x8fc11e811906e2 0x5d409f81290042 0xac22485dc8057))))) (q (q (q (q (w 0x344a015c17502ee 0x16444c422f875e 0x8fc03e82f9046e 0x14d418940598056) (w 0x164116807d8042 0x109c379402b8056 0x82c2d28ac280b3 0x2e3c4fe433b8056)) (q (w 0x4e409e887a86cf 0x165c2ab8c3086e3 0x1e6c0d881ad0366 0x6b40d980dd1a86) (w 0x15e45c243878362 0xe2e0d881ad0366 0x1721c3c59b070e 0x6cc0d881ad1a86))) (q (q (w 0x6cc074895a871b 0x82c0f281b1035a 0x153410540e98f36 0x1e6a1d1c23f0f36) (w 0xe361c683bd8a7e 0x268c10584eb0f35 0x17465585c50fc2 0x18c618811909ee)) (q (w 0x136c149838d015a 0x1c441c387eb09be 0xef40d981b1035a 0xe1c0108742870f) (w 0x147c4d180e8870f 0x136c65585c50fc2 0x6c40d6871109be 0xe8c02e40e98366)))) (q (q (q (w 0x3a607483870fc6 0x3a607480210715 0x5160a284851119 0x20320d6c5430fa1) (w 0x139402e40b98172 0x6ce0df8b568363 0x18a21c3c87500b9 0x205402e438b812a)) (q (w 0x58407e8312871b 0xc20b80f28747 0x3a431e43bd8042 0x76c1f5c3130783) (w 0x8400180ef0202 0x43c03080868203 0x8400180ef0202 0xe8a030c0e9077a))) (q (q (w 0x574233404d809a 0xa2c20c836a8203 0x4040b38485090e 0x91c07d800f009a) (w 0x3a4061800d03ba 0x2b0c1058ca50b7a 0x3cc4fa800d046e 0x18406180fd077a)) (q (w 0x3a4010800301de 0x7540f98874809b 0xed41058ca500ba 0xbf4136823705fa) (w 0x1340af83c10042 0xed42de404d80c2 0x3cc02681330262 0x307a030c0210006)))))) (q (q (q (q (q (w 0x3a4652820b1646 0x13c09883b500c2 0xc01080ef009a 0xfac1228086809b) (w 0xc077804d0492 0x172026c0e90042 0x29843a740618a1a 0xa6c14280310e7e)) (q (w 0x1b4c66b40ef84aa 0x3f6074833881f7 0x10ba080c0e9105d 0x3a44c4410f81d2) (w 0x57607489b88263 0x289a0afc0e913c5 0x3a400841db81d2 0x36074800c8023))) (q (q (w 0x97a003c0e9000d 0x3a455b41dd81d2 0x97e074848683e7 0x307a136c0e91701) (w 0x3a4638428581d2 0x51e07481468517 0x272a14dc0e9168d 0x3a4306433981d2)) (q (w 0x666074819886d7 0x23a183c0e9060d 0x3a44df408f81d2 0xe9e07483a68747) (w 0x17421dac0e91261 0x3a425443bd81d2 0xfae07483fc8783 0x16d21fac0e90ff9)))) (q (q (q (w 0x3a448243fd81d2 0x1046074870e87ff 0xfba20cc0e91031 0x3a405043ef81d2) (w 0x10be074890e8143 0xee21ecc0e907b1 0x3a464043b981d2 0x111607488468883)) (q (w 0x241a223c0e90ac5 0x3a4634444981d2 0x2460748090889b 0xf202bc0e900ad) (w 0x3a4039403d81d2 0x21e074808680e7 0x7ca074c0e91751 0xca4199832d06d6))) (q (q (w 0x1d6c0e4806483e7 0x1bb42f740658e56 0x444094813f0f7a 0x76402e432d80ca) (w 0x20443c8065005a 0x1f0c010877700fe 0x6c2032c32d02ea 0x194010873f112a)) (q (w 0x8fc3e987d50a76 0x3dc05180f880cb 0x2c8c04b40a386fa 0x34c1a140978466) (w 0xc6c4de40f78ee2 0x4bc0b241b18632 0x170c0d8432d84be 0xc6c2e785728363))))) (q (q (q (q (w 0x6c43c743198632 0x2b42cb81b18f16 0xc5c0a581768667 0xd0c06583150a92) (w 0x1dec3b680f70d9a 0xc6407bc0630666 0x170c2ab876c8633 0xccc07b877b0f1e)) (q (w 0xc6c18a86d881ef 0x8fc38b43338ef6 0xcca07bc0f70616 0xc2e38b81b10b2e) (w 0xc54533433381ba 0xd0e07b87830636 0x1e2c1a180ad0ef5 0x1d42185c30b0666))) (q (q (w 0x52c41843198632 0xc643b6830b062e 0x1e0c29e84ed036e 0x1dec18a831b01ee) (w 0xc6c18b85110efe 0x52e3c780f70f06 0x52c05685c30f1d 0x72451887508297)) (q (w 0x17429f876c8617 0x52c18580f70f06 0x3dc1a8873481ef 0x52c2cd81b08297) (w 0x107207bc0f70e6a 0x14941b6845f01ca 0x6fc03b822903ca 0x1074017898481cb)))) (q (q (q (w 0xbe4a7845f0476 0x2ddc0a5c2490e21 0x143457e85a308c6 0x8720d8c57b0b86) (w 0x6c62bd81b1099e 0x1a8408780e301c9 0xdd43c881bf057a 0xaa44f080e58f4e)) (q (w 0x133c2cc87f9043a 0x4fc43b86e50b46 0x17b42f881b10282 0xddc2d3874f0a1a) (w 0x6c62e1857b0aee 0x43c071802f0415 0x14e44b286a101ca 0x147c15481af049e))) (q (q (w 0x166428482e70ff2 0x17b42f885a3099e 0xdd42d3874f0f22 0x21dc0d88b410dca) (w 0x15dc1bb850d0282 0xfb2017c5c30af6 0xbc17540e58ace 0x2592017c50d0362)) (q (w 0x17c409f86e501ca 0x39628685c30aee 0xbe2bd802f06ad 0x7942f681230f4d) (w 0x82c2d187f9037e 0x15ec286802f03f2 0x170c2d3874f0be2 0x1e441fa858c8247)))))))) (q (q (q (q (q (q (q (w 0x242437241b182d6 0x15dc2e1850d0246 0x3ac0738876843b 0x7f409186e5043a) (w 0x170c2bd850d005e 0x2efc57e8198805f 0x128a091c1f903ae 0x18c2d187bd11d2)) (q (w 0x1eec58b84a683af 0xe720fec80d0cae 0x11a4056836d162e 0x5cc07880b10f4e) (w 0x4ac036850d12e6 0x17b43c8896b18b6 0x8763dd80f50526 0xae44038c0507b9))) (q (q (w 0x203420f80ad077e 0xffc28684bd097e 0x1f6c33e81b1090a 0x87437281830302) (w 0x29c40341b18f22 0x92c3fc8b170e62 0x143440680ad047a 0x1c4210ec5ed119e)) (q (w 0x236412182f9048e 0x61c33e821d0f22 0x1eec0d886c30b1a 0x6c401780628363) (w 0x2b406e81fc8363 0xa3a0d8c1b10aee 0x8fc56141fd84aa 0x16041c8421d8042)))) (q (q (q (w 0x2e3c5e6423b949a 0x9560108b9910ba 0x1d943b485851109 0x1a240108733043a) (w 0x168c2cc81c90ec2 0x8ec12a81c90ed6 0x1be037823b949a 0x841c8858103f9)) (q (w 0x28ca037c06f0476 0x7243b28a37075e 0x279c28e41fd843a 0x1d8428c83410a72) (w 0x7f43b1859708c6 0x8cc11e8665075e 0x1d945018a370bea 0x1bc08c8267043a))) (q (q (w 0x1da20fec0210392 0x1a243b581fd04d2 0x724399806f0232 0x2e2c1b8406f8042) (w 0x280c133806f06ce 0xb41c880210392 0x1be056802d8042 0x8f40b7c16f0cc9)) (q (w 0x1da40378761146e 0xb40108a0301ba 0x155c016c1c90af2 0x726016805c80df) (w 0xb40f741fd919e 0x8d41d6835883df 0x11ba0f3c02d03ce 0xb4063421d884a))))) (q (q (q (q (w 0x8ee016829c818f 0xbf459183bd0621 0x165c40242558042 0x95c36f896504cf) (w 0x1b7a147c02d0eca 0x95c14ec6bd0986 0x4e40a0812f0eca 0x152c0e442bd8e92)) (q (w 0xb438c805c8617 0xc5638c85de8623 0xb40a08cb300b9 0xc6605683179022) (w 0xc6418b85a50579 0xc5e0ea81c8857b 0x17418cc0ad1021 0x157a18dc02d1966))) (q (q (w 0x28841bf433388d6 0xc6c009800506b6 0x2c15e83df08d2 0xdfc05686528687) (w 0x4c002835b0686 0x2c15e83df0636 0xd0e01685de8637 0x22aa1acc5a51021)) (q (w 0xcb469c4367800a 0x2ac12781050076 0x1400580131672 0xd9c23e88070dbe) (w 0x2c0098b390156 0x6ac0dd8765000a 0x63c18d826f0502 0xb418d87190042)))) (q (q (q (w 0x165c54288048077 0x1a6c38c81c91022 0x93c3a48385005a 0xee01d87b50636) (w 0x1c64055c35900b9 0xee016803b0636 0x1740ddc5a31021 0xb418d87190076)) (q (w 0x9be69c86de8077 0x63a140c02d0bd5 0x24b46648237005a 0x2dc005837b04c6) (w 0xb40c940b7857a 0xa1c05b803a831f 0xa1c18d403b8636 0xd242a68202816f))) (q (q (w 0x139c4024193805a 0x98e42181c88407 0xaf43d0819300b9 0xee01d80b7005a) (w 0xc5205bc31b0622 0x1694016831b0076 0xf602b803c8623 0x58c01e849f0435)) (q (w 0x2c00980bf090a 0xaf414e84850c36 0x204201ec03b0eca 0xf434d805d051e) (w 0x1d94188874904ae 0xb418d803b0e32 0x20442cb8724807b 0xea41c9840c80af)))))) (q (q (q (q (q (w 0xb14664416381a6 0x8f433b421b8596 0x1e8402b8163030a 0xf43ea87b50dbe) (w 0xb405b8ca50416 0xf40558748807b 0xb418d803b0e32 0xf40dd80b6807b)) (q (w 0x15e2d187b4807b 0x2ae05b8811070a 0x1a6c05582b91319 0x1d2401d87650636) (w 0x20441888597100a 0xaf401e88a3016e 0xf605688148077 0xec3e38471100d))) (q (q (w 0x2ae45181250d7a 0x2b402b88bf0f8d 0x1c2c45a81111022 0x2ac451803b000a) (w 0x1438588b500ba 0x15e01688a30076 0x201a055c1bb0391 0x99c34d87b504d2)) (q (w 0x4944a887491022 0xc4a05bc0570632 0x46c4c682af0c16 0x64c3d0411b8e92) (w 0x46c3b28173015e 0x2dc35e8359070a 0x1f1c02b83190f6a 0x34408d41258076)))) (q (q (q (w 0xd643a4411b8526 0x49438587650236 0x143da80b70d7a 0x15c34d803b0f8e) (w 0x310202bc1bb0632 0x330c02e40b7805a 0x15e01680570076 0x3b202ec02d0719)) (q (w 0x329415840ed87a2 0x49601682268237 0xa7a0c9c02d0451 0xb415041bb805a) (w 0x8a601684b4844f 0x11fa133c02d0939 0x3dc192428f81ee 0xa7e07b8632853b))) (q (q (w 0x18d2150c0f71135 0x3dc00042bd81ee 0xc4601684a28003 0x472105c02d0415) (w 0xb41e3411d81ee 0xc6e07b8c5c862b 0x652192c02d1281 0xb40f1419581ee)) (q (w 0xcb6016851683c7 0x19aa1a4c02d0e09 0xb42fb435981ee 0xdd6016856086cf) (w 0xda21c2c02d0afd 0xb44094369805a 0x836016820c871b 0xd7a14bc02d052d))))) (q (q (q (q (w 0xb400f435f805a 0x1560168054803f 0x18219bc02d066d 0xb40cb4061805a) (w 0x28e07b80a2832f 0xe1a07bc02d03ad 0x17e40e4402d805a 0xe1e127823a83af)) (q (w 0x1321c8c5bf08c9 0x84315404d8016 0xe7622484408727 0x102015c5810055) (w 0x34c51a40418016 0xffe2078304878f 0x225c44e818503d5 0x117e52b88068893))) (q (q (w 0x7221a2c34508c9 0x343457644678a7e 0x1eec35080d10f76 0x7ec09e830888fb) (w 0x5dc0ba80d510ee 0x1b45b2820b1716 0x138c1d6839b072e 0xa4c3dd83410a92)) (q (w 0x1b5437240d588fa 0x203206ac7bb01aa 0xeb43dd89870b36 0x192206ac0d50e9e) (w 0x24940e44309853e 0xe6e62881c8872f 0x11616b80451879 0xbaa16bc5a31095)))) (q (q (q (w 0x4a453c82fd085e 0x11fe0568c9088fb 0x121e3d282b90d19 0x1534246c23f0415) (w 0x99c34d83250923 0x19da24ec69f131e 0x634334853f047e 0x92c3d0449f847a)) (q (w 0x127c10585410a9a 0x127c105854d0cd2 0x8fc34d449f831a 0x1a342a6853f0416) (w 0xa1659182848947 0x15345b38cb902ed 0x128c14281710416 0x238429f863e82e3))) (q (q (w 0x1fc0408c61050b 0x9245d2407f847e 0x3294252c2451646 0x128c03f820b0a9a) (w 0xa4203fc49f02e2 0x104c1228b230492 0x61436f4171895a 0x8dc68142918cee)) (q (w 0x104c0c28b230466 0xa442a0820b095a 0x82c04b807f02e2 0x104c0b882910a82) (w 0x340a03fc4ad00fe 0x19a204bc30105fe 0x82c2a686af0316 0x19a2251c07f047e))))))) (q (q (q (q (q (q (w 0x12a625186770a7e 0x12a40c584d70d79 0x105203fc07f0946 0x1eb220ac4f30b2e) (w 0x5e436744a38aa6 0x89c32380cb01a6 0x66c12b81e5036e 0x25ec2ad851c82f3)) (q (w 0xc74193841509e6 0x16740cf8179063e 0x21ec44780ad0336 0x8120bcc293045a) (w 0x5e416b41b795a6 0x66c18f819f036e 0x5e42d2873682f3 0xc0c0c941798336))) (q (q (w 0x81610688e08327 0x1944149c5450edd 0x7241f485271056 0x2b43c685c30b0a) (w 0x21dc446846b0b2e 0x34c46b43038336 0x165c05688650f1a 0x223c0cd88790b46)) (q (w 0xc7618186ff0b4a 0x12f459f89df0779 0xca41958bbb083e 0x9a434580d302f2) (w 0x21942cb878d0dfe 0x169444788770b46 0x2b418e83030336 0x19045a78b7484d3)))) (q (q (q (w 0x107c2d1886508e2 0xfa44e28780863b 0xa8e2e3831f0546 0x1e342c2819f063a) (w 0x168c43283d10b2e 0x12f423582a2863b 0x1e342c2819f063a 0x219437f83d10b2e)) (q (w 0xa8a18ec8770b46 0x161418e887908da 0x165c432878d07a2 0x21dc37f819f0b46) (w 0xc0c05682690d9e 0x7220bcc1790336 0x170c10642698b86 0x82c47088770547))) (q (q (w 0x6fc2a581928607 0x21da0c9c20b111e 0x64c57b86ff03de 0xd442a5832103ca) (w 0x67c0cd831f036e 0x82c0bc86370606 0x1bc3b7819a8327 0x160a0bcc1790c6e)) (q (w 0x64c0bc88690be6 0x5144d041b78336 0x66c42b8178828b 0x75417189a08607) (w 0x66c18185f302f2 0x6de0db81798326 0x7e411b8afd1a85 0x15ec28680e5125a))))) (q (q (q (q (w 0x14fc13b879681cb 0x3940e482b90b56 0x257c29f820281cb 0x9de44f81c88407) (w 0x1f1a0f7c54d03dd 0x1e9a181c7950a7e 0x282218ec8070a7e 0xe9c284432184ae)) (q (w 0xca601781c8864f 0x82a1f4c063093e 0x91c6084415847a 0x12a6169806088db) (w 0x11b61218aa908d9 0x104c03185770205 0x40e25683e902aa 0x1e625680791851))) (q (q (w 0x15dc255c07f0391 0x1e406b84ad02aa 0x1e6031810307d2 0x1f4206bc64b0bc5) (w 0x83410541038b46 0x175443c809b0102 0x192c094812b024e 0x26e03c879701ae)) (q (w 0x153406bc1eb0391 0x5cc04f8c090416 0x1be403c87970136 0x5cc0ba809f00a2) (w 0x3da04dc0790136 0x1ad40c3866f01fe 0x1e603c80990136 0x26e3b482290ed5)))) (q (q (q (w 0x27e43a824b031d 0x3de03185cf0409 0x248c04f88b706e2 0x39c07b887a813f) (w 0x27e491809f02e6 0x267c0b989a10961 0x7bc47040f7827e 0x64c07b86ff10ee)) (q (w 0x27c4918917043e 0x3de1df818e813f 0x12443a8723007e 0x319411589e50276) (w 0x1aaa01fc079013e 0x18a04fc665030e 0x168c64840ff80c2 0x19dc0c386bc824f))) (q (q (w 0x3fe09380fe82ab 0x49e33e81870d85 0x16ac56c84710719 0xbc2ac839a8327) (w 0x7be010813b00c6 0x8164d6808502e9 0x49c2d18c910451 0x18c10f82050252)) (q (w 0x3fc01f809903de 0x1b040c3867a83df 0xfc04c8599040b 0x2ecc02041ef83de) (w 0x232c189808500a2 0x7bc589812905fa 0xfe07f803f043e 0x10620289670f19)))))) (q (q (q (q (q (w 0x173c07fc50f0391 0xc7c2d1806306ae 0x3c0098009036e 0xfc10585810ea6) (w 0x148c117871083df 0x23840d381a3002a 0x1dcc31f819f036e 0x10640f983890702)) (q (w 0x3024325843102ba 0x2ab443b40158466 0x166431f8a070c9a 0xde40af84630ee6) (w 0x18c24585a3090a 0x12f44f584c108d6 0x563258c09002a 0x8fc0aa85890719))) (q (q (w 0x18c0938599040a 0x16040f78015013e 0x11ac04c803f0416 0xe321b8c079097a) (w 0x55403180c504e6 0x12fc11f812701d2 0x10cc1028581013e 0x7bc1b88099002a)) (q (w 0x27e03c803f0416 0x3161b8841702ed 0x148433a81870d75 0x314093822d1736) (w 0xedc080838902aa 0x10b40ae809f073e 0x1e404c801506e2 0x8f40f7803f0416)))) (q (q (q (w 0x199a00ac03f0416 0x25a01fc6cf0302 0x13dc14c4079846e 0xe8c1cf85a30ce6) (w 0xb1c144867b0a16 0x8dc11f8d030cee 0x60433480790626 0x73404c803f0466)) (q (w 0x16da01fc015047a 0x2aa436f80630b46 0x8cc189823f055e 0x1e411b870080f3) (w 0x5411e81cd007e 0x40a00ac015107e 0xbc19b403f8a96 0x5410580630b46))) (q (q (w 0x168c0178342802b 0x1e1203cc08f00c6 0x1e040da8889048a 0x16142e3835705be) (w 0x1dd403181b71646 0x4c18f80410f22 0x121403c8009001e 0x10621a84bd08d6)) (q (w 0x1e6361838d0d79 0x25e1778aff064d 0x19f42c48ad90cca 0x266010817d0cf6) (w 0x162456c80970d95 0x1e404c86e30dca 0x10d425e846b0b32 0x25e01080150082))))) (q (q (q (q (w 0x27e00180870749 0x3161a5813105c9 0x3141f580e30215 0xb7c2d18245013e) (w 0xfdc439809313d6 0xf3c04b815f0806 0x10d425e84c10082 0x2aa020c063002a)) (q (w 0x18c01784c1077e 0x10600a8041086a 0x25e17f83010e21 0x292c4ec84fb15e1) (w 0x25c277829b0496 0x301a04bc24305de 0xc4c284820b055e 0x30c414d8097047a))) (q (q (w 0x2c8c2678243048e 0xc42d180630b32 0x1f3a04bc0150042 0x27e6578b9d02fe) (w 0x27a055c22900c5 0x316123809f8486 0x722074c041012e 0x179c3e94101913a)) (q (w 0x1b7c0bf86bc8207 0x82c12580550faa 0x42e04b8041047a 0x22e40f5817f1139) (w 0xcfc02080970216 0x25e00a80e9058a 0x3a600a80410f52 0x3c00980950d9d)))) (q (q (q (w 0xd400340958012 0x22aa01ac0e307d6 0x1341c5410b846e 0x25c40e801501b2) (w 0x106c380404d8082 0x36640e83010596 0x13404b810b0029 0xe2c11980108217)) (q (w 0x3640b281690092 0x207400a810b0596 0x42e0748041012e 0x5408582330069) (w 0x85c01a410b81d2 0x55616583d2824f 0x19c0398b1f0261 0xe2c05a81550022))) (q (q (w 0x5a40248127009a 0x25c40e801502ca 0xfa024c0e90082 0x42c10581c900fe) (w 0x207402482fd10ea 0xe2a01fc041012e 0x12640e8133025e 0xd402680d91251)) (q (w 0x25c40e80150602 0x3f2039c0e90082 0x41c01b8023121a 0x38c01a8067021e) (w 0x1cc0b281690092 0x25440e8015007e 0x8e0748041012e 0xfe21b80e31771))))))))) (q (q (q (q (q (q (q (q (w 0xf841c58b6f010d 0xed4083835d083a 0x10dc01f804d0092 0x207400a825f0912) (w 0x8c0208097012a 0x25c2478ad6807f 0x12601f80230082 0x207412281710f9d)) (q (w 0x82c0cb806280cf 0x4b43ea82330eb6 0x43c1c781610f9e 0x20740118095020e) (w 0x414165806701b2 0x3a400a804d0092 0x112a039c041012e 0x11ac2d1884f104e))) (q (q (w 0x96c03380730522 0xabc16582cf083e 0x1340248105020e 0x3a40208097002a) (w 0x95465840238046 0xc0401f821702c2 0x25c40e80e9006a 0x8e00a80230082)) (q (w 0xe2a01ac24900cd 0xd201fc007001a 0x126020809701d2 0x1f6c33e81850dc9) (w 0x19e4fa803e809b 0x1ce25580550fa9 0x8c05f80e900cd 0x10404b8015103a)))) (q (q (q (w 0x297c224807280cf 0x82c0208097103a 0x19e0248067046e 0x166412d807f0155) (w 0x2762039c041012e 0x1cc26782c9077a 0x36405f82cb007e 0x25c40e804901d2)) (q (w 0x5401180670082 0x8e0208097009a 0xfe05481550021 0x10618981571155) (w 0x41421b889115c9 0x2174189828d0212 0xb140d5802301be 0x10443f4049802a))) (q (q (w 0x82c20a8581046e 0xfc2d1863704a2 0x1b406f8313042a 0xfe42f885d009e) (w 0x2764470822f0435 0x82c119823f17ba 0x6dc43b863704a2 0x84165803100da)) (q (w 0x914119805c8083 0x133c020801100bb 0x217c42e804f0b46 0x12401f82cb005e) (w 0x84018802300c6 0x168c02e403f802a 0x1a541d34041805e 0x17459083da80bb))))) (q (q (q (q (w 0x13c03680211206 0x2174040820b10be 0x1f2027c4cf0b46 0x255c1f582fb074e) (w 0x37c42f804f09ea 0x13e42e801d000a 0x4ac43f804107d5 0xfc027885f027e)) (q (w 0x5401180630092 0x8e1fc8382802b 0x49201fc0031641 0x21040e44041837e) (w 0x13e04884bc8093 0x82a02ec49f1911 0x14fc03040678616 0x11f4115814880db))) (q (q (w 0x5cc06d869880e7 0x1cc09f81890ca2 0x9ac23e89790d76 0x29c2039c57b03aa) (w 0x1cc42083930272 0x91c578407383aa 0x19d434c82431646 0x1b7408181850306)) (q (w 0xa02039c4ad00e6 0x12ac039823d0496 0x3144105407380e6 0x25e40e44091847a) (w 0x24653d8091012b 0x7544208b8f0725 0xea41d6879e812f 0x24433a80730153)))) (q (q (q (w 0x168c1a987b28157 0x200205fcbd7016b 0x25e169809706ce 0x25c05580b50a1d) (w 0x2bc40468650812f 0xc4c138821502b2 0x8416786a701ba 0x2363c08c5b114a)) (q (w 0xa400e80230839 0x18c09d813f0ca2 0x1ecc42e80df10be 0x229404687ff084a) (w 0x25c3b180a9083e 0x8e048867500e6 0x18c00f85a30a1d 0x1cc35688008053))) (q (q (w 0x1ffa048c7c5011b 0x24404bc42501ba 0x1aea048c0290f66 0x109408b87ff163a) (w 0x34c665849908a6 0x8c36e80210e8e 0x1f144bc809107a2 0xf9a054c0290f66)) (q (w 0xf4405487631996 0xa43d987c50122 0xa72048c0230dba 0x188c31282f300d6) (w 0x9fc22a406b8576 0x108c035827b0153 0x157c1dd81d30842 0x1c1c12b898d044e)))))) (q (q (q (q (q (w 0x200407a80730fbe 0x1d1c069857b0ec6 0x1ecc01186dd0042 0x175c3b1406b8052) (w 0x8c36e80210e8e 0xea2055c0290f66 0xc6c1ac840d069e 0x2d43f840d988ee)) (q (w 0x34c00d81c3081a 0x843a380290f66 0x183a05ac0230dba 0x47447f82f305e2) (w 0x89c0e980d9016a 0x95c400806b0156 0x1cc3ef87070ec6 0x1d1c01487b301a6))) (q (q (w 0x1ae01186dd0042 0x4d43ff83330351 0x840398b1d05fa 0x24403580290f66) (w 0x9f413d814e8157 0x1c0c11381d30576 0x25c40a740b581a6 0x2d412c8253017a)) (q (w 0x1d1c07a86110c4e 0x2d63ff82cf0042 0xec41d98cd50ff5 0x36405a835881b3) (w 0x5b423d84590842 0x1f7c05586bb0de6 0x8c36e87b300e6 0x54a055c0291002)))) (q (q (q (w 0x91c307867500be 0xbbc17c8af103a2 0x94c45382e9017a 0x1d1c3ef8707049e) (w 0x1aec30880f50042 0x2a202fc7ff163a 0x89c0e982bb0342 0x36414f80d30e06)) (q (w 0x1aec089805f087a 0x109421187ff163a 0x1cc3ef87070842 0x1b7407a80210e8e) (w 0x20042bd87b30046 0x2ac088802900d6 0x17e03983bb0c4e 0x10f2054c0730775))) (q (q (w 0x17c054835901b2 0xa43d980730fbe 0x1aec17e81a880bf 0x44402f846b08f6) (w 0x8403588010156 0x2bc411b820080bf 0xbac0b382110096 0x23e417e813504ca)) (q (w 0x8dc1198af08097 0x82c15a879e80d7 0x594061806b0157 0x12c66b80230dba) (w 0x17c235847b0d76 0x8dc055406b8122 0x1ac18082ff15e2 0x12c66b80230dba))))) (q (q (q (q (w 0x17c235847b0d76 0x8fc2fc406b8122 0xa8431683468157 0x2fc23786c5069e) (w 0x2ac10582b50a96 0x4bc0e48651002e 0x12c66b806b0266 0x11ec23b84730d76)) (q (w 0xa43d980730fbe 0x8c36e80210e8e 0x2004235805f0122 0x8e66b81c8802f) (w 0x17c04b80170151 0x292200bc0290f66 0x10ac3ff84ad0b32 0x1fea014c0170d32))) (q (q (w 0xa40398a57047e 0xe1c0ea40298f3e 0x7242cb8bd68097 0x17e014820b14ee) (w 0x17c3ff842b0119 0xa3a035c0170d32 0xfc41aa837d0bb6 0xb6c26483dd0776)) (q (w 0xc34127819503aa 0x10ac15c846f0476 0x64051408d819a 0x3e40dd89770776) (w 0x23408f842b0572 0x82c03987df0e0e 0x1ac02f87ff0052 0x843a386dd019a)))) (q (q (q (w 0x23e200cc0170d32 0x1b7400c87631536 0x17c3ff80210e8e 0x1f1435d80170d32) (w 0x12cc078401980d6 0x13242358585068a 0x25cc0b988010776 0x1ac3e280190256)) (q (w 0x10ac010874700e6 0x5c34c805f0ffe 0xae402540198d76 0x6423d88008053) (w 0x17c3ff842b0776 0x5e03980170d32 0x82a00cc2330415 0x2efc105404b83e2))) (q (q (w 0x115c1ca840e80bf 0x15dc3e587a507a2 0x1ce42fe873c80d7 0x246091820a811b) (w 0x1e5204bc341094d 0x2340688bbb06ea 0x6dc292408d8aee 0x452051c013063e)) (q (w 0x2a632681f70286 0x1da2055c1ad0391 0xcdc105406b80d6 0x34c0198738816b) (w 0x25a42af87a48067 0x2fe21286c4817b 0x1fa2061c1ff0f29 0x119c3ea40d989aa))))))) (q (q (q (q (q (q (w 0x261c42540df8f2e 0x3a64af85cc81c7 0x328438185af0b99 0x1d94036875481f3) (w 0x157c05e880480db 0x3f62bd81d6817b 0x722081c57b01fd 0x210c00f41078a52)) (q (w 0x35606a867c8213 0xaf2085c5490edd 0x198419c410f823a 0x1840564111897a) (w 0xea435687568227 0x196032820a822b 0x187a08bc0170e55 0xd3c00d837d053e))) (q (q (w 0x10341d483bb079a 0xb7208ec40b01b2 0x6f41a7837d021e 0x10344bb855f0442) (w 0x17b420583cd078e 0x1e94212825701a6 0x15343cc86f50e72 0x8fc141410f8042)) (q (w 0x472091c4ad0042 0x34c0f483c703a6 0x44c08784e304ae 0x10940e787a4823b) (w 0x43c1058123023a 0x58a087c84b0226 0x43c3aa87330e4e 0x212c0898021095a)))) (q (q (q (w 0x4760108046821f 0x1e5c1f783210d19 0x1534652876f0f4a 0x1e5c29f87d48247) (w 0x9ec1038614824b 0x408f804505ba 0x6c0e981c50c3a 0x3641e3840d0322)) (q (w 0x34c20581e907aa 0x609185ed04ae 0x12f4403848504dd 0x1214676401b883e) (w 0x6c29f84bd0f4e 0x6e20f816b024a 0x6a022ca930f49 0x48c1058001047e))) (q (q (w 0x6425811d04ae 0x102c0f485690a01 0x1a2400dc2b901a6 0x14fc3b283ef1386) (w 0x1da43aa87330eb6 0x8408780010ea6 0x6425811309c6 0xacc17982090871)) (q (w 0x8643aa40d983d2 0x3643228450821f 0x168c00040d984ae 0x161406c4001815a) (w 0x3e403540d98f9a 0xc0c16b80f984ae 0x44c01088610002 0xcc208ec113021e))))) (q (q (q (q (w 0x151406c411f8042 0x3e437e87bf0f2a 0x17b427180d300d6 0xb5c08f80010226) (w 0x1ae24887548003 0x2b4089811d0002 0x12a404d40018b2e 0x3660be80788137)) (q (w 0xc400a8c79004d 0x3e407684bc81f3 0xc4286811a81db 0x1fa07cc0010042) (w 0x404d8125047a 0x26e2cb80f90416 0x4441dc843f0671 0x12fc4fc83c28237))) (q (q (w 0x1e404c81cc823b 0x8f408e846b090a 0x17e400a816b095e 0x26c07c820b0952) (w 0x14fc3d240998002 0x3b418140f9900a 0x8400a80270132 0x165c000809b0952)) (q (w 0x1cc477406d80da 0x92c03f40998a8e 0x207459180348137 0x1b40b580358826) (w 0x3b6036824b0002 0x257c243804507ad 0xf641f780458f4a 0x54013811f8ede)))) (q (q (q (w 0xb72091c0210062 0x95c2e783c70442 0x124409182ad091a 0x84018816b0952) (w 0x1b40008015004e 0xefc438412381da 0x6040bd86650d56 0x31c3a983ef0d12)) (q (w 0x4091806d01da 0x6036812300d6 0x45a036c0730fa5 0x405640738ba6) (w 0x3b600b87d28003 0x215208bc0010685 0x233c4da88df147a 0x212c093c0d30247))) (q (q (w 0x4ae0f5800100c6 0x1d344258b290439 0x233c095873f00c6 0x4ae01081170b9e) (w 0xc2096c5cf00c5 0x204409580210562 0x49c013412f8002 0x40108031002a)) (q (w 0x8fc095812f03d6 0x2d2093c001016a 0x8401940b5847e 0x48c019c0631096) (w 0x173c00080631096 0x7ac0934123824e 0x41cb81238246 0x140c095c50d024f)))))) (q (q (q (q (q (w 0x1c9c576412f8246 0x4bc09580631096 0x43b0875b0eaa 0x48e0918127119e) (w 0x1d4c091844702dd 0x1a22093c0010ec2 0x4ae4258769094e 0xd04095812710e9)) (q (w 0x43b080631096 0x233c3b480210e66 0x4ae0df8c46824f 0x1d5428681270416) (w 0x1d8439983cb0392 0x4b4093c0010042 0x28444d7412d822e 0x4be25e811d083e))) (q (q (w 0x26d442a80430175 0x111c0978483089a 0x48c0a285c90002 0xcc096884b02d6) (w 0x10e08b81270b9e 0x240405dc4a71099 0x4b4425804311be 0x10e08b88cf0002)) (q (w 0x220420f81110cc5 0x18c4258341081a 0x10c3a287490e72 0x40b58021028a) (w 0x49c2e780330246 0xce08b8875022e 0x2d2021cc910919 0x28a08bc0330002)))) (q (q (q (w 0x28e1918009001e 0x212a093c50d022d 0x24044268833094e 0xfbc031884b11be) (w 0xcc09180010042 0x21d40938117119e 0xce08b8857022e 0x72208bc3d905b1)) (q (w 0x2a8c204410b8216 0x12fc08e841f0702 0x98a091c021097a 0x41c2412799ae) (w 0x2e3c32640018066 0x4b621284b68067 0x265a097c81100c1 0x132435186811646))) (q (q (w 0x1b94371894b0c02 0x82c64880608263 0x9da099c12f047e 0x52600081458a62) (w 0x53e5c789c10075 0x53c4cd80e504c1 0x32941058b8f0076 0x22ec4bb82608077)) (q (w 0xa145c5823d1336 0x82c2d1809d0076 0x165c0a48061194a 0x494083403b8266) (w 0x4c4365403b8076 0x109401940e58002 0x92c24d40339336 0xddc2c8410792e6))))) (q (q (q (q (w 0x2382005c00b027a 0x2c41c841498922 0xcc0a4813902e6 0x180435740339096) (w 0x82c2a687a70f4a 0x1ac0198973047e 0x165c072800b00c2 0xce099803b0b46)) (q (w 0x1ae3cb84910391 0xce01d850d0066 0x1e43d382730f49 0xee02b864b0a7e) (w 0x117a02bc5a30265 0x12840708425022a 0xcc02b884b017a 0x15dc06f81330b2e))) (q (q (w 0x153460540df8066 0x68c0d281a711c2 0x1e94250812c81c3 0x15c42584910f2a) (w 0x1ac06f8033018e 0xcc2bb80df0b2e 0x15e07e80338266 0x3b400f823f0a8d)) (q (w 0x38a019c0570066 0x22742ca405780c6 0x43688acd0db6 0x4f40ef406b8066) (w 0x32cc1d5805681bf 0x724019885511be 0x15e0fe81c903d6 0x22f206fc37701bd)))) (q (q (q (w 0x2132071cb8f020e 0x37c07180e5816e 0x1094124823f0416 0x1ac0e489b511be) (w 0x18c42580dd015a 0xb406b803300ae 0x1ae019831900af 0x15c035847f0919)) (q (w 0x7540eb40578066 0x1b442ca86da80d7 0x38e0008cd301bf 0x38c2688393062d) (w 0x143c02480ad0a1e 0x11c0198057015a 0x1cc0f140338042 0x6dc3b7852501da))) (q (q (w 0x3c009831f0ea6 0x12601983230012 0x196c35c80750081 0x8a437140418d5e) (w 0x1ce000810080af 0x38e11a81e70699 0x128a014c0d10051 0x22425e40d186f2)) (q (w 0x406f40898886 0x20a206fc001113a 0x40604e8b8f1716 0x111c42640bb8176) (w 0x6fc0e08315112e 0x215405dc0bb0416 0x26d446f8cb31202 0x37c031884b0686)))))))) (q (q (q (q (q (q (q (w 0x1362083c049025e 0x26844468ae10726 0x41c191832b0026 0x21d41a14107825e) (w 0xd0a083c127020e 0x12140274115919e 0x454083404f8042 0x19e11f8066820f)) (q (w 0x18c1f780e51095 0x19c286887511be 0x722033c23f0416 0x82c6488067136a) (w 0x41c0248067847e 0x1df442b810a81cb 0x1c8c04940e581ca 0x24e1ce844107b2))) (q (q (w 0x39405ac8cf0169 0x51456640e5820e 0xdc08641078002 0x28ec1e1897301b6) (w 0x111c0ed844d1052 0x2b6407c4037971e 0x474235831d05ea 0x43c652820b047a)) (q (w 0xdc027807900c2 0x2b42d184af0016 0x13e0fc820a806f 0x212040c0810415) (w 0x87c1004085843e 0x42e0fb820a81f3 0x82a086c21f1029 0x8e41054115846e)))) (q (q (q (w 0x49e48d820a823b 0x16b2096ca2d0415 0x12ec105412f843e 0x516136820a8267) (w 0x82a0a4c6210415 0x87c53a414f9756 0x556450820a82a7 0x82a0abc8870415)) (q (w 0x87c4a141599162 0x57e10f853282bb 0x82a0b0cc630415 0x2c2410541638332) (w 0x59e528820a82cb 0x82a0b4c58f0415 0x268c105416b860e 0x5c622d820a82df))) (q (q (w 0x82a0c0ca890415 0xe410541878822 0x626363820a8073 0xb52050c0a10415) (w 0x87c12e4191843e 0x65e10f83f2832b 0x82a0ccc9210415 0x1dcc10541a183f6)) (q (w 0x6ae2c0820a8353 0xf2015c02b0415 0x2a4105403d843e 0x26610f80988153) (w 0x82a04ec09d0415 0x5401341018202 0x4e45e48172804f 0x6b6133879c8273))))) (q (q (q (q (w 0x18fc43d85c904cd 0x2f0c43b887911c2 0x21320dac22b171e 0x6d41a188df062a) (w 0x1240138415037e 0x63444b41b581be 0x4041a181eb109a 0x70444b41018146)) (q (w 0x4041a18cb310aa 0x37c0248027036a 0x26d40d687f28203 0x1e92080c1010fa2) (w 0xb20c6c797064a 0x22f2080c8110202 0x4e445c824912e6 0x237c44b84250316))) (q (q (w 0x324401381c91202 0x101c1b084688273 0x35c09c8377027a 0xb642468c910496) (w 0x12400a80210146 0xb206bc10101be 0x40406b848d1922 0x233c2468342805b)) (q (w 0xb44678337005a 0x1274346402d870a 0x1fc246812481af 0x143402484150392) (w 0x1b7a06fc02d015a 0x1504192410180aa 0x49409886de824b 0x1b5c36580df0dc6)))) (q (q (q (w 0x40168acd0a62 0x382092c02d0b2e 0x1a3403f8b8f1786 0x153402e8ca50f2e) (w 0x5400580a300c2 0xb405680df0092 0x2b4063800b824a 0x3a43ca405d805a)) (q (w 0x2c02e854d0eaa 0x2b406f8049004e 0x2e0168597005a 0x26407685cb0391) (w 0x12406f800b00bb 0x2c056802c8017 0x5cc47d81748017 0x266c196402d802a))) (q (q (w 0xc439b80328093 0x237a005c00b0042 0x26d443a89010176 0x2c0e48cb310aa) (w 0x19c072802700e6 0x28c0fe81130016 0x165c05a40238046 0x14f408386da8067)) (q (w 0x601180010dbe 0x49a030c10f0045 0x6a4142857518ea 0xc0c65282570076) (w 0xec2b881188077 0x8401b82030606 0x8c00088110016 0x8c2fc806104ae)))))) (q (q (q (q (q (w 0x8c40883190b2e 0x402180228003 0x168c08f8118806f 0x11e4346403b8042) (w 0x1abc2d184a50232 0x1e9c01d879504e6 0x15343aa87a512be 0x8c0108037091a)) (q (w 0xda005c00b0002 0x4019800b015a 0xa4c05187808003 0x8402380230002) (w 0x2e36780928003 0x722011c5ff0e79 0x3543fc403388fe 0xee1698000806f))) (q (q (w 0x10e00084630311 0x1684023c1150aa5 0x40c4804f0032 0x424021c04300c3) (w 0x1ce20a827880cf 0xdea049c2c30001 0x2bf417681330b72 0xbe400040998002)) (q (w 0x2ee0fa8000816b 0x2027c04f0001 0x50c00040d586b6 0x3860a0800081bf) (w 0x2072c1350001 0x4ec00040e9827e 0x41e171800081db 0x2084c1290001)))) (q (q (q (w 0xbf4000410f826e 0x47e17380008227 0x2092c2e90001 0x12c000412785da) (w 0x42e08580008097 0x2094c2fb0001 0xb84000413184d6 0x4de4528000826b)) (q (w 0x209cc8af0001 0x2474000413b9446 0x4fe4968000827b 0x20a0c8a90001) (w 0x2d44000414383da 0x4ce09980008353 0x2f120d6c56d0001 0x524000403b8076))) (q (q (w 0x17e02f80008293 0x20dac9170001 0x71c00041b79272 0x6f615380008377) (w 0x20e1cb1d0001 0x32b400041c58a26 0x73e52f8000838f 0x20acc1590001)) (q (w 0x20b400041d191da 0x75e23e800083a7 0x20aec15d0001 0x51c000415f82be) (w 0x78e2848000828f 0x20b2c1650001 0x262c000416782ce 0x5a60b4800083cf))))) (q (q (q (q (w 0x20b5c16b0001 0x30400041e991b2 0x7ae2a880008183 0x20b7c16f0001) (w 0x2bdc00041ed8ab2 0x7c62b7800083df 0x20facb770001 0xf0400041f7943e)) (q (w 0x7ee1bf800083f3 0x20fec3f50001 0x167c00041ff8a36 0x80e2d080008403) (w 0x201cc0390001 0x28400041898312 0x81647c80008143 0x20ecc1d90001))) (q (q (w 0x2bf400042078d4e 0x82e4cf80008413 0x2108c35f0001 0x6ac00041998332) (w 0xae01580008357 0x210bc33b0001 0x244000407d80fa 0x605480008123)) (q (w 0x17e02f812d02c5 0x7ea054c04304c5 0x4b60cc80d507be 0x338427f8241017d) (w 0x18a05fc30509ca 0x203c230416380ce 0x103c22c83c908d6 0x88c67082410756)))) (q (q (q (w 0x2a41828cbb09ca 0x2a602181630232 0x12c10081150535 0x58c072807282c7) (w 0x534039416380ca 0x2a4021816280e7 0x1714192414d80ce 0x24c0398cdf0d82)) (q (w 0x534036884300ca 0x19c06e80a90086 0x194539826280cb 0x75407f40438086) (w 0x143c027801e80cb 0x1234021406d809e 0x1f6c01b87a68087 0x10c42180c6806f))) (q (q (w 0x98a039c4630312 0x10c02780a992f2 0x58e1b78188829b 0x204402181c912f2) (w 0x536039814d024e 0x11a10cc9110291 0x86402782030032 0x254039814d0086)) (q (w 0x522021c8110086 0x124a023c2190266 0x118c02340739022 0x10e2468042808f) (w 0x31a0a4c50f0129 0x6ac16c414d8a1e 0x24210ec0430437 0x87e0d080390102))))))) (q (q (q (w 0x10944cd81710001 0xdea000c0e90356 0x75407d83e302d6 0x5e410540fb81d2) (w 0x5040ac83e30102 0xdcc23580cb08ca 0x3a42aa80010776 0x3a410f81ab0232)) (q (w 0x2aa000c043043a 0x3ec021821d043e 0x874074821f0002 0x24c09040018086) (w 0x5e443c81a3034a 0x5d42688081029e 0x87c000809d02c2 0x610e804301d2))) (q (w 0x8640cf80810141 0x2760d0821f021e 0x286000821d0086 0x284000897901fe) (w 0x3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150621011632555737134),(3,98967590600839),(5,1121528813467189278),(6,98967590600843),(8,98967590600851),(10,1761313),(11,15704342625),(12,1417262),(13,36574249190844085387386905),(15,15704416366),(16,183),(17,119858982142006),(19,704545),(20,8633630235776529129497),(21,1040426082593824814),(22,6715330999843625779233),(23,14429413491),(24,12214255649),(25,8188215343),(26,1085490666102980641),(27,8486511197880333598752),(28,71031549932690281230909486),(29,1008893738108371040),(30,131949046652975),(31,1058470171877130375),(32,69518990660570998097960988),(33,126458870874158),(34,9150269670931055624247),(35,8671005662416766656558),(36,5030631860632213055198764311781468),(37,11611234350),(38,1008893187614277665),(39,15771983918),(42,8188207151),(43,9150296698028257296414),(44,4612122915422146371609),(45,981884781237755958),(46,1053965465824911393),(47,810741401750978606),(48,131957166850094),(49,1761394),(50,15705358514),(51,131956831313966),(52,66498447197157976588845200),(53,16108044466),(54,126455313752110),(55,8188125263),(57,8855473103153862524958),(60,1117024659453141020),(62,12617859187),(63,79172287078433),(64,87420772081710),(66,648596970684858415),(67,101716369547403),(68,1121520012944941200),(70,69521278227975674916429849),(71,1085491218274820249),(72,129202952192046),(73,14698234013),(74,15705260142),(75,4464575984433388511257),(76,70730240941108692509417518),(77,132498601025569),(78,581901339742410784911437742126),(79,67706487482977378509135905),(81,1925315),(82,136354072584312),(83,36574175502955779451183151),(84,131957100691674),(86,1892466),(89,309522188754937268244220370995),(90,1548469),(91,4464575984431777832985),(92,1117015867252506713),(93,15772000427),(94,9150665977802995195936),(95,614088990132507252445772996695),(96,11342684313),(97,14630740046),(98,8264952079826694578209),(99,14630674542),(103,963870386419859479),(104,71032435601608892952674442),(106,873796743262683250),(107,1117012564556652568),(108,74962255955887155419799569),(110,2039922),(111,14698111115),(112,14698111123),(113,37222724703916062650173116939330314272),(114,14698127515),(116,14698143899),(118,10671579275),(119,5030592244736386583952564610064431),(123,1013424824855248943),(124,1053936882281431087),(125,8634062602233894027310),(126,16108044403),(127,15705358458),(128,1080950780175179806),(129,15705358451),(131,12013887643),(132,10671595675),(133,11476754478),(134,131956831281199),(135,10671579283),(136,1013430327178707089),(137,1548445),(138,1384494),(139,596756620472202372827380629619),(140,14362787926),(141,1121520016971808913),(142,11342585902),(143,12617924778),(144,54408008319310177917214753),(145,594280740393636118623572590679),(146,12617924762),(147,11946770586),(148,1548461),(149,463914196019830815),(150,4584366846801696243785426157846574),(151,1080965076914143279),(152,12013690994),(153,819739803905843246),(154,12684976283),(155,10671562899),(156,87421577379930),(157,8670992152169519923359),(158,129205234016395),(159,15772000410),(161,93468824330354),(162,12080701486),(163,8043591158639566766236),(164,15705358554),(165,132503232151676),(166,128658297274483),(168,1035914781552861214),(169,1053936882281472047),(170,87421510311982),(171,1058470171943985198),(173,8043492068451037167649),(174,1053940179675463727),(175,70729318477786623937232943),(177,1080993115198603310),(178,129205233991726),(179,129204562903086),(180,1058470168857100334),(182,4612231007314452414493),(183,129758144512046),(192,1053941280394928174),(195,132503232208942),(196,131957167767598),(198,1117015861078376526),(199,16107126831),(200,9150666027834801258543),(201,47152719195987749615919164),(202,72544035688037144687468591),(203,7895922620561037066287),(204,873792345753042990),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(209,873791246241448070),(210,873793445264703622),(211,873797843311214726),(212,1080993118353178778),(213,14429708334),(214,106665245663386),(216,558513977450307609),(217,4058747597217444651025),(218,14429708435),(219,12416622746),(220,4575301493668549353489),(221,129207314825355),(222,12617703571),(224,4169428079254035619857),(225,16711393433),(226,124806986301610),(227,120406926213198),(228,999534),(229,16711893115),(230,711654513233231905),(231,1507485),(232,1116980129165262968),(233,87421577379868),(235,1302685),(236,128655880773755),(237,1013429226861772953),(238,1085491220020125890),(239,8080583716078418067488),(240,3579064714900315496473),(241,846776797584769139),(243,120960977617055),(244,120409543901343),(245,134704872505458),(246,8670789457197181001843),(247,120410617757855),(248,819748601005752435),(249,132506252320925),(250,132506923581613),(251,120409141166239),(252,1013430877135847583),(253,8338914725095779025010),(254,123709756555421),(255,1099007516392710258),(256,12147966066),(257,12148097138),(258,14698299549),(259,2039989),(260,12148097178),(261,120408470012063),(262,8187928623),(264,56823313798890575488008206),(265,128653062004760),(267,8523359626942741372974),(268,1058470171877007406),(269,9150620988540462194734),(271,581901338856913013533131554862),(274,495421800352833550),(275,30239925518358),(277,120407194738827),(280,1053968765031506022),(285,30790016974870),(288,1053968764896993351),(294,4169428079254035374094),(301,9150593953747551846433),(304,9150666047623862616096),(308,8389550190),(312,819754100241612915),(314,136904298537113),(323,131949650665584),(325,1013416579323601041),(330,69521277962247903201845262),(331,614087780985137541250898649135),(333,98967590625448),(337,68727194902575),(338,1040418383730794526),(340,136347697217651),(341,8486484158688973414439),(344,67077591719967),(347,995394484165582994),(351,63173790476715710720688274),(352,436899746691678225),(364,1117019165787865203),(379,1008893185667891247),(386,128655075270710),(388,1625854446699905096),(390,252231818252902422),(391,495421800352833553),(392,7718420571),(394,544983387358937113),(395,15704932462),(402,67078330368097),(404,14429347950),(407,508960090381090833),(410,1117025214175879373),(411,15436038191),(412,1013431426891710658),(414,436896997912944662),(420,62125561397262),(424,1499250),(432,15235440754),(434,58639506901844915670564998),(436,563016481257562203),(437,1013431425616593053),(445,1053962723422060682),(460,495439944778072078),(461,15704473647),(467,12617941163),(478,103365569912985),(482,8302030238648714027038),(497,14161436786),(498,62129789829200),(501,101716369547399),(502,4538444041465041969177),(503,1085491219952844953),(510,72846451646454874437771458),(511,70728875616289225422979103),(517,48384350765078),(518,48384350666774),(519,391858252256043039),(521,1008893188151312417),(535,12617932971),(546,1085491220019953817),(547,1013430325701976209),(550,1013424279059447961),(561,15436898419),(566,1121483179171127326),(570,108807788399861599707005000),(572,544999332425162777),(575,7651319855),(582,1974318),(589,9150287701273154871328),(594,132501688492110),(610,123159933050976),(611,121510196109427),(622,7969934802677914607764),(624,136355885326525),(628,56628540203050),(629,3837386685927263756335),(638,5313220800061794500655),(639,136355146326136),(647,15705358447),(661,119857371635742),(667,8043744273329510309966),(681,124806650757288),(699,14630740083),(701,15704481907),(702,83571139043352),(713,136355885252788),(724,74961887327304886346448928),(754,563017030812000335),(791,1085496717980950733),(795,1035908187906162790),(806,1116972981198831736),(808,1053922586415644778),(809,15705358563),(810,2040035),(883,9150598488137800417432),(886,123159933321309),(897,391843957598208031),(900,6715331000391569465398),(904,98967590600828),(909,86319984476176),(913,123709689503900),(999,1008905284121591904),(1038,1008893188419747873),(1039,544983389170819097),(1044,8855495607955443761286),(1054,65289816507438526236926088),(1075,7969961829221803409543),(1078,132506252411081),(1081,132506252288153),(1083,80273610948732),(1084,1008886590141939808),(1095,819735405792378934),(1117,131956428898385),(1124,563003285104230429),(1134,68010047157495888950247560),(1136,80273610948686),(1169,118208171483271),(1189,1116979576859156510),(1210,126458467934310),(1212,15705260155),(1219,544988887064903712),(1223,119856968982552),(1229,1117015867252736089),(1266,87421510361227),(1271,128652525133840),(1286,4538335941879778246681),(1298,9150548930945954291766),(1310,4464575989931483717654),(1323,508960090113040416),(1336,98416962257043),(1339,16712024187),(1347,1053922586415644795),(1349,4058495388490882342926),(1388,563016481593065532),(1396,391843957598109727),(1404,74962256266689966742110352),(1407,12617949337),(1410,4612231017210325729309),(1419,126452159406151),(1420,1008921775722152029),(1424,1058470171877130378),(1425,12147990681),(1430,100067638911030),(1436,873796744135131270),(1446,129204025663563),(1449,986404327542382734),(1452,963870386017198219),(1455,8486511180284925698087),(1460,86871082655759),(1481,819741997224288271),(1505,87421443252359),(1509,1035927975088218151),(1525,8634062633022300250250),(1533,1008892086759727135),(1556,702645114417979425),(1571,43433863725087),(1608,15435948079),(1618,16107036719),(1626,977344347165614102),(1633,131956026073200),(1636,1080962878159519856),(1640,36573806509518714615291935),(1648,128653464657950),(1651,119856432111632),(1660,981883686357368922),(1661,6641584554842230366239),(1668,1116978477548707933),(1670,963853891463290969),(1687,3800425643785433899033),(1698,117655999504470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576342 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3b409c85e511c1 0x8400040a1821e 0x59c53881f08003 0x3a4055c04f043e) (w 0x29dc07f80438086 0x232021c0430002 0x11c06e408d884e 0x72c07f80430002)) (q (w 0x532021c0430002 0x166c0214047808e 0x2fac0cc40018002 0x4740414043809e) (w 0x82404881690022 0x4cc021809903e2 0x7c2021c46305b2 0x10e021800500da))) (q (q (w 0x2660dd836102ad 0x82404c81450071 0x42c0964039809e 0x17e104805e8133) (w 0x32e670824107fd 0x18c08c83c90392 0x42e02180390a1e 0x42c234805300bd)) (q (w 0x2640a18127033a 0x17e02180390ca6 0xdec1e480cb01fd 0x46401c805f0006) (w 0x2bfa021c04300c6 0x10c023405f816a 0x10c02781488133 0x32c0b181268197)))) (q (q (q (w 0x61c02180a90132 0x10e0658209024e 0x157416c83fd0971 0x5bc22e81890ab6) (w 0x40c23180010a4a 0x6023804300da 0xc5a023c48d00c2 0x10c023850f020e)) (q (w 0x640c081c88087 0x11c28780010406 0x123403340018086 0x86c000c00101ba) (w 0x3a401c80fe8087 0xe407d80010086 0xe600080e90086 0xe4021809d0001))) (q (q (w 0x143c01c80948087 0x59c03240398086 0x5cc0ba80811672 0x2021c00102aa) (w 0x3a410c40478156 0xe40008655008e 0x3a40e580fe808f 0x401c80470086)) (q (w 0x37c31b40018042 0x13c07e403981c2 0x42021c001015a 0x7c41048165042a) (w 0x14041811d0086 0x10c048813303e2 0x123400080ad01fa 0x14083806a800b))))) (q (q (q (q (w 0x722002c48d009e 0x154a021c6e5054a 0x7141898019016a 0x1408a80190312) (w 0x4056848d01fa 0x2b2002c0010b4a 0x402580198056 0x8540f1402b800a)) (q (w 0x1401581ab042e 0xae00080ad0002 0x401581af0031 0x600085a5000a) (w 0xa1c3fc81b90cf9 0xcdc0178d450b86 0x661238010800b 0x2ec14d82470009))) (q (q (w 0x4086801f0002 0x1423181a8800b 0x16000810d003e 0x200fc2ef1609) (w 0x1dc3d3402b866e 0x7d42e1814a808f 0x14015857b08c6 0x2a2c0f28208800b)) (q (w 0x402385ed0002 0x170c3fc81bf0b86 0x1b9400080050056 0x170c3a7802b0b86) (w 0x6dc18940058056 0x15ac1134047816a 0x2c5c0df80d3081e 0x35143fc86e50e9e)))) (q (q (q (w 0x401585c3005e 0x46528328805f 0xbdc05c8a568097 0x7945a6404f8f4e) (w 0xebc187839907ca 0x107c00d86a080c3 0x18433e8111088e 0xa1c15487a7009e)) (q (w 0x12c08c81c90b86 0xbc2cb8001194a 0x10c0008ca5018e 0x12e0178001194a) (w 0xc2200dc4290035 0xf342b284750742 0x1f6c205833d130e 0x6c2be83ef0172))) (q (q (w 0x15dc15487ed0f4e 0x46406981c90b86 0x165c2a784e30b46 0x1e5a027c02f0096) (w 0x14dc35783ef02da 0x46400d868d094a 0x15343d387a50b46 0x12c2cb8001009e)) (q (w 0x10c017401b805e 0x400d86d10a9a 0x111443983c48037 0x1b44152820c8087) (w 0x170c0c7404b8dca 0x6c00080770f4e 0x400d8b690496 0x6e01780010096)))))) (q (q (q (q (q (w 0xbe2bd839b0001 0x404000401b8036 0x1ce4151874e8097 0x6e010801b0002) (w 0xac2027c5c30dc9 0x1c6c03c40618b86 0x1f6c0c1817f030a 0x1962e185970036)) (q (w 0x111c0fe80d90cf9 0x170c03281b10d42 0x1962cb801b0062 0x19e35084470cf9) (w 0x465280650391 0x1960008ca5018e 0x4ba035c09f1039 0x33ec3e7406d859e))) (q (q (w 0x1ac0e184130486 0x92c40e406b840e 0x24c089842e8103 0x92c0e64083840a) (w 0x6c041808107de 0xd612580348103 0x924048c05f028d 0x21b2049c245039a)) (q (w 0xa24034836b196a 0xc4c12482d102b6 0x24c089808f03e6 0x9142cb80350496) (w 0x9c01880d30102 0x2fea032c0650036 0x9d4036406984d2 0x1b6000811b039a)))) (q (q (q (w 0x5ec0be806100cd 0x394034806d00f2 0x140008c910062 0x3244063801b00ca) (w 0x45a002c0650002 0x1401a80c7002a 0x6c00080651922 0xd665280c6800b)) (q (w 0x1aa002c0210009 0x90c67c4061848e 0x1a44336805f048e 0xb340e7881c80cb) (w 0x1f2a030c06b00c2 0x13a033c7bd064a 0x12e002804b000a 0x13e10380c51039))) (q (q (w 0x13c23681c30825 0x1b942e18054809f 0x1a605a831280ab 0x15436f809b00ad) (w 0x15637286d7009e 0x1b942e1800b0201 0x400d800500aa 0x1402180548017)) (q (w 0x10e02580010036 0x252c02184790d01 0x84018800b0dc6 0x1600d8027000a) (w 0x212005c19b03e1 0x6e0ba8173004a 0xd92021c597066d 0x3e2025c001010a))))) (q (q (q (q (w 0x5740f88271035e 0x1d3c68681e080ab 0x170c2be87db162e 0x7b400540578232) (w 0x266c077400b800a 0x6d4005406b8232 0x1440f8406d800a 0x1b6010806c80f3)) (q (w 0x6b400cc0b50031 0x1f6a049c13f0103 0x2b64130409589fa 0x2c640f7836d012a) (w 0x2140928b5305de 0x7b465280930096 0x1b44cd806b03ae 0x14010800b026e))) (q (q (w 0x42025c5970002 0x12c09f80470492 0x652023c0210016 0x75c02b808101c6) (w 0x32440108119000a 0xb342e0404b8002 0x125c1fd84010a0a 0x2c405a81e70022)) (q (w 0x4fc3178173037a 0x12c16c80c703ae 0x1b402384631922 0x4005813f026e) (w 0xbe0178021000a 0x6c023c07b02e9 0x14000802f0006 0x28459080168007)))) (q (q (q (w 0x69c0d2819f0e22 0x3b401d819b0346 0xc0748577021e 0x168c19b4017800a) (w 0xc07485770002 0xfac034402f800a 0xd41248245000e 0x1ef40468690806b)) (q (w 0x1ac2cb8c910622 0xbc08c80350077 0x400180e9002e 0x6a001c021000a) (w 0x4fc00581ad0032 0x94010800103da 0x5e002817302ea 0x17200cc07900a9))) (q (q (w 0x5e0018001002e 0xc4200dc0210075 0x4e4470802f8a9a 0x19b201ac10f01da) (w 0x1fc18886b30316 0x1e5c01787bc8077 0x6c01a8bc30076 0x540748109004e)) (q (w 0xc00280170002 0x5e00580188007 0x5d401280930015 0x65c010800502e6) (w 0x84000800b036a 0x140b98175004a 0x407380188017 0x140b981750042))))))) (q (q (q (q (q (q (w 0x2bc0ae40198016 0x2c00c80f116b2 0x5d401280210002 0x5a005c00502e6) (w 0x5d4012800b026e 0x14000802102e6 0x15dc02180008017 0x5e002800b01d2)) (q (w 0x660cf819b1641 0x3a4087801b81da 0x21da017c0050016 0x43c07686510142) (w 0x33241778192806b 0x21dc0e881e30496 0x4e40cd81a3034e 0x2c087810901da))) (q (q (w 0x1412180170042 0x248c07b86e68077 0x1c8c2bb80010076 0x2c08480e90006) (w 0x6a01dc017000a 0x118c01f401b81d2 0x64457c81350b46 0xfec433403f81d2)) (q (w 0x3ac2638335092a 0x42407485a303ba 0x10e00180050016 0x31c2a680450e71) (w 0xbc01f80430232 0x1c8c01080010076 0x2c08480e90006 0x41cd8017000a)))) (q (q (q (w 0x1400580e90aee 0x74400f81e2805f 0x4e40e9819b10ee 0x14005810f01da) (w 0x5c017805f0042 0x4a405d81e2802f 0x10ec064810507d6 0x36c0bb801d11ba)) (q (w 0x2c0878109002e 0xbc02f80050042 0xe9c03e40178006 0x32408283eb0252) (w 0x5dc00e88dd0876 0x17c00b803501b6 0x43c0848003005e 0x1400580e90aee))) (q (q (w 0x18a002c0dd0007 0xc056400b8006 0x1f6405b87d0802f 0x7e000801d8d26) (w 0xa627f80290425 0x5ca017c0ad0055 0x1f2a01dc04701e2 0x25d42e38795012e)) (q (w 0x54a01fc0270362 0x82c0fb8175041e 0x2dc052404381d2 0xc52022c975131e) (w 0x12e052898f0556 0x3a402181310059 0x10e00183510002 0xaac05282b90619))))) (q (q (q (q (w 0x15600080cd0056 0x15e5e583150f49 0xfb440f80b30475 0x1fe43fb84290572) (w 0x15c00180010256 0x4640008055089e 0x2c067802b000a 0x13aa02ac0170042)) (q (w 0xd04574840d0b62 0x1a3434f8697037e 0x33c08c800100aa 0x1400b80210016) (w 0x1b6c05b86e280ab 0x5c00080550d02 0x14010800b0232 0x1d145128d2e80ab))) (q (q (w 0x15436487390d0e 0x5c0058119000a 0x8c43fc40558042 0x11c160867280af) (w 0x1ae43fc863708f6 0x2dc68440478f3a 0x7fc0238a0d0002 0x75c0ef837703d6)) (q (w 0x8408c80170006 0x3a4002800b1336 0x5b433f404780aa 0x75c02386a10d3e) (w 0x1400580210232 0x46400b801f00aa 0x114002800b0042 0x400b800b0232)))) (q (q (q (w 0x46200fc0050042 0x7c03180210052 0xea00fc003000a 0x7a40cb84e103fe) (w 0x8400080e903f2 0x46402580298006 0x405680050016 0x3c201dc0030042)) (q (w 0x5cc0ba802500c6 0xec4bc81d901d2 0xc02a8021003e 0x2d64012815e803f) (w 0xc000817302ea 0x5c01540258042 0x2cb200fc01f008b 0x1643a740478042))) (q (q (w 0x1a1c39f800b0232 0x1540eb801f0d52 0x1c24037404b8042 0x41038047032e) (w 0x1d3c00b874500aa 0x7c01087390016 0x166010805a808f 0x16407480290049)) (q (w 0x12c02a8739008e 0x84005801f0e8a 0x184027401f802e 0xa601e81c8804b) (w 0x4c4058813b03f5 0xb6074802d02e6 0xc4024803f01ad 0x414b80150dda)))))) (q (q (q (q (q (w 0x15401681d7004e 0x5c0018021003e 0x7200ac24b000a 0x400280151852) (w 0x1540eb8031004e 0x5600b8021003e 0xc400a803b0089 0x5602a8021003e)) (q (w 0x5402a8043003d 0x7e4bc8044803b 0x30a00ac015003a 0x13140528975147a) (w 0x2c08c80d30056 0x1d241268738803b 0x57a015c7450cc6 0x45e1803513ca))) (q (q (w 0x57a016c0150006 0xc00080e90456 0x1e92018c0151786 0xd63fb88050382) (w 0xb6016803112f1 0xc06f82010019 0x1e12380068063 0x91c00880311051)) (q (w 0xc09f8201000e 0x2e4c274879c8023 0x80c0f2822500ee 0x46488003000e) (w 0x334432640078042 0xe444781c710f2 0x8408c8243000e 0x2c00880df01c2)))) (q (q (q (w 0x29a003c017000a 0x1b6c37186df02a2 0x5c0008c910d92 0x46400280070042) (w 0x1e12580210016 0x32440e48021017d 0x1403181190002 0x840038003002e)) (q (w 0x32444648040800f 0x1b6c0e086de8023 0x311a01cc65d0da2 0x126c36b879716be) (w 0x2c08c8001000e 0x20c0108005002e 0x1e0038083103a 0x91c1038243028d))) (q (q (w 0x24201dc0150386 0xf600a82470486 0x3244039801d0045 0x5c003803b0002) (w 0x30c0c6401d8042 0x76125801c8077 0xdc0ca80110045 0x70c012800b0232)) (q (w 0x32940038021002a 0x330a008c8bb0002 0x7242628ce7065e 0x960008ca50dda) (w 0x8400082ab0691 0x34c10885a8806f 0x94089800b0232 0x2da400380730046))))) (q (q (q (q (w 0x4445d8001194a 0x8e0108017003a 0xec1b4829500cd 0x9c026825b032a) (w 0x22ec00b80110046 0x745b48007194a 0x154c59040118002 0x2c8c1de80c1027a)) (q (w 0x8e00a8113048a 0x126c262820d0f2d 0x46400080dd003a 0x8c010800300c6) (w 0x8c40e80070022 0x7c003801d0022 0x3541054007800e 0x36c09b80030336))) (q (q (w 0x4600a80e902e6 0x14c10583e303dd 0x3a40ba801100a2 0x131200ec0070006) (w 0x46400281c9017a 0x465280210016 0x1c0eb801d0dda 0x6c4f28018803f)) (q (w 0x5409b8bc3005a 0x339c03a82948033 0xd433d401b8002 0x1401d801b064a) (w 0x6445d8017032a 0x329400f8027003a 0x4200cc0070002 0x92c00c401d8062)))) (q (q (q (w 0x72424d84c4803f 0x464000847f03ae 0x2c00280030042 0x924122801d003e) (w 0x52002c0070032 0x4843e7400b80be 0x91400f80050016 0x1c0eb80190492)) (q (w 0x15c0d98304800b 0x8400089ef19c2 0x4a405d811e800f 0x3cc38183eb049e) (w 0x7fc41e82bf055e 0x11340ed859306c6 0x48c24184810672 0xfbc06e808300be))) (q (q (w 0xc03180210232 0x2e0028015088e 0x18c08c83ef0055 0x540018005088e) (w 0x2c01c40198042 0x5c0038b690032 0x18c08c83ef0002 0x540018005088e)) (q (w 0x401985ed0042 0xa2c01e40078006 0x2e0038005002a 0x1c405680371985) (w 0xc005852b19ce 0x51a005c001000e 0x17c0478249048a 0x1e0038015000a)))))))) (q (q (q (w 0x400380290016 0x76c26e40018006 0xadc0948087089a 0x7a400884830672) (w 0x4dc0eb805f03f2 0x1e00a80050002 0x90c03285c70e21 0x17c07a808b048e)) (q (w 0x6a005c007002a 0x8408c80ad075e 0x18c0038cc319ce 0x1c06180030016) (w 0xcd400680d08023 0x442228249048a 0x25e4056800b0112 0x400a800500be))) (q (q (w 0xc01780070006 0x2001c0090003 0x4c0004005801e 0x260518000800f) (w 0x140038003150e 0x243c085450392 0x10ede 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h80 h88 h95 h96 h103 h123 h125 h126 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2576342 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4161 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1072,(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨Z343,(R u82 Z1316 82),Z2356,Z3919⟩,⟨Z599,(R u96 Z1540 96),Z2678,Z4000⟩,⟨Z782,(R u98 Z1932 98),(R Z2963 u125 125),Z4094⟩⟩,⟨⟨(R u65 Z117 65),Z1142,Z2224,Z3560⟩,⟨Z406,(R (R Z1367 u59 59) u155 155),(R u63 Z2394 63),(R Z3939 u126 126)⟩,⟨Z634,(R u98 (R u65 Z1694 65) 98),(R (R Z2750 u119 119) u125 125),Z4025⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,(R u127 (R u123 Z3057 123) 127),(R Z4110 u103 103)⟩⟩,⟨⟨(R Z193 u66 66),(R u88 Z1218 88),Z2267,Z3765⟩,⟨Z491,(R u96 Z1426 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3959⟩,⟨Z663,Z1763,(R u63 Z2815 63),Z4042⟩,⟨Z936,(R Z2059 u103 103),(R Z3123 u128 128),Z4126⟩⟩,⟨⟨Z281,Z1264,(R (R Z2323 u111 111) u125 125),Z3900⟩,⟨Z546,Z1481,(R u98 (R u82 Z2587 82) 98),Z3978⟩,⟨(R Z718 u80 80),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z4059⟩,⟨(R u82 Z1011 82),Z2103,(R Z3200 u190 190),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4165,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1083 18),(R (R Z2191 u59 59) u171 171),Z3319⟩,⟨(R Z351 u103 103),(R u82 Z1328 82),Z2364,Z3924⟩,⟨(R Z614 u80 80),(R u63 Z1569 63),Z2697,Z4008⟩,⟨Z790,(R u98 Z1943 98),Z2978,Z4098⟩⟩,⟨⟨(R u65 Z127 65),(R Z1155 u151 151),Z2233,Z3613⟩,⟨(R u65 Z437 65),(R u123 Z1377 123),(R u63 Z2401 63),Z3944⟩,⟨Z647,(R u98 Z1731 98),Z2755,Z4029⟩,⟨(R u82 Z906 82),Z2018,(R u123 Z3068 123),Z4114⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R u88 Z1226 88) 96),Z2272,Z3799⟩,⟨(R Z510 u66 66),Z1436,Z2511,Z3964⟩,⟨Z669,Z1781,(R u63 Z2823 63),Z4046⟩,⟨Z960,Z2064,(R u63 Z3128 63),Z4130⟩⟩,⟨⟨(R Z296 u66 66),Z1274,(R (R Z2328 u111 111) u125 125),(R Z3906 u103 103)⟩,⟨Z555,(R (R Z1496 u95 95) u125 125),(R (R Z2616 u59 59) u179 179),Z3982⟩,⟨(R Z723 u80 80),(R u98 Z1841 98),Z2922,Z4063⟩,⟨Z1027,Z2115,(R u63 Z3235 63),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1108 82),(R u123 Z2199 123),Z3420⟩,⟨Z383,Z1337,(R Z2378 u126 126),Z3930⟩,⟨Z618,(R u96 (R u88 Z1643 88) 96),(R Z2721 u181 181),(R Z4016 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1961,(R Z3016 u126 126),(R Z4102 u126 126)⟩⟩,⟨⟨Z139,(R (R Z1181 u95 95) u119 119),Z2254,Z3637⟩,⟨(R u65 Z447 65),Z1397,(R Z2458 u176 176),Z3950⟩,⟨Z652,(R u98 Z1737 98),Z2776,(R Z4033 u126 126)⟩,⟨(R u82 Z912 82),Z2025,Z3091,Z4118⟩⟩,⟨⟨(R u65 Z232 65),Z1236,(R Z2297 u173 173),Z3854⟩,⟨Z522,Z1444,Z2539,(R Z3969 u103 103)⟩,⟨(R Z695 u142 142),(R u34 Z1801 34),(R Z2880 u184 184),Z4051⟩,⟨Z970,Z2076,(R u63 Z3138 63),Z4135⟩⟩,⟨⟨Z308,Z1285,Z2339,Z3911⟩,⟨Z562,Z1507,(R u123 Z2640 123),Z3986⟩,⟨(R (R Z772 u80 80) u111 111),Z1866,(R (R Z2935 u59 59) u185 185),Z4081⟩,⟨Z1051,(R u34 Z2134 34),(R u63 Z3240 63),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u88 (R u82 Z1115 82) 88),Z2211,Z3495⟩,⟨(R u88 Z391 88),Z1349,(R u63 Z2385 63),Z3935⟩,⟨Z624,(R u34 (R u1 Z1668 1) 34),Z2733,Z4021⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u167 167),(R u127 (R u123 Z3050 123) 127),(R Z4106 u103 103)⟩⟩,⟨⟨Z184,(R u88 Z1214 88),Z2261,Z3703⟩,⟨Z460,Z1404,(R (R Z2482 u111 111) u128 128),Z3955⟩,⟨Z657,(R u98 (R Z1745 u66 66) 98),(R Z2805 u126 126),(R Z4038 u103 103)⟩,⟨Z922,Z2052,(R (R Z3096 u59 59) u188 188),Z4122⟩⟩,⟨⟨(R u65 Z239 65),Z1251,Z2307,Z3895⟩,⟨Z542,(R Z1470 u157 157),(R u34 (R u18 Z2561 18) 34),Z3974⟩,⟨Z704,(R u98 Z1826 98),Z2897,Z4055⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2089,Z3195,Z4139⟩⟩,⟨⟨Z328,(R u18 Z1297 18),Z2344,Z3915⟩,⟨(R Z590 u140 140),(R u96 Z1527 96),Z2655,Z3995⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1900 u103 103),(R u123 Z2942 123),Z4090⟩,⟨Z1064,(R u98 Z2152 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z4157 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4162,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1074,(R u98 Z2161 98),(R u63 Z3270 63)⟩,⟨(R Z348 u103 103),(R u82 Z1319 82),Z2357,Z3921⟩,⟨Z607,(R Z1551 u126 126),Z2679,Z4004⟩,⟨Z784,(R u98 Z1936 98),Z2965,Z4095⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1151 u24 24) u151 151),Z2228,Z3582⟩,⟨(R u1 Z411 1),Z1370,(R u63 Z2396 63),Z3940⟩,⟨Z637,(R u98 (R u65 Z1695 65) 98),(R Z2751 u125 125),Z4026⟩,⟨(R u82 Z901 82),Z2014,(R u127 (R u123 Z3061 123) 127),(R Z4111 u103 103)⟩⟩,⟨⟨Z194,(R u96 (R u88 Z1222 88) 96),Z2268,Z3773⟩,⟨Z497,(R u96 Z1427 96),(R (R Z2487 u80 80) u128 128),(R Z3960 u126 126)⟩,⟨Z664,Z1764,(R u63 Z2817 63),Z4043⟩,⟨Z937,(R Z2060 u103 103),(R u63 Z3125 63),Z4127⟩⟩,⟨⟨Z287,Z1267,(R Z2324 u111 111),Z3901⟩,⟨Z547,Z1490,Z2594,Z3979⟩,⟨(R Z719 u80 80),(R u98 Z1838 98),Z2912,Z4060⟩,⟨(R u82 Z1012 82),Z2109,(R Z3201 u190 190),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4166 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),(R (R Z2193 u59 59) u171 171),Z3325⟩,⟨Z353,(R u82 Z1329 82),Z2368,Z3927⟩,⟨Z615,(R u63 Z1571 63),Z2699,Z4010⟩,⟨Z792,(R u98 Z1944 98),Z2990,Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R u88 Z1156 88),Z2242,Z3632⟩,⟨(R u65 Z440 65),(R u123 Z1387 123),(R u63 Z2402 63),Z3945⟩,⟨Z648,(R u98 Z1732 98),Z2767,Z4030⟩,⟨(R u82 Z907 82),Z2019,Z3071,Z4115⟩⟩,⟨⟨(R u65 Z226 65),(R u96 (R u88 Z1228 88) 96),Z2273,Z3813⟩,⟨Z512,(R u96 Z1437 96),Z2525,Z3965⟩,⟨Z670,(R Z1795 u103 103),(R u63 Z2824 63),Z4047⟩,⟨Z962,Z2065,(R u63 Z3135 63),Z4131⟩⟩,⟨⟨(R Z298 u66 66),Z1280,Z2329,Z3907⟩,⟨Z556,(R (R Z1497 u95 95) u125 125),(R (R Z2619 u59 59) u179 179),Z3983⟩,⟨Z724,Z1850,Z2931,(R Z4064 u126 126)⟩,⟨Z1037,Z2117,(R u63 Z3236 63),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1109 82),Z2200,Z3475⟩,⟨(R u88 Z385 88),Z1341,(R Z2379 u126 126),Z3931⟩,⟨Z619,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2722 u181 181),Z4017⟩,⟨(R u18 (R u1 Z836 1) 18),Z1964,(R Z3017 u126 126),(R Z4103 u103 103)⟩⟩,⟨⟨Z159,(R u96 (R u88 Z1210 88) 96),Z2255,Z3639⟩,⟨(R u65 Z449 65),Z1398,(R Z2459 u176 176),Z3951⟩,⟨Z653,(R u98 Z1739 98),Z2782,Z4034⟩,⟨(R u82 Z914 82),Z2026,(R (R Z3092 u59 59) u188 188),Z4119⟩⟩,⟨⟨(R u65 Z233 65),Z1239,(R Z2299 u173 173),Z3865⟩,⟨Z531,Z1447,(R u34 (R u18 Z2551 18) 34),Z3970⟩,⟨(R Z697 u142 142),(R u34 Z1802 34),(R (R Z2881 u24 24) u184 184),Z4052⟩,⟨(R u18 Z972 18),Z2077,(R u63 Z3139 63),Z4136⟩⟩,⟨⟨Z309,Z1286,Z2341,Z3912⟩,⟨Z564,Z1509,(R Z2643 u119 119),Z3992⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1867,(R (R Z2938 u59 59) u185 185),Z4082⟩,⟨Z1053,(R u34 Z2135 34),(R u63 Z3244 63),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1119 82),(R u123 Z2212 123),Z3496⟩,⟨Z392,(R (R Z1363 u59 59) u155 155),(R u63 Z2388 63),Z3936⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),Z2745,(R Z4022 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u167 167),(R u127 (R u123 Z3051 123) 127),(R Z4107 u103 103)⟩⟩,⟨⟨Z185,(R u88 Z1215 88),Z2262,Z3704⟩,⟨Z471,(R Z1420 u32 32),(R (R Z2483 u80 80) u111 111),Z3956⟩,⟨Z658,Z1746,(R u63 Z2808 63),Z4039⟩,⟨Z924,Z2054,(R u123 Z3101 123),(R Z4123 u126 126)⟩⟩,⟨⟨Z244,Z1254,Z2309,Z3896⟩,⟨Z543,(R Z1471 u157 157),(R u98 (R u82 Z2577 82) 98),Z3975⟩,⟨Z707,(R u98 Z1827 98),(R u88 Z2898 88),Z4056⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2091,Z3196,(R Z4140 u126 126)⟩⟩,⟨⟨Z331,(R u18 Z1299 18),Z2345,Z3916⟩,⟨Z593,(R u96 Z1528 96),Z2664,Z3996⟩,⟨Z778,(R Z1901 u103 103),(R u123 Z2952 123),Z4091⟩,⟨Z1065,(R u98 Z2154 98),(R u63 Z3265 63),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1075,Z2170,(R u63 Z3272 63)⟩,⟨(R Z349 u103 103),(R u82 Z1322 82),Z2359,Z3922⟩,⟨(R Z612 u80 80),(R u63 Z1566 63),Z2691,Z4006⟩,⟨Z786,(R u98 Z1937 98),Z2966,Z4096⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1153 u24 24) u151 151),Z2229,Z3585⟩,⟨(R u1 Z426 1),(R u123 Z1371 123),(R u63 Z2398 63),Z3942⟩,⟨Z645,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z4027⟩,⟨(R u82 Z902 82),Z2016,(R u127 (R u123 Z3062 123) 127),(R Z4112 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u88 Z1223 88) 96),Z2269,Z3774⟩,⟨Z498,(R u96 Z1432 96),Z2488,Z3962⟩,⟨Z665,Z1766,(R u63 Z2820 63),Z4044⟩,⟨Z940,(R Z2061 u103 103),(R u63 Z3126 63),Z4128⟩⟩,⟨⟨Z288,Z1268,(R (R Z2325 u111 111) u125 125),Z3902⟩,⟨Z550,(R Z1494 u95 95),Z2604,(R Z3980 u126 126)⟩,⟨(R Z720 u80 80),(R u98 Z1839 98),Z2918,Z4061⟩,⟨Z1023,Z2112,(R u63 Z3232 63),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4167 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 (R u82 Z1103 82) 88),(R (R Z2195 u59 59) u171 171),Z3327⟩,⟨(R (R Z378 u24 24) u136 136),(R u82 Z1331 82),Z2370,(R Z3928 u103 103)⟩,⟨(R Z616 u80 80),(R u63 Z1572 63),Z2700,Z4012⟩,⟨Z795,(R u98 Z1948 98),Z3001,Z4100⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1158 88),Z2250,Z3633⟩,⟨(R u65 Z443 65),(R Z1388 u95 95),Z2435,Z3948⟩,⟨Z650,(R u98 Z1735 98),Z2768,Z4031⟩,⟨(R u82 Z909 82),Z2020,Z3086,Z4116⟩⟩,⟨⟨(R u65 Z227 65),(R u88 Z1231 88),Z2274,Z3823⟩,⟨Z518,(R u96 Z1438 96),Z2537,Z3967⟩,⟨Z671,Z1799,(R u63 Z2826 63),Z4048⟩,⟨Z966,Z2067,(R u63 Z3136 63),(R Z4132 u126 126)⟩⟩,⟨⟨Z300,Z1282,Z2332,Z3908⟩,⟨Z557,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u59 59) u179 179),Z3984⟩,⟨Z761,Z1852,(R (R Z2933 u59 59) u185 185),(R Z4079 u103 103)⟩,⟨Z1038,(R u34 Z2122 34),(R u63 Z3238 63),(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u88 (R u82 Z1113 82) 88),(R u123 Z2204 123),Z3488⟩,⟨Z386,Z1343,(R Z2380 u126 126),Z3933⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R Z2724 u181 181),Z4018⟩,⟨(R u18 (R u1 Z838 1) 18),Z1970,(R u127 (R u123 Z3045 123) 127),(R Z4104 u103 103)⟩⟩,⟨⟨Z175,(R u88 Z1212 88),Z2256,Z3641⟩,⟨(R u65 Z450 65),Z1402,(R Z2460 u176 176),Z3952⟩,⟨Z654,(R u98 Z1740 98),Z2783,Z4036⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,(R (R Z3093 u59 59) u188 188),Z4120⟩⟩,⟨⟨(R u65 Z237 65),Z1247,(R Z2300 u173 173),Z3866⟩,⟨Z539,Z1453,(R u34 (R u18 Z2557 18) 34),Z3971⟩,⟨Z702,(R u34 Z1811 34),(R (R Z2883 u24 24) u184 184),(R Z4053 u103 103)⟩,⟨(R u18 Z985 18),Z2080,(R u63 Z3140 63),Z4137⟩⟩,⟨⟨Z310,Z1287,Z2342,Z3913⟩,⟨Z565,Z1510,Z2647,(R Z3993 u103 103)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1886,(R u123 Z2940 123),Z4084⟩,⟨Z1058,(R u98 Z2145 98),(R u63 Z3245 63),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1120 82),(R Z2218 u111 111),Z3500⟩,⟨(R u88 Z398 88),(R (R Z1364 u59 59) u155 155),(R u63 Z2390 63),Z3937⟩,⟨Z630,(R u98 (R u65 Z1689 65) 98),(R (R Z2747 u119 119) u125 125),Z4023⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u167 167),(R u127 (R u123 Z3055 123) 127),(R Z4108 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 (R u88 Z1216 88) 96),Z2265,Z3745⟩,⟨(R Z483 u2 2),(R u96 Z1421 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3957⟩,⟨Z659,Z1751,(R u63 Z2811 63),Z4040⟩,⟨Z934,Z2055,(R u123 Z3105 123),Z4124⟩⟩,⟨⟨Z249,Z1260,Z2311,Z3897⟩,⟨Z544,(R Z1473 u157 157),(R u98 (R u82 Z2583 82) 98),Z3976⟩,⟨Z715,(R u98 Z1829 98),(R u88 Z2901 88),Z4057⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2096,(R Z3198 u190 190),Z4142⟩⟩,⟨⟨Z334,(R u18 Z1302 18),Z2348,(R Z3917 u126 126)⟩,⟨Z594,(R u96 Z1529 96),Z2665,Z3997⟩,⟨Z779,(R u34 Z1916 34),(R u123 Z2953 123),Z4092⟩,⟨Z1069,(R u98 Z2157 98),(R u63 Z3266 63),Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4164 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),Z2183,Z3317⟩,⟨(R Z350 u103 103),(R u82 Z1325 82),Z2362,Z3923⟩,⟨(R Z613 u80 80),(R u63 Z1568 63),Z2696,Z4007⟩,⟨Z788,(R u98 Z1942 98),Z2977,Z4097⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1154 u24 24) u151 151),Z2230,Z3587⟩,⟨(R u65 Z434 65),(R u123 Z1376 123),(R u63 Z2399 63),Z3943⟩,⟨Z646,(R u98 Z1730 98),Z2753,Z4028⟩,⟨(R u82 Z903 82),Z2017,(R u127 (R u123 Z3063 123) 127),(R (R Z4113 u103 103) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u88 Z1225 88) 96),Z2270,Z3794⟩,⟨(R Z509 u66 66),(R u96 Z1433 96),Z2499,Z3963⟩,⟨Z666,Z1769,(R u63 Z2821 63),Z4045⟩,⟨Z951,(R Z2062 u103 103),(R u63 Z3127 63),Z4129⟩⟩,⟨⟨Z293,Z1273,(R (R Z2326 u111 111) u125 125),Z3905⟩,⟨Z551,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u59 59) u179 179),Z3981⟩,⟨(R Z721 u80 80),(R u98 Z1840 98),Z2919,Z4062⟩,⟨Z1025,Z2114,(R u63 Z3234 63),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1107 82),(R (R Z2196 u59 59) u171 171),Z3328⟩,⟨(R u88 Z382 88),(R u82 Z1332 82),(R Z2376 u126 126),Z3929⟩,⟨(R Z617 u80 80),(R u63 Z1573 63),Z2706,Z4014⟩,⟨(R Z802 u32 32),(R u98 Z1949 98),(R Z3012 u126 126),(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1161 88),Z2253,Z3635⟩,⟨(R u65 Z446 65),Z1394,(R Z2456 u176 176),(R Z3949 u103 103)⟩,⟨Z651,(R u98 Z1736 98),Z2773,Z4032⟩,⟨(R u82 Z910 82),Z2021,Z3087,Z4117⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2276,Z3848⟩,⟨Z519,(R u96 Z1439 96),Z2538,Z3968⟩,⟨(R Z694 u142 142),(R u34 Z1800 34),Z2859,(R Z4049 u126 126)⟩,⟨Z967,Z2070,(R u63 Z3137 63),Z4134⟩⟩,⟨⟨Z307,Z1283,Z2333,Z3909⟩,⟨Z559,Z1500,(R u123 Z2635 123),Z3985⟩,⟨(R (R Z771 u80 80) u95 95),Z1854,(R (R Z2934 u59 59) u185 185),(R Z4080 u103 103)⟩,⟨Z1039,(R u34 Z2125 34),(R u63 Z3239 63),(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨Z88,(R u88 (R u82 Z1114 82) 88),(R u123 Z2206 123),Z3489⟩,⟨(R u88 Z389 88),Z1347,(R Z2381 u126 126),Z3934⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2732,Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u167 167),(R u127 (R u123 Z3049 123) 127),(R Z4105 u103 103)⟩⟩,⟨⟨Z176,(R u96 (R u88 Z1213 88) 96),Z2258,Z3642⟩,⟨(R u65 Z452 65),Z1403,Z2472,Z3954⟩,⟨Z656,(R u98 Z1742 98),(R Z2804 u126 126),Z4037⟩,⟨Z917,Z2051,(R (R Z3094 u59 59) u188 188),Z4121⟩⟩,⟨⟨(R u65 Z238 65),Z1248,(R Z2302 u173 173),Z3868⟩,⟨Z541,(R Z1469 u157 157),(R u34 (R u18 Z2560 18) 34),Z3972⟩,⟨Z703,(R u34 Z1812 34),(R (R Z2884 u24 24) u184 184),Z4054⟩,⟨(R u88 (R u82 Z997 82) 88),Z2083,Z3149,Z4138⟩⟩,⟨⟨Z320,Z1288,Z2343,Z3914⟩,⟨(R Z588 u140 140),Z1520,Z2652,(R Z3994 u103 103)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1898,(R u123 Z2941 123),Z4086⟩,⟨Z1063,(R u98 Z2148 98),(R u63 Z3246 63),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1129,Z2223,Z3505⟩,⟨(R Z401 u80 80),(R (R Z1366 u59 59) u155 155),(R u63 Z2392 63),Z3938⟩,⟨Z632,(R u98 (R u65 Z1692 65) 98),(R (R Z2748 u119 119) u125 125),Z4024⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,(R u127 (R u123 Z3056 123) 127),(R Z4109 u103 103)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 (R u88 Z1217 88) 96),Z2266,Z3756⟩,⟨Z486,(R u96 Z1425 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3958⟩,⟨Z660,Z1752,(R u63 Z2814 63),Z4041⟩,⟨Z935,Z2057,(R u123 Z3107 123),Z4125⟩⟩,⟨⟨Z261,Z1262,Z2320,Z3899⟩,⟨Z545,Z1478,(R u98 (R u82 Z2586 82) 98),Z3977⟩,⟨Z716,(R u98 Z1836 98),(R u88 Z2904 88),Z4058⟩,⟨(R u82 Z1010 82),Z2102,(R Z3199 u190 190),Z4143⟩⟩,⟨⟨Z340,(R u18 Z1303 18),Z2354,Z3918⟩,⟨Z595,(R u96 Z1538 96),Z2670,Z3998⟩,⟨Z781,(R u34 Z1922 34),(R u123 Z2954 123),Z4093⟩,⟨Z1070,(R u98 Z2158 98),(R u63 Z3267 63),Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
