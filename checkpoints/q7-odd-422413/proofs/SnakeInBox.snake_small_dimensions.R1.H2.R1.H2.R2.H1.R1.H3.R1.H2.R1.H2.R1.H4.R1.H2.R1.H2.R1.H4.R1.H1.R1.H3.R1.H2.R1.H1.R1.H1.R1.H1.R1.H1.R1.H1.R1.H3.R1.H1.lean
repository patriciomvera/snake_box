import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (lf 90119) (lf 12416589993) (lf 14564335817) (lf 1675405039931916340)) (node (lf 3154239499) (lf 62125695688721) (lf 63228026183699) (lf 3408175)) (node (lf 963870385950048390) (lf 31339772698647) (lf 136903762026649) (lf 3342691)) (node (lf 1812127759) (lf 103366643761306) (lf 13282160193960348811304) (lf 136349643374616))) (node (node (lf 11208351879) (lf 12550774955) (lf 5436448843) (lf 16712114409)) (node (lf 7674566190327676371080) (lf 132503030849681) (lf 5973385299) (lf 3391803)) (node (lf 7969822186296669536392) (lf 35737953558581) (lf 121510733439179) (lf 3482023)) (node (lf 4362346525) (lf 106115557138589) (lf 15906463915) (lf 119858981978166))) (node (node (lf 900812294652502150) (lf 11611234445) (lf 8707854109071898132620) (lf 3187075)) (node (lf 12013723795) (lf 100617462112403) (lf 48934106587159) (lf 3211591)) (node (lf 102814874558603) (lf 106115288719513) (lf 121510666338508) (lf 3187075)) (node (lf 56628003282983) (lf 12953526433) (lf 1657386792527921200) (lf 133053792796736))) (node (node (lf 13624369291) (lf 97318524510375) (lf 7583965257) (lf 3440927)) (node (lf 47832447000599) (lf 3825639445) (lf 5973401685) (lf 3211609)) (node (lf 103914386186381) (lf 67624059232299) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 127005338427527) (lf 127008023060679) (lf 13651140117478999998514) (lf 133057014022256)))) (node (node (node (lf 1204363) (lf 15637881001) (lf 14564270217) (lf 136355885498580)) (node (lf 385039) (lf 62126769446953) (lf 133605092925651) (lf 3522863)) (node (lf 119307280507029) (lf 1396146674501730326) (lf 1794139) (lf 3506535)) (node (lf 157232310435854) (lf 35738222026805) (lf 132506789404873) (lf 117658213859356))) (node (node (lf 13356032135) (lf 11745452171) (lf 7315529805) (lf 16712016057)) (node (lf 7674638256168252833928) (lf 132503030800529) (lf 7852499029) (lf 3350935)) (node (lf 1946378251) (lf 66524816023607) (lf 120960977617050) (lf 3424627)) (node (lf 88521223381137) (lf 864795044384964764) (lf 15839346858) (lf 1490998))) (node (node (lf 5033287691) (lf 12684992653) (lf 183623811153990) (lf 3326211)) (node (lf 14161436819) (lf 102816619585683) (lf 1540279456911376406) (lf 3359055)) (node (lf 120409073868939) (lf 136901614297241) (lf 6241853473) (lf 3383707)) (node (lf 56628540137479) (lf 178126521466952) (lf 16175177905) (lf 126458199326806))) (node (node (lf 95118293049483) (lf 96768768688294) (lf 132505178546321) (lf 3178789)) (node (lf 5838659591) (lf 12685058227) (lf 66526426882121) (lf 3539291)) (node (lf 121506572181645) (lf 67623924949019) (lf 128108608643239) (lf 133050571571216)) (node (lf 1035927981128999046) (lf 117661167575174) (lf 134706483716275) (lf 1982578)))) (node (node (node (lf 4764852231) (lf 32438747504683) (lf 6107537483) (lf 66528306077785)) (node (lf 95667176464522) (lf 106114751783085) (lf 133605361377491) (lf 3359031)) (node (lf 119309428007063) (lf 101717107859607) (lf 51133398212635) (lf 3309929)) (node (lf 2214830097) (lf 35738221912093) (lf 128108608430249) (lf 136349911810076))) (node (node (lf 110510650499207) (lf 3288703019) (lf 15906480331) (lf 8255135803)) (node (lf 5570224147) (lf 1466419) (lf 14295916693) (lf 3506497)) (node (lf 3959644179) (lf 66524816023605) (lf 6241869909) (lf 3342709)) (node (lf 105563922071704) (lf 1441187618913452064) (lf 200118431744044) (lf 126456320278586))) (node (node (lf 9597722763) (lf 1433647) (lf 1712209) (lf 3514795)) (node (lf 117108525703317) (lf 837769598330101906) (lf 118211661586583) (lf 3539279)) (node (lf 981886983818403978) (lf 136902151184537) (lf 193520221159456) (lf 3506559)) (node (lf 100617059377319) (lf 14228750536) (lf 67627817787491) (lf 126458467762266))) (node (node (lf 112711552966797) (lf 96218677297294) (lf 131955422724240) (lf 3309861)) (node (lf 118207768879251) (lf 12416622741) (lf 5973286937) (lf 3375457)) (node (lf 8117288054694580748428) (lf 11585104750433446215706) (lf 127558852821158) (lf 100065759117336)) (node (lf 3825541159) (lf 5973286983) (lf 134156727894194) (lf 3825541159)))) (node (node (node (lf 10134560903) (lf 102816082665643) (lf 13758980235) (lf 1693419988130267224)) (node (lf 44533509398543) (lf 97318524493969) (lf 981902380739747986) (lf 3506487)) (node (lf 119309428007049) (lf 101167352135830) (lf 12765696388745191374922) (lf 3285391)) (node (lf 270361) (lf 106115557187757) (lf 1080992019110232232) (lf 1425454))) (node (node (lf 110511187435657) (lf 7315267629) (lf 14027432077) (lf 2040001)) (node (lf 10403094675) (lf 32439284424723) (lf 16443482325) (lf 3195205)) (node (lf 6107389979) (lf 106115288719541) (lf 6241755165) (lf 3449251)) (node (lf 1482925) (lf 12953559217) (lf 131957301805228) (lf 117660629778496))) (node (node (lf 10403045515) (lf 1360113478899417126) (lf 925777) (lf 3244315)) (node (lf 1677910035) (lf 1482805) (lf 972895731106496662) (lf 3424599)) (node (lf 88521223397525) (lf 1531963) (lf 23757471843) (lf 95667175669776)) (node (lf 127005875314855) (lf 6912925767) (lf 67627683438643) (lf 131956831289446))) (node (node (lf 1140973579) (lf 35737416622121) (lf 47834460741651) (lf 3309863)) (node (lf 118209782145171) (lf 16443154581) (lf 119311441764505) (lf 3514795)) (node (lf 8117414157133615890572) (lf 102816351084699) (lf 66528037642343) (lf 119856968712216)) (node (lf 11879653543) (lf 14027399367) (lf 66528306159701) (lf 11879653543))))) (node (node (node (node (lf 141838208024582) (lf 11879653513) (lf 15638077641) (lf 136905641320661)) (node (lf 122891) (lf 35737416605713) (lf 12470404365078758055954) (lf 3440943)) (node (lf 1253401) (lf 30239992635415) (lf 136903761928345) (lf 3359079)) (node (lf 1288047087359016974) (lf 846779546229620890) (lf 13282196222757367775272) (lf 1245208))) (node (node (lf 13355835527) (lf 11611234443) (lf 6241755211) (lf 16712114393)) (node (lf 7674638247921714299016) (lf 106114751766673) (lf 6241820755) (lf 3522875)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 121510733439131) (lf 3506545)) (node (lf 2214797329) (lf 106115557073053) (lf 15235375275) (lf 126456051843126))) (node (node (lf 1138699) (lf 15906218155) (lf 5436432399) (lf 3195139)) (node (lf 14161207443) (lf 133602945179827) (lf 48934106488855) (lf 3162443)) (node (lf 120407060603019) (lf 136902151184567) (lf 121510666338460) (lf 3219847)) (node (lf 30239724199943) (lf 12953460897) (lf 1657386792527724592) (lf 136352327729216))) (node (node (lf 13624500363) (lf 97318524477583) (lf 5436416017) (lf 3473695)) (node (lf 3691175955) (lf 7852204085) (lf 5973401673) (lf 3359067)) (node (lf 121506840682645) (lf 67624059232283) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 127005875298439) (lf 118210990497927) (lf 13651113095330339110962) (lf 136355548954736)))) (node (node (node (lf 9799024774) (lf 15637749897) (lf 15638012041) (lf 134706416484532)) (node (lf 96216999387275) (lf 62126769446929) (lf 118211795902611) (lf 3211569)) (node (lf 88520954929289) (lf 1396146124410372118) (lf 67626206978131) (lf 3539303)) (node (lf 157231907782670) (lf 35738222026797) (lf 132506789404841) (lf 119857237147676))) (node (node (lf 7305658333200028598407) (lf 12550758539) (lf 7315628109) (lf 1121530463204868280)) (node (lf 1204243) (lf 132504104607889) (lf 14564368595) (lf 3375425)) (node (lf 3959660571) (lf 66524279136297) (lf 120960977551514) (lf 3539315)) (node (lf 106113677893785) (lf 1581121) (lf 129757540335786) (lf 105565599039546))) (node (node (lf 2885902347) (lf 15906349229) (lf 183623811153934) (lf 3350935)) (node (lf 7748434236364146507923) (lf 133603213631667) (lf 1540278906820018198) (lf 3440975)) (node (lf 837755303000948874) (lf 106115288703129) (lf 5973352481) (lf 3408255)) (node (lf 10846928735012546469894) (lf 1679561) (lf 16175145137) (lf 131955757547606))) (node (node (lf 112710479093899) (lf 792729753094504590) (lf 131955422757064) (lf 3195173)) (node (lf 5838921751) (lf 12148170901) (lf 8120901717) (lf 3244381)) (node (lf 121508719730837) (lf 67623924883483) (lf 128108608413863) (lf 136349106503696)) (node (lf 1035927981531652230) (lf 126457260597382) (lf 134706483585203) (lf 2031736)))) (node (node (node (lf 2617434119) (lf 32438747488267) (lf 6107521035) (lf 66528306077753)) (node (lf 95667176464518) (lf 97318524526737) (lf 120410953375891) (lf 3408183)) (node (lf 101715094446217) (lf 100617327796375) (lf 67626206978075) (lf 3342697)) (node (lf 4362346525) (lf 11658617006051033448476) (lf 132506789159081) (lf 1277980))) (node (node (lf 92919001325703) (lf 4094009387) (lf 13758980237) (lf 1702428286762303546)) (node (lf 3422773267) (lf 32439284441139) (lf 14832836821) (lf 3522881)) (node (lf 6107127827) (lf 66524816023593) (lf 6241869901) (lf 3252619)) (node (lf 160532187676712) (lf 1441187618913386528) (lf 16175177933) (lf 131953878499386))) (node (node (lf 10403029131) (lf 26941189349415) (lf 663629) (lf 3547567)) (node (lf 954862087250813074) (lf 1089971177462849682) (lf 118761685926086) (lf 3162451)) (node (lf 981886983751221386) (lf 136901614182553) (lf 193519952724000) (lf 3539327)) (node (lf 96218610196615) (lf 1630279) (lf 67627817787475) (lf 131956025983066))) (node (node (lf 918828891648401546) (lf 1450033) (lf 1728595) (lf 3326245)) (node (lf 100615582834823) (lf 16443187381) (lf 8120901657) (lf 3440993)) (node (lf 8117414157133615939732) (lf 11585104749883086422042) (lf 127558852591782) (lf 102264782405656)) (node (lf 3825606697) (lf 5973352521) (lf 134156727763122) (lf 3825606697)))) (node (node (node (lf 11208302727) (lf 96218878664843) (lf 14698504331) (lf 1693419988130267192)) (node (lf 97316510998665) (lf 132503030849705) (lf 1089988771796639890) (lf 3522871)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 12765696388745191374874) (lf 3375473)) (node (lf 4362346513) (lf 106115557187741) (lf 1117020816129196200) (lf 102266795671606))) (node (node (lf 110512261177481) (lf 7315365933) (lf 15906611405) (lf 1974465)) (node (lf 12013707411) (lf 63225878470707) (lf 14832803989) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 101717107974297) (lf 12839352759550854397980) (lf 3506553)) (node (lf 12081004712) (lf 12953559201) (lf 1974385) (lf 119859653066816))) (node (node (lf 11476787339) (lf 1360113478899417102) (lf 663569) (lf 3522845)) (node (lf 1677910023) (lf 3825639475) (lf 118761685827734) (lf 3473751)) (node (lf 103914654638235) (lf 33539064487963) (lf 16309346531) (lf 100065222246416)) (node (lf 127004935774343) (lf 5839052807) (lf 67627683307571) (lf 133056342933606))) (node (node (lf 3154255887) (lf 62125695688745) (lf 63228026216531) (lf 3162411)) (node (lf 118209782145159) (lf 9002857885867424759956) (lf 136903762043081) (lf 3539297)) (node (lf 2214813719) (lf 846779546229620890) (lf 62129454243881) (lf 126454038577176)) (node (lf 12416524455) (lf 14564270279) (lf 66528306159669) (lf 12416524455))))) (node (node (node (node (lf 1138823) (lf 15637815465) (lf 14027399305) (lf 136905641320629)) (node (lf 3154239495) (lf 62126769446957) (lf 12470512453668838203410) (lf 3457327)) (node (lf 84122774184073) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3424615)) (node (lf 157232310468630) (lf 102816283967642) (lf 13282196226605859799080) (lf 102265050841116))) (node (node (lf 11208417415) (lf 102816082649227) (lf 7315497035) (lf 16712114361)) (node (lf 7674638256168252850316) (lf 132503030833297) (lf 7852433491) (lf 3277117)) (node (lf 7969822190145161560200) (lf 35737953558569) (lf 120410684874907) (lf 3539313)) (node (lf 4362346521) (lf 864795044787683500) (lf 15839543498) (lf 131953610063926))) (node (node (lf 1812062219) (lf 12685025453) (lf 5436399631) (lf 3227907)) (node (lf 12013756563) (lf 102816485367955) (lf 1540279456911474758) (lf 3293515)) (node (lf 120409073885339) (lf 101717107875993) (lf 121510666272924) (lf 3416479)) (node (lf 56628540203047) (lf 869298094524989600) (lf 1657386792259289136) (lf 1572928))) (node (node (lf 7453250302387237781643) (lf 96218744414351) (lf 7583965201) (lf 3490079)) (node (lf 5838659603) (lf 7852236853) (lf 8120901719) (lf 3391835)) (node (lf 121508719763613) (lf 32439015923739) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 819750800968704134) (lf 127007083520135) (lf 13651140116928103333938) (lf 1966192)))) (node (node (node (lf 1105927) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 136355885252788)) (node (lf 96216999387271) (lf 91882494582086001678942224) (lf 133605361361107) (lf 3244337)) (node (lf 101715094462601) (lf 101717107957927) (lf 51133398278171) (lf 3178857)) (node (lf 1318945) (lf 35738222026781) (lf 136904835915977) (lf 126454307012636))) (node (node (lf 84122371432583) (lf 837765199746654346) (lf 14027432139) (lf 8255332443)) (node (lf 1543675923) (lf 8855234388183685070992) (lf 14832804051) (lf 3440961)) (node (lf 6107144219) (lf 66524279136281) (lf 120410617757850) (lf 3178869)) (node (lf 106113677893777) (lf 35738221944865) (lf 15168258218) (lf 117660227125306))) (node (node (lf 5033385995) (lf 15906218125) (lf 183623811121166) (lf 3449251)) (node (lf 86321931657363) (lf 133602945163411) (lf 119311441748119) (lf 3457359)) (node (lf 981870491076804746) (lf 136901614280857) (lf 193520221225040) (lf 3441023)) (node (lf 10847144907794660253702) (lf 1745097) (lf 1085497268139327664) (lf 136353804124246))) (node (node (lf 95118293082253) (lf 96768768688270) (lf 114912656949392) (lf 3227941)) (node (lf 84023517546404981246148614) (lf 16443154611) (lf 5973385241) (lf 3342685)) (node (lf 121508719730829) (lf 11585104750433446281258) (lf 127008828350631) (lf 1179664)) (node (lf 1384489) (lf 1646665) (lf 133605898215603) (lf 1384489)))) (node (node (node (lf 4764917767) (lf 1342097980676988938) (lf 1486237360156401674) (lf 66528305946681)) (node (lf 95667109314694) (lf 132503030849709) (lf 133605092909203) (lf 3424567)) (node (lf 119307280490633) (lf 828762948696850582) (lf 67626072694811) (lf 3244397)) (node (lf 270365) (lf 11658630518499183001628) (lf 136904835670185) (lf 105564793733166))) (node (node (lf 110511187370119) (lf 7315234859) (lf 14832771277) (lf 3129466)) (node (lf 5570256915) (lf 63225610018867) (lf 16443449557) (lf 3547567)) (node (lf 3959644171) (lf 66524816023577) (lf 6241869853) (lf 3375481)) (node (lf 1417385) (lf 1441187618644951072) (lf 16175177901) (lf 136351925076026))) (node (node (lf 11476770955) (lf 26941189316623) (lf 7583965261) (lf 3383707)) (node (lf 954862087519248530) (lf 1089973376486105234) (lf 972895731106496662) (lf 3342675)) (node (lf 1286173) (lf 9150418326558640242840) (lf 1859683) (lf 83572547584016)) (node (lf 127005338443943) (lf 5839069255) (lf 67627817787443) (lf 136354072559706))) (node (node (lf 918828892453707914) (lf 35737416622125) (lf 50033618231379) (lf 3162407)) (node (lf 118207768879239) (lf 12685058197) (lf 103972048106303450790821912) (lf 3473761)) (node (lf 8117414157133615939724) (lf 103916399648939) (lf 127008761233574) (lf 105563317338136)) (node (lf 7046832169) (lf 7047094345) (lf 133605831098546) (lf 7046832169)))) (node (node (node (lf 13355786375) (lf 11745468587) (lf 119860459298954) (lf 1693419988130136120)) (node (lf 114910844559497) (lf 106114751783057) (lf 1089990970819895442) (lf 3326265)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 12765696388745191309338) (lf 3441009)) (node (lf 270353) (lf 103916399665309) (lf 1117024664621220008) (lf 105565330604086))) (node (node (lf 110512261243017) (lf 11879686315) (lf 14832738445) (lf 16644964544)) (node (lf 14161191059) (lf 11289920815357093109778) (lf 16443416725) (lf 3293509)) (node (lf 102814874558611) (lf 136901614297269) (lf 121510733455517) (lf 3539321)) (node (lf 1368103) (lf 106115288670369) (lf 62129454063665) (lf 126456722931776))) (node (node (lf 13624270987) (lf 1360113478899384334) (lf 7583965201) (lf 3359007)) (node (lf 3691192343) (lf 4094074931) (lf 118211594469526) (lf 3490135)) (node (lf 103914386186389) (lf 67624059232307) (lf 16242229475) (lf 102264245534736)) (node (lf 100617059360903) (lf 56630687883271) (lf 63228563054643) (lf 136354877866086))) (node (node (lf 139279) (lf 35737416622097) (lf 50033618214931) (lf 3309867)) (node (lf 819738705199775878) (lf 1499191) (lf 119311441666201) (lf 3162467)) (node (lf 2214813711) (lf 103366643826858) (lf 66527500755017) (lf 131951596797976)) (node (lf 11342766217) (lf 15638012103) (lf 66528305913909) (lf 11342766217))))) (node (node (node (node (lf 1204359) (lf 12416524425) (lf 15638143177) (lf 134706483601589)) (node (lf 122887) (lf 35737416572945) (lf 120410953392339) (lf 3506479)) (node (lf 101715094462613) (lf 1396146674501828630) (lf 1117012018828214424) (lf 3457383)) (node (lf 157232310468622) (lf 1548349) (lf 136905372803303) (lf 105563585773596))) (node (node (lf 13355901063) (lf 12550791339) (lf 6241787981) (lf 16712016089)) (node (lf 7674638256168252850312) (lf 106114751733905) (lf 6241853525) (lf 3309885)) (node (lf 1269787) (lf 35737953558553) (lf 120960977617098) (lf 3391859)) (node (lf 4362346513) (lf 851282596235411612) (lf 15839543466) (lf 136351656640566))) (node (node (lf 2885804043) (lf 15906250925) (lf 5033746447) (lf 3293443)) (node (lf 14161240211) (lf 133603213615283) (lf 1540279456911474710) (lf 3342667)) (node (lf 120409073868947) (lf 136901614297257) (lf 121510263619740) (lf 3359103)) (node (lf 56628003266567) (lf 696397) (lf 16175177937) (lf 119861129461846))) (node (node (lf 86321394720907) (lf 792729753094504590) (lf 132505178579089) (lf 3522847)) (node (lf 3691175943) (lf 12416622771) (lf 5973401625) (lf 3490139)) (node (lf 103914386137229) (lf 67623924949035) (lf 1612345298024710182) (lf 131951059927056)) (node (lf 1035923583082487942) (lf 127008023044231) (lf 134706483716307) (lf 136355683172466)))) (node (node (node (lf 1543626759) (lf 1400875) (lf 1663051) (lf 2039929)) (node (lf 79174434898054) (lf 91882494649641645356941328) (lf 133604958691475) (lf 3309875)) (node (lf 119307280507017) (lf 101717107957911) (lf 67626206978123) (lf 3211625)) (node (lf 2214830105) (lf 35738221977629) (lf 136904835915945) (lf 131951865233436))) (node (node (lf 92918464454791) (lf 1417261) (lf 14832738507) (lf 8255332411)) (node (lf 1812127763) (lf 8855301943827363070096) (lf 16443416787) (lf 3473729)) (node (lf 50031738724379) (lf 35737953542169) (lf 1810525) (lf 3309941)) (node (lf 106113677861009) (lf 35737953509409) (lf 1941613) (lf 119859250413626))) (node (node (lf 5033517067) (lf 8707709976289488486540) (lf 183623408467982) (lf 3482023)) (node (lf 99516339658901) (lf 133603213598867) (lf 119311441649815) (lf 3490127)) (node (lf 981886983818403986) (lf 106115288604825) (lf 193520221224992) (lf 3473791)) (node (lf 10847144912192706764806) (lf 1745101) (lf 1990771) (lf 1753174))) (node (node (lf 112710479126669) (lf 96768768655502) (lf 131955422757008) (lf 3260709)) (node (lf 100615582834835) (lf 12685090997) (lf 8120901705) (lf 3318163)) (node (lf 6936696433977169445004) (lf 11585104750433446281242) (lf 127558852821190) (lf 85772107743256)) (node (lf 3288670247) (lf 5436416071) (lf 134156727894226) (lf 3288670247)))) (node (node (node (lf 9597689991) (lf 1342104577746755594) (lf 14698520779) (lf 66527500640313)) (node (lf 1187857) (lf 106114751783081) (lf 133605361344659) (lf 3473719)) (node (lf 119309428007061) (lf 101167352135846) (lf 67626072629275) (lf 3342701)) (node (lf 4362346521) (lf 106115557187765) (lf 1117024664621465800) (lf 131953073193006))) (node (node (lf 92919001391241) (lf 4094042157) (lf 15906513101) (lf 2040049)) (node (lf 5570453523) (lf 63225878454323) (lf 14564368533) (lf 3178821)) (node (lf 6107127819) (lf 94300641405253634983526424) (lf 6241820701) (lf 3424633)) (node (lf 1482921) (lf 12953559225) (lf 15906480301) (lf 1523770))) (node (node (lf 13624254603) (lf 25841409253391) (lf 663625) (lf 3211543)) (node (lf 1237015) (lf 1089973376620322962) (lf 118761685926038) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 9150449853405299277976) (lf 23757373539) (lf 85771570872336)) (node (lf 100616656707719) (lf 56630687899719) (lf 64329148424243) (lf 1785946))) (node (node (lf 1171471) (lf 62125695688749) (lf 63227757764691) (lf 3211559)) (node (lf 118209782161559) (lf 16443220149) (lf 136903762043093) (lf 3490145)) (node (lf 8117414155484147122316) (lf 103916399583387) (lf 1908841) (lf 117657945423896)) (node (lf 7046897705) (lf 7047159881) (lf 2007157) (lf 7046897705)))) (node (node (node (lf 10134610055) (lf 102815948431499) (lf 1679437) (lf 1693419987324829752)) (node (lf 6493974569610265067656) (lf 132504104607919) (lf 1744981) (lf 3359035)) (node (lf 7969822190145161576596) (lf 1515577) (lf 12765696388194831515674) (lf 3457393)) (node (lf 532513) (lf 103916399599773) (lf 15906660523) (lf 117659958689846))) (node (node (lf 900812294115631238) (lf 12684992683) (lf 15906480269) (lf 3162371)) (node (lf 10403111059) (lf 102816619602099) (lf 1761367) (lf 3342661)) (node (lf 120407060603027) (lf 106115288719529) (lf 121510733389981) (lf 3162491)) (node (lf 30239724216359) (lf 12953526449) (lf 1657386792527921232) (lf 131954281152576))) (node (node (lf 11476885643) (lf 1360112928808026126) (lf 7583965261) (lf 3408159)) (node (lf 5838675991) (lf 4094107701) (lf 1777753) (lf 3539287)) (node (lf 121506572230805) (lf 33539064422427) (lf 1892455) (lf 105562780467216)) (node (lf 127005875364007) (lf 12027736550504451858438) (lf 13651140117479000129586) (lf 1884262))) (node (node (lf 3154255887) (lf 62126769446959) (lf 63227757748243) (lf 3359023)) (node (lf 963853893275631750) (lf 31339772796951) (lf 136903762043033) (lf 3309923)) (node (lf 2214780943) (lf 103366643826842) (lf 66527500754985) (lf 133051108442136)) (node (lf 15637749927) (lf 13490512009) (lf 1675403390463148084) (lf 15637749927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e56140828b0f29 0x1e543ac827f0ebd 0x1e5622c84488eb3 0x96a3f6c40107a1) (w 0x1d2438147ef80f6 0x19763a4865c8fe3 0x1fd60c287f38d56 0x1c143fbc7390d05)) (q (w 0x1fee279877a8ff3 0x1d2435547fd8af2 0x1f8c279877c8fff 0x200e09c81849003) (w 0x1982359c6530d65 0x1f72402c7050e72 0x194435847fb8ff6 0xdfa403c665076a))) (q (q (w 0x1ce439b4809824e 0x141a406c6ad1017 0x156c2b7480f8802 0x204e27e83d09023) (w 0x1cd240ac7490cfd 0x1ce437948178cba 0x154c39bc7371033 0x154a40ec61d1037)) (q (w 0x15e430c481f833e 0x1f4409c87b09043 0x209632e86f09047 0x1d1c31a48278312) (w 0x1d2439a48298caa 0x20b63a486f09057 0x1bc4417c7490e8d 0x20ce2a988318c6a)))) (q (q (q (w 0x20842b087f10e69 0x1d2434f48358af2 0x1c1e32787068d3f 0x18d4417c82f0e69) (w 0x20e63ff867e906f 0xc62415c82b0d21 0x7fc2ce483b863e 0x20fe3a4871a907b)) (q (w 0x210607782cd0631 0x1c52421c6530ccd 0x16c433688458e66 0x16c442286ba908f) (w 0x89c13848458792 0x212e0e282589093 0x1c6a426c2cb0631 0x9fc1da484f902a))) (q (q (w 0x214e3a8863490a3 0x199c31a86530ea5 0x1a1439086628ccf 0x215e1c6878e90ab) (w 0x21661d8838d0f15 0x136a42dc0d70631 0x4e40c3485d81ea 0x218630b85c490bf)) (q (w 0x1bc438d83b50aa6 0x7842b948638d56 0x219e167800a90cb 0x17ba434c3290609) (w 0x21ae24484d7096a 0x15ae1fe856b0b35 0x136a436c2f30c19 0x1c0a200c3f90802))))) (q (q (q (q (w 0xfe41f54703907e 0x20fe02e85a887f3 0xa542da886f84da 0x21540c34871843a) (w 0x61c1c3880890e7 0x193c35586630762 0x195633f86850caa 0x19fe0cc80dd0311)) (q (w 0x1aaa404c2e705a1 0x77c2b848758d3e 0xecc3f9818890ef 0x1f141cd87b690f3) (w 0x21f637c86f690f7 0x22062a8887f8d62 0xc2a441c7210d99 0x1be4367488586ca))) (q (q (w 0x1a52443c6870d9f 0x20942a848898c9a 0x1b8e3a486e29117 0x197c350c7450d41) (w 0x4f40a0800a911b 0x220644083b2911f 0x19cc1e4864b0d7d 0x1d363a686349123)) (q (w 0x134a409c4f91025 0x21fc1d948938922 0x225e3278684912b 0x53a44cc6af04ba) (w 0x1a420a7c1510012 0x203430e41518e92 0x22760a886aa9137 0x194434c489f8612)))) (q (q (q (w 0x228e33283091143 0x1984452c7390db1 0x1b5a454c4c9114f 0x222433046d78e92) (w 0x171432987249157 0x1994450830a8e4b 0x1a14390874e9143 0x22b612e86858c6a)) (q (w 0x9b2457c6530d11 0x77c18e421b8436 0x1e7c27287a69163 0x22d636b86f09167) (w 0x6ea328c6510cc9 0x22de3cc86658522 0x22dc45cc2970f31 0x22ee35b83c8916f))) (q (q (w 0x192e0d9864b0ce5 0x19ce1bf805f06f9 0x97445ec8150de1 0x230624984d6917f) (w 0x2a461c2270b51 0x211c0d948c5818a 0x231e2ad85a6908f 0x1b22464c8990765)) (q (w 0x1d2637886c98e92 0x1d1437248cb889a 0x233e2ad85f4919b 0x1f920c1c8ab0305) (w 0x1592468c7df0b0e 0x220c33148d38e0a 0x193632688d291ab 0x1a52469c7070db5)))))) (q (q (q (q (q (w 0x5ac06a46958fee 0x62217ac2f50976 0x1ce436544bb9152 0x235e0ef85728fef) (w 0x1e4a46cc1df04e1 0x1ffc3a348db871a 0x15923a3c6350766 0x201c0c447ff8af2)) (q (w 0x237e17580d491bb 0x622470c53f02e1 0x135a471c25d10aa 0x1d42245c4f90916) (w 0x199c0c447518df2 0xe5c15f837c91cb 0x3bc164831891cf 0x23ae327871e91d3))) (q (q (w 0x23b611f824b0b51 0xd52477c4370b71 0xed21aac1b50372 0x1ce439448f184fa) (w 0x15402d809e8e53 0x1e840e287d091e7 0x1c9c3a2869291eb 0x23e639a861e91ef)) (q (w 0x23ee17382ef06fd 0x18fa47ec69504bd 0xc33488ff8e82 0x13cc30e49018366) (w 0x1c9e3a287269207 0x352482c1bd0acd 0x102401f4907896e 0x96c41c83b29213)))) (q (q (q (w 0x190431f80029217 0xc24415861e8c7f 0x20ae25685468c83 0x243619383290f01) (w 0x1a8a487c3d309a9 0xcb430e46538ca6 0x240e19689028d47 0x16b2488c1c50acd)) (q (w 0x245602f891380c2 0x245e02d805d0b59 0x193e38f864f0d5d 0x1abe0a384930a59) (w 0x1c7e1d8889d060d 0xcb406e8183060d 0x22760a385288307 0x246611f824504d9))) (q (q (w 0x28a48dc2bb06dd 0x213c12d491d8532 0x247e0e28304909f 0x1b4e35b87410da5) (w 0x1d9a361c7410d85 0x94413f879704fa 0x248619687c28f2f 0x1c12491c4910a59)) (q (w 0xa426e47398e72 0x12cc1e84925804a 0x24a605f8528924f 0x135a495c1b9055d) (w 0x12b41e8492d8a4a 0x213e42785c2925f 0x79a344c7250d11 0x24c618c872583f6))))) (q (q (q (q (w 0x23fc35b4933863a 0x240235bc3c90006 0x1832159c2b30572 0xe8c0b748ff85ee) (w 0x15542f8493580d2 0x24e6165831c926f 0xe0249dc2cb0709 0x22440d9493d8732)) (q (w 0x24fe01d83d09123 0x153a4a0c3fb07d1 0xf3c2a24895912a 0x11942a945438a86) (w 0x1c8e37c87228a8b 0x21724a1c49109ad 0x12e42f7485d9026 0x251e2468529128b))) (q (q (w 0x135a4a4c4e70a9d 0x131a4a5c4dd07f6 0x253e0c2894d914e 0x14a24a8c8250a9d) (w 0x6124a9c52d085e 0xb2c2fa495581be 0x25662b6855c92af 0x197a4adc2c10631)) (q (w 0x20bc30e47458e8a 0x20c42a7482f8c6a 0x257e466874a92bb 0x258620884130d6d) (w 0xdc24b1c55b0bdd 0x22ac0c4488d911a 0x226c1d84965860e 0x741ff80409137)))) (q (q (q (w 0x132445a855292cf 0x1b963a286e492d3 0x11d623e84750d6d 0x1d1617682f706f9) (w 0x61c4b5c8250aa5 0x25be03e845b12db 0x187a4b8c12b0309 0x206e2bc84f31036)) (q (w 0x255406f84e71151 0xf44243841c92e7 0x29400b804092eb 0x1c8c37b49778152) (w 0x1c8e16585f08def 0x11224bcc4590aa1 0xe024bdc5530e92 0x22ac183497d870e))) (q (q (w 0x1b6440c854e92ff 0x20664b581848db3 0x6124c0c4590b7d 0x8ac49d48a99152) (w 0x261622b85529307 0x1b723a5c74b0c69 0x1d4626486350ea2 0x261e31886671005)) (q (w 0xc6a4c4c3eb09b1 0xf224c5c1d7068a 0xb408d46bf8d7e 0x1a464168690931b) (w 0x1c0e2df87030ac1 0x1d4236ec6f90db9 0x194c3a9482d81d6 0x264631a8373131f))))))) (q (q (q (q (q (q (w 0x1a6a4c9c3eb09a5 0xc1c3a9869b8d6a 0x9c26b49958c6a 0x3ac183499789a6) (w 0x266e34d830a9333 0xc6a4c9c9971325 0x18d24cec029004e 0x20dc410474f8e9e)) (q (w 0x267e01281e6906f 0x267a4d0c3170632 0x267e18b8319036e 0x6124d1c19f0aa1) (w 0x80418d49a581d6 0x1bcc45284c6934f 0x26ae19f83169353 0x15c24d6c0c30631))) (q (q (w 0x26c62c789af83b2 0x26ce30282c30be1 0x153235dc6bb0791 0x26de22c89b59062) (w 0x26e62b8802907d1 0x20f42ba49bb8ade 0x10642d5483d8ade 0x26fe0ff8598937b)) (q (w 0x15324e0c1390a39 0xf224e1c4c9116a 0x105c29346bd8d7a 0x17d4176860c938b) (w 0x8e442249c78bde 0x272639b8618908b 0x15424e5c19f12b9 0x15424e6c44b0e92)))) (q (q (q (w 0x198c0c349cf9062 0x1134366c6cd0e42 0x1b4c1e4472180fa 0x232e46585528da7) (w 0x14b2373c6f90dcd 0x263c31a46f98292 0x1694031841c931f 0x6f418b49d18b4e)) (q (w 0x263e4c7836e93a7 0xec24eac4b51325 0x1fdc38249d7901a 0x18d44af851a8e0b) (w 0x257e1cd837e8fef 0x2a4ecc3d90f29 0x277626b89db8182 0xed24efc07d030d))) (q (q (w 0x2ec46f49e1864e 0x278e25c88fe91bf 0x262a245c0f10915 0x191c001498b81e6) (w 0x192632480028c8f 0xa321c6430005 0x19a40d940038c8a 0x19a633581b28c8b)) (q (w 0x6ca335c66d0365 0x19c40d9466d8cde 0xf2635c83c88367 0x18d2319c73f0c65) (w 0x1ad432d46358ea6 0x19be3a086fc8cb7 0x19ea338c7410ce9 0x1d0431946758e82))))) (q (q (q (q (w 0x190e3a186428c67 0xf22334c7430cd1 0x1ccc00143c98e86 0x19ae399866a8007) (w 0x19b233dc7330d75 0x1bbc362466d8e32 0x191e37786468d6b 0x1a7235cc6ef0d79)) (q (w 0x1aa4324469d8d52 0x15ae0ff856a8c93 0x25ca354c19d12dd 0x234c2b046bb8332) (w 0x1b1618788088d7b 0x2242377c38d0761 0x24ca37ec57d0afe 0x1aaa38cc0070186))) (q (q (w 0x193c2e147339052 0x191c347464f8766 0x1cfe25689448d1f 0x1d062f884af0be9) (w 0x19223a1c6cd089d 0x1d4e0c480e901ca 0x22461ed83d50d6d 0xed2469c8cd0e95)) (q (w 0x203430f49458e66 0x192436a480d876a 0x1b36366844a92df 0x20ea49bc2b1126d) (w 0xf9c26e49738562 0x214c328818493cb 0x27a639983b093cf 0x16b44f5c2430b71)))) (q (q (q (w 0x27be06b84da93db 0x25824f8c0210015 0x1c424f9c3db07aa 0x1c3c2c047118d72) (w 0x18400549f58cd2 0x265c2938529017e 0x49c29549f789ae 0x11cc207852693f3)) (q (w 0x1c66064871893f7 0xf7a4fec02309b9 0x7dc2c049ff8d82 0x280e31688529403) (w 0x268a502c1a50761 0x30c24e4a0788b2 0x15ba504c4db09a6 0x282e2ad83e10b12))) (q (q (w 0x1692506c55b138d 0xb8c2ff4a0f8ab6 0x15ca2ffc6190c3e 0x108c2244a1187c2) (w 0x72c2b34a13884e 0x12400786488397 0x1b5450ac44d0892 0x131426480b1090a)) (q (w 0x1864500861c942f 0x19ec375853a9403 0x16cc20b85a48cf7 0x28661d081ba8dd7) (w 0x113422480490829 0x287621980a09437 0x21124f2c0fb13c9 0x15e42df85c50856)))))) (q (q (q (q (q (w 0x287e1e984da908b 0x1c4a4fbc49113ed 0x21fc2a74a218c96 0x106c2954a238762) (w 0xdc1064a258292 0x28a646f8120944f 0x28ae0f183e50ae9 0x28b62ba83fd0ae1)) (q (w 0x267a4d4c9a90a9d 0x27424cfc60d10da 0x28be2ad8a0f085e 0xb4a518c3e709b5) (w 0x28ce1c2838105d2 0x61251ac3e309b5 0x17541834a379116 0x28ee20d89229473))) (q (q (w 0x28f611581410701 0x28fe29580c70935 0x1312520c3d90989 0x8842dc4a4388e6) (w 0xe02522c5ad0b4a 0x2822523c3990442 0x1782524c3cd07c2 0x20a2525c2b108e6)) (q (w 0xb2c18b4a4d8c5e 0x2946107836c949f 0x294e29f853d07a1 0x16942d6843b13d5) (w 0x286c36188ba93d7 0x79252ac4230d87 0x295e2b8856f0052 0xc7418d82e705a9)))) (q (q (q (w 0x296e20b83d094b3 0x297623f80e50995 0x297e27d84f707a1 0x16b42db805f0459) (w 0x3ec5184a618b4a 0x140c28083d094c7 0x12cc21a87ec8a03 0x28fe51f85268fdb)) (q (w 0xb4a532c13f0a51 0x299e1be8381018a 0x29a60cc80df12d1 0x21c535c6490d8d) (w 0x29742268a1b0106 0xb2418e4a6d87b2 0x29c617b860a94df 0xdf2539c0370245))) (q (q (w 0x17d253ac2cb0442 0x3740c24a77892e 0x10ec218852694f3 0x29f621a83d094f7) (w 0xdfa4fcc52f13f1 0x29ac20a4a7f8596 0x3c1e3847914d7 0x113450b84c50092)) (q (w 0x1bc436486d70f2a 0xf1e22c854d1386 0x27a23cc8ed0701 0xb2c4d04a8180da) (w 0x2a160c0851a9507 0x8b2543c66f0c89 0x19a43454a898486 0x4a43a94a8b851a))))) (q (q (q (q (w 0x294c2954753830e 0x1cde39b854e951b 0x2a3e14282890c95 0x6222ebc5d7060d) (w 0x14540c24a9181d6 0x3e426b4515898e 0x180c2f74a93892a 0xf2c1e78504952b)) (q (w 0x2a5e17482d08a0b 0x24ba54cc2cf0709 0x1ae4397492f885e 0x16fc37b85529537) (w 0x2a7e2728552953b 0x1272532c49714c9 0x27242a94aa18956 0x187c2de83b49393))) (q (q (w 0x21f440586ab0aa6 0x16f6429874d1052 0x151437bc6f70b89 0x11ec2634aa388ca) (w 0x2a9e23d84c4954b 0x2592554c5790b89 0x194c1b84aab81ba 0x2ab637b855286e3)) (q (w 0x1ca557c11702f1 0x4bc28d4ab18866 0x2ace2ad883c825f 0x2ad630681b90b71) (w 0x2ade01280c30015 0x2ae62d485c904d9 0x1e9a55dc2250701 0xf4c4654abd866a)))) (q (q (q (w 0x2afe26b84dd09be 0x16b2560c2270709 0xa741374ac38ab6 0x2b1e114826c958b) (w 0xcd45114ac98116 0x20e412d4acb89e6 0x4c409a86489073 0x9d413c8644959b)) (q (w 0x270631889c0959f 0x2b4609981370c8d 0xcbe1c4832f0761 0x2b4e13a82790365) (w 0x2b561c082e90709 0x17ba56bc1450701 0xe0256cc4b50956 0x156c56c4adb844e))) (q (q (w 0x2b7e2e7895895bb 0x2b8629580c70a4d 0xdf225dc0df0975 0x10c420e4ae3858e) (w 0x2b9e2d68ae58b4e 0x17fa3a4c7490895 0xb3c1bf4a9b9536 0x2bae1d18a1895d3)) (q (w 0x203613f85791019 0x2e60ba80b902f1 0x2a4105840b12ed 0x2bb6405882092ef) (w 0x27b6507855b13d9 0x2bbe16386050be1 0xdf2578c1d504d1 0x6ea579c381018a)))))))) (q (q (q (q (q (q (q (w 0x61a57ac34b069e 0x10942df4af7825a 0x1c2436784550892 0x972212c7f10e36) (w 0x136a22ac8af037a 0x190257cc4d3156e 0x15bc2ba8577037a 0x1a26344825c8c83)) (q (w 0x2bee1e884b30a51 0x91457ec2e90751 0x2c06189838495ff 0x136a44fc89f0769) (w 0x12b453e4b039542 0xb4253ec52d0a56 0x2c162fa85ef05da 0x135c583c3fb07d5))) (q (q (w 0x2c2e2498b0989ba 0x17d2586c4910be9 0x2c3e24885ef05da 0x17d2588c2331201) (w 0x2c3e2488b0f05a2 0x2bea589c2251465 0x77c18d4afb92a6 0x227e193889e962b)) (q (w 0x15bc2ba81ff03c9 0x2c5e1df809e8adf 0xe041c2839705a5 0x2c6e21d85b89633) (w 0x2a262d68a890b49 0xf4258ec4070ae5 0xb5418c4b1f87c2 0x29640f381b703f6)))) (q (q (q (w 0x71c0e089009643 0x71e140875c8383 0x1782591c6750c89 0x22bc12c4b258e4e) (w 0x2ca615d8304964f 0x136a4f0c27f13c1 0x155a595c40707fa 0x8c5834b2d838a)) (q (w 0x16aa583c4dd09ae 0x2cbe20b852b0876 0x287a598c24b0b71 0x8c2ba4a1f89be) (w 0xf8457d4b338042 0x136a57dc4dd09ae 0x137c26d4b3587c2 0x2ce60138574966f))) (q (q (w 0x1be424d84ad0a55 0x126e256849a9677 0x226a59ec0c30be5 0x10c42d64b3f8bee) (w 0x11743904b418b4e 0xf642264b438eba 0x2d1e22e85c4968b 0x239254ec4591539)) (q (w 0x1d242a94b498112 0x131a5a5c4590e93 0x1bc0544b4d81d6 0x2d460ce875e969f) (w 0x2d4e3d9812b0f1d 0x2d425aac5b50b4d 0x3ac4b24b51833e 0x2d6622c844a96af))))) (q (q (q (q (w 0x2d042d38b310701 0x193632686ca9663 0x9c25adc3d913b2 0xa5c3324b5d8452) (w 0x2d7e02c808e8ccb 0x9b4134805913e1 0x2d861c08af313e3 0x21b25b1c2470b4d)) (q (w 0x18725b2c5f10e82 0x32429647378e6e 0x2da651683e896cf 0x1ee25b5c55b0ae9) (w 0x15c25b6c7bd07b2 0xbbc1be4b6f8ab6 0x8040fd826896e3 0x2dd6256849896e7))) (q (q (w 0x2dde10c89190701 0x1e4a5b8c2e716e1 0x27945834b798a6a 0x1f54279877896f7) (w 0x2dfe595859a96fb 0x2e060d184651035 0xc725c1c4951611 0x2de43eb4b8583ba)) (q (w 0x17ec37e87de96f3 0x29c21c8074970f 0x1744914439813e 0x104c20884749713) (w 0x104e1138ae68823 0x270a573c2270b59 0x941374b8b89ce 0x16d42d44b8d803e)))) (q (q (q (w 0x2e4610e8b54971f 0x2e4e20d81430a55 0x2e562d380630b49 0x11be23783cb08e1) (w 0x1d14238c05f06fd 0x4723a2c2ed05ee 0x2e660d78b978072 0xf42097c631025d)) (q (w 0x1c1f54b9b88d2 0x2042504c49d1412 0x15c25cec40707f6 0x221c12e4b9f8b1e) (w 0x2e8631b85b8910f 0x54a5d1c6290635 0x2344ed4ba580c2 0x2e9e137831b062e))) (q (q (w 0x1e025d4c4030b39 0x1dda5d5c4e509ce 0x32416a4bad89e6 0x2eac5d687cc975f) (w 0x2eb638385629757 0xb5202dc05b04d1 0x2ec618d83170182 0x9ba437c22910dd)) (q (w 0x7fc137405b80b6 0x63c53c4bb3840a 0x14bc2948b7894f3 0xa41ff803e976b) (w 0x1e925dbc4db0246 0x15c03a4bb988b2 0x2ef606781249777 0x2efe35f80810c91)))))) (q (q (q (q (q (w 0x22061c681a11101 0x2ac2538c4b914e1 0x8745c74ab180ae 0x2e1607d8b849783) (w 0x2dea534c4e714d1 0x17e45c34b7b803e 0x2440028092970f 0x24e0048b128123)) (q (w 0x1132565c1a51595 0x2c4e1ec845b00fe 0x17c25e1c1950f25 0x27f25e2c7410c1a) (w 0x77452c49fd803e 0x14003814a978f 0x20442ad89b89793 0x2f2e22d876c9373))) (q (q (w 0x2f3619f83390375 0xc625e7c3d90ac9 0x1c0f34bd185d2 0xf643ef4bd385aa) (w 0x2f5e1f584da97ab 0x16725ecc01f0635 0x235a5edc571145a 0x9a25eec57707a6)) (q (w 0x15e43f54bdf843a 0x17b42ae4be18fbe 0x160e510858297c7 0x16e2510c3d708e9) (w 0x15d25f2c5a71682 0x89c5b04b6996d2 0x2fa605f814c97cf 0x2fae1cc83970375)))) (q (q (q (w 0xc625f6c0bf06fd 0xb2c5b24bef81ee 0x2a0c0fc8a4e97e3 0x2fd615f81ba97e7) (w 0x1a92257c4af0c15 0x1840a6466d8cda 0xdfa352caf30702 0x17ba5b3c14716ce)) (q (w 0x12444cb4bf78922 0x2fee0a2852a97f3 0x9b25fec41b0df1 0x15745984bff8542) (w 0xe041cf8bf49803 0xafc1bd4c03870a 0x234138437b873a 0xa8c1538bf4980b))) (q (q (w 0x3026165837c980f 0xc62605c0bf0709 0x30361658a4f004a 0x940eb8bf50631) (w 0x2a3e54786be981f 0x135c26e83fb124d 0x30461fd8506924f 0x304e158838706f9)) (q (w 0x182a5ecc02117b1 0xdea305c2cb057e 0x245c424437b8282 0x2d8e5b18be4982b) (w 0xc5a60bc0f90631 0x7645fa4c1983be 0x2da260dc3190636 0xa5c5784c1d83b2))))) (q (q (q (q (w 0x30860a389f0983f 0xc1a50bc3d9142d 0x2dcc0dd4c238576 0xd1c0dd4c2596e2) (w 0x18c4914c27867a 0x18c43334c2980be 0xcfc0dd4c2b90be 0x30be3fc8562985b)) (q (w 0x1e2a160c2c1062d 0x61c42f8c318256 0x161638885849867 0x30c2388c46707a1) (w 0x3743bb4c318272 0x37c3cf477781d6 0x18d23bbc7770ee2 0x7143ee479f964e))) (q (q (w 0x249c2944b278f4e 0x224a61ac49112a6 0x209a61bc3fd080e 0x30ee4bc8c398112) (w 0xf6461ec089089d 0x31060758308987f 0x97412c80471621 0x311607588a09887)) (q (w 0x8ac2d68be30709 0x158a5f1c6f90292 0x17dc49b45d18ba2 0x1ce430d88690ac6) (w 0x1c8a49bc80b1112 0x30b2623cbf10c4a 0x30b61db833914ea 0x12444fe89251091)))) (q (q (q (w 0x312e13f83b29893 0x2812626c4170b51 0x17245b14c4f864e 0x303c18d4c518b4e) (w 0xb3459e831898a7 0x2cf64ed8b3c98ab 0x6ca62bc43f0b71 0x2a62cc1f105c6)) (q (w 0x238a62dc0f101ea 0x12d43044c5d8112 0x5bc037854098bf 0x1ec46e4c6182e6) (w 0x1d643df4c6384fa 0xca44a247598f2e 0xdf418682688f2f 0x32406084d698cb))) (q (q (w 0x31a603d818698cf 0x2812635c20f0b59 0xeac31e4a05866a 0x31be3648b5898db) (w 0x2f94628824b16c1 0x29da638c2270b4e 0x106c2d64c73859e 0x2f143a28ab698eb)) (q (w 0xb2c4ab884d149e 0x26123a2cbf10e46 0x3cc18d498589de 0x173c5d84bf183c6) (w 0x4f4162837e98ef 0x31ee00981cc98f3 0x31f62b88bb317b5 0x31fe19583230c95))))))) (q (q (q (q (q (q (w 0x2c5418b802313b5 0x8141048bb300b6 0x21dc0ef857517b6 0x320624b889c90ef) (w 0x2e9a563c917158d 0x22c10d4ba780b6 0x2f765ee844c8437 0x2f8a4ddc59d1375)) (q (w 0x7741374be38836 0xf0c5b04c8397b2 0x4d431f4c858776 0x2e7e0ea8b9e990f) (w 0x1e22644c0d711c9 0xdc431a47898256 0x322e0cf89e886e3 0x2d1a626c5b31899))) (q (q (w 0x1d0424c4c8d8516 0x7e40f44c8f8bea 0x324e03b826e9923 0x9aa64ac0e70c7d) (w 0x117c5474c97841e 0x19743558c4e951f 0x326e03b8c969933 0x246a300c4a50c01)) (q (w 0x604185491b8c5e 0x4c46434c9d84be 0x325264fc645190f 0x225c12f4c9581c6) (w 0x328e277854c9943 0x155c2ef86010bc9 0x1914325866f0e62 0x155c2fd85de8c03)))) (q (q (q (w 0x972337c6ff0366 0x204323473184e6 0x12428f4ca5810a 0x32a60d783c4994f) (w 0x2da2655c85504b5 0x1b8427a4cad8ab6 0x91c2d444f58792 0x119c5cd46e1847a)) (q (w 0x32be03680a49737 0xc5c02d8b8d13b5 0x2a658c1df162a 0x8244d74cb381de) (w 0xba41778316935f 0x32de044885e996b 0xc6a65cc1d11761 0x97c0c481bd01ae))) (q (q (w 0xaf634782bc9977 0x1a3e1ce839f0375 0xea265ec8270aa5 0x32fe1bf8385047e) (w 0xe00186590275 0x97a09dc22b0015 0x33060c4865990aa 0x6f412a826f0f31)) (q (w 0xaf212ac27300ee 0xa1c1da40b38166 0x3ac4bf89a4857b 0xe4e33683929987) (w 0x5da285c50b129d 0x16dc2d4466d80aa 0x33161ec8910929f 0xe12663c3210c89))))) (q (q (q (q (w 0x3326113838115fa 0x25a2602c2271809 0x332e1ea84e308ae 0x253a666c2bf0751) (w 0x334620b8ccf8442 0x85a669cb490f31 0x2f2c54f4cd58cfa 0x11643b34cd78fd6)) (q (w 0x18b43f4476788b6 0x13943f14cd98fae 0x336e2a8854f08ca 0xc1a66ec58f0ae5) (w 0x92c57e46918d22 0x338625c860a99bf 0x1dc2671c59507a1 0x1dd23b8c90d157a))) (q (q (w 0x2d52486c90d1242 0x2240c449218442 0x1d1a672c0df157b 0x130428d4ce784fe) (w 0x71445644c18dce 0x10840428bbe915b 0x147457b84810942 0x23341f988430a36)) (q (w 0x1d2c4e7863512ba 0x1206316812d0a6a 0x6ea5dfc1db1459 0x13044f34ce98552) (w 0x131a260c95d10a6 0x25744f386dd0a1a 0x1bdc4bc450d90a6 0x12f446f46f788b2)))) (q (q (q (w 0x33b602c814c99d7 0x1afa677c6b915a5 0x21a229bc5390a6e 0xc6a29cc25f0d2a) (w 0xcc4677445588aa 0x4e431884c08d2b 0x7144438b448983 0x2c4e3648b12910f)) (q (w 0x239431a80d708a9 0x33c60ec8bb088ab 0xcc4199838b0365 0xc7c18d4cf38d72) (w 0x96a67bc1bd19eb 0x33dc1da4cf986be 0x3ac3d04cfb84ba 0xa9465747c78f8e))) (q (q (w 0x142e289850a995f 0x1bc442186d70a29 0x142c2a745158df6 0x108428e450b8a2a) (w 0x1d2c4e788cd0a2b 0x1c0a64cfd8a66 0x21443f24cff800a 0x1400381529a03)) (q (w 0x341603781709a07 0x5c2683cbd90015 0x46a684c53d01a2 0x7f418d4d0b819e) (w 0x343e31887d69a1b 0x29ca3fcc7f904bd 0xf9c2b94a73868a 0x3b632b80ec9a23)))))) (q (q (q (q (q (w 0x2fba32bc68504bd 0x279a342c33b0586 0x2146528ad101ca 0x23f647e830a9a27) (w 0x307268ac5b5049d 0x88468a4c1d8ab6 0x10742d44d1580da 0x346615d898e9a2f)) (q (w 0x28268dc0370235 0x115c651443d887a 0x1b2436b8a169947 0x2f3e0e28bce9a3b) (w 0x347e19484e50c3d 0x191a690c2c706fd 0x21fc4bc4047808e 0x14cc29886be9a47))) (q (q (w 0x347425184c49a4b 0xf1c2e2871b0dae 0xf6427284590af2 0x349e479822c878f) (w 0x48a528c38714a1 0xf2c5594d0d9a1a 0x34ae23b86b69a53 0x28862638a210991)) (q (w 0x1cbc35f857d0bfd 0x257468986490a62 0x204510817f01ca 0x20a439a84e5010a) (w 0x14522bec74d114a 0x14cc4ae854d02fa 0x1d2c37888cd0afa 0x1e1a28ac4e51052)))) (q (q (q (w 0xd9412f457d832a 0x1e1e31787aa8e5f 0x61a510c23d0375 0x13944174d138256) (w 0x2240ca8c329a5b 0x2bda697c7af0f16 0x1d5a698c5351116 0x2f6a699c195033a)) (q (w 0x2bdc6974d3583ca 0x34de0ce875c95ef 0x2fba42fc85f0f6d 0x1eca514c0f71452) (w 0x18bc68c41c7838e 0x343e68787b69a33 0x328269cc19512e1 0x1e12650c663038a))) (q (q (w 0x34ee6198af795ee 0x1edc69ec62f0fd1 0x10b401c846a9a7f 0x213a6a0c0a5013e) (w 0x1d5a427c20f0b5e 0x2d4c140875d0256 0x1a1c3288d3a9a87 0x3516044825d0112)) (q (w 0x1d8a3c4c7890f59 0x1f4a3abc7571a62 0x2a6a3c78f1a62 0x4040904d498836) (w 0x1df40d287be9a97 0x67c0cc87749a9b 0x1e84318879a9a9f 0x142e273850a9aa3))))) (q (q (q (q (w 0x143627380df0a1a 0x1dbe0cc81950edd 0x354e672845912d5 0x1d8a6aac3d90fb1) (w 0x1f4a6abc75d196e 0x1ed26acc7b3196e 0x1ed26adc7d50272 0x90c5074d5d89e6)) (q (w 0x13cc3f54d5f9586 0x22457b4d618f06 0x1dce6ae877295ef 0x154a6aecce50f05) (w 0x139c3e74d639796 0xa8c0dd4d658f06 0x35a66b08d629acf 0x1f3a6b5cc690ec1))) (q (q (w 0x11644004d5d9aba 0x1d526b6c54f0aa2 0x1d8a6b7c19d0332 0xa0412e4d7180fe) (w 0x35c63e987631ae2 0x2ec26b9c30d17b5 0xa8c1e24cb5996a 0x1f926bbc1ad1aeb)) (q (w 0x6646a98d798c76 0x2243b38cbc9aa7 0x354e2738d529af7 0x1d1254dc4a91535) (w 0xe6453a47458ab6 0x35f600f893894eb 0x27aa6bfccd91691 0x3606295852d0bda)))) (q (q (q (w 0x283443583131619 0x360e248855b17b6 0xc6c26e80291611 0x6144128d6c9b0b) (w 0x209629381270a5e 0x106c4ed4d879b02 0x361406b80fb1b0e 0x14b26c3cd831342)) (q (w 0xf344ea4825904a 0x362656c850693ab 0x2afa4eac9d510d9 0x5e403680890ece) (w 0xf8c2838a53096e 0x30d426e8b091792 0x17cc0dd830f1286 0xedc6c1849113aa))) (q (q (w 0x12446c34abf8782 0x94431d87cf0c72 0x360e6a981990206 0x2afa6c3c4591065) (w 0x18ec3e783430672 0x354c0cc81031b06 0x2afe6a987ce8687 0xc6c4ed8c2917c9)) (q (w 0x7644f2855b1356 0x360e248833f036a 0x3ec07c8d491049 0x18e46c18d8501ae) (w 0x18ec55f8491067e 0xd0e0cc81030686 0x210c57b88031a5d 0x200e5bc8d6d0df6))))))))) (q (q (q (q (q (q (q (q (w 0x1a412783bd02f1 0xa046ac43bd8746 0x22bc421825d1aae 0x1d9c2a98abf8df6) (w 0x2a146974af78112 0x1bc442186e31a76 0x2de44018d6d0df6 0x1bc46b446e39a1e)) (q (w 0x6b404481870cba 0x2a160bb8179024e 0x2a142a0843b1379 0x26f61d180690446) (w 0x1c4126841d0b55 0x1d9c46540718482 0x10bc03242418112 0x217e42f87d69197))) (q (q (w 0x17c42688d291569 0x2ad62ad84890632 0xb0c0dd80d31379 0x78c0058b95156a) (w 0x18e431d855b17b6 0x35a255ac489092a 0x1f3a413c089104e 0x11cc3718d53156a)) (q (w 0x6641a1863b0c72 0x2ea44bb4ab58206 0x1344413857300da 0x1502694c31d01ae) (w 0x1a42838a850796 0xc442b6800b09b6 0x34c5b28d2903c6 0xc4624a84890672)))) (q (q (q (w 0x6ec18885ed1ae5 0xce41e083bf076e 0x40c23986e3156a 0x6646a983430f9e) (w 0x2f6a188c6390c76 0x28342ad886b0626 0x2a161d18d7690d7 0x2ad618d856d09b9)) (q (w 0x18ec4018a85104d 0xf846c44d298c72 0x35c26e84d7156a 0x233c16181bb1a52) (w 0x156c5b24d2f8c72 0x40c1888d2f10d6 0x6646a983430f9e 0x217a188c6390c76))) (q (q (w 0x2246b486fb1086 0x40c37181bb150a 0x21ae31d86390332 0x36140dd80d71a51) (w 0x2684161886b08e6 0xd0c3e7810304a2 0x21ae18881991aa6 0x5e45d2894f0a81)) (q (w 0x2c0368c610446 0x253e06b80fb104e 0x2be463084df15ed 0x6f40028d030052) (w 0x9444a7831d1266 0x5ba4a7c33901a6 0x17b44de815300e2 0x1b8c0dd80d3129e))))) (q (q (q (q (w 0x40c23984950912 0x6646a983430f9e 0xce418886390c76 0x1c643583b70782) (w 0x9041e7846b014d 0x259c1f184df0a0e 0x2c1c26e84d707a6 0x27542f9830f1612)) (q (w 0x21ac1e083bf00e2 0x40c31d86390622 0x1c60cc8d530f9e 0x9062f684d10ae9) (w 0x154c2b9845112ed 0x1f92188c4df099e 0xf4c226886b88b2 0x1bc4120831109a6))) (q (q (w 0x624331865d1106 0xa9c0338089035a 0x18e4413880313b6 0x3ec06b89ab0c76) (w 0x90619f81d90636 0x2a404f88ef107d 0x200c0d6831180ce 0x7f412f863b041e)) (q (w 0xa9c0da89ab037a 0x6243318897104e 0xdbc3db483f8112 0x12dc4c9494f824e) (w 0x5c406983cd0912 0x19c1e28387129e 0x35b4401852f035a 0x1bc441f82b10c76)))) (q (q (q (w 0x62432f865d0d42 0x209c00582a70112 0x343c06b80fb01f2 0x18e4120833f036e) (w 0x22455f8d68896f 0x10044078bd68cbf 0x197c0d680670152 0x1224005863b0dc6)) (q (w 0x7f40eb81f908e6 0xc6c6c282cd037a 0x90419f84b70632 0x40c3e780710c72) (w 0x1c61a18d530332 0x9063db81390fad 0x17c1d1806902ed 0x4e43ae4343877a))) (q (q (w 0x6240c2807b0ec6 0x28dc04f8766877b 0x524029805916f2 0x7f41dd839b024e) (w 0x26845f986731306 0x18e460b87450016 0x303418c80d70f9e 0x18ec53a8bcd149e)) (q (w 0x3ec00544b78596 0x12dc038465f81f2 0x1c66a9819904a2 0x97225bc4590aa5) (w 0x34f441446e38112 0x209e0448b4a9007 0x2af241fc86b0aa5 0x30e441f494f9086)))))) (q (q (q (q (q (w 0x1bc440187b692cf 0x13cc0cc8803907e 0x1c431d86390fd6 0x26ae435883292ef) (w 0x97a4dec1b719e1 0x29d610789d58112 0x2afe04484591979 0x11c40054af78f96)) (q (w 0x11c615f88e7072e 0x5240c28b7912a1 0x6ec5428a47024e 0x3ec23880d70cbe) (w 0x239e06b8d7b01f2 0xedc18786730cbd 0x291c0dd48e791ce 0x25645818ab492a3))) (q (q (w 0x25440a480610b5a 0x78c00582bf0456 0x2ad618c82c90636 0x210c0c38127148d) (w 0x1f9422c85530df6 0x2ad419c81bb0112 0x25dc31d87cf11ce 0x239e0cc8d5300e2)) (q (w 0x291c11089130015 0x30e615f8ba58376 0x30e44d083391749 0x35c57b80fb01f2) (w 0x15744bb8d530332 0x94431d88e700e2 0x291c2928a4495ef 0x141c24e83cb174b)))) (q (q (q (w 0x6ec01484db0956 0x361415f82c903ce 0x157408189a10636 0x333c5224c3984a2) (w 0x6ec3f28827081e 0x1f3c31c8c390672 0x25dc6a9819915ee 0x18ec47380710aba)) (q (w 0xe6c0d683c48673 0x306c06b896691cf 0x3362522c33f036a 0x20fc378882917c6) (w 0xc6462982c90016 0xcfc0da896701ae 0x25dc19c863b148a 0x3582038c0710332))) (q (q (w 0x1c408183398c72 0x40e11585ac80e3 0x137241fc82911f1 0x20fa47cc4d71822) (w 0x6b40b949778af2 0x117c2308a9a948b 0x20cc4ae88370e6a 0x250241bc5791052)) (q (w 0x1dba267c027099e 0x22fa4a0c1bb0742 0x22fe03d85450502 0xab254dc0710f05) (w 0x2bac1e24af7848e 0x1a144dd4c118356 0x156c2dc81bb0796 0x1d5c1408d469377))))) (q (q (q (q (w 0x30443b380891a8a 0x32a23abc25115ee 0x357c20d87570546 0x2c5ca89bb0496) (w 0x18ec2ad8bdb037a 0x1f923abcbf11082 0x322418d81bd117e 0x18e43ab48bf80f6)) (q (w 0x91c1e247579536 0x2c5ca89bb0496 0x2fc4420863b0ab6 0x2a6c3ab818d1377) (w 0xe9c1e247578c72 0xc6c07b8c1c874f 0x2fc43ab8b9583b2 0x1e246b547579536))) (q (q (w 0x1e1409687ae8f13 0x30e63b38832983b 0x35c4f34c899a7e 0x5cc04d81270236) (w 0x33c0dd4ca982f2 0x2a144ae852f1952 0x26f469f83c51912 0x6ea644c1ab0c76)) (q (w 0x2bac6444ca98746 0x1c43ab8783137a 0x32f631c87ea9913 0x19c04d8cb30235) (w 0x256e077895a9967 0x32cc0bc852f136d 0x2fc469f80cf0fca 0xf14644819d0eda)))) (q (q (q (w 0x1c43c181ab15d6 0x6ec3ab89bd0c76 0x1d5c4de876d150a 0x1db2644cc89033a) (w 0x22fe6998d3f117e 0x2f0c3ab863b1005 0x35c5a44c899912 0x2ede07b8bb69967)) (q (w 0x32ee0ce807b1975 0x18e45f88b951375 0x319c06782d49377 0x2e5607b8bef023e) (w 0x2e543e784e51979 0x26ee26f81ab1376 0xb5401f82eb0241 0x2fbc26d8c6707c2))) (q (q (w 0x1fac27287cf01ee 0x322454d84df17e2 0xb5631c8757137a 0x135c08f84b111bd) (w 0x1faa3abc0f717de 0x2e563e789bd89ca 0x18e416a81af0eae 0x322426f8a9b1376)) (q (w 0x6f46a186e285ab 0x22bc421831b030e 0x154c6bd86fb01ae 0xa40648b208dc7) (w 0x2fbc26d84d70636 0x3dc6c2475781ee 0x1fac1e387de9377 0x1ec2644c6310fca))))))) (q (q (q (q (q (q (w 0x14243d987b5078e 0x1f3c61c8d0f1912 0x8f462885ed1376 0x2bac1e28273055a) (w 0x6ac2e782511342 0x248c26387ce878f 0x153c06b86f10dae 0x360429784730632)) (q (w 0x106c0a1852b0a5a 0x262c0058c391a1e 0x1db21e3c841078e 0x18ec1e38c89833a) (w 0xf1e16a86391536 0x31442f689bb1729 0x2bac1e282ad047a 0x33c60d582511342))) (q (q (w 0x33c468680f71729 0x2a6c0d583c709be 0xf1e31c82d50c76 0x34cc04487670dc5) (w 0x79a371c3c70c76 0x79e26d831b0052 0x1fac27287cf01ee 0x7f45144cf189be)) (q (w 0x3dc26b831b0912 0x1b8c26f8cf1172a 0x18e454d8251078e 0x8f462843c785aa) (w 0x1b8e57583c5055a 0x2ec45f281bd14e9 0x6ac37181b7036a 0x22bc2ae8a9b117e)))) (q (q (q (w 0x18ec1e38d3f0c6a 0x1e2245fc25105aa 0x32ea3c4cd33137a 0x13945f2876b041e) (w 0x6ac37187cf036a 0x22fc26f87570f12 0x214c31a8651115e 0x18ec1e38d3f0aba)) (q (w 0xb5431c8a9b04a2 0x1b8e044825a878f 0x26843abc2c30375 0x2c47983108f13) (w 0x1e244c58037054e 0x18ec54281af1082 0x2f0c4d5431184a2 0xb541e383110c76))) (q (q (w 0xa9c1d348bf9536 0x35021d3c1b7036a 0x924476841b1a0e 0x1f3c27288be9453) (w 0x17b451489bb1a1e 0xf1411f824b0b4e 0x26843c482a30fd6 0x18ec1888841074e)) (q (w 0x6bc31c82d504a2 0x2ec2188c3c71536 0x5ba3c4c9a117a6 0x2f94116805500be) (w 0x2f9245fc3a1019e 0x1e2401b82a71a4e 0x6bc31d8a85117e 0x22bc37148bf8aba))))) (q (q (q (q (w 0x9cc6288635041e 0x26843c482e9078a 0x34fc2ae88bf074e 0x94454d81af0622) (w 0x1e0a16ac3c705aa 0x1c603882d50682 0x1f843c784810fa5 0x87c0a0893c85ab)) (q (w 0xe9e51e800a8623 0xf1e0ec82050ae1 0xd04474839b074d 0x6bc55a87608f13) (w 0xf1406b846509ca 0x91c4f389cf12ba 0x2de416a81bb0496 0x1840a485a919b2))) (q (q (w 0x2c1158951024e 0x23a43a2878908e2 0x18ec1a08bf10c1e 0xb560388cbd1536) (w 0x3364512849b17f9 0x1f3c272896688e3 0x6d460d80d701ee 0x32f4038863b05aa)) (q (w 0x1f3a16aca9b0682 0x1d8641486f119ae 0x1f3a3f0c87304b5 0x22fe61c887389ca) (w 0x1db466b8b130de1 0x28fa4a8c60f0fbe 0x259e1e7841713d6 0xeec40c809f1795)))) (q (q (q (w 0x1394093805300b2 0x35c3e789830ce6 0x21345f781fd0016 0x2a0c5278c0d17e6) (w 0x28a61a088e90596 0x28fe62882210559 0x29d61cd81ab0789 0x30e407b84df03cd)) (q (w 0x79e31d8341117e 0x6d44c5813b17c9 0x23a431d81e7156b 0xb54514855d0682) (w 0x9440388cbd1536 0xe641ba8be483cf 0x18ec1a08c07078a 0xd044d081af0aba))) (q (q (w 0xd0447481e7156a 0x2a6c514855d0c76 0x32f416a825100e2 0x25444dd87ce83cf) (w 0x6ec1108b41174a 0x18ec1a089a1057e 0x28a40f38cd90aba 0x1c465e8a9b05aa)) (q (w 0x23a455a41e784a2 0x25461cc8d7486eb 0x79c15f81af0376 0x28a42ae83751342) (w 0x1c412882d50c76 0x79e54d8341197a 0x34cc0298059013d 0x2fcc0fe8a751306)))))) (q (q (q (q (q (w 0x23a400587451506 0x6341a08a4f181a 0xd045f8878885ab 0x15741ba8a3e8e8b) (w 0x34cc53a863b0e8a 0x2a6c0f382d50682 0x9440388cbd0c1e 0x79c3a28bc28f13)) (q (w 0x26823a2c0711536 0x1c40c6895117ea 0x157431d837504a2 0x79c16a87890e8a) (w 0x32f43078a9b0682 0x102038c07104a2 0x79e04f80a5080a 0x1d62126c24d18ad))) (q (q (w 0xe7463c42d584a2 0x86e149821a86eb 0x2cf2202c0c117d9 0xa9468a4745800e) (w 0x11c600484708eb3 0x318a3c4c2ef17a1 0xe7c3ac49bb8336 0x11c62388d3e8eb3)) (q (w 0x259a514c1951a61 0x65424049678dd6 0x28fe22d844a8903 0x2c0a54dc4650ed9) (w 0x6ea55ac9fd0046 0x2ebc6c24b038486 0x5144af4b138632 0x2e96317875c967b)))) (q (q (q (w 0x2d124b8c0df12e1 0x2f8441f4baf9106 0x63e0c787929763 0x2f9256bc39b15ad) (w 0xb240054bd18496 0x1eb627287ac97a7 0x2f923b0c18d0ec1 0x1e0a5f6c399044e)) (q (w 0x214c328879312e2 0x1df44b8878e97e7 0x2f5403e84ba980f 0x306e3e7876d0f06) (w 0x1f92576c4e515d9 0x25c43c64bb19762 0x1e363e487b10ef6 0x301e3e58c070f65))) (q (q (w 0x1e043da89710f21 0x1ec22a47818f9a 0x25c61e989ee88ab 0x32e2038c0710f31) (w 0x124429349ef836e 0x318e095836e98af 0x31e619f82971961 0x1bc437b86c917b9)) (q (w 0x206237bcd690ece 0x20043e987670272 0x361237bc6f70f66 0x239406b83191496) (w 0x292e3a587270112 0x2f763db8d130f25 0x1f4219fc33f13dd 0x19224f7c7b10c62))))) (q (q (q (q (w 0x3a4072853700f2 0x4ac69c8cdb030e 0x1ed43c8876b09c6 0x25dc3c647918f9a) (w 0x1eca3e6cc070f02 0x13943e54cb98c5e 0x18bc3da47cb8fc6 0x1eb63d687b49977)) (q (w 0x305a381c5af0e05 0x2fc0054cbd8592 0x33c61bf867319b7 0x340e1dd83c317cd) (w 0x2fb41138b630789 0x1c4681855d0c76 0xefc1db8be697db 0x33c25f6c07117da))) (q (q (w 0x293c60681d117d6 0x2fb461682cb109a 0xafc3324bed80e2 0x30b60ef83171962) (w 0xedc5e6821918c9 0x1c45f68c2d077e 0x1d9c6b7883297db 0x8a400580f31756)) (q (w 0xa7431d80c118a2 0x15745f68d3f00e2 0x31961308be4985b 0x1c4148863b0636) (w 0xc5a616cc2d0aba 0x18ec6168c6598ca 0x30b62ae80710522 0x98418d80fb13b5)))) (q (q (q (w 0x31942ae8c510452 0xa4431d855d185a 0xa443ab4c2d80e2 0x14c0054757852e) (w 0x34cc0b98179017e 0xbe4419854d0a5e 0x131c23985f30ece 0x18ec42986dd10fa)) (q (w 0x2f5441a4c6581ae 0x31542fb87e50fbe 0x20d63e784e501fe 0x34cc26388b519ad) (w 0x19453d814308e6 0x106c2d4824d0b72 0x343c41a88410016 0x35c14e83c318ca))) (q (q (w 0x155413181dd0632 0xc5c1308be50376 0x18ec5f68c2d0eae 0x139403882970522) (w 0x158a130c7eb0f9e 0x1ce43fd88010ffa 0x2a8a131c74d1066 0x1f943b68d6117c2)) (q (w 0x124420d88248ff7 0x2fbc6b787fa8ffb 0xa7461682610eae 0x986038863b04e6) (w 0x20ca3abcd3f0ec1 0x137c61c47fb9536 0x18ec563800b18ce 0x6343ab855d1906)))))))) (q (q (q (q (q (q (q (w 0x34fc0388261078a 0x2b1c005480197da 0x1f3c5f987b6904b 0x137c4d548359a7e) (w 0x15941e984db1537 0x6f4189874d0e72 0x1f942bc8835174e 0x6b40d787eb0fbe)) (q (w 0x634038863b1002 0x2fb469f8261078a 0x209660b88249003 0xf140388c830eae) (w 0x20042ae8bed04c2 0x6bc41288348eaf 0x15744008757035a 0x6340388c8317da))) (q (q (w 0x36023abc261078a 0x343c114841b13e2 0x2096031826c9003 0x137c26b85ed158d) (w 0x1d84189818d1066 0x2fb41e2805b1002 0x320c166800b0ece 0x18ec03882610eae)) (q (w 0x11945ea89688ec3 0x1f3c0c684e50eda 0xf143b0831901ae 0x1fac31d87e504c2) (w 0x1ff63fe8d0e9003 0x1ff441acd611065 0x25a60a18a3a8ffb 0x305c00587670ff9)))) (q (q (q (w 0xc6406b880117de 0x320c5f6863b0ec2 0x9841e2818d00e2 0x86c0dd47618eae) (w 0x1ff616682c30016 0x1e343c08821180d 0x1bec37988431016 0x2fc2fb8bb50a9e)) (q (w 0x2eac07f8c550186 0x1ff418c81af0c76 0x1d840d68ba703a2 0x320c1e2818d0eae) (w 0x1e060388bed04c2 0x1e0460b8ac90015 0x1d845d381d10ffa 0x1c41308c830eae))) (q (q (w 0x34fc31d88be84c3 0x194457587908eaf 0x293442986f10ff6 0x1d5c3f187e70f6a) (w 0x1d5e19f8d3f0c76 0xcfc3ab8aeb1a65 0x1d5e038826117da 0x31542d7886f0015)) (q (w 0x272447585f70b7e 0x2f8423285450dea 0x13943f28c830eda 0x9841dc80710c76) (w 0x16a232c7570f9e 0x11943f5454583a2 0x16fe0e881ba88cb 0xe84420800b00b6))))) (q (q (q (q (w 0x11946998d6f0746 0x9841dc8c830eae 0x34fc3fd446580e2 0x2edc3c1475797da) (w 0x1d5c3b0c4df09e6 0x119465a833f0776 0x1f940388bed04c2 0x305a3abc7eb0c76)) (q (w 0x27c45c44781859a 0x20ca3c6cc2904da 0x2fb43b087919a1e 0x74431d87670776) (w 0x320c005878d00b6 0xee423287570f02 0x1d5e3f5807104c2 0xe8407b85bf0635))) (q (q (w 0x1d5c6998d6f0746 0x1196130807108ca 0x18ec3f584e51005 0x26aa2dfc7cf17da) (w 0x1d5e3e784e50c76 0x125c4f189290631 0x2b240058c55059a 0x1d5c3b0cc831a1e)) (q (w 0x9841dc84650b7e 0x16fe3f5807117da 0x3e460b82e91625 0x16fc6418ac90016) (w 0x1c413083b908ca 0x1a140dd42e997da 0x9b402a81e70eaf 0x1e04005821b0116)))) (q (q (q (w 0x16fc5d381d105d2 0x9841dc8c830776 0xdc20f3c46500e2 0x304453e87851862) (w 0x18c02a8039014a 0x9b410788f300be 0xe1c10d808b1282 0xba60ca83bb0772)) (q (w 0x16fe4a0895b0375 0x2c2df83a30f25 0xee4641819505d2 0x34fc0f3846504c2) (w 0xcfe0388bed067e 0x210417b8ca90edd 0xba400545bf98aa 0x1d845d381d10b7e))) (q (q (w 0xee46418bed067e 0x79c232807104c2 0xfa407b86f683cf 0x167429588d716f2) (w 0x34cc2dc83cb0876 0x16402e816f0b52 0x2d74114807700a2 0x31e406b8bed0016)) (q (w 0xa7414883c304e6 0x30433282eb0772 0x77c18b8cb1162a 0x9860f3863b00e2) (w 0x23ac3b68b470fc9 0x1d9c2bb85530dea 0x9c6b78bab11ae 0x9cc1308bf101f6)))))) (q (q (q (q (q (w 0x1c46588b15053a 0x2ec20f3c1e70c76 0xc7c5f6863b1a7e 0x9860f383411756) (w 0x2f3410d8d6f1835 0xba61a08bab0016 0x1f7c3b68b810f05 0x79c18f83410fca)) (q (w 0x1dbc3e6433f8c76 0x125c06380bd18c2 0x17dc32885f3091e 0xee65d58d2d10a6) (w 0x21f43b784b7180d 0x1cf439d8a651086 0x17dc436861d0972 0xee468784970be6))) (q (q (w 0x98417482cd067e 0x1c431d87cf1756 0xd041e0831f17da 0x2ec2130c1e7076e) (w 0x2fb431d8d3f1ac2 0xba60f38341063e 0x86c3b38d6f04c5 0x343c5b28bcd0aaa)) (q (w 0x16c3c681bd061a 0x2fb4038863b0016 0x9840f38341077e 0x12d447c421b85d2) (w 0x2a4c16680f90be6 0x984174821b092a 0x230210dc1e70682 0x11645a2426181f2)))) (q (q (q (w 0x86e10d87ea84c7 0xba66b78bab1835 0x136c24884df0f21 0x2e3452c82e916f6) (w 0x1d9c6b78023000e 0xefc0ee826f011a 0x18ec5f6821b00e2 0x2f3210dc1e70682)) (q (w 0x86c0ef8269043a 0x1c60f383bf00e2 0x24e20d1c1a30ebd 0x24ca0f3c2cb1262) (w 0x29ba10dc2c901f2 0xba607788e90e4a 0xcfe18e80c914b1 0x29ba1a0c0710c79))) (q (q (w 0xb241d343b79262 0xe1c48543a786fe 0xee61c2837f041e 0x244a1e1cbd306fd) (w 0x26a2232c05f0aba 0x14b429584730a5e 0x68e0d18774891f 0x12d606681a90235)) (q (w 0x137c27284d70f9d 0x1bde1148c748b7f 0xe12392c1a902dd 0x1eea3afc2270592) (w 0x15f23b0c7ab0c62 0x67c3de457d833e 0x47c484811a8f0b 0x1ecc31887d28f1b))))) (q (q (q (q (w 0x20fc1c586fc8f23 0x1aac19a8a05065e 0x33cc1da47cd9052 0x1aac04c84630e8e) (w 0xe405040999052 0x3c02344638352 0xbac0bb40478366 0x1fee1668a768fcf)) (q (w 0x744178811706ad 0x1e04549831d0196 0x1e0607c82cd092a 0x1ff641486f11ac5) (w 0x2f5a399c73311e1 0x200624e83cd0956 0xe141c08b551999 0x1574401c0710456))) (q (q (w 0xf5c692486f9306 0x394553854f0c92 0x1ee42728aa501d2 0x21f436e87bd0f82) (w 0x3941eb86b68f73 0xf5e5528aa701d2 0x11446ae81a90149 0x214c32888330ffa)) (q (w 0x1ee43a3827310e6 0x1ee63cc804310a6 0x6ec3dc829b04d9 0x2d541bd838700ae) (w 0x8ac51e89170b5a 0x15741a0807110de 0xd023dcc7d71306 0x11523e0c55d1006)))) (q (q (q (w 0x115613e8733063e 0x12c41cf84ad02ed 0x135c5398bf5093a 0x19c07b81a91266) (w 0x5de00487690efe 0x1e0a399c08b17fd 0x1ff450280a3006e 0x1da641486ab0f8a)) (q (w 0x5dc18f86151495 0x13cc3e284551916 0x28f41c3876909be 0x6ec2e385ad00ae) (w 0x1f041bd85a716aa 0x1ee4628826d0f32 0xd042ae89170456 0xeda02bc98300e2))) (q (q (w 0x86c00541778592 0x1d1c34a83b086f7 0x11ec262838707de 0x14cc3e787e90786) (w 0x1b744ae88330a62 0x21cc41486ab10a6 0x15c1bd87990f8a 0x1d7c00543b780e2)) (q (w 0xed411b83b088ab 0x1aac29987e9170e 0x20a44ae883f105e 0x15c22a83b68b8f) (w 0x18561658ac0876f 0x1f3c174850d0f05 0xedc30a837b0016 0x334a02bc7d700ae))))))) (q (q (q (q (q (q (w 0xfbc23a43b781ae 0x1f6c26484c707ba 0x2459043dd954a 0x1b7429983dd01ae) (w 0x10c429895d1066 0x2c221eec7cf09ca 0x241db83ef9002 0xaf21dbc05707ba)) (q (w 0x13943fe42bd8666 0x14cc04c43dd8f9e 0x1edc3b6885f0a62 0x257441986510f8a) (w 0x3dc6b0809990a6 0x8a439983dd07de 0x15c1a08071076e 0x145442f43b78012))) (q (q (w 0x214c3288cb687bb 0x1edc23ac79907df 0xa6c2a2451580ae 0x8a46288ac68a8b) (w 0x1f3c3428d608d2b 0x8a439987fd09ca 0x14542a288710376 0x2a9a1dbc341076e)) (q (w 0x214c36e87e917aa 0x2c4a2a2c7cf09ca 0x171c3c1831f12b6 0x14cc3ef87c50f9a) (w 0x1c43db895d0a62 0xedc005805701f2 0x16d42e645c78a8a 0xfe419d81bb052a)))) (q (q (q (w 0x33f437e43f98ee6 0xed41d8823706b6 0x18442f082b70f8a 0x20a435584eb0aca) (w 0x1f7c3a687290e72 0x137c26d83d300e2 0xfe43f4831f01f2 0x305c0de81d10ad6)) (q (w 0x136c23980c9067e 0x3e42e384df0b7e 0xedc02b85450016 0x6ea1fcc3410a2a) (w 0xd140d48077195e 0xc6404c885f0676 0x11443e6878301de 0x1944298853316f2))) (q (q (w 0x257441987df0f8a 0x1c400582cd10a6 0xedc1fc87b70682 0x1e04005405780ae) (w 0x1f3c27280568133 0xedc28a83f90132 0x744134405780e2 0x15c3eb43b78536)) (q (w 0xcd4420877880af 0x142c3c143f9863e 0x2c1bd82e90f9e 0x18540f380d71306) (w 0x142e02b8cd91a1e 0xfe43a28b7d167d 0x79c4c1800b05d2 0xb2c1bf83870c2a))))) (q (q (q (q (w 0x142c3dd8cd91a1e 0xf0a02bc07100ae 0x11541bd42e99576 0x2f5426243f997c6) (w 0x1b7429484730a17 0x1f3c4ae88530a5e 0x15c1fc80570a2b 0x21cc5f1837a87f3)) (q (w 0x31d21fcc05707f2 0xfe42a2c455044e 0x35221fcc0570aba 0x15ae294852b0926) (w 0x14542b5852f12b9 0x3524296451580ae 0x137c27287cf04c2 0x1e0c2318bca8ad7))) (q (q (w 0x151c1e889cf08a2 0x14ac48b80550a5e 0x1bac2798a890b5a 0x15ac243800b0836) (w 0x137c27287cf04c2 0x15c1fc855d0a2a 0x3244d643f98682 0x13ce37b800a88c7)) (q (w 0x137c27287cf04c2 0x157402b83f90a2a 0xfec1ff812087f3 0x14ac24b8d488a2b) (w 0x171e02b83f90a52 0x13943e784910ad5 0x14bc02b83f912ba 0x1c6400543f98b8e)))) (q (q (q (w 0x171e69f8529144a 0x32c3c4816b0751 0x32e1648385047e 0x153c37d88431ab9) (w 0x32c0778bab01de 0x2ff41e1837b0016 0x171c29787991a7e 0x32e038805707f2)) (q (w 0x13941e1c6d90a15 0x16b4115837b0f9e 0x14bc06584730a42 0x15c1fc8d3f0b8e) (w 0x15c69f85450aba 0x1032065c55d07f2 0x267a1fcc593127e 0x2c16685f30972))) (q (q (w 0x32c294852d0836 0x14bc1e1450b80ae 0x1f3c20d84e50a56 0x11cc24b84910016) (w 0x12e4436885a8787 0x2f5436b85f30992 0x2c3e786f1059a 0x14bc20d854f0132)) (q (w 0x14a4296856b0a16 0x32c02b80710786 0x2454209837a80af 0x4f45bc895c8133) (w 0x33642ae89150016 0x15c2ae809910e6 0x32e0a3800a8133 0x157402b89150132)))))) (q (q (q (q (q (w 0x157448a80568133 0xf5c23d8ca6859b 0x1f5c29887df0fd2 0x1b743738427030e) (w 0x214c4ae88330ca2 0x2643e78d3f024e 0x31c05f8b0900ae 0xf0e02b82cd0016)) (q (w 0x336c2df80c702a5 0x26402b82cd0786 0xa346528bdc859b 0xccc33481b30d16) (w 0xec404b823105b6 0x2f2c1b88747131e 0x1aac32887c511b6 0x20a442988330f6e))) (q (q (w 0x2c055813f1a7e 0xa362ae8915024e 0x13943e782610015 0xb3448a828d09be) (w 0xd042dd80710132 0x1f7a04cc55d00ae 0x14bc293428d87ba 0x13142a782cd88e6)) (q (w 0x198432e88a50de2 0x31c2fa4333830e 0x2dc454143c3818a 0x19cc47683a9036e) (w 0x2c030805f0282 0x210c14643d78596 0x1f3c68787d70c6a 0x15c03883d70f32)))) (q (q (q (w 0x20ba146c0990b9e 0x5dc2df8d0f1076 0x31c2f985f7017e 0x26402b828d018a) (w 0x86e10d83d682ef 0x1f5c3db8d0f07dd 0x2640bb821b0f32 0x2ae20bbc07100ae)) (q (w 0x86e030805900be 0x6ec2da821d1a2d 0xbcc43681d1079e 0x31c18c831d0be6) (w 0x86c00580c5017e 0x2641a0805702ee 0x2f54044833282ef 0x264a146c7cf09ca))) (q (q (w 0x151c1e683338966 0x16cc14684910a4e 0x18402f81430b52 0x15c09387990016) (w 0xa360bb80990682 0x128c24284270da5 0x13142a7855307ea 0x202c45286f10c32)) (q (w 0x2240c386610cba 0x17dc3cc850917aa 0x17cc2df8b090f9e 0x2ac06280bf018e) (w 0x173c02b8127051a 0x17320bbc1770132 0xa542da881d08a2 0x7441e681bb0b36))))) (q (q (q (q (w 0x17dc18f82f310da 0x17cc18c831d0b7e 0x2c06280bf018e 0x15c04c81770436) (w 0x6943aa40578682 0x67c3e24099834e 0x15e02b807102ef 0x1c420d3c73f0a81)) (q (w 0x23cc68480a50072 0xa8439980670116 0xf5e23f8d2a851b 0x136a177c2ef0629) (w 0x1c55a43dd8052 0x11fe1128384884f 0x142e00481491675 0x2c2a2a2c4d10a59))) (q (q (w 0x9fc44c456b81f2 0x124c44e459390a2 0x184620d85268b8f 0x1cfc4e3892f13d5) (w 0x1a164758c8c8c2b 0x352345cb1f1125 0x1b4e08e812305e2 0x136a36cc90d0f39)) (q (w 0x146a388c023003e 0x1f43b6473f8272 0x1d560cf87ba8e8b 0x19023b4c1930f15) (w 0x3743fa4773865a 0xf342a0477f989e 0x71432b47818796 0x156c21d81a68caf)))) (q (q (q (w 0x234c39f41a7945e 0x1c06089888e7f 0x1b1606086c48f13 0x1e2e0cc80dd1875) (w 0x1e044c984730e7d 0xd64687852f034e 0x11643e9473f8fae 0x343c29789ca8f73)) (q (w 0x1f1439f84df06b2 0x14bc4db8d788f83 0x1cfc26f83591a1e 0xf8c42e473f8f82) (w 0x1f365be895c8f83 0x135c58280c10be9 0x1fd6150826e8fb7 0x28d23fec3310c89))) (q (q (w 0x2640d1480181f6 0xb444048bbc8133 0x200e42b87be8347 0x79a40ec4591a99) (w 0x1e920f3c93907ba 0x1d6a1eec77d064e 0x24e241dc765038a 0x1eaa42bc1e301f6)) (q (w 0x75466e485b833e 0xf9c0f0857490db 0x21c61a78a7490df 0x1eda199c4ad0665) (w 0xe1c5b048bf8e7e 0x230a460c3b104e6 0x1502469c43b085e 0x1e040d388d30666)))))))))) (q (q (q (q (w 0xca449b48d7917e 0x14e4158865491d3 0xca4044819f04be 0x1f7c3d487eb038a) (w 0x10bc2d4820f0f8a 0x22fc19985410876 0x69c46b87990f02 0x1b8a484c63b11f3)) (q (w 0x264c283887104e6 0x16a410785ed0376 0x10ec1998615199e 0x2582486c2c7085e) (w 0x328c2a680e309d6 0x1b3c43e818b0896 0x3412f86870ca2 0xdf4093888f041e))) (q (q (w 0x30ba489c08906fe 0x244c30a890d0aaa 0x1fac5f08459038a 0x15043f287df0f52) (w 0x24243c0852f0666 0x23e43cc839b034e 0x150e46b8543117e 0x24e428381d70ead)) (q (w 0x8ac1bd865f03ce 0x10ec2178ccf0b52 0x69c3c083330a82 0x79e45f88d70a86) (w 0x25e21bdc19b13bd 0x1bc431b87b310b6 0x1cfc2978d0f1052 0x7143d2450783ce)))) (q (q (w 0x21f450345438fb2 0x9fc0e282590d0e 0x1f943e287df0f52 0x1e6431b85a9041e) (w 0x79c297850711a6 0xccc2a0842f0876 0x79c31c8781034e 0x197e45e89788c2b)) (q (w 0x309c6068cbd0275 0x10bc2d48507199e 0x79c19985410876 0x18e430a81a70f02) (w 0x1fe42b141a783ce 0x69e0d387d683cf 0x374283c8a31579 0xa83)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27202970889757340920266758),(35,15717659162145441464860687),(43,1117019163707097209),(45,96768768655499),(56,16644579511),(72,11678122127),(73,8929066404873044705419),(76,105563317993505),(89,34456525915544701768908806),(92,8117414157133615882380),(101,986391133134340230),(118,118477903405421912725274630),(129,124258371461259),(151,12765561280206010277917),(157,102815814008966),(167,119859250954395),(168,3383607),(187,1572897),(193,36572035410388215885144078),(199,10469253145),(209,4381461043096104420541146531512456),(211,133605495619799),(217,222104838832168),(224,31131758528153741401669642),(227,8855274904080005603375),(229,7261830577983853547571568783458310),(243,31435871780638147534438414),(269,132502896468107),(288,14631256091),(294,16108069005),(298,3288653839),(304,986407080079843475),(305,1504264404861640718),(326,4888602985113667842125120987603083),(345,17833685210871661313736710),(350,11806461178465904492561),(352,828762948898177171),(358,120410079993939),(362,1080969473349263407),(372,6936818045462168944774),(375,6973693518111768363158),(378,121508719665298),(392,869297544030822539),(407,11806208973589042167833),(409,1035949424760234184),(412,12953256025),(415,8929174493463661822102),(416,16644964535),(417,584374196584054767858239045771),(426,1116994424628682904),(440,549472143847800858),(442,102816485187731),(445,157234525061137),(457,2250764014361208225820),(467,6936818045460960985222),(475,1085468127255675049),(476,463043377573595008880301309966),(478,86446239720610822038487062),(481,133605830647955),(483,1040455771018895529),(484,216059672625224),(491,34759827421229969580310534),(494,8855256894083166642233),(503,549489186278072352),(508,4888595568657767060404891605606545),(512,118211527385238),(514,103366643605651),(520,3357699280217485934598),(521,1017933375103950986),(530,1616854395612930118),(531,8929206034601757237383),(540,435806883542358030672054009992),(542,66800826302568819349110920),(554,6899906538516784431238),(561,116010826260627),(562,133056343269515),(567,16107839632),(568,133055269396603),(570,783693411479150624),(572,909829940677263514),(575,842270998598467723),(576,63228025888797),(581,118211795427475),(583,66196141802109452939427862),(589,1089992620221554834),(599,134706416476340),(602,55616380669045303061651592),(603,193521630511136),(605,3247018808625516978190),(608,414381199336103968),(615,14564253847),(633,1017933924054220934),(634,36271058496239748084465688),(640,136903761952921),(642,136354006221005),(643,2066283060076048810006),(645,8929210537655118815371),(646,50033617797145),(650,7416487435122425118868),(667,224306613780509),(668,299601136580997818180438376462),(672,2066283060076048810009),(673,8855473083357954695207),(674,8080642289268698595479),(693,8486488680434569994374),(695,8523413684433464967302),(702,12886179873),(705,36271648864101102147436584),(706,36271907132035531643879464),(713,34154552733070276633559054),(734,36876702119267168307052576),(735,115458788237401),(739,990912328974688403),(744,108203399281535828987011110),(747,93696068076206599713513494),(767,113652751966364216383438932),(768,7504793646992721488619139450109992),(773,1103498469489172659),(776,120960977617035),(793,1751967882663379002),(794,3539066),(799,213856219643910),(800,571996609764109550677930729494),(801,216055242899462),(802,213308745809960),(803,222652312666118),(804,224851335921670),(805,224853617901608),(806,1508763056686546982),(807,34156139261156903793066016),(808,3514655),(809,3547451),(810,91583030719768198914506766),(811,4501469454986473979918),(812,1292558934397468686),(813,3547421),(814,3383583),(815,166583595663392),(818,106114953126063),(819,2351226),(820,216057524879400),(821,218256548134952),(822,66497856824778177679360139),(823,8195009592381048160960178007932968),(824,3186983),(825,103366643826827),(826,3186987),(829,3431499767861029175324),(831,157233853964302),(834,1914091971019284497),(836,34155991687194967395319822),(837,73450766923757856256327884),(839,103916399558813),(840,1589801458478759958),(842,15168037003),(845,3547447),(846,3350841),(847,3383611),(848,3416379),(849,13872496542762075086873),(850,8043694750228364476572),(852,5905793041),(855,986406529451647123),(857,3547457),(858,3318091),(859,3099395317538511470598),(860,222656742391880),(861,47833453641753),(862,1544791853705740358),(863,224306009833544),(865,100948626730101158072352838),(866,102266997989527),(868,3383631),(870,360328654267564046),(871,3514703),(873,534854175943384603354314457224),(875,3383639),(876,9150449851754151936057),(878,3514711),(880,13557440685),(881,166029477404714),(882,2842911),(883,3514715),(885,132506319544525),(887,11806208973589243494429),(891,124259512213643),(892,986403780672577675),(894,36573880323514957748928556),(897,71633024244758429632692294),(898,2941263),(899,3481959),(904,118761685377159),(908,1035943925054292115),(911,19647258430258388293386262),(912,360326455244308497),(913,1099011914909311159),(914,56825306493165181198278796),(915,3416435),(916,3449203),(919,91276076326414622486913038),(920,1360184397399375886),(921,1085463728873414795),(923,4464634533977927385120),(924,3449191),(928,133605831123122),(929,333304857480085518),(930,1179663),(931,549474892694028320),(932,396360752640032782),(933,3407994),(934,3440762),(935,3473530),(936,549487538889867286),(937,15090724729618744713230),(938,119859653066785),(940,1085470326144606353),(943,842273747377537171),(944,981890284366291008),(947,16107307089),(948,981870486714064929),(951,10470228001),(952,1116992773347090489),(953,571996609764109550677863374870),(955,117659959230487),(959,2398346975798601400345),(960,14832845001),(962,126456722931745),(963,864793391291850816),(964,69521204589670402100715667),(965,508957339119116313),(966,455612715245090992391564951686),(968,1080983769819603056),(970,183626025746502),(971,4501550525277861707808),(975,549465545972727846),(982,1117010367815032890),(988,131956025802833),(992,968386083560824967),(995,981902378725490711),(997,1117024663345430617),(998,74961444281137365940650016),(1005,73450582442805770187129014),(1008,1771099123350495248398),(1011,66497856869826268782346380),(1014,14832836817),(1015,1360113478899417105),(1016,3383655),(1017,2629919),(1018,1085463728604979342),(1019,549489738181656602),(1021,1094498968963309715),(1022,14315218372491477352488),(1023,13208413754460270542886),(1024,972895730502393991),(1025,8855301932278463569979),(1026,2941215),(1027,1292568830941724704),(1028,837771247731761298),(1029,3449209),(1030,299615645461891771489036132384),(1031,1117012018828288152),(1032,133606233923782),(1033,119311441690777),(1034,3383599),(1035,3088671),(1036,396360749821411350),(1037,36574175471417936736157721),(1038,1080969473886396449),(1039,193519952724033),(1040,13872496542763753201752),(1041,1035947773545725979),(1042,914327493124669579),(1043,508955141370929184),(1044,3383418),(1045,121510196510876),(1046,549487538889867319),(1047,549505682778030136),(1048,2891898),(1049,67076115529760),(1050,1116976278659530784),(1051,36876702123784514380169248),(1052,1445681871819456526),(1053,8486322008206566809616),(1054,9150666051479267770566),(1055,549505681972723768),(1056,1094475876802961555),(1057,3547423),(1058,911160443089511307411196608584),(1059,490934144315260968),(1060,102816082608270),(1061,11142297321521979711530),(1062,1094477526137757846),(1063,71635164107590728847581198),(1064,11806425149669892284448),(1065,3506298),(1066,2482463),(1067,8966158069546815512711),(1068,792347517355601883927392223264),(1070,968386083359498375),(1071,1288149352677900302),(1072,111225640025567413313937456),(1073,124523824041323385426673696),(1074,1044962120431952007),(1075,1094477525801844870),(1076,11437526296992653131814),(1077,1966161),(1078,1121523314097250473),(1079,1040455773166362759),(1080,7121285482350571135129),(1081,14362288217),(1082,2629947),(1083,9150666051479267631279),(1084,2398346971950310670350),(1085,103914385440826),(1086,3514721),(1087,2892097),(1088,3394561233270834855965),(1089,3481935),(1090,93693927983656080322551830),(1091,31133049948863736691679246),(1092,3449143),(1093,157786093256736),(1094,10588980570453130428442),(1095,102814874558598),(1096,3210111812980367835146),(1097,1094495120471548102),(1098,3394597262067920928800),(1099,3481903),(1100,1445681871819423758),(1101,36574286084320138514333728),(1102,990912328639144083),(1103,19647073926779507122053142),(1104,1292563332980850710),(1106,3449175),(1107,2810143),(1108,3247018808625516986390),(1109,2547999),(1110,4501469454986541129742),(1111,3547439),(1112,1040432131183337622),(1113,1117010367546597430),(1114,2892119),(1115,106114953125934),(1116,106114751733806),(1117,213310893555784),(1120,792338148881836433322239467552),(1121,129755929600175),(1122,98416693690502),(1123,133606502359210),(1124,19647258394225192422604814),(1125,66800715464475091397607563),(1126,3416411),(1127,133606166642866),(1128,136904834941030),(1130,2744607),(1132,1040432130981970062),(1133,85766269542459),(1134,2398328957551801188366),(1135,116560246309013),(1136,66196252509633430609363084),(1137,1771099121151471960078),(1138,67072356958222),(1139,7121285486749087408273),(1140,1042418959786412277015595376678),(1141,3481969),(1142,13557538989),(1143,131957301846188),(1144,11806208971939372072977),(1145,6494024117452704669832),(1146,8486484158686758821927),(1147,3039543),(1149,102816753819802),(1150,16624574905800796888285198),(1151,136355885252797),(1152,1918659564040838266886),(1153,1693419988129865753),(1154,1612380482732572742),(1155,977380085656101010),(1157,19647258394225192691040270),(1159,972895731106103367),(1160,13208332681418425950255),(1162,15167873163),(1163,15167774859),(1164,103915594293390),(1165,11585073225236054728730),(1166,62870599741574576577020040),(1167,11437445227251558137903),(1168,132506319282349),(1169,1094495120404332698),(1170,118211594215559),(1171,995413729243398294),(1173,8855301946026721869968),(1174,8080646800015419990166),(1178,58337054090517623562469515),(1180,1094477526070509718),(1181,1094477526070542490),(1182,869297544030929050),(1185,1094495120471548054),(1186,549474892425592864),(1187,1094498968963555482),(1188,1585317652208025625),(1189,118211594494102),(1190,1292581477406097430),(1191,238047421792278),(1192,7121285486748886106257),(1193,120410617782426),(1194,1288077324331466777),(1195,1094498968359362743),(1196,133056142303399),(1198,67076384030752),(1199,869297544366366874),(1201,134156727935186),(1202,2066283061724913516558),(1203,1089995369336193229),(1204,1094495120403964043),(1205,157785824821280),(1206,396360749821411342),(1207,186368428949510),(1208,118761684787223),(1209,100615380738099),(1210,7933050323380293140618),(1211,4501550551669362327608),(1212,193521630543904),(1213,396360752640344096),(1214,102815746965565),(1215,1292563883072307222),(1216,202317723697256),(1218,193522167259168),(1219,50031738748950),(1221,100616656593031),(1222,55616491349509745386070151),(1223,549472143847866394),(1224,549471593488007194),(1225,1035946675981140168),(1226,549469944556175382),(1227,118761685926023),(1228,1396163716999209010),(1229,1950088878576943126),(1230,109413756493959),(1232,8486331036855090659496),(1233,193520221159489),(1234,1288077325875019802),(1235,824256049930616982),(1239,1040455771153162409),(1240,1121523315976364201),(1241,1121529913046130869),(1242,67076384030800),(1243,67077793349720),(1244,1094502268303753416),(1245,292764765258956817),(1246,16643727447),(1247,1080992019110232231),(1248,1558296054712582203),(1249,3394597274163891191830),(1250,120960977617101),(1251,1117026313418997970),(1252,4464634540574997348384),(1254,414375151149514766),(1255,67076383965216),(1256,129757540466892),(1257,101167352135719),(1258,166029410254886),(1259,1697892797673570336),(1260,1504264404861640778),(1261,98416425255046),(1262,7969961829223145488518),(1263,157232310468625),(1264,96718234826095207838384153),(1265,136355885326525),(1266,1040449725516931207),(1267,67072356990998),(1268,549474892694093856),(1269,131956563747018),(1270,1094506666350182602),(1271,1035947773545898086),(1272,792729753094414482),(1273,3357699280767241740306),(1274,33853797224871843798024232),(1275,1094495670428696791),(1276,120410079993883),(1277,120960976576587),(1278,118211594018951),(1279,14462706768234112671750),(1280,931039717331005828323848421448),(1281,28723535963),(1284,599232500292505206097327055048),(1285,1094507216106086601),(1286,1117026313754542290),(1287,133606502359242),(1288,1044962121573015718),(1289,183624683593798),(1290,15090940898555117887506),(1291,6937411062853300212682059015684176),(1292,869298643475431581),(1293,12323911278598405324870),(1294,62871706699349633019265160),(1295,118207567044679),(1296,98967926169768),(1297,3394597262067920994336),(1298,120960977428619),(1299,70124486732194071539032209),(1300,50033148010510),(1301,1040455772226904199),(1302,127008761258150),(1304,1040450275608019079),(1305,8929066404872709161106),(1307,414375148330893334),(1308,93696289446160275668918294),(1310,103366643654795),(1311,183623408033806),(1312,1540287703315832914),(1313,1540347076943732806),(1314,66498041368780108440174737),(1315,106115422855322),(1316,8929264583050610270409),(1318,27716902971),(1319,1094477526137757862),(1320,11585406552635603378226),(1321,121510733349021),(1322,826972057088732343382844178502),(1323,8560329705972183711912),(1324,8929061901822569136274),(1325,120410751983816),(1326,1540294300318351379),(1327,136903762043084),(1328,8338851670303486361755),(1329,1040450275608289415),(1330,1094495670428213395),(1331,8929070911221921120426),(1332,47834125090841),(1333,3320756248072293531654),(1334,846851936420352986765767344204),(1336,134706416558269),(1338,7121285486749087408281),(1340,1288059731944095769),(1341,130306826453197),(1342,986403230916870298),(1343,1094478076094898330),(1344,53199119357155448965939336),(1346,869295894763380881),(1347,195166803951656),(1348,1017924578943811722),(1349,33851841631294956146851856),(1350,986399382491603098),(1351,34155253821948813988233265),(1352,1288077325875019790),(1353,1094493471136735379),(1354,1121529913046376658),(1355,851282596369686674),(1356,1094477525197996179),(1357,131955958956064),(1358,508966138500808736),(1359,1585333595127021600),(1360,1089990971155439762),(1362,12618090910408166268950),(1363,12618090910408166268998),(1364,13577348635934461657136),(1365,2066283061724913541134),(1366,4169432583403485921312),(1367,544759208448090440205664985228),(1368,111611974123661),(1369,9150679567226287751366),(1371,116009685147786),(1374,157233317150742),(1375,508955139558866966),(1376,102816284008602),(1377,133606166577322),(1378,869290946491195534),(1380,96768768483467),(1381,544986136809275417),(1382,224854087524358),(1383,1747432393037717551),(1384,222657211752454),(1385,1819489987075645487),(1386,102816485294234),(1387,986394433816969373),(1388,133605831155925),(1389,103366643802266),(1390,133606166700245),(1391,124807925784691),(1392,120960977551507),(1393,1094478076094881962),(1394,1017933376177651850),(1395,124258371461295),(1396,1094478076094660755),(1397,106115557032093),(1398,15532703509397612847191),(1399,1121529913046163637),(1400,1040428282691272873),(1401,103366643761299),(1402,106115288629401),(1403,8855504605810728960144),(1404,972895730300936330),(1405,8523382168583801094294),(1406,864795044317855900),(1407,864795044317896860),(1408,6899906535768877908119),(1409,130304208887976),(1410,8966135548799832473746),(1411,1035946125889290383),(1412,1035946125889290374),(1414,1094498968963571890),(1415,73450582456316567458594962),(1416,18438037404183536125165574),(1418,1040432681274695830),(1419,58337496812368794716569736),(1420,73147133372170714242826386),(1421,131957301944492),(1422,1040450824424702118),(1423,1040449725651321031),(1425,164380478373928),(1426,15385134060407697850418),(1427,9150620988537844391975),(1428,11437499272096421175334),(1429,128107534688406),(1430,1594328697606103079),(1431,1017933926067683482),(1432,1080988167933608090),(1433,127008760782983),(1434,1040450275608436886),(1435,118210788769881),(1436,1040455769877831815),(1438,986394433817034909),(1440,15168282794),(1441,56220363783318729667117082),(1442,1504258906229702670),(1444,67073363673110),(1445,508955141370806286),(1446,1540279456911474743),(1447,62871706577752443885592712),(1448,12886081569),(1449,1080966175620202523),(1450,132506319167658),(1451,3209985700644520198158),(1452,183626025746446),(1453,4169432591650293104678),(1454,96218408665227),(1455,85221816000646),(1456,846779546095444138),(1457,131956563386538),(1458,1117026313418776754),(1459,986399381686542483),(1460,1040455773099180166),(1461,133606166544550),(1462,1035945574924869696),(1463,133606233923750),(1464,102816753819818),(1465,101716571013289),(1466,995415378779332754),(1467,842269349196808334),(1468,14631010397),(1470,1117012564556595289),(1471,9150634525731381903510),(1473,8966153565944704819334),(1474,968374537145409671),(1477,3394592766715301666838),(1479,132504708554922),(1480,132506319184045),(1481,120960977182859),(1482,16644751449),(1483,65289410570967669760229521),(1484,65289410719586457463455889),(1485,132505379938449),(1486,133606166700233),(1487,1121523315976298665),(1488,136905104130220),(1489,1121524412602171542),(1490,837748703783444496),(1492,1117024664621293736),(1493,136353804386393),(1494,1914087023150120998),(1495,1914086472320417806),(1497,128104850071694),(1500,131953609809974),(1501,918845935957803149),(1502,65288783476248604570755208),(1503,1040455772226789511),(1504,132504708571309),(1505,1277985),(1506,1117026313418735794),(1507,73146875099735434166681735),(1508,102265051635847),(1509,1179729),(1511,13208337187767973240879),(1512,1080994217864962218),(1513,842273747645841542),(1514,15435751495),(1516,101167351849095),(1517,9150666051479267508390),(1518,1288131758478589966),(1519,96768768712870),(1520,136354877808745),(1521,126458535567499),(1523,103366643810479),(1524,981870491076845706),(1525,106115557187752),(1528,1040432681274515591),(1530,842273747646120104),(1531,1099011914909573335),(1532,1094495120471548039),(1533,990912328102273181),(1534,120410617634955),(1535,1085463728873414798),(1536,8929305122042379845786),(1537,6899906535768945041562),(1538,842269348726972551),(1540,1094478076094898346),(1541,842270998262898835),(1542,1094477526137757831),(1543,6899911046515666509959),(1545,102815746203699),(1546,1017916331868340363),(1548,1040432681274720431),(1550,981886983817609243),(1551,1040437628540108969),(1552,8080516174183870578843),(1553,11437499272096421175318),(1554,842274846889312426),(1556,1094495120404078731),(1557,50031738748942),(1560,119857236893723),(1561,10552519480646496944142),(1562,1094495120403939478),(1563,1094502817254269129),(1565,508957338582122518),(1566,183623408468015),(1567,1504258906229653551),(1568,1396163716999208998),(1569,6125438744705404038538038238920710),(1570,1292580925502537766),(1571,1094498966815842487),(1572,8966104026351287001223),(1573,11806425149670160719904),(1574,132505849667754),(1576,15168053418),(1577,6899911046515666370695),(1578,1099011912090706067),(1579,1094495670428688586),(1580,1819518574713471015),(1581,118207768879242),(1582,216198623187435542),(1583,136355885498585),(1584,539805937133561809179447034001),(1585,11585104750433446281245),(1587,118761685672083),(1588,1288055334098911249),(1589,15168258091),(1590,16644964417),(1591,227056735043598),(1592,131956563468463),(1593,1094498968963342483),(1595,6863017558368784269427),(1597,10847144907794660253719),(1598,74962256293718159898493070),(1599,1842038771873669164),(1600,1094495670428459155),(1602,869297544165146785),(1603,213858971246598),(1604,1179681),(1605,67074571862072),(1607,8966135553199758000274),(1608,1035927981732978822),(1609,96768768655375),(1610,213858702778378),(1611,792729752825872427),(1612,1292568831210217497),(1613,792729752825061391),(1614,767614100285683728870908674075),(1615,2176950012070290743302),(1616,10588894999310626013198),(1621,1292559484488859662),(1622,1094501717406695558),(1623,72845455256526777952116878),(1624,1040432681274704047),(1625,83021315563552),(1628,1080966173405634672),(1629,1116994970424639603),(1630,968376736571383955),(1631,7084391996402779259034),(1632,1734183115005916004366),(1633,3209985700644520198170),(1634,13208332681419566800943),(1635,14314966166514163875880),(1636,7084391993653597536410),(1637,47833655017494),(1639,112713499369645),(1640,120410282090669),(1641,95665699160086),(1642,1819486138248028170),(1643,1585403417940647968),(1644,16242131067),(1647,1067458677488115868),(1648,1103503417291497651),(1649,1121524414548639913),(1650,1288077325338148889),(1651,4501514496481178279968),(1652,1085466478122467473),(1653,134702188167317),(1654,981870491076804751),(1655,25390246441301327309316143),(1658,100616455241785),(1659,100615380738087),(1660,91276150149420264703877134),(1661,6491118844266153468700924303376398),(1662,549489187485909018),(1663,119857237680263),(1664,11806997106822568337440),(1666,66498483964537087903039633),(1669,55617266144289887205113992),(1671,14631256187),(1672,1044962121572728967),(1673,1288061931168702478),(1676,517946946456313882),(1677,55616823422429918951276689),(1678,1022572930636017775533137494096),(1679,13872496536164938293303),(1680,1094478076094881946),(1681,176479200313376),(1689,10470162465),(1690,614090803558139169737283010694),(1691,102264245534753),(1695,16241868923),(1700,120410147537030),(1701,4381530368342877960578152063369350),(1703,12886147105),(1704,981886985562972214),(1706,1080990361923018823),(1709,1117012566838542363),(1711,133606166577325),(1712,16644243545),(1714,14362542169),(1715,869293696008650897),(1718,12987624852550708854816),(1719,10201727009),(1720,91282754799923772919242790),(1726,8965959893569615552647),(1727,1089990959745466390),(1728,8966198604143491702938),(1731,67077793316896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a30ac8c10769 0x7142a0473f8342 0x29fc02f8c088eaf 0x216e3f98c4a8ff3) (w 0x69c4c983331411 0x2c00f82709147 0x1e6245ec2c90626 0x1af426248bf84da)) (q (w 0x23060e288fc8d7b 0x132a469c0890975 0xf6426548d7914e 0x242601081e891f3) (w 0x622486c1c518b9 0x7c213491380fa 0x24a64b8844c884f 0x1afa497c06702e1))) (q (q (w 0x1132498c4ed09e2 0x32c43cc493387a6 0xec418f8273126f 0x2f7a49fc3b31896) (w 0x1fcc0c349418526 0x154421585c292b7 0x117e22f86f10e36 0x15424b0c0890899)) (q (w 0x12ba4b8c4530a66 0xbb618c84d705da 0x2d624c1c42d08d5 0x364324498991aa) (w 0x26a60a28c02933f 0x154a4d5ccab0311 0x2d435b49ad8de2 0x7c458849cb8946)))) (q (q (q (w 0x96c057804b0026 0x22bc0c4818704ba 0x289a502c2df1086 0x281e0ec858b068a) (w 0x1c6600387191611 0xeca2c1c1f70b05 0x281635983b5140a 0x33ea504ccf704b9)) (q (w 0x18aa513c6b3115e 0x26fc18d42ed85da 0xd2426d82ed07fa 0x2240c542ed89fe) (w 0x26fe429865107fb 0x1fb40924a2f81ae 0x23bc2d44a3582e2 0x199e333818a9477))) (q (q (w 0x292e08e87ed0151 0x2a2537c4370b51 0x12da08ac171022a 0x1672539c6b110fa) (w 0x14844f54a77836e 0x19844448c409507 0x1fbe14087ee9547 0x104a55ac2c91815)) (q (w 0x7c4244ab98aba 0xc640ee8bd29577 0x77c2ba4ac78636 0x18b423d87f69617) (w 0x2c4646b818a8fef 0x6ea589c01d0145 0x299a590c353069a 0x1dc436c4b3b96e2))))) (q (q (q (q (w 0x2cfe15d830a8db3 0x146a5a3c8490f31 0x10b44e84b7b88f6 0x14bc2a84b818b4a) (w 0x3740cb889e970f 0x1dfe0cb877e913f 0x21825c4c8eb0e9d 0x21863a7894511d6)) (q (w 0x1d2a5c6c6dd0995 0x111c2654b25964a 0x61a223c51f0316 0x119c0544807900e) (w 0xe6c1c0446780de 0x2ec65ce89b8974f 0x8641cc829116c1 0x2144044883896c3))) (q (q (w 0x2424134483984fe 0x840f5490984da 0x227e13f889e83d7 0x18525dac0c905a5) (w 0x7d44fa4615844e 0x27d620b8bfa83eb 0x1ada42cc8590f75 0x270405884a10092)) (q (w 0x3c3738cfd025e 0x279c4298651030e 0x273c4ae83f30256 0x138427186be8163) (w 0xfce1ec8750825f 0xec414182870ff9 0x64c37746b78766 0x2ede2ae8c149383)))) (q (q (q (w 0x16c138808b055d 0x16445e4bcd844a 0x1eea45ec31304e2 0xca43d547698ed2) (w 0x1da442c4bd78f6a 0x4e43d947698f5e 0x18e403848598fa6 0x266e4cd863480e3)) (q (w 0x2bc25f2c2bb1321 0x12842424bed8536 0x6ca5f7c4c90996 0x327c0c34bf38712) (w 0x39c19083250716 0x23944a287471086 0xe243224bfb8c6a 0x301e0c08c9506de))) (q (q (w 0x279c4ca8c87198d 0x18d432982b3180e 0x302e0418087180f 0xed45fd838b064a) (w 0x2fee41486ab0766 0x30463f083631215 0xd841b5895b0765 0x9fc1b0c0891822)) (q (w 0x28762168a1c9823 0x1e2a499c93309b5 0xd40904c158a5e 0x306e2928996982f) (w 0x1f025cbc1a9172d 0x143c22547c18796 0x281437d4c278aa2 0x30b6044827f12f2)))))) (q (q (q (q (q (w 0x89c13681f91091 0x16462c8840c985f 0xa640458af11571 0x33b255ccc2f044e) (w 0x65c5554c39818a 0x83c3f04aab864e 0x313e1dc837d024e 0x61a632c13d02dd)) (q (w 0x313c093838710b6 0x206a42dc27f0772 0x2264478481b88b2 0x27e244cc27d00f6) (w 0xafc18c48f1881e 0x6bc05449f98676 0x3ac46b8a90989f 0x14ac415852c91af))) (q (q (w 0x9f4054876c9057 0xb2c5db4c7584e6 0xf3c2dc4bb78626 0x133c31585a90c16) (w 0xedc5db886d0b1e 0x174112830f036a 0x16c1228bcc976f 0x2edc31b831305d2)) (q (w 0xba60388059003e 0x9a45dbc2950375 0x234a5e6c2bf076e 0x1dea63cc3d90332) (w 0x2f544694c838332 0x234e6b287cf0f06 0x1f443e4850d0ef5 0x1e0c2738abe8a1b)))) (q (q (q (w 0x18dc3e78d4f0fca 0x3ec07980d70c72 0xc4c5a3477b97a6 0x1dec5e9830f17b2) (w 0x1f262198bba8ef7 0x1f123e8c42d14dd 0x16a2537c7e504fe 0x235461e4bbb8832)) (q (w 0x336465948d5957a 0x1dec15f84af0c22 0x24ba257c2cb19c2 0x6342be8b510282) (w 0x8941748270925f 0x3002112c77b0626 0xba631584cf0ae6 0x1e6406b852b1afd))) (q (q (w 0x35c66c88e497b3 0x18ac6718c02991b 0x1be4285853d099a 0x1dc5ec8c8d0a7e) (w 0x2bf2285c05900ba 0xb2c257850b11da 0x17431c8799061e 0x1dec02c8381044a)) (q (w 0x424305862a8a17 0x18aa37cc30f01a2 0x3fc06984bd09ee 0xc3c15f82c90df2) (w 0x3002069c77b000a 0x24bc0698c030b1e 0x1dec02c86370596 0x34e31c850b0afa))))) (q (q (q (q (w 0x2a3409288a301fd 0x300c2ca858f0416 0xba41c082f50c4e 0x6342be80d314e2) (w 0x17402c83810a16 0xc4c18782c90596 0x18e431b877b000a 0x15742328b3081a7)) (q (w 0x24ba07fc4cf0ae6 0x338430584af097a 0x18e411287990ef6 0x82c102809e857f) (w 0x2d440a08c0300ce 0x2f8a164c18d0afa 0x1e646018d7f0b1e 0x112a174c6390592))) (q (q (w 0x2244a786d10ece 0x100e201898288cb 0x294051810b0361 0x19420784650806) (w 0xba457f8afd0492 0x18dc06b82cb0702 0x34c16482250f32 0x279a085c77b0c72)) (q (w 0x42c093814919b2 0x1dec06b82cb0592 0x18aa069c0d30c72 0xc3c16580d301fe) (w 0xafc31b877b0626 0x63404f8b5081a7 0x1dec11580d281ff 0x8ac48a8b3081a7)))) (q (q (q (w 0x89613f89448217 0xf0a15fc2270b4d 0xfd42c142c98ab6 0x7ec47d81ba85d3) (w 0x139c07084c883f7 0xc4e069831a861f 0xfd601480271271 0x7ea201c0211af9)) (q (w 0x1f1211fc93b047e 0x2a232c95b0762 0x8fc53f44af880a 0x8fe1658319063a) (w 0x133e1a48501182d 0x216a1bbc3771841 0x13942a744f78112 0x16560448a048a17))) (q (q (w 0x290a189c313062d 0xd1418a460b87b2 0x200237cc0f303ae 0xc4a3bdc3d114be) (w 0x174242dc1d7068e 0x48a2e8c8210af2 0xd3c1e24821920e 0x15aa451c1af054e)) (q (w 0xaa4503456b800e 0x12be3fc84ae920f 0xcca0cdc19b1131 0x3243c44333879a) (w 0x1fe61bc88bc8f13 0xa321fcc3cd07f1 0x67c616428d8352 0x1436641850c9133))))))) (q (q (q (q (q (q (w 0x15a45ec22704d9 0x11a41fc40578c1e 0x1c6607c871887f3 0xa32267c0f3099d) (w 0x3dc176428d8286 0x24be27f8bf885db 0x11fa4a7c0890f31 0x56406a447f8292)) (q (w 0x260e4c4818892b7 0xcc44c4c27503e9 0x21fe43f850a940f 0x310247cc0eb11f1) (w 0x9cc6494a4384aa 0x5660ac812094ff 0xa3e335868d051d 0x2d120e8c1d10f31))) (q (q (w 0x1582326c3d90c9a 0x25ea346c7f117aa 0x1b940c34bd989ce 0x16e44e8451b8a36) (w 0x27465b1826c8dcb 0x2d8e3bc80dd0f41 0x1fac3c189030f51 0x53c02981789207)) (q (w 0x6643e6414f82a6 0x223461947798ef2 0x87448447cd9862 0x30cc60e8186911b) (w 0x125416785f49803 0x269e0fc89a6985b 0x23a619c05902a5 0x273a646c0070012)))) (q (q (q (w 0x2ca649c19d08b6 0x5d42be40b385b6 0xa2c43042db831a 0x32960cf87c29947) (w 0x2c25ebcbd70f35 0x20c46b640b18a6a 0x22416a87e09063 0x12d607884b4994f)) (q (w 0x32a6289850f0d99 0x1eda40dc32d1035 0x7143d448db91b6 0x53c0b94cab8fbe) (w 0xa6e14d8bb6829f 0x126e295849b0a59 0x2c0e2d28b030b59 0x1ffe22687050ffd))) (q (q (w 0xdce1b982bb0fd1 0x2e2a5dbc0eb0f45 0x33143d440e181c2 0x1f7c5ea86bc9717) (w 0x153c40e854c8d7b 0x2a0e54185ee903b 0x32ce06b81230eed 0x32cc0b181210eed)) (q (w 0x17b426580d70632 0x6a43c1416388e6 0x6342a889490ece 0x6943ce4cb38f9e) (w 0x68a65ac30f1292 0x32d43c181250176 0x3cc6a48d808347 0x57e092812302be))))) (q (q (q (q (w 0x57c3c184e71039 0x17cc65981a318aa 0x1c2437886dd02c6 0x2a0c2aa85610d1a) (w 0x18dc29786390a8e 0x101c2bb83cd0796 0x1f3c5ea87df0816 0x16346878d3f186e)) (q (w 0x1b5c06f84c882bf 0x18840af41638de2 0x156c2b087de82bf 0x11643df41a38aaa) (w 0x1f3c27d88928c43 0x34fc1e9881117aa 0x3244136468d9a1e 0x1dc044879904e2))) (q (q (w 0x1b2437889a29507 0x1f943e28459089a 0xed418081849347 0x159c2968255024e) (w 0x103c4f585550bce 0x210c36487f10f2a 0x25e437d86f10d66 0x14bc3f287c5033e)) (q (w 0x22d44a44c379a1e 0x14543c18d4f061e 0x2c2fa89db0176 0xf943e7841b0a42) (w 0x2044345855b13da 0x18e44d18c370fbe 0x18dc2978d3f0c56 0x1a341e683cb1a1e)))) (q (q (q (w 0x21ac07043e582be 0x140c27d87830f9e 0x1a3431b852f07ca 0x58c3e740e182be) (w 0x140c27d881d0f06 0x159a0b1c07109be 0x27ac2aa85e913a6 0x1b243f88795081e)) (q (w 0x11640cf85510de2 0x14bc69f87e50f8a 0x35221f2c0710c6e 0x156c4f68a2b0ff6) (w 0x58c31583e50fbe 0x343c31b852f1a7e 0x1ea40af868d0796 0xb8432240e181c2))) (q (q (w 0x21c0ab80ad0c7e 0x2f7409581850106 0x210c32d83b10f26 0xa2414286fb0d66) (w 0x68446d888112f2 0x294c3c986390f8a 0x11640708d0f0a5e 0x2b63db86370fca)) (q (w 0x68446d8d230761 0x1f9429786390f8a 0xc7c52987930c6e 0x1f12056cd0f015a) (w 0x6643c141578c72 0x58e0bb835102bf 0x1ea406c83490f05 0x20c0438c950c8e)))))) (q (q (q (q (q (w 0x6cc3228187146e 0xd8c1c4838b0512 0x116418f83b1076a 0x25e437d88430d66) (w 0x14bc3f2816302ae 0x2b605680e10c6e 0xf4c5ea88930f9d 0x2b43db40d99a1e)) (q (w 0x38622c87b2815b 0x11640b1c6370fc9 0x1f940bb84b68343 0x1b5c37886390c6e) (w 0x149c23987df1482 0xb8668780ad082e 0x140c17086271371 0x137c27f87cf1a7e))) (q (q (w 0x27ec52042e18a02 0x2ec43ef435193b2 0x1bc436486d706a2 0x343c0568d3f096e) (w 0x1f9431384bf09be 0xb8431c8d4f0c6e 0x315c20b8a5e85c3 0x2b469f82e10f9e)) (q (w 0x2e2c3cc42e19a1e 0x1ce43128271062e 0x103422884490d96 0x155420789f70f9e) (w 0x7c17080d90b46 0x2c0128019004e 0x180c20b83d10836 0x34fc2ad87df0be6)))) (q (q (q (w 0x276200ccd0f015a 0x15dc0d187090d9e 0x1f3c31b87e50032 0x1f7c056840f13ee) (w 0x34fc170855b01b2 0x256c09140199a1e 0x1e0c60b8035806a 0x276436588a5061e)) (q (w 0x1f3c31283190f52 0x2b4294840f13ee 0x3643ef841b0016 0xf4430282e10ab6) (w 0x105c69f85f30c06 0x660b180191a1e 0x58e3c18d4f17b1 0x20243f2834908b2))) (q (q (w 0x1f3c31586370c72 0x34fc05682e113ee 0x1f921a8cd0f081e 0xf9620786370f2a) (w 0x15dc0d187090d9e 0x36400c85e906a2 0x661708d3f0ab6 0xd20b1c40f02c5)) (q (w 0xd626780f30692 0x1f3c5ea858d0d19 0x2b468782e113ee 0x11640b144cf9a7e) (w 0x133c31b81638fca 0x18140058071006a 0x2a542f78b0507a2 0xb844fb87cf0032))))) (q (q (q (q (w 0x14a420d84171a7e 0x1e0a00ccd0f015a 0x49c4fb87cf0d76 0x641e1855b01b2) (w 0xb8468780ad0a52 0xd2442040359a7e 0xd669f8019006a 0x2a0c3f2857d1305)) (q (w 0x3ac20786370c72 0xb844fb87cf0f52 0xd469f80ad1a1e 0x29941e1855b0b46) (w 0x2b42948019000e 0x58a00ccd0f1a7e 0x27dc3e786370c72 0xf4426780ad05c2))) (q (q (w 0x105c69f8019091a 0x15dc1a840359a1e 0x1f7c0de85eb0aca 0xd245f8831b0632) (w 0x132c06b80eb0f52 0x2c36588a50e72 0xb844fb87cf07ca 0x125c239841b015a)) (q (w 0x6424683d1099e 0xd468784171a7e 0x1f3c0d08a688033 0x2b468782e113ee) (w 0x2a01ac7831a7e 0x2454530857503c2 0x156c408858713da 0x14ac57080d902c7)))) (q (q (q (w 0xd41e9801901b3 0x34fc0568d0f05c2 0xb841e980d8806b 0x6469f80ad1a1e) (w 0x181417585f081b3 0x7401381210376 0x2a240058b21173e 0x156c6af8163122a)) (q (w 0x14ac01a82e11a7e 0x2b400c8d0f15c2 0x6861218ba082c7 0xd4604480eb1621) (w 0x6ec2cc86050c55 0x1db21f2c2e11a7e 0x133e03b807d123a 0x2c4406b81590245))) (q (q (w 0xf94019814b099e 0xf2c21b86eb087e 0x2a2412181a11642 0xb844fb87cf0b4a) (w 0x2b8406c80351a7e 0x149c239852b024e 0x58c68780ad0032 0x1dc382844c8067)) (q (w 0x15dc5d984590346 0xd4c11687e50c56 0xb8469f81b50c6e 0x1b0a0a5c0d9006a) (w 0x1c2421284e10d9e 0x11640d186bd07da 0x18dc2bb85990fca 0x27dc3e785090c56)))))))) (q (q (q (q (q (q (q (w 0x58c23980d905c2 0x6429385e70aaa 0x56669f8d0f015a 0x1ea410e83510f31) (w 0x52c0ac83491642 0x27dc3e780330bce 0x36401a8d3f05c2 0x149c239852b024e)) (q (w 0xce68780ad0032 0x132a0a5ca550891 0x27dc3e786dd01d6 0x149c23980d905c2) (w 0x343c69f80ad0032 0x68601a83490f52 0x33143cc86e113e1 0x6ec3d481a10e12))) (q (q (w 0x1f3c0ac834d0692 0x14ac01a82e113ee 0x15540b187df15c2 0x34fc68780ad0032) (w 0x16a422c87028343 0xd4c3f2862b0aee 0x15542f381a10c6e 0x36401a82e11a7e)) (q (w 0x343c05680190a4e 0xcc2d681630fbe 0x343c570800b0032 0x16b2019c0ad0032) (w 0x17c01a834d02b2 0x343c056852b0066 0x17c2d641a18032 0x64056852b0066)))) (q (q (q (w 0x1b8413541a39a1e 0x1ea40f483510f32 0x6ec0d181590692 0xb844fb87cf0342) (w 0x49c06c80351a7e 0x140b1852708e6 0x14ac019805900be 0x36600c8d0f015a)) (q (w 0x7fc10583171a95 0xd4c2f385ed0c56 0x3640db80d50b5a 0xcc0028b9300be) (w 0x14ac2938ae1091a 0x2b468782e113ee 0x6601a80191a7e 0x131c26283d9176d))) (q (q (w 0x1ed431887d48067 0x2fe43e740358032 0x18d2056c4df09ca 0x33463240d98d36) (w 0x1fc140888682b3 0x1d3c441844e80ff 0x48c178811c82c7 0xe0461c837c8343)) (q (w 0x7fe6188c1c8347 0x2fc2116cc2f0f31 0x138c29b42438692 0x69a135c551103e) (w 0x1c5c142e19246 0x7dc0f8856285e3 0x122427c84d6869b 0x2e7457c8a2c86a3))))) (q (q (q (q (w 0x27721a9c55b07c2 0xf96244874115b2 0x198a212c4e51065 0x244c22d807d175e) (w 0x133e24889fc898b 0x11e227dc8671581 0x27ac21d85b90b3e 0x14061cb8d2088f3)) (q (w 0x16b2281c39715c5 0xf4228ac5a5109e 0x147a290cadd173a 0x171228fc47b0272) (w 0x1ec50245659712 0x12ac08e458784fa 0x179e31483128b33 0x17a62f2847b0fad))) (q (q (w 0xc6c18e820917e9 0x17ae19d83148413 0x2f1a301c5870c69 0x9044aa4625800e) (w 0xcec68546298f06 0x166625885988cb7 0x323c06380c3047d 0x1732345c2cb12ae)) (q (w 0x1e62346c4350876 0x2240c346bb9582 0x1c160db892a8e07 0x202613f88611065) (w 0x20761c3838111b5 0x2ccc13785cb0ae1 0x251c4e3457183c2 0x2ce2420c3c3092e)))) (q (q (q (w 0x78463e484f804a 0x82c2ce48619666 0x290c548440b8816 0x1acc421869b076a) (w 0x22d62398b249103 0x258a2d3cbd10b4d 0x2a5c3f346238c46 0x140c2ae47e785a2)) (q (w 0x22f414f866513a2 0xcb42a04665844e 0x24761978c9e8a83 0x1c0e31a88430e05) (w 0xcb44bf4923824e 0x31a2495c0dd14f2 0x37455e41918322 0x25562ca86349293))) (q (q (w 0x132208ac1a90229 0x27324abc3d909ca 0x14b4294840f0a5e 0x1bc45c3852692b7) (w 0x61c366865d081e 0x1612293c95b024e 0x7de0fb83f70c2e 0xc622c2c0251575)) (q (w 0x39422346178692 0xa640dd444788fa 0xb9c45842938526 0x11f64cf893085cf) (w 0x15a458c4eb12b9 0x15ca498c1dd03be 0x30124bfc20503f2 0x2564134499f83c2)))))) (q (q (q (q (q (w 0x26524accc71044e 0x268e4f389e906b6 0x1f124e6c6d517dd 0xb0c14d49d180e2) (w 0x62a4e9cc191962 0x24a448949dd8272 0x2dac3f449ed80fa 0x152c208844893f7)) (q (w 0xf641f984cb09c6 0x104642986dd0d9e 0x152e29885331175 0x28ae29984530a99) (w 0x27da521cb0d0fd1 0x1f43ad4a558a42 0x298603e876a8eb7 0x972532c19d0ed5))) (q (q (w 0x22240df8c4103e6 0x29a633188970cc2 0x15ba541c47b0f9d 0x17d43f44a95800a) (w 0x11cc2aa85dd0beb 0x2aee04489dc8bbb 0x1daa03fc45d00fd 0x24941384ad9853a)) (q (w 0x30bc5bb81ba95bb 0x1fa2570c22715aa 0xbc43f44a999532 0x1d0447f8ae885e3) (w 0x1d0616783c30be2 0x1efc401873f0e8d 0x343c3814ae38f66 0x2c360cf877495f3)))) (q (q (q (w 0x112a223c133088d 0x181c4b149f393e6 0xa545ef4607941a 0x116c445891292c7) (w 0xaec12b899a9117 0x231c3f4491397ca 0x124624887e8918f 0x1fa2161c2c30fd1)) (q (w 0x18143f442c7858e 0x17c62f887e88c0b 0x1fa22f7c5ef0fd1 0x156c3f445f38be6) (w 0x18262e786088ab7 0x1fa2433c8670fd1 0x173c16945ed8bda 0x12762e7849c85a7))) (q (q (w 0x1fa2244c4890fd1 0x125c3f4448d891a 0x125624a87e8892f 0x1fa216bc5cf05ad) (w 0xb3c3f442cb8596 0x15762e7855c859f 0x1fa24a3c9470fd1 0x24e43f4499b938e)) (q (w 0x271e50687e89273 0x1fa2505ca0b0fd1 0x283c3f448119022 0x283e2e78a48941b) (w 0x1fa2449c8930fd1 0x2acc3f44a499526 0x2ace58787e89527 0x1fa252cc5cf14b1))))) (q (q (q (q (w 0x173c58c4aef95de 0x24e2e78092961f 0x1fa2538c5cf14e1 0x2d943f44ae995d2) (w 0x2c665e287e89623 0x1fa24dcc9b90fd1 0x30343f44b2197ee 0x1c8e39187e8964b)) (q (w 0x1fa259ccc090fd1 0x2c143f44a4f949e 0x2d9661487e8960b 0x1fa2426c84d0fd1) (w 0x250c3f44b6b9892 0x2e0e61a87e89287 0x1fa25c3cc470fd1 0x26cc3f44b8998e6))) (q (q (w 0x2b0e56187e89367 0x299a5c5cc810fd1 0x173c69f4a678b9e 0x2e7e6c087e8973b) (w 0x259a238c5cf08e1 0x1fec3f449678b9e 0x109e2e784268ff7 0x1fa219fc5cf067d)) (q (w 0x69c3f443c38786 0x215e42b87e8834f 0x1fa23edc7db0fd1 0x23a43f44ba198ae) (w 0x24ee49d87e891d3 0x2cea176c5cf05d9 0x173c55c4b3b8b9e 0x233e46787e89573)))) (q (q (q (w 0x317a5b7cb6f0fd1 0x8fc3f44baf8b9e 0x12be25787e8847f 0x2a82519c5cf1465) (w 0x173c66c4aa18b9e 0x24be49787e89763 0x1fa2201c4030fd1 0x173c24d43f587ea)) (q (w 0x27de4fb87e88937 0xdca170c2e10fd1 0x2b43f443738b9e 0x25a64b487e8815b) (w 0x1fa25d9cc2d0fd1 0x14043f4435386a6 0x140e28187e88a03 0x1fa2164c2c90fd1))) (q (q (w 0x173c31245218a42 0x13ee27d87e88c4b 0x1fa21f2c3e50fd1 0x173c5da435186a2) (w 0x1a2e34587e8976b 0x1fa2420c8410fd1 0x133c3f446238c46 0x173e2e78958899f)) (q (w 0x1fa24acc9d30fd1 0x29543f449d3995a 0x1d063a087e894ab 0x1eca303c6070fd1) (w 0x17b41be47e99006 0x19b602f866c9007 0x54e05c815302e9 0x1702450c8a10315))))))) (q (q (q (q (q (q (w 0x2a3a174c5c305d2 0x11644bd446188c2 0x2a3e6c387b28b83 0x62a5dbc2bb1329) (w 0x18543cc4bc5810e 0x3394273896a8c2b 0x2f1e20b8ba092d7 0x186a5e8c55b18e1)) (q (w 0x1ec4564bd98bee 0x6d410c890897bb 0xca44eb861a8433 0x64c09687029213) (w 0xc1c63d830493af 0xa9403680a897bf 0x2bd4016812497df 0xfee1fd8b1c97e3))) (q (q (w 0x972489c9130ccd 0x325432281bf04f6 0x8dc12d4b1d82fe 0xd7e1af82df072a) (w 0xe562ab8c590bbd 0x1a9c1af836d0422 0x7140e186470dfe 0xc2c09a817d0262)) (q (w 0x22bc15d8913132a 0x1ca431a86530d36 0x177a1afc62f0e9a 0xb7c1728b29165a) (w 0x84c3238b1d0dfe 0x5ec68c8be50422 0x1ca41af80e701c6 0x18d43a688af0d36)))) (q (q (q (w 0x6220bdc2bb0c5e 0x167c2f8435f929a 0x2f42fa46a786f2 0x12f417c8ceb01aa) (w 0x34742528a4081ab 0x2e0a25ec6d708b2 0x2acc52183c30182 0x1bfe2518a408787)) (q (w 0x5cc17580bb05a5 0x35c513494d86fe 0x2c764cf800a9567 0x1f12596c3290761) (w 0x21fc59648db91b6 0x2fde11a821690ff 0x16f619484e50b79 0x273a312c0fb0c49))) (q (q (w 0xa045ee446188c2 0x2e365c6885297bb 0x1d8a5fcc9dd038d 0x15e43444c09833a) (w 0x5c260bc1c5181b 0x1ec47241718356 0x1eda03dc765033a 0x214c32887d713ba)) (q (w 0xaec69b47659a1e 0xef43d481c50616 0x2224429865100f6 0x17ca03dcbb10e9a) (w 0x69c0a78a9711fe 0x15742d643bd80e2 0x17c21d8bba93bb 0x1e640ea8b5c952f))))) (q (q (q (q (w 0xe841d181bb137e 0x2ec44ee8a97029e 0x18402c8127077a 0x6ac0a0805f0286) (w 0x75640984f909fe 0x14bc26f87671369 0xe6c4708d0f02e2 0x204c03581ab02de)) (q (w 0xef41538c4e877b 0x28d41d083a30376 0x204c03581d502de 0x13340848111021e) (w 0x3f40d5810101ae 0x1132084c071000a 0x224087c8530d9e 0x44402d87988223))) (q (q (w 0x1d9c0eac4d307a6 0x49401b81fd0406 0x343c57a81bb093a 0xe841cd83a3034e) (w 0x1ac470816f02e2 0x1e621dec1ab079e 0x154028807b04ce 0x1344256857302e2)) (q (w 0x1460ea80d700e2 0x12243ed855b1325 0x4041de83d100a2 0x1c400280fd0212) (w 0x294c30840519a1e 0x29d43b38051090e 0x82c0fe820307a2 0x4241de803d006e)))) (q (q (q (w 0x1407e810d0202 0x182417d403d80e2 0x69a028c89305ae 0x2c3c02841d5893a) (w 0x18e4170878100e2 0xfc1e683ff1562 0x19c0d5817302de 0x5bc03480550376)) (q (w 0x404086803d15d6 0x1c400280fd0356 0x24d457a403d8212 0x3f40d5803d024a) (w 0xf60848071000a 0x291c028ca0f00f5 0xf4420d8071034e 0x2440ba8065085e))) (q (q (w 0x1a411e8a850f32 0x1a60d583c50522 0x2e4a03dc0051a91 0x1514206416982d2) (w 0x5a40ba8a5308de 0x814451810500f6 0x41c1e280cf0376 0x232c0ba407b8356)) (q (w 0x1441e8416980d6 0x96c107838102d2 0x1c45d88635115e 0x1ffa028c1ab01ae) (w 0x27bc3c88035038a 0xf4c1f0810f1aa2 0x1d9c1c083d1081a 0x5d402a806b08de)))))) (q (q (q (q (q (w 0x22403d8051034e 0x81414b87990122 0x9cc03481bb1146 0x6ac08080d7078a) (w 0x33c08281070212 0x1407e803d01a2 0x2e4c687405180e2 0x7145fc8d7080d3)) (q (w 0x2e4c3d487df115a 0x214c31a8651115e 0x1e6404480d700e2 0xf842c8406b8736) (w 0x1ae2378aeb00d6 0x167c41e83d30221 0x18e420c80650882 0x1d9c23780910f32))) (q (q (w 0x22bc55d8d7080cb 0x214c31a81c70ca2 0x1943ef88ad038a 0x1ac1e88b930f52) (w 0x1c43cc808900d2 0x1d92032c39b01ae 0x35c114826d00ee 0x3440b38065052e)) (q (w 0x2bac0808109020a 0xf40b5800501fa 0x1a6028839b00e2 0x1a4295805d1049) (w 0x4240808065052e 0x1407e80d1020a 0x59c0b58aeb00e2 0x313a032c03d00a2)))) (q (q (q (w 0x1741d182a71476 0x19415388f3013e 0x4140288aeb02ce 0x1407e81ab007a) (w 0x343c333403d80e2 0x80c13387990112 0x57457a812503fa 0x49c0d583a315d6)) (q (w 0x50402f814300b2 0x27bc60b879080a3 0x199a02ec667006a 0x17456180659762) (w 0x2243b380710f52 0x1761e282730f32 0xd3c45183c5052e 0x69a034c1270356))) (q (q (w 0x41c1a1806580ca 0x1740a1812701ae 0x49c0d582ad15ee 0x50c0a0805f00d2) (w 0x53a02ec0d700c2 0x19606b810700ca 0x33c01f8781029d 0xa4401fc1bb177a)) (q (w 0x6ac03283c500ba 0x17c0288069024e 0xf403081430282 0x1408080fd0212) (w 0xfa02ec0d700e2 0x14136829115ea 0x22402e403f8356 0x184034803f0f32))))) (q (q (q (q (w 0x50402f80d700a2 0x42401e80590286 0xfe038800501fa 0xb5c17d84b90c11) (w 0x4140dd814f034e 0x29405082a3077e 0x1a402980590356 0x50c0a0805f00a2)) (q (w 0x3f4084803d00c2 0x35c03880050202 0x2ef40dd405d8c72 0x6ac1e28a85013a) (w 0x1940868b1680cb 0x14c02c81ab00ba 0x50402f805100d2 0x42401e80610286))) (q (q (w 0x35c038800501fa 0x2eda01ec63b007e 0x2e5430f403f973a 0x6b4155846680a3) (w 0xf3c29f81d480a7 0x1963758bb080bb 0x1212034c0cf02dd 0x2e3425080b512de)) (q (w 0x11404383d907e6 0x1132035c8e513ce 0x303c189407b93e6 0x2512048c1b9067a) (w 0x278c2f9409d8602 0x294c09f8172816b 0xf4425c8a54820b 0x156c50586eb1642)))) (q (q (q (w 0x43651683d08213 0xf0a087c57717b1 0x2f441e141258ab6 0x105c54441698ab6) (w 0x2f041db81ba82d7 0x71e1c68c6282e7 0x81620b89750a51 0x210c1da8a7f0311)) (q (w 0x32c22a423d8d66 0x6ea065c1dd0dee 0xaae048826790b6 0x295a156c499138d) (w 0xd0e2ad81b70586 0xd0c58181d905a1 0x27321a1c55b16de 0x4dc0c343a38c92))) (q (q (w 0x3ec26d41378106 0x8841fa82ab1756 0x17ca1dec4df0016 0x1c2417986dd0c16) (w 0x6f40eb85670376 0xf6445480d7063a 0x15542ad850d0f9e 0x88459282cb0d16)) (q (w 0xffe5d880711a9e 0x103604482730fc1 0x1a9c31e842f8b9a 0x6ec5bf880f05e6) (w 0x136c26e81d70956 0xffc07d8857063a 0xb2c0938d4f077a 0xaac1fa8b25041e))))))))) (q (q (q (q (q (q (q (q (w 0x1e641108bb10016 0x6ea179c071044e 0x2c94179898b0676 0xbce5d8800b0442) (w 0x1db406b89bb0f89 0x27c18f89390f32 0x75c6178201040e 0x223c0dd8403164a)) (q (w 0x56c0b0839d073e 0x4f45d882f31672 0x56e0388141028a 0x75c3cc8a2f1271) (w 0x58659281bb184a 0xbce0c287f30761 0xe741cf8161111d 0x5860ad81271672))) (q (q (w 0x25f219dc55d18e1 0xc5c18d83b30ff2 0x201c32e831f0d56 0x9a403b8273030e) (w 0x77c4e882271092 0x198c2bb8684862f 0x2e941e9837b0ae6 0x27440ef83171686)) (q (w 0x197443143bd8c5e 0x2e94145837b08ba 0x1c400c87871976 0xcee3f283bd0676) (w 0x16140dd82ef06f9 0xcec0478bcd076e 0xafc12388490dee 0x2ec4065822704d2)))) (q (q (q (w 0xa845ac87e4848f 0x61c3318883048e 0x2b9c1348077081e 0x2ec406582271092) (w 0x2e72123c55d173a 0x7d2123c247062e 0xbbe30f861d0bf6 0x267442e8cd118a5)) (q (w 0xcd43d4878301f6 0x15ca18bc31f0652 0x28c455b89750b12 0x358219dc99707ce) (w 0x51c2498afb01e2 0x220c1ef86c286f7 0x19fc1e486630d82 0x234422c84f109da))) (q (q (w 0x12fc316841f1ac2 0x186a1dec7830abe 0xf2640588891472 0xef41e8858d1ac1) (w 0x3d42b987990112 0x121c55b87a90b0a 0x265c1f38a631462 0x2e745d8800b001a)) (q (w 0x11e45ce43bd89be 0x2d4428343df8b52 0xca43cc81e507f2 0x52400287a90126) (w 0x6f43e28bb1173a 0x18dc3f585890ae6 0x18ec2c485731602 0xf8426d80d707be))))) (q (q (q (q (w 0x16a4243843b07a2 0x52420d8bfd144a 0x2e745d883bd0456 0x1e2c3cc41e589be) (w 0x276c3f287831582 0x14bc3d4863701e2 0x124c130837b15f6 0x1c00481470b8e)) (q (w 0x137c5ce8bb103ca 0xdee60a878283cb 0x2c20b80f50a56 0x2ec4243849307a2) (w 0x83c0cc8cc0877b 0x22444f87c5161e 0x2e7400580f50f06 0xf7e06b87e50f52))) (q (q (w 0xf7c2e380f106f5 0x1e640e287e51762 0x1f7c5ce855d18e2 0x135a1bdc7a903ca) (w 0x197c12f43df89be 0x2a34107852f1786 0xf4420b8b2f0a56 0x137c04484db07c6)) (q (w 0x7141ef84870fca 0x2e742ae8c710f32 0x2ec43d481e50fbe 0xdec1ef84930016) (w 0xb4369437b9762 0x6443c1818d0eda 0x6463c98a79030e 0x10fc26d87111625)))) (q (q (q (w 0xa042d587d10eda 0x97c12e820f04e6 0xf3c0c88663112e 0x1f7c0e2855d09be) (w 0xf8c1e843df83ca 0xf7c26b84db090e 0x2ec404487e509be 0x7942ae8c710f32)) (q (w 0x2f0c3a143df973a 0x103c29284d507a6 0x51409384df07be 0x31c43cc8089028e) (w 0x2ec45ce81e50aba 0x1f1431c8be087bf 0x176444f87390ac6 0x62c45087830cc2))) (q (q (w 0x2241ef80d701ea 0xdec09381470016 0x1f946388799038a 0x1f7c2ae8b9d1762) (w 0x1faa1bdc7a903ca 0x7140c785410c6e 0x161407a87990f06 0x2e740a281e50fbe)) (q (w 0x243c3a143df9762 0x83c2d6840f0a4a 0x61c331889704be 0xf8609381c50112) (w 0xf821fac92d15cd 0xf7c1fa87991786 0x1f7c26f8b9d028a 0x7942ae8bb10f52)))))) (q (q (q (q (q (w 0xf86229855087bf 0xf8c1e8848709ad 0x7942ae86eb166e 0x28ca1facbb109be) (w 0xc9c28343f9844e 0xce43e243ff832e 0x35c07a878307fe 0xfe43cc81c507ea)) (q (w 0x1f7c5ce800b07be 0xce60f2837b0f52 0x257c3f58bc30a81 0x1e0c1ff87c50c72) (w 0x51c06b80f10182 0x7144938b9d1762 0x7942ae86eb0fbe 0x2ec45ce84930b8e))) (q (q (w 0x1e646338ac087bf 0xdec19c814707be 0x1ea426f8b9d1762 0xdee0a48a328673) (w 0x2ec419c80090456 0xd146b04339973a 0x105c66781bb04ce 0x121c4ce83d111f6)) (q (w 0x3ec400899709b6 0x2e740f28be30016 0x2ec426f833904c2 0x194537880684cf) (w 0x26741e88089063e 0x91c26d84870f32 0x64c07d8801132e 0x56c0a487930016)))) (q (q (q (w 0x9843e28267024e 0x7942ae833900e2 0x7965ce8bb109be 0x1f145378a091a01) (w 0x9e4325426180e2 0x187440385fb04ea 0xc5c0c386611016 0x1fac4c2854f0a6e)) (q (w 0x1aac37882610c6e 0x61c331865d112e 0x3ec12387990112 0x5243c9800b0326) (w 0x2ec4093815b028e 0x1c43e28b9d03ca 0xe1406987ea8327 0x2c3c1822b066a))) (q (q (w 0x1c43e280fb01ee 0x2e7418f8cbd0326 0x884607800a81a7 0xc5c00542478456) (w 0x16a431b841b0fd6 0x2bf4464824b14de 0x1c43e28bb1103a 0x91c1c081bd0632)) (q (w 0xc7c65e80d30636 0x2a130cb9d0326 0x26a40eb81d917c6 0x34c18d824704c2) (w 0x2e745d8831f197a 0x14bc1c38a2281a7 0x1c43e28a25147a 0x124c07c8afa84c3))))) (q (q (q (q (w 0x296c54642678e32 0x27940f183fb090e 0x114c225431794c6 0x1aac2fc86c90cf6) (w 0xe1c1d8889b1596 0x269c2e685a10702 0x20343c183570fca 0xfb43e084011656)) (q (w 0x105c3bd83d10fd6 0x1c43e2862d081e 0xc5c3ef80fb02aa 0x98412882670016) (w 0x23ec5d881e501a6 0x1cda19ac193173a 0x9e41c987eb05ca 0x289c13a877b0762))) (q (q (w 0x1742a786fb0d66 0x1c43e2862f0a5e 0x99c00580fb02aa 0x34c130819304a2) (w 0x2ec42438b9d03ca 0x91c0eb89a880bb 0xccc29441d78636 0x1742954333890e)) (q (w 0x75c19983350a5a 0x99c00580fb062e 0x2e740f28bb104c2 0x17606982510326) (w 0x2e741c08cdf0b51 0x1f94346882a83af 0x6ec41c8209134e 0xc340eb820f0442)))) (q (q (q (w 0x1f145ce88fb197e 0x9865d8852b00e2 0xc6418d824703ad 0x9865ce807104c2) (w 0xccc5cd840108d9 0x8244d389af0b9a 0x314c47d81fb0376 0x168c2d088390fca)) (q (w 0x1f145ce820f0442 0x3ec130841700e2 0x224069805d000e 0x242a0fdcbb10326) (w 0x6c410b840918ea 0x137442e867d12ea 0xf4c228864709b6 0x30f422580af0252))) (q (q (w 0x19743648187157a 0xec411782490d56 0xe141c0881d15fa 0x984207841703f6) (w 0x14003800d01f6 0x1f145ce862f1762 0x1e4c069819300e2 0x2a057c08900ba)) (q (w 0x75c1c240d384ce 0x2bc069822b0836 0x2e740388bb100ba 0x67c04482510326) (w 0x2c6a02ec0710f8a 0x230c295817311da 0x2be1138ad515b6 0x9a45b98245055d))))))) (q (q (q (q (q (q (w 0x7746028ac7179a 0x2bc20d800b01f6 0x89c3af8ac115b6 0x1c40c9805d0f32) (w 0x171a02ecb9d1762 0x28cc0608bb5124e 0x1745ce838515aa 0x2522057cbb1082e)) (q (w 0x1f12069c1971932 0x1dfc3f281298c76 0x2f0c3c180891696 0x265c42488130f32) (w 0x7945ce892513fa 0x105c207805d0f52 0x51c292800b1762 0xe1c0578127028a))) (q (q (w 0x2be5d8841b173a 0x19842ea880b0d45 0x2244a4818302e7 0x1e645e187830fd6) (w 0x265c424881314be 0x1494005892513fa 0x7940938145028e 0x106c20b805d0f52)) (q (w 0x2bc1c08bb1173a 0x1741bd40af973a 0x2ec45ce80af0d5e 0x34c6098aaa8307) (w 0xe6453340d38112 0x1f1431d85b90372 0x1e0c2c2879901a6 0xf441f187c109b6)))) (q (q (q (w 0x60c0058997090e 0x1abc2d4805d0f52 0x34e5d88b9d015e 0x1e4c53c81731255) (w 0x2e745d88127028a 0x1e0c3f58a3302e7 0x794069881314be 0x2bc357805d0f52)) (q (w 0x3082069cbb1173a 0x2242e1879904e6 0x116437a896d11d6 0x14ac0938bc3096e) (w 0x313421d87e513ea 0x2bc2d485af03ca 0x2be0698bb1173a 0x1cdc2a785d50d21))) (q (q (w 0x79419680dd0332 0x1f043c1852b0a5e 0x2c296848707a2 0x2e741158bb10d5e) (w 0x34e02e87a9015e 0x18dc3e288990fc9 0x14bc06987eb0c72 0x2ec411387990a56)) (q (w 0x1f92069c0af173a 0x18dc3e2857d09ee 0x51411387990c72 0x2e7406983791762) (w 0x121c1e84183815e 0x1e0c40987c1132e 0x34c0c187eb02e6 0x2c02e87a903ca))))) (q (q (q (q (w 0x2e741158bb10d5e 0x63c55f40d3815e 0x79406b80f50f06 0x1abc00582270f32) (w 0x2bc5ce822b1762 0x32843ef41738fca 0x2240b98a310322 0x1e64107805d0f52)) (q (w 0x2ec4357800b044e 0xf3c0578b9d0456 0x49c0a2863701a6 0x2ec42958b9d1762) (w 0x28c42ae85a482e7 0x1743d487e5077a 0x148c1e582270f32 0x2ec4357800b132e))) (q (q (w 0x10ec0578b9d0456 0x5ce31b80d302e6 0x1f140d28a7313c1 0x1743d481e50c72) (w 0x1e0c5ce82270f32 0x18dc3f2817309fe 0x17443f24173815e 0x202c2af855d00ca)) (q (w 0x31fc38b41838e72 0x26042e282390b62 0xc14309818f88b2 0x107c02e87a90baa) (w 0x1a0c40a871b1112 0x64606981730fd6 0xac425b8b3d1785 0x3d426e84730bc6)))) (q (q (q (w 0x20f42aa81911206 0x1f7c1f3863b0fca 0x2c02e81e50306 0x2bc1158bb10d5e) (w 0x5cc3f580d30796 0x202c3408727173a 0x60e343887d0d06 0x15dc3f2818f0c3d)) (q (w 0x1f7c1f385730c76 0x1c6c0c181bd038a 0x79434188151016 0x89c3cc805d0f52) (w 0x8ac5d886af0016 0x1fac069841f015e 0x211a0c1cb9d02e6 0x2a7455685fb0472))) (q (q (w 0x2cf45e184591392 0x16743f281b705a6 0xf9c2b9863b0aee 0x6f40df81c50fbe) (w 0x1e6402e87a903ca 0x2ec4357800b044e 0x107c1e580af0456 0x2e740b987eb01a6)) (q (w 0x1e64107818313aa 0x34e0578b9d044e 0x1a0c2ea880b0c39 0x224194825f0a72) (w 0x83c02e87a903ca 0x2e7405782270f32 0x34c3e281730fd6 0x2cb429b83928307)))))) (q (q (q (q (q (w 0x192c0cf854f130a 0x9d42c581bb05b2 0x21f4044825b14de 0x1cf439d86b3115e) (w 0xf9c2b985770c3e 0x6f40df81c50fbe 0x83c0f2862f0306 0x2c11387990442)) (q (w 0x2e741158bb10d5e 0x34c3e28329015e 0x5cc3f5805d0f52 0x67436489ac81a7) (w 0x7943b68a3f1796 0x89c3cc8089081e 0x5ce0698b9d015e 0x1e0c3ef88130675))) (q (q (w 0x210c12f8949038a 0x1f7a0c1c089115e 0x6460de81c50aea 0x330406e885d0f05) (w 0x1b4422783d30322 0x79441387e50306 0x8ac107805d0f52 0x2242d18417081e)) (q (w 0x2e7405782270f32 0xb4a0c1cbb101a6 0x204c07a802d0342 0x1e0c3e2814512be) (w 0x6340cc819f1786 0x105c02e8b9d0306 0x5cc0038bb101a6 0x23541e9819082e7)))) (q (q (q (w 0x3740cc80891982 0x1e0c62d89268307 0x2c2e384930306 0x83c02e87a902e6) (w 0x2e7411387990456 0x2bc2d18417081e 0x7a202ecbb101a6 0x2a057c849185e)) (q (w 0x6d444640d3892a 0x60e2c78b6e82e7 0xe4c29a83ad08c1 0x17c20c8c2850512) (w 0x6f42ad8b6f021e 0x202c18383090562 0x148459a410f9112 0x28c4069419387a2))) (q (q (w 0x18643f540d389ae 0x1db20cbc6831016 0x96413980a304fa 0x2e0421987c5032e) (w 0x16cc31d85f7141a 0x2bbc1638a930be2 0x1e6468782210376 0x137c002835310de)) (q (w 0x6f440885771666 0x83c4fd81db0036 0x156c51885211682 0x65e1f384dd0922) (w 0x1ea43e28329107d 0x15dc549863b0fd6 0x78c0cb86271022 0xd4c26f881113f6))))) (q (q (q (q (w 0x65e0028a3107ce 0x2424a83e5138d 0x29dc1a141a58ab6 0x6dc69a41b185a2) (w 0x10c411481b11632 0x12240c983cb1682 0x694005855b160a 0x122426b41b1832e)) (q (w 0x6c20c9c5210326 0x16cc00584310206 0x65c0d281930ab6 0x22428a88588363) (w 0x75e3b382d5194e 0xf1c10582db0146 0x2c640dd83a50686 0x1c43cc855b122e))) (q (q (w 0x97c42a8c0083cb 0xbe416d866d0112 0x2f6c2f881bd11fe 0x1c40f281b70586) (w 0xb843cc85b30362 0x8ac506843700aa 0x17c03182290446 0xf3c0cb81a50016)) (q (w 0x156c0c98b41041e 0x26c44d981ba80bf 0x3fc0eb40638ab6 0x60c0fc81fd0146) (w 0x156c48b81bb0c72 0x1f3428d87ae81ff 0x15f446d81ff0112 0x18142f887e716f2)))) (q (q (q (w 0x2c1423980ff0c72 0x1e642d9843700c6 0x88c11582e10b4a 0x245402a84190452) (w 0x64c5a0820f0012 0x188a02ac05f0ab6 0x15400580d3092a 0x290a02ac19700be)) (q (w 0x17e5b28b83118a 0x1546878bb30275 0x65c0c98b4100be 0x9fc4aa40558ab6) (w 0x18e273855280bf 0x4dc069cc950a95 0x20cc4ae865108ae 0x115c4ff40ff90a6))) (q (q (w 0x39c225844f0c86 0x4ee42988e50d9e 0x2b820c1c2c118ed 0x2a444d28077024e) (w 0xc1c45581848327 0x6c65958a10834b 0x65c01283e713f5 0x65e17281f4804b)) (q (w 0x67c3df41d784ea 0xe7c1108a6683cb 0x30bc55c8c8c83d3 0x156c0308b3083f7) (w 0x27a20ffc22b1586 0x344a104c7bf0fd2 0xadc11881f3008e 0xdc41048ae30ca2)))))))) (q (q (q (q (q (q (w 0x1ecc42989e7131e 0x1efc39f87e90f1e 0x1c0c3cc40479972 0x82e0ce888a8413) (w 0x88e3a884451065 0x11a117c7670aa1 0x3c4493404796a6 0x9661c3836c8493)) (q (w 0x9861348a510789 0xade42986cf00f5 0x2a42160c20f17c9 0x135a168cb2d0fe6) (w 0x58449d42d581e2 0xb6621a843c82c3 0x2c216dc39b17cd 0x2401e40b18c62))) (q (q (w 0x7560ea8b74807b 0x25aa170c071161d 0x6e40f442f98332 0xc1e2738c7883d3) (w 0xeca058c1950161 0x22bc0c3830d99f2 0x214c31a86510d66 0x138c270867a862f)) (q (w 0x220c4e7881f1426 0xcce41486f10e9e 0x7d219ac0d70311 0x251422b82e5046e) (w 0x1094417883f1916 0x124429441f5833e 0x2c09f8bc285cb 0x12445c1805913fa)))) (q (q (q (w 0x2c0168a1c8673 0x294c09f876d1742 0x252c4098bc3033a 0x124419c8b831286) (w 0x4fe0cc8783031a 0xa8c0dd8af51a15 0xb4037809f054e 0x6740cf876d0f8a)) (q (w 0xf4419cc18d1786 0x1e0c1a8800b0f82 0x3142f9433b8332 0x3340bc817111fe) (w 0x1db43e2806f034e 0x13fc5e1819d033e 0x12544a584d707a2 0xd440c6833b0687))) (q (q (w 0xcee09f81990f06 0x1e0c1a8818d0685 0x1c6c0c743438332 0x239a0c7c82912ee) (w 0x18c4687887b155e 0x7143448273031e 0x116401287df17c2 0x1e640d387a90fca)) (q (w 0x234037807100a6 0x6740cf876d0f8a 0x13fc20f8bc30fd6 0x1c4400b84df1026) (w 0xcec03b83430016 0x6643c1813f0fae 0x127426e4053831a 0x21ec1e989f50172))))) (q (q (q (q (w 0x5ec226852f0f6e 0xf3c0c68459136e 0x1743a788830112 0x1db40cf806f032a) (w 0x287c226413f833a 0x18ec3f28459027e 0x2245e1819f0f8a 0x4fe02e874f1106)) (q (w 0x1dc0be82c104d9 0xf4c2e7844d0f6e 0xdc57580b882f7 0x63419c809f0016) (w 0x6643c1819f0f8a 0x2f0c0ce876d00de 0x3340638170831f 0x14bc0c7808d0016))) (q (q (w 0x137426d84df136e 0x4fc3cc829d02f6 0x1d3c441845900de 0x67c3e2863b0fca) (w 0x6743b681990f06 0x1ea4029805d1786 0x14e0cf87c500e2 0x2f41e883e30015)) (q (w 0x122c005413f81a2 0x2e5c08e83d1003a 0x2f0c26d84d7027e 0x1e0c0298813031a) (w 0x201a00ecc890332 0x2b3a029c3b9024e 0xec4284838f0c66 0x56c3558793029a)))) (q (q (q (w 0x49c0c387030cba 0x22403887c50f6e 0x3ec07988d2827f 0x14003813f047e) (w 0x4fe3db855f00ae 0x1fac09f855b0fbd 0x2e1c0298a6f0c6e 0x1c43e282cb063e)) (q (w 0x2b0a029c7b70112 0x1fac005805700c2 0x83c31b893b156a 0x6f44718cc114de) (w 0x21345278b2501ae 0x1edc044807100a6 0x186038817680a7 0x49c48c807708c9))) (q (q (w 0xdf45608c25070e 0x1c40298799044e 0x4fe18f87b70596 0x14e1ac80530f31) (w 0xb2c59284af0631 0xecc13988bc82e3 0x61402c865d0d56 0x24ec55a81270016)) (q (w 0x5c406b8227070e 0x1f141658b250632 0xd6409f805300e2 0x645ca405380c2) (w 0x220c378874f0aa6 0x3ac26240618d92 0x18dc5ca413f8f9e 0x15743cc881f18e2)))))) (q (q (q (q (q (w 0x18411f85870de2 0x35c09386d10d92 0x1d142628721168a 0xf642af845b012e) (w 0x1ea403887c50f9e 0x175c30e4061827e 0x4f41d3413f8652 0xe2c1c887b70f26)) (q (w 0x5ee1c380710f8a 0x9c20c7c08d0fe9 0x8a434a8555120a 0xdb4025836e847f) (w 0x263c17f89e684db 0x2c3414e8d6e8583 0xce62ad8b0485ff 0x12ea19dc4590a4d))) (q (q (w 0x1fda1a1c3d909ce 0x5fc0be8aa50a92 0x58e1ec8162868b 0x12dc16f83f70b05) (w 0x1aac37883b3076a 0x89e113879886a7 0x2cb2173c2e71629 0x34a1abc91b10ea)) (q (w 0x194443e8137130a 0x112c21189ce81a7 0xdee42986cf08a6 0x17142e1823b06a5) (w 0x9cc56989368723 0x1eec09c87aa874b 0xfc431f854a874f 0x1444224844b0022)))) (q (q (q (w 0x3b2008c1370266 0x22c445d40ed8c86 0xee627588ba875b 0x194409b8c9501fe) (w 0x7bc54543bd90a6 0x1e5c43483890716 0x281431a43c7965a 0xf8e06c8b2887bf)) (q (w 0xd5603883551509 0x24021f2c4270049 0xaca1f3c2110426 0xdbc1b882110426) (w 0x19ca109c6350ca6 0xe84033816f05d6 0xdc62ad8a5686df 0xe8607a803d0015))) (q (q (w 0x22c07382130f31 0x1dc09c801d0cce 0x29f468787b70fae 0x13f4409809f085a) (w 0x48c17a8167022a 0x12d41d0811b02ba 0xdc1a78871070e 0x57c0f682a71146)) (q (w 0x760c680710f52 0x29c037840107a1 0x3440898107013e 0x6ea045c3c5029e) (w 0x45c388409f80da 0x41e036800b02f2 0x2baa04fc09f02e9 0x740dd4115803a))))) (q (q (q (q (w 0x63408a83c50696 0x294c083416782be 0x2c01687c11502 0x44c20080a88427) (w 0x50c0ba816f14a6 0x59c0368213007a 0x63408a83c502be 0x41427e8b988227)) (q (w 0x45408980f1019a 0x135a089c18d02be 0x1c9452580c70232 0x3340dd806d02a6) (w 0x75208ac00901e2 0x54e0a784d7095a 0x204c08c87ed169d 0x27a08cc14f02a6))) (q (q (w 0x135c0ea808b1866 0x45408c80d1022e 0x4541d083c50696 0x6340af83c50696) (w 0x745758113003a 0x27e03881e88117 0xb454081a7020d 0xc4453a809f0016)) (q (w 0xc440ac82130736 0xe6c1a581bb00da 0x6340af808b14ea 0x3d44c6406d803a) (w 0x2c0a0836e8117 0x359c1a580cf0116 0x57c036801d031a 0x27c1ba81ba813f)))) (q (w 0x27e03682a3003a 0x31417d8baf034d 0x13fc08280b902de 0x12d408f80390136) (w 0x1cc0cf01e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,27202970889757340920266758),(8,827030387870240743828310196251),(12,16711630971),(14,7932969239342459527201),(18,127008022519922),(25,12618608874393092939858),(26,119859250684024),(28,35726815935341745479555084316801392785),(30,106113409409163),(31,6862706741816452374550),(35,72542633564357355266506770),(40,13873068553793035894840),(41,12550856818),(42,127008022642802),(43,126456119214201),(45,96768768655499),(46,14429413491),(47,549501281308631072),(48,117654656647185),(49,1585314902959194137),(50,1085491768768553075),(52,56826191963904516446953612),(53,36876443819815241087451158),(54,7932969243190750224417),(56,1581239),(61,100948663637102303664816142),(63,4169428079252425007121),(69,64986551926765506207555719),(72,1121499123834855559),(73,6899902034917157068915),(76,105563317993505),(78,36874635822700142472200215),(79,7932969249238064177185),(86,986362543550120025),(87,8486344547104015368326),(88,6107389981),(89,34456525938062699905761286),(90,9150580471538992431218),(101,8338914712451731021991),(105,129661758684619613514498071),(106,1103506163989913714),(108,2547834),(112,131953878245434),(118,25993897478173524536410118),(127,4501415429933424181271),(129,124258371461259),(132,1085494518487900274),(133,131956563468427),(134,1040455772965273766),(135,127247965455200005283831830),(136,67075578576943),(146,8523382168582190710898),(148,1974336),(151,224306345467980),(155,157236269940747),(157,2474706537408153496850653247553546),(159,7626953570371634206016490975977494),(165,100948737437589397385576518),(167,544759510679549847462585991314),(168,3383607),(171,2039872),(173,842273746169585787),(175,1245217),(176,842273747042017394),(177,549495785227108366),(180,72544072559046332404588658),(181,8338914722347536990346),(184,846779546632380530),(185,1035927981665935533),(187,1572897),(189,824239554906529837),(193,6863017558367844589683),(199,1085463728604979335),(200,2474733773600544029668403564675121),(201,10552379879505288159264),(203,289711822990003856170797113388),(205,292764765259087889),(208,7969808679346279465096),(209,8043627195683057139855),(210,2066283061724913549334),(211,121510666362994),(216,1040449724912812182),(217,222104838832168),(224,31131758528153741401669642),(227,11585104753182225350685),(229,7261830577983853547571568783458310),(232,100616656707630),(235,2373319253934111589753369781477423),(242,131954281152545),(243,31435871780638147534438414),(244,842273197487530099),(245,1035927981531652239),(250,302093943724206217665203150904),(251,4132543599405718667321),(253,8043622685486292820083),(255,1080990916712423538),(258,66499000721094423130357898),(260,95665699160090),(261,6174195729),(268,8486344547104082747565),(269,132502896468107),(273,4501401918583242670095),(274,4501514496480909844512),(275,12550758446),(278,102815679758382),(279,1585399019894177824),(286,130872677081342682534772758),(287,13208656964785483341894),(288,14631256091),(289,1121523313090437255),(291,6899911046515599401106),(292,8154429269961918849171),(294,16108069005),(298,3288653839),(300,11585406525693340565546),(304,52176113795226586434057345087671066674),(305,1504264404861640718),(307,8080642278821660410003),(309,123323420500377219753050141),(310,11585104750433446281227),(326,72845861093901949281116299),(327,33852284366665173325643792),(329,98967926202513),(333,132503232192687),(341,1121499123834781831),(342,74961924193771443383844978),(345,17833685210871661313736710),(347,36875595197526957405388814),(350,11806461178465904492561),(351,129757540212911),(352,36874451373278752762232858),(353,100617462112370),(355,102816485367922),(356,127003996086386),(357,102816619585650),(358,120410079993939),(359,102816350888050),(360,36573216069578322816008206),(361,819754100241612915),(362,972895731106128019),(363,837769598262722675),(364,8154384206473894936712),(365,869297544232296605),(368,7121285479051029528691),(370,990912328974418034),(371,1040432131384664214),(372,7464223873909382567510261274902572),(374,75264487744112170787610739),(375,62476170258213150600719049684406378540),(376,1035946121862733938),(377,2398346976348357214230),(380,47834124902425),(383,797233351512825880),(387,56630687686681),(390,6491118808599484406086204083363854),(391,1540278906014588953),(393,1121499123901980838),(395,36874635840714541518553102),(407,11806208973589042167833),(409,302084573626667911514738130972),(410,157240296472590),(412,8523341620242357043314),(413,986403774698618894),(415,7785363769252576936051),(416,16644964535),(417,463918592522657806),(418,12618090910408098717711),(422,1612345298024603689),(424,968391028141899890),(425,8356649896469945385703895852220448),(426,9150454350406313246865),(427,299616248522722925113529073690),(431,3247018815222586720270),(432,4538191808547143409696),(440,8560329681782390980722),(441,94905178363248771776987162),(443,8080525187430506422427),(445,67075376939022),(456,68462706006797076615653570188046368800),(457,2250764014361208225820),(458,67133519155190026994457133300167573543),(465,6936866361981869341754688584892422),(466,122110031005602541570785329),(467,981890284365807643),(470,117270306053159152624664608),(475,1085468127255675049),(476,1747463181846544456),(478,302093942949325864180849573911),(481,8338914727845095194738),(483,3568541202173063050940634443498753989823168528),(484,1042382692011873378285407100950),(491,34759827421229969580310534),(494,8855256894083166642233),(495,4501298314352343121934),(496,193520221134880),(497,4501523500381629767718),(498,1040451375119589511),(499,17833574512392270791196678),(503,549489186278072352),(505,549495785294323734),(509,127008157278374),(510,157233317101590),(514,103366643605651),(517,136355549880457),(518,797162975386664986),(520,36876037937400771057467398),(521,1017933375103950986),(530,549505680831807520),(535,596758434119136580387752640538),(540,435806883542358030672054009992),(547,104584702257708410690265107),(559,1855545174051389472),(561,116010826260627),(568,117657073311859),(570,783693411479150624),(574,3283862732437419278342),(575,986391134678147211),(576,63228025888797),(581,118211795427475),(582,120410819158130),(583,66196141802109452939427862),(584,120410953375858),(587,120410684416114),(589,8080637785666051260531),(590,981901281160478835),(599,6936818045460558168178),(603,193521630511136),(606,1022573837736314447164596748375),(608,414381199336103968),(615,986406525491798130),(633,1017933924054220934),(634,36271058496239748084465688),(635,6899883986427813683232),(637,6899870498173819601010),(640,869297544567668850),(641,869297544567799922),(642,136354006221005),(643,2066283060076048810006),(645,1585333595462623264),(653,36875632109028400601186318),(655,104576584920183399508426811),(656,127008157302898),(659,986403772484026382),(667,224306613780509),(673,8855473083357954695207),(677,213311497658440),(685,15504007282),(686,15436898419),(690,549501283926147120),(693,1035948325248360595),(695,8523413684433464967302),(696,1085494518957334663),(702,12886179873),(705,36271648864101102483046444),(706,102816082485383),(713,34154552733070276633559054),(714,1950094376000938016),(716,7859263322892843270280),(723,131956563484842),(734,36876702119266618551230496),(735,115458788237401),(736,508955141371117600),(750,97863179329587),(755,1121524412870746278),(756,111833681644271719060004914),(757,6752323580377926148246),(758,124808731189362),(759,134155586912370),(760,134155586650226),(761,134154512908402),(762,124258908258418),(767,113652751966364216383438932),(768,7504793646992721488619139450109992),(769,549474891821482001),(771,1117019715275235442),(773,1540347077950373975),(778,11806758416042317692960),(779,1121496924475826326),(784,131954280898624),(786,7932937721842857205875),(788,10552519497145412935712),(794,3539066),(799,213856219643910),(800,571996609764109550677930729494),(801,216055242899462),(802,213308745809960),(803,222652312666118),(804,224851335921670),(805,224853617901608),(806,3837386685927330725902),(807,34156139261156903793066016),(808,3514655),(809,3547451),(810,91583030719768198914506766),(811,4501469454986473979918),(812,1292558934397468686),(813,55315034689386229911437448),(814,3383583),(818,1035934029718085774),(819,67071954305038),(820,216057524879400),(821,218256548134952),(823,8195009592381048160960178007932968),(824,3186983),(826,3186987),(829,3431499767861029175324),(839,103916399558813),(842,15168037003),(845,3547447),(846,3350841),(847,3383611),(848,3416379),(850,8043694750228364476572),(852,5905793041),(857,3547457),(858,3318091),(859,117277610963797497126060049),(860,222656742391880),(861,102816283836462),(862,8485970702149616328786),(863,224306009833544),(865,100948626730101158072352838),(866,102266997989527),(868,3383631),(870,360328654267564046),(871,3514703),(875,3383639),(876,1116998272919207993),(878,3514711),(880,13557440685),(881,166029477404714),(882,1080988170014261420),(883,3514715),(885,132506319544525),(887,11806208973589243494429),(891,124259512213643),(892,824256599686324359),(894,36573880323514957748928556),(895,12618036868312149450837),(897,67073363673114),(898,1080969475833340048),(899,3481959),(904,118761685377159),(908,1035946124077547667),(911,19647258430258388293386262),(913,1099002566443196530),(915,3416435),(916,3449203),(919,91276076326414622486913038),(920,1360184397399375886),(921,1085463728873414795),(924,3449191),(928,1117016964952383602),(929,333304857480085518),(930,1179663),(931,549474892694028320),(932,396360752640032782),(933,3407994),(934,3440762),(935,3473530),(937,15090724729618744713230),(938,119859653066785),(939,3800281511003024523289),(940,1085470326144606353),(941,100065222246415),(944,981890284366291008),(947,16107307089),(948,96722109214379864847237176),(951,10470228001),(952,1116992773347090489),(953,571996609764109550677863374870),(955,117659959230487),(956,9150566928849776115802),(960,14832845001),(962,126456722931745),(964,8486475169636828995731),(966,455612715245090992391564951686),(968,1080983769819603056),(970,183626025746502),(971,4501550525277861707808),(975,549465545972727846),(982,1117010367815032890),(988,131956025802833),(992,118210990121095),(995,981902378725490711),(996,111611974221965),(997,1117024663345430617),(1008,1771099123350495248398),(1014,14832836817),(1015,1360149213027319825),(1016,3383655),(1019,517964540790104090),(1021,1017933924591100018),(1022,14315218372491477352488),(1023,36574175471417937675730958),(1025,8375772172352155369586),(1026,2941215),(1027,2398328957551801221134),(1028,36876702119262770260467744),(1029,3449209),(1033,119311441690777),(1035,3088671),(1036,396360749821411350),(1037,4464621029224144437273),(1040,3732409073848838952774638649884808),(1041,1035947773545725979),(1043,508955141370929184),(1044,3383418),(1046,549487538889867319),(1047,549505682778030136),(1048,9150666008041578266656),(1049,67076115529760),(1050,1116976278659530784),(1051,36876702123784514380169248),(1053,8486322008206566809616),(1056,1117016967099867250),(1057,3547423),(1058,911160443089511307411196608584),(1061,11142297321521979711530),(1063,127008760848519),(1064,11806425149669892284448),(1065,3506298),(1068,1080983769819512859),(1069,1121499123834757255),(1071,1288149352677900302),(1072,9150666051479267565703),(1074,1044962120431952007),(1075,842271545871089778),(1076,11437526296992653131814),(1077,1966161),(1078,1121523314097250473),(1080,7121285482350571135129),(1081,14362288217),(1083,9150666051479267631279),(1084,2398346971950310670350),(1086,3514721),(1087,36573400636101000828477472),(1088,15975272216737939382304),(1089,3481935),(1090,93693927983656080322551830),(1091,31133049948863736691679246),(1092,3449143),(1095,102814874558598),(1096,3210111812980367835146),(1098,3394597262067920928800),(1099,3481903),(1100,62128581517359),(1101,36574286084320138514333728),(1102,990912328639144083),(1104,2029367048981885141006),(1105,869298093518168209),(1106,3449175),(1107,2810143),(1110,4501469454986541129742),(1111,3547439),(1113,1117010367546597430),(1114,950326599370039346),(1115,106114953125934),(1116,106114751733806),(1117,213310893555784),(1119,96768432914478),(1120,31131869222130632009891854),(1121,129755929600175),(1123,129757875617906),(1126,3416411),(1127,127007687327858),(1130,333304858486767638),(1131,3210102802481504583694),(1132,1040432130981970062),(1134,2398328957551801188366),(1135,116560246309013),(1138,67072356958222),(1139,7121285486749087408273),(1140,1042382087290659613793833115686),(1141,3481969),(1143,131957301846188),(1144,120402764980251),(1146,8486484158686758821927),(1147,3039543),(1148,1540287703248683063),(1149,102816753819802),(1150,16624574905800796888285198),(1152,1918659564040838266886),(1155,8892371075658583056529),(1156,36574286156377732552253472),(1158,3800277003555106455574),(1160,13208332681418425950255),(1161,36876480515125760764362774),(1162,15167873163),(1166,6490532023206920968054703158140934),(1167,11437445227251558137903),(1168,132506319282349),(1169,85220338819104),(1172,12323397936960361390094),(1175,9187464955233519591538),(1176,100617059360889),(1177,12323397936965059477518),(1181,842273747041992818),(1182,869297544030929050),(1183,96722588789153246367678496),(1184,96218878623889),(1185,986407080079573106),(1186,549474892425592864),(1187,1017933926604423282),(1189,118211594494102),(1190,544750443698991235197847158899),(1191,1425423),(1192,7121285486748886106257),(1193,120410617782426),(1194,549474891888713760),(1195,1540297599927115798),(1196,8892371076209278574706),(1197,8080619744874295721998),(1198,67076384030752),(1199,869297544366366874),(1200,183623811121199),(1201,132502896615590),(1202,2066283061724913516558),(1203,1017933926671949939),(1204,986406526431354994),(1206,396360749821411342),(1208,193520154026016),(1209,100615380738099),(1212,193521630543904),(1213,396360752640344096),(1215,127006882013353),(1216,202317723697256),(1217,508947441970757646),(1218,193522167259168),(1219,50031738748950),(1220,277330306866150151540777033775),(1221,100616656593031),(1224,549471593488007194),(1226,549469944556175382),(1227,118761685926023),(1228,1396163716999209010),(1229,1117016966630621298),(1230,109413756493959),(1231,1040434330005020807),(1232,8486331036855090659496),(1233,36874635840718940101935126),(1234,1288077325875019802),(1236,8080516178031825715357),(1237,1771099123350495215630),(1240,1121523315976364201),(1241,1121520564311597170),(1243,67077793349720),(1244,1044962121505898610),(1246,16643727447),(1247,67073363623958),(1248,1441187618846343197),(1249,3394597274163891191830),(1250,120960977617101),(1251,1117019715409690738),(1253,28110587807869520008265734),(1255,67076383965216),(1256,1499200),(1257,1040449172807925874),(1259,549489186680725533),(1260,1504264404861640778),(1261,98416425255046),(1263,157232310468625),(1267,67072356990998),(1268,549474892694093856),(1269,131956563747018),(1270,100955858448327420332474385),(1271,1035947773545898086),(1272,792729753094414482),(1275,990912329042026610),(1276,842273747780182166),(1277,127006881923186),(1280,931039717331005828323848421448),(1281,28723535963),(1282,15975173128199684227086),(1283,2454448892348718271449158518186031),(1287,8523377665534265466995),(1289,183624683593798),(1290,15090940898555117887506),(1291,6937411062853300212682059015684176),(1292,869298643475431581),(1293,12323911278598405324870),(1295,118207567044679),(1296,98967926169768),(1298,120960977428619),(1299,1072111387911702669827462397966),(1300,50033148010510),(1301,193520154116173),(1302,127008761258150),(1304,1040450275608019079),(1305,6899902032168378056819),(1307,414375148330893334),(1310,103366643654795),(1311,183623408033806),(1312,1540287703315832914),(1313,1017933926738837618),(1314,66498041368780108440174737),(1315,106115422855322),(1316,972895729294139506),(1318,27716902971),(1319,842274297670320242),(1321,121510733349021),(1323,8560329705972183711912),(1324,6863013045421294633075),(1326,1540294300318351379),(1327,136903762043084),(1328,136349106503695),(1329,1040450275608289415),(1330,136349106503713),(1331,6936818044912748806259),(1332,10588822941716588077070),(1333,3320756248072293531654),(1334,846851936420352986765767344204),(1335,131954280636463),(1336,134705007009907),(1341,130306826453197),(1345,117655462436947),(1347,195166803951656),(1348,1017924578943811722),(1349,33851841631294956146851856),(1350,986399382491603098),(1351,8855274891987391037472),(1352,1288077325875019790),(1354,8523413684433464967307),(1356,842266599142613106),(1357,131955958956064),(1359,1585333595127021600),(1360,981904029939548275),(1361,1292580925569687590),(1362,12618090910408166268950),(1363,12618090910408166268998),(1364,13577348635934461657136),(1369,1072111384775679615552410804238),(1374,157233317150742),(1375,508955139558866966),(1377,127007150391410),(1378,869290946491195534),(1380,96768768483467),(1381,544986136809275417),(1382,224854087524358),(1383,1747432393037717551),(1384,222657211752454),(1386,102816485294234),(1387,986394433816969373),(1388,9150454352606544199696),(1389,103366643802266),(1390,7933045803835532099719),(1391,124807925784691),(1392,102816082509966),(1394,1017933376177651850),(1396,846779544618819698),(1397,106115557032093),(1398,15532703509397612847191),(1399,1121520564580032626),(1400,1040428282691272873),(1401,103366643761299),(1402,106115288629401),(1404,981886976502530074),(1405,8523382168583801094294),(1407,864795044317896860),(1409,124258371403944),(1411,1035946125889290383),(1412,1035946125889290374),(1413,1040455772025577647),(1416,1117016964818419826),(1418,1040432681274695830),(1421,131957301944492),(1422,8523238031401197641866),(1423,1040449725651321031),(1425,164380478373928),(1427,9150620988537844391975),(1428,11437499272096421175334),(1430,11806461178467179749408),(1432,1080988167933608090),(1433,127008760782983),(1437,6936818046562150465651),(1438,986394433817034909),(1439,11437499272096353927190),(1440,15168282794),(1442,1504258906229702670),(1443,102815478431790),(1444,67073363673110),(1446,1540279456911474743),(1448,12886081569),(1450,132506319167658),(1451,3209985700644520198158),(1452,183626025746446),(1453,4169432591650293104678),(1455,85221816000646),(1456,106115422871725),(1457,981884784526180375),(1459,986399381686542483),(1460,1040455773099180166),(1461,8080642281020750618738),(1462,1035945574924869696),(1463,127558852329586),(1464,102816753819818),(1467,842269349196808334),(1468,14631010397),(1469,104576584920183949532782618),(1470,1117012564556595289),(1471,9150634525731381903510),(1473,986406526230118514),(1474,968374537145409671),(1475,1017916332539568242),(1476,1017933924859535474),(1477,990912327095312498),(1479,132504708554922),(1480,132506319184045),(1481,120960977182859),(1482,16644751449),(1485,132505379938449),(1486,12483256435),(1487,8855423554761667068018),(1488,990912328974811250),(1489,1121524412602171542),(1491,869297543829495962),(1492,1117024664621293736),(1493,136353804386393),(1494,1914087023150120998),(1495,136355885293683),(1496,14630740083),(1497,1017931725836279922),(1498,950359589014364275),(1500,131953609809974),(1503,1040455772226789511),(1505,1277985),(1506,157231907782663),(1507,990912328974835826),(1508,102265051635847),(1509,1179729),(1510,72844680538322124993282214),(1511,13208337187767973240879),(1512,1080990916712718450),(1513,842273747645841542),(1514,15435751495),(1515,9150449853955188408377),(1518,4501514517371563663377),(1519,767611684168065468537604784168),(1520,136354877808745),(1521,126458535567499),(1522,4501523500381562552346),(1523,103366643810479),(1524,981870491076845706),(1525,106115557187752),(1526,1085494515534741673),(1527,72845455256526777952116872),(1528,534848433988481306033139097735),(1529,14905261979072161218600),(1530,842273747646120104),(1531,1342132616232787978),(1533,4501298320400194076704),(1534,120410617634955),(1535,1085463728873414798),(1537,6899906535768945041562),(1539,20272045438437753409548827894585835526),(1540,119856431841313),(1541,302077016807165047668648181775),(1542,299615645461855733345564278798),(1544,4538407984628530274336),(1548,1040432681274720431),(1549,8080646800015419990151),(1551,1040437628540108969),(1552,8080516174183870578843),(1553,11437499272096421175318),(1554,842274846889312426),(1555,106397795105121392669229070),(1557,50031738748942),(1565,508957338582122518),(1566,183623408468015),(1567,1504258906229653551),(1569,6125438744705404038538038238920710),(1570,1292580925502537766),(1573,11806425149670160719904),(1574,132505849667754),(1575,62871263855890825760309384),(1576,15168053418),(1577,6899911046515666370695),(1582,216198623187435542),(1584,539805937133561809179447034001),(1589,15168258091),(1590,16644964417),(1591,227056735043598),(1592,131956563468463),(1599,1842038771873669164),(1601,126454038577185),(1602,869297544165146785),(1603,213858971246598),(1604,1179681),(1606,9866182799),(1609,8188035089),(1610,213858702778378),(1611,792729752825872427),(1613,792729752825061391),(1614,767614100285683728870908674075),(1615,2176950012070290743302),(1617,302093943761041154617943261201),(1618,136352327729185),(1620,4538317926931043188750),(1621,126456051392551),(1623,72845455256526777952116878),(1624,1040432681274704047),(1632,1734183115005916004366),(1633,3209985700644520198170),(1634,13208332681419566800943),(1636,7084391993653597536410),(1637,47833655017494),(1641,95665699160086),(1642,1819486138248028170),(1643,1585403417940647968),(1651,4501514496481178279968),(1652,1085466478122467473),(1655,25390246441301327309316143),(1658,100616455241785),(1660,91276150149420264703877134),(1662,549489187485909018),(1663,119857237680263),(1664,11806997106822568337440),(1666,66498483964537087903039633),(1671,14631256187),(1672,1044962121572728967),(1676,517946946456313882),(1677,55616823422429918951276689),(1679,13872496536164938293303),(1689,10470162465),(1703,12886147105),(1704,981886985562972214),(1706,1080990361923018823),(1709,1117012566838542363),(1712,16644243545),(1719,10201727009),(1731,67077793316896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c16b8baf05f5 0x5bc0bc84ff0286 0x2c01e8067023e 0xd2c067808b0072) (w 0x57c04f81bb00e2 0x1b4151801d031a 0x7403682a31432 0x2f1a00ec1950f26)) (q (w 0x74644403994a6 0x19e4098942803b 0x250c2488a7b1025 0x9c41008a2080db) (w 0x23ac2e2408b84de 0x7600e81768137 0x28405282030081 0x77c149805a8083))) (q (q (w 0x3c4178405b85ce 0xf440638d04813f 0x3c4066848b09ae 0x29639987988143) (w 0x2a05cc2a10f31 0xb4c1c140c592d2 0x3c613f83de819b 0x740c685990931)) (q (w 0x261c4b883bc820b 0x279a083c8290de2 0x130c50a41138266 0xa543cc411581ca) (w 0x4665b08798822f 0x1e62099cb770f31 0x1fdc3dd414390da 0xac42ee4153874e)))) (q (q (q (w 0x5660e28cc50616 0x23920afcabd0f31 0x64c3cc41678446 0x5d6570879882df) (w 0x131a0afc19302bd 0x202c44488a5027e 0x64e5e88798827f 0x5ca0eac47306bd)) (q (w 0x58a0b9c0710522 0xf5c0418187009a 0x220c50984571482 0x20cc0748843114a) (w 0x18d43a6874f12ba 0x199a100c3d907e6 0x19dc3218083026a 0x308c185832b039a))) (q (q (w 0x73631a869b0576 0x29b2101c0eb167d 0x25e422c83d91426 0x86614a82188427) (w 0x2c52111c4e5106d 0x3ac3d442918116 0x139403587dc8527 0x454097429582ce)) (q (w 0x2a8c54841158d9e 0x1564324870085af 0x77c173829085eb 0x273c221851c8523) (w 0x35c03b829085f7 0x214c32889e7030e 0xc4409c87b68623 0xef2195c7d71762))))) (q (q (q (q (w 0x25c43da879b130a 0x1ea21a5c85310fa 0x279c17d87eb01a6 0xbee4298651030e) (w 0x1d2c466836f8482 0x27b21bac32b1762 0xbbc3e3845b09be 0x2cb411b803f078e)) (q (w 0x2fec19489850576 0x1ebc3dd87d50f42 0x16ec2af832b06ea 0x214c43e86cf0ca2) (w 0x1cd431a869b0d66 0x5dc1288bb11052 0x214c328885e807f 0x2ec401f87990112))) (q (q (w 0x24240e7403f82ee 0x19dc2c085f90712 0x190c38986bf159e 0x9e400986490c7e) (w 0x105400a8c3c846f 0xd9433786b50c8e 0x2c4200ac23704be 0x8de2ad80550d8a)) (q (w 0x28b411b857107d1 0x156c0ef89591616 0x233401f836f046f 0x217a01fcd0f0e96) (w 0x194401f87990112 0x1f5c0bb8d0f10a6 0xbbe6468a58807f 0x1f3a195c33f0b7d)))) (q (q (q (w 0x35c075833f80aa 0xdd657c879886df 0x1adc15e838b17e5 0x153a15ec63f0c8e) (w 0x44188438390fa 0x273c32886cf0f32 0x11646c38a031012 0x2ec43d787b50f66)) (q (w 0x82409c83108743 0xc443cc42098272 0x77c19543118e06 0x2df43cc87cf01ee) (w 0x11646c38809084a 0x8245d887d50fa6 0x8265d8803f0742 0x27a44ca82b50321))) (q (q (w 0x1ecc27587970696 0x2a3c3da879b17ae 0x41c27780fe8323 0x1274258814e81ff) (w 0x6a426b8a0f0142 0x280c37382fa8143 0x644083c1391762 0x53e01f8bb10412)) (q (w 0x14bc06b83870141 0x27a43b487cf0ec6 0x273c26f8b7d132a 0xca42de86b30516) (w 0x1e5c22c8d870576 0x1f543e987a10c6a 0xfc104814f0f5e 0x1e72050c19f1762)))))) (q (q (q (q (q (w 0x2ec44c3831101fe 0x53e3d583a70f76 0x11641a2853100f5 0x210c223801d0f9e) (w 0x743e786e70c6a 0x54c42986cf0dba 0x1eec00e87cf1762 0x2843e187bf029e)) (q (w 0x3fc4c3407b807e 0x3fe01f87e48143 0x53e22c83530b89 0x1e640a9c55b10ed) (w 0x210c36780108323 0x18d44298d87139e 0x2262104c4590622 0x54c3cc80891952))) (q (q (w 0x2a0a9c4590412 0x292407b876300b6 0x328c3e7879914c6 0x109440484df16fa) (w 0x16e3dc87d51b0e 0x1ebc02d8c110321 0x4425b405b82a6 0x1bcc365818512f2)) (q (w 0x11641b7810f0cc2 0x1ec3da879b17ae 0x54e1b787a681ef 0x11640a98425067d) (w 0x3dc318898701ae 0xfc03d80ff00b6 0x19ec1e98a1281ef 0x1f3c06b838d09b6)))) (q (q (q (w 0x1b3c26f84ef09d6 0x16f44e789a313d2 0xca43d788531b0e 0x2cb41b1818482a7) (w 0xdbc08786ad0cc2 0x1e843dc832902a6 0x16c07b87af0faa 0x16e07f807b007e)) (q (w 0x1ee3b083a70621 0x1eec03d80a10f39 0x16c3e187ab0ec2 0x132203dc19f00b7) (w 0xadc0bf80831122 0x1394515854d0a62 0x111c41486f108b2 0x210c42986dd0dce))) (q (q (w 0x1eec00e87cf0c6a 0x1f0c01f87bf0ec2 0x28fa01fc05b00f6 0xc4403e8c9311e2) (w 0x16e42986cf0eba 0x1ee0ef82ef0521 0x2c2e5899d10c9 0x236413781830452)) (q (w 0x239411e8077063e 0x18d40ef807b01ae 0x4d4098801480f7 0x22bc47288530d9e) (w 0x1c0c13a82790c6a 0x1dac00ac98506f6 0x1e64044831704fa 0x1bc4393805b00f6))))) (q (q (q (q (w 0x14242af88290e96 0x6ea02dc5bb007e 0x35c54582e703da 0xec411e817b0712) (w 0x258c18f800b076a 0x77c658818f1592 0x25c2dd82510542 0x1bc400a407b8d66)) (q (w 0x22bc359830d1052 0xc4400ac0890c6a 0x1edc3f5807b0f32 0x16c31a874b0e4e) (w 0x16ec01f85090abe 0x1e5c3d4405b973a 0x3de31787eb00f7 0x3fe10a86470cf9))) (q (q (w 0x19e433788f717bd 0x135c249800a82a7 0x4d435484df1462 0x39c0a986470086) (w 0x25943e780d701c6 0xca4141828716ae 0x157c3d4876d0576 0x3dc3f5803f0c5e)) (q (w 0x3de3a2805b0f6e 0x520bdc6030ed5 0x18bc381874b0e4e 0x18bc07b817b002b) (w 0xfc284855f0f6e 0x81454640f78b76 0x326c1b9417b9726 0x294c0bd8127100e)))) (q (q (q (w 0x35c3e787930362 0x308c4cc81c7037a 0x1aac0a8869f10d2 0xca415d862f076a) (w 0x2a2c0f783e282f7 0x25c2dd838b0712 0x54a0bfc3290c5e 0x4c0f782310c8e)) (q (w 0x1a7c4348c2306da 0x5fc59686ab02a2 0x18bc2af81350262 0x3fa009c3290576) (w 0x61c1b980ff8106 0x1a6434986510d42 0x39c54581ef1652 0x6941c5838901c6))) (q (q (w 0x16ec0bd801306ae 0x1e64150862f012e 0x543d483290576 0x3dc3db87eb0a12) (w 0x157c01f85bb00b6 0x5638d814e8027 0x1ff2009c0130c79 0x9e413a81f5190e)) (q (w 0x59c381831701d2 0x271a02dc4e50112 0x321c4a380e903aa 0x142a07bc55b024e) (w 0x1bc435c8a010952 0x197422b84531016 0x3dc0c3896d0cc2 0xe9456786690e1e))))))) (q (q (q (q (q (q (w 0x2242af831f0662 0x53e13a827909ca 0xfb440585810bfd 0x19141e886ad0bfa) (w 0xec444d870d0e5a 0x49c1b180f7128e 0xec207bc55b0abe 0x1aac30e861f032e)) (q (w 0x198432e84571016 0x53c07b818712da 0x16c1b0827904ea 0x8dc3cc808909ca) (w 0x16ec3db855f0fd6 0x4243e7855b0dd6 0x269202dc013007e 0x1ab43308b2d06c6))) (q (q (w 0x59c3d48329021e 0x16c14987eb09ca 0x4c01f81090f9e 0x302a009c63d0f6e) (w 0x2fec47282850512 0x16e43f87a8807f 0x1f1207bc0eb027d 0xb2419c40138026)) (q (w 0x4262ad8947091a 0x4e3e2819f0025 0x4fe28589790fc5 0x4ac1c682c11381) (w 0x6220a7c8290d56 0x2e0c3e7415181ce 0x5ee02f87b282a7 0x61c1868c87159d)))) (q (q (q (w 0x1ae429b83e082ff 0x60e1c781b30c96 0x3b20c8c62500ad 0x13ac42240ed865e) (w 0x11646c38979130a 0x6ce1398c96832f 0x1e64150893104dd 0x1b9c09c82fa838f)) (q (w 0x7b63eb81d590a6 0x63c102c0610ed9 0x63e02b89310322 0x4c40bf816301d9) (w 0x1c0c044840f026a 0x63c3cc8a891692 0x22bc42986510aba 0x343ef800505fa))) (q (q (w 0x20a4355863500ae 0x277a076c7eb173a 0x7145458645190e 0xe241c581c903de) (w 0x1ea415d8b2d10d2 0x3b43f5807b0fbe 0x20a435585bb0f6e 0x1d3444488530ca2)) (q (w 0x65a03dc013173a 0x1f9441486f10e36 0x4c5ce87df0fd6 0x25e203dc7c500f6) (w 0x312008c4590022 0x25746b080ad0492 0x124417289530a5e 0x14bc3058528818b))))) (q (q (q (q (w 0x3143e78b950a16 0x1b7441486f1024e 0x4ac3c987df10a6 0x1ec12087b70fd6) (w 0x24c418d40c58026 0x58e68780c481db 0x2e0c0bfc0fb00ad 0x6f410681ba831f)) (q (w 0x2fbc32d831f0aee 0x6a41d885610ace 0x1e0c35987f101e6 0xc437d86f104e6) (w 0x142c44a8acb08d2 0x72a018c52f14a6 0x15fc4418707187e 0x103c52086bd0db6))) (q (q (w 0xc4294852b08e6 0x1db438086790ab2 0x184566864717aa 0x63c00680ad0f9e) (w 0x4c409a812700ae 0x1e4c3ef82fd06c6 0x4c31e87eb0256 0x1edc0b180c500f6)) (q (w 0x35c07581528063 0x1ea4194871f00c3 0x220c4ec41538fd6 0xd8c01881528323) (w 0x3140b187b706d2 0x22a018c07b024e 0x7745c2831b0586 0xa1460340c581f6)))) (q (q (q (w 0x3ee5fd80830512 0x22a03cc0790579 0x26420a9c0ed1262 0xc7c15889450366) (w 0x15c0768931170a 0x54c161831c81db 0x3b41ba41539262 0x58e4f380d701db)) (q (w 0x32bc053865b19d1 0x1db422881a9005a 0x18a40728a9f00f2 0x2c43c981630f9e) (w 0x30ac007807700ae 0x20a437886ab0fae 0x279c06b88530ca2 0x30ac03b80ec80f3))) (q (q (w 0x1fac4f380d70fae 0x2c600980310f6e 0x1f9405882230f9d 0x1f7c3db807b00f2) (w 0x1e601887eb0026 0x1e43d480a10fad 0x1e668787b70fd6 0x286179835d0349)) (q (w 0x1dc3f58153129d 0x279c32880d7030e 0x2c6018807b10a6 0x250c4a580391025) (w 0x1e4c3e787830922 0x1ea40a780eb01ba 0x2c44f380d70f6e 0xe603c803100f6)))))) (q (q (q (q (q (w 0xf4c5d0840f0e85 0x2f244a584dd14a6 0x124402b818f02fe 0x142c1668a408163) (w 0x1d0c2078057015a 0x1bc405887cf07b2 0x61c330865d114a 0x2240e340ad8fbe)) (q (w 0x18f405680770e8a 0xc403d80130fd6 0xa4c3e7401380f2 0x2c619d87e2815b) (w 0x25e426f852f13ed 0x12dc3ec40ed896e 0x1bba0a9c4e512ae 0x153c3c986fb0d66))) (q (q (w 0x105c5d0852f0a7e 0x1e0c4a184df1026 0x35c07580dd0f9e 0x1fac3d483290142) (w 0x1e401c80130f6e 0x1e62009c07b0062 0x1345354031811a 0xe65a2844f0842)) (q (w 0x3d403cc09f0015 0x4e00987c480f7 0x132c04180b70745 0x1b74328818b178a) (w 0x1c7425e8aec811b 0x4a050c4e50e36 0x2de31b801382ee 0x58e615800f01f5)))) (q (q (q (w 0x5fe376837b0a75 0xc420c7c2890769 0x279a0cbc0190482 0x1f5c3d4824102c6) (w 0x640cb87e50f6e 0x63a0b1c0b70026 0x21c0a8418f864a 0x3e607c82f082a3)) (q (w 0x136c27a83ed07d5 0x14c406b800f08fa 0x30ac67e813709be 0x194441989cf130e) (w 0x18943f2885308b2 0x4e425f80190c1e 0x1edc00c83ef0f32 0x65e05b801302c6))) (q (q (w 0x2244324812f154d 0x14c4024800f01ca 0x147c4c38c2b19fa 0x1b743db81390982) (w 0x1f3c00c88530dce 0x1f3a024c013032e 0x1243eb41978426 0x210c49481888093)) (q (w 0x69637886c90df6 0x3141e9823f0015 0x35c03b84df09b6 0x261c6158d870e72) (w 0x643f287df0e9a 0x31600c847501f2 0x214c4c381151b0d 0x130429987e508b2))))) (q (q (q (q (w 0x643db80c50f9e 0x12405b81630026 0x3ec3f240498fae 0x261c615800f0f52) (w 0x24ca062c7b70032 0x1b3c06b87c701f6 0x214c01f80e709be 0x1ee43d087d31066)) (q (w 0x6405b87b7018a 0x344201fc0490026 0x27ac295404983c6 0x541448600818b) (w 0x24fc1c4838b06b6 0x1edc2af860f0fca 0x1ca441486ab016e 0x4c00c83110e9a))) (q (q (w 0x27ec0138ba2802b 0x106c00581e316de 0x26c43fd89b31606 0xfc00980150ab6) (w 0x9e0978200802b 0x15742b5862509e5 0x1b3c36e819701f3 0x20a442987990de2)) (q (w 0x643d887b302f6 0x3e208ac5090026 0x247207cc03f002a 0x9e413a877d01b6) (w 0x1c0c5a4831704fe 0x3e43cc82ed0112 0x4c00c88290d56 0xfc00a80b7022a)))) (q (q (q (w 0x3a4566802681b7 0x19441bd88e5030e 0x114c19940e990a6 0x2974023802702aa) (w 0x6442986dd07b2 0x9ac19940278026 0x20a4378802708b2 0x19241ec80130032)) (q (w 0x297407480870106 0x6442986dd07b2 0x36c3e787df0026 0xfc28480b7022a) (w 0x3b43f24027802a 0x1bc401f80270c6e 0x11e00980191052 0x284c0728a15025d))) (q (q (w 0x25e43ef83d900d6 0x1f3c3f284591b0e 0x214c37886cf008e 0x5428480191052) (w 0x4c01f80270c6e 0x1c6c1c88746802b 0x2b340c340279052 0x214c328815101f6)) (q (w 0x11c253817e808f 0x1bc46c3897901f6 0x19440a8814f1052 0x643db87e510a6) (w 0x4c05b87a90a12 0x1f5a009c015007e 0x561b787b7130e 0x1e843cd863903a9)))))))) (q (q (q (q (q (q (q (w 0x5603880151aa2 0x545d8807103d9 0x152c1d6403f8c72 0x4dc1a581130c7e) (w 0x1ebc4c2897102a2 0x194431c803f0f6a 0x1c441488530de2 0x1e8201fc0151762)) (q (w 0x18e4038879b020e 0x3fa00ac015007e 0x34640c3803f8466 0x194407380e317ca) (w 0x1faa023c62f10a6 0x115c45d806b8bf2 0xf4c2f0844d190e 0x1b3c26b84db08e6))) (q (q (w 0x18bc3a6872910a6 0x1afc03585e08107 0x257422b8acd1396 0xdec04184df1066) (w 0x35c02381350302 0x1d3439482bb01ce 0x105409d40478c5e 0xdec56681350d8e)) (q (w 0x18bc02380890e06 0x38c07585090abe 0x18ec070404781ce 0x1f3c02387b680d7) (w 0x2c7a023c01501d6 0x20e26b84db090e 0x6f413781cd15b1 0x21c09887990616)))) (q (q (q (w 0x2d24444807700fa 0x18bc3a688e513ce 0x11c3db855f0576 0x5a203ec36f008f) (w 0x59a043c63b00e2 0x5404387cf137a 0x21e03e804719a6 0x1bdc43088410015)) (q (w 0xc2a05bc63b0ab6 0x5aa06dc25f06ce 0x28b45b483d1000a 0x4241e180db037a) (w 0x36e3cc80710ab6 0x2a7a070c0710249 0x1ed407087cf00d6 0x222444b86f101b6))) (q (q (w 0x22433086630cba 0x21c05b8799157a 0x18e403e8015008e 0x5403887a8802b) (w 0x11e4098082802b 0x96a035c5050a41 0x18bc31a88af07ce 0x94c12c83c480fb)) (q (w 0xb8c2ef408384e6 0x1c04041807d0aae 0x80c0e181bf159a 0x22243948653063e) (w 0x18d44ca817d0262 0x18bc15d89bf0e9a 0x1ea4075818d0abe 0x5400e87cf00e2))))) (q (q (q (q (w 0x2d3421189ca80fb 0x20b44db83d507b6 0x21e02688530dba 0x2d6404386390f59) (w 0x2e744df88530d9e 0x3ac03e87b30112 0x743e780710f52 0xa74644407d802a)) (q (w 0xc7c10181bd04c2 0x18d44ca88890ca6 0x63431782bb0e9a 0x1f3c03887a901d6) (w 0x1e6400a87b7003a 0x1c041ca407d80fa 0x4c456682110c8e 0xaec68c826d06da))) (q (q (w 0x18d4329874d0e52 0x33e205bc1c30c5e 0x20c05b891302fa 0x1f631d807c8107) (w 0x194c457818d0105 0x3ac4ca831f0c6a 0x1d3444482030576 0x1ea400e87cf0c5e)) (q (w 0x4e4604408380e2 0x6f4397830a816f 0x31420b83d1145a 0x2224075812702fa) (w 0x1f3c31a88af0e9a 0x1e6407583fd003a 0x1f3c42986510ab6 0x38608487a9003a)))) (q (q (q (w 0x1b7c457869b01b5 0x2e544cd8473169a 0x1c43d480eb0112 0x1f400a801d0f9e) (w 0x196206dc0190f32 0x3a6450818b06ce 0x5408480db01c1 0x36e038807d0ab6)) (q (w 0x103c1e98a951511 0x21643dc8b5912c2 0xff43cc817d0272 0x3ac42986510d9e) (w 0x743e780710f52 0x1f42ad8799002a 0x36e06d8d0f01b6 0xc2c18f81bd04c1))) (q (q (w 0x194c3a68889132a 0x47c5d540e18c6a 0x11cc06180bd169a 0xc24158831f119e) (w 0x1d3436e88890616 0x6f44208d0f10a6 0x1ac43089d30016 0x36c2ad86390d2a)) (q (w 0x1c43d480eb031a 0x1f400a801d0f9e 0x80a00ac7b70c76 0x1f3c3d48083038a) (w 0xaca03ec071003a 0x120a041c27b04ee 0x2f62f285df094a 0x80c10781bd04e1)))))) (q (q (q (q (q (w 0x1dc3a6888917ca 0x1f7a061c0eb0cce 0x6045ac40db802a 0x3e620788530d9e) (w 0x2b143b38aa914c1 0xc2c03b81bd04aa 0x1c6c31c80f911ca 0xaec3a68889149a)) (q (w 0x157409380c501b6 0x1ea412087e5002a 0x1f0403c40db80e2 0xf42978a531062) (w 0x18e45c182e50f26 0x1f3c075829480f3 0x90400a863900f2 0x36c09c812b024e))) (q (q (w 0xfa03cc0710f52 0x3c68c8be501c6 0x214c32881870f52 0x1c4128807913ce) (w 0x168c56e8b08801f 0x137c4ae852f1742 0x2b41e184911286 0x194406b818700ee)) (q (w 0x1c4007885313ce 0x18e40f68079002a 0x1ec3c1400f80e2 0x1f7c3f287eb1036) (w 0x545c18793007a 0x2f542e0403d8032 0x645ca848f081e 0x1f9409380150f9e)))) (q (q (q (w 0x49c01e87cf01d6 0x4ac007862f1a1e 0xe0a01ec0710f52 0x15844e287090a5e) (w 0x16fc3c183d31026 0x35c06e894309ba 0xfe00c87eb0922 0x197403cc6f101d9)) (q (w 0x1f945f0803f030a 0x1c41e185550fbe 0x1b0a01fc019002a 0x332c25b8a13094e) (w 0x1f7409f845907b2 0x640a987cf002a 0x1f8a03dc0150f9e 0x1bc403d87d912ae))) (q (q (w 0x198c32e88a51106 0x1f3c07589a50cc2 0x343c00c8015007e 0x18bc318803d0f52) (w 0x2c2007c071001e 0x240419182e3116a 0x22b4594821103e6 0x2f42ab81c50cae)) (q (w 0x2b3431c87010daa 0x1ca409a81310302 0x2d2407580e70a12 0x1e643a688890576) (w 0x3c3cc8703001e 0x9cc2d383c4807b 0x83c18f81af115a 0x2ca43b1818116c6))))) (q (q (q (q (w 0x23d45ee830b193a 0x1c409c882310b2 0x22bc3a688890f32 0xaec00a855d0c6a) (w 0x3c3cc803d0e06 0xd94041884a807b 0x49c0308b48807f 0x18e46ad407b8e06)) (q (w 0x9ec1828c9f0646 0x195c45683650422 0x1d34444818101ce 0x1c400a88f51046) (w 0x21401f40838272 0x23d404188e50616 0x4e409a882310b2 0x22bc3a6888900e2))) (q (q (w 0x1ec38180150c6a 0x1ea40078799007a 0x15e40f3403d80e2 0x27bc3c8803511ea) (w 0x39c0c0806105ea 0x1e43ec403f824e 0x2240c488c10cba 0x2294378815280f3)) (q (w 0x2304330865d0fba 0x1e43e780891522 0xdac01f83690032 0x18bc31881350262) (w 0x1a5c17a8bac80f3 0x23042bc830b010a 0x27bc3c8803511ea 0xda41b5803f00f2)))) (q (q (q (w 0x18c431781350262 0x27144098782807f 0x2c2203cc49114a6 0x250c4a580791792) (w 0x37400a80610922 0x18607587cf01ae 0x2243ff8a1f12d9 0x1e4401a88f50f72)) (q (w 0x3ac3e7806113de 0xfc318862f01ae 0x540078799007a 0x3b42a1406180e2) (w 0x1ee04480e880f3 0x1974378862f00f2 0x54c5934079830a 0x1bc433088a500f6))) (q (q (w 0x1e43e781850cba 0xbd203cc0190f32 0x158c04280810572 0x23d42bc80e90616) (w 0x1e44f78791006a 0x61433088890e72 0x1e64038803f00c2 0x18c43178015001e)) (q (w 0x3e03887a9007a 0x2bac0dd807300d1 0xa5c14e82ff1a66 0x1ea40c680e1031a) (w 0x30a01ac17300e2 0x1bdc4b38035024e 0x66400e87cf01d6 0x1c43d482bb0aba))))))) (q (q (q (q (q (q (w 0x1e6406c807c806b 0x21c5ac4035806a 0xf63ec87dd09ca 0x1b3c00e82630f9d) (w 0x1f2c1f9403f90a6 0x1f3c075803d007e 0x7442986cf0f52 0xfe31c817d00e2)) (q (w 0xa741ec808d01c1 0x1f3c075818d14ca 0x214c03887a9003a 0x214c36e87df12ae) (w 0x1ea400e87cf01d6 0x142401f806180e2 0x5400780350c72 0x7144428656806b))) (q (q (w 0x1f3c31c803c807f 0x7442986cf0f52 0xfc0be801500e2 0x1ea43e780eb02fa) (w 0xd43a688890f32 0xf6038800f003a 0xf401fc0eb137d 0x743e780350f32)) (q (w 0xd6038800f0f52 0x30c070829d016d 0x63415d807d0f32 0xd43d487cf01d6) (w 0x3c00e874d1112 0xd4120403d80e2 0x1f3c5e28410806b 0x1f7c4298651003a)))) (q (q (q (w 0x743e780eb00c2 0x18631c80710f52 0xd4030803f0f31 0x743e78015007a) (w 0xd600780710f52 0x1b1a01ec0190fd5 0x8e450d861f18fe 0x270c21588830e6a)) (q (w 0x260436d86d70b8a 0x2f5426480a108b2 0x1f945f087df09ca 0x743e780eb007a) (w 0x5400c80710f52 0x3c01a862f0c62 0x128c4ae400f8c76 0x660598308802b))) (q (q (w 0xc2a007c00f0f6d 0x1140e280850032 0x8c43238cd48033 0x60432b88ad0096) (w 0x62201ac0e301ce 0x210c34d81850032 0xf662680668033 0x11644bc83d90295)) (q (w 0xb5201fc4e309c2 0xa743cc40458926 0x19e10e879880c3 0x1e62034c1dd0f31) (w 0x74c3cc407383c2 0x1ee432879880f3 0x1e6203ec2690f31 0x9c43cc4081853e))))) (q (q (q (q (w 0x21e0ef87988107 0x252046c2650f31 0xa643cc409584a2 0x2b61288a568143) (w 0x1e62058c8c30f31 0x9442b740938126 0x2de57887988167 0x1e6205ec9f10f31)) (q (w 0x2e443cc40c38826 0x36e5ff879881b3 0x2682070cb6b0f31 0x30943cc40e984a2) (w 0x3e6610879881db 0x1e6207dcc850f31 0x86c3cc40ff876e 0x42634a8798820f))) (q (q (w 0x1e62089c28d0f31 0x94438c41159592 0x49656d8798823f 0x1e62095c9410f31) (w 0x2f9c3cc4131857e 0x4e612881ea826b 0x1e6209dcbed0f31 0xddc3cc414b88fe)) (q (w 0x54660c8798829f 0x1e620a9cbcd0f31 0x13ec3cc41638536 0x5a6638879882cf) (w 0x1e620b5c6650f31 0x16143cc417b9992 0x5fe4cf879882fb 0x1e620c0c9630f31)))) (q (q (q (w 0x2c743cc418b8432 0x32e0658798832f 0x1e620d4c25104cd 0x7ec3cc40af815e) (w 0x22e04587988367 0xdc20dfcc1f0f31 0x5cc3cc41c384a2 0x71e16d879882e7)) (q (w 0x1f3a0e4c01d0f9d 0x1bfc50b41cb96f6 0x21f425b854d0392 0x1cd439d86c90dae) (w 0x1f120e6c5790c3e 0x4e0078013001e 0x3e009800f02ed 0x2b0a009c4e103ed))) (q (q (w 0x15dc5b741d395ca 0x7f405641d5837a 0x2b62ad840b16de 0x1120eec5af05d1) (w 0x4fc3e7404589fe 0x15ec34e8336827f 0x15940318027025e 0xb7c22f84591b0e)) (q (w 0x9fc414822519ce 0x18e10287de804f 0x5a2097c359001d 0x2e7a0efc00f0aba) (w 0x1e40b386bb0836 0x6ec45c807d01f2 0x3c11381190a06 0x78663681df0f8a)))))) (q (q (q (q (q (w 0xc42f6876712b5 0x5d40b386bb00ee 0x60a0f3c00f17c6 0xecc1a685c30476) (w 0x1ce4378871b0c2a 0x1b2427084e30d66 0x1e542e086d10d96 0x60e00783d908b2)) (q (w 0x193c53d83871005 0x2c437085af0b72 0x3c1398169044e 0x103c0c187de83d7) (w 0x5a42aa845903d6 0x1f3c3f2800f04e6 0x51c3c9800b01c2 0x89c0f380f9028a))) (q (q (w 0x18e43e2816917c6 0x60e00781df03c2 0x5140ba803102cd 0x2f8c0c1857d16a2) (w 0x3c0f081df0c72 0x78656b800e8307 0x3a0f3c2c5001d 0xe5c00741eb858e)) (q (w 0x7be1ce800e83db 0x3a0fbc221001d 0x89c00741fb8456 0x80e433800e8403) (w 0x3a0a4c149001d 0x5140074147828e 0x8161bc800e828b 0x3a0a0c141001d)))) (q (q (q (w 0x4f400742098736 0x8461be800e827b 0x3a109c381001d 0xe14007421586fe) (w 0x85e09782168433 0x3a10dc2cb001d 0xb3c007421d8732 0x87e10f800e8443)) (q (w 0x3a111c39f001d 0x289400742278caa 0x8ae51e800e8453 0x3a11bca47001d) (w 0x227400740b18162 0x8ee54c800e8473 0x3a11ecaf3001d 0x2bbc007423f9662))) (q (q (w 0x926170800e8483 0x3a049c093001d 0x24f4007425195d2 0x30e061800e84a7) (w 0x3a12acb47001d 0x23ec00741338266 0x9865b8800e84b3 0x3a132cbf5001d)) (q (w 0x2ff400742679806 0x9ae202800e84d3 0x3a136c723001d 0x293c007426f8d4a) (w 0x9de5f5800e84e3 0x3a13dcb67001d 0x314c007428397c6 0x386070800e850b))))) (q (q (q (q (w 0x3a143cb87001d 0x2e2400740ed81da 0x3e607c800e8513 0x3a07dc0fb001d) (w 0x4bc1c9428b9716 0xe0978002851b 0x3a148c759001d 0x2544007429391ce)) (q (w 0xa5e447800e852b 0x3a14cc871001d 0x24ec00741038206 0xa7659d800e8537) (w 0x3a14fca67001d 0x1aec0074125824a 0xace4d4800e8543 0x3a15bc68f001d))) (q (q (w 0x257c00742b9974e 0x4c6098800e8577 0x3a09ac135001d 0x1854007422d845a) (w 0x46608c800e857b 0x3a0a5c14b001d 0x53c00742bf90b6 0xb06189800e829f)) (q (w 0x3a0a9c153001d 0x28cc00742c3895e 0xb1e490800e858b 0x3a165c9f9001d) (w 0x68c00742cd89ee 0xb3e5d9800e8347 0x3a16ac501001d 0x59c00742db8a06)))) (q (q (q (w 0x5a60b4800e82cf 0x3a0b5c16b001d 0x5ec00742e1967a 0xb8e2f3800e82f7) (w 0x3a0bec17d001d 0x1d04007417f82fe 0xb9e56a800e85cb 0x2fda176c94d001d)) (q (w 0x62c00742ef825e 0x65e0cb800e8317 0x3a048c091001d 0x32c00741938326) (w 0xbce5e9800e8197 0x3a155c2ab001d 0x584007415b82b6 0x91e123800e82c3))) (q (q (w 0x3a057c0af001d 0x5bc007417582ea 0x7a60f4800e82df 0x3a0d9c1b3001d) (w 0x42c00741ff83fe 0x14e029800e8217 0x3a0b8c171001d 0x334007415f82be)) (q (w 0x3e0e3800e819b 0x6201ac12f0069 0x7441604019825e 0x23e43ee412f868e) (w 0x1f3c01988b309ca 0x8642e4814e8067 0x71e2ae81310422 0xea40b681650151))))))))) (q (q (q (q (q (q (q (q (w 0x18ec0bd41658c76 0x7f40b28b9b0a7a 0x58c0dd823900fa 0xb141738c8d0192) (w 0x3e20b2c175024a 0x4c40e381650b92 0x8040c1818b0aba 0xecc4d2879c8263)) (q (w 0x335a0b6c6b31086 0x3843e7816d0df6 0x9cc04080b90016 0xe1c0938147029e) (w 0x38610882190296 0x2f403c828302cd 0x8840b181bb00fa 0x62c09880e103d6))) (q (q (w 0x59a070c2010306 0x36c01882a102ca 0x15f45a881450226 0x62c100863b1a9e) (w 0x60a070c0e10306 0x32a070c0e10c6e 0xa8414d81530aba 0x1a418a40cb8402)) (q (w 0xea4130800b02fa 0x3e408b82650422 0xacc0658149028e 0x384038820101fe) (w 0x24c06140698306 0x3862ae80690197 0x3fe45c82990f25 0x74641877712ad)))) (q (q (q (w 0x21f411741138392 0x158c0058709022a 0x1f42aa81bd00f2 0x1f943ef81690af2) (w 0x94c45b8b790376 0x8ec3f580690572 0x18f4070820105ce 0x5dc15c879280f3)) (q (w 0x1e61008079032a 0x1574070c9150185 0x4c603c8069022b 0xbc45bc86f1027d) (w 0x2f4007865d017e 0x6ec03b88b9030e 0x49c16d817302d6 0x1e4034863d0402))) (q (q (w 0x143c0c8400f8262 0x3ac4ab89c30db6 0x139422c83d9105a 0x32943c2875503ca) (w 0x3fc08941318392 0x5cc16d87eb0376 0x1ea409881950402 0x44e42986dd022a)) (q (w 0xb6c3c180ff0375 0x2ec410081730332 0x1ea40ca81310226 0x3e03c8069001e) (w 0x8040be82610235 0x32e07080ca80f3 0x3fe5f4817d052d 0x159a014c02904a9))))) (q (q (q (q (w 0x279c27a830107e2 0x25e44b880110a62 0x210c3eb87df1b0e 0x214c36786f10c6a) (w 0xc9c414874f0e0e 0x155431a86b3057a 0x463f284bf02d2 0x154403b8c6f0de1)) (q (w 0x49c28b851302ea 0x35c51b411388b2 0x17b43668b070a1e 0x4560ba82a100ee) (w 0xa6388802909b5 0x2064098c0dd0f05 0x2a09fc4df09fe 0xa607f82f10052))) (q (q (w 0xa40028059015d 0x11640898115027e 0x443f281690fae 0x18e43e287a90c1e) (w 0x46007806903be 0x2762014c03f096d 0x1f7c01489790a1e 0x220c37888530fca)) (q (w 0x5bc331865d0ca2 0x463d480110f9e 0x624093807702e9 0x18e40bb4029830a) (w 0x3e008800f007f 0x30a008c55d0195 0xee42a740598212 0x26144b880d3192a)))) (q (q (q (w 0x197443e8029026e 0xca415e86ab0d62 0x1ea43eb87eb0f8a 0x18dc034800f0c76) (w 0xa5c0b34029801e 0x2d4405280db0062 0x4431d80290afa 0x3e00780690402)) (q (w 0x46034855d00b1 0xa626d8aa109b9 0x2340dd833d0581 0x14a02cc12f00ce) (w 0x6ea007c00f0022 0x4cc45f808303f2 0x26943ad401185ce 0x6c12a4067830e))) (q (q (w 0x28404c4017802e 0x88c07681bb0236 0x6e0c681ef02ba 0x1a61c3820f0425) (w 0x2360a381490015 0x6fc17381190375 0x18f41008099801e 0x2be05080b6814b)) (q (w 0x16e5bc805b0f89 0x1ea43e782d10f89 0x3642b684dd0afa 0xe1c0dd81e90302) (w 0x26403b80c90182 0xa8409282e7058a 0x29409d87eb02ea 0x1f3a04cc201001e)))))) (q (q (q (q (q (w 0xca416b405b80b6 0x125c05a828a8187 0x6ec12588c6816b 0x80409d821305ce) (w 0x26600780a50132 0x35c0c380770055 0xae42989e70ca2 0x1672052c08d0131)) (q (w 0x1cc0d8807b12fe 0x1bc466b40c982fa 0x3243e780670cba 0x5fc03980830046) (w 0x49c00780f9014a 0x8b2052c2010132 0x28605b80a116be 0x2de08c81ed0375))) (q (q (w 0x2fe05f80c709b9 0x3c05080b70c79 0x1dda063c0990402 0x279c06b84dd0f1a) (w 0x127431e806101f6 0x2c456f85b9079e 0x9bc0dc82eb04aa 0x84411e829d0346)) (q (w 0x2840638135053e 0x804093800f052e 0x26405280e11762 0x8c5d8802a8143) (w 0x28403980170106 0x264093800f014a 0x172c03d402b8402 0x2c03980830046)))) (q (q (q (w 0x2640a3814901f2 0x1ee00782010056 0x20c03e80b9011d 0x41c0a680bf15be) (w 0x1faa050c0e1052e 0x4d413b838700b6 0x1ec05082970276 0x3c04c82010056)) (q (w 0x1f5c5bc8b7a80b7 0xe1c0b640a59762 0x534052823d0dd2 0x16c1398081020e) (w 0x49c14b80a10f9e 0x804015809900f6 0x2065d885e880b7 0x204395884300cd))) (q (q (w 0x1f3c0f782110562 0x20c0c083e50376 0x16c0bf807319fe 0x49c03d80e10aaa) (w 0x804015813b0132 0x5c03c402b801e 0xbac6b78d33052e 0x2dc1e2821100c2)) (q (w 0x6fc08c81bb01da 0xa7a02dc18d001e 0x3fc00b87050036 0x50414b80bd032e) (w 0x16c0078145027a 0x80404c805b0afa 0x4f405e40178056 0x18ec5a8857d0172))))) (q (q (q (q (w 0x80404c802b002e 0x156c62880bc802f 0x80400b800f0592 0x6e1a080178132) (w 0x54c08b80ed02a1 0x6c043820100fa 0x1ea200bc00f002e 0x12cc315831f16ae)) (q (w 0xadc09585470ad2 0x23c0b480af0376 0x254c57d8a710f9e 0xac45da80770a52) (w 0x24c10980110182 0x5c17382c50432 0x5ba008c201001e 0x4b428d401b988a))) (q (q (w 0x2ec400d87a108f6 0xb140d981ba8037 0xae008820103d2 0x2b7c26e801b0f9d) (w 0x2bfc5bc807d037a 0x2ed44ed879300ee 0x5d409280930562 0x5c31c81690542)) (q (w 0xb9c01580110402 0x2fc01440118402 0x61c03b825515be 0x214c4f3865101ae) (w 0x1f1a00dcbb1024e 0x279c00d88cd0396 0x5a45d881270e96 0x44046829716f2)))) (q (q (q (w 0x1c14122829e8023 0x8c0a18639055e 0x1cc041807d0062 0x7a405781ba8037) (w 0x4431c857d16a2 0x3c00b82010036 0x18e414b857c8047 0x5c100801b0022)) (q (w 0x8c10082e7001e 0x5c31b800f0326 0x4941338afe8023 0x1f409780710542) (w 0xb0419e808b00b2 0x440078087002e 0x353c03b88068037 0xd2418f89d100e2))) (q (q (w 0x49c02c807d04e6 0xb0419e808b0036 0x3c0088087002e 0x150c3f7883a801f) (w 0x1d3c44b808904be 0x1e2454185188023 0x1e042598779081e 0x2914630852f13d6)) (q (w 0x214c373855d035a 0x7dc0dd88a31762 0x1de200bc2150176 0x5c3c98b790902) (w 0x2ec40fb81bb1146 0x114403b844a802f 0x1f2420780a90872 0x8e43588348037))))))) (q (q (q (q (q (q (w 0x214c367801b035e 0x1f9427288268037 0x6c02e87eb0f9e 0x313c418401b881e) (w 0x9344778bb116f2 0x65400d85a5018a 0xbc00dc7930aba 0x6ec0fd800f054e)) (q (w 0x1fc3b6402983ee 0x1f3c3f287a90fbe 0xa2008c01100ba 0x440fd800b0576) (w 0xa6169800f041e 0x2eac3bb8bd51385 0x29c58484510f9e 0xbb41038bb50a5e))) (q (q (w 0xa6414982bb04d6 0x2404a8209035a 0x7dc0dd82a7000e 0x102015c20f0022) (w 0x1f2420b846b0776 0x2404a855d018a 0xec01b800f000e 0xbc5d88022805f)) (q (w 0x2400d8195006e 0x1e4c0078011054e 0xac10781f70376 0x1f7a004c00f0052) (w 0x13643e78783060e 0x151c25983cd07d6 0x1c00b823912a6 0x7dc0dd88a30056)))) (q (q (q (w 0x2ed4135820f0022 0xa40078009042a 0x157411f40098c72 0x6bc68d40098012) (w 0x247c3ef4011869e 0x9fc37140178f52 0x239401a81868037 0x12c36640238112)) (q (w 0x2ac6214029809e 0xae1078257019a 0xbe11a8b2305dd 0xc642986510045) (w 0x214c32880230f79 0x1d3c44b801a8047 0xc8407880850056 0x339c112818f070e))) (q (q (w 0x20a4355802304fe 0x1e7200dc74f112e 0x243200dc01b00be 0x1ea453787df01d6) (w 0x1f9400d805d0f9e 0x240bb8009001e 0x1f7c018800e8013 0x8c4147401b8f52)) (q (w 0x22b432b83af03e6 0x18ec5a880970112 0xc2c15a83090b76 0x724075874d1112) (w 0x6c3d4800f038a 0x18ec3c240238012 0x8e00d80090046 0x1f3c3e280c30fd5))))) (q (q (q (q (w 0x18dc007808900ba 0x1f7c00781c50c76 0x8e00480230f52 0x8c015c63b02ed) (w 0x7143cf40098012 0x330410782e68047 0x1743e780eb001e 0x6c3ef81c50112)) (q (w 0x6e3d4800f0012 0x8c3ef402b8056 0x103c0e28b5a8047 0x1f9406287df17c2) (w 0xf1413980231762 0x83c0f6863904b2 0x240bb855d05ce 0x6c3d481c9031a))) (q (q (w 0x248c004c00f0056 0x176c450401b801e 0x714075808911ae 0x1f3c3ef87a917aa) (w 0x49c007801b00ba 0x564265401b8012 0xae04e825c8047 0xc620d81fb0b51)) (q (w 0x187430d84e91311 0x21442ea82b50fc6 0x202c0758b5711ba 0x2a4432e86ab0cc2) (w 0x73c0008216806b 0x8cc32286710cea 0x21e44d581f10662 0xa2000cc5d11ba)))) (q (q (q (w 0x1c5401785b10852 0xc84119866b05d2 0x29bc4288c4b04b6 0x1f9447588970d56) (w 0x2a44331865d14d2 0x29bc01540298756 0x17431a88e5115e 0x55c1d580290f9e)) (q (w 0xa6007855f0c1e 0x124c12481fb0015 0x1f1454d8a3109ae 0x210c06b8187024e) (w 0xbe02e863511ca 0x1f943788b95096d 0xbc3e78a910cba 0x1132017c01b0052))) (q (q (w 0x2ec442986cf08b2 0x361a01dc4db07a6 0x239406b803b09be 0x3ac3e787e51762) (w 0xbe0178bb111ca 0xee1d58a6f12a9 0x1fac3e783290069 0xa4017803b00ba)) (q (w 0xa600d855f001e 0xc0c2f2402f8252 0x1554107847304be 0x22bc3758c4d12a6) (w 0xd63a687290c6a 0x3c01a80470f05 0x19ba01ac0d700ba 0x2b44596828d056a)))))) (q (q (q (q (q (w 0xd43eb87eb13ae 0xac093827504f2 0x1acc4578729030e 0x1d3406e80e70ca2) (w 0x17447288530c6a 0x2622015c55f001e 0x23741e484e9056a 0x1fac19480f716ae)) (q (w 0x3ac54888e50cc2 0x157c007802b0f9e 0x6c01786370b76 0x224007401b8052) (w 0x2e54552401b8036 0x6c3d440298fae 0x44406b8a1e8037 0xae22c8b491b0e))) (q (q (w 0xc4109824b1635 0xbe114814903f6 0xc60f182e30091 0xc400581470351) (w 0x90c3c14031801e 0x116416682f905e6 0x6c038800f0f8a 0xbc01887cf0fca)) (q (w 0xbe00d80710c7a 0xbc5d8802b001d 0x21f401340318fca 0x1f143f28bb110a6) (w 0x183c01780310f9e 0x3c03882fd0c7a 0x2acc5a440278036 0x6ea017c0890c6a)))) (q (q (q (w 0x86412c81d903ee 0x1072018c319063a 0x8fc5a08a5f1836 0x2441558b0303ee) (w 0x1574085800b057e 0x6c0078027023e 0x98a01ac01b0682 0x1f3c04485950da2)) (q (w 0x1f7c3f287c514de 0x9c00d8071001e 0xcd45134027806a 0x18dc01340359086) (w 0x13ac00a85e08077 0x261433786b90bf2 0x214c43e87eb06f6 0xac400ac74d0e52))) (q (q (w 0x49c13a82790062 0x2d24381802f01ae 0x2744044855f00ba 0x1864503861c8063) (w 0xd7c33085d31016 0x1060448ccb0312 0x1afc02888170ea5 0xf4418d849f063e)) (q (w 0x17342bb85890ad2 0x1d24228845708a6 0x2e3c6268793081e 0x7dc16385b50522) (w 0x1e0c48382cb0376 0x1db402080d701be 0x2242af827304fa 0x2ec43e785bb13a2))))) (q (q (q (q (w 0x1fac007803110e6 0x15a467a80508083 0x16d415285cd0aee 0x241c16581bb058e) (w 0x2a7c3c184511796 0x1bec39e80d701be 0x1fac02080350002 0x2744044855f05fa)) (q (w 0x600780310f9e 0x21cc00a897303e9 0x35c13a82790fd6 0x1f3c0008b49005e) (w 0x157c2dd89d10062 0x9c01d800f0112 0x85c12f40018036 0xbe4e8801a802b))) (q (q (w 0xc655e88a712ad 0x290419884770df9 0x202c452861d0c32 0x30fc4bd86cb08a6) (w 0x842f5403587b2 0x1be422880a30376 0x56c102896d00ea 0x1424d85ad024e)) (q (w 0xb40798bb1000e 0x174c4528a40800f 0x103c61f80350d96 0x2241398275000e) (w 0x103c63587e0800f 0x16543688c3d0072 0x1e0c01880e5000e 0x21cc03183d90686)))) (q (q (q (w 0x1943ef805d0f9e 0x2242ae82c70c5a 0x1fac02b800d001e 0x17ec2fc8cee800f) (w 0x6ec4c58d60801b 0xc7c12c800d105e 0x21f44c283df050a 0x214c1bd80d7024e)) (q (w 0x15c0038b490e06 0x3c04487eb058e 0xec013801b0aba 0x52000c02f0002) (w 0x9d456781c10cea 0xa003c8af140a 0x1341ed849b0156 0x11645ac8111081e))) (q (q (w 0x72400e857d02aa 0x2001c1270a12 0xfec5f8400d807e 0x33c0f3800b037a) (w 0xbb40dd88fd14a6 0x228c0f482b1041e 0x78410481450112 0x11c43b6878305c2)) (q (w 0x6540ce87c50f26 0x3ac00e818d0332 0x3c00081c90f52 0x1efc00183fc802b) (w 0x214c36786510112 0x168c13d849a8007 0xc2c52981bd145a 0x78410482b105da)))))))) (q (q (q (q (q (q (w 0x740c6814505c2 0x3ac0018bc30f52 0x5431a869b0f52 0xe00780010392) (w 0x1b743d480eb0051 0x740e48bb110a6 0x67c00680010006 0x40cf81290002)) (q (w 0x360a28bc28007 0x5600080030012 0x3ac00a8bb1137d 0x3c00081c90f52) (w 0x27440018009024e 0xb02000c001033e 0xb3c07e40038692 0x26012855b00aa))) (q (q (w 0x1dd43ce87570f79 0x6e04488dc802b 0x188417c402184fe 0x1ddc01040278eea) (w 0x77446340218fca 0x83c11982df11d6 0x2af44d588790cc6 0x9fc2af80010112)) (q (w 0x841ee8029801e 0x1ddc3e7800f004e 0x18dc6a780010012 0x84013402f8c1e) (w 0x1982010cd4f0f9e 0x1e743e1815f021e 0x162c4dc40278002 0x266c30383cd0376)))) (q (q (q (w 0xd7a01ac55b058e 0x8401a84730112 0x353c01786d91756 0x243bb87cf001e) (w 0x43c3d240218002 0x2374330827f0fc6 0x40078089157a 0x32ac2c94027804e)) (q (w 0x3c01080150112 0x1ea200ac7e51a9e 0x543e28783064e 0x141c0e287de802b) (w 0x4c43d4402f8f52 0x1dc2017c00f005e 0x353c00a802f0c6e 0x6ea00ac0210f8a))) (q (q (w 0x76417b85a716aa 0x118c1388171048e 0x156c467826d050e 0x14a010c0010436) (w 0x187a00ac0150002 0x1a6c39a830903aa 0xf4c18786df0dae 0xbe273855b0ee6)) (q (w 0x2c1e88bbf0375 0xa244a3841703ee 0x7fc062823f0482 0x26e201cc0010ab6) (w 0x1b940dd83cb0b1e 0x74c2ad824103ee 0xcea01dc55b03fe 0x1f8a01fc00f0112))))) (q (q (q (q (w 0x2afc3be4041957e 0x4196802e808f 0xbc55f87a4805f 0x1ddc5d58041008e) (w 0x18e431d80090f9e 0x540388001001e 0xbe31c80148013 0xfe3f28491007d)) (q (w 0x32ac3f5832d0a0d 0xbc3c1800f01ba 0x1ea400a80710012 0x1a2004c01500e2) (w 0x87c129402f824e 0x105c0ed810c8083 0x7ac5cf81bb128e 0x156c00a82e1028a))) (q (q (w 0xf3c15640478002 0xb9400580470dca 0x2400e80010ab6 0x11e00a82090456) (w 0x11c64183070f05 0xd5431d81c9001e 0x243b78d6f0c72 0x9a41014009802a)) (q (w 0x156c2488a43004a 0x14bc61d40158002 0x2014488404781ae 0x2246aa87d91522) (w 0x116404d86628093 0xc84543404b82be 0x317428385590462 0x3ac5488a691982)))) (q (q (q (w 0x1efc04485430092 0x2a024c00f0002 0x24bc248804504d2 0x8a022c0010012) (w 0x198436f870b1112 0x1ef45b68a910032 0x3ac000800f0112 0x250c02389f68033)) (q (w 0x1ef2011c001001e 0x1872023c7c30062 0xb4468f801b03ae 0x332c3ee832909ca) (w 0x2af4330880b0112 0x4c264404d81d6 0x7141ec8bcf0a0e 0x11cc2938453009a))) (q (q (w 0x198445287390066 0x3ac0078089157a 0xa43f240138f9e 0x1aac00787c51a02) (w 0x1ea407589a50cba 0x1f3c3078039024e 0x8cc2c14029808a 0x12c43c89ab110e)) (q (w 0x3ac04484591996 0x9fc00d832104fe 0x3c07580490032 0x663d487cf0c1e) (w 0x6e31e8029008a 0xa61af84730069 0x3c04487c309ca 0x1322019c7cf0002)))))) (q (q (w 0x190444083d30dbe 0x1fac075832909ca 0xcc000855b0c6e 0x18dc00a87cf01d6) (w 0x401440338036 0xcc3d440298f9e 0x6dc2cd842e8067 0x27142f987ed0c1a)) (q (w 0x204c093820f040a 0x2e0c1a8806d007a 0x2c07a89970f82 0x240008491013e) (w 0xd600782830c6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,136901479940249),(3,8782538393676229323713954789310474),(4,152),(6,14698111009),(7,46),(8,7121204404911619604625),(9,5030607100320270190146576114442272),(10,15503941847),(11,11438017253673533849647),(12,75264487744111621636014112),(13,1080984319978553376),(14,1761313),(16,1892535),(17,986407080079269920),(18,127008022519922),(19,5030631862747021699842973901258774),(20,614091105789539978512471080974),(21,968340997677637664),(23,4093992987),(24,4464575984431240839190),(25,1040451923332218912),(26,1085493968732086304),(29,9187559539626150117490),(31,1080984321521500192),(32,106114483175563),(35,614087779804118030187086741526),(41,1499250),(42,127008022642802),(47,549501281308631072),(49,126458199670816),(53,1117019715745267826),(56,1581239),(70,14698111110),(79,1035946122064060530),(86,74962256293693968092119087),(89,8523413684433464639535),(90,9150571452794127147122),(106,1103506163989913714),(116,8486331036855090610223),(129,15168258187),(130,65894242384129611611045921),(156,1035927981061693487),(164,14698111115),(176,100616723734642),(187,1572897),(205,292764765259087889),(208,7969808679346279465096),(210,13024374211761324425230),(211,121510666362994),(225,8560329681781987885103),(228,704545),(230,299615948062349124360974499896),(240,120409476645021),(245,12148170866),(246,12953559221),(251,1417387),(255,131956898619506),(260,12953559197),(261,6174195729),(264,12617924778),(269,12282388594),(270,12953559213),(272,12013690994),(275,11179528585139546488846),(277,12617752715),(283,12953428122),(291,828762948227096722),(296,103364428980338),(308,14698561675),(324,124259511984242),(329,869295894964707473),(330,869295894763405457),(353,846777345394131058),(355,16175087789),(359,124259243548786),(362,106115020046450),(364,8154384206473894936712),(365,106115020177522),(370,136354609651826),(378,513464784553852934),(424,968391028141899890),(518,797162975386664986),(540,435806883542358030672054009992),(582,120410819158130),(584,120410953375858),(615,986406525491798130),(643,2066283060076048810006),(685,15504007282),(714,1950094376000938016),(759,134155586912370),(760,134155586650226),(762,124258908258418),(771,1117019715275235442),(779,1121496924475826326),(806,3837386685927330725902),(845,3547447),(857,3547457),(870,360328654267564046),(920,1360184397399375886),(947,16107307089),(992,118210990121095),(1033,119311441690777),(1040,3732409073848838952774638649884808),(1063,127008760848519),(1064,11806425149669892284448),(1089,3481935),(1105,869298093518168209),(1113,1117010367546597430),(1130,333304858486767638),(1135,116560246309013),(1140,1042382087290659613793833115686),(1217,508947441970757646),(1250,120960977617101),(1251,1117019715409690738),(1300,50033148010510),(1375,508955139558866966),(1402,106115288629401),(1409,124258371403944),(1430,11806461178467179749408),(1433,127008760782983),(1463,127558852329586),(1468,14631010397),(1471,9150634525731381903510),(1485,132505379938449),(1492,1117024664621293736),(1500,131953609809974),(1542,299615645461855733345564278798),(1555,106397795105121392669229070),(1565,508957338582122518),(1566,183623408468015),(1604,1179681),(1621,126456051392551),(1633,3209985700644520198170),(1689,10470162465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3c0758013008d 0x16ec01a87a90f9e 0x14c00d86370066 0x1b4461340138002) (w 0x17c22c8595034a 0x3c13f87d70112 0x1f943e2800909fe 0x94167800a8037)) (q (w 0xec019c0010ab6 0xd6009800103fe 0x6200dc0130035 0x260a00cc01b006a) (w 0xac06b8c3b0a1e 0x6e000800f00aa 0x1f3c07584e5157d 0x1e7400780890036))) (q (q (w 0x4c3df87c30f76 0x103c46a40138032 0x35c059810307a6 0x3c02a80250066) (w 0x1faa00dc0010ab6 0x1f3c07580270652 0x1ea400c80130036 0x15e447486ac8027)) (q (w 0xca44288cab0fbe 0x1f14000800f0fd6 0x6400987e50f52 0x6d40b083a88027) (w 0xb0c0748247036e 0xd2400180ef01e6 0x86c004800f0c2e 0x4c31e80210002)))) (q (q (q (w 0x30f2009c6370007 0x6f418586971106 0x6ec158858b16de 0x40c30385f5081e) (w 0x2cc00583d309a2 0x15401282cf01ae 0x42ad82c7001e 0x139404480288033)) (q (w 0x4c001800f0fd6 0x643e780eb0f9e 0x663d480130006 0x6ec2da82a50b99) (w 0xb7400b401b96fe 0x1acc34d8007165a 0x10c17a85670e16 0x136c3e083d30016))) (q (q (w 0xca4007881307a2 0x1e000800906a2 0x2cb412f802f030d 0x23a435686830cc2) (w 0x1c2d985cd0aee 0x38c04487df0552 0x35c1a88b9b01ce 0x1db400080090a0e)) (q (w 0x3c65583290336 0x17341138730802f 0x7ac003800f0b66 0x2e6c00b8b7f0036) (w 0x35c07180e706a2 0x66c04485070eda 0x404f8cab0fbe 0x3c3f583290012))))) (q (q (q (q (w 0x1fac01887de800f 0x1c00bc7cf01d6 0xc00787c50f52 0x402980130032) (w 0x2ea4053400382ee 0x48c1a783bf0386 0x18ec0568009035e 0xc038800f0002)) (q (w 0x103c09386cc800f 0xd3c57a8b03046e 0x2b400481230342 0x213c04480710c76) (w 0x3c00180010ab6 0x17bc24688de8027 0xf0409080d50be2 0xc00480010356))) (q (q (w 0x34cc0fb81e08033 0x64091801315ea 0x213c59980070ece 0xa24005806b015a) (w 0x156c0ff80150c72 0x18ec0388009001e 0x6ea00ac0010006 0xc000814905aa)) (q (w 0x4410488208033 0x6457a88a3006e 0x2c0a482d50082 0x6bc03880010202) (w 0xa008c0090006 0xb644e240198c72 0x8c267802d1026 0x18ec13487e50016)))) (q (q (q (w 0x400e8491013e 0x2400181af002a 0x88405a82508037 0x101c2cb40218002) (w 0x4e400f820d0246 0xc0388009001e 0x7c1498438803f 0xb457a81bb054e)) (q (w 0x2400181af000a 0x140108010800b 0xc000823705aa 0x22cc5dc81cc8023) (w 0x330c3d287a70f46 0x7dc108831f0562 0x6bc000821d052a 0xc03887cf0012))) (q (q (w 0xf14107840c803f 0x2bd400281ed05b6 0x240d7800f0002 0x142400f808d0006) (w 0x6400d8011024e 0x7e001863b002a 0x5400c800d0021 0xc31d801f0036)) (q (w 0x400e803e801b 0x322400a800d00c6 0x36001863b001a 0x1ac4278b33000d) (w 0x18e417280330016 0x431d855b03fe 0x28a43eb40078006 0x3c3c9808908b2)))))) (q (q (q (w 0x16dc1274011801a 0x33c00282a303ee 0xd441e8806f02f2 0x8ac00580f50f82) (w 0x1f940d380110412 0x240d78001013e 0xc00680070032 0x6400787a9002e)) (q (w 0x160018071000e 0x32ac3f585790c99 0xc038800f0fbe 0x3c04487e508b2) (w 0x1c00c80050392 0x1db2002c0030c76 0x3ac0d58b790416 0x3400487a90026))) (q (q (w 0xb9400580050ece 0xcc03587cf0ab6 0x18e4038800103fe 0x3444e340078006) (w 0x6346998105023a 0x2c035884f000e 0x18e405682e50066 0x4007855b03fe)) (q (w 0x3400180710012 0xa046064001800a 0x3c3b687df1956 0x1f943f5800300e2) (w 0x1400c87670112 0xa000c00f0002 0x10c76 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h55 h59 h62 h79 h95 h97 h103 h112 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1007 82),(R u98 Z1836 98),(R (R Z2991 u50 50) u62 62)⟩,⟨(R u15 Z314 15),Z1192,Z2083,Z3538⟩,⟨(R Z564 u79 79),Z1349,Z2265,Z3774⟩,⟨(R u15 Z735 15),(R (R Z1497 u95 95) u125 125),(R Z2670 u50 50),Z3938⟩⟩,⟨⟨(R u65 Z126 65),(R u117 Z1058 117),(R u34 Z1906 34),(R u128 Z3108 128)⟩,⟨Z401,Z1218,(R u34 Z2119 34),Z3591⟩,⟨Z615,Z1395,Z2307,Z3830⟩,⟨(R u48 Z793 48),Z1538,(R u117 Z2736 117),Z4040⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1108 82),Z1955,Z3318⟩,⟨(R u65 Z446 65),Z1264,Z2174,Z3644⟩,⟨Z652,Z1426,(R (R Z2376 u112 112) u126 126),Z3866⟩,⟨Z924,(R u128 Z1651 128),(R (R Z2881 u55 55) u64 64),Z4076⟩⟩,⟨⟨(R u65 Z238 65),Z1156,(R u48 Z2028 48),Z3463⟩,⟨Z522,(R u18 Z1302 18),(R u48 Z2224 48),Z3726⟩,⟨Z705,Z1456,(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z962,Z1780,(R Z2935 u59 59),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1011 82),(R u98 Z1840 98),(R (R Z3012 u114 114) u126 126)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1200,Z2093,Z3543⟩,⟨Z595,(R (R Z1366 u31 31) u59 59),Z2276,Z3791⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1501,Z2679,Z3950⟩⟩,⟨⟨(R u65 Z130 65),(R u117 Z1065 117),(R u34 Z1917 34),(R u128 Z3115 128)⟩,⟨Z405,Z1227,(R u34 Z2134 34),Z3613⟩,⟨(R u15 Z620 15),Z1401,(R (R Z2325 u111 111) u125 125),Z3837⟩,⟨Z814,(R Z1552 u126 126),(R (R (R u117 Z2750 117) u119 119) u125 125),(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1119 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3327⟩,⟨(R u65 Z452 65),Z1273,(R (R Z2195 u47 47) u59 59),Z3680⟩,⟨Z664,Z1430,(R u48 Z2448 48),Z3881⟩,⟨Z937,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u128 Z2900 128),Z4118⟩⟩,⟨⟨Z281,(R (R Z1177 u95 95) u119 119),Z2056,Z3488⟩,⟨(R u15 Z530 15),(R u82 Z1319 82),Z2231,Z3741⟩,⟨Z715,Z1466,Z2624,Z3915⟩,⟨(R Z967 u81 81),(R (R Z1794 u97 97) u103 103),Z2947,(R (R Z4166 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1025,(R u39 Z1854 39),Z3085⟩,⟨(R (R Z350 u79 79) u103 103),Z1210,Z2102,Z3572⟩,⟨Z601,Z1375,Z2285,Z3799⟩,⟨(R u15 Z779 15),Z1514,Z2683,Z3959⟩⟩,⟨⟨Z174,(R u18 Z1077 18),(R u98 Z1937 98),(R u63 Z3140 63)⟩,⟨(R u1 Z421 1),Z1235,(R u98 Z2152 98),Z3618⟩,⟨(R u15 Z630 15),Z1407,(R u48 Z2330 48),Z3849⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1629 u31 31) u64 64),(R (R (R Z2778 u50 50) u53 53) u62 62),Z4059⟩⟩,⟨⟨(R u65 Z221 65),Z1129,Z2011,Z3337⟩,⟨Z498,(R Z1282 u81 81),Z2211,Z3688⟩,⟨(R Z668 u79 79),Z1439,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3885⟩,⟨Z948,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2917,Z4127⟩⟩,⟨⟨Z293,(R (R Z1181 u95 95) u119 119),(R (R Z2062 u103 103) u112 112),Z3495⟩,⟨Z542,(R u82 Z1328 82),(R u48 Z2241 48),Z3758⟩,⟨Z719,(R Z1471 u31 31),(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨(R u18 Z972 18),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1051,(R u117 Z1888 117),(R (R Z3092 u59 59) u64 64)⟩,⟨Z363,Z1214,(R Z2112 u97 97),Z3578⟩,⟨Z611,(R (R Z1390 u95 95) u123 123),(R Z2297 u47 47),Z3823⟩,⟨(R u48 (R u15 Z784 15) 48),Z1528,(R Z2696 u114 114),(R (R Z4033 u62 62) u126 126)⟩⟩,⟨⟨Z185,(R u18 Z1089 18),(R u98 Z1944 98),(R u128 (R u127 Z3297 127) 128)⟩,⟨(R u65 Z437 65),Z1247,(R u98 Z2160 98),Z3633⟩,⟨(R u15 Z634 15),Z1421,(R u48 Z2344 48),Z3861⟩,⟨(R u82 Z910 82),(R u128 Z1647 128),(R (R Z2805 u114 114) u126 126),Z4068⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1151 u31 31) u55 55),(R u48 (R u39 Z2019 39) 48),Z3445⟩,⟨(R u15 Z513 15),Z1288,(R Z2220 u123 123),Z3719⟩,⟨Z698,Z1447,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3900⟩,⟨Z952,(R u39 Z1763 39),Z2930,Z4154⟩⟩,⟨⟨(R u15 Z302 15),Z1187,Z2068,Z3505⟩,⟨Z554,(R u82 Z1334 82),Z2253,Z3763⟩,⟨Z723,Z1490,Z2652,Z3930⟩,⟨(R u82 Z997 82),(R u98 Z1826 98),Z2968,(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1008 82),(R u98 Z1837 98),Z2994⟩,⟨(R u39 (R u15 Z315 15) 39),Z1196,(R Z2086 u33 33),Z3539⟩,⟨Z565,Z1355,Z2269,Z3784⟩,⟨(R (R u15 Z745 15) u31 31),(R Z1498 u125 125),(R Z2671 u50 50),(R (R Z3939 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R u117 Z1059 117),(R u34 Z1910 34),(R u128 Z3109 128)⟩,⟨Z402,Z1222,(R u34 Z2122 34),Z3596⟩,⟨Z616,Z1398,Z2309,Z3831⟩,⟨(R u48 Z795 48),Z1540,(R u117 Z2745 117),Z4044⟩⟩,⟨⟨Z194,(R u82 Z1109 82),(R u39 Z1962 39),Z3319⟩,⟨(R u65 Z447 65),Z1265,Z2179,Z3661⟩,⟨Z653,Z1427,(R (R Z2378 u112 112) u126 126),Z3868⟩,⟨Z934,(R u128 Z1652 128),(R (R Z2883 u55 55) u64 64),Z4077⟩⟩,⟨⟨(R u65 Z239 65),Z1161,(R u48 Z2029 48),Z3464⟩,⟨(R u15 Z524 15),(R u18 Z1303 18),(R u48 Z2228 48),Z3733⟩,⟨Z710,Z1457,(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨Z963,Z1781,(R Z2936 u59 59),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1012 82),(R u98 Z1841 98),(R (R Z3016 u114 114) u126 126)⟩,⟨Z329,Z1202,Z2094,Z3546⟩,⟨Z596,(R (R Z1367 u31 31) u59 59),Z2282,Z3792⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1502,Z2680,Z3951⟩⟩,⟨⟨Z139,(R u117 Z1069 117),(R u34 Z1922 34),(R Z3121 u123 123)⟩,⟨Z406,Z1228,(R u98 Z2145 98),Z3614⟩,⟨(R u15 Z621 15),Z1403,(R (R Z2326 u111 111) u125 125),Z3841⟩,⟨Z815,Z1606,(R (R u117 Z2751 117) u125 125),Z4050⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1120 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3328⟩,⟨Z455,Z1274,(R (R Z2196 u47 47) u59 59),Z3683⟩,⟨(R Z665 u79 79),Z1432,(R u48 Z2453 48),Z3882⟩,⟨(R Z938 u17 17),(R u98 Z1735 98),(R u128 Z2903 128),Z4120⟩⟩,⟨⟨Z282,(R Z1178 u119 119),(R (R Z2058 u103 103) u112 112),Z3489⟩,⟨(R u15 Z531 15),(R u82 Z1322 82),(R u48 Z2235 48),Z3745⟩,⟨Z716,Z1467,Z2630,Z3916⟩,⟨(R Z969 u81 81),(R (R Z1795 u97 97) u103 103),Z2948,(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1037,(R u39 Z1867 39),Z3086⟩,⟨(R (R Z351 u79 79) u103 103),Z1211,Z2103,Z3574⟩,⟨Z605,Z1381,Z2286,Z3800⟩,⟨(R u15 Z780 15),(R Z1525 u62 62),Z2692,(R (R Z3960 u62 62) u126 126)⟩⟩,⟨⟨Z175,(R u18 Z1081 18),(R u98 Z1938 98),(R (R Z3149 u53 53) u62 62)⟩,⟨(R u1 Z423 1),Z1236,(R u98 Z2154 98),Z3619⟩,⟨(R u15 Z631 15),Z1412,(R u48 Z2331 48),Z3854⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1630 u31 31) u64 64),(R u117 Z2782 117),Z4061⟩⟩,⟨⟨(R u65 Z225 65),Z1130,(R u48 (R u39 Z2013 39) 48),Z3339⟩,⟨(R Z509 u66 66),(R Z1285 u81 81),(R (R Z2217 u111 111) u123 123),Z3697⟩,⟨(R Z670 u79 79),Z1440,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3886⟩,⟨Z949,Z1746,Z2918,Z4129⟩⟩,⟨⟨(R Z296 u66 66),Z1182,Z2064,Z3496⟩,⟨Z546,(R u82 Z1329 82),(R u48 Z2242 48),Z3760⟩,⟨Z720,(R Z1473 u31 31),(R (R Z2645 u119 119) u123 123),Z3924⟩,⟨(R u18 Z981 18),(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1052,(R u117 Z1898 117),(R (R Z3093 u59 59) u64 64)⟩,⟨Z391,Z1215,(R Z2114 u97 97),Z3579⟩,⟨Z612,(R (R Z1392 u95 95) u123 123),(R Z2299 u47 47),Z3826⟩,⟨(R u15 Z785 15),Z1529,(R Z2697 u114 114),Z4034⟩⟩,⟨⟨Z186,(R u18 Z1094 18),(R u98 Z1948 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨(R u65 Z440 65),Z1248,(R u98 Z2161 98),Z3635⟩,⟨Z643,Z1423,(R Z2354 u62 62),Z3863⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u128 Z1648 128),Z2859,Z4069⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1153 u31 31) u55 55),(R u48 (R u39 Z2020 39) 48),Z3458⟩,⟨(R u15 Z517 15),(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3721⟩,⟨Z700,Z1453,(R u117 Z2525 117),Z3901⟩,⟨Z953,(R u39 Z1764 39),Z2931,Z4155⟩⟩,⟨⟨(R u15 Z308 15),Z1189,Z2076,Z3517⟩,⟨Z558,Z1337,Z2257,Z3764⟩,⟨(R u15 Z725 15),(R Z1494 u95 95),Z2654,Z3934⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z2969,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1009 82),(R u98 Z1838 98),Z2995⟩,⟨(R u15 Z317 15),Z1197,(R Z2089 u33 33),Z3540⟩,⟨Z593,(R (R Z1363 u31 31) u59 59),(R Z2270 u112 112),Z3787⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z1499 u95 95) u125 125),(R Z2673 u50 50),Z3945⟩⟩,⟨⟨(R u65 Z128 65),Z1063,(R u34 Z1911 34),(R u128 Z3110 128)⟩,⟨Z403,Z1224,(R u34 Z2125 34),Z3602⟩,⟨Z617,Z1399,Z2320,Z3832⟩,⟨(R u48 Z796 48),(R Z1548 u126 126),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4046⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1113 82),(R u39 Z1965 39),Z3321⟩,⟨(R u65 Z449 65),Z1267,(R (R Z2191 u47 47) u59 59),Z3668⟩,⟨Z654,Z1428,(R (R Z2379 u112 112) u126 126),Z3875⟩,⟨Z935,(R Z1653 u95 95),(R (R Z2884 u55 55) u64 64),(R (R Z4078 u62 62) u126 126)⟩⟩,⟨⟨Z244,Z1167,(R u48 Z2031 48),Z3465⟩,⟨(R u15 Z525 15),(R u18 Z1306 18),(R u48 Z2229 48),Z3735⟩,⟨Z713,Z1464,(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨(R Z964 u81 81),Z1782,(R Z2938 u59 59),(R (R Z4164 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z1021,Z1850,(R (R Z3017 u114 114) u126 126)⟩,⟨Z332,Z1205,Z2096,Z3547⟩,⟨Z599,Z1369,Z2283,Z3793⟩,⟨Z777,Z1503,Z2681,Z3955⟩⟩,⟨⟨Z172,(R Z1070 u81 81),(R u98 Z1932 98),(R u63 Z3136 63)⟩,⟨(R u1 Z408 1),Z1231,(R u98 Z2148 98),Z3616⟩,⟨(R u15 Z622 15),Z1404,(R (R Z2328 u111 111) u125 125),Z3842⟩,⟨Z817,Z1620,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4054⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1121 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3333⟩,⟨Z486,Z1277,Z2200,Z3684⟩,⟨(R Z666 u79 79),Z1436,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3883⟩,⟨(R Z940 u17 17),(R u98 Z1736 98),(R Z2908 u119 119),Z4122⟩⟩,⟨⟨Z287,(R (R Z1179 u95 95) u119 119),(R (R Z2059 u103 103) u112 112),Z3491⟩,⟨Z536,(R u82 Z1323 82),(R u48 Z2236 48),Z3749⟩,⟨Z717,(R Z1469 u31 31),Z2636,(R (R Z3917 u62 62) u126 126)⟩,⟨Z970,Z1799,Z2958,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1046 u17 17) u53 53),(R (R Z1877 u33 33) u53 53),Z3087⟩,⟨(R (R Z352 u79 79) u103 103),Z1212,Z2106,Z3575⟩,⟨Z606,(R Z1388 u95 95),Z2295,Z3813⟩,⟨(R u48 (R u15 Z781 15) 48),(R Z1526 u62 62),Z2693,Z4019⟩⟩,⟨⟨Z176,(R u18 Z1083 18),(R u98 Z1942 98),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨(R u1 Z424 1),Z1239,(R u98 Z2157 98),Z3620⟩,⟨(R u15 Z632 15),Z1413,(R u48 Z2333 48),Z3858⟩,⟨(R u82 Z906 82),(R (R Z1631 u31 31) u64 64),(R u117 Z2783 117),Z4063⟩⟩,⟨⟨(R u65 Z226 65),Z1135,(R u39 Z2014 39),Z3341⟩,⟨(R Z510 u66 66),(R Z1286 u81 81),(R Z2218 u111 111),Z3706⟩,⟨Z671,Z1444,Z2488,Z3895⟩,⟨Z950,(R u39 Z1751 39),Z2919,Z4131⟩⟩,⟨⟨(R Z298 u66 66),Z1184,Z2065,Z3498⟩,⟨Z547,(R u82 Z1331 82),Z2247,Z3761⟩,⟨Z721,Z1478,(R (R Z2646 u119 119) u123 123),Z3925⟩,⟨(R u18 Z983 18),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u117 Z1053 117),(R (R Z1900 u97 97) u103 103),(R (R Z3094 u59 59) u64 64)⟩,⟨Z398,Z1216,(R Z2115 u97 97),Z3587⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),(R Z2300 u47 47),Z3828⟩,⟨(R u48 (R u15 Z786 15) 48),Z1532,(R Z2699 u114 114),Z4035⟩⟩,⟨⟨Z187,(R u82 Z1103 82),(R u98 Z1949 98),(R u128 (R (R Z3316 u112 112) u126 126) 128)⟩,⟨(R u65 Z441 65),(R Z1260 u17 17),(R u98 Z2163 98),Z3639⟩,⟨Z650,Z1424,Z2362,Z3864⟩,⟨Z917,Z1649,Z2878,Z4073⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1154 u31 31) u55 55),(R u39 Z2021 39),Z3460⟩,⟨(R u15 Z518 15),(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3722⟩,⟨Z703,Z1454,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3902⟩,⟨Z960,Z1766,Z2932,Z4156⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1190,Z2077,Z3524⟩,⟨(R Z559 u79 79),Z1341,Z2258,Z3765⟩,⟨(R u15 Z726 15),(R (R Z1495 u95 95) u125 125),Z2655,Z3936⟩,⟨(R u82 Z999 82),(R u98 Z1828 98),Z2981,(R u82 Z999 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1010 82),(R u98 Z1839 98),Z3001⟩,⟨(R u39 (R u15 Z318 15) 39),Z1199,Z2091,Z3542⟩,⟨Z594,(R (R Z1364 u31 31) u59 59),(R Z2275 u112 112),Z3789⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1500,Z2678,Z3946⟩⟩,⟨⟨(R u65 Z129 65),(R u117 Z1064 117),(R u34 Z1916 34),(R u128 Z3114 128)⟩,⟨Z404,Z1225,(R u34 Z2128 34),Z3603⟩,⟨Z618,Z1400,(R (R Z2323 u111 111) u125 125),Z3835⟩,⟨(R u48 Z797 48),(R Z1551 u126 126),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4048⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1115 82),(R u39 Z1971 39),Z3325⟩,⟨(R u65 Z450 65),Z1268,(R (R Z2193 u47 47) u59 59),Z3670⟩,⟨Z663,Z1429,(R (R Z2381 u112 112) u126 126),Z3880⟩,⟨Z936,(R u34 Z1723 34),(R u128 Z2899 128),Z4114⟩⟩,⟨⟨Z275,(R Z1176 u95 95),Z2053,Z3467⟩,⟨(R u15 Z529 15),(R u82 Z1316 82),(R u48 Z2230 48),Z3739⟩,⟨Z714,Z1465,(R (R Z2620 u55 55) u59 59),Z3914⟩,⟨(R Z966 u81 81),Z1792,Z2946,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1023,Z1852,Z3071⟩,⟨(R (R Z348 u79 79) u103 103),Z1208,Z2100,Z3560⟩,⟨Z600,Z1370,Z2284,Z3794⟩,⟨(R u15 Z778 15),Z1512,Z2682,Z3957⟩⟩,⟨⟨Z173,Z1076,(R u98 Z1936 98),(R u63 Z3137 63)⟩,⟨(R u1 Z417 1),Z1234,(R u98 Z2151 98),Z3617⟩,⟨Z628,Z1406,Z2329,Z3848⟩,⟨Z820,Z1623,Z2753,Z4055⟩⟩,⟨⟨(R u1 Z213 1),Z1126,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3335⟩,⟨Z497,Z1280,Z2205,Z3686⟩,⟨(R Z667 u79 79),Z1437,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3884⟩,⟨(R Z941 u17 17),(R u98 Z1739 98),Z2912,(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨Z288,(R (R Z1180 u95 95) u119 119),(R (R Z2061 u103 103) u112 112),Z3493⟩,⟨Z541,(R u82 Z1325 82),(R u48 Z2240 48),Z3756⟩,⟨Z718,(R Z1470 u31 31),(R (R Z2641 u119 119) u123 123),Z3918⟩,⟨(R u18 Z971 18),(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1048 u17 17) u53 53),(R u117 Z1886 117),Z3091⟩,⟨Z353,Z1213,Z2109,Z3577⟩,⟨Z607,(R (R Z1389 u95 95) u123 123),Z2296,Z3817⟩,⟨(R u15 Z783 15),Z1527,(R Z2694 u114 114),Z4030⟩⟩,⟨⟨Z184,(R u18 Z1087 18),(R u98 Z1943 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u1 Z426 1),Z1242,(R u98 Z2158 98),Z3632⟩,⟨(R u15 Z633 15),Z1418,(R u48 Z2342 48),Z3860⟩,⟨(R u82 Z907 82),(R u128 Z1645 128),(R u117 Z2789 117),(R (R Z4064 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z1141,(R u48 (R u39 Z2016 39) 48),Z3424⟩,⟨Z512,(R Z1287 u81 81),(R (R Z2219 u111 111) u123 123),Z3716⟩,⟨Z694,Z1446,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3896⟩,⟨Z951,Z1754,Z2922,(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨Z300,Z1186,Z2067,Z3500⟩,⟨Z548,(R u82 Z1332 82),Z2252,Z3762⟩,⟨Z722,Z1481,Z2647,Z3929⟩,⟨(R u18 Z985 18),(R u34 Z1813 34),Z2965,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1057,Z1905,(R (R Z3096 u59 59) u64 64)⟩,⟨Z400,Z1217,Z2117,Z3589⟩,⟨Z614,Z1394,(R Z2302 u47 47),Z3829⟩,⟨(R u48 (R u15 Z787 15) 48),Z1534,(R u117 Z2733 117),Z4039⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1107 82),(R u98 Z1950 98),Z3317⟩,⟨(R u65 Z443 65),Z1262,Z2170,Z3641⟩,⟨Z651,Z1425,Z2364,Z3865⟩,⟨Z922,(R u128 Z1650 128),(R (R Z2880 u55 55) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1155 u31 31) u55 55),(R u48 Z2025 48),Z3462⟩,⟨(R u15 Z519 15),(R u18 Z1299 18),Z2223,Z3724⟩,⟨Z704,Z1455,Z2594,Z3903⟩,⟨Z961,(R Z1770 u33 33),(R Z2934 u59 59),(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R u39 Z310 39),Z1191,Z2080,Z3536⟩,⟨(R Z560 u79 79),Z1344,Z2259,Z3773⟩,⟨(R u15 Z729 15),(R (R Z1496 u95 95) u125 125),Z2656,Z3937⟩,⟨(R u82 Z1000 82),(R u98 Z1829 98),(R (R Z2990 u50 50) u62 62),(R u82 Z1000 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
