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
private def s2570227 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 126455514972206) (lf 548875) (lf 548875)) (lf 100616656707719) (lf 14564270279) (lf 1693419988130267192)) (node (node (lf 25840603766799) (lf 16242098262) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899384334) (lf 133605092909203) (lf 3440943)) (node (lf 30238650327047) (lf 12685090997) (lf 120960977551514) (lf 3342697)) (node (lf 8117288054694580748428) (lf 103366643761306) (lf 132506789159081) (lf 10469621788))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 5436448843) (lf 892989)) (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 16443449557) (lf 3473729)) (node (lf 84628054252200188107210760) (lf 100617327796375) (lf 1585320401323098192) (lf 3187075)) (node (lf 53328528793625) (lf 864795044384964764) (lf 7584194605) (lf 548894))) (node (node (node (lf 110512261243017) (lf 14631305280) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 15906480269) (lf 3449251)) (node (lf 1812111379) (lf 106114751733905) (lf 118761685926086) (lf 3457359)) (node (lf 1269787) (lf 35737953542169) (lf 2007269) (lf 117657408552976)) (node (lf 319523) (lf 614467) (lf 132507057856689) (lf 1523875))) (node (node (node (lf 13624270987) (lf 16643981379) (lf 13624270987) (lf 13624270987)) (lf 3288702989) (lf 132505178579089) (lf 3473695)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 53332287234073) (lf 3473761)) (node (lf 1286173) (lf 106115288604825) (lf 127008761233574) (lf 117657945423896)) (node (lf 1482921) (lf 98531217821732469624815622) (lf 2007157) (lf 16107044899)))) (node (node (node (node (lf 1335431) (lf 12483739702) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 15638077641) (lf 16712114393)) (node (node (lf 43432789794827) (lf 1876186) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 1089990970819895442) (lf 3277107)) (node (lf 100615582834835) (lf 16443220149) (lf 6510321749) (lf 3441009)) (node (lf 17044242358287) (lf 35738221977629) (lf 9150634525732254580904) (lf 10469810204))) (node (node (node (lf 13355835527) (lf 14362820694) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 7315529805) (lf 1711431637323710524)) (node (node (lf 114910844559503) (lf 1982693) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446929) (lf 16443416725) (lf 3178821)) (node (lf 88520954929289) (lf 101167352037526) (lf 1859683) (lf 3506557)) (node (lf 53328528777241) (lf 1441187618913452080) (lf 15906480301) (lf 786462))) (node (node (node (lf 1812062219) (lf 126456722931776) (lf 1812062219) (lf 1812062219)) (lf 12550774955) (lf 1504246261309030414) (lf 3383707)) (node (lf 5570224147) (lf 8855234388183685070992) (lf 118211594469526) (lf 3277139)) (node (lf 102814874558611) (lf 66524816023577) (lf 57731273252903) (lf 131951059927056)) (node (lf 1368227) (lf 11953940565911115726914) (lf 16175145137) (lf 1335363))) (node (node (node (lf 7453250302387237781643) (lf 827470) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11611234445) (lf 131955422757008) (lf 3195173)) (node (lf 954862087250813074) (lf 1482805) (lf 136903762043081) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 9150449853405433594024) (lf 62129454243881) (lf 126454038577176)) (node (lf 1876149) (lf 127008023044231) (lf 136905641320629) (lf 16643981347)))) (node (node (node (node (lf 89070240874630) (lf 117659958689846) (lf 89070240874630) (lf 89070240874630)) (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 16712016089)) (node (node (lf 43433863536647) (lf 16644784248) (lf 43433863536647) (lf 43433863536647)) (lf 96768768655502) (lf 6241853525) (lf 3424567)) (node (lf 118209782161559) (lf 31339772698647) (lf 6510321693) (lf 3539313)) (node (lf 1288046537603203086) (lf 106115557187765) (lf 15906463915) (lf 16241623068))) (node (node (node (lf 7305658333200028598407) (lf 1876154) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 14832738507) (lf 16644964544)) (node (node (lf 6493974569610265067656) (lf 16242229350) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 1540279456911474758) (lf 3342661)) (node (lf 119309428007061) (lf 31339772813337) (lf 1089997568963535010) (lf 9663922192)) (node (lf 53330676293657) (lf 12953559225) (lf 62129722499121) (lf 16107044894))) (node (node (node (lf 5033385995) (lf 639043) (lf 5033385995) (lf 5033385995)) (lf 11745452171) (lf 62127843434573) (lf 3522841)) (node (lf 12013707411) (lf 102816619602099) (lf 53332287348809) (lf 3424599)) (node (lf 120409073885339) (lf 106115288719529) (lf 1612345298024710182) (lf 10200793112)) (node (lf 434217) (lf 1745101) (lf 134706483716275) (lf 14362632278))) (node (node (node (lf 112710479093899) (lf 1982542) (lf 112710479093899) (lf 112710479093899)) (lf 12684992653) (lf 1522262859110170642) (lf 3326245)) (node (lf 30238247673875) (lf 4094107701) (lf 136903761928345) (lf 3359079)) (node (lf 103914386186389) (lf 9150449853405299277976) (lf 108807456308923179341512744) (lf 10469228572)) (node (lf 56628003282983) (lf 1646665) (lf 1103514964915290292) (lf 105564793733166)))) (node (node (node (node (lf 2617368583) (lf 15369420854) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 13758980235) (lf 958573)) (node (node (lf 96216999387271) (lf 16107044960) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688749) (lf 14832804051) (lf 3350935)) (node (lf 963853893275631750) (lf 1396146124410372118) (lf 121510263619740) (lf 3449251)) (node (lf 35736342749213) (lf 103916399599773) (lf 15839346858) (lf 11677319198))) (node (node (node (lf 110511187370119) (lf 16644522104) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 15906513101) (lf 3285391)) (node (node (lf 7674638256168252850312) (lf 16644980856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 119311441748167) (lf 3293515)) (node (lf 7969822190145161576596) (lf 66524816023607) (lf 958565) (lf 12483428368)) (node (lf 106113677893777) (lf 12953526433) (lf 1657386792527724592) (lf 11678277678))) (node (node (node (lf 11476770955) (lf 827459) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 62127843434513) (lf 3522845)) (node (lf 14161207443) (lf 133602810945683) (lf 66526426882073) (lf 3318163)) (node (lf 981870491076804746) (lf 136901614297257) (lf 127008828350631) (lf 12483493912)) (node (lf 1384611) (lf 1630279) (lf 134156727894194) (lf 1335392))) (node (node (node (lf 112711552966797) (lf 14362124374) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 133605361361107) (lf 3244331)) (node (lf 47832447000599) (lf 12416622771) (lf 121510733373595) (lf 3539303)) (node (lf 103914386137229) (lf 102816351084699) (lf 132506789404873) (lf 100066027552796)) (node (lf 88859811120682653817520134) (lf 5973352521) (lf 66528306077753) (lf 14631157806))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 15638012103) (lf 1693419988130136120)) (node (node (lf 43432789811215) (lf 136353804124246) (lf 43432789811215) (lf 43432789811215)) (lf 1360112928808026126) (lf 133605361344659) (lf 3457327)) (node (lf 47830836371463) (lf 12416622741) (lf 990912328639266970) (lf 3309933)) (node (lf 8117414157133615939732) (lf 846779546229620890) (lf 136904835670185) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 12886425664) (lf 13355786375) (lf 13355786375)) (lf 7046897705) (lf 6241755211) (lf 761917)) (node (node (lf 26940249612303) (lf 16107044965) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688721) (lf 14564368533) (lf 3506497)) (node (lf 84122774184073) (lf 828762948696850582) (lf 1585320401323098144) (lf 3219847)) (node (lf 35736342749201) (lf 1581121) (lf 13429734148748914294828) (lf 639006))) (node (node (node (lf 900812294115631238) (lf 12885688384) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 44535523106831) (lf 3482023)) (node (lf 3422724115) (lf 132503030800529) (lf 972895731106496662) (lf 3490127)) (node (lf 17044376608787) (lf 66524816023605) (lf 1892455) (lf 14630912016)) (node (lf 352291) (lf 680003) (lf 16175177937) (lf 12885426211))) (node (node (node (lf 11476885643) (lf 14362001486) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 132505178546321) (lf 3490079)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 66526963769369) (lf 3490145)) (node (lf 51129237069837) (lf 136902151184537) (lf 1908841) (lf 14630977560)) (node (lf 1876137) (lf 127008023060679) (lf 8121131093) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 15638143177) (lf 16712114361)) (node (node (lf 43433863536651) (lf 15436824678) (lf 43433863536651) (lf 43433863536651)) (lf 96768768688294) (lf 6241820755) (lf 3309875)) (node (lf 118207768879251) (lf 16443154581) (lf 53332555767837) (lf 3457393)) (node (lf 1288047087694594070) (lf 4362575925) (lf 9150666052578913616040) (lf 15369207836))) (node (node (node (lf 11208417415) (lf 1786042) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 5436448781) (lf 2040049)) (node (node (lf 97316510998665) (lf 16643981413) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783085) (lf 9003002018649834406036) (lf 3227973)) (node (lf 101715094462601) (lf 100617260679318) (lf 13060754226330580041762) (lf 3383707)) (node (lf 53328528777233) (lf 1441187618913452064) (lf 1080994217999302828) (lf 827422))) (node (node (node (lf 2885804043) (lf 131954281152576) (lf 2885804043) (lf 2885804043)) (lf 11611234443) (lf 1504245711217672206) (lf 3293455)) (node (lf 3422773267) (lf 8855301943827363070096) (lf 1777753) (lf 3293523)) (node (lf 120407060603027) (lf 106115288719541) (lf 1612345848116297798) (lf 16241524752)) (node (lf 1400995) (lf 1679561) (lf 16174948529) (lf 639011))) (node (node (node (lf 86321394720907) (lf 1876046) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 131955422724240) (lf 3227941)) (node (lf 954862087519248530) (lf 3825639475) (lf 119311441666201) (lf 3228003)) (node (lf 88521223397525) (lf 9150449853405433594008) (lf 66527500755017) (lf 131951596797976)) (node (lf 1026919682631073954) (lf 126458200129735) (lf 134706483601589) (lf 16644333688)))) (node (node (node (node (lf 1105927) (lf 14631223350) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 1663051) (lf 16712016057)) (node (node (lf 43433863667727) (lf 827488) (lf 43433863667727) (lf 43433863667727)) (lf 96218677297294) (lf 5973385237) (lf 3473719)) (node (lf 118209782145171) (lf 1396146674501828646) (lf 121510733455517) (lf 3252619)) (node (lf 1318945) (lf 106115557187757) (lf 15235375275) (lf 136349911810076))) (node (node (node (lf 84122371432583) (lf 15436562534) (lf 84122371432583) (lf 84122371432583)) (lf 12416524425) (lf 15906480331) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 136354877866086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 1540279456911474710) (lf 3227975)) (node (lf 119309428007049) (lf 66524279136309) (lf 827491) (lf 10939924496)) (node (lf 53330676293649) (lf 12953559217) (lf 62129454063665) (lf 1982494))) (node (node (node (lf 5033517067) (lf 14362001475) (lf 5033517067) (lf 5033517067)) (lf 12550758539) (lf 53331750412361) (lf 3244315)) (node (lf 14161191059) (lf 133602945179827) (lf 66526963769431) (lf 3473751)) (node (lf 120409073868947) (lf 106115288719513) (lf 128108608643271) (lf 10939990040)) (node (lf 434221) (lf 1876173) (lf 134706483585203) (lf 1785891))) (node (node (node (lf 95118293082253) (lf 16643981390) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 120410953392339) (lf 3162407)) (node (lf 30238650343447) (lf 3825639445) (lf 1117012018962530504) (lf 3424615)) (node (lf 121506572230805) (lf 103916399648939) (lf 108807751456828358694338600) (lf 10469269532)) (node (lf 56628540153895) (lf 5436416071) (lf 1117027413064843444) (lf 11677491246)))) (node (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 14698504331) (lf 958557)) (node (node (lf 95667176464522) (lf 1982560) (lf 95667176464522) (lf 95667176464522)) (lf 35737416622121) (lf 16443416787) (lf 3375425)) (node (lf 963870385950048390) (lf 101717107957927) (lf 53332555800657) (lf 3473785)) (node (lf 53328528793629) (lf 106115557138589) (lf 15168258218) (lf 12214255646))) (node (node (node (lf 92919001391241) (lf 12885450816) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 14027432077) (lf 3293443)) (node (lf 7674638256168252833928) (lf 132503030849681) (lf 119311441748119) (lf 3342667)) (node (lf 7969822186296669536392) (lf 31339772715033) (lf 1876195) (lf 105562780467216)) (node (lf 106113677861009) (lf 12953460897) (lf 1657386792259289136) (lf 12214255651))) (node (node (node (lf 13624254603) (lf 15435874371) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 62128917192781) (lf 3359007)) (node (lf 12013756563) (lf 102816619585683) (lf 66526963769429) (lf 3375457)) (node (lf 981886983818403986) (lf 136901614297241) (lf 127558852821190) (lf 105563317338136)) (node (lf 1417379) (lf 47834058006599) (lf 134156727763122) (lf 1876131))) (node (node (node (lf 918828891648401546) (lf 15369683030) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189316623) (lf 120410819158163) (lf 3309867)) (node (lf 30238650327059) (lf 12685058227) (lf 120410684874907) (lf 3178857)) (node (lf 121506572181645) (lf 846779546229620890) (lf 132506789404841) (lf 12483526684)) (node (lf 100617059377319) (lf 7047094345) (lf 66528305946681) (lf 11677728814))))) (node (node (node (node (node (lf 1138823) (lf 16241770542) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 13490512009) (lf 1693419987324829752)) (node (node (lf 43433863553039) (lf 1785952) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510375) (lf 981902380739747986) (lf 3506479)) (node (lf 47832447049751) (lf 16443187381) (lf 120410617757850) (lf 3285391)) (node (lf 8117414157133615939724) (lf 102816283967642) (lf 9150666052579048063176) (lf 14631010332))) (node (node (node (lf 10134610055) (lf 1523779) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 7315497035) (lf 7852499005)) (node (node (lf 82209907429036952849072140) (lf 16108003440) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446957) (lf 16443482325) (lf 3522881)) (node (lf 101715094462613) (lf 101167352135846) (lf 1585320401323032608) (lf 3391869)) (node (lf 53328528793617) (lf 35738222010417) (lf 16175177933) (lf 14362001438))) (node (node (node (lf 900812294652502150) (lf 12885729344) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745468587) (lf 1504246261309063238) (lf 3514795)) (node (lf 1812127763) (lf 132504104607889) (lf 118761685926038) (lf 3539279)) (node (lf 17044376608779) (lf 35737953443865) (lf 57731273482311) (lf 9664462864)) (node (lf 417827) (lf 811075) (lf 16175177905) (lf 12886237248))) (node (node (node (lf 13624369291) (lf 1785934) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 131955422757064) (lf 3522847)) (node (lf 99516339658901) (lf 8929043885775664726162) (lf 136903762043093) (lf 3514795)) (node (lf 51131384569877) (lf 136901614182553) (lf 66528037642343) (lf 10201333784)) (node (lf 1482925) (lf 118210990497927) (lf 8121131061) (lf 1982499)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 14564270217) (lf 136905641238745)) (node (node (lf 25840603750407) (lf 16107913328) (lf 25840603750407) (lf 25840603750407)) (lf 792729753094504590) (lf 7852433491) (lf 3326259)) (node (lf 100615582834823) (lf 9002857885867424759956) (lf 6510321741) (lf 3482023)) (node (lf 1288047087694594062) (lf 4362575917) (lf 15906660555) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 1523808) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 7315628109) (lf 2040001)) (node (node (lf 114910844559501) (lf 16644874360) (lf 114910844559501) (lf 114910844559501)) (lf 97318524526737) (lf 1761367) (lf 3260741)) (node (lf 101715094446217) (lf 1515577) (lf 1594329250314862626) (lf 83572547584016)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 1974385) (lf 1875998))) (node (node (node (lf 5033287691) (lf 16241918016) (lf 5033287691) (lf 5033287691)) (lf 102816082649227) (lf 1712209) (lf 3490065)) (node (lf 5570256915) (lf 1466419) (lf 53332287348821) (lf 3342675)) (node (lf 102814874558603) (lf 101717107974297) (lf 1612345848116297766) (lf 136349106503696)) (node (lf 1466531) (lf 1745097) (lf 1085497268139327664) (lf 1335374))) (node (node (node (lf 95117487743115) (lf 15435874382) (lf 95117487743115) (lf 95117487743115)) (lf 12685025453) (lf 1728595) (lf 3260709)) (node (lf 1237015) (lf 4094074931) (lf 136903762043033) (lf 3309923)) (node (lf 103914654638235) (lf 9150418326558640242840) (lf 66527500754985) (lf 16241590296)) (node (lf 1368103) (lf 117661167575174) (lf 1117027414004498644) (lf 100067235512366)))) (node (node (node (node (lf 1006706695) (lf 12214599734) (lf 1006706695) (lf 1006706695)) (lf 8486322024707295297670) (lf 1486229663507824650) (lf 16711884985)) (node (node (lf 81604190059559036492267526) (lf 1876064) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1450033) (lf 7852499029) (lf 3506487)) (node (lf 118209782145159) (lf 1396146674501828630) (lf 121510733389981) (lf 3375481)) (node (lf 18144022470681) (lf 106115557187741) (lf 15839543498) (lf 286750))) (node (node (node (lf 110510650499207) (lf 16107651184) (lf 110510650499207) (lf 110510650499207)) (lf 15637881001) (lf 13758980237) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 16242311280) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 1540279456911376406) (lf 3162443)) (node (lf 6789122479188201341064) (lf 35737953558569) (lf 860261) (lf 95667175669776)) (node (lf 88521223381137) (lf 12953559201) (lf 1657386792527921232) (lf 16643981342))) (node (node (node (lf 9597722763) (lf 1785923) (lf 9597722763) (lf 9597722763)) (lf 6862972516324592599178) (lf 62128917192783) (lf 3326235)) (node (lf 10403111059) (lf 102816485367955) (lf 53332287348761) (lf 3490135)) (node (lf 120409073868939) (lf 136902151184567) (lf 128108608643239) (lf 95667712540696)) (node (lf 827437) (lf 1876181) (lf 133605898215603) (lf 1786019))) (node (node (node (lf 112710479126669) (lf 14631485526) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 133605092925651) (lf 3309863)) (node (lf 47830836387863) (lf 4094074901) (lf 1117012018828214424) (lf 3457383)) (node (lf 103914386186381) (lf 103916399648923) (lf 108807751488355205353373736) (lf 10940022812)) (node (lf 56628540203047) (lf 5973286983) (lf 2039929) (lf 11677581358)))) (node (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 119860459298954) (lf 958525)) (node (node (lf 95667176464518) (lf 16643981408) (lf 95667176464518) (lf 95667176464518)) (lf 62125695688745) (lf 14295916693) (lf 3408193)) (node (lf 1253401) (lf 101717107957911) (lf 53332555800609) (lf 3506553)) (node (lf 18144022437905) (lf 106115557073053) (lf 1941613) (lf 1523742))) (node (node (node (lf 110511187435657) (lf 12885540928) (lf 110511187435657) (lf 110511187435657)) (lf 25841543503883) (lf 15906611405) (lf 3326211)) (node (lf 1204243) (lf 106114751766673) (lf 119311441649815) (lf 3359055)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 1908965) (lf 9664225296)) (node (lf 105563922071704) (lf 869298094524989600) (lf 13577312604388730732592) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 16107044931) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 62128917192777) (lf 3408159)) (node (lf 14161240211) (lf 133603213631667) (lf 53332287332377) (lf 3408225)) (node (lf 981886983818403978) (lf 106115288703129) (lf 127558852821158) (lf 10201096216)) (node (lf 1482915) (lf 56630151028807) (lf 1099011914909499570) (lf 15435874339))) (node (node (node (lf 918828892453707914) (lf 126458199326806) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417126) (lf 133605361377491) (lf 3326251)) (node (lf 47830836371475) (lf 12148170901) (lf 120960977617098) (lf 3211625)) (node (lf 121508719730837) (lf 103366643826858) (lf 136904835915977) (lf 105563585773596)) (node (lf 96218610196615) (lf 7047159881) (lf 66527500640313) (lf 11677769774))))) (node (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 14564335817) (lf 16712114409)) (node (node (lf 25840603750411) (lf 1785957) (lf 25840603750411) (lf 25840603750411)) (lf 97318524477583) (lf 1089988771796639890) (lf 3522863)) (node (lf 47832446984199) (lf 12685058197) (lf 1810525) (lf 3375473)) (node (lf 8117414157133615890572) (lf 1548349) (lf 8855486620552901755048) (lf 10469769244))) (node (node (node (lf 11208351879) (lf 1523790) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 6241787981) (lf 7315628093)) (node (node (lf 97316511015053) (lf 1982565) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446953) (lf 14832803989) (lf 3547567)) (node (lf 119307280507029) (lf 101167352135830) (lf 1585320401054597152) (lf 3416479)) (node (lf 53330676293663) (lf 35737953509409) (lf 16175177901) (lf 1785886))) (node (node (node (lf 1138699) (lf 15369502784) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 1504246261309063182) (lf 3547567)) (node (lf 3422740499) (lf 8855301943827497320616) (lf 118761685827734) (lf 3162451)) (node (lf 1270030489893355530) (lf 66524816023593) (lf 57731273482279) (lf 15369109520)) (node (lf 811043) (lf 696397) (lf 16175145169) (lf 548899))) (node (node (node (lf 13624500363) (lf 786510) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 114912656949392) (lf 3178789)) (node (lf 117108525703317) (lf 8929061901273685835922) (lf 119311441764505) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 7084382990303170461848) (lf 62129454243913) (lf 15369175064)) (node (lf 1876141) (lf 127007083520135) (lf 136905641320661) (lf 1982627)))) (node (node (node (node (lf 1335443) (lf 12214452278) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 15638012041) (lf 136905641238713)) (node (node (lf 43432789794823) (lf 1982682) (lf 43432789794823) (lf 43432789794823)) (lf 96768768688270) (lf 5704933397) (lf 3359031)) (node (lf 118207768879239) (lf 1499191) (lf 53332555702301) (lf 3506545)) (node (lf 1288047087694561294) (lf 4362575901) (lf 15906660523) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 1523813) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 14027432139) (lf 1974465)) (node (node (lf 114910844690577) (lf 131956831289446) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849709) (lf 48934106587159) (lf 3293509)) (node (lf 119307280490633) (lf 35737953558581) (lf 16309346531) (lf 85771570872336)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 62129722695729) (lf 15435874334))) (node (node (node (lf 2885902347) (lf 136352327729216) (lf 2885902347) (lf 2885902347)) (lf 12550791339) (lf 53331750412365) (lf 3424537)) (node (lf 10403094675) (lf 1378130076700524562) (lf 66526426882133) (lf 3359063)) (node (lf 120407060603019) (lf 136901614297269) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 1859747) (lf 1876169) (lf 134706483716307) (lf 14362001443))) (node (node (node (lf 95118293049483) (lf 16107044942) (lf 95118293049483) (lf 95118293049483)) (lf 15906250925) (lf 47834460741651) (lf 3309861)) (node (lf 17044108140563) (lf 7852171315) (lf 136903762026649) (lf 3342691)) (node (lf 86322065875085) (lf 9150449853405433495704) (lf 66528037642313) (lf 136349643374616)) (node (lf 30239724216359) (lf 126457260597382) (lf 1117027414004498612) (lf 12483674158)))) (node (node (node (node (lf 1543626759) (lf 12214640694) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 14698520779) (lf 1121530463204868280)) (node (node (lf 96216999387275) (lf 15435874400) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 14564368595) (lf 3522871)) (node (lf 819738705199775878) (lf 1396146674501730326) (lf 121510666338508) (lf 3424633)) (node (lf 18144022470673) (lf 103916399665309) (lf 15839543466) (lf 1335326))) (node (node (node (lf 92919001325703) (lf 1982650) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 14832771277) (lf 3227907)) (node (node (lf 7674638256168252850316) (lf 136355548954736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 1540278906820018198) (lf 3244363)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 893029) (lf 100065222246416)) (node (lf 106113677893785) (lf 12953526449) (lf 1657386792527921200) (lf 11677319203))) (node (node (node (lf 10403029131) (lf 786499) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 53331750412305) (lf 3391773)) (node (lf 12013723795) (lf 133603213615283) (lf 66526426882121) (lf 3539287)) (node (lf 837755303000948874) (lf 101717107875993) (lf 128108608413863) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 125358554317000) (lf 134156727894226) (lf 786467))) (node (node (node (lf 112711552868493) (lf 14362083414) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488486540) (lf 118211795902611) (lf 3162411)) (node (lf 30238247673863) (lf 7852236853) (lf 121510733439179) (lf 3506535)) (node (lf 121506840682645) (lf 103916399583387) (lf 136905372803303) (lf 95667980976156)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 66528306077785) (lf 117659421818926)))) (node (node (node (node (lf 10134560903) (lf 16241836086) (lf 10134560903) (lf 10134560903)) (lf 3288670217) (lf 1679437) (lf 893021)) (node (node (lf 95667109314694) (lf 15435874405) (lf 95667109314694) (lf 95667109314694)) (lf 35737416622097) (lf 14832836821) (lf 3440961)) (node (lf 84628054252200188107210772) (lf 101717107859607) (lf 53332287299617) (lf 3539321)) (node (lf 35736342749209) (lf 851282596235411612) (lf 7584194637) (lf 12885426206))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 1342096881098178570) (lf 14832738445) (lf 3350935)) (node (lf 1543675923) (lf 132503030833297) (lf 118211661586583) (lf 3440975)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 1941733) (lf 9664315408)) (node (lf 105563922071696) (lf 581699) (lf 16175177961) (lf 1523747))) (node (node (node (lf 11476787339) (lf 1982531) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 62128917192721) (lf 3440927)) (node (lf 14161436819) (lf 133602945163411) (lf 66526963769417) (lf 3440993)) (node (lf 981886983751221386) (lf 136901614280857) (lf 127558852591782) (lf 10201186328)) (node (lf 1417385) (lf 56630687948871) (lf 133605831098546) (lf 15436374118))) (node (node (node (lf 1171471) (lf 131955757547606) (lf 1171471) (lf 1171471)) (lf 1360113478899417102) (lf 120410953375891) (lf 3359023)) (node (lf 47832446984211) (lf 16443154611) (lf 120960977617050) (lf 3309929)) (node (lf 6936696433977169445004) (lf 103366643826842) (lf 136904835915945) (lf 10469531676)) (node (lf 127005338443943) (lf 14027399367) (lf 1693419988130267224) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ee3a282a30ff5 0x22f615182a90fe1 0x22f439a82a10e75 0x22fe22a8444917b) (w 0x9fa460c40707ad 0x1cac37848c38102 0x196a463c69b118b 0x232634d865b8e56)) (q (w 0x1c6434048cb8316 0x2272467c6f3119b 0x1a6a468c8970aca 0x138c3b548d38e56) (w 0x1a9246ac8b71132 0x1c6432f46a58c8e 0x191435148d78de6 0xdfa46cc663075e))) (q (q (w 0x1c6438b48db8282 0x180446fc69f11bb 0x1c5c38c870891c3 0x239620384f491c7) (w 0xf5a473c52f0ab5 0x1cac33f48e989d6 0x23b638c86de91d7 0x23be29387178e2e)) (q (w 0x15942ff48f18c06 0x23d632d86da91e7 0x1cac38a48f7831e 0x23ee39586da91f3) (w 0x1a7a47ec8c50e29 0x190c37a48ff8e32 0x234e469867e9203 0x1804481c8f90d1d)))) (q (q (q (w 0x8ac2c549058626 0x242621788c0920f 0xc9a485c72b0e0d 0x1992486c10905be) (w 0x1b94326490f8c8e 0x244612782928c9b 0xc9a489c1f504f9 0x23ac383491585ba)) (q (w 0x24660a08380922f 0x198248dc2a1075d 0x1e7248ec6830e1a 0x24863cc891f849e) (w 0x131a491c0ed064d 0x8d41924925821e 0x1d12493c2030abe 0x42494c1a70346))) (q (q (w 0xc4a495c1cd05c2 0x12842eb492d8672 0x17ca497c475098a 0x101c2634931860a) (w 0x242c378493387fe 0x24de0308598926b 0x24740c64939851e 0x6341c388da9277)) (q (w 0x190c34d86610756 0x192633f86830c92 0x19fe0d080f3031d 0x157246dc2f905c5) (w 0x23240c7493d8412 0x1f44008493f875a 0x250e37286e29283 0x1c3436049458d46))))) (q (q (q (q (w 0x252637286c2928f 0x1904348494b8d0a 0x253e47a8524929b 0x254639287270d39) (w 0x20ac0a5814f0021 0x1f5400849538f82 0x5440a4814d0fab 0x1f14008495392a6)) (q (w 0x1f663ec80108f8b 0x1ac23e0c7c10021 0x255633883c90c7e 0x1302474c4e711d1) (w 0x25141d6495788fa 0x1a0e321868292b3 0x56a4adc6a10502 0x420adc15d0016))) (q (q (w 0x1f6e1eb815d8fb6 0x180a4aec72b0d1d 0x257434d495f91be 0x1a524b1c31712c3) (w 0x198c18b89658c8a 0x25a638c86d092cf 0x25b625a896b8cbe 0x1c544b7c72b0d9d)) (q (w 0x25ce4a6865e92e3 0x25d62dd86470e21 0x25de33189650631 0x1a1a3dec7bd0021) (w 0x25a435f46478c8e 0x25ee22484b512f3 0x220a4bec243051d 0x25fe41f88110672)))) (q (q (q (w 0x205440884d31041 0x260e4b786da9303 0x198a392c7270e49 0xce444e46458c8a) (w 0x1a22331c8151086 0x18e633682cf0c72 0x19b643d87d103d5 0x19c2344c6a90791)) (q (w 0x1ac431fc1d70c7e 0x1762179c3c905e6 0x1f4629d86718a82 0xdfc4c2c06306f9) (w 0xa0447586da930f 0x262e23f84c49313 0x26360e481cd0655 0x16624c7c24f0515))) (q (q (w 0x36c0084991849e 0x265629785969327 0x1af24cbc95b0759 0x266e36d89998e56) (w 0x14bc2ef499d8892 0x2686379854e933f 0x26824d1c9470cc1 0x240436949a18c82)) (q (w 0x23364668690934b 0xc1c253817d01d5 0x269e4b6818e860f 0x1e8a4d4c7190d7d) (w 0x157a4bdc7a512f6 0xb743ce49ab8412 0xe3c3bb49ad8f66 0x26c62b2854e935f)))))) (q (q (q (q (q (w 0x218a46cc8d9031d 0x1b4436084b50892 0x197c33086410c86 0x42320c97b031e) (w 0x2634008497b8f72 0x1f363e68010931b 0x6024d9c2fd01d5 0x15042eb49b58a2a)) (q (w 0x93414749b78a76 0xa0448e818e9373 0x8460e482109377 0x26f61c882d106f9) (w 0x26fe08482db064d 0x201a4e0c6430e15 0x10424e1c7f709a6 0x9cc2cc49c58af2))) (q (q (w 0x10e42d549c784ce 0x7841b549c98a7e 0x7941b6436b86de 0xa7c1d7436f83be) (w 0x104c23685049397 0x273e48b85b6939b 0x274602c805f0161 0xda24e9c4730985)) (q (w 0x222a4eac1df03ca 0x130a4ebc81303ea 0x8d420849d991d2 0xbe4180837e93b7) (w 0x277e466828293bb 0xc33387210c65 0x138c30149e183ae 0x279625180ea93c7)))) (q (q (q (w 0xeb24f3c40d0085 0xa4f4c27f11a6 0x1812319c6350c66 0x146231ac3171206) (w 0xe1c1d549eb8932 0xcdc19c876e93db 0x1fb419c87f093df 0x278e19f89e293e3)) (q (w 0x14c24f9c1f50aa1 0x1a4a298c1cf0a76 0x1942cd49f58c86 0x166a4fcc06313ef) (w 0x1af24fdc05f00c2 0x190c350490b9216 0xce43cf46438e16 0x27f64b083148e17))) (q (q (w 0x27fe474810b0985 0xa3a500c15309fd 0x1bd2501c26704da 0xb0405846f593ea) (w 0x281615980b493eb 0xeaa48bc91704fd 0xc4a348c69111fe 0x1c8436348ff83ea)) (q (w 0x1c8435a46c78d52 0x200c14f87488d6b 0x213a503c2790542 0x11f42824a09867e) (w 0x283638c86f29417 0x13224e7c9cf0501 0xf5a507c02b005e 0x23e435e4a11893e))))) (q (q (q (q (w 0x23e606a84fe8d7b 0xe12509c49907ad 0x1bd418b4a15859a 0x245c2dc4a178a9e) (w 0x1a1e4ba8686922f 0xc9c4bac2270421 0x4250dc32b1433 0xc242f947538ea6)) (q (w 0x1bc1ce817e943b 0x7660ec8010943f 0xcaa510c5290bb1 0xb741c24a2385ba) (w 0x289e1c98380944b 0xf5a4aac95503ad 0xfb201fc1e3007e 0x25642914a298802))) (q (q (w 0x28ae22f852692b3 0x1312516c6e50e1d 0x23a44924a2f88fa 0x28ce25285d69463) (w 0x148a51ac47909fe 0x10042624a3789aa 0x25841d74a398992 0x201c4f883151477)) (q (w 0x75a51ec7ed0fe2 0x28fe17786398c72 0x62c520c96b0965 0x131425085f29487) (w 0x23d42914a458bb6 0x504283818b148f 0x292623e8a0b09fa 0x292e282843109fd)))) (q (q (q (w 0x177a526c0f50315 0x15642984a4f85ba 0x294e29785d694a3 0x295618a8973031d) (w 0xeaa52bc38f0755 0x260c293495f92be 0x15a40fb4a59896a 0xdf20fbc5510a96)) (q (w 0x149a52dc2ff0612 0x297e0c68a5d91ea 0x1812530c08308ae 0x23be2b284e311de) (w 0x293407a84d512d9 0xf5c239841c94c7 0x28b651686e294cb 0x16d2533c2dd0bb1))) (q (q (w 0x1fd2534c56708ba 0x29ae36d852508aa 0x179c0f585a70b15 0x266c2224a6d8bd6) (w 0x1b52538c52714df 0x25cc18a496592ca 0x1b44476852294e7 0x29d652e818a91db)) (q (w 0x62a53bc4550b69 0x29e6082896d92da 0x289253dc1050f31 0x15ec2ae4a7d84a6) (w 0x2a06229852694ff 0x1dda541c2250421 0x6843aa4a858336 0x8041ab8328950f))))))) (q (q (q (q (q (q (w 0x1ac635883c89513 0x62a545c0330269 0x2a360a08151150a 0x141c2898a850a45) (w 0x2a3e1e8841c950b 0x7ac2d5820514fd 0x156c017855c9523 0x2a440ef8a6d1527)) (q (w 0xf4429785d70bd6 0x2a56294859a94db 0x15942a588fd0c09 0x148c47d868e952f) (w 0x1fc44f881a7062a 0x6c452c4a998fda 0x24d42a54a9b81f2 0x159422a8a9d8b6a))) (q (q (w 0x1b5637286d4953f 0x1302550c2531255 0x5543f74aa387de 0x176c3dc80db0022) (w 0x1fe428284fd094a 0x106c4c984fe954b 0x175c2ef84a50ff2 0x2a96552858d0f72)) (q (w 0x23cc471c8e30b69 0x2a9e40088030aca 0x2aa637386a514ad 0x131234bc6a70d2d) (w 0x1d52555c4c1005a 0x2aa42914aad9536 0x185c0d6832d1553 0x77c31685870fe2)))) (q (q (q (w 0x18ac3bb87ff0b56 0x1fd41ef8a9e955f 0xeaa54fc7fb1006 0x1ca42a586290bf2) (w 0x1b8c37286a30dee 0x6b43fa852307be 0x2a7c31787f1135e 0x201c3fd87770b3a)) (q (w 0x17e63fd8801155e 0x1fb4394ca7b0629 0x1cac196835b0d1e 0x6b42c38a6b0c2e) (w 0x200c2d587f103be 0x1ddc3ff862b0c5a 0x270c26a8755059a 0x176c3fb85290bf2))) (q (q (w 0x12943fd8aab0bae 0x13f42838513093e 0x17e63fc8aa507a2 0x1a3e4018455154d) (w 0x1e644d781a712bd 0x1ee44f882e302a2 0xb743f749af8fe2 0x270c347862f135e)) (q (w 0x17842f585e7100e 0x2aac3fd859d000e 0x177c51a87f50942 0x1fe42fc858d0bae) (w 0x28b429045f9954a 0xde412a468f8b6a 0x2a1454684fe94d7 0x1cac38c86db0cbe))))) (q (q (q (q (w 0x41425a86cf0da2 0x264a542c7ed0f32 0x1fe451a84fd00ca 0x29b42eb85df094a) (w 0x1ffc3dc85f90a5e 0x264e31687f08bf3 0x1cd2536caab1545 0x28c0c98295016e)) (q (w 0x11542dc40a380fe 0x2a8e0158210953f 0x2a8a552c325064e 0x2a8e192832703c2) (w 0x1fe2535c06314d5 0xf5c21e843309fa 0x1e622fcc7ff0bf2 0x2abe2928aa7834e))) (q (q (w 0x149c2dc80a30891 0x1c6436d87070d7e 0x12c436786d10e56 0x4140c540a388aa) (w 0x1bdc33281f70da3 0x1b8c37386e50d4e 0x4c288819b0a4a 0x54400887990eee)) (q (w 0x19d429687ef02aa 0xf2435786d90dda 0xf7c05184d1099a 0x1edc3f987f508aa) (w 0x11b42ce87fd0f72 0x11f43fb88010906 0x200c2208439083e 0x10cc28081410b4a)))) (q (q (q (w 0x1fe423c83d7087a 0x7de3fd87ff0bf2 0xf2437487210d51 0x19d62b2854a8ccb) (w 0x1aa636f89690965 0xc9a558c3510649 0x16a40f54ab381b2 0x2ad624d85e907ae)) (q (w 0x157255bc2550b35 0x2aee2bf8ab98406 0x16a42cd8a6b0a01 0x11e41eb8433087a) (w 0x1aac1e44a6b8a5e 0x157410280108d57 0x166c280857f00c6 0x1764219843d156a))) (q (q (w 0x11e42418a6b07ae 0x17e43ff87b90ff2 0xfb2535c1f70a5e 0x156c55ac55d005e) (w 0x156c4838560957b 0x110405187f4920f 0x1fdc4e183d70872 0x16743fc847d08f2)) (q (w 0xf6440185f908da 0x7dc2978a6b120e 0x2ada051c7fb0ffe 0x83c2b04a6b883a) (w 0xb5c535800507da 0x2af42bd81eb05a6 0x11d424d85d90a5e 0x169c2d283d708f2)))))) (q (q (q (q (q (w 0x17e43ff87b90146 0xca2051c1f70a5e 0x2a1c3cc41f786aa 0x1ee4008810b0bf3) (w 0x1e640768a4894d7 0x29b426583ef0992 0x3cc51187ec950f 0x1fbc3cc8a4901da)) (q (w 0x29b42658a87141e 0x29b427687550352 0x105c27e85150eee 0x1fec3ff83d70ff2) (w 0x2a340cd894e9493 0x11543f78799020a 0x141c28a87770fea 0x1fe4525841709fa))) (q (q (w 0x1fdc40187ff07ae 0x2a1e52487fb0fda 0xc9a55bc22b0b0d 0x298c3aa835b021a) (w 0xb7400887990336 0x1ee43f7815502a6 0xf5c52581410fee 0x1ddc3fa83df0ffe)) (q (w 0x1fe420b84fd0a2a 0x29243fb87ff07ae 0x176a524ca871002 0x1fea543c5e905a6) (w 0x260c2904a499492 0x1abc1e44abf896a 0x152c36c83dd0d5f 0x175c0eb85290cde)))) (q (q (q (w 0x17842f185e5043a 0x1c3c47986050b76 0x1b8c372871d0dee 0x159434785210b42) (w 0x105c27e43dd88aa 0xf7428387f90bc7 0x1fec3fa8a6d0996 0x20043fe87b70fe6)) (q (w 0x200c3ff83d7083e 0x17ca560ca49100e 0x2b0e2eb85df05fe 0x1fec3fa89c307b9) (w 0x1fe420b84fd0a0e 0x1ff43db87f31582 0x1ffc1eb841f1002 0xf7652488071006))) (q (q (w 0xeaa524c7170bfd 0x2b063518a2313e2 0x1492562c19b0a45 0x2b262238ac79336) (w 0x19840c64acb8106 0x2b02566c6c10e1a 0x43c37187ef0dca 0x283c26584f50a46)) (q (w 0x141c31588071556 0x14543bb81ad071e 0x18bc3f884fd0ff6 0x1ffc1eb87f9082e) (w 0x7945224ac187ba 0x54c06d80d504aa 0x2b040084a4580c6 0x18c3dc862b148a))))) (q (q (q (q (w 0xf7405185991496 0x1fe43ff83d7082e 0x1b1e36383c88f73 0x15ac05f848f08e2) (w 0x152c0b384b1096a 0x1cac37b86590d9e 0x1b9c36d86e50d4e 0x1fd429183df0dc6)) (q (w 0x6b43dc87f71386 0x1ddc3fd87f1071e 0x50428385150c5e 0x1ff43f98a4b09fa) (w 0x105c2ca8529083e 0xf743fc862b100e 0x200405187ff07ae 0xf764ce8526817f))) (q (q (w 0x1412247c4e514d9 0xde43f7465982aa 0x1b8e2cc85050d9f 0x1cae26584ef1559) (w 0x1cac30b832d0e51 0x158c3f782dd0fda 0x1b9434986f70a96 0x22fc36086c30e1a)) (q (w 0x104c3fa83df08aa 0xb342eb85290dc6 0x123c3fb85e70bb6 0x18b43fd88030fe2) (w 0x200405187f90c56 0x41418a448f817e 0x22fc35e88f28d83 0x12ae07384aa8d7b)))) (q (q (q (w 0x165c2ca80670839 0x200433a88028d87 0x1b962508a6c8dc7 0xf7c3f782dd1509) (w 0x270c3fa870d8ff2 0x123c05f85db0ff6 0x29c2394c7f71002 0x69c2c485cd089a)) (q (w 0xe843cc81df04da 0x164c3f7837d02a2 0x28c3ff870d0bbe 0xf7c209848f017e) (w 0x1fe431787f11002 0x1fec4e186bd1006 0x13fc20987f507be 0x17842f584a509fa))) (q (q (w 0x123c40380bf0e52 0x1af63fb87f91002 0x22fc379c9a90de5 0x29d2371c8030dc6) (w 0x132407687990342 0x104c0a086e307b2 0x23a427e84ff0eaa 0x29b422a84cb093e)) (q (w 0x201c1e887ff0fea 0x1fe435e87fb091e 0x200c2eb8529017e 0x3cc30d8a988e1b) (w 0xb743f689af0f32 0x1d5406d87ef05ae 0x132c24f88e909fe 0xb341e887ff14da)))))))) (q (q (q (q (q (q (q (w 0x201c2ed870d0c5e 0x1fe435e87fb091e 0x2fc35e86e5017e 0x123e47d86f0817f) (w 0x22fa35ec39506fd 0x99c12a46f187be 0x1b3c51a470d86e6 0xf44033841d0bbe)) (q (w 0x28c2978595132a 0x105c3fc46cf817e 0x16543ff86cf07ae 0x2fe05180bf0a5e) (w 0xeba367c0830319 0x19420e4729866e 0x1ee606889b28e57 0x852107c1c9041d))) (q (q (w 0x15042f642158392 0x17c62a085f08bdb 0x952172c1cd05c9 0x72410942558396) (w 0xb9e0e682e68427 0xb8a2f7c5410bdd 0x150449842e3839a 0x17ce2a085f291f7)) (q (w 0x161a2c2c53d0b09 0x14f42c545878a7a 0x16ae29f85aa8b17 0x236a2c4c53d0b11) (w 0x129450e48db839a 0x1c360e6870c9263 0xf822b8c5350ae1 0xf0420a43e1877e)))) (q (q (q (w 0x8fe0e1823e882b 0x15d22b9c5350ae5 0x71416745758a6a 0x168e29b85a2859f) (w 0x7e2238c3c308e1 0x71c29541f98382 0x14b60e3852c8a57 0x28fa4cec10d1511)) (q (w 0x135454d49a98a72 0x26ce0048a90935f 0xa31dc63b0005 0x18dc001463d8c7a) (w 0x18de33381d68007 0x75a333c66903ad 0x19bc0eb46698cd6 0xf2635683c883af))) (q (q (w 0x193a32bc7270cad 0x1a9c328464f8e32 0x19ae39086e88ca3 0x19da337c7210ce5) (w 0x1c8c33346738e42 0x19de38986ea8ccf 0xa353c7130d65 0x1c4c33440038e26)) (q (w 0x1aae38986aa8cd3 0x192a1e4c7050791 0x1b6435c464b8db2 0x1ace36c86ca8d5b) (w 0x1aba31dc6d90c75 0x1a6432a46af8db2 0x19f634c867c8cab 0x18f2346c6990d19))))) (q (q (q (q (w 0x724008463d8d32 0x7760ee80108393 0x420e7c1cf0021 0x73400841cb8396) (w 0x76e0ed8010839b 0x4234cc7c90021 0x1f7c00846b98f2e 0x1b663f380108d97)) (q (w 0x42374c7e30021 0x1fac00846eb8eea 0x4639980108e0b 0x7aa004c00903d5) (w 0x3c0f5400d801a 0x7ae1e2852a801f 0x7aa295c3c50a59 0x14cc29541eb8a66))) (q (q (w 0x14b62a089308a57 0x2982299c1c51351 0x6845314713834a 0x1c8629f89b28e33) (w 0x1aba391c9a50a95 0xb8a393c4d7099e 0xfa42424733841a 0x236a3bac0df039a)) (q (w 0x841084797863a 0x3400481cc8f93 0x15ac2b689548fbf 0x1c06c8a1a8fc7) (w 0xeb432185b88fcf 0x24c631d868a8fd7 0x269630189710965 0x177a4d4c4991465)))) (q (q (q (w 0x112a4d9c5d90936 0xe3431f4a1d959a 0x28fe06f84849467 0x237e1d788df0c09) (w 0x34007800912f5 0x29865668446948b 0x2882531c08308b2 0x5443f74a21859a)) (q (w 0x290a542ca570eee 0xfa42644a4381ea 0x2a461ec84449513 0x16524d2c0f91349) (w 0x9ac2d54a9b8b3a 0x131a560c59b155b 0x25443144acd81da 0x2b3e01381c892a3))) (q (q (w 0x1bfa4d2c33f1349 0x1bf42b84ad18d5e 0x3544bd46678cce 0x25ea37ec4c51556) (w 0x13f427f80d500ca 0x2552569c4c51556 0x13f24aac5a10b3e 0x16ea56ac46d0826)) (q (w 0x1f9a56bc3af0c86 0xa426447e781be 0x29163ff8a4495b3 0xeaa56dc2230ae1) (w 0x15e42ad4add8362 0x2a9c3f84adf87c6 0x2b7e2978ade95c3 0x2492359c6b30dd9)))))) (q (q (q (q (q (w 0x18bc570492587d2 0x2b962978ac295c7 0x2002573c52f0b29 0x5c31e4ae991ce) (w 0x2bae2248445009a 0x12c425a80c908e1 0x11c457586cc95db 0x32625884b50192)) (q (w 0x2bbe051857911cd 0x1b2405f83f10791 0x1ff42588aed08da 0x2fa1e4c8050fe6) (w 0x1b263ff83d708f2 0x180a576c3e712f5 0x165256dc5ff15b6 0x32578c5a5082e))) (q (q (w 0x13420a4af38736 0x2ca57ac449088a 0x43c2fc4af7886a 0x45454445f994d6) (w 0x2a2623e8ad294d7 0x1b22569c63f0e01 0x15e45738af9882e 0x1cd257dc8e715de)) (q (w 0x64c02c805f0166 0x1484291897b08ae 0x1b7c20283ff07ce 0x2b9c2cd89690146) (w 0x11b424184f70962 0x146257ec3d90a5e 0x148a57fca0b029e 0x2fa580c3ab128a)))) (q (q (q (w 0x2c0e3ff8ae5079a 0xf8c473840b0981 0xf3457f4b05817e 0x11f405f841b0796) (w 0x55420d850095ff 0x2c2601d8238960f 0x140e0aa841b0a05 0x4ea575caeb0d75)) (q (w 0x2a343cc4b0b8f72 0x29ec259846d09fe 0x1b9c36d890f12de 0x28c1298aec94f7) (w 0x2a362978ae70b36 0x105c20d8aed0d91 0x2c0c24187ef151a 0xf2c2d54a8d95f6))) (q (q (w 0x2b9c2cd80a304d6 0x25c42ff4aed8a5e 0x1484082861b0966 0x8343f68a7b0f32) (w 0xf9c47385610ac6 0x105c20d86c912f6 0x11b424187ef15da 0x270c3fb88071606)) (q (w 0x2a3440184550a5e 0xf9c2b04971900a 0x2bbc5764a7b841a 0x2c0c27b8afd15ce) (w 0x2a3628389c30fee 0x2bbe2b084030ab9 0x25c64028a8d12e1 0x17ca354c6a90a45))))) (q (q (q (q (w 0x164c52d80bf079a 0x2a3616e8a4f0bb6 0x66c5468a790fd9 0x5040a887770f32) (w 0x20041ef84ff09fa 0x270c40289710fde 0x23ec5514a798fee 0x12344794a8d8be6)) (q (w 0x25bc46e80c90962 0x148436d86df1332 0xdfa57dc3df08aa 0x176c28c852d02a2) (w 0x2fc16e83cb079a 0xb3454c4afd8fde 0x164c3cc8385020a 0x544282862f1586))) (q (q (w 0x2fc1e583cd0a32 0x2bf43f687ff0fde 0x20042838afb1006 0x1fcc3db88070fee) (w 0x270c402897114f2 0x2a6618485f294f3 0xdfc1c285930bb2 0x2b12581c2dd0a02)) (q (w 0x5443bb87990a22 0x64c14a80b8958b 0x180c30e83ab0752 0x1b5c35287f113e2) (w 0xd4317896f0e2a 0x1fc22684570e6a 0x112c22286c91006 0x2c0c20984170de2)))) (q (q (q (w 0x201c583897b0a02 0x251c402848308f2 0x1b7c3f78ac50da6 0x29e423684b112d2) (w 0x1fdc4b8880107be 0x2b8c29140359386 0x200c4b486df0a0e 0x12c401a850715f6)) (q (w 0x20041ef8a7908da 0x201c3db87f312e2 0xd63fc89c30fee 0x14bc57384310d85) (w 0x25c607684c88e6b 0xfa4263497b87b2 0x27c617d82e49387 0x2b1253cc3850702))) (q (q (w 0x3b40c5865b0db6 0x132c05f84010992 0x1ddc0cd81411512 0x11f427f879902a2) (w 0x2b1601a88050fde 0xc52571c94f0315 0xe1257dc697059a 0x28f2581c3e51256)) (q (w 0x173414a862f142a 0x101c20580ed0bf2 0x163458184c10992 0x14640a88a0b0b26) (w 0x2bfc1e583cd1586 0x11f43ff8afd017e 0x1d5419f88ee942b 0x130426484eb0bf2))))))) (q (q (q (q (q (q (w 0x282c20986e307b2 0x2b0c28c852902a2 0x2bfc1e583cd1002 0x2bf43f680bf160a) (w 0x115423e88070ffe 0x106c50545f99006 0x201450a85f88dc7 0xd601a8ac50fde)) (q (w 0x1fe22fcc2d70bb1 0x5341c04035806a 0x2c24247ff84a6 0x9242d54807883a) (w 0xe0250ac59b0b2a 0x16d251ec3930492 0x2bf62288ac58b3e 0xc92582c4130a01))) (q (q (w 0xd43fd4b0d85ba 0x145428983d6806b 0x166c21e8aac961f 0x1ad43444aad8b2a) (w 0x108c35acaf50d13 0x1bc426883df1623 0x15ca248c49108aa 0x242c2dc4b1395a2)) (q (w 0x156c017820e9217 0x105c1eb4b158aba 0x13a427283d6962f 0x16a403182549633) (w 0x148258dc5950b36 0x2af258ec509099a 0xf5a58fc55b0802 0x200a590c4f109de)))) (q (q (q (w 0x10dc4604b238c56 0x88458948c1893e 0x2c4e2da85b907fa 0x2962592c14b09fd) (w 0x1aea593c1a101ea 0xb6c1954b298c7a 0xd9401d813c9657 0x2c7c25c80be965b)) (q (w 0x12e6473852f0802 0x2cbe05f84030981 0x2cc616e824906f9 0x2bb2597c47d165d) (w 0x177a57cc57d15f2 0x3cc0c54b338906 0x10f421984fc966b 0x2ce621b83d6966f))) (q (q (w 0x2fa59dc2dd06fd 0x1fe401a847d09d2 0x115457a4b3d900a 0x152c2948594967f) (w 0xf7c25886d31202 0x11b420b8ae71002 0x1fe405f80a30d92 0x201426585630816)) (q (w 0x1e62051cb3d0fee 0x2fc2788755164e 0x29a434446c98996 0x2c74211861f15ea) (w 0x270436f86f10a42 0x12c43698969128e 0x1ff422a86c908da 0xf7c26587fb0fe6))))) (q (q (q (q (w 0xd405184b91002 0x28e59e87f7100a 0x12e62f482d70bb5 0x28e01a80a31645) (w 0x2b82344cb1d0191 0xf7c57446c98c5a 0x13443554ae187b2 0x2b8457a83c90d6e)) (q (w 0xf22574c7f30ffa 0x2ba65708ae90a36 0x2bd4258846f15d5 0x167c4cc896f0792) (w 0x148455f868f0db6 0x2bae22a87b70fe6 0x640d981a70129 0x1bb42a785250c96))) (q (q (w 0x1c3c29588c51286 0x167c57e8a9d0e0e 0x1bc4224804d0d6a 0x134422a87f30ffa) (w 0x661ef8aeb099a 0x2bf404ac6650a55 0x266450687070a96 0x644c9464b8d7e)) (q (w 0x2bac26884cd0c96 0x16b457c880107be 0x1fdc2b187f30ffa 0x1a2200cc7f9165e) (w 0x26644b789430922 0xf7c2da87070e1e 0x115400c88010c3e 0x1fdc315880315f2)))) (q (q (q (w 0x1fcc3fe8563165e 0x2c0a00cc7f90f6e 0x24ac50585df0b26 0x2aac05f84c10dfa) (w 0x2fe544847d15fe 0xf1c2378b290829 0x324258804d002e 0x26644b788bf0892)) (q (w 0x11542908abf0db6 0x9244e38380802f 0xd943f88a45150a 0x1b24316832d06be) (w 0x1cc058404d8c2e 0x14142e78aac878f 0x1fc41d28a850a02 0x1784314862d0d92))) (q (q (w 0x270439285b9009a 0x1b9c37086dd0d4a 0x167c55385250b5a 0x1ff445f86b50826) (w 0x1fc426684d108aa 0x5c26a87550c5a 0x1fdc3f987b715c2 0x643fc87ef017e)) (q (w 0xd440280a30ff6 0x251c3708aae809b 0x115431687f1009a 0xd459180350ff6) (w 0x29a45768800809b 0x270445f86b50826 0x16b43f987fd128e 0x2c343f640bf88aa)))))) (q (q (q (q (q (w 0x7b431f832d065e 0x15a42a882a50756 0x16e4589852b0fe2 0x1c1c376862d0b6a) (w 0x266435886af141a 0x2ba4268851d0d7e 0x2fc35086d30792 0x1edc3f987fd08aa)) (q (w 0x187c31187ef0bea 0x1fdc570850d0a12 0x1fe402685071512 0xd43fd80a30032) (w 0x6601a8b23100a 0xd62eb8a3f0bb1 0x18da026c2dd1549 0x2fe29580a38cd6))) (q (q (w 0xdfa1e4c26b04a9 0x2c3c280446f8612 0x147638b85228923 0x2842325c105031d) (w 0x55453e46658862 0x120408984c48d13 0x1b762f385d68d93 0x1bf624181530a09)) (q (w 0x13ca38bc4810989 0xb8a279c3cb07a2 0xb841c2475585f6 0x1fbe2188a128f6f) (w 0x2c923f8c4d30a4d 0x125c24447fd8906 0x156c20589069003 0x264e52485269007)))) (q (q (q (w 0x28ac509ca2d0b75 0xe6c0bf4a2b88be 0x6600c87f4947f 0x162a3fac0f314a9) (w 0x1ea522c40b0462 0x14bc4834a49886a 0x17cc0f285aa94d3 0xac06c81c8950b)) (q (w 0x18dc339823e9513 0x16642e2828e954f 0x2b861268380955f 0x984215849305e5) (w 0x59e0b48167043a 0x2aa20b4c1a70f35 0x14444ac42618a22 0xd2441042f3871e))) (q (q (w 0x132c1ec83dc8857 0xe12249c4c50992 0x18c0e54959849e 0x2ba6297859a9553) (w 0x25c575c251051d 0x25c15d8aea95db 0x138c1a48b0095d7 0x17942d1862895f3)) (q (w 0x136c357870303ae 0xd0c1c583aa8b47 0xa5c14d86368e07 0xa5c14d81d695fb) (w 0xe0417d838495ff 0x3c00687bc9603 0x5441c04b039032 0x2c0e0048b029627))))) (q (q (q (q (w 0x2c8e25084970bad 0x2962594c0990521 0x93c1c04b2f8312 0x2d062978b22967b) (w 0x2d0e28080dd09f9 0x15724d3c0f5134d 0xb5c1be4b4583fe 0x165c219841c968f)) (q (w 0x15325a5c59b1693 0x266c22348c7918e 0x2c0e40c8b029337 0x2d363cd81a11029) (w 0x2c0a5a7c2e106fd 0x237a5a8c39d0736 0x153a46fc2a10aca 0x61a47ec60511fa))) (q (q (w 0x23ca067c185019e 0x1a3c36f861911ba 0x203a347c5650a42 0x14bc5604b5388aa) (w 0x102c1eb4ac195ce 0x2c7e2978b41163e 0x2d563de892b1665 0x2d5e16b85e90bb1)) (q (w 0xdf25acc1ff0515 0xa2a5adc38101b6 0x2c0a5aec28f004e 0xb3a5afc35d06c2) (w 0x16d2177c2ef0d16 0x25242288445084a 0x109646287070dee 0x20b4228c2dd1135)))) (q (q (q (w 0x198c276876496c3 0x6ac3b84b63866e 0x2d962ce85b88357 0x131a49ac9350a99) (w 0x18d25b3c4c11512 0x156c2b0856303da 0x1a1e343828096d3 0x13fa5b5c42f08cd)) (q (w 0xe825b6c3d7093e 0x2dc61368b6f85f6 0x131a4b1c963075d 0x35c0e648019002) (w 0x140424c8b3896e7 0xbfc1714b398a0a 0xfba5bac5df0bae 0x13242628b778802))) (q (q (w 0x177a5bdc47f16f3 0xbfc2ef4b7d88fa 0x27825bfc47d0bae 0xb8c2ef4b8184b6) (w 0x2db25c1c47d16fe 0x8241944b6d9496 0xe1c1bf8828970b 0x72c0e48292970f)) (q (w 0x258e19b89629713 0x156c2b0822b041d 0x2e2e0d88762841f 0xa025b1cb631029) (w 0xf242ca4b8d83ea 0xf8c1eb43c98b36 0x2e463398636971f 0x9f2394c2a10e51))))))))) (q (q (q (q (q (q (q (q (w 0x100c26348d391a6 0x25741894b938816 0xa45bb4b958d36 0x16aa5bbc4c9098a) (w 0xa42b04b9784e6 0xf8c5b64b99804e 0x131a5b6c4c9098a 0x132c2634b9b87c6)) (q (w 0x2e7e0168560973b 0x196424384990a01 0x121e24c84869743 0x176a5d1c1f5112d) (w 0x15dc2ae4ba581b2 0x2ea62f0895e974f 0x10ce2cb84330b35 0x2eae04280930e61))) (q (q (w 0x2eac3d180810e7d 0x2ebe1ef8448975b 0x20525d8c4590b75 0x266c2934ba39746) (w 0x41449f499b88aa 0x2ed608284b29767 0x1cea5dbc0750175 0x2ee6421879f034a)) (q (w 0x625ddc0930f49 0x144429148ff91fe 0x2efe2d38596977b 0x64c05d89291771) (w 0x2f0e0828a549783 0x1caa5e2c455088d 0xde4219859b09f6 0x165c5cb83808e57)))) (q (q (q (w 0x268435f4b978866 0x20f4049879e9343 0x175c3958b96978f 0x242c45f472b8bb2) (w 0x166c2cb84130b3a 0xadc426490b88aa 0x2436c4bc98e96 0x225e5c8a9001a)) (q (w 0x2f2a5e6c2b10556 0x1f7a5e7c2b10556 0x1f025e8c2b10556 0x2f4e418800d0012) (w 0x240e581c90515 0x1eb40064bd5801a 0x2f663d6800897af 0x2f5e5ec8bd70d71))) (q (q (w 0xa3c145805d159d 0x2f4e0078bd2959f 0x2f525eccb5b159d 0x2f641c04bd5801e) (w 0x2f545edc24117b3 0x13143d24bdd8f5a 0x2f5a5efc4cb09a6 0x1f125ebc7ad001e)) (q (w 0x9bc2cb4be1801e 0x240068be097c7 0x4341954be1908e 0x26cc47d4be5840e) (w 0x14743014be78bb2 0xbe418d83688a3b 0x2bbc1f64be9844e 0x2fb6297856097d7))))) (q (q (q (q (w 0x2fbe42483df107d 0xdf25f8c52f0ab9 0x89c1454bf38602 0x12642424bf5845a) (w 0x2fe601c813697ef 0x2fee1208a030701 0x21ba5f9c2f917e5 0x1d3a5fec45708be)) (q (w 0x1d8a5ffc79309c6 0x1622600c89109c6 0x117c4774c039726 0x12045bc4c05835e) (w 0x3026103832a980f 0x203a605c5110f09 0x10ec03e4c0d87be 0x282a607c0b10172))) (q (q (w 0x93c5f94c1180c2 0x2d2e1278b4a9827 0x30561e7853d1579 0x213255fc4d5157d) (w 0x302c4424c178bb6 0x306e1278b5a9833 0x30762628aab022d 0x2f5c60fc1fd1651)) (q (w 0x3086120824d0396 0xa2c04c80970391 0xa22610cc21051e 0xa2615981fd0132) (w 0x1ea25cacb950751 0xac1484c238366 0x9ac5eb4c25804a 0x30a62d38598984f)))) (q (q (q (w 0x9bc0ef81e517b9 0x9145df4c2b84e6 0x106c0a78500985b 0x165c0338594985f) (w 0x11a41e5846a9863 0x11ae031837e88d3 0x30ce17f830914b6 0x4da61ac4550a49)) (q (w 0x111261bc1bb007a 0x55a61cc4b112f2 0x191c36b4c3b80ca 0x30fe23183d6987b) (w 0x1cc2620c15109fd 0x10044734c239846 0x2c1e44c438816 0x311610181ff05c6))) (q (q (w 0x177c2f48aa117ae 0x1572623c52f0bae 0x31142ae4c498afe 0x9ac5508bd70af6) (w 0x14bc573859b1582 0x312e11a8328988b 0x10741e887751585 0x105c51a83d68eeb)) (q (w 0x1dd429787ad189b 0x1e74495837907ce 0x1dd6033852f0f5a 0x313e1f680070909) (w 0x31461f484810d71 0x314e1eb8417189d 0xf9c36184830d71 0x26cc6288c530796)))))) (q (q (q (q (q (w 0x164403387750bbe 0x1ae23bac52f0f5a 0x201e40384830836 0x242a62ac94b0501) (w 0x315e3d4879f0542 0xf8c1f388071585 0x1dd421987ad079a 0x2db41f64c598a5e)) (q (w 0x2db600380db01ae 0x2af40ef8bbf0b15 0x2db435c83e90e42 0x106c23c85d70bd6) (w 0x31641eb89b30b2e 0x14bc3d687750866 0x17ac62247758f4e 0xf444d984750bae))) (q (q (w 0x2f9c1934b6d8a5e 0x7842c58b1505a6 0x80c625855c988b 0x17cc5eb85d905c6) (w 0x169456184bf188a 0x94c1f68b6d07ae 0x1eb4002800b04a2 0x1dd42cd8ae704d6)) (q (w 0x2db45614c458a5e 0x14bc3d683e918a2 0x313c5614b6d8eea 0xa4412a4c4b8a5e) (w 0x2b0439085c105ae 0x2e642cd8ae704d6 0x312c29789b307a2 0x2db455e83ed0aae)))) (q (q (q (w 0x1dd429787ad188a 0x175c2f587208aaf 0x1aaa2e0c3d108f2 0x12c435b84cf09ae) (w 0x1c1c4cc896f15ea 0x2d439884590b6a 0x162c561823108da 0x2bc422084390f62)) (q (w 0x8c2e083d7083e 0x2af41f685631732 0x1eac3d087ad0f4a 0x16743da87a307b2) (w 0x1dd42cd8ae704d6 0x2db226bc5570a5e 0x155c26b8a0b00c6 0x135e29787750b36))) (q (q (w 0x9f45d682950169 0x115c3d445578506 0x2d43988bab0892 0x166c129879c8b83) (w 0x2b0a390c52f0eea 0xc9c3cd47758906 0x4ec3a884d9134a 0x11b406f8a8901a6)) (q (w 0xd42f08ac311f6 0x1e9439086b90eea 0xf8c1f3840515de 0x1ed426b83cd0802) (w 0x2b0226bc52f0f5a 0xf2c1f388070c56 0x309a390c4d70bce 0x2af42198ae70afe))))) (q (q (q (q (w 0x314439083d718a6 0x17a42f3852f0f5a 0xbc623472189ae 0x9ac5eb857f0aba) (w 0x1dd626b852f15ce 0x10cc3ba84170f4d 0x17a42f387ad07ae 0x16aa3bac52f09ae)) (q (w 0x24ac3ce49a58c56 0x1c842ef877507ce 0x2d5c3ce47218a5e 0x184c19447758a5e) (w 0x175c2ec80df05c6 0x1caa309c52f157a 0x1dd45eb86130492 0xb455e857f0aee))) (q (q (w 0x37c35c83e7005e 0x1c842eb85d918a2 0x315a309c4d70a5e 0xf6414787990c5a) (w 0x165c13789fb0f46 0x184c1258bbf0f62 0x2e5a390c52f09ae 0x2a843ce472b8c56)) (q (w 0x18ac61885ab0866 0x184c002852f0e42 0x252c2ab472189ae 0x1e6411282290b82) (w 0x94402c8bd71392 0x7b43d1823b04d6 0xf5c1f188068aaf 0x143d6859b0866)))) (q (q (q (w 0x1c844d985df0c26 0xf642ab45c18a5e 0x15740338ae713f6 0x17041258bd70afe) (w 0x1c842ec85e90c26 0x135c315852f09ae 0x16942bc83d689af 0x162c1e58ac08aaf)) (q (w 0x26cc2f485c18aae 0x83c5eb82d30bb2 0x19c128824b15ce 0x158411587ad000a) (w 0x92e26b88e70a5e 0x95406f820b0d71 0x17a45ab85d70bb2 0x1ae410582548c27))) (q (q (w 0x175c2ec80df05ae 0x1c842f585c08e43 0x9ac2c88bd70c26 0x14bc2b0822b0f5a) (w 0x164612584d711ce 0x9541bf84fb0f4d 0x2b0c184859115ce 0x1c8417f87ad0bd6)) (q (w 0x158412581e50c26 0x170648f852f09ae 0x1c3078327041d 0x126c2e984850be6) (w 0x8ac2e08bd7048a 0x135c2b08a8911ce 0x1ae2307c24b0a5e 0x1c8606f86138e66))))))) (q (q (q (q (q (q (w 0xf5c20b8b670c1d 0x26cc2f9857d0c1a 0x92c3d687210bb2 0x2f5c124859115ce) (w 0x14bc2b0822b0b82 0x83a2c8c4d711ce 0x1584309800705be 0x18342c885de8c1b)) (q (w 0x17045eb82450492 0x14bc2b0822b0496 0xb8a125c4d711ce 0x16460f282091856) (w 0x1cc45d682a3139d 0x158c30689fb016a 0x135c2b081ed11ce 0x14bc12585970b3a))) (q (q (w 0xcf45c845c18f32 0xc4c025823f0666 0x191c34b827d0502 0x1cc415185b70e22) (w 0x1e6c1078b99016a 0x16443cc85c105ba 0x103c2f985d9059a 0x1ed42c583cd0812)) (q (w 0x7b42b187ab0f2a 0x135c47385610456 0x95c0f287b10b3a 0x10cc2d5827504de) (w 0x1646297824b0b2e 0x179c2eb84790f4d 0x135c473857d07ae 0x1eb4297824b0866)))) (q (q (q (w 0x135c47385bf0b22 0x1646297824b0b2e 0x155c5eb82d91365 0x158411587ad177e) (w 0x92c2cb84d711ce 0x29a216cc5910a5e 0xf5a2abc3cd0bce 0x175c2ab8ac30afa)) (q (w 0x135c47387ad01be 0x1644297824b0866 0x15f4542455785b2 0x155c2ec89b307ae) (w 0x92c2cb843305b2 0x1eb429784d711ce 0xb66204858a8497 0x135e26984d90ec9))) (q (q (w 0x135c3b784d51139 0x21dc27187608aaf 0x17062ab88830b23 0x18363af84d510c5) (w 0x183e3da84e30f51 0x184e260840314d9 0x183a390c05f0515 0x183e3cf87510c5a)) (q (w 0x1cce1ce839b17ad 0x1e94085847f17bd 0x43c09e477589a6 0x94449c4799806e) (w 0x1c863908290900f 0xa42125c24b0f65 0x2cd248fc2310456 0x9345b94939832a))))) (q (q (q (q (w 0x30624e7c37f0702 0x16e2542c50709fe 0x1b6c38385210c3e 0x187c2904aa19332) (w 0x8fc33e86ba966b 0x191c13f8053082a 0x167c2d08b350dce 0x75411f4b358b72)) (q (w 0x1adc35d86ab0cfa 0x1484029850d082a 0x191c4a1827f163a 0xf6c59a87110e1e) (w 0x2a8422384490782 0x101402141d588aa 0x1c3e4948c228d57 0x203a494c24f14b5))) (q (q (w 0x2d4c40e4aa18126 0xaf41608b02963b 0x2cd60d288149607 0x1e6a5a9c0e5027d) (w 0xd7c5a94b35966a 0x16c5244b6d9642 0x292629e8ab680b7 0x2ee255bc35316bd)) (q (w 0x135c2c84b5f8e1e 0x164600787de89af 0x30223efc2451851 0xe8c5b14b91822a) (w 0x2b0e4db8ac296c7 0xbca593c4d5164d 0x7a45b642f3835a 0x255629b895496db)))) (q (q (q (w 0x2723f1c5350fc5 0x2be204dc09b000a 0x214224409d8362 0x2f4a57cc3df08ae) (w 0x17cc2ec4bab9062 0x9456c4bb99366 0x14003815695b3 0x239c2978ab497a7)) (q (w 0x1cbc22b8780956b 0xd441a58bd497bf 0x308e1ef854e9813 0xc9a613c42f0839) (w 0xf7c61c4c2985f6 0x311601283289857 0xcaa623c3df0f45 0x2bbc2c54c4b85be))) (q (q (w 0x9141454c4f8aba 0x314e2ea853098a3 0x165c2ca806704a9 0x2b4e569857298af) (w 0x31663a2845910cd 0x316e2cb84330b55 0x317645885651171 0x345c4c00f1711)) (q (w 0x317e15582b1179a 0x24006800f0e09 0x2fac2b04c61915a 0x2d964e08b6497d7) (w 0x562631c24f17b1 0xf7c4134c6581aa 0x31a606a837e98cf 0x2f9a635c111064d)))))) (q (q (q (q (q (w 0x230427f4c6d85ba 0x1341128b0c98df 0x302629d8c0898e3 0x24006800f039d) (w 0xb442c84c738a76 0x31de00781c898eb 0x126c2f84c79801a 0x1d2c22c88708937)) (q (w 0x31f6041880e98f7 0x2d6c1c0806502b1 0x32062b2860098ff 0x175a641c59d1321) (w 0x11f45554c8588fa 0x32260a88500990f 0x322e1ef86d5096d 0xa3a646c41b0cb1))) (q (q (w 0xe6463a4c8f8576 0xa4a648c3850702 0xb741be4c938132 0x325e06a8384992b) (w 0xb74586802b064d 0x80463a83269933 0x10045084c9b8056 0x13d2508c4c50992)) (q (w 0xf7c25b4c9d8802 0x31160138c44993f 0x17c616e82d10be1 0xdf41c2805d1405) (w 0x328e16d837c9943 0x2442652c39318b5 0x2f8c62d4ca793f6 0x32a6151873097c7)))) (q (q (q (w 0xc9a655c4130a09 0x8241924cad8226 0xca41018c74995f 0x80c5f54cb1864e) (w 0x32d61588b589967 0x32265bc153159d 0x323435c40c987be 0x1dd43d2879908fa)) (q (w 0x1e9c265860f09a6 0x1ecc3d184550d1e 0xec431683b50f6a 0xe445eb83a30f5e) (w 0x1dc43d485110726 0x92c31787b1072a 0x1dd61278cb48c1f 0xcfc26c80f90c69))) (q (q (w 0x2fcc5fa8c728c6b 0xd3c1ac8c728f33 0x11be2378a669973 0x32ee03180671415) (w 0x1d4a65ec95b0751 0x243b3800d001e 0x9045ad4cbf8ece 0x3c00481ca9983)) (q (w 0x33166398bb89987 0x1f32663c35506a2 0x21ac007800d0012 0x21b40fa880e9993) (w 0x3336467854c9997 0xf5a568cad10ae9 0x3cc3b04ccf88c2 0x7d450b4cd1820a))))) (q (q (q (q (w 0x3c00487d8942f 0x15c03d4cd3801a 0x20a203dc1870306 0x33563ac879d01ea) (w 0x33443ab80f51021 0x7d4079876899af 0x6740d0874499b3 0x334e44a8cd2833b)) (q (w 0x1b2a66dc94d0d7d 0x2284006800f0012 0x2f2e0078bca9143 0x111a66ec1f51375) (w 0x13fa4a5c27f1296 0x337e23e8a4b1422 0x100e201840b12ad 0x33861ff840712ad))) (q (q (w 0x26a44ab85530c25 0x282c20183d70cca 0x184e23e84ff1496 0x338e61a809311ed) (w 0xf7c672c0930895 0x33a6082831699cf 0x219a675cb730989 0x6643d44ced87be)) (q (w 0x166c629838499df 0x314e32c815504a6 0x33c6442882d0a86 0xa4c5fd822519a5) (w 0xe141c082fb051e 0x33c420d888499e7 0x231e46383a899e3 0xa840fa88d30751)))) (q (q (q (w 0x15342f08a2099eb 0x25345068601125a 0xb344964a2191ba 0x33e623e887699ef) (w 0x120c1c28593149d 0x299a67dc1530dfa 0x236267ecc6d0c16 0x226442182a1033e)) (q (w 0x210a67fc62b0c5a 0x2a5c0cf88990c5e 0x33fc44e85c1134e 0x1fec433809307be) (w 0x21dc3d487651222 0x45408680250056 0x33f4294832d01da 0x2d8467d87d91932))) (q (q (w 0x20b444d8cf1110a 0xd2c5988cc6952f 0x17045214cff8762 0x11b423e819910ee) (w 0x1d942ed87870f52 0xd34182814102a2 0xf7c50e4a4393ba 0x1ea443b81990126)) (q (w 0xe640a08a310f0e 0xdf41c28413082e 0x334c2d382490b32 0x22543188a4306e2) (w 0x219c10387fb0402 0x210c54b832b005e 0x33ec3ec8c9919fe 0x226c5b08cf1110a)))))))) (q (q (q (q (q (q (q (w 0x13ec4e34a43905a 0x176c124837d070a 0x33f4521860b1972 0x2d8467d87d91932) (w 0x226c4428cf1105a 0x13ec30585da9487 0xe141d889c713aa 0x1b4254bc24906fa)) (q (w 0x66452b8b619192 0x5040a887870f52 0x1fec1c38cf49973 0xe144ac837f0476) (w 0x210c64388771972 0x18ac31686151132 0x205444d8885105a 0x32f267ac32d1486))) (q (q (w 0x219c3a2829f010a 0x8d458785cd08c6 0x7d44218631045a 0xec466983a10a02) (w 0x164c2c787fb070e 0xe144ac837f13ba 0x2a5c1968815112a 0x2f9c41688851486)) (q (w 0x128447d4a979136 0x32f623e8c870bb6 0x7d467486f50a99 0xdf42b2824f0ff6) (w 0x210c31783b11132 0x1ea465e88771972 0x22745f38529152e 0x226c442882d19ea)))) (q (q (q (w 0x1bd61968a43102a 0x15943fd8ced142d 0x18bc1db8899196e 0x32e43d48843020a) (w 0x2054442882d06f2 0x18d250bc32d1486 0xd843fd876503ea 0x2264669824f0aca)) (q (w 0x18bc1d88a3d0702 0x2a5e5218815105a 0x1ea465ec09310cd 0x1a4c341828319db) (w 0x93c3fd81f50626 0x290c40a882d0476 0x33d637a82cd065a 0x339c2a884131529))) (q (q (w 0x24043d4886707be 0x7d41898693128e 0xda467a8bf50ff6 0x290c40a8a17152e) (w 0x1bd416b82cd065a 0x285e44e889b105a 0x43c09983d90061 0x18bc294836b0aa2)) (q (w 0x15942f088990bae 0x240438a86050c06 0x23fc0fa869312ba 0x283c26589110ff6) (w 0x21dc23e8c8715b2 0x2214416889d142e 0xcb452188151136 0x9f21b5c6f5059a))))) (q (q (q (q (w 0x1a0c1c088ff8476 0xc4c5ca8693070e 0xa2a50bc1f50542 0x2e5c013879904da) (w 0x1fec1278cf30702 0x321c43b8cb9142e 0x18b430a88991086 0x1bd4166836b0c56)) (q (w 0x226c442882d065a 0x2eca1b5ca43102a 0xa2c3d4870f052a 0x1fc0138099070e) (w 0xeb237accf30702 0xa541c7819916c2 0x54456787870f52 0x1bd600386f50282))) (q (q (w 0x11f456c8a0f1221 0x93c37a88770e1f 0x196c65e818c8deb 0xe3c0cc83ab0d36) (w 0x5040a887870f52 0x163414a85cc8f33 0x18c4049819f11b2 0x219c3b287a91586)) (q (w 0x43c460849f1632 0x184c27f8a4b01da 0x2d8c3cc8a0b19be 0x1fec44a847d190e) (w 0x1e6640a88430dea 0xa0432583a7062d 0x1b14323890f0d2e 0x7d4082809319ce)))) (q (q (q (w 0x141420988670f52 0x205442186f50ff6 0x226c521879910ee 0xeb250bc82d110a) (w 0x226434d8a958542 0x4140c5862b0cb6 0x1ea4331838f0332 0x5040a88cb90f0e)) (q (w 0x219a54bc843102a 0x197c5d9c969193e 0x41450b846d031e 0x1e6443b8a97197a) (w 0x205442186f50ff6 0x2214416889b1486 0x219c64586949973 0x11b40fa83a719d2))) (q (q (w 0x1bd43fd8a97142e 0x21dc40a81051086 0x221444d8a430f32 0x1a021d3ccb9105a) (w 0x32f41d382811766 0x11b40fa87a9020a 0x1e6443b8a97142e 0x205442186f50ff6)) (q (w 0x20b44428a431136 0x2b0c3938cf8874f 0x186451a86ed0bfe 0x16dc294852b0852) (w 0x2834383854d0b76 0xa0434088eb11ba 0x22144498857197a 0x18bc44c85651136)))))) (q (q (q (q (q (w 0x1ea41d3862d113a 0x1bd6521881503ea 0x1c9c1bc8b7d10ed 0x186437685970bfe) (w 0x14a429584290b3a 0x1c1c2a685bb0b6e 0x1a0447588dd141a 0x2214416889310ae)) (q (w 0x18bc44c85651136 0xa02214c62d113a 0xe9c37a8429197a 0x290c40a81f50f52) (w 0x1bd620b85988853 0x161203ec07d0882 0x2ec01382390812 0xe4c669807d0162))) (q (q (w 0xcc1de839106ee 0x24e203ec1510376 0x1d94079833f12ce 0x5040a8878700fa) (w 0x14a45cb407d913a 0x2404141854d0476 0x3ec29947278d06 0x14ce30083170626)) (q (w 0x41443b80ed1421 0x17540c884ff1496 0x8fc1c28b97009e 0x1be432382830476) (w 0x1bbc339852b0a9a 0x14cc199863f0c6e 0x1c9c38d86610d26 0x22ec14e807d197a)))) (q (q (q (w 0x7d421482950532 0x1f5c449889504f2 0x2214678882d0a86 0xdac52188151136) (w 0x227431788990aca 0x1f63d483a70c5a 0x25641be83b3159d 0x2f445ae436b849e)) (q (w 0x1fec127836b05ae 0x225400383a700fa 0x177a03ec89b105a 0x1bf424187b70b26) (w 0x1f64495836b82a6 0x33c4442889b00fa 0x67c1d5407d905a 0x17145f143a7866e))) (q (q (w 0x326c19444298b2e 0xb7c5d283268a67 0x1c9e5b98ba48ce7 0x26ea3ccc4410b55) (w 0x12842f647d78126 0xa7c04088d88bdb 0x281c45e884a9127 0xdf418d828a9177)) (q (w 0x281e16e85da917b 0x1ca619b89fd0e51 0x37c4fec0d70989 0x2f9c5518bb8942f) (w 0x2a5e16e88289487 0x2a6e20985291535 0x16e4551c45510c5 0x2d7613e88eb0e0e))))) (q (q (q (q (w 0x1764305832503da 0xa8443b8529152e 0x18b441f862b10fe 0x8ec2cd4a979536) (w 0x2d725d2c4130a52 0x2e9454b881103ea 0x21fc15088771536 0x2a5e316883f0c56)) (q (w 0x218a5aecaa310fd 0x2d742dd8545117e 0x1a1447589490e0e 0x21fc41f82a104fa) (w 0x7d4315862d10ee 0x115443b4bb39022 0x23ac38385bb10c6 0x159440881f504fa))) (q (q (w 0xb344824c8b9106 0xba41998bb90bca 0x322c14e82990c7e 0x7d43e788790aca) (w 0x24b2482c8831022 0x322e166871f0d2e 0xba42f28bb90c02 0x14a429586ef0c7e)) (q (w 0x220c3e788791102 0x1c0a65cc62f107e 0x1bbc31f838b12a2 0x2b1c22249518a56) (w 0x2a6c2e68863089a 0x1e940d389510b3a 0x20fc43b87cf10f2 0x143404a49518c5e)))) (q (q (q (w 0x17dc4a884db0ad6 0x21dc441887910a6 0x180a2a2c5450ac6 0xba42f28bb91916) (w 0x220429586ef0c7e 0x25fc0fa8cb90a8a 0x14a43e788791022 0x1516317883f1106)) (q (w 0x220441482dd1485 0x17de0d387a48ad7 0xa6c14b856b0a89 0x20fc2a1852904f2) (w 0x17e22a2c2950c5e 0x17e644088291252 0x20a205fc5e5017d 0x25024a8c38718c6))) (q (q (w 0xa2c147841b004e 0x2ee412782e10b36 0x17e444088751052 0x1514521c7f70bf3) (w 0x151643f8529052a 0x2b7254dc5090d5d 0x93c4144ac78692 0x14a42fcc5f90852)) (q (w 0x2574063831695bb 0xea45ca869b059e 0x1a5c67b8b869917 0x18043c1871f02a2) (w 0x1a34645861d071e 0x21d441488110dde 0x15b41a3856b0a56 0x150c29481d103e2))))))) (q (q (q (q (q (q (w 0x21fc317883f1106 0x74656e87f70a8a 0x322c16682e91771 0xe2c519456d972a) (w 0x7d4346856d1467 0x14ac408897f0dde 0x1f3c43c856b1102 0x18bc41f85430a52)) (q (w 0x2b743fb854510fe 0xe8c31841d183a2 0x93c2148bd88a8b 0xeba56ec3871052) (w 0x116c5624b958bee 0x136c26f8094958b 0x26645e240958c0a 0x16d411f87070096))) (q (q (w 0x316c2ce825710c6 0x241411d8ba50b2e 0x19f42fc87f70ad6 0x220429586ef16ba) (w 0x16b42a1852910ee 0x74644181d10aca 0x316c214827317b1 0x2202482c24f0b2e)) (q (w 0x2cca65cc5e114ce 0x12c11f4cf185c2 0xa042d0827d19e7 0x2d742dd85b90a8e) (w 0x1fdc29586ef0cfa 0x23ac4e08829120a 0x21dc294869b0d42 0x151e0e8862b10fe)))) (q (q (q (w 0x2a2462d806718a5 0x134586891503be 0x95c62d4067949e 0xcbc19a823b0c7e) (w 0x21d403388111766 0x220454b852b0dde 0xcb42a187cf10f2 0x20a448287f7172a)) (q (w 0x21dc316883f0a8e 0x19e29481d10c56 0x1fdc2a3c9051051 0x20fc43f80670542) (w 0x744294862b0c5a 0x143428486b080cf 0x95c11d8c5a83a3 0x2ece20d859a952f))) (q (q (w 0x33ce13e8cf30501 0x2c345dc8c331511 0x299c16e8a4f122a 0x137c5404c3398da) (w 0x2a6e2868a9a9503 0x17e267ac59d1861 0x20a429489050c56 0x2c5410b857299ef)) (q (w 0x16dc2dc856308ba 0x15ce2f0861914ce 0x9240f68c490cd9 0x16742d0859719e6) (w 0x1bbc33e887d0a52 0x18ac43f806703d6 0x16e422e8a9a99f3 0x21fc2b98cf90c52))))) (q (q (q (q (w 0x214c2fa862b16ae 0x1bb443e852910f2 0x19c0f5866b0df6 0x1a74392869b11d6) (w 0x22043fb86a11382 0xf5c0f68aee8ae7 0x20444bf84791916 0x17842f28cb90bae)) (q (w 0x19c43e852910f6 0x322e44188810746 0x15b426f81ef0ae1 0x20444bf86030c02) (w 0x16b45788c8b1866 0x21d42b988830c62 0x14a467b87f71102 0x1bec377868d0746))) (q (q (w 0x21dc03381eb0cd6 0x15b634f88dd1052 0x7bc0a88b3b1021 0x18fc679888110ea) (w 0xe3c1c687f70f06 0x15b41c38add0716 0x1f3c43c869b11d6 0x7ac377867d0a52)) (q (w 0xca22b6c82900ce 0x25042b9c20d021a 0xd144088761137e 0x1e0c31f87ff066a) (w 0xe1c1c5838f071a 0x21e45ca832d075a 0x20a42b685f70f9e 0x7ac377887d10ee)))) (q (q (q (w 0xa843fb456d80ce 0x290a3b0c87f120a 0x137c2b84a438a52 0x2fc1a1895f0c02) (w 0x290c14d829715fa 0x19ac37d87cf10f2 0x237414a806703d6 0x18ac44185ad0d3e)) (q (w 0x15b43b088770bee 0x1fda37dc8290a52 0x1bec4a8838b15fa 0x7ac33587cf10f2) (w 0x1bee2b6829500ce 0xa2c1d5820912fd 0x2bf43fb824f12a2 0x21dc44185f70e06))) (q (q (w 0x1bec41487610c56 0x21f429487cf10f2 0x19c0f5866b0746 0x2d122b6c56d052a) (w 0xb541bf46fb8af6 0x25422d85bc8ec3 0x157448f8c4e8b7b 0x16f42cf80949487)) (q (w 0xcf4199863e8b3f 0x2dcc67a85b68667 0xca4192802d0ac6 0x218a19ec5610aba) (w 0x8ec13f85bd9776 0x21f462781df18b6 0x24143fb862d00ce 0x15b441f862f0a52)))))) (q (q (q (w 0x74c06382ce95bb 0x7b46798313062e 0x2204619881115ba 0x19f431688eb12ba) (w 0x19c0f586ef0d1a 0x14a441489050fee 0x74e2b6883f0c5e 0x2202346cc331101)) (q (w 0x253418982cd1772 0x316c11d827d0d02 0x204458a81e103be 0x158c2ae81ed0d1a) (w 0x74c38387150b3e 0x21e442989050fee 0x21dc033887d0a52 0x18b4441862f10fe))) (w 0x74e414856d107e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,2292152473388800991629416713437218),(12,1425454),(26,9003105606939157643476),(31,954875282531164297),(38,73450729886136926427529384),(45,111611974123661),(51,117654657196118),(61,544755279439118145865691332752),(62,843872),(74,7626485623898296246135487048728632),(77,11678122127),(78,4464548965583463874585),(81,13097638680886774136866),(95,36574323031870172085682210),(100,56831271399655020895491023859905740834),(103,8117414157133615882380),(173,119859250954395),(174,125903880405126),(179,212523165492200682788326650029407069528578917757329434),(180,819708462857895969),(206,79167052046361),(213,702614870398582801),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,15052993577442286829634),(233,963824751854682160),(234,279803768576640410459081924622),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,23757373539),(251,1121502422369616022),(252,10847144912192706764806),(263,8523413684433464967302),(264,1035923583082487942),(265,1035927981128999046),(266,1035927981531652230),(287,163830185680906),(293,1892382),(298,837765199746654346),(304,3579064702804747878429),(324,788223404620783751),(359,168228769128466),(364,1117024664621293736),(369,837769598330101906),(370,1089971177462849682),(371,1089973376620322962),(375,222109200965650),(377,436897546729029661),(387,121508719665298),(409,123617129618052973334986786),(414,911193692718879711425203150896),(437,1094495118525087891),(439,1116994424628682904),(467,11806208974138932191257),(483,53199119357155448965939336),(484,1017924578943811722),(494,29319698112943135964528654),(496,12027736550504451858438),(513,1094502817254269129),(522,181424519471114),(530,13245271208861257801798),(532,15168053418),(533,9150404751430072582169),(537,15168282794),(552,102816619585632),(564,16107839632),(565,846779546229629067),(567,73450582312183786861117594),(568,185823102918674),(579,1089992620221554834),(583,2941281),(584,8412701696994047139994),(585,532377691032703401500782886926),(589,134706416476340),(597,73752592536779443454320793),(604,1121529911972421813),(619,117657945710681),(633,136354006221005),(641,990912328639144075),(654,36574286124867380446691360),(661,2900067),(662,136355885326525),(664,16242229475),(665,68915671629080378624622727),(674,16644964417),(675,1080988169745588310),(683,136349643120727),(693,74961887336312091037778006),(694,117654388654145),(696,13282160193960348811304),(697,1040432681274515591),(698,13282196226605859799080),(706,1117024664621465800),(707,1080992019110232232),(708,1117020816129196200),(709,1117024664621220008),(712,1026919683100868776),(721,284360812414210646902266758683153166942323152435609634),(725,131957301805228),(734,117653515919375),(736,136353804386393),(753,120960977617101),(758,136355885498585),(759,136355885498548),(760,1103498469489172659),(761,136355885252788),(763,963823652343128097),(764,1117016966764552278),(774,963853889651286094),(775,106115557187614),(777,8966167083895043580058),(793,14351864145614343323654),(794,4464580488031405129753),(795,14315123789751604543522),(796,30225064181457168097361938),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,64680778336666088972140558),(801,3023169),(802,3514655),(803,3547439),(804,750248187656341085507639566350),(805,10551929453568162258958),(806,3514641),(807,3449113),(808,3547417),(810,3350811),(811,3416349),(812,986403780672577675),(813,3383583),(817,1116998272918749241),(818,1026942225639629000),(819,2271889873848535090615370251567138),(820,14647165183078376472610),(821,3187043),(822,963869287847886934),(823,3186983),(824,133606032556210),(825,1099011912090706067),(826,13208413754460270772294),(827,3252579),(830,3350827),(831,10551974489564368805902),(833,3481903),(835,34155991687194967395319822),(836,1094495118525128843),(838,9150602991736018362454),(839,36574175471427285001371728),(840,1400655222267117600),(843,3547447),(844,80273610948675),(850,3547457),(851,3252551),(852,29319845722928921511723030),(853,896308694488260742),(854,3318091),(855,14942313105852063088706),(856,15052993570294320398402),(857,2908499),(858,6774572421017909044438524787998786),(860,80273610948638),(862,869297544366366874),(864,11437373169657520209951),(865,129757540466892),(867,12507342888122402275394),(868,1094493471136735379),(869,1035908187906162790),(871,10551893412126692425745),(872,10551929453568162258970),(874,3514711),(876,133050705985670),(878,1121529913046376658),(881,1094495120403939467),(882,9039940542243771400392),(884,1080944184179867760),(885,702641815480746012),(888,100949475365906288218857546),(889,2941263),(890,129757070598314),(893,1085494518957334697),(894,1094495119531794579),(897,1441218405574549536),(898,1116972981198831736),(901,864757652734271518),(902,851278747542053002),(903,8966104026351287001223),(905,3579064710499651502097),(907,1094493471136465043),(908,3579060201952221806617),(912,96768768655499),(913,1544791853705740358),(914,3416445),(915,9003105565702706249862),(916,279794095952431733781381193750),(917,1121520564579942554),(921,869298643206905886),(922,1094504467327066330),(937,684627416971264024),(938,851282596369686674),(944,846779546430816403),(954,1040437629345456297),(971,837771247530205330),(972,131957301543053),(987,1094477525197996179),(988,116560246309013),(990,819735405792378934),(992,102264380407942),(994,864771402066083904),(996,1035923583082487945),(998,80273610948686),(1000,16309330098),(1002,119856566452358),(1003,23878056036510077672480790),(1004,80273610948704),(1005,7822338331537795268742),(1007,132504708571309),(1009,2454431560583041301546289728946210),(1011,1035943925054292115),(1013,34156139261156903793066016),(1015,1026942225236975816),(1016,12987052816778589241376),(1018,16926990841650492131713038),(1022,1094495670428213395),(1023,103366643654795),(1024,73148055835491134084399250),(1025,74962256293719262833090758),(1027,129754184671371),(1097,19647110815760756311769105),(1104,1035926881885814886),(1117,8855301942176215605295),(1118,56826413437437686773571754),(1119,12322934001327489499206),(1120,125359158403281),(1121,11142049619144025038865),(1122,3383655),(1123,257522661627068779292225044518),(1124,2629919),(1125,1445673074652561430),(1126,2548015),(1127,2941231),(1128,1117019159009239136),(1129,1445681871819456550),(1130,1117024659184681049),(1131,2941215),(1132,19647110820264355939139598),(1133,837771247731761298),(1134,3449209),(1135,299615645461891771489036132384),(1136,1445722008624889912),(1137,1697919189174255696),(1138,1117012018828288152),(1139,133606233923782),(1140,1026940026482163865),(1141,3383599),(1142,1544788004676763680),(1143,299615645461932312132019552281),(1144,36574286124865180886564896),(1145,13872496542763753201752),(1146,2892063),(1147,1589788262728384526),(1148,990912328638849171),(1149,136355885252793),(1150,36573843430029008950460454),(1151,1360181098931675174),(1152,3481959),(1153,3088695),(1154,131956563468463),(1155,74962256293719262832951494),(1156,1026940026280878283),(1157,68310581210171699127435312),(1158,1094475876802961555),(1159,3547423),(1160,102816082608270),(1161,11142297321521979711530),(1162,1094477526137757846),(1163,34156139261147557071765518),(1164,103366643761179),(1165,11806425149669892284448),(1166,2482463),(1167,128104850071694),(1168,11475992606),(1169,101167352135703),(1170,1040450275608043655),(1171,1040440377856114857),(1172,134702725243055),(1173,1094477525801844870),(1174,11437526296992653131814),(1175,1094498968695120022),(1176,11326598117525976858630),(1177,118211527385238),(1178,1661885444017373222),(1179,129753781756043),(1180,10551785325185745502233),(1181,1364608281359892494),(1182,1044962122311065775),(1183,19647258394216945615552526),(1184,963850593868234838),(1185,3514721),(1186,2892097),(1187,3481935),(1188,3514703),(1189,24181431311148993462222862),(1190,3449143),(1191,1292586425543950368),(1192,963867089025286205),(1193,10537361542),(1194,279807395206457740615961870370),(1195,1094495120471548102),(1196,102816284008602),(1197,1445681871819423758),(1198,3383607),(1199,36574286084320138514333728),(1200,2629943),(1201,19647073926779507122053142),(1202,2810167),(1203,1292563883072208918),(1204,3449175),(1205,2810143),(1206,26599578080260235488083990),(1207,3383639),(1208,118211594469399),(1209,2547999),(1210,1035929630799093894),(1211,1292563332980850710),(1212,2810191),(1213,118211593429015),(1214,792729753295634571),(1215,9150548936445525671993),(1216,1117010367546597430),(1217,2892119),(1218,846779546229497995),(1219,103366643826827),(1220,1589797059895279630),(1221,986407080079573139),(1222,824241204979908742),(1223,102816149790886),(1224,129755929600175),(1225,36574286156395326617550880),(1226,133606502359210),(1227,19647258394225192422604814),(1228,3383631),(1229,34155733468823776722681870),(1230,100616656593031),(1231,133606166642866),(1232,1508763056686546982),(1233,2744607),(1234,136905104130220),(1235,26599578080260235488075790),(1236,133605831188693),(1237,1044962120432017583),(1238,12282388510),(1239,29319661219450040407744537),(1240,13208413754460270542886),(1241,133605831123122),(1242,66196252509633430609363084),(1243,16309330130),(1244,842269899086741643),(1245,14508844000472858901004302),(1246,869297544702107818),(1247,842274297670213779),(1248,3481969),(1249,1040450275608019079),(1250,72846304000435343800713352),(1251,13557538989),(1252,131957301846188),(1253,11806208971939372072977),(1254,120406858686539),(1255,6936818041062713122950),(1256,6494024117452704669832),(1257,8080646800016091431062),(1258,1116998273120780461),(1259,1035947773276839975),(1260,68916704763853643288092822),(1261,65289669010057027776749704),(1262,102816753819802),(1263,1400645325454360590),(1264,2028404384168011861222355525255174),(1265,13872496542762679066649),(1266,977380085656101010),(1267,977373487780929670),(1268,19647258394225192691040270),(1269,121510196510876),(1270,1441255788969918496),(1271,1116976274834137143),(1272,1089975025887764626),(1273,13208332681418425950255),(1274,58336906516558436010918024),(1275,124256223715467),(1276,15167873163),(1277,15167774859),(1278,972895731106341011),(1279,68916704763853643288092819),(1280,990912328639144083),(1281,103915594293390),(1282,62870599741574576577020040),(1283,1099011913835569335),(1284,9150449786876590481433),(1285,1094495120404332698),(1286,3449191),(1287,118211594215559),(1288,8412710711340798935190),(1289,1589832797848731696),(1290,1080988169074720955),(1291,118761685672083),(1292,69519986937908557633470598),(1293,8486326530506415587462),(1294,23879015370781403396653070),(1295,58337054090517623562469515),(1296,8539496118570289373311757392994342),(1297,1094477526070509718),(1298,1094477526070542490),(1299,869297544030929050),(1300,119311374540934),(1301,34155991763778151360233489),(1302,3023201),(1303,1094495120471548054),(1304,8412683683694915035271),(1305,15089887047995372142626),(1306,1094498968963555482),(1307,12986944727638752886809),(1308,118211594494102),(1309,1400655221998616608),(1310,106115422855322),(1311,58337349238422802915295372),(1312,1292581477406097430),(1313,74962256293718159898493070),(1314,1117024664621359281),(1315,1292586425544015904),(1316,1080992019110232231),(1317,120410617782426),(1318,10551929440923711389721),(1319,1094498968359362743),(1320,133056142303399),(1321,134156727935186),(1322,16926990841650492131688462),(1323,1441187618644819997),(1324,29319698144468883111936022),(1325,134702725243050),(1326,1292586425275514912),(1327,29319698112917294823981070),(1328,24181431311140196295327758),(1329,34155069322960886986653713),(1330,68916704768357243251392650),(1331,1099011914909311159),(1332,74962367014717751138255046),(1333,1040449725516931207),(1334,1035946675981140168),(1335,1589814654229102662),(1336,29319698112943136233275424),(1337,1292563883072307222),(1338,29319698112917294823981078),(1339,13577312604388730871887),(1340,8929066404872709161106),(1341,1040455772226904199),(1342,1094477526070411403),(1343,1085494518957285542),(1344,12987052816778052313120),(1345,1035925232752582790),(1346,115459191160925),(1347,1121529911972389045),(1348,116009685147786),(1349,55616491349509745386070151),(1350,74962440756647601322213550),(1351,119861063278730),(1352,1504311682318065738),(1353,127558852821127),(1354,11806425149670160719904),(1355,131956562305067),(1356,136355885252797),(1357,14942313113000029519938),(1358,34156139369264188121284678),(1359,13577312604388260962352),(1360,819684822149750799),(1361,963832449174519889),(1362,8486331036855090659496),(1363,30225064149931420949954570),(1364,94018647244934),(1365,118761685926023),(1366,131956563747018),(1367,1085478572616138894),(1368,869295345343209638),(1369,950360688727310483),(1370,1094502268303753416),(1371,869296444452053046),(1372,1044962122311065769),(1373,1121523315976364201),(1374,1044962122311319752),(1375,29319845718421472788291606),(1376,1094506666350182602),(1377,1117026313418997970),(1378,1657386792259428429),(1379,11806461196059701379097),(1380,29319845686895725909377038),(1381,240188175867049786649616834577),(1382,118761685827607),(1383,792729753094414482),(1384,2434166482744992868098160277864488),(1385,2434149150677748454006948261855266),(1386,120960976576587),(1387,34155991687204313848217632),(1388,118211594018951),(1389,931039717331005828323848421448),(1390,91281795429632446806278192),(1391,1094507216106086601),(1392,846779546028163211),(1393,29319845686869884500394006),(1394,9150679562278284198098),(1395,133606502359242),(1396,133606166577322),(1397,132502896386187),(1398,96768768483467),(1399,127008761258150),(1400,132506319544525),(1401,68915893012521213693763723),(1402,12323911273100780077126),(1403,62871706699349633019265160),(1404,100949106403997718168330257),(1405,1950157048700657686),(1406,117269494144196338226946082),(1407,122105197422654854925770786),(1408,102816485294234),(1409,7121262966551994310710),(1410,120960977158219),(1411,120960977428619),(1412,70124486732194071539032209),(1413,534854176828931903333271257224),(1414,1094477526137757862),(1415,1026942225773822109),(1416,55497297295262840561903855236347904066),(1417,986391685037899933),(1418,8560329705972183711912),(1419,1026941125792456904),(1420,1121521666105204940),(1421,8338851670303486361755),(1422,1080963972637270070),(1423,8966158076695654613196),(1424,1121521666105114777),(1425,133605831155925),(1426,990912328638898323),(1427,3579060207452397232153),(1428,792729752825897095),(1429,842273746773524627),(1430,75263602025646816876478609),(1431,1967611635298214628990811881299983),(1432,1094478076094898349),(1433,1094498968963268755),(1434,100059182276625),(1435,130306826453197),(1436,8412701700842472407194),(1437,1094478076094898330),(1438,103366643802266),(1439,100957481297870273901068358),(1440,133606166700245),(1441,120960977551507),(1443,1094478076094881962),(1444,1017933376177651850),(1445,1017933375103950986),(1446,100059182276633),(1447,1094478076094660755),(1448,7121294492848293650486),(1449,65288783476248604570755208),(1450,601707171482019217629267410998),(1451,1121529913046163637),(1452,1040428282691272873),(1453,103366643761299),(1454,1080981564823355473),(1455,12886081569),(1456,11843201538727830872090),(1457,8006855301971831169081),(1458,1914160141344309296),(1459,972895730300936330),(1460,571996609764109550677930729494),(1461,114912589840528),(1462,75263159357832243644145800),(1463,864795044317855900),(1464,864795044317896860),(1465,98416425255046),(1466,8966135548799832473746),(1467,1035946125889290383),(1468,1035946125889290374),(1469,8486488680432355401862),(1470,1094498968963571890),(1471,1094498968963571893),(1472,16616688737389691836617105506075492358),(1473,73450582456316567458594962),(1474,1040432681274695830),(1475,963868187127627837),(1476,564555066033151200969620537478),(1477,981868288160571425),(1478,11142297321521979711502),(1479,8523422700980582056135),(1480,968374537145409671),(1481,128107534688406),(1482,96721961212530328882053168),(1483,1080988167933608090),(1484,127008760782983),(1485,1040450275608436886),(1486,118210788769881),(1487,1040455769877831815),(1488,599229175598864247485581377675),(1489,1035927976296177703),(1490,6644391979),(1491,1121528813870399654),(1492,74051170959814380025741344),(1493,102266662387880),(1494,9664061455),(1495,12322888959833724805134),(1496,13577312602188029493265),(1497,124259512172683),(1498,12617969311018801094687),(1499,62871706577752443885592712),(1500,1117026313418735794),(1501,963817604559265807),(1502,1585320401054203933),(1503,132506319167658),(1504,62871226962395530910769183),(1505,26296202859679909463449614),(1506,12322934001327489499150),(1507,105557411618831),(1508,1089968428347293712),(1509,1089996466230231208),(1510,8412584591307564245127),(1511,8929093425371431690386),(1512,68915892971992665942253714),(1513,102265051635847),(1514,8412526042313250930856),(1515,98967590600734),(1516,846779546095444138),(1517,846779546095444141),(1518,56826413414915840278855710),(1519,702640713217220636),(1520,864790096045736000),(1521,131956563386538),(1522,824256600088977543),(1523,1117026313418776754),(1524,1116998273120755879),(1525,1040455773099180166),(1526,133606166544550),(1527,8486466149785069477952),(1528,133606233923750),(1529,102816753819818),(1530,101716571013289),(1531,995415378779332754),(1532,65289410570967669760229511),(1533,842269349196808334),(1534,131947905556497),(1535,9150287705671201398812),(1536,1117012564556652633),(1537,9150634525731381903510),(1538,36574175471427282584936465),(1539,8966153565944704819334),(1540,68613661539609205741576364),(1541,119857237205085),(1542,819711762869313590),(1543,435806883542358030672054009992),(1544,8966104026349072146571),(1545,102816753819823),(1546,127008962789590),(1547,1098993770685677632),(1548,14631010397),(1549,103366643802259),(1550,7969961829223346929810),(1551,792729753027223687),(1552,56523923687580200839815198),(1553,13208337187767973437478),(1554,96768768532615),(1555,119860794843274),(1556,851281496925184150),(1557,31133086873891927057096778),(1558,132506319184045),(1559,120960977182859),(1560,15839543435),(1561,1117026313418793143),(1562,12987016787981905813536),(1563,65289410719586457463455889),(1564,26599578134329822517215302),(1565,914332989407846546),(1566,2810159),(1567,8892357580805304320145),(1568,990912328639144093),(1569,133606166700233),(1570,101167351849095),(1571,56630687883294),(1572,1121523315976249510),(1573,1094475325906272403),(1574,73450656274820259852648602),(1575,9150666051479267508390),(1576,96768768712870),(1577,1035948324375978123),(1578,1508732266602610702),(1579,1062973769357050028),(1580,79172421288017),(1581,131956563345578),(1582,1117025763930808425),(1583,8412584591307564245134),(1584,1116991675178483832),(1585,103366643810479),(1586,981870491076845706),(1587,102261494308935),(1588,846779546229465235),(1589,968375087236792473),(1590,9150679559526753444023),(1591,8412701705241055862938),(1592,73450729886136926427553966),(1593,124806650757288),(1594,8412557571359201657000),(1595,68915413320611904489603206),(1596,8412526040113757872262),(1597,133050571563089),(1598,819684821075894287),(1599,8043694750228364476572),(1600,13872496542763753201720),(1601,111063225196653),(1602,1099011914909573335),(1603,1094495120471548039),(1604,990912328102273181),(1606,120410617634955),(1607,1085463728873414798),(1608,68915671624569631903293594),(1609,788223404419457159),(1610,1094478076094898346),(1611,842270998262898835),(1612,1094477526137757831),(1613,68915671629080378624761991),(1614,1117012018828206232),(1615,12618036865013211848726),(1616,6899884020519922909323),(1617,846779546565165203),(1618,8855455075011927695530),(1619,1017916331868340363),(1620,648580472037040158),(1621,120410617364555),(1622,968375087236792467),(1623,1040432681274720431),(1624,69823878640316744065187990),(1625,8523413693229625057414),(1626,1040437628540108969),(1627,8080516174183870578843),(1629,1094495120404078731),(1630,52779712503823),(1631,810742502202212376),(1632,846779546028318867),(1633,8412526040113959207050),(1634,9150679534237381918888),(1635,73449364818067722708861100),(1636,98967590600782),(1637,1035927975088218151),(1638,1364647868610920486),(1639,8892357580805304287377),(1640,963853886832238615),(1641,98967590600800),(1642,117660227665943),(1643,963870386016215063),(1644,69518842685763405895426071),(1645,2744631),(1646,255032272593907155633241767950),(1647,8966144560948835467414),(1648,1094495120404390089),(1649,279803768724178316658479456278),(1650,12322780866295170981919),(1651,100949106358957323512569887),(1652,11437373169657520111647),(1653,7969961829223145488518),(1654,6442835983),(1655,52780920479773),(1656,1094498968963342483),(1657,11143175519600959127590),(1659,117659489034326),(1661,8966104010957855801491),(1662,1094498966815842487),(1663,8965986917367678427314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b41998a9704f9 0x22046198add1022 0x220c3e7887911d6 0x7ac37781d30c5a) (w 0x20a448287f700ce 0x15b441f862f0a52 0x16dc2d083328b3f 0x157419e85631022)) (q (w 0x21f429487cf10f2 0x220c317887f00ce 0x33ca19ec32d0c5a 0x156a54bc27d152e) (w 0x94c2b18941005e 0x95c2d08c5b0b6e 0x30cc67888110666 0x1c1c19e888110ea))) (q (q (w 0x7ac0e986ef0b3e 0x14a43e788791052 0x18bc43f806710fa 0x15b441f862d1106) (w 0xcf62de828083a7 0x27045628b3f10c5 0xf642b186010e36 0xc4c0f685610aba)) (q (w 0x2fc1748bb9059a 0x204414e82990c7e 0x1bbc61987f70d5a 0x7ac44089050dda) (w 0x14a43e788791052 0x21fc43b806710fa 0x20fc31688830c5e 0x26644ae81d30ada)))) (q (q (q (w 0x204414c8332817f 0x241461986ef0fee 0x2fc41481eb1102 0x19c29487cf10f2) (w 0x18b4441862f10fe 0x2fe0e9856d107e 0x250204acac50129 0x20a45608cf10836)) (q (w 0x1abc20f888110ea 0x2a6c290802f09b6 0x15bc2d9855d0ab6 0x7ac37680950ac6) (w 0x21f4294887910a6 0x18bc43f887700ce 0x15b441f862d1106 0x1c5438386db03a6))) (q (q (w 0x1a344144095817e 0x1fdc14c83331022 0x21e40f586ef19ee 0x21fc03385290f9e) (w 0x20fc31688830c5e 0x19e0e980950ada 0x2dca04ac24d1941 0x1c845c283250052)) (q (w 0x313c1188235123e 0x2fe49e82090ac2 0x2a220e9c5ad0a8d 0x33f448a8b0d0d12) (w 0x20a44408875149e 0x1cac0a8887483d7 0x187c61a88628a8f 0x15be5ae85b88adb))))) (q (q (q (q (w 0x1a8c4e089430ada 0x16b42fb83ad0d42 0x23fc62d456d90ee 0x2c542ae81df03da) (w 0x19b443e857f0b3f 0x220413e8b5703ea 0x23ac2a3823b0492 0x15ba2a3c8110fee)) (q (w 0x16b42a387070c42 0xe3c3c1882910ee 0x16b40f586310ada 0x14920f5c1d3107e) (w 0x1a844e085b90c3e 0x1e0a2a3c6a31286 0xe3c1c0856d82a2 0x2a8c2a383ad070e))) (q (q (w 0x93c43b85f710ea 0x15be3fb883f1052 0x15b61c7856d170d 0x21dc2fb8aa30a8d) (w 0x326434481ce8b67 0x15b42d983a9065a 0x21d441482dd19f6 0x7d419e45b39102)) (q (w 0x2044440852f10fa 0x23ac0f5883f0b66 0xfd457a41eb8ade 0x149428681d110c6) (w 0x1aec43c88530a4e 0x326463481ce867b 0xe1c1968987122a 0xfd616e83ad075e)))) (q (q (q (w 0x14922b7c4831401 0xeb455185b90c4e 0x25fa2d9c8770bee 0xfd641f83af07ea) (w 0x1b6c34d85b3107d 0x22020f5c1eb0e0e 0x250443a8cb70f6e 0xa2c1478027012e)) (q (w 0x1fdc14a8829049e 0x7ac15487410542 0x25c4dc41eb907e 0x16f604b897c8b67) (w 0x1a360e9852f1101 0xaac1be82d70cd9 0x7b414583b30562 0x16ec38388c50a9a))) (q (q (w 0x1594414824f1546 0x74c346887d0a62 0x18b4441887700ce 0x323449546ad83d6) (w 0xa3c1c280270baa 0x20a41278cb70516 0xa540e9853110ea 0x25520e9c68d0d5a)) (q (w 0x2eec5e2468d89b6 0x2eec13f46ad90ee 0x1c4411d86470d77 0x158c0ef85bb18b6) (w 0x18b42d6855d189e 0x115429781d30fee 0x1cae0f5887710c6 0x104c11d8bbb1295)))))) (q (q (q (q (q (w 0x74c3fb85950b2e 0xf8247fc87708aa 0x19e41f8890b0d4e 0x8ac2c5823b0122) (w 0x167c13e8281152e 0x16742dc87110c8e 0x16b439581ed11fe 0x30cc2a181d30fee)) (q (w 0x1154297862d1052 0xf860f5887710c6 0x135c66880930c81 0xef40c981bb0f4a) (w 0x145dc8c5b0e1a 0x7840ef823507b2 0x1574627856117d6 0x18b461988111106))) (q (q (w 0x1d0443b886308aa 0x14bc2d683e10546 0x1fdc0f588811052 0x1a342ff44d783a6) (w 0x241c46e82e907e2 0x81401786bf0cda 0x104c12489410d5a 0x18642ca85971862)) (q (w 0x21ec429859d0b5e 0x18b444188770f9e 0x22042978cf110c6 0xa742d688751052) (w 0x25042d58c3085d3 0x2c5401783cb03be 0x167e297855b156a 0x2b044cc84130d59)))) (q (q (q (w 0x162c53b83cb0e0e 0xba42cf85630456 0x30cc43183e109ae 0x21d4414852f19e2) (w 0x21dc31685ad1102 0xba60e987f703d6 0x1ac226bc4131789 0x180426d84df0666)) (q (w 0xa6430f86190d1e 0x1c5456285bb0b6a 0x7d42a688c50e0e 0x214c2b5881116ba) (w 0x16b403387cf10f2 0x15940e987f710ee 0x7ac316888310fa 0xcb458688108667))) (q (q (w 0x153430081ed03ea 0x1c1c38488c511ba 0x186443184550b76 0x14c443e856500ce) (w 0x33fc58644df9052 0x7b40fa881105ba 0x159426f85b68ad7 0x66c3d244df90fa)) (q (w 0xcb41de83950f06 0x186429286010326 0x159443b85b10c3e 0x167e414862d1106) (w 0x137c2cf8a7710c5 0x23144a187070e2a 0x20a42b5854d0dee 0x21f42b283330a62))))) (q (q (q (q (w 0x220c43b806705d2 0x74c3fb81eb0c5a 0xba414a83e085d3 0x24d426f43e19102) (w 0x21f419985650ad6 0xa54440882907c2 0x220c43b806705d2 0x74c3fb81eb0c5a)) (q (w 0x7ae2c58abc83a7 0x24a42ed84fb12b1 0xabc336859905ae 0xba612782b50b8a) (w 0x2504199c41b18a5 0xa3c65b80270f6e 0x14bc43a82e90516 0x20a412781d310fe))) (q (q (w 0x74c43f862b0bf2 0x1aea1f0c88105d3 0x18f419e44df8476 0x31c02580910886) (w 0xc5c13e82810aa2 0x20444bf81f5125a 0x220c03387cf10a6 0x17dc1f087f70c56)) (q (w 0x21fc43b862f107e 0x24c0c6404b83a6 0xb741c281410f4a 0x250c43184df0096) (w 0x23ac4ae8999118a 0xfd434d86a30cb6 0x14bc43e88290bee 0x18bc41f88770c56)))) (q (q (q (w 0xf843fb81d310fe 0x21f4025886280cf 0x23144cc895d11d6 0x2e5435189430d36) (w 0x19c4148c3312fe 0x21dc317883f0c56 0x239a025c1d310fe 0x16fc4a0855d005e)) (q (w 0x137c2cd85970836 0x12c431887519e2 0x25fc5ca869b11d6 0x18ac03388291866) (w 0x21fc317883f10ee 0x22041f087f703a6 0x311410382908097 0xcf60a987b680cf))) (q (q (w 0xdae495836b1281 0x1494291844f0b45 0x250c540869d0e4a 0x2a4420843e18d46) (w 0x146c2b184630072 0x105c1eb84cb0b82 0x11e44af86010826 0x54462083430a02)) (q (w 0x14440e887830c7e 0x2a041f085070c36 0x1a8c4cc88dd1286 0x1d0443d869b0d3e) (w 0x218c43a836b053e 0xba43fb829b052e 0x18ac44185f70096 0x1f3c43b862f107e))))))) (q (q (q (q (q (q (w 0x74c43f885310f2 0x32644bf42e99052 0xdac17483ab065a 0x20a42fb862b10ea) (w 0x21fc317883f10ee 0x17542cd42e983a6 0x554646841b070a 0x20a4174825310ea)) (q (w 0x21f42978a7e85d3 0x15c21b5c1ed03ea 0x180422784db0fc6 0x1c5429285231502) (w 0x24b434a895d1286 0x924336886306d6 0xb7416b83811022 0x21d42b68151059a))) (q (q (w 0x18fc380861d0c46 0x214c4a887f70536 0x18ac44187cf10f2 0x21dc41485f7052a) (w 0xe941c6838b070e 0xba41c787830096 0x74c43f862f107e 0x7fc624404b9102)) (q (w 0xba62d286f483a7 0x12121b5c2a91761 0x84a1d2c5df1366 0x40431943e1844a) (w 0x15441fb857487eb 0x3ec1fa44438a9a 0x110e295844287eb 0x1e9226fc2950501)))) (q (q (q (w 0x247413f451b99ae 0x15b62978bea8ad7 0x9be132826f0b31 0x2dca2b8c461187d) (w 0x2e141928721184a 0x8d455c45758412 0x168e030826e8b3f 0xb3a2d7c3390ef1)) (q (w 0x189430145b19262 0x1a6c2dac7150756 0x171622b88728b7f 0x21ca2fbc8f70a4d) (w 0x134c2e245f98106 0xe822e2c5230a4a 0x19061bf838504ce 0x194e0018653028d))) (q (q (w 0xa0a346c2530395 0x1b3234ec18f123a 0x33423881470caa 0xefc1e184b6819b) (w 0x19561488018828f 0xa5403f81ed04f6 0x71406585b084f7 0x41453986d08b63)) (q (w 0x1ab62d485988d4f 0x1e0235dc32f15fd 0x14bc3c646cd871e 0x1c261ef89f28deb) (w 0x324a386c5610f19 0x114c52c4711849e 0xa0a1edc3db09a2 0x924356472b809e))))) (q (q (q (q (w 0x148c269874c8d5b 0x2f7c3f845c58b8a 0x17162e285110f26 0x2ff439f84550e91) (w 0x1f3e2978bb88e83 0x17c23fbc57f0abd 0x160c1eb4811894a 0x904156828e8b07)) (q (w 0x21de550879a90eb 0x10ae4f7842b0ead 0x21e64f78a090eb5 0x12b466b80f90ea1) (w 0x23fe1248bbe90f7 0x3d4485c093031d 0x24760068cc281eb 0x24a6007800d02b1))) (q (q (w 0x1642498c20515dd 0x22a249ac2bf0586 0x22a45e5493d936e 0x25461508a9e9283) (w 0x30d24aac1c90649 0x30d24bec951145a 0x1ee24bfc4551426 0xe3c3c749b98952)) (q (w 0x30d44a2891a9403 0x247449483849413 0x143c28586b09253 0xa0c466892c8a17) (w 0x7d462a8bae8a1f 0x14e429a85fe9427 0x28b619683288a73 0xebc4b0c96119d1)))) (q (q (q (w 0x186c4af4a7f834e 0x1cc0c24a918c46 0x140038158952f 0x2a8601d80b0953f) (w 0x2a8e1d5891b1401 0x1f32494c5911251 0x1e4255cc15502a6 0xbfc2c84abd8a22)) (q (w 0x14003815e958b 0x2cfe1c3827695bb 0x6025a2cc4503b5 0x4d25aec51301ce) (w 0x7344aa4b8781ca 0x2e56114832892ab 0xa0a467c8cf0505 0xeaa5d8c1c30382))) (q (q (w 0xb4c63546bb8d76 0x39409c4bbb869a 0x5340a487d897d7 0x277e4ef8318987f) (w 0x9da624c06b0165 0x14bc6594c538b4e 0x1cc1248c5298ab 0x107620e859898a7)) (q (w 0x2ca645c03b0269 0x25bc0644c93887e 0x186c3014ca19332 0x308e0fa8c229967) (w 0x32e619c84d30c09 0xdfa661c3df0aa1 0xe5c5eb4cd185ae 0x251461a4cf58732)))))) (q (q (q (q (q (w 0x16be2d7879299ef 0x33e6407833910e5 0x34004800f0dd5 0xd7c1b28bd69a03) (w 0x2400786e89a07 0x122c2584d05801a 0x16ec383896f1942 0x134c22a8565002e)) (q (w 0x8a43e4401787be 0x328621c82768f93 0xc625cacb950279 0x2eca683c37d059a) (w 0x66c3be4d0984a6 0x34360a687c49a17 0x1dea687c2651239 0x3c1d24d118336))) (q (q (w 0x6943974d138b22 0x32a43d84d158336 0x191c4878281031a 0x345e2c88cc49953) (w 0x2c2e0888b0b18d5 0x6ae68a81ab0e61 0x346641380930f39 0x247268dc52f0f21)) (q (w 0x315a68ecc5b0a7e 0xf42324d1f8a7e 0x348605b80b1085e 0x348e3d181a50e7d) (w 0x245a3a3c1a50e8d 0x1e1a48bc23b0b3a 0xa8c39c4d25832e 0x106c0ec4d27906a)))) (q (q (q (w 0x34ae08d813a9a53 0x34b63b581b11095 0x34be0d381a10eb5 0x34c60d381b10ea1) (w 0x3c00680090fa9 0x1cb415e8cbe9a67 0x1d3a69ac1a50342 0x1dc269bc1a10336)) (q (w 0x6a669b87510352 0x2972682c8a51a09 0x22ba69cc0f508aa 0x34e44d38d3b87be) (w 0x138c4394d3d8126 0x22246994d3f8ebe 0x350627188389a67 0x350e574826b15cd))) (q (q (w 0x1d626a0cd410eb1 0x1b9c487879d01ea 0x351e28887809a8b 0x23526a4c5110f1d) (w 0x148c2928d3f08aa 0x6940d7875091ab 0x1cc40d0872c9a7f 0x345c5e5472d9a7e)) (q (w 0x21bc602886c9797 0x345e3af88730e7e 0x5fc0c284a701d1 0x11543178834894f) (w 0x352e2938d3f904e 0x352c08e8d45104d 0x352e15e83bc9a8b 0xe6c4a04d4d8372))))) (q (q (q (q (w 0x35140d0879c9a9f 0x354669c888c9a8b 0x34ce1ce839b1a65 0x354e5d687410bed) (w 0x6844388d391169 0x13546a24d5589aa 0x209c69c88349a8b 0x355e1ef89a69a73)) (q (w 0x34f626a81a11a79 0x2cc26acc52f1865 0xd2c6648d5b8726 0x18bc6ac804d1a7a) (w 0x945114d3d84f2 0x35143168d3c9abb 0x35160498d569a7b 0x34f46aac62f1aa9))) (q (q (w 0x6846a888649a7b 0x18bc69c4d5189aa 0x2ab269cc4d50342 0x355e28085050baa) (w 0x18bc08c8cfb1aa1 0x47416e89151932 0x34e469e8351095a 0xc845be4d399aaa)) (q (w 0x14bc6278ae5125e 0x2de2497c47d136e 0x34f619484c9005e 0x141c0c588f511a9) (w 0x355c46ac4fd0282 0x354420d8b729aa3 0x2a9469e80ed022a 0x23542824d51925e)))) (q (q (q (w 0x35565918ac291ab 0x1b9647d83cd0dc9 0x2eb43a084931a2d 0x2c3c251818700e6) (w 0x2de45e983e509ea 0xc745178cdf0992 0x1b942eb85db18e6 0x24bc23e89b7065a)) (q (w 0x3542251c3b90762 0x18bc025862d08fa 0x34e40d0811d04f2 0xd541a584a28dcb) (w 0x474372862f1052 0x12a1aacd390342 0x32ec62d44a39a72 0x14bc558832916e6))) (q (q (w 0xd440ef820314d6 0x34a446a46e588fa 0x34f407681150226 0x11f41a8862d0dca) (w 0x4741aa862f0946 0x164466343558342 0xd5441544a38696 0x1b961ce8d4c86ab)) (q (w 0x24be19485590991 0x24da4dbc4551119 0x1ac05d80b11392 0x103620684f4926f) (w 0x1d024e4c34b198d 0x17460c8ae30162 0xe540a0815500ae 0x261c53e8229076a)))))))) (q (q (q (q (q (q (q (w 0x35640e78aa518e2 0x12c3168c33195a 0x2c3464c832701da 0xb743178d5b1392) (w 0x44c08a81ce9563 0x9e455883549867 0x2bca1aacd390342 0x115c3a54af3873a)) (q (w 0x11546a34cc790e2 0xa0268bc5230a4e 0x24c4cd4d479a32 0x35361aa88369337) (w 0x17de04984550bed 0x77243fc87f10c6 0xb444de839108d6 0x62c60c8a4688d7))) (q (q (w 0x1b9451e814102aa 0x26f60768c3318e6 0x7244c382531949 0x11ac4de8c4f0642) (w 0x3b46a98113022a 0x261c6198c4e937b 0x26f41d8831f063a 0x28f46398b96937b)) (q (w 0x2944400892e948f 0x291c0aa80650b36 0x8340e482d104a6 0x200619382db0652) (w 0x28f2497c53d0ab5 0x1b9c487818d0282 0x24c45a84550a4e 0x20041a5894110e2)))) (q (q (q (w 0x18bc316804b137a 0x68469c83551a9a 0x9244fb81da9003 0xb444dec941147a) (w 0x2a941a589bc94a3 0x21fc08a811314a2 0x353469c81a101da 0x18bc40083550a62)) (q (w 0x13ec50a487f84f2 0x12241e589bd947a 0xbc263849709ea 0xb4416d82111282) (w 0x47455283291a7a 0x2852244c2790a62 0x22d44cd84130d5a 0x12241a588711282))) (q (q (w 0x68443f804b0c5a 0xd542988d4d1a72 0x2502244c62f1002 0x6e41de480185a2) (w 0x24c438487f872a 0x1b9c487818f1337 0xb0443f88b51a2e 0x32c40768a159aa6)) (q (w 0x29461a881e303be 0xb6c4c68333111d 0x285407683270a66 0x29441a881e303be) (w 0x6846a684890c5e 0x18b445c448986aa 0x122427183550a67 0x1226129859a86ab))))) (q (q (q (q (w 0x2946006800918ed 0x31de2628c9d0991 0x20cc41a8c050e71 0x6e40c14c059072) (w 0x32761aa879c8373 0xdf419380d51551 0x32643078aa986fe 0x3274652c7b305ba)) (q (w 0x2cc43d94d3986aa 0xd2c1a88bd70726 0xd5664e83551a72 0x12f601684bd1451) (w 0x7aa514c3550eb1 0x16ac00683cb1776 0x20aa0f5c53f0a5e 0x30c40f58d430836))) (q (q (w 0x18bc2978c4f0392 0x28a43168573121a 0x30c61cf83bc83d7 0x80c194811118a9) (w 0x7ae514857303d6 0xe746398d1d18ad 0x7ac41b4c558736 0x7b46938d4683d7)) (q (w 0x1b9c07686470652 0x34f262bc5271aa6 0x5c4194c9d8222 0x209441a8839104e) (w 0x175464e804b0f7e 0xa5416482650852 0x9e45528c55077a 0x12cc0254017836e)))) (q (q (q (w 0x3b436d896f1416 0x141c23683270a46 0x53c28085051aae 0x26740ec882b0836) (w 0x1ce200bc90d002e 0x28a43178017034a 0x20e200bc1eb0c5a 0x327468ec04b09a6)) (q (w 0xb2413284290baa 0x9e45528c55077a 0x44468e4c55836e 0x5c2658c55172a) (w 0x7ac3178a29036e 0x1d0462b40178c5a 0x2e5600b862f0356 0x131c194802f0421))) (q (q (w 0x20e4269804b0222 0x8a458542118996 0x444262832908ea 0x2e5426582111a3a) (w 0x18b45148279002e 0x164200bc83703d6 0x2a941698c731a3e 0x25544e889368423)) (q (w 0x8444ce803b0582 0x18bc37281bb121a 0xb04618493784f2 0x3482585c1e103be) (w 0x9c44e3841b168a 0x84415e83bd1056 0x18bc49b890d1616 0x28a40dd81eb04f2)))))) (q (q (q (q (q (w 0x5e3ce8837002e 0xd5400b83530eb1 0xd54316876e802f 0x29f40aa889083d7) (w 0x26fc5868c990392 0x18b445c862d06a6 0x1d4a0f5c01703d6 0x32644c3837f0292)) (q (w 0x5c1ca876d05ba 0x356400b421186aa 0xd543b681eb0bea 0x15342478522926f) (w 0x2ee455885290aae 0x2c3402681ed03c2 0x1d3c288876d05ba 0x18bc3b585650422))) (q (q (w 0x5c13c89370ed2 0x155e1aa81eb0bea 0xe4c49bcb310ed9 0x155c1a58351197e) (w 0x32fa2abc355002e 0x8441a58351126e 0xd542ab8d37072a 0x5345134211802e)) (q (w 0x1ffc4aa4557848e 0x24de1a989bf072a 0x291c514c155111d 0x3564235895504a6) (w 0xd4c2b985f5137e 0x5c0f582110c5e 0x2c1c2438c8c88d7 0x134c50a4a47911e)))) (q (q (q (w 0x32c407681110096 0x356423581df03c6 0x7ac2fa80170c5e 0x9fa235c21106a6) (w 0x1e2c680493b9276 0x266457c8870942b 0x1d2c28885230db6 0x2ac626987911162)) (q (w 0x29d40588bfd0e85 0x15c02e8155076a 0x29f44c384d30282 0x8a44aa80ed0096) (w 0x3264638891518d6 0x26fc16e804d161a 0xb2257cc62f06a6 0xef2585c4290492))) (q (q (w 0x25525a2c395036e 0x77c4ce8c5b04a6 0x2ac464e804a972b 0x25041248433137a) (w 0x2a9458582d1168a 0x223c298862f06a6 0x7ac108846b15f2 0x2e524dec279002e)) (q (w 0xe4c6a54ab1937e 0xb440dd8941172b 0x14c45588aa5137a 0x9e4235862f15f2) (w 0x8441a981eb002e 0x15c02e80b088d7 0x8a45a28a7d1a2a 0x7246ac804d18e2))))) (q (q (q (q (w 0xd4c5868c99137e 0x15cc49b49bd8326 0x2ac4585493786a6 0x2d1431789370a62) (w 0x11ac4de83530356 0x5c0f585f50422 0x24dc3c84af984f2 0x7ac2fa89bd0336)) (q (w 0x5c108846b04f2 0x2e544008aa4926f 0x2ac413c80170326 0x2be449b85310c5e) (w 0x8441a9846b137a 0x5c13c81eb0bea 0x13c062865283d7 0x1d441a98ca48423))) (q (q (w 0x5e0f5801706aa 0x7ae397845f0f1d 0xd563ac84d51051 0x20cc22f85110d1d) (w 0x1ce43bd88351072 0x2006602875888d7 0x5741a881db0945 0x9d613a879882bb)) (q (w 0x184a251c2791175 0xab42de46138a7a 0x1e66187887a8b7b 0x11ba43dc0d718d1) (w 0xb8467d446f85a2 0x1c9e00387269177 0x34ba49bc2bf18a5 0x2c52349bd9a6a)))) (q (q (q (w 0x2ac61808c28948f 0x224a569c53515a5 0xe6449b48938346 0x291e5238836926f) (w 0x2eba130c1ad04c1 0x9ac48e4af988ae 0x28ae2b28a2a9617 0x6be39c81af0eb1)) (q (w 0x1af2602c0171135 0x1f444b4c2982a2 0x30144168d591863 0x311c3d74c05802e) (w 0x314e6338832988f 0x301262accbd134d 0xe446304c058c5a 0xe444a04c578726))) (q (q (w 0xe545894c678726 0x31a61cd83bc9627 0x316a0a3c14710a5 0x7ec4c74c7184e6) (w 0x329616d81cc993b 0x20b2658c209189d 0x316a414c82909a6 0x1ea265ec393049e)) (q (w 0x32fe0d587451a4a 0x1e1a67dc5310b2d 0xf645664195832a 0x34065ff8786959b) (w 0x6268ac47d09f9 0x28ac4194c05980a 0x334a515c839106a 0x34763368c6109a6))))))) (q (q (q (q (q (q (w 0x209c1ef845514b1 0x20a441c4d1f905a 0x34862ce8a9c9053 0xdfc4c380d50395) (w 0x349e16083bc9a4b 0x46608c80d5139d 0x273e1da83bb18c5 0x32f41278be30779)) (q (w 0x30144e785310c5e 0x32f6120891c939f 0x273c1db83b118c5 0x3544aa49cf980a) (w 0x331269ac37f130e 0x7ec69a83910726 0xb7448a8b0d1932 0x30144e782dd19fe))) (q (q (w 0xb6c1688bd0922b 0x273e10483250aea 0xec460482411179 0x2fc29d89cf076e) (w 0x22f6602862f122a 0x6bc5154915906e 0x2eaa0d7c7391a82 0x273e15882ab05a6)) (q (w 0x32fc25989830b89 0x1a459b814f08da 0x106c2cc82750b56 0x20ac0d7890d0392) (w 0xc9c07682b7052a 0xc941428287040e 0x18bc45e8915139e 0x12c2698c050556)))) (q (q (q (w 0x2352142c8bd1072 0x6ba143c47d0836 0x245414289cf18d6 0x30143178295056e) (w 0x2b3c6ab41af917a 0x22f441582510836 0x245403382df039a 0xa163178c05035e)) (q (w 0x12c0768d1f1065 0xc9c025819309a6 0x22f40d783bd050a 0x20e445e862f106a) (w 0xa1c3ce48d5917a 0x53c37142879056 0x32b414389548dc7 0xc9c07688d518d6))) (q (q (w 0x19c45e862f050a 0x6bc1de8193180a 0x186c4c941af922a 0x1ce42b2845f0d1e) (w 0x18bc26988351066 0x22f441c804b117a 0x1ccc3a38bd4850b 0x24344aa872103f6)) (q (w 0x32fc396839d0736 0xecc0338915050a 0x32b2142cc05035e 0x2b3c608428785be) (w 0x20aa399ccbb051e 0x19c4aa8733117a 0xecc1428915050e 0xc9a142cc05035e))))) (q (q (q (q (w 0xb7c241852d11f2 0x20ac57689550ce6 0xecc45e891500ce 0x20b41428c05035e) (w 0xb4c41b41af917a 0x15d406b853b17a2 0x8245c28325017e 0x22f4602862f035e)) (q (w 0x9d4253846a835f 0x16f41218807159e 0x574390831b1392 0xee41db834b0c5e) (w 0x90e1a985c10762 0x250c0d48d171069 0x180c252871d0ffa 0x120c2ed85e111f6))) (q (q (w 0x245412182df1056 0x22f4602862f0b82 0x90e0d78353065a 0x20aa13ac1cb18b5) (w 0x22f4602815d0e66 0x245412181af076e 0x176c2508c7682bb 0x120436482df0226)) (q (w 0xd4c121891502ba 0x44c4c5415d835e 0xa1622a8bae8487 0x57645e815d1071) (w 0x81c14880991001 0x22f40ae8c05076e 0x6bc1a9862f065a 0xa2c1228c0882bb)))) (q (q (q (w 0x18bc0ae82091962 0x6bc1a883b7180a 0x237a0aec8bd105a 0x34c43cf41af8692) (w 0x6c43ac434b9a5e 0x286451143519046 0x44c50d446b85ba 0x2fbc41e44a785b6)) (q (w 0x26fc4ba8b2a8b7b 0x4444c647338212 0x29f40a6877c8e8f 0x20063cf87c50336) (w 0x1ae43b8814d14f9 0x200640081ad034e 0x22f60e78c6d12a9 0x18c246ac1a70f39))) (q (q (w 0x286459548df82ba 0x262e22a883c922b 0x66c3be81491a19 0xb6c0e5498d8f3e) (w 0x27da4c9c38106fe 0x16624dfc0630a62 0x5343b849c996ca 0x234e46983ac939f)) (q (w 0x140423685070d51 0x6d409a46a98a0a 0x131402549f781c6 0x1e7a50cc4cb09a6) (w 0x24c4374a1b9a16 0x2d961288bb29457 0x1d4a5f7c1131655 0x6d40bf47478e8e)))))) (q (q (q (q (q (w 0x93c16d8384980b 0x7340e583849813 0x77408e83709823 0x4763a3895503b2) (w 0x286c0d681a70ee1 0x1d1e0d386b8835b 0x286e41e81a70f45 0x31de42481a70f5d)) (q (w 0x4d2656c7470f89 0x1d1a09cc13913ce 0x1d1e0d6898d0292 0x2cca4c6c1a71045) (w 0x4c41b849e785be 0xcac07081fb0606 0xb7c24082870d92 0x69c3da46c98226))) (q (q (w 0x32c61ef88709667 0x2452662c097191d 0x134c440491585b6 0x129e253811c99ff) (w 0x302412781cd0709 0x342e16e89589813 0x2ee2658ccb11161 0x34360e781dd039a)) (q (w 0xa2a08ec6c90239 0x1d8a364c2b503f6 0x345e1968349121a 0x345c3938c011751) (w 0x11ac53e87d50e66 0xb741bf83871a16 0x574420888f1056 0x2b8657089929753)))) (q (q (q (w 0x2ece604824f1765 0x1d4a600c40507dd 0x286428281110836 0x134c025824309c6) (w 0x37c55942438996 0x1004202813a8ea7 0x342e53e88bc9567 0xdfc241852d140d)) (q (w 0x304268bc2dd1a16 0x20dc27f8b070fce 0x16f404e876c960f 0x347e0768109096a) (w 0x384558817d0741 0x38616d838504ce 0x1b6c4b78d1f1101 0x38408485c10a46))) (q (q (w 0x264c2538c11070e 0x2c1c2838837191a 0x12c2070c15d1752 0x220426988ed1962) (w 0x13dc2cd8253094e 0x2c1c28380e108da 0x14c45d4883702ba 0x14c45d488371766)) (q (w 0x160401f841081c3 0x342c68b856e807f 0x176c2528a8c8b03 0x141420d8d0d05be) (w 0x23b65d480e109fe 0x1b6c4b78c530961 0x134c28085070a46 0x11f4686804b0836))))) (q (q (q (q (w 0x248a4c9c46d0906 0x176c25a84a511f6 0x1b6c16f8c5312de 0x148c08e8d0d0096) (w 0x90c47685070836 0x16044c984ff0a0a 0x3860708ba902ba 0x1b6208ec5110ef9)) (q (w 0x3844fc888f02a6 0x2b3a121c8370a62 0x141c27e42df852a 0x12c4291858188da) (w 0x197c32d89690db6 0x3742ef48ed831a 0x2fcc026492381b6 0x261c4e383a103c2))) (q (q (w 0x22f40328063029a 0x57441588bd85ba 0x20aa4c9c24301c2 0x3844c980d5122a) (w 0x1740318aae922b 0x91420e499380ca 0x7ec1e88c730b4e 0xcac2ed830511f6)) (q (w 0x35406e8923064e 0x24544c98d0d01b6 0x107612188df01c2 0x314c3ce8d1911d9) (w 0x29b2476c04b09a6 0x14641e6849f893e 0x1694476847d09fa 0x194031814f0b32)))) (q (q (q (w 0x57445e80191a1a 0x90c46f80e10282 0x109c36348bd883a 0xfec1e1848b08e2) (w 0x17fc25885230a4e 0x23744b486db0a72 0x34640c6865f0cb6 0x178400c8c530f3a)) (q (w 0x176c50c8b790096 0x36c06a80dd02a6 0x3840a088bd017a 0x173220ec41d0486) (w 0xabc2d388f1089a 0x7ec1e68c730b12 0x1784196830511f6 0x176c193832b1432))) (q (q (w 0x36c06a80dd1246 0x90c20e89931a1a 0x2102070c8df01c2 0x1d1a121c7a7034e) (w 0x200220ec1ad029a 0x1e72213c34b0e66 0x109e2138539931a 0x1eca363c41d0a71)) (q (w 0x3844268733834e 0x574070842702ba 0x1d1e4d48516884f 0x20060ae8aeb16bd) (w 0x2004604815d0a71 0x1b1c46f80e1084e 0x211a070c0e102ba 0x333a213c7ad034e))))))))) (q (q (q (q (q (q (q (q (w 0x27445ae80b7007a 0xaec662806b012e 0x1b1e0898cde8a73 0x1d7a400cc6d1931) (w 0x8b465e48bd833e 0x131a476c2910526 0x9341c24915805e 0x2c0aa8ba0931b)) (q (w 0x2ac625f8504955f 0x2dea575c49d026d 0xa844ad4b078226 0x24bc4014b5d9236) (w 0x24be20d84fc9007 0x2ab228dc7990a35 0x1e664d48ac30fde 0x313a13ac1db04e9))) (q (q (w 0x9d23f7c1c903b2 0x2dee20d8275839e 0x3aa5c7cb8f12ad 0x2e8609b813d0606) (w 0x202a43cc8791015 0x1e7c5e3884919ba 0xa401284c69753 0x1d940ce87a89767)) (q (w 0x286c433419d8e5a 0x20f40d9873e8e5b 0x2e2c42041b390ce 0x2e2e19f8b689437) (w 0xe9e1d380f31195 0x30261e583cd0a2d 0x1d1a608c2431109 0x1cd639a852f087a)))) (q (q (q (w 0x1d1e22b894f0d9d 0x31aa3cbc0d70f2d 0x3cc6714c6d86b6 0x26dc4324cb18342) (w 0x32f61f28a30936f 0x6b44218cef0f0d 0x333e15d8290835b 0x4da66ec9670315)) (q (w 0x1ec2677c0e30216 0x2d4a685c7a308aa 0x34b268bc2e311b6 0xb745464d1f88aa) (w 0x24542354a8d94ce 0xcdc40e446b9446 0x9042c849158ed6 0x115c5654d2d85ae))) (q (q (w 0x27f64fe8c1c9597 0x34b61c08d2d06fd 0x288a594c20b1651 0x72a697c20d022a) (w 0x325459d80630292 0x208c46a882c9a6b 0x34e60a481ce9a6f 0x15820ffc1ff0fed)) (q (w 0x34e23fbc3e90416 0x5243e64d39829a 0x6945654d3d829a 0x351e1b08b449597) (w 0x2f6224fc499093d 0x352e1d58295070e 0x353621e84311321 0x28826a8c49f0a2d))))) (q (q (q (q (w 0xb343244a218672 0x3332287c2830a1e 0x2eec6394ccd8a52 0x11ac51184f50402) (w 0x166412984a71866 0x2a3421e84310d5a 0x1cd4604849f0a2e 0x12642528a0688d7)) (q (w 0x22bc0fa881c894f 0x90c049850e89eb 0x1fe411d81f50f4e 0x10f42188d4d0b32) (w 0x2214445849f0a2e 0x210419c8c090e6a 0x2244409882b10ca 0x24c467854c8a1f))) (q (q (w 0x16643fc823b03ea 0x145c21e84311a9a 0x222c24f85650a52 0x1cd444687990f4e) (w 0x2244287862f1812 0x204c41588651112 0x25f43108996887b 0xa843d382430126)) (q (w 0x18ac44642439082 0x1fe40fa82430a1f 0x354441585071a9a 0x302439a88851116) (w 0x18b421e881310ca 0x19e46794243887a 0x2c34334864703da 0xd141a086e70b42)))) (q (q (q (w 0x282461a897d065a 0x1d8c50d850f0542 0x141c420846b18da 0x221416e87d3110e) (w 0x145c6a687f910ca 0x5c4158243094e 0x221428b8d4d0ff2 0x5e4158243094e)) (q (w 0x242a121c12502fd 0xaa446c434592ce 0x3cc1a2443d8106 0x129e6a583ae88d7) (w 0x2052287cb331139 0x7d4235416982d2 0x2cec0318c948a2f 0x73401282928b43))) (q (q (w 0x2502334c2db0642 0xa3c00c4679845a 0x335c28d879a8d5b 0x1c8e39184b08a37) (w 0x344a39ac093134d 0x1c5a01ac0350bd2 0x25ac25b47178216 0x203c5e187a28f33)) (q (w 0x9c10947f990c6 0x259e041818e919f 0x286e1278c7f0b35 0x1ac2546cacd0891) (w 0x149a26ec4dd09c2 0x8b464e44e1928a 0x2cce464818c959b 0x1c1c292842d0b71)))))) (q (q (q (q (q (w 0x1eca216c45b0db6 0x10bc2324bc39336 0x30264d18bc488cb 0x3242636cc3510e1) (w 0x14446364c7f82a2 0x19e6132867899af 0x149a2b5c56b031d 0x86c5c04d138db6)) (q (w 0x9fc062804f0036 0x191c0c7818d0502 0x2c22027c2f1121e 0x2c26101857b06ae) (w 0x1f9e00387e716f1 0xeb2569c22315a5 0x13e35283af009e 0x3bc08f80c10315))) (q (q (w 0x5d44fa89408183 0x2502077c39d0736 0x39405886e50582 0x20aa4fac123024a) (w 0x25025c0c14d029e 0xb0409f8d4b86ba 0x2c40c388c1057a 0x354645489f50166)) (q (w 0x54417385ed0619 0xd745b6813f111e 0x1cc07782c11282 0xb9e3c8816f00ea) (w 0xef4186c3611a95 0x3bc6a8807305ce 0x1b64012810d003e 0x1db442680d51702)))) (q (q (q (w 0x20da077c7910e96 0x1cc173c30d10fe 0x21c404981d48bdb 0x2d4c26588e91102) (w 0x2ac40288b51282 0xa5415b82c50582 0x1cc03a830d0bda 0x17b63c887b31152)) (q (w 0xe6c4a082c11541 0x17b44fa817f073a 0x39451f45ed8f22 0xb9c05382c11282) (w 0xe7412186e485cf 0x3bc2f682e700e6 0x66c3b6874b0f22 0x64c3d981a1034a))) (q (q (w 0x20da077c733109a 0xd4c07182e506fe 0x1cc1ce86e502fe 0x351c41b424383ca) (w 0x90c07289410582 0x5fc01d8d4e85cf 0x90c18682e7026a 0x17b6693894085cf)) (q (w 0x27d618680e502f2 0xec0558c691281 0xc3417389f5026a 0x66c3a587910486) (w 0x21340c987b3034a 0x4d2121c0ef0e66 0x5d40b783bd0156 0xb9e587888e82df))))) (q (q (q (q (w 0xf44a0839b030e 0xc3445481350076 0x5c407285ec93eb 0x5be186816f13ea) (w 0x31741ef81f511f9 0x21c42af84d31162 0xa401388051102 0xb6436c80991766)) (q (w 0x4c405880bb00ba 0x22d4196812d01c6 0x230405d45ed9172 0xf417349f5826e) (w 0x207c2f6818713ea 0x1b94317862d06a6 0x77c15e8073073a 0x25020b7c8a902de))) (q (q (w 0x5bc3c842e79916 0x64c0d2819b0e96 0x90c0778733109a 0x6843d940ef8f66) (w 0x61a077c0ef0eda 0x10e42cc416f815a 0x60409780ba8487 0x3be077889a825f)) (q (w 0xf721a9c45509c1 0xe3c54a43dd88aa 0x17b627b8aac89c3 0x28ca399c2a31185) (w 0x8661d783ab0432 0xa4a461c2db192d 0xc8463a828b0b46 0x9448845a3849a)))) (q (q (q (w 0x2a86070884e947f 0xc9c10382db0391 0xd6419341c98652 0x2db6104856096a7) (w 0x64262ec34d064d 0x30f425b4c698f32 0x340048b88987b 0xd941af891c9713)) (q (w 0x21e62158878992f 0x1b3a693c9110031 0x210a6a5c4471346 0x6326a7c34b033e) (w 0x10bc3614d518102 0x141c2924d538b2a 0x3cc0cf89629ab3 0xe9e0cf83a69ab7))) (q (q (w 0x20f26afc2a115ad 0x67c5264cf999f2 0x358e04981909ac3 0x359603a84610175) (w 0x196c34d86bb127d 0xe541c046bb831e 0x35a66218ab49acf 0xb1e0f081e5058d)) (q (w 0x9041c982ab17b1 0x35ae01483ec97b3 0x1b3a6b6c2731329 0x233c1454d6f8cb6) (w 0x9c10a48cf851e 0x35c61508d5a842b 0x14926b9c0df05c9 0x93c2534d7588be))))))) (q (q (q (q (q (q (w 0x35de22a8526894f 0x35aa110c2210ccd 0x105c64443ff87fe 0x35ae20984468ccf) (w 0x35e626684d10d61 0xb926a5c0831a95 0x27826bdc47f08fa 0x87c00a825f05ea)) (q (w 0x4841d780c1023e 0x30ec27f4015831e 0xc04193412189fa 0x7ec4528c751a0a) (w 0x63403f8a02843f 0xcb452b869b0cb6 0xdd43d88199064e 0x1e3c1c9884b0282))) (q (q (w 0x33ea12fc21f0732 0x9cc133825f144a 0x2b8210fc209043e 0x286a12fc21f040e) (w 0x36c3748155029a 0x824298820704be 0x1ba217ac21f192a 0xbd21bac149029a)) (q (w 0x87c120837d0482 0x1ba41278ca285eb 0x229417a8c75130a 0x81c12f821f03f6) (w 0x97e2988ca6843f 0xbd610f8a23170a 0xa2c5fa826d1a09 0x93410f89858602)))) (q (q (q (w 0x17457042f585ea 0x93417a80050526 0x7dc0ae42f5843e 0xbd40e441f7843e) (w 0x196c48c86ce8393 0x261414a83af0d36 0x68c437832d0516 0x23b404c87490f62)) (q (w 0x22940e482d1043e 0x212c17a82db0dd2 0x87c195824f03ee 0xd341ab8d048393) (w 0x5600a83aa83ef 0xb2a10fcacd1a09 0x9343908293012e 0x945f7811885b7))) (q (q (w 0x1741bd41198392 0x9408c81dd049a 0xc040e4831d063e 0x72418f821f1222) (w 0x26141be411983ee 0xc7c18e81190482 0xeb208cc3250392 0xe4442581991196)) (q (w 0x280c5678b89052a 0x5043d88387114a 0x1ba41ba805d0f1e 0xe1408c81fb040e) (w 0x4660e488c301da 0x212c3d881a3127d 0x25c14a8bd10e92 0xa4c145866900fe))))) (q (q (q (q (w 0xe1c08c82d10642 0x72446180ed114a 0xa4c02e86688233 0x4641be83810642) (w 0x208a08cc24f0392 0x1e4a0e4c8390672 0x192a0fbc84f0332 0x87e40f87b301de)) (q (w 0x9f20aec62d02b9 0xad45ac42f58542 0xdd63218950863f 0xfd21bdcb330759) (w 0x10bc57b46438112 0xdd61ba8a948cd3 0x32f2465c0390275 0x8ec4a549198796))) (q (q (w 0x30d402786e692a3 0x6ba4c2c0930542 0x89448841af89b2 0x24b24f0c24f051e) (w 0x1492501c3391476 0x5240bf4a1b9286 0x2b3622a88ee9477 0x5ba57bc8f50315)) (q (w 0xcdc18b40af815e 0x2044ad89ca82df 0xb44193495b853e 0xa8432a49cb869a) (w 0x1e643254655852a 0x27ac2824799820a 0xb7412f49eb8a02 0xf442d5425f8642)))) (q (q (q (w 0x12f430b85990be2 0x1b2412f81ff0afe 0x184126831d03be 0x1c8413682da83ff) (w 0x7fc315832115c2 0x7fe0ae805d004a 0x1cd212fc2af0b21 0x1da216dc3df0342)) (q (w 0x17c63d788970342 0xd2c3b28d4f0f51 0x1cd62fb88708e43 0x26b445a876d09aa) (w 0x18b4315804b0696 0x45408680ed05ba 0x349a228c451194a 0x329418e8c450642))) (q (q (w 0x10bc121445188a2 0x20f4366893e8487 0x28041d649ad8f46 0x242c3cf4ae19096) (w 0x2cce352890f075a 0x268e48589a319c9 0xb4424d892f111d 0x126e16e881108a2)) (q (w 0xc8412681ff0525 0x140444741ff88a2 0x14f42c18c909023 0x2abc28984bb0c2e) (w 0x204444785150cb2 0x2dba2c1c05d00c2 0xb7424d8583138e 0xe04030862d063a)))))) (q (q (q (q (q (w 0x1eba2c1c45100ba 0x109c44a48118126 0x14c44df8b96884f 0x2c225ec4bd0abe) (w 0x324403582370462 0x64c0d68b5f029a 0x15fc19949bf8a7a 0x2abe29e8c91111e)) (q (w 0x1d063a08c591131 0x26b459986c5088e 0x1192223c4a3175a 0x4a40de44098812) (w 0x111c20480b7016a 0x2dbc13880690826 0xe041c38aaf16e2 0x6431580ed05ba))) (q (q (w 0x18b42c189bf03fe 0x114416e8a2908a2 0x2dc25e8616816f 0x1144190831d05ba) (w 0x1144129849b0c56 0x5540a68c18816f 0x7fe12785968253 0x209a18ec2d318b9)) (q (w 0x14bc4914321986a 0xfee1fd8ad28813 0x1d4c47d8b530069 0xe944d9854101b2) (w 0xd616e8a67149e 0xe5c3c7862b0f25 0x80c469891d0542 0x111e11d838703da)))) (q (q (q (w 0x114611389dd1239 0x119626a80f90969 0xca224dc0db0395 0x2ae423740b7816e) (w 0x11be16e8bb91002 0x21cc433852f01c1 0x2cc2251c62b08de 0x31cc25ec7810732)) (q (w 0x160e196834d04c2 0x11bc251899d1932 0x218c269815d107a 0x11be315887310ce) (w 0x267464c85831001 0x34d2251c15d107a 0x98463987810732 0x57441e832d06ae))) (q (q (w 0x1f3e16e87ce8b07 0x1f3c0f2852f0069 0x134c23784a301c2 0x18ac439886710c6) (w 0x11be23684b0806b 0x249c4b78a0707b2 0x257c664869b0bc2 0xe1c1cc8397158e)) (q (w 0x6c416e80e11a6a 0x1d7c1a482610f02 0x219c43184d3006a 0x57441e862b10e6) (w 0x28942c986a88947 0x288c076886502a2 0x57441e81b10402 0x27740a888648f9f))))) (q (q (q (q (w 0x326440087cf06e2 0xd2413087810946 0x218c26980350ebe 0x21cc0ae883d10ce) (w 0x11f443240358c56 0xb7408a832b141e 0x11f46204371806a 0xe1c04e850710ca)) (q (w 0xd2413087811a6a 0x128e0ae883d09c6 0xcac2c185591739 0x2eec63581111772) (w 0xdc407084a30ebe 0xb744338873006a 0x114419540358c56 0x99c16e87270ce6))) (q (q (w 0x281c06e8b3b144a 0xbc0168a2286e3 0x15660138d5c8947 0xd6443681af10e5) (w 0x27741338cc9124e 0x35840a08a251676 0x6448d869b0cb6 0x218c3d1819f1222)) (q (w 0x288c08681150ebe 0x326419684a305ba 0x57441e886f0ab2 0x299c66682f4835f) (w 0x160e5f983050476 0x33f41c38529118d 0x15942c18cc91662 0xa84436832d10e6)))) (q (q (q (w 0x12f22c1c15d107a 0x33245b3860d04c2 0xd3c30a835b10ce 0xcb425180050b06) (w 0x7b441e886f1932 0x83410380190402 0x6be01a815d035e 0x76a25ec03511bd)) (q (w 0x182c63c809506e2 0xb744ba84bd069e 0x256113886b035e 0x35b225ec52f14cd) (w 0x2cc22c1c5a1048e 0xc1463c82491ada 0x6bc1138095097a 0x99c43d409590d6))) (q (q (w 0x160c3e647cf9186 0x25419381af0f9e 0x349452d458385ba 0x6bc2c18cc90612) (w 0x80c16e8095064e 0xb7c00c44bd897a 0x196c34d8a95075a 0x1e043d181990316)) (q (w 0x230c1c281411a7a 0x3b40ae883d05ba 0x64c4e881b28333 0x243445e87a28367) (w 0xa8446981b30f9a 0x93c00c87c91506 0x6bc1c381990476 0x7b40ae883d10de)))))))) (q (q (q (q (q (q (q (w 0x12f416e8095064e 0x21ec3e641b3806a 0xc9c0d982df930e 0x2560d782dd012a) (w 0x218c0cf84d912bd 0xdc408987a30bc2 0x57441e886b0f9a 0x21cc16e82df070e)) (q (w 0xd5c1ac875f04a6 0xc040cc82671992 0x2c3419682df070e 0xb7443780951446) (w 0x19c201ac1af006a 0x2894133845118e6 0x256180822705ba 0x66664a887b0395))) (q (q (w 0xc9c19580951675 0x2c84465409585ba 0x238448d419f86b6 0x6ce1bb8cb6835f) (w 0x23ca133c1550db1 0x54c13342df89a6 0xdc6269852284cf 0xc921bbc093009d)) (q (w 0xf7c23740b7816e 0x8041ac80b688a3 0x12f64f2813c88df 0xa0a2c1c53f1615) (w 0xef2338c0930c92 0x1c9a3e4c2c106c2 0x6ec3e447278016 0x22f60038b068f93)))) (q (q (q (w 0x662461c2c31611 0x68c4ad41998b42 0x1d1e0d287468b43 0x88224fc3cd093d) (w 0xf3401f42218a6a 0x14e60da8538807f 0x261210cc1c10431 0x93c14748c7834e)) (q (w 0x3862fa80e091bf 0x10f2470c3cf1231 0x118c01f443d8346 0x1f9e08987e6807f) (w 0x14e20cfc10d033d 0xa7c1bd4539829e 0x13b4643437b8102 0xd841ae800891e7))) (q (q (w 0x249e20988be9233 0x1b424adc0930031 0x1abc17749758cb6 0x134c28e40c38186) (w 0x26160aa898c85df 0x63a4c6c16b01d5 0x1c2c3cd49ad9812 0x25164a283708e17)) (q (w 0x1e624dfc105193d 0x9ec67449e587be 0x5ae0b5813a9453 0x6252dc33f0a39) (w 0x26845d741fb83f6 0x314c2a549a187be 0x13545384a83918a 0xd461a8882c955f))))) (q (q (q (q (w 0x6560d481950ec9 0x2b1e5a589fb13c1 0xa3a361c5ab0d85 0x3cc4094b0797c6) (w 0x15c0c34b098ec6 0x620adc15f02b6 0x9144674b0b90ea 0x120417085de9667)) (q (w 0x2d6602e815e96a7 0xa4a5b7c97f1079 0x1fc5d680190482 0x2c2e0498b0a96e3) (w 0x16c25b8c07f16e2 0x143c4274b8585d6 0x1c2e38587b48a1f 0x22da0e4c1c91011))) (q (q (w 0x2e7640e884b0672 0x2eee3d78c810f69 0x1e024fbc10b13ed 0x23a46774bef88aa) (w 0x187c4a18d749813 0xaa41d687eb0d46 0x1a6c4f6837c9877 0x28ae51587b093db)) (q (w 0x1dea566c33f1599 0x56c0c14c45871e 0x97e15a825e82b7 0x141262cc3df0961) (w 0x166a243c501090e 0x210a2c1c5950b06 0x1bcc4d84c5d9542 0x259425b49b18892)))) (q (q (q (w 0x1b6c2924c6b8632 0x324669d886e98f3 0x327e40d81050f5d 0x202255fc0f9157d) (w 0x314c3914ca38e12 0x347c29047239066 0x11f45084ca58a46 0x17b62f685d6994f)) (q (w 0x32f6076813d0a35 0x32f40bb813b0a35 0x175425b80ed064e 0x6d41aa417788da) (w 0x64c29285230e82 0x28dc0d8880a997b 0x34468b4cc988ca 0x33266648759027e))) (q (q (w 0x5cc0868b7b1aad 0x20f20b9c13f027a 0x28dc0d884d5194a 0x332433981730eb2) (w 0x1b540bb85db197a 0x152c54186f70db6 0x1f428c85ed0a52 0xf2c31585070c5a)) (q (w 0x103c2058563079a 0x100c0258c531066 0x181c2be882b106e 0x14bc2a5883280fb) (w 0x262c42541738a52 0x12c274895682ef 0x20dc1ec88e718a6 0xf8414744039056)))))) (q (q (q (q (q (w 0x1fc68c80190526 0x1b6c46a852487c3 0x208c22a84491332 0x16e22f6c82d106a) (w 0x154413d83ad0c42 0x22fc2098aad0a52 0x1a944cc88c51382 0x30d437386db0dc2)) (q (w 0x20d4411845511aa 0x260c51b46738a0e 0x2acc3ac835108ca 0x9d42ef8b7301a2) (w 0xf9c025841b09ee 0x239c5c7852f1582 0x20b42f686731066 0x18ac28388370c5a))) (q (q (w 0xf3c1e683cb1056 0x2356413807d0806 0x2afc4c5c4551069 0x13a43ac882d0096) (w 0x18ac28388d509e2 0x2356413807d0806 0x19ce0ae862b0ce5 0x29ec4f3841b12a9)) (q (w 0x19cc419852f1582 0x141c41b882d0bda 0x100c1e5882b0c56 0x20240ae882700fa) (w 0x260c258407d91aa 0x23c0c745ed8a42 0x5140a183f50c76 0x2b8c321818c8287)))) (q (q (q (w 0xcbc0eb86370286 0x33546298a588287 0xa1c486804b06aa 0x2024033857504ea) (w 0x6439c8aed0286 0x30ec14a82a7054a 0x31141d688c70756 0x243c3ce862d1046)) (q (w 0x20dc61a86e70d4a 0x20b441a8455105e 0x1dec41287bf104e 0x50e0cd879c80cf) (w 0x20c4587877b00ce 0x20ac3158507105a 0xd8c3ac406780fa 0x314c4ab804a80fb))) (q (q (w 0x208a0a2c82b07b2 0x1b9c31686a514ae 0x68403e8822850f 0x23dc51b407d834e) (w 0x26b2152c04b19aa 0x2aac41389531956 0x13a441b882b08fa 0xa9423e8a1101da)) (q (w 0x18ac41a8507106e 0x20b4033879d00fa 0x20ac4188b0f0a2a 0x194c57142a58eb2) (w 0x1154044808f017a 0x2aac41387c101da 0x13a423e86e31422 0x18ac41a8507106e))))) (q (q (q (q (w 0x1e7403e88250f7e 0x14540b0882d00ce 0xfd64158831161e 0x194452680490029) (w 0x28dc37386a5121e 0xfd40258cd506aa 0x1efc4178759054a 0x1e7403e832d104a)) (q (w 0x19c3168823105a 0x32c31c42a58a0e 0xebc18a838b054e 0x62c35286970756) (w 0x41419086e7121e 0x1efc41783f50096 0x20b43ce807d065a 0x18ac41a862d1046))) (q (q (w 0x95c1ad88090a0e 0xa941af83651756 0x3b465340cb80ce 0xa9e325818f0096) (w 0xa9c32d86db0641 0xa941ad88090196 0x20ac28388370a2a 0x1f4418862b106a)) (q (w 0x32e41680670f3a 0x32c3bd82870641 0x19c196879d00fa 0x18ac41a8507105a) (w 0x78c0f38baa80cf 0x18ac41a407d83d2 0xa1e41384550197 0x1c8c2b385090d69)))) (q (q (q (w 0xf0435b86770a56 0x115437885ed15ea 0x1b4c4a3862b106a 0x20bc4198c5318b2) (w 0x105c27e846d083e 0xa96413882b00ce 0x13c415286111569 0x13b40258837105a)) (q (w 0xa9603e8b210996 0xa9e3788ad518b1 0x25bc1538d691065 0x209c6bb86db1332) (w 0x132c4158067106e 0x18ac41a8611095a 0xa94316882d06a2 0xc86593879c854b))) (q (q (w 0x12c68a84171631 0x20ac0338837054a 0x73c2ef42a580fa 0x131427f8b7301aa) (w 0x345423e8aab0836 0xc94651801886ab 0x1afc506860b0526 0x12c208844d088a)) (q (w 0x164c294841306aa 0xb401282a5028a 0x106c0e7802b003e 0x179c03e841707ae) (w 0x20dc29788330bb6 0xfd6415882700ce 0x1bdc41689490de1 0x20d41fa856302e6))))))) (q (q (q (w 0x104c1aa804b0c56 0x5144198067104e 0x20ac41b82a50a5e 0xe44c6813c87eb) (w 0x11943ac88cb083f 0x202437886bf12d2 0x12c3058327105a 0x13fc413841306aa)) (q (w 0x20cc20d81cf00ce 0x17a4152852f028a 0x20dc2ed85e707ae 0xfd403e882b082e) (w 0xd4455740cb8196 0xd6c22a83518eb2 0x18b446d8835105a 0xd5402586170c56))) (q (q (w 0x104c41b8067054a 0x20b21fac82b104e 0x104c3158835117e 0x1bdc4a484f1904e) (w 0x17441fa856302e6 0x20dc29781450196 0x104c1a840cb854a 0x107a1a8c82d104e)) (w 0x67e0cf810d06b6 0x12c629857d0805 0x19c41582a506aa 0x403906e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,239478555724302879372056982676053456799775627191435274),(11,133605495619799),(12,1425454),(26,133603213631566),(31,72845750544066088493457553),(37,1753174),(38,73450729886136926427529384),(39,71946493676246668789299004826024402958),(45,111611974123661),(51,16711917754),(61,544755279439118145865691332752),(62,1876154),(74,1094477526070411414),(77,11678122127),(78,4464548965583463874585),(81,13097638680886774136866),(87,66498631664601462463430801),(91,1121499123901980838),(95,9150666051479267631279),(96,708186330525489717430808944659),(97,289708195437664667597495754773),(100,56831271399655020895491023859905740834),(101,9187500981285115347090),(102,378348000310943754),(103,8117414157133615882380),(112,1035928528602734689),(119,1982497),(122,86441406191725022686732313),(140,1080966727188471920),(142,864776896872423488),(144,8117553796211801292946),(148,102814740209757),(151,36558171682005433899783182154179158156),(156,455612715245090992391564951686),(161,102261091213341),(162,1094501167785263175),(163,188030850195478),(173,544759510679549847462585991314),(174,1581239),(179,212523165492200682788326650029407069528578917757329434),(180,100059920646177),(181,534845713499545293796850974856),(183,11437274089914821189654),(185,13208963256292542840902),(187,1080969470195408960),(202,85772107784223),(204,8965964399369407094918),(206,10201727009),(207,2776753150629150739168869548309217632859603079),(212,85772108308513),(213,85771571437601),(214,12886179873),(215,299616552525263421529146122272),(217,8080525187430506422427),(220,66498041368780108440174737),(228,1116998273187889209),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,15052993577442286829634),(233,1121523315976298665),(234,279803768576640410459081924622),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,8855139796093801996316),(251,9150449837458353037343),(252,10847144912192706764806),(253,100616656707630),(255,129757540212911),(263,8523413684433464967302),(264,19948862596769502709604358),(265,1035927981128999046),(266,1035927981531652239),(268,123624471422198707850108960),(271,1288162546549448718),(272,277330306866150144393750085666),(287,163830185680906),(289,14027432106),(293,1892382),(298,837765199746654346),(303,8892357563211104788655),(304,436897546729095197),(307,1089991518897528966),(311,13557440685),(314,131951194357894),(317,3288653839),(322,100949475365906288218857486),(323,136901680701521),(324,788223404620783751),(338,16711884986),(339,56831271689372583368178656864042147919),(355,1080969475833340078),(359,168228769128466),(364,1117024664621293736),(365,255044967790932804961032200217),(367,113643491678320666228826199),(369,837769598330101906),(370,1089971177462849682),(371,4908798740426169545816129722810513),(372,132505849667754),(375,36574286124867380379582496),(377,436897546729029661),(378,11142342363015744405542),(387,121508719665298),(390,1089977225112289433),(398,1094475326912929942),(399,1085494515534741673),(400,6862625692417933230105),(409,126458535567499),(414,1094495118525022355),(418,195611453197918226425913270294),(421,105563317608481),(424,61360069732919834497908806),(425,11843318655411645177888),(426,1094495670428696791),(437,13577312602188029632529),(439,1116994424628682904),(440,12987052816778924843040),(442,279807093454649707523289243680),(443,71946493708433412669367604883407241247),(445,19647258389713345988214801),(466,8966135553199758000274),(467,2398346975798534291481),(483,53199119357155448965939336),(484,1017924578943811722),(493,3579060206902842753046),(494,34155733468823776454246414),(496,8486340043504052387855),(506,616567892599319452471604166726),(509,297137347494756763937762803746),(511,117661771554959),(513,136902688063559),(516,133606166192275),(518,1117012018827821193),(522,181424519471114),(526,7084391982655930638369),(530,13245271208861257801798),(531,15369502753),(532,15168053418),(533,1116992773347090489),(534,15200626076826045120544),(537,15168282794),(542,34155069282441684479819793),(545,891425040207164604959716343846),(547,21102972431202087181341646160575147628566088515612),(552,12618523262569463603279),(562,12618009843414642122777),(564,16107839632),(565,195611453197918226425913270297),(567,1121499123834757255),(568,185823102918674),(579,8929210537655118545042),(580,124258371461259),(583,2941281),(584,8412701696994047139994),(585,532377691032703401500782886926),(589,806238351946498182),(591,126458670014677),(593,1094484123408851079),(595,11806758476516061282336),(597,73752592536779443454320793),(604,1121529911972421813),(606,3732409073848838952774638649884808),(619,12323339334091253866510),(622,123314123386405014953541657),(623,1360184397399375886),(624,11806425149669288181789),(632,1504339178364026950),(633,136354006221005),(634,8855473083357954695207),(641,990912328639144075),(645,123314123386407213708361757),(647,136352327729185),(651,255039526444008785631066185753),(653,117659959230487),(654,36574286124867380446691360),(661,2900067),(662,136355885326525),(664,16242229475),(665,16241926264),(668,596756015787733446905841197195),(674,16644964417),(675,11843318655411108053024),(683,869297544030822539),(684,1094477526070321287),(693,14508844018487257410486286),(694,1094501717406695558),(695,1094495670428459155),(696,1085492868750647441),(697,1040432681274515591),(698,1040432681274704047),(704,120410079993939),(705,124258371403944),(706,1117024664621465800),(707,1080992019110232232),(708,1117020816129196200),(709,1117024664621220008),(712,1026919683100868776),(719,1040455771153162409),(720,2398328957002448101393),(721,564557181948514960797456326795),(725,131957301805228),(727,9150404801458388541468),(728,2435204432949642608646),(729,842269899086766219),(730,1020159310901253465836785958944),(734,1035945574924869696),(735,124523823951255790925840416),(736,136353804386393),(738,106394622413788640529014816),(753,120960977617101),(759,136355885498548),(760,126454038577185),(761,136355885252788),(763,279803768576604364068803043350),(764,1116958680366063631),(774,963853889651286094),(775,106115557187614),(777,1094502817254269082),(793,14351864145614343323654),(794,4464580488031405129753),(796,30225064181457168097361938),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,7084391996402779259034),(802,3514655),(803,3547439),(804,750248187656341085507639566350),(805,10551929453568162258958),(806,3514641),(807,3449113),(808,3547417),(809,19948530528354027813552134),(810,747675611052908593),(811,3416349),(812,986403780672577675),(813,3383583),(817,1116998272918749241),(818,1026942225639629000),(819,990912328303599773),(820,7564079388915934544008),(821,3187043),(822,963869287847886934),(823,3186983),(824,31074314865996031844367802333183344671),(826,13208413754460270772294),(828,1089972826730274987),(830,3350827),(831,10551974489564368805902),(833,3481903),(835,34155991687194967395319822),(836,1094495118525128843),(838,102815814008966),(839,36574175471427285001371728),(840,1400655222267117600),(843,3547447),(844,80273610948675),(846,14206428078128464511811598),(850,3547457),(851,26296202859679909463449626),(852,542278793642921171429886263318),(853,896308694488260742),(854,96768432914478),(855,14942313105852063088706),(856,15052993570294320398402),(857,2908499),(858,6774572421017909044438524787998786),(860,80273610948638),(861,549912921612689062071761653171611609776142),(862,869297544366366874),(864,11437373169657520209951),(865,1080988170014261420),(867,73450656243292862095245459),(868,1085468127255675049),(869,1035908187906162790),(870,85767141990461),(871,10551893412126692425745),(872,10551929453568162258970),(874,3514711),(876,133050705985670),(878,1121529913046376658),(881,1094495120403964043),(882,869295894763380881),(884,1080944184179867760),(885,702641815480746012),(888,100949475365906288218857546),(889,2941263),(890,1094499514490601500),(893,1085494518957334697),(894,1094495119531794579),(897,1441218405574549536),(898,1116972981198831736),(900,108202661326189092844003375),(901,1116998272918429726),(902,8338820125312871612444),(903,8966104026351287001223),(904,842269348726972551),(905,3579064710499651502097),(907,1094493471136489619),(908,3579060201952221806617),(912,12886147105),(913,69520097285064840721391698),(914,3416445),(915,134156727279763),(916,279794095952431733781381193750),(917,11142045110595588571147),(918,12885540897),(921,11142342353119804121105),(922,599197134747592859232894181398),(928,16107307089),(931,3579082724898160984081),(937,116010826260627),(938,851282596369686674),(944,846779546430816403),(954,1040437629345456297),(971,102266997989527),(972,26297162157928485549760526),(987,1094477525197996179),(988,116560246309013),(990,819735405792378934),(992,102264380407942),(994,864771402066083904),(996,869298093518168209),(998,80273610948686),(999,842273747243294867),(1000,16309330098),(1002,119856566452358),(1003,23878056036510077672480790),(1004,80273610948704),(1005,7822338331537795268742),(1007,132504708571309),(1009,2454431560583041301546289728946210),(1011,1035946124077547667),(1013,34156139261156903793066016),(1015,74962256293718157952106630),(1016,12987052816778589241376),(1018,16926990841650492131713038),(1019,1040455773166362759),(1020,64684246315537051739750414),(1022,1094495670428213395),(1023,103366643654795),(1024,9150679559526753427591),(1025,9150666051479267909830),(1027,129754184671371),(1032,1035883994690215951),(1044,136353804664921),(1082,842269349196734606),(1083,100059182391311),(1084,1116998272919207993),(1085,103366643605651),(1087,7121285486749087408273),(1097,2398328957001978265617),(1104,1035926881885814886),(1117,1094495118525128851),(1118,1035948325248360595),(1119,12322934001327489499206),(1120,125359158403281),(1121,8892371075658583056529),(1122,3383655),(1123,18777373921610477701906416211834716191),(1124,2629919),(1126,2548015),(1127,8486322025807343861928),(1128,1117019159009239136),(1129,19647258394225192691089440),(1131,2941215),(1132,19647110820264355939139598),(1133,837771247731761298),(1134,3449209),(1135,102816149790862),(1136,118210990121095),(1137,1697919189174255696),(1138,1117012018828288152),(1139,133606233923782),(1140,1026940026482163865),(1141,3383599),(1142,68915671633582329186009230),(1143,299615645461932312132019552281),(1144,36574286124865180886564896),(1145,9187573043827760636039),(1146,2892063),(1148,990912328638849171),(1149,136355885252793),(1150,36573843430029008950460454),(1151,132506319282349),(1152,3481959),(1153,3088695),(1154,131956563468463),(1155,74962256293719262832951494),(1156,1026940026280878283),(1157,10551893420373096783894),(1158,1094475876802961555),(1159,3547423),(1160,102816082608270),(1161,11142297321521979711530),(1162,8855256894083166642233),(1163,71635164107590728847581198),(1164,8412584594056007590023),(1165,11806425149669892284448),(1166,1026919682631098536),(1167,128104850071694),(1168,11475992606),(1169,133605830647955),(1170,1040450275608043655),(1171,12323339334091253866566),(1172,68916815340722098231640220),(1173,1094477525801844870),(1174,11437526296992653131814),(1175,120960977617035),(1176,1040455772226789511),(1177,118211527385238),(1178,8892357563211104788625),(1179,1085470326144606353),(1180,10551785325185745502233),(1181,14508844018487257410519054),(1182,1876178),(1183,19647258394216945615552526),(1184,133052987965608),(1185,3514721),(1186,11843354684208932642848),(1187,3481935),(1188,3514703),(1189,24181431311148993462222862),(1190,3449143),(1191,1292586425543950368),(1192,51684530623402246461054990),(1193,10537361542),(1195,1094495120471548102),(1196,102816284008602),(1197,95662813470735),(1198,3383607),(1199,36574286084320138514333728),(1200,11843201539279130247199),(1201,19647073926779507122053142),(1202,2810167),(1203,10551893412126692392977),(1204,3449175),(1205,2810143),(1206,26599578080260235488083990),(1207,3383639),(1208,118211594469399),(1209,2547999),(1210,15237402448290388369434),(1211,1292563332980850710),(1212,2810191),(1213,118211593429015),(1214,279807093454708262015361998880),(1215,34155991763780352463994912),(1216,1117010367546597430),(1217,2892119),(1218,986391134678147211),(1219,103366643826827),(1220,1589797059895279630),(1221,1080966171660525647),(1223,102816149790886),(1224,129755929600175),(1225,132502896468107),(1226,133606502359210),(1227,19647258394225192422604814),(1228,3383631),(1229,133044061331471),(1230,100616656593031),(1231,133606166642866),(1232,31435871731116696058249230),(1233,23879015370789649801011222),(1234,136905104130220),(1235,26599578080260235488075790),(1236,133605831188693),(1237,1044962120432017583),(1238,279803768244540444497489870862),(1239,29319661219450040407744537),(1240,299615645461855750389538013198),(1241,133605831123122),(1242,66196252509633430609363084),(1243,131956025860177),(1244,134702188167317),(1245,14508844000472858901004302),(1246,54408192786748712834834463),(1247,103366957998188231465033759),(1248,3481969),(1249,1040450275608019079),(1250,72846304000435343800713352),(1251,13557538989),(1252,15680642283243920031792),(1253,842273747780182166),(1254,120406858686539),(1255,842258351797813276),(1256,6494024117452704669832),(1257,8080646800016091431062),(1258,1116998273120780461),(1259,1035947773276839975),(1260,68916704763853643288092822),(1261,65289669010057027776749704),(1262,102816753819802),(1263,16624574905800796888285198),(1264,102816082632846),(1265,13872496542762679066649),(1266,255041945254986797511415685134),(1267,1094498968963309715),(1268,19647258394225192691040270),(1269,986400482137440410),(1270,124526259304324568889884704),(1271,1116976274834137143),(1272,1089975025887764626),(1273,13208332681418425950255),(1274,37887480728195765903539943364824760456),(1275,64986551913254707258335368),(1276,15167873163),(1277,15167774859),(1278,7969961829223347151000),(1279,68916704763853643288092819),(1280,1080949679992610877),(1281,36572404367797585294180384),(1282,62870599741574576577020040),(1283,1099011913835569335),(1284,279803768724178326555694850080),(1285,1094495120404332698),(1286,3449191),(1287,118211594215559),(1288,8412710711340798935190),(1289,255041945181199821217651351566),(1290,810742502202245148),(1291,118761685672083),(1292,945838393240854617),(1293,1932097572630560800),(1294,23879015370781403396653070),(1295,58337054090517623562469515),(1296,1042418959786412277015595376678),(1297,1094477526070509718),(1298,1094477526070542490),(1299,869297544030929050),(1300,93694961005834405492809743),(1301,131948911910927),(1302,100616455241785),(1303,1094495120471548054),(1304,8412683683694915035271),(1305,15089887047995372142626),(1306,1094498968963555482),(1307,12986944727638752886809),(1308,118211594494102),(1309,56826413324833400558870668),(1310,106115422855322),(1311,842269348727021703),(1312,1292581477406097430),(1313,74962256293718159898493070),(1314,1117024664621359281),(1315,16242098315),(1316,1080992019110232231),(1317,120410617782426),(1319,1094498968359362743),(1320,1026919682631073959),(1321,134156727935186),(1322,16926990841650492131688462),(1323,1441187618644819997),(1324,29319698144468883111936022),(1325,299616551934913580619228512281),(1326,1292586425275514912),(1327,29319698112917294823981070),(1328,24181431311140196295327758),(1329,34155069322960886986653713),(1330,68916704768357243251392650),(1331,1099011914909311159),(1332,74962367014717751138255046),(1333,1040449725516931207),(1334,1035946675981140168),(1335,1589814654229102662),(1336,29319698112943136233275424),(1337,1292563883072307222),(1338,29319698112917294823981078),(1339,13577312604388730871887),(1340,8929066404872709161106),(1342,1094477526070411403),(1343,240186664156269352916145717279),(1344,12987052816778052313120),(1346,115459191160925),(1347,1121529911972389045),(1348,116009685147786),(1349,55616491349509745386070151),(1350,100953275899579284265820174),(1351,119861063278730),(1352,4464530948985931104288),(1353,127558852821127),(1354,11806425149670160719904),(1355,66497856833787026402918545),(1356,136355885252797),(1357,14942313113000029519938),(1358,34156139369264188121284678),(1359,119857237680263),(1360,74961887183172657987985472),(1361,96722920708922994317451296),(1362,8486331036855090659496),(1363,30225064149931420949954570),(1364,6936818046012461826182),(1365,118761685926023),(1366,131956563747018),(1368,8080642289268698595479),(1370,1094502268303753416),(1371,869296444452053046),(1372,986391133134307406),(1373,1121523315976364201),(1374,133051376738397),(1376,1094506666350182602),(1377,1117026313418997970),(1378,1103507265045233832),(1379,1017933375103951017),(1380,29319845686895725909377038),(1381,3579082724901046706193),(1382,299615645461932311582196629529),(1383,792729753094414482),(1384,2434166482744992868098160277864488),(1385,297137347494716231541116469282),(1387,34155991687204313848217632),(1388,118211594018951),(1389,931039717331005828323848421448),(1390,119859250946183),(1391,1094507216106086601),(1392,96722920871102612439957536),(1393,29319845686869884500394006),(1394,9150679562278284198098),(1395,133606502359242),(1396,133606166577322),(1397,65289853522512868277403784),(1398,96768768483467),(1399,127008761258150),(1400,132506319544525),(1401,8412584596254762442891),(1403,1589788262728417302),(1404,100949106403997718168084494),(1405,1950157048700657686),(1406,117269494144196338226946082),(1407,122105197422654854925770786),(1408,102816485294234),(1409,7121262966551994310710),(1410,120960977158219),(1411,1080988167128301710),(1412,981884784525697047),(1413,56523665293533434018521103),(1414,1094477526137757862),(1415,1026942225773822109),(1416,55497297295262840561903855236347904066),(1417,986394433816969373),(1418,8560329705972183711912),(1419,1026941125792456904),(1420,1121521666105204940),(1421,8338851670303486361755),(1422,1080963972637270070),(1423,8966158076695654613196),(1424,1121521666105114777),(1425,133605831155925),(1426,990912328638898323),(1428,1040428282691068039),(1429,842273746773524627),(1430,75263602025646816876478609),(1431,1967611635298214628990811881299983),(1432,1094478076094898349),(1433,8486322025807343886504),(1434,100059182276625),(1435,130306826453197),(1436,8412701700842472407194),(1437,1094478076094898330),(1438,103366643802266),(1439,8707655931444491026493),(1440,133606166700245),(1441,120960977551507),(1442,7121285486749087408281),(1443,1094478076094881962),(1444,1017933376177651850),(1445,1017933375103950986),(1446,100059182276633),(1447,1094478076094660755),(1448,7121294492848293650486),(1449,1094498968694907027),(1450,601707171482019217629267410998),(1451,1121529913046163637),(1452,981886983751221391),(1453,103366643761299),(1454,34154552733070276633559054),(1455,12886081569),(1456,11843201538727830872090),(1457,8006855301971831169081),(1458,124259512213643),(1459,972895730300936330),(1460,571996609764109550677930729494),(1461,114912589840528),(1462,1040455772025577647),(1463,475403131077349805912721063968),(1464,6899861497567674359823),(1465,98416425255046),(1466,8966135548799832473746),(1467,1035946125889290383),(1468,1035946125889290374),(1470,1094498968963571890),(1471,1094498968963571893),(1472,10537361547),(1473,73450582456316567458594962),(1474,2435226950947779461126),(1475,55617266144289887205113992),(1476,8412526041763293757582),(1477,571996609764109550677863374870),(1478,11142297321521979711502),(1480,968374537145409671),(1481,128107534688406),(1482,7121285486748886106257),(1483,1080988167933608090),(1484,127008760782983),(1485,1040450275608436886),(1486,9150666030035837517881),(1487,1040455769877831815),(1488,534854175943384603354314457224),(1489,1035927976296177703),(1490,6644391979),(1491,1121528813870399654),(1492,569510453225519528251844984854),(1493,102266662387880),(1494,9664061455),(1495,12322888959833724805134),(1496,166029410197518),(1497,118761685377159),(1498,12617969311018801094687),(1499,62871706577752443885592712),(1500,1117026313418735794),(1501,113648177664727395913367582),(1502,1585320401054203933),(1503,132506319167658),(1504,62871226962395530910769183),(1505,16240730127),(1506,12322934001327489499150),(1507,105557411618831),(1508,1089968428347293712),(1509,1117018063994454184),(1510,8412584591307564245127),(1511,8929093425371431690386),(1512,68915892971992665942253714),(1513,102265051635847),(1514,8412526042313250930856),(1515,98967590600734),(1516,106115422871725),(1517,846779546095444141),(1518,56826413414915840278855710),(1519,702640713217220636),(1520,864790096045736000),(1521,131956563386538),(1522,824256600088977543),(1523,1117026313418776754),(1524,1116998273120755879),(1525,65288783476248604570755222),(1526,133606166544550),(1527,702623670786990108),(1528,133606233923750),(1529,102816753819818),(1530,101716571013289),(1531,995415378779332754),(1532,65289410570967669760229511),(1533,842269349196808334),(1534,131947905556497),(1535,9150287705671201398812),(1536,126457192980614),(1537,9150634525731381903510),(1538,56825306493165181198278796),(1539,8966153565944704819334),(1540,564565645203929936007949082760),(1541,119857237205085),(1542,819711762869313590),(1543,435806883542358030672054009992),(1544,14631305249),(1545,102816753819823),(1546,127008962789590),(1547,1098993770685677632),(1548,14631010397),(1549,103366643802259),(1550,7969961829223346929810),(1551,792729753027223687),(1552,56523923687580200839815198),(1553,108202698242195238399959087),(1554,96768768532615),(1555,119860794843274),(1556,986394433817034909),(1557,31133086873891927057096778),(1558,132506319184045),(1559,120960977182859),(1560,1884256),(1561,1022435325195247754),(1562,12987016787981905813536),(1563,65289410719586457463455889),(1564,26599578134329822517215302),(1565,34155733432787282182799377),(1566,1364638521352568854),(1567,842259452384034912),(1568,990912328639144093),(1569,133606166700233),(1570,102265050898493),(1571,126449676247070),(1572,62870046285209169762017416),(1573,1094475325906272403),(1574,73450656274820259852648602),(1575,9150666051479267508390),(1576,96768768712870),(1577,126456320155719),(1578,237711087120873281262524293145),(1579,9150454359204419666040),(1580,12618036865563303231567),(1581,131956563345578),(1582,9150620994039631102016),(1583,8412584591307564245134),(1584,1116991675178483832),(1585,103366643810479),(1586,981870491076845706),(1587,1089977225380847784),(1588,26297162157915291007500302),(1589,26297162157928486757777430),(1590,12987597761130265280544),(1591,8412701705241055862938),(1592,1080994217864962218),(1593,124806650757288),(1594,8412557571359201657000),(1595,1035933474257379361),(1596,1855536378965262368),(1597,133050571563089),(1598,819684821075894287),(1599,68916852234211894783967389),(1600,13872496542763753201720),(1601,111063225196653),(1602,1099011914909573335),(1603,1094495120471548039),(1604,990912328102273181),(1605,55616823422429918951276689),(1606,120410617634955),(1607,1085463728873414798),(1608,1080990361923018823),(1609,66800826302568819349110920),(1610,1094478076094898346),(1611,9187505471138766872729),(1612,1094477526137757831),(1613,68915671629080378624761991),(1614,842273747444818089),(1615,1035927976699158551),(1616,63173938086708093874684044),(1620,1072128614883190179116829851662),(1622,7084207325725359611937),(1623,1040432681274720431),(1624,279803768724178321057532600345),(1625,1693419986586632248),(1626,1040437628540108969),(1627,8080516174183870578843),(1628,113643491624268673533354039),(1629,1094495120404078731),(1631,10470162465),(1632,846779546028318867),(1633,13208332681419566997542),(1634,1085463728873414795),(1635,133050571432017),(1637,1035927975088218151),(1639,1085463728604979342),(1640,1094478076094881946),(1641,98967590600800),(1643,12987597761130264789021),(1644,69518842685763405895426071),(1645,2744631),(1646,16926990787607296603275286),(1647,8966144560948835467414),(1648,1094495120404390089),(1649,279803768724178316658479456278),(1650,12322780866295170981919),(1651,100949106358957323512569887),(1652,11437373169657520111647),(1653,7969961829223145488518),(1654,6442835983),(1656,1094498968963342483),(1657,11143175519600959127590),(1658,851283145185796126),(1659,11843318655411913613344),(1660,1116998272918601785),(1662,1094498966815842487),(1663,1089988765688799321),(1664,1116978479696125980),(1665,1121498023584800798),(1667,93698687838172068329078806),(1668,124259512311947),(1669,131947905556510),(1670,1117026308049682566),(1671,1026919682966642856),(1672,837755299107708959),(1673,1855536378696826912),(1674,1094495670428688586),(1676,12482633743),(1677,127008827998236),(1678,9150548929847785488473),(1680,71633024244758429632692294),(1681,79171347398689),(1683,102815478431790),(1684,986399930166952070),(1685,4381530368342877960578152063369350),(1686,73450656103665879947215002),(1687,8966158069546815512711),(1688,83569393803297),(1689,981890834323800221),(1691,12886425633),(1692,1022419930287661190),(1695,106115355123793),(1696,1116994972370608217),(1697,133606166577325),(1698,255042247670909137507758366745),(1699,7121285482350571135129),(1700,1080949679992873053),(1701,24181431311140196295327761),(1702,121509793718447),(1704,10551749296938616569873),(1705,129757540466897),(1706,1117026313419038930),(1707,8966198604143491702938),(1708,1585388571379499040),(1709,2398324453952576544793),(1711,34155991687204313848209440),(1712,10551929459065653248025),(1713,10551893420373029634070),(1714,72845344589573134576918664),(1715,869297543829495962),(1717,1504313881341321230),(1719,15237366406848918536209),(1720,34154552728566677006180377),(1721,1089987120515678387),(1722,12987016787981905428497),(1723,12987016787981637378080),(1724,123314123386405015691821122),(1725,8080642294215360282803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d4416845506a1 0x67c201862b06a3 0xf5c2f481cd02ba 0x1b742eb85df16ea) (w 0xd54025807d0196 0x106c20b8837054a 0x20ac03384ff104e 0x1d6438c882c8197)) (q (w 0x1e740a083550096 0x32c491852f028a 0xa94415806709fe 0xd6c486419f906e) (w 0x67e41b80cb033e 0x20d441681ad1359 0x104c315862d07c2 0x1e744048105104e))) (q (q (w 0x20ac15283550096 0x164c0cf883700ce 0x1c3fe89230a5e 0x20dc03384ff0196) (w 0x18b41a840cb9056 0xa941aa804b0c56 0xf5c201882700ce 0x105c41b80cb08f2)) (q (w 0xfd20cfc82b00fa 0x7b42e9854f0ac6 0x15cc19483271066 0x1e74082880906b6) (w 0x25a450684b701da 0x18ac27882750d7e 0x19c15283550096 0x100c241846d0836)))) (q (q (q (w 0x20dc065847907ae 0x67c415807d082e 0x67e082879c8197 0xc821a8ccdb19d1) (w 0xd54025882d050e 0x20dc033882b054a 0x82c0e542878eb2 0x2b044fc8b1b0ac2)) (q (w 0x14bc473857715d2 0x14045a181450643 0xa1c1ec80cb028b 0x20dc033882b054a) (w 0xa941ec8144850f 0x32c41b80671056 0x17a417e85d8828b 0x8c016813b1756))) (q (q (w 0xf240e58c9703a6 0x350c574832113f2 0xa9403e88370a5e 0x20ac5a18501050e) (w 0x26920e9c0670196 0x414634432184d6 0x185a1f0c79d1a32 0x20dc5d585870bd2)) (q (w 0x281439c43f5854a 0x4f2201c07f0106 0x100c63480ed02d6 0xfd401b879d02ae) (w 0xf2c21c8af10882 0xf241358321192e 0xd54025807d0b2a 0x5141438837054a))))) (q (q (q (q (w 0x11b428081411686 0x20ac03380cb09fa 0x11220b5c1d3104e 0x11540b9807f0de6) (w 0x185c4168563123e 0x18ac1b28255106a 0xa1c152883703be 0xf0445f4255828a)) (q (w 0x109426689490d6a 0x5cc39183f10dee 0x158c2c3883508aa 0x20bc30b862b105a) (w 0x51415283550096 0x14a40e9882708da 0x19c06584fd0b9e 0x620b9c8371056))) (q (q (w 0x325c404824507c2 0x173c12a817306b6 0xd54025807d02d6 0x5141438837054a) (w 0x13f423685010282 0x209c41580670196 0x108c1e086b482d7 0x67c25b4245888a)) (q (w 0xa941aa804b0daa 0x32c27e846d028a 0x2024415883700ce 0x2b3a0cfc28706b6) (w 0x1bdc384801904de 0xd6c5d58809033e 0xd54025817306be 0x2d0c2808287054a)))) (q (q (q (w 0x14a40e98833104e 0x20dc41580670196 0x166422a8d20833f 0x20d430b882d0ac6) (w 0x173c0cf862b06ca 0xa1c15288370a52 0x19c06584fd028a 0x74c41988271056)) (q (w 0x1f04065816b0b36 0x19c065882b1686 0xd7c0b9859a82d7 0x14040b58063050e) (w 0x67e065882b00ce 0x14040b580630b35 0x95641580cb00ce 0xf8400c826f0519))) (q (q (w 0x5cc1ad88090426 0x1f40cf800d04aa 0x20dc15283550096 0x11b40a08145050e) (w 0x18c00281d309fa 0x19c280816b00ba 0x34aa0a2c0cb1056 0x185c1158237064a)) (q (w 0x166c1b285cf0baa 0x18c0a281e101d6 0x11e40b58005185e 0xd5428084fd1686) (w 0x20dc033882b054a 0x327a031c2870196 0x12cc2588bb5181a 0x3162033c4b1188e)))))) (q (q (q (q (q (w 0x20e2065cd771306 0x114c0e8414580c6 0x1ed20b5c5230a4e 0x59a0b9c7510692) (w 0x321c025416787f2 0x2f5a0cfc4cb09a6 0x4d20e9c2ad0566 0x35c068837317ea)) (q (w 0x95630787c88457 0x308420e822b12b1 0x95401d88df0132 0x318c3d4819303a6) (w 0xe540d4422b83a6 0x223a135c7a90e42 0x74c0a8837d05ae 0x9e44908c63167a))) (q (q (w 0x1ea2135c26b03a7 0x9ae13582878352 0xa361de835d17b9 0xa341c8839317ad) (w 0x8aa12ac2b704aa 0x6b2115c26b03c2 0x9560c9826b04aa 0x74a135c0e31475)) (q (w 0x74e115825519ea 0x8ae04c8033078d 0x95604282a31425 0xa3609e8303026d) (w 0x1df2152c07f1615 0xcfc1a4877902ba 0x9c41348c948607 0x9c62a383ae84d3)))) (q (q (q (w 0x301a190ca0b002d 0xc0c3a74373800e 0x88c10d854c8607 0x2a6c31186ba8437) (w 0x35d40b180a487c3 0x29622f864d1286 0x13120b1c59f189d 0x2bba1f8c47509ce)) (q (w 0x14bc1f18c4316ce 0x26cc5918cea87eb 0x94417443f988ea 0x11fc1f183d70f8a) (w 0x131426389c308e6 0x43c3e24251908e 0xa545e044038216 0x132c4ab883e883f))) (q (q (w 0x19844a38a5f175e 0x11f456c4425831a 0xdc4315884e8873 0x18a224c4fd0a0e) (w 0x134c405884f1446 0x11242368c590f32 0x26400c8ce70826 0x10940bb84570e76)) (q (w 0x196c4b489470db6 0x1fc0c6865f0cc2 0x212441f879f004a 0x210421c85bd107a) (w 0x1096013802917da 0x202c224ca231045 0x12bc29144538f32 0x266448786db031e))))) (q (q (q (q (w 0x104c283844b0d8a 0x12be236850509fe 0x1fc212814108a6 0x20f441f879f004a) (w 0x2fb442084390b7a 0x109642180270052 0x33a463580511709 0x4140fa846d0322)) (q (w 0x15640a8880b0a0a 0x251c22584131046 0x1b5c369890f0d2e 0x20fc009883b00fe) (w 0xcb41a840138872 0x132c28f813d175e 0x202c08281f5096a 0x16f400c80130892))) (q (q (w 0x6b43908099107a 0x10940c9884316be 0x1e7c4208439107e 0x740148bed1092) (w 0x4e03f8025004e 0x64602e814b0f89 0x208c1a8c92b12b1 0x184212c013013e)) (q (w 0x112600981910a0a 0x7d4226841f0501 0x191c4a38019175e 0x1b5c3698097007a) (w 0x1e6425b8b5f0e42 0x15602a807f020a 0x202c5508a7d00c5 0x4c41e85bd00aa)))) (q (q (q (w 0x210c2a184ad0f3e 0x120c3e280610922 0x211c0c8844908da 0x6b43cc40558026) (w 0x16f44118a251016 0x17c030850508da 0x150c256879f00fe 0x208a02ac42500aa)) (q (w 0x15402e87c502a6 0x3b404a40558026 0x17e325818f1016 0x120c2ef82e11045) (w 0x212429789fb0f8a 0x337a02ac01300aa 0x2df43e280d70812 0x4c423852f13f6))) (q (q (w 0x2dda0c8c055107e 0x4c02e87c501aa 0x64402a883f08fa 0x138c1a5851c8323) (w 0x178442788791086 0x1b1c3ad85db00c6 0x1f142018b7306a2 0x13fc0308507013e)) (q (w 0x11f40c88cdf1416 0x4c4238055107e 0x1561c88cd08027 0x166a04fc391168d) (w 0xf5a0c8c595122e 0x6b21a5cb411886 0x13f220fc4ff02a2 0x11f42338b6b086e))))))) (q (q (q (q (q (q (w 0x824550442599c2 0x1fc4058291040e 0x1b9c4878a5f0da2 0x112642784d30a4e) (w 0x202c08289671079 0x1b9c48782910412 0x26aa229c4d30a4e 0x1fc325880b07fe)) (q (w 0x1b9c48784ad08a6 0xffe22684d30a4e 0x1b6c4cc8baf1079 0x212442784d30a4e) (w 0x114c041883c88a7 0x11343cf8b5f07fe 0x213c42185c70b96 0x305a1ffc73b0c56))) (q (q (w 0x2f545f48305092e 0xfac09a8031026e 0x307c61280990456 0x39c4238b290066) (w 0x11ec5878b248457 0x211c2b881ad1082 0x1f12233c3ff08c6 0x1c841158467100e)) (q (w 0x170c2e58193035a 0x15c4231862b095a 0x2132115c84707fe 0x11240a0882306a2) (w 0x18ac11588070f3e 0x11342e585c31086 0x16f4597845288c7 0x8ac22484631652)))) (q (q (q (w 0x12b426983ff0f3e 0x213c42185cb089a 0x11cc507422b8c56 0xffe04c82911082) (w 0x127c5bc88f91081 0x267c426444988ee 0xd2c426445396e6 0x946423845304a2)) (q (w 0x9446138ae71099 0xffc3e284770892 0x20fc2e185cb100e 0x118442385710456) (w 0x2104212884c84a3 0x8ac41f825107ff 0x213423c841e8457 0x6b442085131046))) (q (q (w 0x9465af88470ae2 0x243c411805f1099 0x1c4c02fc6e70282 0x20fa20fc4d30a4e) (w 0x113441e841f07fe 0x944315884f1086 0x8ac00c873b0102 0x138c68943ff8f3e)) (q (w 0x3b4485875b0cb6 0x11cc64684930806 0x100e42788411046 0x134c293805f14bd) (w 0x1e7c5e38403107e 0x9441ff8571107a 0x210c427822b0032 0x17e22688470c56))))) (q (q (q (q (w 0x8ae14f8081009d 0x12c2128c497026d 0x1fc444b43ff89a6 0x2262201c87d1166) (w 0x30ea20fc7b1034e 0xa5459f442588be 0x2e1a224c3af0756 0x12741284453869a)) (q (w 0x37406c809484a3 0x36616e8a4f074a 0x311400c829517b5 0xeac55183af070e) (w 0x117e16e8790874b 0x6455281ad088d 0xe140f081e5049a 0x1df42fa878b0c82))) (q (q (w 0x117c4c380b70c5a 0x4a45f78ae2888f 0x111c0a0841d139e 0x18ac3c787870c5a) (w 0x117c193802b01da 0x2a1c3c84129816e 0x2a243e7887b0742 0xc9c01581290dd6)) (q (w 0x4a631680b708be 0x1dea20ec62d0359 0x30d43c041298252 0x117e4ac8018888f) (w 0x141c605856f0f21 0x2a5422f44618f0e 0x18ac3c7837f070e 0x1e42231c62d0efa)))) (q (q (q (w 0x1b9c35284631256 0x1c3c384610a4a 0x11863bd862d035a 0x18ac231cbef0f1d) (w 0x118623084678f0e 0x1dec23081530f09 0x1e1423e879088c3 0x82c5f6879088ef)) (q (w 0x338c1ed83e08927 0x1e243b88093020a 0x1de43c3877f0ee6 0x1df4315878f0252) (w 0x124c00c43e18c5a 0x18b43c081ad07c2 0x11dc3c184610dd6 0x111458885248927))) (q (q (w 0x1b4c4b789470db6 0x13442668105096e 0x1e240d680cb0ee2 0x11541ef846d0efe) (w 0x1de4316862b0f1e 0x11dc3c187870252 0x124e249878d0f02 0x1c4400c83e10f01)) (q (w 0x11dc3c1877b035a 0x11843758493005e 0x6fc09e43e18c5a 0xf840f589af0e9e) (w 0x124c1ec802d0046 0x18b43be87870c56 0x118437581290ef2 0x1dc20dfc4770f06)))))) (q (q (q (q (q (w 0x149c36d896f176a 0x1e0c0df84cb08ce 0x4a43bc846d08ee 0x6fe3168787035a) (w 0x1e0c3c68baf0f01 0x1fc0138ad90abe 0xc5c0f6865487c3 0x1e0c19b80f9075e)) (q (w 0x1e3c27784e50e9e 0x6b409487790c56 0x1462233c62d0efa 0x1c2415380191a9a) (w 0x1d3c3948018854f 0x1324276870f01da 0xb343c682a70096 0x175c2ed8a530a52))) (q (q (w 0x119c3c087850f22 0x26644b788c507c2 0x1b9c36d86a50d2e 0x132c30886090a4e) (w 0x1dec3bc862b0f1e 0x118437581ad0252 0x6fc31687870efa 0x35344ad8770854f)) (q (w 0x1bc420984fd0a32 0x18ac3c78787175e 0x181c52943e18f0a 0x1e441f0878d11ce) (w 0x504368877087c3 0x2a7223bca8508cf 0x19541ef897f0c3e 0x14a42b18a490f1a)))) (q (q (q (w 0x179c36e861714a6 0x1e1c3be81ad079a 0x18ac3c787910c5a 0x11843758aab0f06) (w 0x11dc2924493837e 0x1b144cc890f0db6 0x1de424983e108ef 0x1e1c0d6877b0252)) (q (w 0xa9c55587830c5a 0xf860df84610dd6 0x1e0223bc4770f0d 0x346c5cc43e187c2) (w 0x1fc3c08baf0f1a 0x2aac3c1847707c2 0x6b40948779054e 0x6fc31684610dd6))) (q (q (w 0x3ac25c8790854f 0xb40df813b0926 0x9c419b874f0046 0xa9c014802f0caa) (w 0x18ac3c786eb035a 0x1de43c3877b08c2 0x6fe316877d0252 0x13b41f58bf10f21)) (q (w 0x1d3c0df86110802 0xbc32a8271066e 0x1bac0d682a70052 0x1e1c230862b0f1e) (w 0x18b43be81290ef2 0x1e3c3c38bef0f02 0x2ba419941298c56 0x1dec3c8878504a6))))) (q (q (q (q (w 0x141c2808c0a837f 0x302c23e8a8484e3 0xf8620d8784854f 0xa8435643eb8252) (w 0xfac0df4461852a 0x16cc39741298252 0xa5415480190ef6 0x18ac3c783af1546)) (q (w 0x4a4196862d0efa 0x1a8c4a1844687d7 0x1e3c3c3841d07d6 0x304c09443eb8c56) (w 0x1e0421e872e888f 0xd9c079822d183e 0x1df4315878f0ef2 0x1d3c094832d0c5a))) (q (q (w 0x1e0467b83a486cf 0x1e1c1ac843d942a 0x18b43be862b0f1e 0x10f223bc129065a) (w 0x1e1c23b836706ca 0xcb43be862b0f1e 0x18b40d684470252 0x271c66043658ee2)) (q (w 0xd9e1f583650dd6 0x1bac1b383a11835 0xfac316844706ca 0x1e1c504878086cb) (w 0x18b43be8129065a 0x18ac3c783650032 0xd963bd862d035a 0x1a6c32d82a50319)))) (q (q (q (w 0xd640048781074a 0x1df4315878b069e 0x504094832d0c5a 0x55c3b886eb083a) (w 0x1e1c60585011686 0x1e0a152c3650a0e 0xeac68a869b12ea 0xa943bc86230f22)) (q (w 0xcb4316877d0ee2 0x302c28081410252 0x10741b285070f0e 0x1dc43678780854b) (w 0xaa41d7869b0cb6 0x10740df82a50e5e 0x141c60585010282 0x18ac3c7878706ca))) (q (q (w 0x4a4196862d0efa 0x23b41138a14854b 0x24c00c844710ea 0x298c530872f00fe) (w 0x18ac3c7878b0f02 0xa943b884130252 0x18ac3c7878717de 0x26645b88bc486cb)) (q (w 0x28541d2869b0f02 0x1e3c3c383590636 0x104c196877d0c56 0x5044ee8641054a) (w 0x18b4094841d06ca 0xa9c29242a58ee2 0x12c50b82e508c6 0x1a8c4ae89430d82)))))))) (q (q (q (q (q (q (q (w 0xcb43c3862b0d36 0x277432082cd0c2a 0x4a420e83650282 0xa943bc87710c5a) (w 0x641c38c62854b 0xebc55183ab052a 0x1df4315841d054a 0x1dec094832d0c5a)) (q (w 0x6fe1f081be8253 0x1572152caab0095 0x82c5cc82910b92 0x120c51a8ac2854f) (w 0x4a43c2831b9246 0xfcc10c81d086cb 0x11b416684b1125a 0x1dfc3c48a8506fe))) (q (q (w 0x4a43c9878709a6 0x243c34b896f08ce 0x1c7c38a83870d4a 0xbbc301895f11e2) (w 0x6b440087790b5e 0x6fc1b286eb0efa 0x1e4c3c384d30c5e 0x1c320e8c77b0252)) (q (w 0x32e40f6854907b2 0x25bc46e892d0962 0x1df434d869f12ba 0x1e4c3c384d30c5e) (w 0xfdc11042198252 0x24b42588cb90a92 0x1b7c34b896f11ba 0x189429186e70db6)))) (q (q (q (w 0x8641d583af071a 0x1dec40087790b5e 0x17642eb82cd08da 0x134c0e885e10bca) (w 0x16b409487930ee6 0x1bac3be8787035a 0x74631781bf06ca 0x1e1210ccd551555)) (q (w 0xe9610c836788fa 0x12c0df83650dd6 0x1dea0e8c12903a2 0x4a419685af1932) (w 0xf860df83650dd6 0x118c2b18d5f0031 0x4a4106855d017e 0xe8c3c381ad0f1e))) (q (q (w 0x1dec2f08a6687d7 0x1e4c1f5878d1902 0x23740e8878f0252 0x1bac0d683ab0d3e) (w 0xf841d181bf06ca 0x1ddc5d9891087d7 0x7b40fa84cb0096 0x1dec51086051972)) (q (w 0x7443c787930aca 0x6b41d5869f11ba 0x6fc1b286eb0f0e 0xfac3bc83e10746) (w 0x249402543eb8252 0x149c2658d0109a6 0x250c1f5878d08c6 0x1e1c0d683ab0d46))))) (q (q (q (q (w 0xd9437581290f26 0xf841d181d1037e 0xfae0158b9e87c3 0x2b5a1f9c295131d) (w 0x200462242a98552 0x6fc1b286eb0252 0x159415443e187c2 0x2643c6872f03d6)) (q (w 0x1e3c09487931732 0x7ae1d18787035a 0x6b42d7846315ad 0x1e3c2b283a30f0e) (w 0x1dea154c1290f26 0x7ac154829511be 0x74409483e10b5e 0xfde0df83650dd6))) (q (q (w 0x1e34105c20b1485 0xd9437581eb07ee 0xf842d781d1037e 0x2e6410541eb8252) (w 0x178419681ae8417 0x6b43bd8a671932 0x4a43c985650552 0xa840df83650dd6)) (q (w 0x1e3c1d181eb0032 0x58c19441af83a2 0x8d46274163841a 0x2fa45f3420d8aba) (w 0xc2c2ec420d841a 0x1d3c09d80eb0f72 0x270c2b187830c6a 0x241c401855b079a)))) (q (q (q (w 0x1e2c0f68021005e 0x58c10687790f26 0xe8c0d7878d07d6 0x6fc1b286eb03a2) (w 0x303c397420d8252 0x270448d836b0326 0xaa638f871b0d4a 0x1e0c1548cb90f0d)) (q (w 0x158c0ef82310f02 0x1574627802307d2 0x1de42d7820d0ac2 0x1e345cc83eb02c6) (w 0x1e4c0f58019035e 0x6fc1b286eb0252 0x355a0b1c1d10f1e 0x1e141718379189a))) (q (q (w 0x7840ef8bb918b6 0x1e2c01783e7189e 0x1bac0b1877d02ba 0x74409481bf06ca) (w 0x64c08285f6835f 0x134c3a78ba10ee2 0x7b43c186350f02 0x200c2b083cd1726)) (q (w 0x1e2c2b181af120e 0x1e1c1f5878f0f26 0x1bac0e8820b0eee 0x1de409481bf06ca) (w 0x2a4c0b1877d02ba 0x58e0df83650dd6 0x1dec0fa89110eed 0x6be36989010a9e)))))) (q (q (q (q (q (w 0x23ba0f5c3a50095 0x43c181874f0352 0x1e3c094879308c6 0xf7c0d784b4841b) (w 0x1e4c2b284d30f02 0x83402541af8252 0x1e3c01880ed035e 0x187c47182de8063)) (q (w 0x1e342b2868f0c36 0x4a43c984d30f1e 0x1e1a106cbef035f 0x58c5f781eb035e) (w 0x6fc1b286eb0252 0x58e3c381d10f1e 0x2fbc2b081af03d5 0x1e1c0b180230042))) (q (q (w 0xd9437581d10f1e 0x13220b1c1bf0252 0x10320e8c01f06ce 0x130408587270942) (w 0x744375848106e6 0x30020e8c1bf0252 0x162a0e8c1d10046 0x58a0f5c40f046e)) (q (w 0x7460e882378a5e 0x8411480e10425 0x7ac2af81ae8553 0x8401185ad17de) (w 0x16ba171c1290f06 0xd96094832d0652 0x7c1b5ca230ef5 0x24443bd43a58042)))) (q (q (q (w 0x1c54659837087c3 0x1c2437b88c51286 0x1de41f087770f02 0x1e0c269801d074a) (w 0xd940d681290f26 0xb8c3c7862f0efa 0x58c29481d10f0e 0x58c37a8021003e)) (q (w 0xebc514864a803b 0x7e352890f0d2e 0x180c171c4d30f0d 0xd9609487830f26) (w 0xc9408482330089 0xd9438f801f0ef2 0x35c39385e1035a 0x7437581d10f06))) (q (q (w 0x1163be8771037e 0x6b41b2801f0e3d 0xc963b8877d0f06 0x1dc43be81ad003d) (w 0x1b5c1718bb486cb 0x1e4c2ed846d06ca 0x17843c187710252 0xdc2171c1d1064a)) (q (w 0x250c3c381ad150a 0x36c06f86c10d2a 0x312c3bc82e3059a 0x4a43c98771008a) (w 0x7437581d10f06 0x8343c34045837e 0x8dc022862f0f1e 0x1e12022c1d10f06))))) (q (q (q (q (w 0xf341e585190ade 0x7402281bf0dd6 0x14bc15440458ef6 0x58c3c980450f0e) (w 0x14bc10640458252 0x1e3c0e8878302c6 0x16bc3be87870c5e 0x1bac3c98303121a)) (q (w 0x4a419681bf003a 0x132c347401d808a 0x1bac2838c87008b 0x4a43c986fd1a2a) (w 0x7463c2877b037e 0x7d418183d911f9 0x1ddc26588e90062 0x1c3c6438439141e))) (q (q (w 0x1de400e87930f16 0x1e34094863102ba 0xc623e81630a5e 0x105c018833d0dd5) (w 0x1dec3c281d10b26 0x1e4c3c68565037e 0x14bc0d7804b0252 0x16b43c0845502c6)) (q (w 0x1c5c02540318f0e 0x1e4c26584d317fe 0xb743bd41af8252 0x8ec32d89ec83a3) (w 0x1dc40498671031a 0x1dec01a80950282 0x1ddc0e88327065a 0x6b41b581ed040e)))) (q (q (q (w 0xc43c7862f0efa 0x1e3416d877683a3 0x1dec01a852f1222 0x1e0c3a78d010ee2) (w 0x30cc0158025021a 0x1e1c0b1812903a2 0x14bc07041d1837e 0x58c094879303a2)) (q (w 0x18bc0d641d18f0e 0x3112106c0310f1e 0x257c2838c190ade 0x3742ed85e10a3a) (w 0x16bc3c38793035e 0x18bc3be812903a2 0xdf211bc0310f1e 0x30641c384fd0b26))) (q (q (w 0x1e4c28e895f0a0e 0x7442d7878702c6 0x1e3c317877d0252 0xaa62ed85e10062) (w 0xa9626584d30549 0xa944af82a91889 0x1e1c3c985db0bc2 0x1df409481d10b5e)) (q (w 0xb8e018878f0c5e 0x1e0c00f86d71769 0x1de43c2847d0ee2 0x1df409481d10b5e) (w 0x11b4018878f0c5e 0x134c1b3804a8607 0x1bac1718303064b 0x6fc3c38793046e))))))) (q (q (q (q (q (q (w 0x1e4a11bc20d0252 0xc960948787064a 0x250c291859304e1 0xdfc1c383ab0d46) (w 0x16bc3c38163070a 0x18bc3be812903a2 0xc943bd80310f1e 0x1472138c237041a)) (q (w 0x2a142f086eb035e 0x8dc13885db05c6 0x16bc3c381bf0f26 0x18bc3be812903a2) (w 0x8de10680310f1e 0x148c373801f0ee1 0x7442d78779150a 0x2864106862f0efa))) (q (q (w 0x1e1c0b182370baa 0x4a43c980310f1e 0x1a9430e83aa84e3 0x148c28e82e38dce) (w 0x5043538770864b 0x7442d7877904e2 0xb34106862f0efa 0x4a4018878f046e)) (q (w 0x6f449a80b884e3 0x23a416b844d17be 0x1e0420b877b14e2 0x36c20986eb15b2) (w 0x141c60c8a8509fa 0x18bc0df801d0f16 0x1e3c3c38a19041a 0x131409487930062)))) (q (q (q (w 0x9c402584c907b2 0xc940b182370baa 0x83411b85d51432 0x16bc3c381630f26) (w 0x18bc3be812903a2 0xc9200ec0310f1e 0xc540d6895d0b7e 0x1de43c38793059a)) (q (w 0x1df409481d10b5e 0x3b4018878f0c5e 0x1a942da4163803a 0xaa211bc6d712de) (w 0x18bc3be8c450606 0x9c60b180310f1e 0x8dc23e84b30f05 0x11b400e80ed1832))) (q (q (w 0x9c44af85e10bb6 0x4a40e885af0f26 0xc43c7862f0efa 0x1a8c4a1852302c6) (w 0x16bc3c382710756 0x18bc3be812903a2 0x1baa018c0310f1e 0x2ffc0d7804b021e)) (q (w 0x74106803109a6 0x6fc09487930f0e 0xc61a9891a803b 0x165a00ec01d0f21) (w 0x31cc5d3412998e2 0x27c298416394a2 0x237c15c8c5f160e 0x18d444e41af849e))))) (q (q (q (q (w 0x27220dfc8150eca 0x1b3c6a586610826 0x1e440cb887118f6 0x50444781510f66) (w 0xadc5e4824f0702 0x1dd46338c63052a 0x241429888b50746 0x141c2098aca83a3)) (q (w 0x226c44784ff0a0a 0x37c06d87b310e2 0x18bc45a420d8e96 0xaa619f853284e3) (w 0xb9a181ca3d0619 0xb9e0dd8303172a 0x226c45a8cb110e1 0xb0443f862f150a))) (q (q (w 0x57440f8b951282 0x19fc44d43038eda 0x1a5432288710126 0x3cc181832d062a) (w 0xc0e0ae881f0eda 0x64c154899b0fe9 0x834173876d0606 0x35c16a80df01a2)) (q (w 0x57440f880501b6 0x1cd2068c7b3059a 0x226c45a88b909c6 0x3cc317862d01de) (w 0x15aa106c15d103e 0x57453c823b1336 0x1ecc10688048553 0x24ec0528684841b)))) (q (q (q (w 0x29604082a30e66 0x1e4453c823b04e2 0x5740dd81b70e96 0x1b62138c0ef0f66) (w 0xaa412980ed1516 0xa543178a790592 0x226c0778271077a 0x1ecc402820d0eda)) (q (w 0xbe40f281e113e2 0x57406882e505fa 0x9c64cd818c841b 0xb40158a450abd) (w 0xb60198135027e 0x3cc49c833f14e5 0x14c4016876d0553 0xeec1648be31172))) (q (q (w 0xb3440f862f0c5a 0xbe40f281e10f66 0x57406882e505fa 0x1e4413383790282) (w 0xb6106888f02a2 0x1d2c6a888f51ae9 0x1444154876d0376 0x18b444d88b51172)) (q (w 0x3bc01683bd0c5e 0x50444781510f22 0x27c417282f9041a 0x201416687b301a2) (w 0x22d2016c15d103e 0x18bc077889b19ae 0x223a068c65b0db6 0xb41ca837f02a2)))))) (q (q (q (q (q (w 0x8340688790841b 0x2014077827081a3 0x11fc07540d181a2 0x4d447484e71496) (w 0x63c44080ed027a 0x83607788a9043e 0x83432d86db18d9 0xec4e88c0f00fe)) (q (w 0x1444052874b111e 0xed41d883b30476 0x1e441c98c670722 0xdfc1c2889b116a) (w 0x50431780ef0d7a 0xb40ae880501a2 0x26246ba402d8f66 0x116c06140a58546))) (q (q (w 0x149c08f849508ba 0xcfc27189e30a46 0x22e419f87f51136 0x237432786db0c5a) (w 0x3cc0c7865f0cb6 0x57440f88a710be 0x22d401687b30eda 0x1db40d0889a8187)) (q (w 0x2f0c01680c30f66 0xb641b862f100a 0x1474061c61d0139 0x6c41a484e31522) (w 0x346016884d0eda 0x25f2106c0f31215 0x201454a88710c42 0x87e016884d0362)))) (q (q (q (w 0x87c138c62b1169 0x31b445a421f8d4a 0x6c410f86e70c56 0x22e4016884d0eda) (w 0x18ac45c421f81a2 0x188c30f83748553 0x2014016884d0362 0x22e410f827110e2)) (q (w 0x34644d876d01a2 0x217c3f28511118d 0xb4426889b114e 0x2f1210fc871100a) (w 0x231c3628507160a 0x544438809306ee 0x223c10f8791106e 0x226c453885f0fca))) (q (q (w 0xb442682a101de 0x6d4097421f900a 0x1cc01f8940825f 0x2e405d83d70052) (w 0x6d445480331aca 0x2204082869c8053 0x141440f847f03ea 0x2014003815301c2)) (q (w 0x22c444780ef1136 0xfe298859b0476 0x4f414686790051 0x121c24c81b511d2) (w 0x22a428289eb0a02 0x148a014c0d10066 0x1b6c31483ab0bf6 0x14441c787250d36))))) (q (q (q (q (w 0x6343c8865d0cb6 0x1b64014814102a2 0x166c2ca859d007e 0x2134077889b0912) (w 0x20144388093005a 0x22d4447853115e2 0x2202014c837043e 0x28741ec83df13b2)) (q (w 0x3bc454814109f6 0x22c4402809301a2 0x22d4447853115e2 0x1b6201fc413043e) (w 0x6d606888a91462 0x6d41f28a6514d9 0x1b6406888a911d2 0x339c4bc8c58836b))) (q (q (w 0x24c1ef84d3095e 0x113c3f1854a84e3 0x5ac292852b09b6 0x2a0431f8a9b0cd6) (w 0xa5c14d8aff15fa 0x1a941bb86db0e06 0x1f9422586c51332 0x3bc44d88a710be)) (q (w 0x2014049802d109a 0x6d623f81b485ab 0xf6422586f305a9 0x220447481b50986) (w 0x104c20d803f04e2 0x3bc44d88a90052 0x2014438809301a2 0x223c2988af11162)))) (q (q (q (w 0x12d2014c21f116a 0x1b6201fc3df09a6 0x2204087810b1a12 0x197c4b48837007e) (w 0x14c401480ed1216 0x3bc44d80d11162 0xa64028871111e 0xbb414b82210c01)) (q (w 0x29541d583af0c3a 0x24c10f87e50672 0x197c46e80290a86 0x196c36d8a810d36) (w 0x21c444d88051216 0x6d6016884d01de 0x4240888a470db1 0x3b40da881f021a))) (q (q (w 0x28b452b411181a2 0x23fc2e687910aaa 0x25042d382bf126e 0x1a6c46188371396) (w 0x242c0da865b103e 0xb442680ef100a 0x21c410f88b501a2 0x33fa0dac1110052)) (q (w 0xcb436c82611462 0x154c1948b2b0836 0x1e442aa82e90b32 0x24dc47f82490b9a) (w 0x272c4a085a7057e 0x213445488c3106e 0x223c068889b005a 0xce4548832481a3))))))))) (q (q (q (q (q (q (q (q (w 0xf5c12982e884e3 0x11fc23983e30db2 0x132c26284c71386 0x226c454883704e2) (w 0xb4426888f01de 0x34440f81051102 0x6d410f88b50222 0x35ac24340298052)) (q (w 0x297c36d81411332 0x11ec44084d30a4e 0x223c077889b08e6 0x24c4548571089a) (w 0x87c45a802910e2 0x141c56440d1900a 0x44628284ff0826 0x1e4432d851118f1))) (q (q (w 0x4440a08151031a 0x21c4049883701a2 0x226c4028029089a 0x13f2014c88f01de) (w 0x196c20986db1ab2 0x4440a0818d14c2 0x22d401482a881a3 0x6c1084029843e)) (q (w 0x265c49f837b13d2 0x1b9c29285110c46 0x1f94040829f0456 0x226c07780290e96) (w 0x229c402802d109a 0xa444d8cc710be 0xff42fe8ad08037 0x6c3d940298446)))) (q (q (q (w 0x1c1c31385b88037 0x1fc14a893e805b 0x5744f08c9d109a 0x256453c83870b46) (w 0x2c07688a9167a 0x223a040c01b049a 0x1ecc077808104ce 0xeb44264081800a)) (q (w 0x84615d88b4836b 0x256210fc02b147d 0x87c36c8b7301aa 0xc5a040c01b0102) (w 0xae40da4223867e 0xc9a0dac01b052a 0xb4292422b86b6 0xb634d86db075a))) (q (q (w 0x6c15682b31281 0x81c10480e0849b 0x20dc0e8801a84e3 0x82419941d18c5e) (w 0x44406f8d730db2 0x9c17d887108aa 0x32dc03f828b12b2 0x20dc63188df049e)) (q (w 0xaa600d888f01de 0x207c49683390d21 0x25640f68271059a 0x93c65b83870516) (w 0x6c44780ef18c6 0x22d431588b9106e 0x7460e8884d0552 0x6c66384550421))))) (q (q (q (q (w 0x1a8c30f8a1a8423 0x2f2445a83ad0fd6 0x3bc00d80a10576 0x2861c381d1052a) (w 0x9b40f083910595 0x266426b89908553 0x1fc3f5802d0b3a 0x250415889e1109a)) (q (w 0x3bc00d85ad0552 0x2841368387052a 0x1492050c1d10422 0x25044a18397157a) (w 0x22d40da82b50d46 0x3bc00d82110142 0x21c40e8826d070e 0x21c46b7802c8143))) (q (q (w 0x1d2c45a884d17fa 0x22a4126825f179e 0x2d6c0e8829501de 0x1ecc59e814106fa) (w 0xb600d824f0142 0x21c40dac5110e8d 0xc640f687110e96 0x414368865f129a)) (q (w 0x3bc01682d1103e 0xdf416682670282 0x5443c8824f0f66 0x223c00d80a1167a) (w 0x1ecc0a081b4805b 0x28459e81510f22 0x4ea0dac88f0036 0x280c3b688b909da)))) (q (q (q (w 0x1c440f680211ab6 0x3bc00d874b1792 0xbf440f8081052a 0x1d2c12682d117e6) (w 0xb44408871036a 0xdf413382cd0f66 0x6c12780a1167a 0x226c41b81d1111e)) (q (w 0x97a016c2dd0037 0x206657857505a6 0x57408a81130f89 0x129424c85da8143) (w 0x44e5f6801a81df 0x1d920daca6f0a41 0x2df400d41d19a62 0x9361a583548423))) (q (q (w 0x64c4de836d0779 0x30a43ac426782ba 0x128460e42a985fe 0x17bc2f9847d0ffa) (w 0x1d6c0ae862d0552 0xaa42f942b383a2 0x1d6c15985130c5a 0xb5c3ac42a983a2)) (q (w 0xaa400d847d0bb6 0x1ff462088da8567 0x2e421c8116856b 0x145450888c10e4e) (w 0x11f42ed89fd056a 0xef4119801b0ece 0xacc31682670582 0x1d6c0c9875102ba)))))) (q (q (q (q (q (w 0x99e154876503a2 0x1d6c13383950eb1 0x1d940d4819d03a2 0x99e63e873683a3) (w 0x2272154c5f90e99 0xace3da874d034a 0x1d1444c825510cd 0x1d043fd8897102a)) (q (w 0x8ec4a68d06856b 0x7d40c7869d0cbe 0x22642b281be8597 0x6fe44e8ba3112e) (w 0x7bc674821d0501 0x1984341865f129a 0x8762a08ac483df 0x30f2168c5df0035))) (q (q (w 0x14a416842d588da 0x104c4a842dd88da 0x952172c5950b2e 0x320c3f5425588b2) (w 0x213c45b81a308b2 0xa545e8825f0e9a 0xa4c145809700c2 0xe1c1c287b710e6)) (q (w 0x22b458087b50702 0x2de42ea8ac685cf 0x259a176c00501da 0x282c17642fb92ee) (w 0x68c17d81051106 0x1ed41c282cd10e6 0xa3c03081ed1042 0x84c11285b30e9a)))) (q (q (q (w 0xa3e1738a25000a 0x2de431785d5172d 0xbec07681051106 0x213c1ca8793032e) (w 0x8942d9874d051e 0x1ed417381ed0426 0x2894410838110e6 0x65e0028385059a)) (q (w 0x2f3462b81fd0515 0xa2c01388de851f 0x220c66f889085cf 0xaa40c7864b01da) (w 0x318434d82890cb6 0xb9c14a826d075a 0x20843da8387115a 0xb9e5128b010702))) (q (q (w 0xe643a6828918c1 0x213c17381f70346 0xa3c3da83811602 0x24ac1c08b01115a) (w 0x65e45c8385032e 0x6a0d1c7b70035 0x2a645a741f786e6 0xb8449185d91366)) (q (w 0x7140e089de8513 0xe5c63941c58386 0x2b942f58a52851f 0xbb61578c5085cf) (w 0xbee22b894f12cd 0x6a17fc9950035 0xb4c00d430388fa 0xb5e16b801a85a7))))) (q (q (q (q (w 0x6a186c5d90035 0x176c00d43258bae 0xd4e2ee801a867b 0x6a1b2c52f0035) (w 0x175400d43679256 0xdb623a801a86d7 0x6a1b9c4790035 0x120400d43758906)) (q (w 0xe3e2f3801a86f7 0x6a170c2e10035 0x28d400d43a39416 0xece561801a874b) (w 0x6a1daca230035 0x2b9400d43bb950e 0xfde56f801a87c3 0x6a1fec8e70035))) (q (q (w 0x26cc00d440d9352 0x1076573801a881f 0x6a21ec9570035 0x1bf400d404d809a) (w 0x1166534801a888f 0x6a22dcb230035 0x2dfc00d445d9706 0x119e5ab801a88c7)) (q (w 0x6a23acb550035 0x2d3c00d4477963e 0x11ee5f3801a88f3 0x6a23ecbb90035) (w 0x321c00d4481956a 0x121e642801a8907 0x6a249cc990035 0x325400d449594ce)))) (q (q (q (w 0x1276586801a8933 0x6a256cb310035 0x2dd400d44af940e 0x130665d801a8973) (w 0x6a261c70f0035 0x184c00d44d7945e 0x13c6670801a89cb 0x6a27eccdf0035)) (q (w 0x22ec00d450999fa 0x149e678801a8a3f 0x6a297cae90035 0x294c00d45318ade) (w 0x151e6ab801a8a67 0x6a2a4c9e70035 0x200400d45539a1a 0x157e491801a8aab))) (q (q (w 0x6a00bc0170035 0x345400d45619a5e 0x15ce696801a8adf 0x6a2baca210035) (w 0x267c00d4577944a 0x161e5f8801a8afb 0x6a2c5cb3b0035 0x25400d4035806a)) (q (w 0x6660cc801a812b 0x6a2cbc8f30035 0x1f4400d45598ab2 0x128e251801a8b3f) (w 0x6a1aac3550035 0x67c00d43218642 0x168e371801a833f 0x6a2d7cb530035))))))) (q (q (q (q (q (q (w 0xfd400d426984d2 0x15602a801a87eb 0x6a04fc09f0035 0xd2c00d44098812) (w 0x4e009801a8697 0x6a1a8c3510035 0x1a2400d43f987f2 0xfc61f8801a8b67)) (q (w 0x6a10cc2190035 0xc6c00d40d981b2 0x10e621c801a8637 0x6a040c0810035) (w 0x3bc00d456d8ada 0x936126801a81df 0x6a144c2890035 0xb9c00d431d863a))) (q (q (w 0xb9e1b5837c8037 0x16d6067815f0309 0xfee2dc83fb0b6d 0x622dfc45514e1) (w 0x135452e45c3894e 0x2d343ab45c781ea 0x1e6c0cd88148b93 0x2cd439b45cb8ef2)) (q (w 0x203c43b81d48b9f 0xb1415b881d0fda 0x23a402581691016 0x64c40c813f0996) (w 0x202a2e8c815052a 0x175658185d382d2 0x1d42e885d781ca 0x172c0c980b30172)))) (q (q (q (w 0x5e41de85d28ba3 0x31ba2ecc5cb0326 0x202c40983bd02ea 0x101c1eb8169092e) (w 0x64c40c85d9027e 0x2b605685cb0876 0x174c203c39b1605 0x206409f88c1015e)) (q (w 0x2c42eb85cb0326 0x172c0c985d1015a 0x2be43f8808815b 0x2b405481691016) (w 0x101c60240a98b96 0x101e2e581930176 0x202c20380a7015d 0x172c3de80d502d2))) (q (q (w 0x64c09a80250152 0xc840c040a7815a 0x1ac030805d0236 0x4d401280a70016) (w 0x29e05685cb0326 0x2a40c985d90175 0x29c07285d5014e 0x54451e40a78b96)) (q (w 0x29c55b88131012 0x29e2e581691016 0xda2054cb510ba5 0x2a42e540ad8602) (w 0x204a054c0a70076 0xf440c85cb161e 0x2c0c1de40af814e 0x172c0c980e5025a))))) (q (q (q (q (w 0x2ac55b83bc86d3 0xda4057818700e6 0x29c05481691016 0x17242e785cb0326) (w 0x202c43c8014814f 0x2be20b856e8153 0x1a1a0b4c3651209 0x7c614e856903e2)) (q (w 0x233a14ec5e10c01 0x2ea120c1df0482 0x321b4c2bf00e6 0x1baa203c35d06c2) (w 0x422e4c7d90336 0x1f62008c7d9034a 0x66c44245cb821e 0x29040c745cf8f0a))) (q (q (w 0xde42c7830c8ba3 0x3ac06982d08b1f 0x34e254830b1372 0x12a629485e1090d) (w 0x8442af80d709f9 0x24d405a40d788ba 0x115422b881d0e6e 0x2bdc5de445d9032)) (q (w 0x13fc3bc81410f36 0x132407680a71882 0x10f440a84cb0606 0x1ef22afc81901ae) (w 0x292c58c8483191a 0x35c10882e10606 0x2c0c0de45d39032 0x8c13380b3016a)))) (q (q (q (w 0x634076807f0992 0x196c3cd80a70316 0x165c26585230db6 0x11d421b843f0906) (w 0x5040a881550a32 0xc0c05383b30ba6 0x141c40c80d708c6 0x29c20dec815081a)) (q (w 0x203c40a843508ba 0x132c22d890907ae 0x10e424183e50046 0x104c0aa83d908ea) (w 0x6f42b784ff0abe 0x29c108846301ae 0x2ef20dec3031032 0x1fb4485865b0db6))) (q (q (w 0x29c076821f101e 0x1e6c62087790996 0x103624188150606 0x24443f688771439) (w 0x103426483d9101e 0x15bc20980a70f36 0x283c21c84ff0282 0x2c5a206c8090606)) (q (w 0x135c19e84010942 0x1ef406a80db0992 0x15bc27f8065081a 0x1fb206dc3031032) (w 0xf7443b82670e22 0x1e6c40780a707b2 0x1e6c5078ae312e2 0x20242238155039e)))))) (q (q (q (q (q (w 0xc0c33283210282 0x205422a8507037a 0x132c407881901b6 0x1a3c40d4267814e) (w 0x205422a85070696 0x36c1e584cb101e 0x99c27488211032 0x18bc0544267903a)) (q (w 0x1d5c0c5818f0092 0x13f458c88e901da 0x1eec40b84f90862 0x194448786a5101a) (w 0x206440a85230dce 0x36c28384cb014e 0x1fb2054c2670f36 0x283c39b8877199e))) (q (q (w 0x73c3a3818d0872 0xc8422386590282 0x99c404879b0152 0x243c0de8303101e) (w 0x29c40a85230dce 0x2a606d85070996 0x3543de8c8d1011 0xc0c05484d70906)) (q (w 0x22431e84dc84cf 0x112c291844f011e 0x196c4a386db088a 0xd4440440898cc2) (w 0x205c044890b0fda 0x141c053880d0f76 0x203c07683d901b6 0x1d5c05e8413087a)))) (q (q (q (w 0x6f40e7879b0216 0x135c13383a30836 0x22640a80a90906 0x2b6a054c48b18b1) (w 0xdc09a40db8dfe 0x6f629d8c14806f 0xeaa133c60d10cd 0x10364a284018672)) (q (w 0x1eb211fc25d047d 0x6415082e50126 0x2f8429f853b03fe 0x11540f381e903c6) (w 0x976452889510d6 0x120445084270195 0x19b468e846d10d6 0x9740318487127a))) (q (q (w 0x14f42a083cf0a76 0x22540f381e903c6 0x2c52065c889114a 0x1f424a888916ca) (w 0x167c49e80df0fb6 0xf4c2a081e3079e 0x15742ad802f07aa 0x12c206fc53b0a7a)) (q (w 0x22b468e892d12ca 0x21ac31581f507be 0x121c0ff866d0032 0x1f424a88891032) (w 0x167c49e82cd08da 0x14ec06580df1142 0x78c5f0853f0a82 0x228203ec1e703d2))))) (q (q (q (q (w 0x6f420984551856 0x16543368d1d10d6 0x24f4444846d1af6 0x14fc29d862d0b3e) (w 0x79c0f1807d02ba 0x1f431788a503d2 0x32b43ec407d912a 0x37e62288228197)) (q (w 0x6020dec5650d0d 0x4435c4181836e 0x1e740d087588023 0x1d5454c833c83c7) (w 0x53c0ae801702b6 0x139c27681b7029a 0xe544da882a83cf 0x23a403881b702fe))) (q (q (w 0x12ec09381e700fa 0x57400281170236 0x26d400b8180824f 0x24ba0f3c1b700e2) (w 0x2d144158473161e 0x79c020822f07ae 0x1408b812b0236 0x2bca0f3c07d02ba)) (q (w 0x16c19041e980fa 0x1ac0db818302fe 0x79c0f4817f00de 0x1408b81b70236) (w 0x287c20341e782ba 0x45c0db81e7027e 0x1f4093815d000a 0x1a420d801683cf)))) (q (q (q (w 0x994372809b030a 0x6dc1de82ab00de 0x1be0028d2880d3 0x104204dc17b185d) (w 0x61458784691562 0x1f24091806f0136 0xef4072800d0462 0x1be03e81b7024a)) (q (w 0x51441381f51361 0xf8c4098833106a 0xe041eb841107b2 0x16403884690e82) (w 0x2eb40378017030a 0x1f2411882b10032 0x46c1de8069001a 0x48c0928127036e))) (q (q (w 0x45c0f380e701ca 0x16603e815d000a 0x5f41ca8c2f1055 0x18bc5c0805903ce) (w 0x1f458c8c1c80b3 0x1be28a801680d3 0x23a2038c07d07ad 0x1f44ff409b80fa)) (q (w 0x49e03e83e08247 0x32007c07d001d 0x1f4004400d80fa 0x51603e8b188013) (w 0x2c3a0bdc07d1181 0x1f459041e780fa 0x7fe03e845883d3 0x164212ec07d1671)))))))) (q (q (q (q (q (w 0x1f45e8426580fa 0xc8603e847685cb 0x31d21e7c07d0cc9 0x1f464d43d380fa) (w 0xf5e03e8a1087ab 0x24721f0c07d09f9 0x1f45e543e380fa 0x109e03e84908823)) (q (w 0x15ca218c07d0a71 0x1f449a443d80fa 0x111603e8570887f 0x2e22223c07d13e9) (w 0x1f4494445980fa 0x117603e8c7e88b7 0x2942234c07d1a1d 0x1f448c447380fa))) (q (q (w 0x97e03e825e88eb 0x58a1a5c07d0695 0x1f40d7416380fa 0x93603e824c835f) (w 0x20200dc07d0035 0x1f4604408180fa 0x101e03e840688ef 0x88a03ec07d01ad)) (q (w 0x28cc1d540d781f2 0xd3c1ea80b681f3 0x14b419e422383ca 0x79c0a58182869f) (w 0x30b437d821c8917 0xc0c1b285330afa 0x18bc41d421d90aa 0x237c4124491834e)))) (q (q (q (w 0x1fc041873d0576 0x124410e88530f32 0x21441e183bf10ae 0x87667288508107) (w 0x12941264491928e 0xfdc578848700e2 0xfde42a824d86ca 0x1b4a243caef00e1)) (q (w 0x214c08281470922 0xefc04187f307ee 0x2092041c7a10782 0x120c0858699191a) (w 0x1d7442a830309ae 0x18ac43084cb09c6 0x115c39e43f790ae 0x2c042e681b5087e))) (q (q (w 0x164c2c68851070a 0x13941d184f10766 0x54428381e70a26 0xc0c1e083bf1882) (w 0x9843bf8855104a 0x18bc41d862b07ee 0xfcc3f941b590ae 0x7b40fa88250752)) (q (w 0xf141df85510c3a 0x1a9448087150c06 0x12c436b86d312de 0xce40da885309a6) (w 0x18ac41d886110ae 0x216c1e183bf0c5e 0x244441240838106 0x112c2a881ed00fe))))) (q (q (q (w 0xefc36989471202 0x21821d4c3c50782 0x158c14e43f380c6 0xf141df89f2853b) (w 0x1e840d3885687ef 0xefc248443f9076 0x252a248c6a10782 0x8ec428809308aa)) (q (w 0x128642e83c1172e 0x5443bf849109c1 0x217415088570942 0x20ec21f83650106) (w 0x124642a87f30f42 0xcbc19a825b154d 0x244c21f83af075a 0xfdc37c86a50c8e))) (q (q (w 0x1f1c42c849110b6 0x217441d82a10002 0x2182000c7f30106 0x115461c84d30c5a) (w 0x215c1e183c1077e 0x217442888530002 0x8641fc44918106 0x216c1b28c8d024e)) (q (w 0x22fc35f8a0d07ee 0x2154316830310ae 0x20c42e83c1077e 0x1fcc00088510922) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102816014688311),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413281),(9,120409409314880),(10,239478555724302879372056982676053456799775627191435274),(11,14832845015),(12,1425454),(13,136354945712309),(14,1277980),(15,130869429999517199419834399),(20,277330306792439746886575341625),(22,12550856883),(24,279803768576604373966018437152),(26,12550856782),(27,55616823422429918951276679),(31,103367622153040725921095702),(34,65588690335122859691311184),(37,1753174),(38,8486344548204064129192),(39,71946493676246668789299004826024402958),(42,106115422920858),(44,869281049879920779),(45,111611974123661),(47,132505178472512),(49,2039994),(51,12618608874393092939858),(52,75263565316830445381550226),(55,121510464954525),(56,14228750536),(61,544755279439118145865691332752),(62,1017933926738903222),(64,1085494516138827951),(65,16173785143),(68,120410953138230),(74,102816619380886),(77,119311441690777),(78,4464548965583463874585),(79,106115422920874),(80,968374535333167168),(81,13097638680886774136866),(82,279803768724034196522601160718),(83,12214255649),(84,103366958025213128301256783),(86,9150449855604658192552),(87,120960977658061),(91,1121499123901980838),(95,9150666051479267631279),(96,708186330525489717430808944659),(97,4464639040326602334233),(100,56831271399655020895491023859905740834),(101,864771402066083873),(102,378348000310943754),(103,8117414157133615882380),(104,542281209391555010140188172302),(105,134705342283925),(107,11437526309087280939033),(108,1017933376915988663),(109,1000369195234265582234898202696),(111,105565599793213),(112,1035928528602734689),(119,14832804018),(122,86441406191725022686732313),(124,1012731669890651814708159725600),(136,542281211494560396289652293646),(137,15503769766),(140,1080966727188471920),(142,864776896872423488),(144,8117553796211801292946),(145,7933045819780329840787),(147,136354945728722),(148,131956563484842),(151,4462667441651053929332178511077516),(156,455612715245090992391564951686),(161,102261091213341),(162,136903762043084),(163,188030850195478),(173,544759510679549847462585991314),(174,1581239),(177,9187564043223227007144),(179,25942769225122153660669548427196984680334556897306),(180,131956899012783),(181,1010265461218782103974638534688),(183,11437274089914821189654),(185,1116976274834137118),(187,1080969470195408960),(189,14832836817),(192,66498041229166870657138828),(200,68311761801783068609339406),(202,85772107784223),(203,74961887160650264221007992),(204,846779546565009542),(206,10201727009),(207,986362543549980761),(209,102815746965651),(212,85772108308513),(213,85771571437601),(214,12886179873),(215,1035934029718085774),(217,8080525187430506422427),(218,132505580101688),(220,66498041368780108440174737),(222,299615645461855733345564278798),(223,614090803521047506708350033967),(226,247723820377620494),(228,1116998273187889209),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,986406526094942232),(233,842269347316768798),(234,279803768576640410459081924622),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(241,102264782725153),(243,121510733349021),(244,136903761952921),(245,136355549880457),(247,86743637538542289527496718),(248,4169428075403597389838),(251,126458266828947),(252,10847144912192706764806),(253,100616656707630),(255,1117024664487002310),(261,9150666051479267565703),(262,86441110935733452277014553),(263,8523413684433464967302),(264,124259512541362),(265,1035927981128999046),(266,1035927981531652239),(268,1117016966831947911),(269,1612345298024603689),(270,12322758346097809547295),(271,102816082485383),(272,277330306866150144393750085666),(273,1121499123834855559),(277,1121496924475826326),(283,103669853562903437662158880),(287,163834547757066),(288,8486344547104082747565),(289,14027432106),(290,826974172819597133426425659462),(293,1892382),(294,132506655088855),(296,7859263322892843270280),(298,34155954825249060334985233),(302,986403230916870298),(303,1085466478256726191),(304,436897546729095197),(306,98968060395688),(307,117657945448526),(308,102816619536525),(309,56826413324833400894414988),(311,13557440685),(312,824254950284402785),(314,131951194357894),(317,3288653839),(322,100949475365906288218857486),(323,85772107784222),(324,136354609979539),(326,7969808679346279465096),(327,8375673092609590755485),(334,1693488165703065656),(338,945830146903646297),(339,1085494518957334663),(340,1116971880478400527),(345,136349106503713),(346,72544035498902456233623639),(355,1080969475833340078),(357,3813556026193075980536481566605326),(359,168228769128466),(360,15168323762),(361,12282405043),(362,1364706691409035286),(363,12550840499),(364,1117024664621293736),(365,255044967790932804961032200217),(366,11946188883),(367,113643491678320666228826199),(368,12550824083),(369,1589834994254544928),(370,7121253958802984001682),(371,1022433126507831466),(372,132505849667754),(374,132502896615590),(375,36574286124867380379582496),(377,436897546729029661),(378,11142342363015744405542),(381,29319845682366284872990737),(383,15839584426),(385,14698602707),(387,121508719665298),(390,16376414386),(397,136354610241683),(398,100617461899414),(399,1085494515534741673),(400,127008157384908),(402,16376414418),(409,126458535567499),(414,16376283314),(418,195611453197918226425913270294),(421,15503925452),(423,1117014217717162162),(424,842269347921608838),(425,134155586912434),(426,120960977666263),(434,1892579),(435,102816350814342),(436,72845455256526777952116872),(437,15235440819),(438,14430150867),(439,1116994424628682904),(440,12987052816778924843040),(441,14698586323),(442,14698569875),(443,71946493708433412669367604883407241247),(445,14430134419),(455,16712114389),(465,120410953302170),(466,124259512524954),(467,2398346975798534291481),(468,1544830886368370755),(473,136354610184402),(474,102816619479190),(477,136903292018869),(483,53199119357155448965939336),(484,1017924578943811722),(487,121510599155912),(489,842273747646120104),(490,6899911046515666509959),(491,995413729243398294),(493,3579060206902842753046),(494,34155733468823776454246414),(496,120410952908950),(497,98967590625448),(501,127008760848519),(504,118211795427478),(505,12483231811),(506,127008023060618),(508,1017931727581036678),(509,61146921975065661993044060364001869858),(510,15571148998),(511,12618117935304398225478),(512,11806461178467179749408),(513,106394622747093496196890656),(515,869296444452053131),(516,15503417491),(518,299610809352780439751368302624),(519,15168348338),(520,136351522848936),(522,181424519471114),(526,15839584458),(527,131948912058401),(530,4169401045560368300049),(531,986399382491603098),(532,15168053418),(533,1116992773347090489),(534,15200626076826045120544),(536,72845861093901949281116299),(537,15168282794),(540,120410952818823),(542,846779546028277914),(543,12885450785),(545,891425040207164604959716343846),(546,132505379938449),(547,4482848325663525781442146834940040),(548,792352958149339777467081490464),(552,12618523262569463603279),(553,55315034689386229911437448),(556,810744151738220686),(557,8043622688235273388188),(558,8080516178031825715357),(559,102816283836462),(560,765690009562390577),(561,124259512541365),(562,12618009843414642122777),(563,136904365793461),(564,98967926169768),(565,195611453197918226425913270297),(567,1121499123834757255),(568,185823102918674),(569,98967590600871),(570,869296444452053127),(571,64987289796530653948436616),(572,103366643630227),(573,136354609963186),(574,136354609922226),(576,127558852722888),(577,120411020517511),(579,1040455772965273766),(580,124258371461259),(581,66196068168295132548989075),(583,2941281),(585,102816686727303),(586,134155586724023),(588,103366643867818),(589,806238351946498182),(590,102816686727334),(591,126458670014677),(593,109413957820551),(595,11806758476516061282336),(596,120410952605795),(597,73752592536779443454320793),(598,103366643867821),(599,134154512982199),(604,1017928976990388370),(606,3732409073848838952774638649884808),(608,120410953048203),(609,986406528444915847),(619,120411020517526),(622,123314123386405014953541657),(623,1360184397399375886),(624,11806425149669288181789),(632,120410953359561),(633,136354006221005),(634,8855473083357954695207),(641,990912328639144075),(644,124257364811959),(645,123314123386407213708361757),(647,136352327729185),(651,255039526444008785631066185753),(653,117659959230487),(654,36574286124867380446691360),(655,120409074098323),(659,124259512311955),(661,2900067),(663,15503802538),(664,120960977428627),(674,16644964417),(675,1080984320649617562),(676,124259512279187),(681,136349240868998),(682,1117016964952678535),(683,869297544030822539),(684,102816619290759),(688,1040449723973427335),(693,14508844018487257410486286),(694,127007955665030),(695,120960977658058),(698,127243907094936548807204902),(699,102816619511962),(702,15503868082),(704,120410079993939),(705,124258371403944),(706,1117024664621465800),(707,15571148966),(708,1117020816129196200),(709,103366643867802),(711,1099008613757051035),(715,1121516718168154247),(720,2398328957002448101393),(721,120410952933515),(725,131957301805228),(727,124259243876499),(728,2435204432949642608646),(729,120409074098315),(730,544759510679549847462585925770),(734,1035945574924869696),(735,34155733468823776722993184),(736,136353804386393),(737,11806758416042317692960),(738,106394622413788640529014816),(739,240186664709775253519741476889),(740,5756041752418271371295),(741,7932789085461021802592),(743,119857236680735),(744,26599578134303431016497166),(753,120960977617101),(760,126454038577185),(761,136355885252788),(763,279803768576604364068803043350),(775,106115557187614),(793,14351864145614343323654),(796,30225064181457168097361938),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(802,3514655),(803,3547439),(804,750248187656341085507639566350),(805,10551929453568162258958),(807,3449113),(808,3547417),(809,19948530528354027813552134),(811,3416349),(813,3383583),(817,1116998272918749241),(819,990912328303599773),(820,7564079388915934544008),(823,3186983),(826,13208413754460270772294),(830,3350827),(831,10551974489564368805902),(833,3481903),(838,102815814008966),(839,36574175471427285001371728),(843,3547447),(844,80273610948675),(846,14206428078128464511811598),(850,3547457),(851,26296202859679909463449626),(852,542278793642921171429886263318),(853,896308694488260742),(854,96768432914478),(855,14942313105852063088706),(856,15052993570294320398402),(857,2908499),(860,80273610948638),(861,549912921612689062071761653171611609776142),(865,1080988170014261420),(868,1085468127255675049),(869,1035908187906162790),(870,85767141990461),(872,10551929453568162258970),(874,3514711),(882,869295894763380881),(884,1080944184179867760),(897,1441218405574549536),(898,1116972981198831736),(900,108202661326189092844003375),(901,1116998272918429726),(905,3579064710499651502097),(912,12886147105),(917,11142045110595588571147),(918,12885540897),(928,16107307089),(931,3579082724898160984081),(937,116010826260627),(944,846779546430816403),(971,102266997989527),(988,116560246309013),(990,819735405792378934),(992,102264380407942),(994,864771402066083904),(996,869298093518168209),(998,80273610948686),(1002,119856566452358),(1003,23878056036510077672480790),(1004,80273610948704),(1005,7822338331537795268742),(1007,132504708571309),(1011,1035946124077547667),(1013,34156139261156903793066016),(1015,74962256293718157952106630),(1016,12987052816778589241376),(1019,1040455773166362759),(1020,64684246315537051739750414),(1023,103366643654795),(1032,1035883994690215951),(1044,136353804664921),(1083,100059182391311),(1084,1116998272919207993),(1087,7121285486749087408273),(1097,2398328957001978265617),(1118,1035948325248360595),(1119,12322934001327489499206),(1122,3383655),(1124,2629919),(1126,2548015),(1128,1117019159009239136),(1129,19647258394225192691089440),(1131,2941215),(1132,19647110820264355939139598),(1133,837771247731761298),(1134,3449209),(1136,118210990121095),(1138,1117012018828288152),(1141,3383599),(1149,136355885252793),(1151,132506319282349),(1152,3481959),(1153,3088695),(1154,131956563468463),(1157,10551893420373096783894),(1159,3547423),(1160,102816082608270),(1161,11142297321521979711530),(1162,8855256894083166642233),(1165,11806425149669892284448),(1171,12323339334091253866566),(1174,11437526296992653131814),(1176,1040455772226789511),(1177,118211527385238),(1180,10551785325185745502233),(1181,14508844018487257410519054),(1183,19647258394216945615552526),(1185,3514721),(1187,3481935),(1188,3514703),(1190,3449143),(1193,10537361542),(1198,3383607),(1200,11843201539279130247199),(1201,19647073926779507122053142),(1202,2810167),(1204,3449175),(1205,2810143),(1206,26599578080260235488083990),(1207,3383639),(1209,2547999),(1213,118211593429015),(1214,279807093454708262015361998880),(1216,1117010367546597430),(1217,2892119),(1218,986391134678147211),(1219,103366643826827),(1221,1080966171660525647),(1224,129755929600175),(1225,132502896468107),(1227,19647258394225192422604814),(1228,3383631),(1230,100616656593031),(1232,31435871731116696058249230),(1233,23879015370789649801011222),(1235,26599578080260235488075790),(1238,279803768244540444497489870862),(1240,299615645461855750389538013198),(1243,131956025860177),(1245,14508844000472858901004302),(1247,103366957998188231465033759),(1248,3481969),(1249,1040450275608019079),(1250,72846304000435343800713352),(1254,120406858686539),(1256,6494024117452704669832),(1257,8080646800016091431062),(1258,1116998273120780461),(1259,1035947773276839975),(1261,65289669010057027776749704),(1264,102816082632846),(1265,13872496542762679066649),(1266,255041945254986797511415685134),(1268,19647258394225192691040270),(1271,1116976274834137143),(1273,13208332681418425950255),(1275,64986551913254707258335368),(1276,15167873163),(1280,1080949679992610877),(1286,3449191),(1287,118211594215559),(1289,255041945181199821217651351566),(1290,810742502202245148),(1292,945838393240854617),(1294,23879015370781403396653070),(1299,869297544030929050),(1301,131948911910927),(1305,15089887047995372142626),(1307,12986944727638752886809),(1308,118211594494102),(1310,106115422855322),(1317,120410617782426),(1323,1441187618644819997),(1324,29319698144468883111936022),(1325,299616551934913580619228512281),(1327,29319698112917294823981070),(1328,24181431311140196295327758),(1333,1040449725516931207),(1338,29319698112917294823981078),(1339,13577312604388730871887),(1343,240186664156269352916145717279),(1344,12987052816778052313120),(1348,116009685147786),(1349,55616491349509745386070151),(1350,100953275899579284265820174),(1351,119861063278730),(1352,4464530948985931104288),(1354,11806425149670160719904),(1355,66497856833787026402918545),(1356,136355885252797),(1357,14942313113000029519938),(1359,119857237680263),(1361,96722920708922994317451296),(1362,8486331036855090659496),(1364,6936818046012461826182),(1365,118761685926023),(1366,131956563747018),(1372,986391133134307406),(1373,1121523315976364201),(1382,299615645461932311582196629529),(1383,792729753094414482),(1385,297137347494716231541116469282),(1388,118211594018951),(1390,119859250946183),(1392,96722920871102612439957536),(1393,29319845686869884500394006),(1397,65289853522512868277403784),(1398,96768768483467),(1399,127008761258150),(1400,132506319544525),(1404,100949106403997718168084494),(1405,1950157048700657686),(1406,117269494144196338226946082),(1407,122105197422654854925770786),(1408,102816485294234),(1412,981884784525697047),(1417,986394433816969373),(1418,8560329705972183711912),(1422,1080963972637270070),(1428,1040428282691068039),(1430,75263602025646816876478609),(1431,1967611635298214628990811881299983),(1433,8486322025807343886504),(1435,130306826453197),(1438,103366643802266),(1442,7121285486749087408281),(1444,1017933376177651850),(1445,1017933375103950986),(1452,981886983751221391),(1454,34154552733070276633559054),(1455,12886081569),(1456,11843201538727830872090),(1457,8006855301971831169081),(1458,124259512213643),(1460,571996609764109550677930729494),(1462,1040455772025577647),(1463,475403131077349805912721063968),(1474,2435226950947779461126),(1477,571996609764109550677863374870),(1478,11142297321521979711502),(1480,968374537145409671),(1482,7121285486748886106257),(1483,1080988167933608090),(1484,127008760782983),(1485,1040450275608436886),(1486,9150666030035837517881),(1488,534854175943384603354314457224),(1489,1035927976296177703),(1490,6644391979),(1492,569510453225519528251844984854),(1493,102266662387880),(1494,9664061455),(1495,12322888959833724805134),(1496,166029410197518),(1497,118761685377159),(1498,12617969311018801094687),(1499,62871706577752443885592712),(1501,113648177664727395913367582),(1502,1585320401054203933),(1503,132506319167658),(1506,12322934001327489499150),(1507,105557411618831),(1513,102265051635847),(1515,98967590600734),(1516,106115422871725),(1518,56826413414915840278855710),(1521,131956563386538),(1522,824256600088977543),(1525,65288783476248604570755222),(1529,102816753819818),(1531,995415378779332754),(1532,65289410570967669760229511),(1533,842269349196808334),(1537,9150634525731381903510),(1538,56825306493165181198278796),(1541,119857237205085),(1543,435806883542358030672054009992),(1544,14631305249),(1548,14631010397),(1553,108202698242195238399959087),(1556,986394433817034909),(1559,120960977182859),(1560,1884256),(1562,12987016787981905813536),(1563,65289410719586457463455889),(1564,26599578134329822517215302),(1567,842259452384034912),(1568,990912328639144093),(1571,126449676247070),(1572,62870046285209169762017416),(1577,126456320155719),(1578,237711087120873281262524293145),(1580,12618036865563303231567),(1582,9150620994039631102016),(1585,103366643810479),(1586,981870491076845706),(1589,26297162157928486757777430),(1593,124806650757288),(1595,1035933474257379361),(1604,990912328102273181),(1605,55616823422429918951276689),(1606,120410617634955),(1607,1085463728873414798),(1608,1080990361923018823),(1609,66800826302568819349110920),(1615,1035927976699158551),(1616,63173938086708093874684044),(1620,1072128614883190179116829851662),(1624,279803768724178321057532600345),(1626,1040437628540108969),(1627,8080516174183870578843),(1628,113643491624268673533354039),(1631,10470162465),(1633,13208332681419566997542),(1634,1085463728873414795),(1637,1035927975088218151),(1641,98967590600800),(1644,69518842685763405895426071),(1646,16926990787607296603275286),(1649,279803768724178316658479456278),(1650,12322780866295170981919),(1651,100949106358957323512569887),(1652,11437373169657520111647),(1654,6442835983),(1657,11143175519600959127590),(1660,1116998272918601785),(1665,1121498023584800798),(1669,131947905556510),(1672,837755299107708959),(1676,12482633743),(1681,79171347398689),(1683,102815478431790),(1689,981890834323800221),(1691,12886425633),(1692,1022419930287661190),(1695,106115355123793),(1696,1116994972370608217),(1698,255042247670909137507758366745),(1699,7121285482350571135129),(1700,1080949679992873053),(1705,129757540466897),(1709,2398324453952576544793),(1712,10551929459065653248025),(1713,10551893420373029634070),(1715,869297543829495962),(1720,34154552728566677006180377),(1723,12987016787981637378080),(1724,123314123386405015691821122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20921fbc36500f9 0xefc1ff40018002 0x22fc42b43ff8786 0x218433a86f71292) (w 0xf141e083bf00c6 0x2144041885d10b6 0x26b418884a68923 0x18b403f883b087e)) (q (w 0x1a943d080011222 0x21741e088bf0d8a 0x21840f683bf0106 0x1afc50686750aa2) (w 0xf041df8857117e 0x20c42e885b078a 0x2092188c49110a2 0xc44000808302d2))) (q (q (w 0xd940b4807c8003 0x2184076822a8107 0x135426981470eba 0x115435f8c3912d2) (w 0xf0c1e083bf117e 0x21444298001101a 0x215c000880d005a 0x30e426983f2828f)) (q (w 0xf0c1e083bf08aa 0x214c0a3885710a2 0x106c2c1414790ba 0xd942a48abb0d32) (w 0x203418183bb14d6 0x16cc41243118002 0x440688bd0d32 0x1d740d885be8777)))) (q (q (q (w 0xefc24185970996 0x20340ae883b0782 0x21740a388570002 0x6c41dd81468363) (w 0x14ba0d8c1470622 0x152434c84c10836 0x19d442d8a6b06ca 0x1afc50681b110c2)) (q (w 0xf141e083bf117e 0x217442b8001101a 0x51e42881470606 0x28740498c8f0fe5) (w 0x50402e87470e7a 0x69c0a383c1077e 0x20340ae883b0f42 0xe8a0d8c8570002))) (q (q (w 0x214426081b10836 0x30bc28181208363 0xc0c00581b10a0e 0x1d741a481b48243) (w 0x105c0a2809b10c2 0x57441d814706aa 0x5162b78001101a 0xed41eb851502ad)) (q (w 0x1a64507811507c2 0x4841818001101a 0xd9445e4121828a 0x440681210a92) (w 0xffc4c183708243 0x55e3158146828b 0x1f7c2cd86c918e5 0x57411b883a8363))))) (q (q (q (q (w 0x5142698001101a 0xea4428414587fe 0x514196808110b6 0x214c1ff81a7028e) (w 0x20ec42b87a10242 0x6000880d02ba 0x251c000821d0fe5 0xf041df83ff0da6)) (q (w 0x215c3d0812110a6 0x40ab88608003 0x11bc1f1400190aa 0x121409341218446) (w 0x51e1cb8760828b 0x131a0abc28f0879 0x128c09085c1022a 0x6d626581cb0492))) (q (q (w 0x1e9a10ec46f0011 0x114419e423792da 0xf8c37b83050daa 0xcac0f682010aa2) (w 0x12c1ef823701da 0x36429483651116 0x1c841248493005a 0x24ea11bc03502ba)) (q (w 0x1e9c2e68093052a 0x2394182858f0c62 0x80424b83e31806 0x158419584c70992) (w 0xd40da8237022a 0x8ec01681410e42 0x72c09084a30926 0x57412780190492)))) (q (q (q (w 0x26741a683e28243 0x72c12484930242 0x3b444988408243 0xcb41da80190e86) (w 0x278411682330162 0x242ac84930402 0xe5c1cc87a712a6 0x48424c816d02ea)) (q (w 0x5740a681510292 0x62c46483aa8243 0x1d7c6b088628293 0x5b62278524829b) (w 0x94c12483d50395 0x24444f0821282eb 0x8064088cca836b 0x27845fd8b0108b1))) (q (q (w 0x77c5994213849e 0x33a40248b848467 0x1a5c368864b0632 0xc3211bc001121e) (w 0x7b41b28587053a 0x237418a8317059a 0xd2c5cd428f929a 0x17fc448429d80e2)) (q (w 0x1d0a182c68111ba 0x9f414a80b5053e 0x354c21a8841060a 0x169431785e1083a) (w 0x119c16b81ff061a 0x64415824907c6 0x132c00283f50fee 0x7b41fe85631732)))))) (q (q (q (q (q (w 0x8ec08982050042 0xd944e1834b0866 0x861f484c90606 0x2c1bd83f9024d) (w 0xdb426240b586ca 0x8420ffc34b053a 0x9f626083e10936 0x9f441585af0d19)) (q (w 0xd9401081ff0866 0x876111821c83ff 0x7040e38cc30fb9 0x1fc0a082128447) (w 0x62a13ec64b0da2 0x44a14ec31512e6 0x86010802b07d2 0x44e14b82f70441))) (q (q (w 0x8863a481a50f61 0x212a14fc1511119 0x1945cb42f7883e 0x196129852f06ca) (w 0xc160a981550dd1 0x1e3c3d8819b1131 0xc560a988348623 0x226419f81a10a39)) (q (w 0x141c26584e9116e 0x1ec40d0889886db 0xb442c9838486f7 0x141441a800706ce) (w 0xc56005831506ea 0x14921cbc9030c05 0x42c1eb43a98e82 0xefe0fa80d68777)))) (q (q (q (w 0xf0620088c90c95 0x22321e1c10b0989 0x400143c5862a 0xf56000863a8007) (w 0x1aba1ebc0010c79 0x435843f38002 0xfe6000863287eb 0x3221ffc0011535)) (q (w 0x428540c98002 0x107e0008652883b 0x13a219c0010b61 0x426e404f8002) (w 0x560008014886b 0xdda21fc0011af1 0x40b343778002 0x5ae000816a82cf))) (q (q (w 0x15da000c0010051 0xf1437440298242 0xe12228c065078b 0xf1444683050982) (w 0x292c24f851888b3 0x164181830509fe 0x11641e2888d05c2 0xc141f043c588a2)) (q (w 0x324a182c3c5111a 0x19a42b783c5886e 0x226438987490376 0x120c26584390136) (w 0xc0c264802310de 0x120c2658bbc886f 0x196c36d8899060a 0x207421b876b1272))))) (q (q (q (q (w 0x226221bc30502ba 0x62c32d86db177a 0xc44265843701da 0x143c781590906) (w 0xa7c0a08305000e 0xe5463141598f62 0x1b9c57d833c853f 0xcfc1b685230bc2)) (q (w 0x1ec444c88b706f6 0x141c1e780690ed6 0x292c26580ed021e 0x120c28283e109fe) (w 0x1c0ac888d0606 0x5660ae881d060a 0x5433f80490315 0x1b9c352890f0ca2))) (q (q (w 0x20743b5852313de 0x454087850700d2 0xf8427f8a4b01da 0xc5418187e11146) (w 0x1a60d384830996 0x1b6c08f81650a45 0x24e432f865b0c9e 0x69c19b80f3074e)) (q (w 0xb408a832a823f 0x165c5ce826082cb 0x5443c7811f0ed6 0x56442580690282) (w 0x207424184cb1132 0x1ec41818a0f02ca 0x1a464686e880d3 0x1a644683150606)))) (q (q (q (w 0x16202fc62f00bd 0x65414340598016 0x629a8000823f 0x2fda0b2c1a505f5) (w 0x6842e34195802e 0xb6e26a82da850f 0x1ce43ce81a51059 0xc1618184fe85f7)) (q (w 0x19a218ac5af00f9 0x124c554436d8066 0xd9425c437b805a 0xf3e22a80d0874f) (w 0x10de1ef84d5134d 0x1d62127c24f0031 0x114641c8d4114b6 0xab615682ab16bd))) (q (q (w 0x1f6222cc10b0b95 0xcc1464147828e 0x34443ce446f821e 0x151c2c982188923) (w 0x1ffc1c083670606 0x1e743d38c2902a2 0x125e0d081a90c5e 0x6a424b83950f39)) (q (w 0x1b920d4c62d0342 0x1d8a1b7c15d06de 0x30c20d4c1a903a2 0xa7c41640b5816a) (w 0x6a40ce811f056e 0x20b4614888483a3 0x6a41b78cd305f2 0xdbc669839b077a))))))) (q (q (q (q (q (q (w 0xbe60d481930c5a 0x125e0d4887f1059 0x89c24dc5871861 0x6a417c8497046a) (w 0x5fc17e8986846b 0x30fc0a3839b00d6 0x51e15e82c119a6 0x2e8c48988cd062d)) (q (w 0x27c11d8021112e 0x18b444e833f028e 0x1ea4079829502ba 0xb043b2801919a6) (w 0x64c11a882d057a 0x7440d4815d014e 0x6a61b28b14828f 0x51e0ce8147023d))) (q (q (w 0x746087805903b1 0x26c217825d1055 0xc1c0bc812f09d6 0x74409a8171027a) (w 0xec1b08d4713ee 0x64c0a382c10f92 0x1d449987da825f 0x2c405c840708ea)) (q (w 0x39c0968125078e 0x2eca092c3bd02b6 0x1cc0ed81870262 0x5e6639807c82e3) (w 0x4bc0ae839b073a 0x4bc0ae817883a3 0x64c0e883bd06ba 0x79c0b84179828e)))) (q (q (q (w 0x76c01988e1078e 0x4b449980ba83b3 0x53c0c2817f03ce 0x5e403981d900b2) (w 0x64c0e883bd028e 0x122c2758c36825b 0x744096810b01c6 0x1312096c193028e)) (q (w 0x301422380dd0266 0x38c00780730b6a 0x1312005c00b0216 0x2eda0bcc15b032a) (w 0x5e404d813302f6 0x2a5c639415b82b6 0x654092847d16b2 0xd8c0ad8131098a))) (q (q (w 0xef41ae800b11b6 0x1643ea412582ba 0xd740058125021e 0x4bc0c98147077a) (w 0x4bc0968d33025a 0x31cc132847a8017 0xf1c00b8170824b 0x155c5a281db0066)) (q (w 0x155c13581d9072a 0xe541ae812500e6 0x51c0058b450c5a 0x2a2a005c12f0326) (w 0x5c0674125821e 0x27dc01e80ab0916 0x53c00b40ab81ca 0x774035817f030e))))) (q (q (q (q (w 0xd7407281250156 0x31cc2348be280d7 0x64c0a3806b0157 0x2c15e82c5025e) (w 0x1ac1cd80aa80d7 0x4bc00582c5057a 0x2f5c0cd8cd28017 0x2bac262406b942a)) (q (w 0x10e444240ab9742 0x2ac04d80770162 0x64c2e484590066 0x274465080ba80ef) (w 0x2ae036809b0266 0x17403083a31109 0x1b603682bd0162 0x1b409584d70b9d))) (q (q (w 0x1dc05581470326 0x64c15e8147077a 0x1c05a406d8336 0xef41b1819b00da) (w 0x2c3e4806b057a 0x72036c1470326 0x1242036c06d0016 0x12a43d3407797ba)) (q (w 0x240438a854d1776 0xb34189869312ba 0x15943ce824906fa 0x1ed412587af03ea) (w 0x18bc3d880770032 0x57405387a9065a 0x1b415e83bd06c6 0x51c3e4806b0326)))) (q (q (q (w 0xe4c3ce406d8016 0x183c1cf407780da 0x1de03b806d0016 0x2c416819b0039) (w 0x54c07540ab80ee 0x11641f8813507c2 0xec2e78303191a 0x51c1b0801d0336)) (q (w 0x2ac1c9806b0326 0x1ae03b806d0016 0x20b2036c30b0249 0x1de005877b0286) (w 0x54c0e5806d0679 0xb5c04f83330606 0xd743d3824b00aa 0x51c03580770326))) (q (q (w 0x2ae0ff8c3080db 0x66c16b898708b2 0x1dc1c8801d00da 0x2e0a3800b00d6) (w 0x7940f0862f0591 0x2c65f839b077a 0x1ae0c9814706ba 0x78409c810b03b9)) (q (w 0x65401184c880db 0x43c470813503ce 0x1640364077800e 0x3941ae81e10272) (w 0x110402d899080db 0x1b403b807b030e 0x51c072835d00d6 0x32fc1cd819303ca)))))) (q (q (q (q (q (w 0x15bc56e406b8016 0x60c0c3805b00d6 0x3941cd806d00ee 0x51c0c981e506ba) (w 0x22035c00b197e 0xde0878475006e 0x51c08580590021 0x131a02cc00b197e)) (q (w 0x26c09b806d8046 0x1de087803700f2 0xd8409a822f0779 0x11dc355812280f7) (w 0x37403d800f00f2 0x15c03b80590022 0x51c0c98183030e 0x3e035800b197e))) (q (q (w 0x32fc00783951055 0x52c008400f8016 0x109a02bccbf029e 0x10402b818100b6) (w 0x1641d88139026a 0x51c0c9839d006e 0x3c035800b197e 0x8c4e980708083)) (q (w 0x1e404d81370072 0x61c02b810f006e 0x64c00780410306 0x1ac0058cbf028e) (w 0x13ac0878bf8801f 0x4dc20284c68047 0x79c275802300b2 0x2c65f81470326)))) (q (q (q (w 0x3e0078017001e 0x8e004800d0021 0xde0a3810f00b1 0x10c1178d4705f5) (w 0xdc09e84c7080a 0x2c65f81470326 0x51c0c9813d00da 0x26c44324039806e)) (q (w 0xe040a8888b13ae 0x1d045d682fb02b2 0x18bc65f83d907d2 0x574005862d0566) (w 0xdac5f140418032 0x11a41ce862f06fa 0x51c00780e30046 0xbec005806b197e))) (q (q (w 0x11a401b80410992 0xe740c983bd055a 0x1ac00780e30046 0x1060a3800b197e) (w 0x104008841904dd 0x64c011839d077a 0x32fc00780e300d6 0x2c0a380390136)) (q (w 0x10e00582fa8083 0x1e9c02bc1e7015d 0x69402b874280b3 0x26c275805780b2) (w 0x2c65f81470072 0x2d1411882250936 0x2c0a38cbf0086 0x15c03840398082))))) (q (q (q (q (w 0x2c65f80e711c2 0xbea020c147001e 0x8c02080110aae 0x51c00780e306c2) (w 0xe4005806b197e 0x2c01b80aa8017 0x3e04d84d68017 0x135c1818b370135)) (q (w 0x73c0e6847c8023 0x2e421d80b08047 0x2d7c1b6809a806f 0x2c0c9856f0e42) (w 0x1c8201cc4390906 0x120c01c81e709d6 0x2201cc00b035a 0x2ec0c2822d04da))) (q (q (w 0x241f289da8083 0x10e03a807300e2 0x64c0198bb30165 0x2c390800b16be) (w 0x166005872080af 0x4f409b80e70085 0x43c5af803308de 0x2c0c9805700b2)) (q (w 0x225a021c00b035a 0x2b40c3405798ee 0x240728453024a 0x13b408783690586) (w 0x1d40c980330176 0x10c5af81ad0136 0x10419440598016 0x1c002855902be)))) (q (q (q (w 0x26405d82c7004e 0x6b403a81930166 0x15d4340400796be 0x15940fa88410502) (w 0x7fc02b402780fe 0xbdc00380a7004e 0x43c01c806f00b2 0x2ec14a84ed0a1e)) (q (w 0xcc05980990032 0x6b404d80750326 0x1c84021800b16be 0x2c5af40078016) (w 0x9c0198720804f 0x8b423440278016 0x90a01cc2910526 0x11bc09e822d08d2))) (q (q (w 0x2ecc4708071006e 0x9c087813701ce 0x2d7c00381ad0e42 0x16ea013c1930016) (w 0x13b431840379382 0x9c5af84e7088a 0x1e003800b0e42 0x62013c10b03ed)) (q (w 0xaec00c4041998a 0x1660058d368087 0xf427880611891 0x292c1dd81e70196) (w 0x54418183050746 0x6b439080070326 0x304402c800b16be 0x94424240078016)))))))) (q (q (q (q (q (q (q (w 0x1052005c0070326 0x62001c0030d6e 0x2f6400c4059855e 0xc6416682dc80b7) (w 0x62030c1f50e12 0x1874177406b9216 0x1b61a48a91013a 0x62037c28f0dbd)) (q (w 0x232413e407384fa 0x84c00c4077894e 0x55c1cc843c80f3 0x1ae13e806a80f7) (w 0x8ca04ec1690031 0x2faa055c15d0556 0xabc12040ad86be 0x2c636f8370815f))) (q (q (w 0x19a059c1051011 0xdc443940b592de 0xf5c37740bb986a 0x1e5c23d40cf8a56) (w 0xfb2071c36503fe 0x2db457780e3054e 0x2061b282090102 0x3b408281ff0095)) (q (w 0x3ae4a1852281c7 0x2fa085c57907f9 0x14dc2db40bf86ca 0x143429241238a6a) (w 0x10d40b54125889e 0x4941a0863f0257 0x186c1ff80da825b 0x1b9c38f8a8106e2)))) (q (q (q (w 0x4be0fc872a81b7 0x40c07e866f07f2 0x242c0c6829b15fa 0x191c48783770e06) (w 0x6468c80db0d4a 0x20bc2a1830f0102 0x2062d688390f7e 0x2cc548828f0161)) (q (w 0x20a404088090392 0x20e4415824d0096 0x1b145e24081905a 0xa840c8804f0826) (w 0x11543df882f1a32 0x38c03787f0809f 0x20c40481c90096 0x11540278019017e))) (q (q (w 0x20e44168081106a 0x208c41383651056 0xdcc20483a6809f 0x1a7a037c365074a) (w 0xf9c4e24081851e 0x13e69b804e8107 0x2c641c83711059 0x2ce1b880bb116d)) (q (w 0x2ee29a853714ed 0x2a041fa84db02d5 0x73c10840bf824a 0x4040c740db839a) (w 0x70417a87e08263 0xfcc20e816c8267 0x4d61c481d70c7e 0x38209cc2710651))))) (q (q (q (q (w 0x2cbc1ee4143822a 0xf820a3c4d308aa 0xb4c01c414b8286 0x4541038b910652) (w 0x9c401c414f8032 0xb4c19540398272 0x287201cc2710072 0x79c1ec856f0826)) (q (w 0x50c5e98a390992 0x4e618180e10296 0x67c1b8858118b1 0x41401f414b81c2) (w 0x132c283835482af 0x620accd77186a 0x34640a740998132 0xc0c51c84c907de))) (q (q (w 0x106c3e0414f80fe 0xf841d188bd022a 0x6403f8038822b 0x104c4a38ce70896) (w 0x56e01f86a90da6 0xc744ce82ed1755 0x52a0afc10d04e2 0x251c36d844b0826)) (q (w 0x197c330865b12d2 0xffc57f83ac8297 0x1c0c0588a810c46 0x1efc417869b0db6) (w 0x3162058c82d1072 0x26644b7844b139a 0x6240af80190162 0x20d43ac810d02b6)))) (q (q (q (w 0x20a4070814700da 0x209c4198839105a 0x50408a804b18a6 0x108402880028163) (w 0x4e2001cbaf0896 0x20b441c8143029e 0x13c41580b1104e 0x4560a5818c80a3)) (q (w 0x1fc68c80390031 0x20a44b680ed022a 0x209c4198839105a 0x2c4028804b18a6) (w 0xa01cc82b009e 0x9c3e040038206 0x30c2284051821e 0x20e441680510eb2))) (q (q (w 0xc1420d85071012 0x20ac02783e10746 0x1032028c1410072 0x20a4548851d0c3a) (w 0x2c60258839105a 0xe40e4880900a2 0x132c241855280a3 0x168c31c8603017a)) (q (w 0xe3430e81f311ba 0xa7432f80df0716 0x20bc0c5814919ba 0x202441988390f7e) (w 0x20ac01c80510392 0x14543bd4051809e 0x20b420b82610ade 0x135c3ac84cb0136)))))) (q (q (q (q (q (w 0x20ac02880ed01e6 0x2c401c81c91012 0x208c01c88090392 0xe40d38c308073) (w 0x209a01cc823009e 0x23c098404f9316 0x243c546818e80a3 0x23e36d89990dce)) (q (w 0x9d2058caad0a01 0xd945b2820b0636 0x5741fb40bd8c5e 0x12c69f87f08187) (w 0x1b6c41c882d0186 0x2f400c890b0cb6 0x18b441380e31056 0x30e2888ae2817b))) (q (q (w 0x2f60ae80bd1011 0x4f206fc4f30695 0xb3419682d11512 0xf40f68319062e) (w 0x105c190807115de 0x2ed2071c3650836 0x2c423680e312ca 0x38e1b28105024e)) (q (w 0x10241e484fb074d 0x18c41480e313f2 0x1c025819300de 0x69439c815d014e) (w 0xd9405e882d03c6 0x20aa037c62f1056 0xd9457687c10636 0x1bc31682b71652)))) (q (q (q (w 0x2f441681a50e72 0x1bdc28380ea80df 0xf6404d854b0bc6 0x135c2648a190eb2) (w 0x20e418180ed01e6 0x71c06740bd80c6 0xc5c1758432819f 0x1240fa808d0632)) (q (w 0x1f429480bc8093 0x2024082804b1056 0x20d42b2882d02ba 0x18c41c806f1066) (w 0x153413d85ba817b 0x14a41e788c51382 0x1f418186db0dc2 0x20b40ae882b02b2))) (q (q (w 0x1bc4198565104e 0x296203ec0631072 0x1f4025882907be 0x20b4413804f017a) (w 0x18c0378833106a 0x62c024818e809f 0xb7a03ec90f0d2e 0x270438a8a770c32)) (q (w 0x209c01f86d312de 0x1bc41988350aca 0x12c08280631072 0x13c0ae8809000e) (w 0xba4007404f905a 0x13e317804e801f 0x30d41ef80bb0489 0x1be26884cd08aa))))) (q (q (q (q (w 0x1e7205dc47f0785 0x1a5c1df404f809e 0xa8c5c640bd8dae 0x1e3c397878d010a) (w 0xcc431f40858f02 0x3ae31587b481c7 0x6208ac1cf0fdd 0x7f400c4131840e)) (q (w 0x51e14580188273 0x620a4c2b90031 0x25c00c414b8562 0x53e13c8b14812f) (w 0x62026c2790099 0x9e4107415b9322 0x5a6172801882bf 0x620b5cacf0031))) (q (q (w 0x2f9400c416d9696 0x5e6647801882e3 0x2a920bfc4c30031 0x32dc00c418184f2) (w 0x61636480188307 0x620c4c9930031 0x2bb400c41918862 0x67e13c87e6832b)) (q (w 0x620d2cb3d0031 0x9e410a41198232 0x72618f8018838f 0x620e6c9850031) (w 0x74c00c41b38366 0x74612f8018839f 0x620e9c3510031 0x6bc00c41d7920a)))) (q (q (q (w 0x76610f8018835f 0x620edc2790569 0x2bc00c4197832e 0x6c60d88018815f) (w 0x6203dc07b0031 0x32d400c41b5836a 0x6a613c81a883c7 0x62055c0ab0031)) (q (w 0x1dc00c41e5853e 0x1de003804a8033 0x148403b80a90191 0x26644b789431aee) (w 0x159430287150e3a 0x13c01c879c8153 0xc5c4bd89f28073 0x13e0fa895d118a))) (q (q (w 0x3fc24686b308e1 0x12d425886030a56 0x240436a87150e12 0x326349869512ba) (w 0x2f5a0b3c1670a49 0xe2056c0ad165a 0x1334000403980c6 0x13bc07784aa8003)) (q (w 0x14ba031c38f06e6 0x158c2c340ef9692 0x8a40a741e783da 0x53e1b281eb0b0e) (w 0x27540f5c22708e5 0x16da0f9c13d051a 0x16741fd41f98542 0x2ee27680ba83fb))))))) (q (q (q (q (q (q (w 0x562059c0b30095 0x49409542079286 0x117c20d8546824b 0x51c0c1813903a6) (w 0x16c04f8c730296 0x16e01c81d7049e 0xa540d6811d16dd 0x159403c86ad02a2)) (q (w 0x213c42188490026 0xe4127805b1096 0x414571405b8a8a 0x5fc0d6811d0096) (w 0x6d422a814102a2 0x212c3cf884300f2 0xe4009883d1016 0xe1c212873e8027))) (q (q (w 0x1e40d281d30132 0x2d84025412b8072 0xa54366817f075a 0x5040c181511572) (w 0x21bc3d188670256 0x4c199824f101e 0x4ae01c805b0c5a 0xdac3a081111861)) (q (w 0x74c22f807f0132 0x82601c833300f2 0x16e409182630269 0x170c1d6821b0446) (w 0x1a9450686db0e0e 0x1afc4cc84cd09a2 0x115445f85bf0d8a 0xb9a091c03907be)))) (q (q (q (w 0x16ac3f58b37070e 0x93c0ad826f0b3a 0x4d601c829503ae 0x48c3d78c9f0185) (w 0x14a422a81350826 0x30e01c829503ae 0x20743d88b6115c1 0x5fc0258c310186)) (q (w 0x54c14a801d04ea 0x8240a0818302a2 0x75c199824f0256 0xe402d862d0026) (w 0x1e404c81d28027 0x4c0d68b5f02a2 0xe402d862d0666 0x9b410e82748027))) (q (q (w 0x12642bb851f0366 0x93c02d80130666 0x66c0e740138072 0x2c4c01c405b8356) (w 0x16e02d80388187 0xe2091c2d70071 0x92401c412b8722 0x56e1298038826b)) (q (w 0xe20d5c24f0071 0x55401c41cf86ce 0x54e0a9803882ab 0xe20a8c1510071) (w 0xe5401c420986f2 0x83e1be80388417 0xe2109c3810071 0xdfc01c42158706))))) (q (q (q (q (w 0x8761c280388437 0xe2016c02d0071 0xb8401c421f8726 0x89612380388447) (w 0xe2113c3990071 0xed401c42298c92 0x8be3ff8038845b 0xe2026c04d0071)) (q (w 0x68c01c4231947a 0x8ce5cb80388347 0xe211ac4670071 0x289c01c424188f2) (w 0x5b60b680388487 0xe2122cd270071 0x2fcc01c42479882 0x9361e980388493))) (q (q (w 0xe2127cc8d0071 0x126401c4251892a 0x97624e803884a7 0xe212fc4af0071) (w 0x5fc01c42638666 0x9ae256803882ff 0xe2137c5090071 0x149c01c42718a3e)) (q (w 0x60e0c1803884f3 0xe213dc5310071 0x21fc01c427d9572 0xa465ca80388517) (w 0xe2149c5550071 0x351c01c429d9a72 0xa9e6448038853f 0xe2155c4890071)))) (q (q (q (w 0x116c01c42ad8aee 0x6960d28038855f 0xe2158c45f0071 0x359c01c42b588ba) (w 0x46608c8038856f 0xe215cc58b0071 0xd401c42bb8b86 0x7360e68038806b)) (q (w 0xe20d9c1b30071 0x25401c40b7816e 0x6660cc8038812b 0xe2162c8ff0071) (w 0x16bc01c42c78946 0x9a613480388593 0xe202ac0550071 0x74c01c409f813e))) (q (q (w 0xb4e2d9803883a7 0xe20ebc1d70071 0x30a401c41af835e 0x36606c803885af) (w 0xe20ecc1d90071 0x65c01c42898512 0xb765808038832f 0xe216fc4930071)) (q (w 0x2bc01c42cb8596 0xb863338038815f 0xe204ec09d0071 0x48401c407b80f6) (w 0xa601480388243 0xe20bac1750071 0x1e401c41b5836a 0x1ce039803880f3)))))) (q (q (q (q (q (w 0xe2032c0650071 0xdec01c406980d2 0x1ae035803885cb 0xe20f2c1e50071) (w 0x2d436d40198032 0x21ca01cc7f109a6 0xe445982a913ca 0x86401140398e82)) (q (w 0x8e181831508c6 0x2da02dc16100b5 0x21ca05ac35903f6 0x134c3da88b3137e) (w 0x7ee02580671302 0xeb440586d10f3d 0x210a10cc6a5121e 0x20543d486630032))) (q (q (w 0x12c10c86e70b8a 0x10c1d081dd02fe 0x54c0d982950292 0x7341c3814102a2) (w 0x74a021c20f043a 0x51c0b5813904c6 0x48c11181d104ca 0x6ac00980af0086)) (q (w 0x5e404c81d28087 0x6b45af81510322 0x4c0d5862f0e42 0x18ac00940438086) (w 0x6ac15640438086 0x7640988322815f 0x83c1d0824903ba 0x54c0c18059049a)))) (q (q (q (w 0x61415a80af02aa 0x4c021815d0356 0x52c14f801c8027 0x6544a183a88087) (w 0x4e42a682750dee 0x15940a3852903da 0xabc446888b03ae 0xadc12181691816)) (q (w 0xb740d181970026 0x16631881ab043a 0x16c60882b70039 0x221400981ab00b2) (w 0x27e40b640598026 0x302c36d80b2815f 0x79432d80d503ee 0x1fc0a5818d02d6))) (q (q (w 0x27c05581af18e6 0x18c405781ab0282 0x2ce02c80130f4e 0x27c3b1804318e5) (w 0x6ac05780ab0342 0x2cc02d8c110f4e 0x4c44280590026 0x31940ec829c8087)) (q (w 0x131c017824480b3 0x3cc3b1402f9766 0x16e26584ed14ea 0x1640fb802f04e9) (w 0x1740da405983ae 0x16602d8059000a 0x2b643a1809704e9 0x68c1c3836b084a))))) (q (q (q (q (w 0x6ac03c81a50562 0x16202dc06903ae 0x204c4db805b0282 0x10c009862d1082) (w 0x16e0378d7680b3 0x1b6c446888b10ca 0x198432d89c1128e 0x204c02c804b00e6)) (q (w 0x1fc03c40598026 0x1760c5818f0282 0x16600980590f4d 0x10c009862d1821) (w 0x10e009888500b2 0xbc2658a910a45 0xf5c0fb80470faa 0x14405f80ed01f6))) (q (q (w 0x12c32d894300ba 0xaec00c869b0d46 0x1f4c44388410672 0x1e9c40988651122) (w 0x221400980430c5e 0x6602180130c56 0x5b404c829d03a5 0x6b45af804102f2)) (q (w 0x4c0d5862f0032 0x55c42440198086 0xbe427880b107a 0xc0447d8a8f0361) (w 0x319406e832704be 0x2a7c31881890aa6 0xb415682530052 0x640ae80130356)))) (q (q (q (w 0xeb403f84608083 0x243c3d38841031a 0x306461a86e70d4a 0x94c0148141070e) (w 0xd40ae81ab0562 0x4c3158119005a 0x4c44280190082 0x5c414e807a8087)) (q (w 0x1c39081ad01b2 0x10405a802d0086 0x4e009801902ba 0x33a411b805119f1) (w 0x1b2a00cc1050d2e 0x31ca020c15302aa 0x78c0eb823105ba 0x10e31881ab0026))) (q (q (w 0x9ea028c9610755 0xbfa02cc375069e 0xb7410e826504e6 0x10c0d581c90426) (w 0x10a40b540438026 0x6ac009840906ca 0x27400940438086 0x322a009c0430c56)) (q (w 0x802021c3610376 0xa8417a827f1226 0x1be11d821c80bb 0x16a030c061096d) (w 0x16e4a489430e0e 0x1ce0e181330f85 0x17dc4d684230869 0xcfc1cb40799962))))))))) (q (q (q (q (q (q (q (q (w 0x1de203dc0d709b2 0x14442098507054e 0x1b9c3628bc5186a 0xa6c09680f880ff) (w 0x1b6c04bc125052e 0x19bc09740998d36 0xa6c57f8afd07aa 0x25ac01f409d9762)) (q (w 0xf7c001403f9216 0x7e44514003818a 0x3172055c5350a6e 0xd6c05b40af82ba) (w 0x4d411382148167 0x332c0b7875e816b 0x3161ef8060816f 0xd940ff82c9022d))) (q (q (w 0x6443b818e81ab 0xf6425a86d7121e 0x92c2b6815f03da 0x66025801306ca) (w 0x212206ac02101a9 0x1e7c405883d0a2e 0x8346658d7081af 0x35e06b875a81b3)) (q (w 0x257443b8093016d 0x246c150869b11b2 0x3b40a08094816f 0xd4009890b031a) (w 0x37601a80130126 0x20f43ad8177050d 0x98420f40f99086 0x1d7c133814d0182)))) (q (q (q (w 0x33b432d864f0f96 0x1a7c043808d0126 0xa8448d88d90d36 0x196c04c408d8a36) (w 0x1f8440e864b11b2 0x2264437876b1146 0x146c025808d1456 0x27040fe82fe811b)) (q (w 0x70411d825b05e2 0x1f5c2b5893f0cc2 0xa842a180931216 0xcdc40740c18026) (w 0x30448a41178ebe 0x4c07c808d022e 0x35428d804b0496 0x3062fa862b0e42))) (q (q (w 0x1c84025808d01f1 0x3e6147865e811b 0x202c41e884f00d6 0x15ec24041198496) (w 0xecc00d83cd0012 0x1d7a096c365058a 0x194443487cb002a 0x21c04986a5121e)) (q (w 0x11b425985d10dae 0x640468119025a 0x1c8406088790b82 0x146c025824b0026) (w 0xa3c40e401581aa 0x236432f82a1116e 0x21e00980931216 0x203c43980811235))))) (q (q (q (q (w 0x4c08c808710de 0x1fc5d140818496 0x24c5ae8cd913ae 0x203a043c91b0d4a) (w 0x196c043875f01b2 0x21e05b891b0d36 0x1e8c3d481590f4d 0x246c3518943010e)) (q (w 0x1c84009801501ae 0x544182408780d2 0x32c4283811d1082 0x210c405883d0eb6) (w 0x23603480130f3e 0x275c5d186db02b1 0x4c48587d70cb6 0x135c1e78b62816f))) (q (q (w 0x2dc0768b090606 0x1a400980930542 0xcdc3cd40c1822e 0x23406080d98ea2) (w 0x21e3908015010e 0x1b6c12c863f0249 0x7d432d8ba90d3a 0x19fc19d833101e6)) (q (w 0x1d6c5e3884901ae 0x2114421880b107a 0x236390879f0f86 0x7d43b4889f012d) (w 0x24c46c83451746 0x242c32d86db0d36 0x205404b87568183 0x1b6c5d880c1102e)))) (q (q (q (w 0x198432d86830d36 0x25e04988d91216 0x132c0a882610e9d 0x1d943b184d707c2) (w 0x2c22060c0ed01e6 0x4c04b80c10112 0x1c044f184428183 0xeac519861d0dde)) (q (w 0xa6c37c871f0d36 0xc5c6ad807d12ba 0x203c665886d01e6 0x21a43e588670ebe) (w 0x3062d680130182 0x258c18b895d0131 0x13c294821081af 0x1e9c1898303059a))) (q (q (w 0x1eac3ca809912ba 0xf5a027c01303ea 0x250c14081250116 0xebc34d86a311d6) (w 0x35c07880f7009e 0x1ea43cd87af03ea 0x1e543d587510f46 0x10aa027c0130182)) (q (w 0x1c84043804f0c56 0x13e0098015011a 0x1443738623146d 0x203c665886d00fa) (w 0x4c04b88670ebe 0x1ebc0fa80d680a3 0x1d443d187a90f36 0x4c02887950f56)))))) (q (q (q (q (q (w 0xcdc062876880a3 0x28344b4894d0026 0x1d5c16d881a810f 0x242c32f8087102a) (w 0x14408b80d90026 0x234027804b0a36 0x5600a80130e42 0x2a640948bbf02c5)) (q (w 0xb940ba82030612 0x9bc207875304ba 0xb41b2857d04a2 0x14616384c8809f) (w 0xb4c18180a10f8a 0x10dc41f819f1082 0x2f1c4248013006a 0x4c3cf88430eb6))) (q (q (w 0x21e3908015009e 0x1e1c3a787890131 0xebc1c382b90242 0x196c34d8a570756) (w 0x37433086831762 0x23600980350126 0xe84141823b0051 0xb940f081df03da)) (q (w 0x25e009804d04ba 0x1a0c04b832d0119 0xd404980dd0cc2 0x1a8a046c04f0026) (w 0x4c48d87a7040e 0x3840a180508133 0x18ac3d387b50606 0x13c01a80990f62)))) (q (q (q (w 0x3ac3d840518f52 0xd426a803100da 0x1443d240318026 0xc63d487510062) (w 0xa84014823b11a5 0x7b41c387b10742 0xb9431581e103be 0xcb40b9804d04ba)) (q (w 0x1c84043808d0062 0x5600a804f0026 0x1c5418b81e70c09 0x119436b896f0d2e) (w 0x13541b28b8b07b2 0x1c449883e28063 0xe9420b81350396 0x2c4119823504f2))) (q (q (w 0x1202026c36500ca 0x1b0c1f183cb0afe 0x3bc1b28235026a 0xf3a028c36500ca) (w 0x21b444b806d8126 0x2272043c0130f5e 0x23643988b70bee 0x1d7c3b285f70ed5)) (q (w 0xf640188c548133 0x92c0098b8b067e 0x17dc40a403186ca 0x264018880f103a) (w 0x12c28d85c1011a 0x18b4125862f01aa 0xc600a815d0026 0x1b63b2806d0ebd))))) (q (q (q (q (w 0x38a046c62d0029 0x1e40e281f10532 0x115404980b708d6 0x204a03cc0f30026) (w 0x1e443940998112 0x153429a856511a2 0x7d4079807d0df2 0x8c294806d0026)) (q (w 0x574181824f010e 0x18bc03480130062 0xd12036c08d002a 0x275c4328891067e) (w 0x1b43b1801301e6 0x540ae8031011a 0x1ed456687a880db 0x1b43a887a30f5e))) (q (q (w 0x5431780690062 0x540ae8099011a 0x206c21b881480db 0x1e643b880f0eae) (w 0x1b6c1b8861b13c5 0x196c44b88b311ba 0x26607a8d450cbe 0x1f430d86e706e1)) (q (w 0x21b4439886700f6 0x1ee00980991996 0x1dbc3b4803f0ec9 0x574009807b0ebe) (w 0x2f4232407b802a 0x311c3d787b50f52 0x1ee009807b0ea2 0x170403d80790f35)))) (q (q (q (w 0x1b4025851b011a 0xc400a815d0026 0x1b611282428063 0xe9420b8205090d) (w 0x544091854704ca 0x1e61b2801505ae 0x1e436183d10289 0x1c1b282890aa6)) (q (w 0x54105822f0062 0xecc27b81b880f3 0x151c2c983a501d2 0x30c0a881230446) (w 0x1ee105862f05ae 0x1e9c3b182db10c9 0x1e42f881bf00f6 0x18bc0ae80770026))) (q (q (w 0x47c0ce862d06de 0x73a00ac0150062 0xc0c1088021049e 0x338c3e6403186ca) (w 0x3b422c85070d72 0x226415089ba80f3 0x1ea44218ba319da 0x20f408e8ce280f7)) (q (w 0x23640498cca811b 0x235c4f9409994fe 0x28ac64888af0c96 0xdc33040a18f62) (w 0x16a01bc06b08aa 0x28a02dc6f7118a 0xd142958259065e 0x192c0f7869d0fae))))))) (q (q (q (q (q (q (w 0x13d445180a1020a 0x212c51587e110de 0xb82035c0130f62 0xa841bb40a18a2a) (w 0x207443b880f00fe 0x1eec40b880b102a 0x2ec12780da80ff 0x28e00a85970606)) (q (w 0x1b5c37c894d00c1 0x16f4325807d0cbe 0x4c5e3883d1092 0x1e41aa40b1820a) (w 0x5400984d70906 0x212203cc303049e 0x2de41e884f007e 0x32e404c81130c05))) (q (q (w 0x22cc19c84d30782 0x237404981c507b6 0x2ee082890b0cbe 0x308c1a280010969) (w 0x113c05d81f507be 0x28340fd846d01a2 0x24c485865f12d2 0x602581050026)) (q (w 0x2a4429182e305dd 0x2664001818c8177 0xe37386db121e 0x212a05ec23d13d1) (w 0x59c5de408d811a 0x13845708d491402 0x4c0468aa30156 0x210c2708898811b)))) (q (q (q (w 0x1a6c36d8073011a 0x196c32b89c10d06 0x414368865d0cc2 0x54403f801d0026) (w 0x4c125804d0282 0x2b4a039c0a30096 0x24fc2b58a1304b6 0x11541ed8037038a)) (q (w 0xcbc15081050126 0x12602486d0806f 0x414009865b12ba 0x28cc21f8522811b) (w 0x10b454a80ab8c46 0x1f4373808d0d36 0x21b443487cb1376 0x26419a80371996))) (q (q (w 0x1ac058807b0542 0x12c2fa8013020a 0x28c009807f006f 0x8fc469406b80e6) (w 0xffc33e8a3312fa 0x15a437686ef0116 0x308c2958a130ace 0x7d402d87090542)) (q (w 0x1ebc3d887a31a16 0x1eac3cf879b0f52 0x12c039806b0f2a 0x1ae31880130146) (w 0x642e8846d0259 0x2f1c42784d30033 0x12c12580131086 0x1c41ec810a80e7))))) (q (q (q (q (w 0x11b41b98969096e 0x24c48580d10cbe 0x1ee1b28af10026 0x148a03ec4d30175) (w 0x1aec1ff83f3099a 0x7bc32d86db0156 0x24c48583db089e 0x41445587e910e6)) (q (w 0xf6436b84b480ff 0xce42698b69003e 0x1fc03d401f820a 0x18ac009801f10e6) (w 0x192a00fc10506ca 0x198c44e8ced01f2 0x4c0828073003e 0x18ac018804b0496))) (q (q (w 0x64125401f80d6 0xd0c04e40198096 0x1b9c03e864706ee 0xaaa039c7f114be) (w 0x20c038407b8836 0x154c096803306e6 0x113422b873700f6 0x6407e810300e6)) (q (w 0x208440788771302 0x1eec40b880b102a 0x9e4578804b003e 0x92c1b2803101be) (w 0x18ac00a80130a86 0xbcc676401f80d6 0x173414a893b178e 0x5ec2f981e10b12)))) (q (q (q (w 0x8242f1801d067a 0x26c0a081510476 0xfc4008800f0996 0x43c55588e107c2) (w 0x5418180270aa6 0x4600982630c56 0x467c807d10e5 0x4c0828c31016e)) (q (w 0xa5c05e40018096 0xd0c51983d70c7e 0xc03e80bf068e 0x21dc01f80fd0206) (w 0x2054410880f1036 0x43dd88171016 0x4c2d680110096 0x6035862b003e))) (q (q (w 0xf8413081510ee1 0x9c2a9810f054a 0x1ed403e804b0606 0x43cf870b0f52) (w 0x18ac00a801f04c6 0x43413a400180d6 0x18c401680150456 0x196c06e87b48007)) (q (w 0x112434d8c3100fa 0xf342c485cd00be 0x12c27d825f1532 0x9ac007859904da) (w 0x31cc13481350b4e 0xa4c196834d012a 0x13c16f810d133a 0xb4c001862b0aa6)))))) (q (q (q (q (q (w 0x600a800104e2 0x275c61a8623132d 0xa840498455011e 0x54276801310ca) (w 0x1e9c44280691082 0x3e01b88128007 0xd9401082c904e9 0x403280510023)) (q (w 0x7c0008002803f 0x7c000800e8007 0x191402440038006 0x4c3408685129a) (w 0xc3d3400f820a 0x442040038002 0x219420989a2803f 0x3b40af82ab07b2))) (q (q (w 0x4c0ff80210022 0xce4448403786ca 0xdc02581050102 0x4001824b003e) (w 0x1a7a00fc0011026 0x275c44585650aea 0x4c44883391236 0x7c44688131082)) (q (w 0xe82001c0010006 0x5d40f081df0052 0x42408681990302 0x4c115835b0166) (w 0x18c4027802d002a 0x7e31580038006 0x1a4c4a38ce510c9 0x15ec2c381ed0632)))) (q (q (q (w 0xb44209800d059a 0xf6425f82ab0036 0xb24076815f0aa6 0xb1400981ff0042) (w 0x24c00c401b86ca 0x2214448886509a6 0x7c00180010026 0x6c02581050096)) (q (w 0x204c00f80030002 0xafc2e640198002 0x6e60184110b4e 0xf5c2a8848f017d) (w 0xf642a98047019e 0x26c03884c711c2 0x2fa010c01507e2 0x1a7c36f84011466))) (q (q (w 0x16942e685630aea 0xb0c3e988870042 0x40407d888b042e 0xd1407683f1088a) (w 0xce42d08743002a 0x137a01bc01313ae 0x4c2d285cd0452 0x1f4c4438020808f)) (q (w 0x300c00d8123008e 0x4041f88445006e 0xd143a180ed01f6 0x222c43285a10126) (w 0x54013888513ae 0x6e00988910672 0x2244445803f10c9 0x860258105110a))))) (q (q (q (q (w 0x4c42088130036 0x7c00c80030002 0x2ba00cc0010f4e 0x11241568029153e) (w 0x31cc13481350b4e 0xcb41ab834d04de 0x196c341869b012e 0x4c06e80930cc2)) (q (w 0x18ac01a8001002a 0x1e9c00c8003009e 0x54402640018002 0x18ac00081ad1822) (w 0xf401581f28007 0xa2403880cb15de 0x544050807b074a 0x2d7c0d68193002a))) (q (q (w 0x400380df06ca 0x40018c110033 0x25a450680608037 0x1b1435f8697003f) (w 0x1cb45e385bd050a 0x210c03b80070026 0x6c03b810500ae 0xbda015c001014e)) (q (w 0x401580358c56 0x339c5d287088057 0x191c4a389010506 0xbc5e386d70da6) (w 0x29c0fa80770e5a 0x15c01580130002 0x6e00088430036 0x69c00180191109)))) (q (q (q (w 0x7a001c0010036 0xf7c1408681129a 0x4c03b872d19da 0x29c03b81050542) (w 0x15c00d81a71746 0xd400980010006 0x133c06640198002 0xa0c25a84b700a6)) (q (w 0x33b41ef8ce71ac6 0x251c32286d50e5a 0x33a434986950d06 0x2e8c00c850f0cc6) (w 0x6c0d3800300ae 0x6b40b08013020a 0xe0008077014e 0x8ec12382d500b9))) (q (q (w 0x4fc10d821d02fa 0x4c0318071007a 0x5405081e902a2 0x141200cc24b188e) (w 0x1a4c2368947124e 0x6200dc31918d6 0x6c16680b51a06 0x4c3d781f5002a)) (q (w 0x661258c4702a2 0x19ec37c864719e5 0x33c1ea82570e12 0x6407680ff015a) (w 0xa84509808b0122 0x1dc0c982f71a16 0x1ebc0fa879f0f2a 0x7a400980a70496)))))))) (q (q (q (q (q (q (w 0x5400081ad0142 0x45af872d0c56 0xc3d380030f52 0x7d403782828033) (w 0xd4a00dc2cd0026 0x1c242f0846d0a52 0x25a4506860300ce 0x180a00fc01311ba)) (q (w 0x231416787150bca 0x33c1ea87090d16 0x22c00d402b8026 0x41c00f86810056) (w 0x24b418b82cd018e 0x5443968c470192 0x7d43cf8795035a 0x4c053824b0f5e))) (q (q (w 0x6428784d30e16 0xc3d4800100ee 0x72a001c0030f4e 0x6600a8109021a) (w 0x8b4193831d03d5 0xa40ad81350032 0x6b40018015005a 0xb6405c40018002)) (q (w 0x4f41b083b70352 0x18bc0a780150376 0xe000815d0026 0x104c0a08a610ff1) (w 0x11ec2c18231059a 0xa34196836108ea 0x53c1258015027a 0xc5d6815d0c5e)))) (q (q (q (w 0x41b283eb1732 0xdcc3dc40198026 0x4ec069830d064a 0x400a81b70772) (w 0x32fc09a80c28037 0x6c09e801908ea 0xfac5cc80030e82 0x9e42a980df029e)) (q (w 0xd9403280310c5a 0x18bc0ae80150026 0x154006401b8002 0x12f2006c00102aa) (w 0x1f2401d80430416 0x154036800d080e 0x57408d855302aa 0x3600a80010376))) (q (q (w 0x178a00fc62d0001 0x10e4019809b078a 0x93c034855300f2 0x1c18180270c5e) (w 0x5400081bb0036 0x1641204029803e 0x102c2c2402b8446 0x71c0128239027a)) (q (w 0x40ae80150026 0x941458c0e804b 0xcc23a80090582 0x5400081bb000a) (w 0x14015800c800b 0x26000823100aa 0x206c4c08b1d0151 0x1eec407881d1042))))) (q (q (q (q (w 0x30c419682cd0d4e 0x87c1488135041e 0x57402580150376 0x3c489400d8002) (w 0x24ec049887710da 0x27c1de823b052a 0x4c23a80050256 0x40ae80150376)) (q (w 0x1c14082803e801f 0x1043de827d0fb2 0x12c009800d001e 0x54c0a0800102ba) (w 0x7c014800902aa 0x16c2a7400d8036 0x1ec462381f50aca 0x1ea43d187af0f6a))) (q (q (w 0x57400d80130f36 0x7c006800f8002 0x431780290096 0x1ed4269868e801b) (w 0x66c68585110f5e 0x544188801d1862 0x12c00d801f0012 0x4317800d0052)) (q (w 0x21428885248013 0x198432d86830db6 0x1ebc12a87b0801b 0x3432587310f46) (w 0x1be44f9400d975a 0x13240a083d91952 0x26c294810f1496 0x1e4011855303ea)))) (q (q (q (w 0x9c034824f010e 0x5400380890606 0x7c0098009175a 0x1e000815d0036) (w 0x11b4165811110d9 0x41401c820b02a2 0x76c3a08bad001a 0x40ae80130012)) (q (w 0xf7c1ee400d8036 0x203c40e881b1302 0x7c5d6800f001a 0x24003804b03b6) (w 0x6c000815d0026 0xf8c14a829e801b 0x30c0ea8123026a 0x88469184d305ae))) (q (q (w 0x76c00682b3197e 0x2eb400a80070096 0x6c00f80130012 0x1eba003c00102ba) (w 0x192c39887a315f2 0x1b9c36d890f1332 0x431780068013 0xfac5cc8002800f)) (q (w 0xa24008855301be 0x18bc1b280650c5a 0x11404740038002 0x222c4328455186a) (w 0x21940498891110a 0x1c00f80131832 0x4d42d48276801b 0x61c0728005057a)))))) (q (q (q (w 0x23841f8807100ea 0x82c1178553021e 0x9c0348017001a 0x7c3d380150376) (w 0x8400080070006 0x7c00987a71026 0x40ae8003000e 0x22442b289a0800b)) (q (w 0x574009888b13ae 0x221422a800d8002 0x1dc0098093111a 0x7c00288650f4e) (w 0x43178003000e 0x21940b287428007 0x4140db8c19110a 0x1c00a88130032))) (w 0x45412580030e82 0x37c02583650512 0x18b40ae80650022 0x58002)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,192),(1,145),(2,16108019744),(3,219),(4,874055186283205505480980168718),(5,65894242384129611611045921),(6,614087780763465828256893755406),(8,131956899242122),(9,46),(10,152),(15,249),(37,1753174),(50,16108019851),(52,16107888752),(59,704545),(82,279803768724034196522601160718),(111,136354945769686),(138,9150666051473898553478),(147,136354945728722),(167,9150666051476314464303),(174,1581239),(222,299615645461855733345564278798),(237,72544035498885960337907759),(261,12953559197),(272,1080943082923106337),(324,16644849811),(357,465496586640511594948123082766),(434,1892579),(501,127008760848519),(513,106394622747093496196890656),(928,16107307089),(1259,1035947773276839975),(1494,9664061455),(1548,14631010397),(1631,10470162465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570227 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x2c09b80e7024d 0xfac0028193197e 0xa24008811501be 0xd94032862d029e) (w 0x40ae80150026 0x2232002c003000e 0x22143a189d7014a 0x4c000815d1832)) (q (w 0x275c15181bc8017 0x57400987431116 0x2eb403488910002 0x14001801f0e82) (w 0x100a007c0070026 0x76c08280090596 0x2c105800f0096 0x2eb400387a71026))) (q (w 0xc00f87410026 0x26000815d000a 0x76c432800d0441 0x1400f800900ee) (w 0x1c000815d0e82 0xe0098003175a 0x1862f0001 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h59 h61 h62 h79 h95 h97 h103 h112 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have u29 := (R u63 (R u62 (R u61 Z3128 61) 62) 63)
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4028,(R u1 Z14 1),(R u1 Z14 1)⟩,Z951,(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z308,(R Z4121 u57 57),Z308,Z308⟩,(R (R Z1154 u31 31) u55 55),Z2106,Z3539⟩,⟨Z529,(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3800⟩,⟨Z719,(R (R Z1497 u95 95) u125 125),Z2692,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z983 18),(R u34 Z1906 34),(R u62 (R u61 Z3186 61) 62)⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,Z1191,(R u98 Z2157 98),Z3617⟩,⟨Z590,Z1381,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨Z784,(R Z1552 u126 126),(R u62 Z2768 62),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z187,(R Z4069 u45 45),Z187,Z187⟩,Z1051,(R u98 Z1950 98),Z3333⟩,⟨(R u1 Z411 1),Z1225,(R (R Z2217 u111 111) u123 123),Z3684⟩,⟨Z618,Z1406,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),Z2898,(R Z3986 u29 29)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4099,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1088 18),Z2053,Z3464⟩,⟨Z455,Z1280,Z2241,Z3761⟩,⟨Z671,Z1437,(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨(R u82 Z907 82),Z1770,Z2965,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4034 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u98 Z1837 98),(R u128 Z3109 128)⟩,⟨⟨Z315,(R Z4126 u45 45),Z315,Z315⟩,(R Z1176 u95 95),(R Z2115 u97 97),Z3559⟩,⟨Z541,(R u82 Z1332 82),(R u62 Z2341 62),Z3828⟩,⟨Z735,Z1512,Z2697,Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4054 u29 29),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),(R u34 Z1917 34),(R (R u62 Z3203 62) u64 64)⟩,⟨⟨Z389,(R Z4148 u57 57),Z389,Z389⟩,Z1202,(R u98 Z2163 98),Z3632⟩,⟨Z596,(R (R Z1392 u95 95) u123 123),Z2488,Z3878⟩,⟨Z790,(R (R Z1628 u31 31) u64 64),(R u117 Z2789 117),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4073,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u117 Z1058 117),(R (R Z1983 u47 47) u55 55),Z3341⟩,⟨(R u1 Z421 1),Z1231,(R (R Z2222 u111 111) u123 123),Z3703⟩,⟨Z650,Z1413,Z2604,Z3914⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R u128 Z2903 128),Z3991⟩⟩,⟨⟨⟨Z244,(R Z4106 u103 103),Z244,Z244⟩,(R u82 Z1108 82),(R (R Z2061 u103 103) u112 112),Z3489⟩,⟨(R Z509 u66 66),Z1288,Z2257,Z3765⟩,⟨Z695,Z1442,Z2654,Z3934⟩,⟨(R u82 Z914 82),Z1792,Z2995,Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4039,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z966,Z1850,(R u128 Z3114 128)⟩,⟨⟨Z319,(R Z4131 u45 45),Z319,Z319⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3575⟩,⟨Z548,Z1349,(R u62 Z2345 62),Z3832⟩,⟨(R (R Z750 u31 31) u47 47),Z1527,(R u117 Z2736 117),(R Z3958 u57 57)⟩⟩,⟨⟨⟨Z139,(R Z4058 u29 29),Z139,Z139⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R u128 (R (R Z3316 u112 112) u126 126) 128)⟩,⟨⟨Z400,(R Z4155 u57 57),Z400,Z400⟩,Z1213,(R (R Z2191 u47 47) u59 59),Z3641⟩,⟨Z607,Z1397,(R Z2538 u97 97),(R Z3897 u79 79)⟩,⟨Z796,(R u128 Z1645 128),Z2875,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4079 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u117 Z1065 117),Z2014,Z3439⟩,⟨(R u65 Z440 65),Z1262,Z2228,Z3719⟩,⟨Z654,Z1425,(R (R Z2620 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨(R u18 Z891 18),(R u98 Z1739 98),Z2947,Z3996⟩⟩,⟨⟨⟨Z282,(R (R Z4111 u57 57) u103 103),Z282,Z282⟩,(R u82 Z1119 82),(R (R Z2089 u45 45) u57 57),Z3496⟩,⟨Z515,(R u18 Z1299 18),Z2269,Z3784⟩,⟨Z703,Z1446,Z2670,(R Z3940 u79 79)⟩,⟨Z924,Z1799,(R Z3016 u126 126),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),(R u117 Z1888 117),(R u62 (R u61 Z3182 61) 62)⟩,⟨⟨Z332,(R Z4137 u112 112),Z332,Z332⟩,Z1186,(R u98 Z2148 98),Z3613⟩,⟨(R Z560 u79 79),(R (R Z1367 u31 31) u59 59),(R (R Z2381 u112 112) u126 126),Z3861⟩,⟨Z780,Z1534,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z176,(R Z4063 u29 29),Z176,Z176⟩,Z1021,(R u98 Z1943 98),Z3324⟩,⟨⟨Z404,(R Z4165 u57 57),Z404,Z404⟩,Z1217,Z2198,Z3668⟩,⟨Z614,Z1401,(R u34 (R u18 Z2561 18) 34),(R Z3902 u29 29)⟩,⟨Z817,(R u128 Z1651 128),(R (R Z2883 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4087,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),Z2021,Z3458⟩,⟨(R u65 Z447 65),Z1271,Z2233,Z3756⟩,⟨(R Z666 u79 79),Z1429,Z2636,(R Z3924 u29 29)⟩,⟨(R u82 Z901 82),Z1746,(R (R Z2960 u123 123) u125 125),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z293,Z4116,Z293,Z293⟩,Z1129,Z2096,Z3521⟩,⟨Z522,(R u82 Z1316 82),Z2311,Z3792⟩,⟨Z714,Z1490,Z2679,Z3944⟩,⟨Z941,(R u34 Z1810 34),Z3086,(R Z4024 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z309,Z4122,Z309,Z309⟩,(R (R Z1155 u31 31) u55 55),Z2109,Z3540⟩,⟨Z530,(R u82 Z1328 82),(R Z2327 u125 125),Z3816⟩,⟨Z720,(R Z1498 u125 125),Z2693,Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4050 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z985 18),(R u34 Z1910 34),(R u62 (R u61 Z3187 61) 62)⟩,⟨⟨Z361,Z4145,Z361,Z361⟩,Z1192,(R u98 Z2158 98),Z3618⟩,⟨Z593,(R Z1388 u95 95),(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z785,Z1606,(R Z2776 u53 53),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4070 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,Z1965,Z3335⟩,⟨(R u1 Z414 1),Z1227,(R Z2218 u111 111),Z3686⟩,⟨Z619,Z1407,Z2594,(R Z3908 u45 45)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R u128 Z2899 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4103 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),Z2056,Z3465⟩,⟨Z486,Z1282,Z2242,Z3762⟩,⟨Z680,Z1439,Z2647,(R Z3930 u45 45)⟩,⟨(R u82 Z909 82),Z1780,(R u62 Z2977 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,(R u98 Z1839 98),(R u128 Z3110 128)⟩,⟨⟨Z316,(R Z4127 u45 45),Z316,Z316⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3560⟩,⟨Z542,(R u82 Z1334 82),Z2342,Z3829⟩,⟨(R (R Z747 u31 31) u47 47),(R u62 Z1513 62),Z2699,Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4055 u29 29) u45 45),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z391,Z4149,Z391,Z391⟩,Z1210,Z2166,Z3635⟩,⟨Z599,(R (R Z1393 u95 95) u123 123),(R Z2512 u57 57),Z3881⟩,⟨Z792,(R (R Z1629 u31 31) u64 64),(R Z2805 u126 126),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4075,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u117 Z1059 117),(R (R Z1984 u47 47) u55 55),Z3388⟩,⟨(R u1 Z423 1),Z1234,Z2223,Z3704⟩,⟨Z651,Z1421,(R (R Z2615 u55 55) u59 59),(R Z3915 u57 57)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R u128 Z2905 128),(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z275,(R Z4107 u103 103),Z275,Z275⟩,(R u82 Z1109 82),(R (R Z2062 u103 103) u112 112),Z3491⟩,⟨(R Z510 u66 66),(R u18 Z1290 18),Z2258,Z3769⟩,⟨Z698,Z1443,Z2655,Z3936⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1793 u97 97) u103 103),Z3001,Z4014⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4040 u45 45),Z88,Z88⟩,Z967,Z1852,(R u128 Z3115 128)⟩,⟨⟨Z320,(R Z4133 u112 112),Z320,Z320⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),Z3577⟩,⟨Z554,(R (R Z1363 u31 31) u59 59),Z2362,Z3854⟩,⟨Z777,Z1528,(R u117 Z2745 117),Z3959⟩⟩,⟨⟨⟨Z172,(R Z4059 u29 29),Z172,Z172⟩,(R u82 Z1010 82),(R u98 Z1937 98),Z3317⟩,⟨⟨Z401,Z4156,Z401,Z401⟩,Z1214,(R (R Z2193 u47 47) u59 59),Z3645⟩,⟨Z611,Z1398,(R u34 (R u18 Z2551 18) 34),Z3899⟩,⟨Z797,(R u128 Z1647 128),Z2878,(R (R Z3978 u57 57) u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4081,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u117 Z1069 117),Z2016,Z3445⟩,⟨(R u65 Z441 65),Z1265,Z2229,Z3721⟩,⟨Z663,Z1426,Z2623,Z3921⟩,⟨(R u18 Z894 18),(R u98 Z1740 98),Z2948,(R Z3997 u45 45)⟩⟩,⟨⟨⟨Z287,(R Z4112 u103 103),Z287,Z287⟩,(R u82 Z1120 82),Z2091,Z3498⟩,⟨Z518,(R u18 Z1302 18),(R Z2270 u112 112),Z3787⟩,⟨Z704,Z1478,Z2671,Z3941⟩,⟨Z926,(R u34 Z1800 34),(R Z3017 u126 126),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),(R u117 Z1898 117),(R u62 (R u61 Z3183 61) 62)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4138 u57 57) u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1187,(R u98 Z2151 98),Z3614⟩,⟨(R Z564 u79 79),Z1369,Z2446,Z3862⟩,⟨Z781,Z1538,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z184,Z4065,Z184,Z184⟩,Z1023,(R u98 Z1944 98),Z3325⟩,⟨Z405,Z1218,Z2200,Z3670⟩,⟨Z615,Z1402,(R u98 (R u82 Z2577 82) 98),Z3903⟩,⟨Z820,(R u128 Z1652 128),(R (R Z2884 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4091,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),Z2025,Z3460⟩,⟨(R u65 Z449 65),Z1273,Z2235,Z3758⟩,⟨(R Z667 u79 79),Z1430,(R (R Z2641 u119 119) u123 123),Z3925⟩,⟨(R u82 Z902 82),Z1751,(R (R Z2961 u123 123) u125 125),Z4004⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4117,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1135,Z2097,Z3524⟩,⟨Z524,(R u82 Z1319 82),Z2320,Z3793⟩,⟨Z715,(R Z1494 u95 95),Z2680,(R Z3945 u29 29)⟩,⟨Z948,(R u34 Z1811 34),Z3087,(R Z4025 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4031 u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,(R u98 Z1829 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z310,(R (R Z4124 u45 45) u112 112),Z310,Z310⟩,Z1156,(R Z2112 u97 97),Z3542⟩,⟨Z531,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z721,(R (R Z1499 u95 95) u125 125),Z2694,(R Z3951 u45 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4051 u29 29),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R u34 Z1911 34),(R u62 Z3196 62)⟩,⟨⟨Z377,Z4146,Z377,Z377⟩,Z1197,(R u98 Z2160 98),Z3619⟩,⟨Z594,(R (R Z1389 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨Z786,Z1617,(R u117 Z2782 117),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4071,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u117 Z1053 117),(R (R Z1979 u47 47) u55 55),Z3337⟩,⟨(R u1 Z417 1),Z1228,(R (R Z2219 u111 111) u123 123),Z3688⟩,⟨Z620,Z1411,Z2597,(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R u128 Z2900 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4104 u45 45) u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),(R (R Z2058 u103 103) u112 112),Z3467⟩,⟨Z497,Z1285,Z2252,Z3763⟩,⟨Z690,Z1440,Z2652,(R Z3931 u112 112)⟩,⟨(R u82 Z910 82),Z1781,(R u62 Z2978 62),(R Z4011 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,(R u98 Z1840 98),Z3111⟩,⟨⟨Z317,(R Z4129 u45 45),Z317,Z317⟩,(R Z1178 u119 119),(R u34 Z2125 34),Z3561⟩,⟨Z546,Z1337,(R u62 Z2343 62),Z3830⟩,⟨(R (R Z748 u31 31) u47 47),(R u62 Z1515 62),(R u117 Z2732 117),Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4056 u29 29) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),(R u34 Z1922 34),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z395,Z4150,Z395,Z395⟩,Z1211,Z2170,Z3637⟩,⟨Z605,Z1394,(R (R Z2513 u53 53) u57 57),Z3895⟩,⟨Z793,(R (R Z1630 u31 31) u64 64),Z2859,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4076 u57 57),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1063,Z2011,Z3397⟩,⟨(R u1 Z424 1),Z1235,Z2224,Z3706⟩,⟨Z652,Z1423,(R (R Z2616 u55 55) u59 59),Z3916⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R Z2908 u119 119),(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z276,(R Z4108 u103 103),Z276,Z276⟩,(R u82 Z1113 82),Z2064,Z3493⟩,⟨Z512,(R u18 Z1293 18),Z2259,Z3773⟩,⟨Z700,Z1444,Z2656,(R Z3937 u57 57)⟩,⟨Z917,(R (R Z1794 u97 97) u103 103),(R Z3012 u126 126),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4041 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z969,(R (R Z1877 u45 45) u53 53),(R u128 Z3116 128)⟩,⟨⟨Z321,(R Z4134 u112 112),Z321,Z321⟩,Z1182,(R u34 Z2134 34),Z3578⟩,⟨Z558,(R (R Z1364 u31 31) u59 59),Z2364,Z3858⟩,⟨Z778,Z1529,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z174,(R Z4061 u29 29),Z174,Z174⟩,(R u82 Z1011 82),(R u98 Z1938 98),Z3318⟩,⟨⟨Z402,(R Z4162 u57 57),Z402,Z402⟩,Z1215,(R (R Z2195 u47 47) u59 59),Z3661⟩,⟨Z612,Z1399,(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨Z814,(R u128 Z1648 128),(R (R Z2880 u55 55) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4083 u45 45),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1070,Z2019,Z3449⟩,⟨(R u65 Z443 65),Z1267,Z2230,Z3722⟩,⟨Z664,Z1427,Z2624,Z3922⟩,⟨(R u18 Z896 18),(R u98 Z1742 98),Z2958,(R Z3998 u45 45)⟩⟩,⟨⟨⟨Z288,(R Z4114 u45 45),Z288,Z288⟩,(R u82 Z1121 82),Z2093,Z3505⟩,⟨Z519,(R u18 Z1305 18),(R Z2275 u112 112),Z3789⟩,⟨Z705,Z1479,Z2673,Z3942⟩,⟨Z935,(R u34 Z1801 34),Z3071,(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R (R Z1900 u97 97) u103 103),(R u62 (R u61 Z3184 61) 62)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4139 u112 112),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1189,(R u98 Z2152 98),Z3615⟩,⟨Z565,Z1370,Z2448,Z3863⟩,⟨Z782,Z1540,Z2753,(R (R Z3965 u29 29) u79 79)⟩⟩,⟨⟨⟨Z185,(R Z4067 u103 103),Z185,Z185⟩,Z1026,(R u98 Z1948 98),Z3327⟩,⟨Z406,Z1222,Z2205,Z3680⟩,⟨Z616,Z1403,(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1653 u95 95),(R Z2885 u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4095,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),Z2028,Z3462⟩,⟨(R u65 Z450 65),Z1274,Z2236,Z3759⟩,⟨(R Z668 u79 79),Z1432,(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨(R u82 Z903 82),Z1752,(R Z2963 u125 125),Z4005⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2102,Z3525⟩,⟨Z525,(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3794⟩,⟨Z716,(R (R Z1495 u95 95) u125 125),Z2681,Z3946⟩,⟨Z949,(R u34 Z1813 34),Z3091,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R u98 Z1836 98),(R u128 Z3108 128)⟩,⟨⟨Z314,(R Z4125 u45 45),Z314,Z314⟩,Z1161,(R Z2114 u97 97),Z3543⟩,⟨Z532,(R u82 Z1331 82),Z2329,Z3826⟩,⟨Z723,Z1500,Z2696,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4053 u29 29) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R u34 Z1916 34),(R u62 Z3197 62)⟩,⟨⟨Z382,(R Z4147 u57 57),Z382,Z382⟩,Z1200,(R u98 Z2161 98),Z3620⟩,⟨Z595,(R (R Z1390 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨Z787,Z1623,(R u117 Z2783 117),(R (R Z3971 u45 45) u79 79)⟩⟩,⟨⟨⟨Z194,Z4072,Z194,Z194⟩,Z1057,(R (R Z1982 u47 47) u55 55),Z3339⟩,⟨(R u1 Z420 1),Z1230,(R (R Z2221 u111 111) u123 123),Z3697⟩,⟨(R (R Z643 u29 29) u45 45),Z1412,Z2598,Z3911⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1723 34),(R u128 Z2902 128),Z3989⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4105 u103 103) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),(R (R Z2059 u103 103) u112 112),Z3488⟩,⟨Z498,Z1287,Z2253,Z3764⟩,⟨Z694,Z1441,Z2653,Z3933⟩,⟨(R u82 Z912 82),Z1782,Z2994,(R Z4012 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4038 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,(R u98 Z1841 98),Z3112⟩,⟨⟨Z318,(R (R Z4130 u45 45) u57 57),Z318,Z318⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2126 34),Z3572⟩,⟨Z547,Z1341,Z2344,Z3831⟩,⟨(R (R Z749 u31 31) u47 47),(R u62 Z1516 62),(R u117 Z2733 117),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4057 u29 29),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z399,Z4154,Z399,Z399⟩,Z1212,Z2174,Z3639⟩,⟨Z606,Z1395,(R u117 Z2525 117),Z3896⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),Z2872,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4077,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u117 Z1064 117),Z2013,Z3434⟩,⟨(R u65 Z437 65),(R (R Z1260 u29 29) u57 57),Z2226,Z3716⟩,⟨Z653,Z1424,(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2946,Z3995⟩⟩,⟨⟨⟨Z281,(R Z4110 u103 103),Z281,Z281⟩,(R u82 Z1115 82),Z2068,Z3495⟩,⟨Z513,(R u18 Z1297 18),Z2265,Z3774⟩,⟨Z702,Z1445,Z2664,Z3938⟩,⟨Z922,(R (R Z1795 u97 97) u103 103),(R Z3013 u126 126),(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,(R u117 Z1886 117),(R Z3121 u123 123)⟩,⟨⟨Z329,(R Z4135 u112 112),Z329,Z329⟩,Z1184,(R u98 Z2145 98),Z3579⟩,⟨(R Z559 u79 79),(R (R Z1366 u31 31) u59 59),(R (R Z2376 u112 112) u126 126),Z3860⟩,⟨Z779,Z1532,(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z175,(R (R Z4062 u29 29) u57 57),Z175,Z175⟩,(R u82 Z1012 82),(R u98 Z1942 98),Z3321⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,Z1216,(R (R Z2196 u47 47) u59 59),Z3665⟩,⟨Z613,Z1400,(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨Z815,(R u128 Z1650 128),(R (R Z2881 u55 55) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4085 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,Z2020,Z3452⟩,⟨(R u65 Z446 65),Z1268,Z2231,Z3724⟩,⟨(R Z665 u79 79),Z1428,Z2630,Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2959 u123 123) u125 125),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z289,(R Z4115 u112 112),Z289,Z289⟩,Z1126,Z2094,Z3517⟩,⟨Z520,(R u18 Z1306 18),Z2307,Z3791⟩,⟨Z710,Z1481,Z2678,Z3943⟩,⟨Z938,(R u34 Z1802 34),Z3085,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4047 u57 57),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z982 18),Z1905,(R u62 (R u61 Z3185 61) 62)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4141,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1190,(R u98 Z2154 98),Z3616⟩,⟨Z588,Z1375,Z2453,Z3864⟩,⟨Z783,(R Z1551 u126 126),(R u62 Z2767 62),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,(R (R Z1048 u29 29) u53 53),(R u98 Z1949 98),Z3328⟩,⟨(R u1 Z408 1),Z1224,Z2211,Z3683⟩,⟨Z617,Z1404,(R u98 (R u82 Z2586 82) 98),(R Z3906 u103 103)⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),(R u128 Z2896 128),(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4097 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),Z2031,Z3463⟩,⟨(R u65 Z452 65),Z1277,Z2240,Z3760⟩,⟨(R Z670 u79 79),Z1436,(R (R Z2645 u119 119) u123 123),(R Z3928 u103 103)⟩,⟨(R u82 Z906 82),Z1763,(R (R Z2964 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨Z300,Z4120,Z300,Z300⟩,(R (R Z1153 u31 31) u55 55),Z2103,Z3536⟩,⟨Z528,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3799⟩,⟨Z718,(R (R Z1496 u95 95) u125 125),Z2682,Z3947⟩,⟨Z950,(R u98 Z1826 98),(R (R Z3092 u59 59) u64 64),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
