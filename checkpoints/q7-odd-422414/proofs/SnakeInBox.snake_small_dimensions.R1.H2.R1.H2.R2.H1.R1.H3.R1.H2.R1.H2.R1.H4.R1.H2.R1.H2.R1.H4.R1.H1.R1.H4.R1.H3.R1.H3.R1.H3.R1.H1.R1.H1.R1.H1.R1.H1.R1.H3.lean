import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1337628 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136902151184565) (lf 66527500754985) (lf 10201284632)) (node (lf 1204243) (lf 14564270279) (lf 132507192074449) (lf 16107044954)) (node (lf 106113677861009) (lf 8855446076609906966672) (lf 2056431) (lf 106113677861009)) (node (lf 1071953480082866318) (lf 53332555816989) (lf 3473761) (lf 1071953480082866318))) (node (node (lf 13355901063) (lf 532539) (lf 1630361895557480490) (lf 12885426206)) (node (lf 17044108140551) (lf 129206375243915) (lf 8121131061) (lf 17044108140551)) (node (lf 1482921) (lf 16443416787) (lf 3293461) (lf 1482921)) (node (lf 106114751733905) (lf 15101321431) (lf 3441009) (lf 106114751733905))) (node (node (lf 13624369291) (lf 614467) (lf 62129722712109) (lf 1335386)) (node (lf 88520954929301) (lf 1695823) (lf 1693419988130267224) (lf 88520954929301)) (node (lf 3825606697) (lf 9076798002144061571270) (lf 3309875) (lf 3825606697)) (node (lf 16443154611) (lf 1013431976714764496) (lf 3506553) (lf 16443154611))) (node (node (lf 96216999387275) (lf 56630151012359) (lf 9298240007367613317292) (lf 15033172026)) (node (lf 10551681742394114621454) (lf 53331750412305) (lf 2072701) (lf 10551681742394114621454)) (node (lf 12684992683) (lf 136904298930391) (lf 3490127) (lf 12684992683)) (node (lf 9076626847213796245654) (lf 2007269) (lf 95667175669776) (lf 9076626847213796245654)))) (node (node (node (lf 1204363) (lf 3959775259) (lf 132506789404841) (lf 138548666662936)) (node (lf 10403111059) (lf 15638077641) (lf 1085498367919587504) (lf 128657893703776)) (node (lf 319523) (lf 50033618231379) (lf 1958111) (lf 319523)) (node (lf 62125695672337) (lf 68725987057749) (lf 3162467) (lf 62125695672337))) (node (node (lf 900812294652502150) (lf 483359) (lf 138004616011947) (lf 737310)) (node (lf 100615582834835) (lf 7315497035) (lf 139104933028021) (lf 100615582834835)) (node (lf 1026919682631073954) (lf 16443482325) (lf 3440927) (lf 1026919682631073954)) (node (lf 92484965266054652776169490) (lf 1843297) (lf 3539313) (lf 92484965266054652776169490))) (node (node (lf 42333143965709) (lf 1679561) (lf 110016382146554406048989228) (lf 117659421818926)) (node (lf 7969822190145161576596) (lf 114912858300615) (lf 136905775554793) (lf 7969822190145161576596)) (node (lf 15637815465) (lf 9076798001593970114710) (lf 3547567) (lf 15637815465)) (node (lf 16443220149) (lf 1013430876934635680) (lf 3375485) (lf 16443220149))) (node (node (lf 113811198697607) (lf 127008023060679) (lf 16175194287) (lf 15704342586)) (node (lf 53328528793629) (lf 132505178595533) (lf 1711436585662906428) (lf 53328528793629)) (node (lf 15906250925) (lf 136903762026649) (lf 3473751) (lf 15906250925)) (node (lf 66524279119897) (lf 1612345848116297766) (lf 123154966773776) (lf 66524279119897)))) (node (node (node (lf 4764803079) (lf 68723570810909) (lf 132506789159081) (lf 10469720092)) (node (lf 15944596496403) (lf 15638012041) (lf 7852548179) (lf 16108003440)) (node (lf 1368227) (lf 50033618214931) (lf 3350935) (lf 1368227)) (node (lf 106114751783085) (lf 68725718491165) (lf 3457383) (lf 106114751783085))) (node (node (lf 5033517067) (lf 106115557171377) (lf 129207851638955) (lf 15435874334)) (node (lf 118209782145159) (lf 14832738507) (lf 1117027413064843444) (lf 118209782145159)) (node (lf 127005875314855) (lf 1540279456911474758) (lf 3195173) (lf 127005875314855)) (node (lf 3825639475) (lf 1585320401054597152) (lf 3473779) (lf 3825639475))) (node (node (lf 918828891648401546) (lf 1876181) (lf 132507057873069) (lf 136351119769646)) (node (lf 50029859676187) (lf 8781650092566125297862) (lf 1121531563521933528) (lf 50029859676187)) (node (lf 1400875) (lf 48934106505241) (lf 3342661) (lf 1400875)) (node (lf 30239992635415) (lf 126459139874978) (lf 3473789) (lf 30239992635415))) (node (node (lf 44533509398541) (lf 127008023044231) (lf 16040911055) (lf 13825163342)) (node (lf 18143888220177) (lf 132505178595473) (lf 139105067180221) (lf 18143888220177)) (node (lf 1433647) (lf 8265118743802991411352) (lf 3440987) (lf 1433647)) (node (lf 101717107974297) (lf 9076870068535266394278) (lf 138548129792016) (lf 101717107974297)))) (node (node (node (lf 10134610055) (lf 106115557073053) (lf 9150634525732254580904) (lf 1335326)) (node (lf 954862087519248530) (lf 50033081278475) (lf 203416228479026) (lf 136355548954736)) (node (lf 10773348927599370633250) (lf 5973385299) (lf 3514795) (lf 10773348927599370633250)) (node (lf 106114751783057) (lf 139103322218653) (lf 3457387) (lf 106114751783057))) (node (node (lf 10403045515) (lf 106115490054320) (lf 9224444023324234301610) (lf 16912449566)) (node (lf 48932092846101) (lf 15906513101) (lf 16577781975) (lf 48932092846101)) (node (lf 1384489) (lf 122610110881943) (lf 3211559) (lf 1384489)) (node (lf 93091568025198314593337364) (lf 123710025113761) (lf 3408249) (lf 93091568025198314593337364))) (node (node (lf 25840603766799) (lf 56630151028807) (lf 132507057627309) (lf 548922)) (node (lf 85837127663781805736280076) (lf 8781650092566125265038) (lf 1121531562716496056) (lf 85837127663781805736280076)) (node (lf 129204361715851) (lf 66526426767385) (lf 3359055) (lf 129204361715851)) (node (lf 135801968320663) (lf 893029) (lf 83572547584016) (lf 135801968320663))) (node (node (lf 114909770817679) (lf 5973286983) (lf 1657386792527921232) (lf 123159664394326)) (node (lf 106113677893785) (lf 132506252353737) (lf 1139548161054572732) (lf 106113677893785)) (node (lf 131403519221927) (lf 1558295504352788506) (lf 3318163) (lf 131403519221927)) (node (lf 136902151184567) (lf 66528037642343) (lf 95667712540696) (lf 136902151184567))))) (node (node (node (node (lf 1138823) (lf 106115288604825) (lf 66528037642313) (lf 123155503644696)) (node (lf 1812127763) (lf 15638012103) (lf 132507057856721) (lf 16643981402)) (node (lf 123708011454617) (lf 8855446076609906933904) (lf 2056415) (lf 123708011454617)) (node (lf 1071953480082833550) (lf 51133398294557) (lf 3490145) (lf 1071953480082833550))) (node (node (lf 22541666230281) (lf 532511) (lf 138004616012003) (lf 548894)) (node (lf 47830836387863) (lf 129206509461643) (lf 68727597867093) (lf 47830836387863)) (node (lf 1482925) (lf 14295916693) (lf 3522841) (lf 1482925)) (node (lf 132504104607913) (lf 15101321423) (lf 3457393) (lf 132504104607913))) (node (node (lf 13624500363) (lf 680003) (lf 68727060930637) (lf 16107462768)) (node (lf 88520954929289) (lf 1504246261309063238) (lf 1693419988130267192) (lf 88520954929289)) (node (lf 7046897705) (lf 9076798002144061571222) (lf 3522869) (lf 7046897705)) (node (lf 12685090997) (lf 1013431976714764448) (lf 3539321) (lf 12685090997))) (node (node (lf 96216999387271) (lf 56630687883271) (lf 16175194347) (lf 827450)) (node (lf 1318945) (lf 62127843434513) (lf 68727329366077) (lf 1318945)) (node (lf 11611234445) (lf 136903762043081) (lf 3359063) (lf 11611234445)) (node (lf 1107986675685179542) (lf 1892455) (lf 9664151568) (lf 1107986675685179542)))) (node (node (node (lf 1335435) (lf 11584825526706189451290) (lf 136904835915977) (lf 10469228572)) (node (lf 12013723795) (lf 14027399305) (lf 1085498367919390896) (lf 131956428636256)) (node (lf 352291) (lf 5839167571) (lf 137455464202462) (lf 352291)) (node (lf 62125695639569) (lf 68725987057741) (lf 3359079) (lf 62125695639569))) (node (node (lf 1138699) (lf 450591) (lf 130307900137643) (lf 15033171998)) (node (lf 100615582834823) (lf 7315628109) (lf 136905641074869) (lf 100615582834823)) (node (lf 1368103) (lf 16443416725) (lf 3473695) (lf 1368103)) (node (lf 100617462112403) (lf 1585320401323098192) (lf 3359091) (lf 100617462112403))) (node (node (lf 42334217707533) (lf 1745097) (lf 110016824868412175078228012) (lf 11677679662)) (node (lf 7969822186296669536392) (lf 114912858300559) (lf 136905641238745) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 1777753) (lf 3178821) (lf 15637881001)) (node (lf 16443154581) (lf 1859683) (lf 3391869) (lf 16443154581))) (node (node (lf 927820697673220230) (lf 127008023109831) (lf 16040943847) (lf 16107044922)) (node (lf 18144022437905) (lf 123709085573321) (lf 1711436585126035516) (lf 18144022437905)) (node (lf 12684992653) (lf 136904298930377) (lf 3490135) (lf 12684992653)) (node (lf 66524279021593) (lf 1612345848116068390) (lf 15369109520) (lf 66524279021593)))) (node (node (node (lf 4765048839) (lf 68723570745373) (lf 9150666052579048063176) (lf 123155772080156)) (node (lf 29139004497941) (lf 1663051) (lf 203417436569682) (lf 16644874360)) (node (lf 1400995) (lf 5839151123) (lf 3416479) (lf 1400995)) (node (lf 132503030849709) (lf 139103322218709) (lf 3506535) (lf 132503030849709))) (node (node (lf 9597722763) (lf 106115557171361) (lf 9224444023324234498250) (lf 15704342558)) (node (lf 963853893275631750) (lf 15906480331) (lf 1135041811574325428) (lf 963853893275631750)) (node (lf 100617059360903) (lf 1540279456911474710) (lf 3227941) (lf 100617059360903)) (node (lf 4094074931) (lf 12986944727638820388896) (lf 3506547) (lf 4094074931))) (node (node (lf 918828892453707914) (lf 125358554317000) (lf 139104127639757) (lf 138550143057966)) (node (lf 50031738724379) (lf 8191291231262545068174) (lf 1121531563521933496) (lf 50031738724379)) (node (lf 90067113590792198824411146) (lf 66526426882073) (lf 3162443) (lf 90067113590792198824411146)) (node (lf 101717107859607) (lf 128658163130530) (lf 3506557) (lf 101717107859607))) (node (node (lf 82209907429036952849072140) (lf 963883583378350214) (lf 16040911023) (lf 131955220676686)) (node (lf 53328528777241) (lf 132506252353741) (lf 139104664527069) (lf 53328528777241)) (node (lf 97318524510375) (lf 1558296054712647754) (lf 3473755) (lf 97318524510375)) (node (lf 136901614297269) (lf 9076870068535266164902) (lf 85772107743256) (lf 136901614297269)))) (node (node (node (lf 11208351879) (lf 139101174472877) (lf 9150666052578913616040) (lf 11677319198)) (node (lf 1237015) (lf 99740291179273090748661770) (lf 2007157) (lf 138554572243056)) (node (lf 1417379) (lf 5704933397) (lf 3547567) (lf 1417379)) (node (lf 132504104607919) (lf 1135030266232471756) (lf 3244397) (lf 132504104607919))) (node (node (lf 11476787339) (lf 106115490054304) (lf 9224444022773874507946) (lf 11678277678)) (node (lf 48932092846089) (lf 15906611405) (lf 16577781943) (lf 48932092846089)) (node (lf 3288670247) (lf 119311441649815) (lf 3309863) (lf 3288670247)) (node (lf 12416622771) (lf 123709890961569) (lf 3424633) (lf 12416622771))) (node (node (lf 43432789811215) (lf 56630687899719) (lf 139104127393965) (lf 13825065018)) (node (lf 121506840682645) (lf 8781650092016033906830) (lf 1121530463204868280) (lf 121506840682645)) (node (lf 1053936882281627786) (lf 123709622509781) (lf 3408207) (lf 1053936882281627786)) (node (lf 828762948696850582) (lf 1876195) (lf 85771570872336) (lf 828762948696850582))) (node (node (lf 7674638247921714299016) (lf 4899528713) (lf 1657386792527921200) (lf 136353804124246)) (node (lf 106113677893777) (lf 123709085524113) (lf 1139548160517701820) (lf 106113677893777)) (node (lf 131403384971407) (lf 1810525) (lf 3375457) (lf 131403384971407)) (node (lf 101717107875993) (lf 62129454243913) (lf 10201022488) (lf 101717107875993))))) (node (node (node (node (lf 1204359) (lf 136902151184553) (lf 66528037642281) (lf 15369175064)) (node (lf 10134659219) (lf 13490512009) (lf 132507057660081) (lf 16912449626)) (node (lf 123708011454609) (lf 8855446076609772716176) (lf 2023663) (lf 123708011454609)) (node (lf 1071952929991475342) (lf 51133398229021) (lf 3514795) (lf 1071952929991475342))) (node (node (lf 900803498022609030) (lf 483383) (lf 130307900334251) (lf 13825064990)) (node (lf 47830433718279) (lf 113263389532298) (lf 68727597867061) (lf 47830433718279)) (node (lf 1876141) (lf 14832836821) (lf 3522845) (lf 1876141)) (node (lf 1466419) (lf 14967038159) (lf 3482023) (lf 1466419))) (node (node (lf 15944059559947) (lf 811075) (lf 68727060930605) (lf 11677417518)) (node (lf 119307817394327) (lf 1504246261309063182) (lf 1693419988130136120) (lf 119307817394327)) (node (lf 11879653543) (lf 9076770979996205891734) (lf 3211577) (lf 11879653543)) (node (lf 16443187381) (lf 1013431976714698912) (lf 3187075) (lf 16443187381))) (node (node (lf 113811198713999) (lf 118211393167559) (lf 16175194343) (lf 1876026)) (node (lf 18144022470681) (lf 62128917192721) (lf 1711436585663037532) (lf 18144022470681)) (node (lf 15906218155) (lf 136903762043033) (lf 3408215) (lf 15906218155)) (node (lf 1107986125593821334) (lf 57731273482311) (lf 113259361976336) (lf 1107986125593821334)))) (node (node (node (lf 1335443) (lf 1548349) (lf 136905372803273) (lf 95667980976156)) (node (lf 14161207443) (lf 15638143177) (lf 1085498367650955440) (lf 136354475212896)) (node (lf 417827) (lf 6107603027) (lf 3162371) (lf 417827)) (node (lf 62126769446929) (lf 68725987057693) (lf 3408231) (lf 62126769446929))) (node (node (lf 5033287691) (lf 385055) (lf 138004481728715) (lf 827422)) (node (lf 118209782161559) (lf 100344827939109294114947084) (lf 139104664330421) (lf 118209782161559)) (node (lf 88858040197222780681601030) (lf 9003002018649834406036) (lf 3522847) (lf 88858040197222780681601030)) (node (lf 98968060313746) (lf 1585320401323098144) (lf 3391859) (lf 98968060313746))) (node (node (lf 112711552835723) (lf 1745101) (lf 139104396091627) (lf 123156980039726)) (node (lf 7969822190145161560200) (lf 114912858267791) (lf 136905641238713) (lf 7969822190145161560200)) (node (lf 15637749897) (lf 66526963769431) (lf 3195205) (lf 15637749897)) (node (lf 9002857885867424759956) (lf 7181492323) (lf 3416479) (lf 9002857885867424759956))) (node (node (lf 1187857) (lf 118211393151111) (lf 16040943823) (lf 16643981370)) (node (lf 53328528793625) (lf 132505178595529) (lf 139105067245789) (lf 53328528793625)) (node (lf 15906349229) (lf 136904298930329) (lf 3359067) (lf 15906349229)) (node (lf 94298575369917379513745432) (lf 1612345298024710182) (lf 131951059927056) (lf 94298575369917379513745432)))) (node (node (node (lf 9597689991) (lf 106115557138589) (lf 9150666052579048063144) (lf 138548935098396)) (node (lf 10182981059645553156114) (lf 50033081294923) (lf 203417436569650) (lf 138553901154406)) (node (lf 1466531) (lf 6107586579) (lf 3449251) (lf 1466531)) (node (lf 106114751783081) (lf 123709890928797) (lf 3359083) (lf 106114751783081))) (node (node (lf 11476770955) (lf 106115557105825) (lf 9224444023324234498218) (lf 16107044894)) (node (lf 1253401) (lf 13758980237) (lf 16712130775) (lf 1253401)) (node (lf 127005875364007) (lf 1540279456911376406) (lf 3309861) (lf 127005875364007)) (node (lf 7852171315) (lf 123710025212065) (lf 3252619) (lf 7852171315))) (node (node (lf 1171471) (lf 1630279) (lf 139104127639725) (lf 12214288438)) (node (lf 1286173) (lf 8781587041621250719886) (lf 1121531563521802424) (lf 1286173)) (node (lf 96218878664843) (lf 66526426865689) (lf 3244363) (lf 96218878664843)) (node (lf 135802102669479) (lf 827491) (lf 3539325) (lf 135802102669479))) (node (node (lf 82209907429036952849072136) (lf 1035941177416278150) (lf 16040714415) (lf 136353267253326)) (node (lf 53328528777233) (lf 123709085556881) (lf 1139548161054703836) (lf 53328528777233)) (node (lf 97318524510351) (lf 1558296054712647706) (lf 3490139) (lf 97318524510351)) (node (lf 106115288719529) (lf 9076870067985174806694) (lf 10200793112) (lf 106115288719529)))) (node (node (node (lf 13355835527) (lf 139101174472861) (lf 1630362445917470794) (lf 12214255646)) (node (lf 17044108140563) (lf 129206509478091) (lf 8389599349) (lf 138555109113976)) (node (lf 1482915) (lf 14564368595) (lf 3383707) (lf 1482915)) (node (lf 106114751766673) (lf 1008927826794610844) (lf 3375473) (lf 106114751766673))) (node (node (lf 13624270987) (lf 106115489988768) (lf 1941613) (lf 475171)) (node (lf 84628054252200188107210772) (lf 15906480269) (lf 16577650871) (lf 84628054252200188107210772)) (node (lf 3825541159) (lf 118211661586583) (lf 3162411) (lf 3825541159)) (node (lf 12685058227) (lf 123709890896033) (lf 3449251) (lf 12685058227))) (node (node (lf 43433863553039) (lf 56630687948871) (lf 8855504637150434525356) (lf 14362001466)) (node (lf 8117414155484147122316) (lf 1712209) (lf 16980599019) (lf 8117414155484147122316)) (node (lf 1417261) (lf 136903762043093) (lf 3440975) (lf 1417261)) (node (lf 1107986675685277862) (lf 1908965) (lf 9663922192) (lf 1107986675685277862))) (node (node (lf 7674638256168252850316) (lf 5973352521) (lf 1657386792527724592) (lf 15033172058)) (node (lf 123705863938193) (lf 132506252353681) (lf 1139544861982818492) (lf 123705863938193)) (node (lf 792729753094504590) (lf 53332555817037) (lf 3408225) (lf 792729753094504590)) (node (lf 136901614297257) (lf 62129454243881) (lf 113259898847256) (lf 136901614297257))))) (node (node (node (node (lf 1335431) (lf 136902151184537) (lf 136905372803303) (lf 136349643374616)) (node (lf 12013707411) (lf 14564335817) (lf 132506789224625) (lf 126458870415456)) (node (lf 1008894837687255184) (lf 1728595) (lf 2023647) (lf 1008894837687255184)) (node (lf 1450033) (lf 68725718605853) (lf 3539297) (lf 1450033))) (node (node (lf 900812294115631238) (lf 483375) (lf 138004616011979) (lf 14362001438)) (node (lf 47832447000599) (lf 128656552321162) (lf 139104933028053) (lf 47832447000599)) (node (lf 1876149) (lf 16443449557) (lf 3408159) (lf 1876149)) (node (lf 3959857203) (lf 123160269340878) (lf 3506545) (lf 3959857203))) (node (node (lf 24740957921293) (lf 11953940565911115726914) (lf 62129722466349) (lf 113261375242286)) (node (lf 6789122479188201341064) (lf 1504246261309030414) (lf 1693419987324829752) (lf 6789122479188201341064)) (node (lf 15637749927) (lf 9076798002144061472918) (lf 3522875) (lf 15637749927)) (node (lf 12685058197) (lf 1013431976446263456) (lf 3219847) (lf 12685058197))) (node (node (lf 113811198697611) (lf 113812943986823) (lf 16175194319) (lf 15435874362)) (node (lf 18144022470673) (lf 123709085573325) (lf 1711436585663037500) (lf 18144022470673)) (node (lf 12685025453) (lf 136904298930389) (lf 3424599) (lf 12685025453)) (node (lf 1515577) (lf 1612345848116297798) (lf 9664413712) (lf 1515577)))) (node (node (node (lf 89070240874630) (lf 68723570860061) (lf 136905372803241) (lf 10469457948)) (node (lf 14161436819) (lf 14564270217) (lf 1085497268139327664) (lf 138553498501216)) (node (lf 811043) (lf 6107619411) (lf 3293443) (lf 811043)) (node (lf 91880723694654925561987088) (lf 68725718556701) (lf 3424615) (lf 91880723694654925561987088))) (node (node (lf 5033385995) (lf 1581121) (lf 138004481728683) (lf 1875998)) (node (lf 118209782145171) (lf 14027432139) (lf 1135043461982748852) (lf 118209782145171)) (node (lf 100617059377319) (lf 1761367) (lf 3178789) (lf 100617059377319)) (node (lf 1482805) (lf 1585320401323032608) (lf 3424627) (lf 1482805))) (node (node (lf 95118293082253) (lf 1876173) (lf 132507057873101) (lf 15369355310)) (node (lf 17044376608787) (lf 122609573945487) (lf 136904835801273) (lf 17044376608787)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 3227973) (lf 8560118009301034123400)) (node (lf 1499191) (lf 106993846205060452603936802) (lf 3441021) (lf 1499191))) (node (node (lf 26939175854093) (lf 127007486173319) (lf 16040943791) (lf 16912449594)) (node (lf 53328528793617) (lf 132506252353743) (lf 139105067245757) (lf 53328528793617)) (node (lf 8707709976289488486540) (lf 136903761928345) (lf 3391835) (lf 8707709976289488486540)) (node (lf 106115288719541) (lf 128108608413863) (lf 136349106503696) (lf 106115288719541)))) (node (node (node (lf 11208302727) (lf 139101174472885) (lf 8855486620552901755048) (lf 286750)) (node (lf 99516339658901) (lf 58829979639883) (lf 203417436438578) (lf 136355146301546)) (node (lf 1859747) (lf 14228807826) (lf 3482023) (lf 1859747)) (node (lf 97318524493969) (lf 139103322218701) (lf 3391851) (lf 97318524493969))) (node (node (lf 13624254603) (lf 106115288670369) (lf 8781713157805590528170) (lf 16643981342)) (node (lf 31337759301641) (lf 14832771277) (lf 16712130743) (lf 31337759301641)) (node (lf 8486285992611741450374) (lf 1540278906820018198) (lf 3326245) (lf 8486285992611741450374)) (node (lf 7852204085) (lf 123710025179297) (lf 3375481) (lf 7852204085))) (node (node (lf 43431850270727) (lf 47834058006599) (lf 139104396091565) (lf 12885426234)) (node (lf 85837127663781805736280084) (lf 8781650092566125297806) (lf 9187586568371679461560) (lf 85837127663781805736280084)) (node (lf 129204361732267) (lf 66526963769369) (lf 3490125) (lf 129204361732267)) (node (lf 100617327796375) (lf 860261) (lf 3383707) (lf 100617327796375))) (node (node (lf 82209907429036952849055752) (lf 1035945575462789254) (lf 1974385) (lf 138552290541646)) (node (lf 53328528744465) (lf 132505178579089) (lf 1139548161054703804) (lf 53328528744465)) (node (lf 97318524477583) (lf 1558296054712582170) (lf 3539291) (lf 97318524477583)) (node (lf 106115288719513) (lf 1908841) (lf 10939990040) (lf 106115288719513)))) (node (node (node (lf 11208417415) (lf 1135011022027194524) (lf 1630362445917470762) (lf 475166)) (node (lf 47830433718291) (lf 113813212455051) (lf 8121131093) (lf 47830433718291)) (node (lf 1417385) (lf 14832804051) (lf 3522833) (lf 1417385)) (node (lf 132504104607917) (lf 1135028616360984732) (lf 3408241) (lf 132504104607917))) (node (node (lf 11476885643) (lf 106115221553312) (lf 68727060930667) (lf 1335354)) (node (lf 84628054252200188107210760) (lf 8707854109071898132620) (lf 2039929) (lf 84628054252200188107210760)) (node (lf 2751782921) (lf 122609976533143) (lf 3211569) (lf 2751782921)) (node (lf 12148170901) (lf 123709622460577) (lf 3473785) (lf 12148170901))) (node (node (lf 43433863667727) (lf 47834057990151) (lf 9298226494919463764140) (lf 737338)) (node (lf 8117414157133615890572) (lf 62128917192783) (lf 16913490154) (lf 8117414157133615890572)) (node (lf 11879686315) (lf 123709622509769) (lf 3457359) (lf 11879686315)) (node (lf 1107986675685277846) (lf 1941733) (lf 10939924496) (lf 1107986675685277846))) (node (node (lf 7674638256168252833928) (lf 14027399367) (lf 1657386792259289136) (lf 1876058)) (node (lf 123708011454621) (lf 8855378520966094717072) (lf 2056439) (lf 123708011454621)) (node (lf 1071953480082866342) (lf 68725987057755) (lf 3440993) (lf 1071953480082866342)) (node (lf 106115288703129) (lf 66527500755017) (lf 117657945423896) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162a34fc28704a5 0x16f42dd46a18bae 0x16ec2de85a08d47 0x16ec2de857e8d4b) (w 0x1314354c3b10d4f 0x1ab61fc84c08d57 0x1772357c6a10b6d 0x145c2c846b185ca)) (q (w 0x1ace00c82d88b23 0x167234fc2af0d3d 0x146c29646b58bae 0x153c2da859a8a5b) (w 0x78a225c2470896 0xec22a7c0ab0266 0x106235bc2e501ee 0xb421f7c28307de))) (q (q (w 0xae424446b9853e 0x162a35dc501091a 0x140435c458b8d6a 0xf421c46b98a06) (w 0x59427b46bd8302 0x40c1e146bf82c2 0x1b0e25e850a8d83 0x1b16337821d0cad)) (q (w 0x1b1e2e585cd0af9 0x12e428546c9875e 0x147628e85c88d97 0x1b36310821d0c71) (w 0x157a367c5850b05 0xdb426d455f8b4a 0xf741f08693040e 0x68e0d1823e840f)))) (q (q (q (w 0x187a26dc5850ac1 0x175c2b64561844a 0x3a368c57b0adb 0x15b42e446418c82) (w 0x18fe31f800e8da7 0x14dc12385110aa1 0xe5c1c982528a23 0x14de09a817e872f)) (q (w 0x77a2a8c2e704a5 0xf8427a46d5897a 0x16f42b346d787be 0x158a36cc5290acf) (w 0x1b6e2db85638bae 0x1b7611082290c41 0x8f236fc1550301 0x1b8e10d86e18322))) (q (q (w 0x172a372c5630af5 0x160c1d746e78b9a 0x64409445198a32 0x1bae2a582468dd3) (w 0x792374c1950dd1 0x8e2376c111022a 0xe8c28546ef8336 0x1bce2eb85588de3)) (q (w 0x1bde16386f58af6 0x15942b7c5cd0add 0x1be62af852a8acb 0xcd41f585910ad1) (w 0x7240a481288df7 0x1bf60b384d509b2 0x1bfe088811503b9 0xdb425b82070dfa))))) (q (q (q (q (w 0x40c11d823f097e 0x6f40ee420783ee 0x186c11486448dfb 0x8b4113861e8c8b) (w 0x1572380c645045b 0x1bf437447038b7a 0xfca37fc6ff026a 0x612382c13508e6)) (q (w 0x5940bf4707826a 0x1c2617781930916 0x18d4385c3f907d5 0x162c23f470d8c62) (w 0x18c431a83f90e1a 0x18ee31d800e8e1b 0x1bb625e86ed001d 0x262387c3cd0c65))) (q (q (w 0x1c3431b4099837e 0x4de08881368e1b 0x122c24482890831 0x1c4e0e081ac8e23) (w 0x1c5609781950305 0x1c5e1ee83e109a5 0x1c66143828d0919 0xb6c14382af0609)) (q (w 0x145c2d142af85b2 0x19f228bc47f05b7 0x168e309868f070e 0x1c6e0b0816d0871) (w 0x1c761ef82b908c1 0xc16125824d0609 0xb622cac5d70b29 0x16f42d7426f84de)))) (q (q (q (w 0x175e2eb85aa8b5f 0x172c38fc49d09d1 0x175c2ce45138a26 0x147628e85aa8e43) (w 0x131a2d5c1c3043d 0x14542e747238b6e 0x117a28ac5bb09d2 0x1b9c2dc445f87be)) (q (w 0x14362e2850c8b77 0x1c9608c80010a5e 0x16b2393c49d0c6d 0x175c2db45ad8b9a) (w 0x1a52395c4950e53 0xa3c013472d893a 0x1c9e39386388e5f 0xb622cfc6e70b3d))) (q (q (w 0x57c0ad47318042 0x1cce176825282bf 0xf4228dc51b0a8d 0x10ea2a3c11707b6) (w 0x131a01fc03f0082 0x1562020c3b30d4e 0x12ec1e843b38d6a 0x156619384b087a3)) (q (w 0x166235ac19b0c69 0x59c0c045998b4a 0x5140c045a582c2 0x165e2e685968e6b) (w 0x1cde21e849b09ed 0x13ea242c48508b9 0xfe402047398652 0x17142a9473b85ca)))))) (q (q (q (q (q (w 0xa14141814e8aa7 0x1cfe21f84ea8e7b 0xd0c132835b04a5 0xa0413a47418692) (w 0xd1a3a1c3490686 0xd1a3a2c35f04ca 0xc7418f83c10592 0xb263a2874104a6)) (q (w 0x163a3a0c43f08f9 0xc9412945bd8b7a 0xd6c1af82528e8b 0x1d261b582528e8f) (w 0x12ca3a5c1a503c9 0x1d3626884d9038a 0x105a3a7c3530989 0x52e26884d50296))) (q (q (w 0x15423a8c1590309 0xbbc168455185d6 0x17dc007475388ce 0x8fc0e1823c8bef) (w 0x4286854a8eab 0xbe4129450d848e 0x1d5e18e83168a97 0xade1e382b70785)) (q (w 0xf0a288c5110231 0x9da3acc3c5050e 0xa04139473d8e7a 0x1d6e17283b084e7) (w 0x1ba23aec5850b4d 0x6ac0ef475f83de 0x1ba427f875f0ec3 0x8c0f580be8dd3)))) (q (q (q (w 0xa5414c850c8047 0xa2413f83f28ebf 0xf0c07e82fe87e7 0x3f6126824b0782) (w 0xcf619e833b0659 0xec23a9c3a30ea5 0x14323b1c3350dca 0x1d22184c3110612)) (q (w 0xbcc2a5474986ce 0xa5c06883768a97 0x94c15c84368ecb 0x131a3b3c2870d3e) (w 0x1aa61fc83570d52 0x1da62ec80e70be5 0x1fc03e80150051 0x11d439a8184802b))) (q (q (w 0xdd436883ac8e6b 0x160e3ae85828da3 0x4da3aec3570759 0x1abc263476b828a) (w 0xf9a3b6c3f907ce 0x1dbe23c858b8b16 0xcd22b5c5850ad5 0x940a747718136)) (q (w 0xd040108342804b 0xb5c00e82d0829f 0x1dce0f3823e803b 0x172e2e685cb09d5) (w 0xd022e6c1030475 0x9da3bac14f04ea 0xf0200ec2d1003a 0x7c09b477786c2))))) (q (q (q (q (w 0x723bcc1dd03be 0xae41e0477b88da 0xfe41f3477d8576 0x15fc2b383328eff) (w 0x11e42cf84e48f03 0x1e1607183b08f07 0x105a3c3c1f903c5 0x126c2724789828e)) (q (w 0xcd437283aa8f17 0x1e3635384c08dcb 0xeba3c7c3610ee9 0x1bd602d82c50dea) (w 0x15d237bc6f70761 0x10c15245758b0a 0x163a152c4350866 0x974161458f8e06))) (q (q (w 0x1e4613583408e07 0xcc23c9c12b07d1 0x7c0ee47958db6 0x7e426a479783be) (w 0x21e04380988f33 0x12c204cc1150359 0xf8425941ad87c2 0xf4e08b83d28963)) (q (w 0xfba0adc11302b5 0xf8425743ef87ba 0x11761ef845c895f 0x104a20ac3dd0829) (w 0xf7420b441387ba 0x106e1ee841a882f 0x1062230c3df08c1 0x454389441987ba)))) (q (q (q (w 0x1c4e25d87048967 0x57a2acc3e10ab1 0x45c1e8415f8226 0x1dde1d0877687a3) (w 0x6a214dc2410535 0x424096410d821a 0x4b61ec84488213 0xf3a0a9c10b02a5)) (q (w 0xf7c242410f821e 0xf3e23387088353 0x1ba2224c2310dfd 0xe5407e4485801a) (w 0x906120875e81fb 0x2121c2430611 0x14bc08c40018a1e 0xe5629881188613))) (q (q (w 0x462287c5330231 0x150c0dc41198a6a 0x91e2a682468373 0xab62c285570559) (w 0x148a28fc5490a3d 0x152429245238a92 0x6e62a481b88a4b 0x14f2297c5c50b11)) (q (w 0x171c1ca45318b8a 0x91e2e38246872b 0x1482287c5b50a1d 0x15e400045218af2) (w 0x446088800e8003 0x3a08ec11d001d 0x44c0074117822e 0x45608a800e8227))))))) (q (q (q (q (q (q (w 0x3a08dc11b001d 0x190c00745338c32 0x3e2ef800e8a6b 0x4a2003c0070251) (w 0x34094400b8016 0xf54122810e801b 0x4a61ed83d2821f 0x6a20a3c14707dd)) (q (w 0x12ec22441a98572 0xb261d182c8848b 0x1c0a1e9c7950d59 0x15bc2ad43d5852e) (w 0x2c003811487df 0xffc20085108893 0x14f600085408803 0xb64168803d054d))) (q (q (w 0x15063698376854f 0x83c1c380d309d6 0x152610c823c8a87 0x139a2a6c3870ec9) (w 0x15e623e85578b3e 0x2c00680070c75 0x162612b82428b0b 0xb1a2cfc5af0ab9)) (q (w 0x9022dac05704c2 0x1b9c2c64315862a 0x171e36983748b8b 0x28c1ba85650665) (w 0x13a22efc30f06a6 0x171e10780d30b8e 0x142a30cc0d10bbd 0x1b64070446d88da)))) (q (q (q (w 0x190e20285108c77 0x11e236cc1e70471 0x145426246e9887a 0x18661c386188a2b) (w 0x171a37fc2dd0789 0x110c28845c7870e 0x10fc23c4443888a 0x11b61d1846c888b)) (q (w 0x1446068838706e9 0xd22381c1c90359 0x1c0c27d470984aa 0x193c2c244f589ea) (w 0x193e1e6841c8b0b 0x1c0e12a83070681 0xd1c1a0808d062d 0x4b62cd812c8ebf))) (q (q (w 0x1d7a087c10f0929 0x9541a3459b8506 0x13a436383ac8f2b 0xfd414183f08f37) (w 0x1e063c083ac8f3b 0xd1a3cfc21709ed 0xcc2138c4b904e2 0x9fc3af47a184ba)) (q (w 0x9a43af427f8496 0xb1225cc24b0972 0x7e411c46f98df2 0x1b1e36384ea8f47) (w 0x1e961c6820f075e 0x7940f181bb0131 0xd8c1ae82528f4f 0x9c605882708f53))))) (q (q (q (q (w 0xdbe1b7836904a5 0x1eae25481f309a5 0x54a29dc0010a75 0x12c20a9c3090a62) (w 0x1462184c4170242 0xc5228cc5d305ba 0x23c18b4315861a 0x1eb626e850a8a63)) (q (w 0xc3c3d047af88d6 0x1ec62c183ae8f43 0x1ba2222c2df0889 0x1acc1a346e985b6) (w 0x154c14d426d84da 0x115427b45538dd6 0xb9407a83ae8d67 0x11f62c1847c8f67))) (q (q (w 0x114c27a47b5875e 0x1d7a229c4dd04a6 0xeb227ac24b04ca 0xc1c1a446a78d4e) (w 0x1ee60fc823a8f6f 0x1cca158c2b10e89 0x160c1d842e985d2 0x1e341d8473388f2)) (q (w 0x16ce2b585b28e8b 0x1d6c3c6c58308fd 0xc3c19947bb85ca 0x1efe18783308f7b) (w 0x13d23e0c1a503b9 0x12a426a47c3896a 0xb9e17387488f8b 0x1b1e1c686c70759)))) (q (q (q (w 0x15f23e3c30f0a21 0xe34289c3ad0a26 0x134c19384b08f93 0xb9423e875a8f97) (w 0x1e6e1c6879a88fb 0x110a3e6c49d0a29 0x1423e7c4a50946 0x6c408742b5856a)) (q (w 0x10fc37584430a5e 0x139c1c4838b0806 0x13a426284c10d5a 0x1b9c2bd85d7093a) (w 0x43e2bf86a30afa 0x6c620281eb098d 0x13a21c4c0d306e9 0x12dc26c42118422))) (q (q (w 0x7c04681108717 0xcc424883e68a5f 0x1f4637982c68dd7 0x145e2c083f90a2d) (w 0x100e20184050885 0x13e2202c3810da1 0x57c0c247d3837a 0x10a4285415f8306)) (q (w 0x158c39147d58916 0xde42b283308e47 0x7fe0ff823a8663 0x6742a44565842a) (w 0x1f5e10a823a8a93 0x1f6628280650305 0x1abe26386af07d5 0x1fc0a682910029)))))) (q (q (q (q (q (w 0x15ec2b187bc80ff 0x1f6e19081ac829b 0xfd23eec12b0309 0x3d430547df8252) (w 0x1d34184814a8fc3 0xc2628785548297 0x14be1a0852f068d 0x64e08f81930e21)) (q (w 0x155635687290925 0x602394c08b0229 0x4d40f1474d88d2 0x44c08881848fc7) (w 0x9be238826e8fcb 0xfdc24d855708f5 0x1a4a238c4d909aa 0x151c21b45578e2e))) (q (q (w 0x1f9e14f82d68d27 0x1fa61468283068d 0xfb421085970b19 0x165e24d86ac8b1b) (w 0x8e427b816908b9 0x16ee2dd84e68fd7 0x1d2a3f6c2b10789 0xa0c13b474b8256)) (q (w 0x1fc60de80988fdf 0x1544173832909a9 0x1fd614082768fe7 0x1c9602280470e49) (w 0x10ea236c4dd08d9 0x17723fbc4350566 0x179202ec05d00be 0x16602e862500b2)))) (q (q (q (w 0x179202ec25d058d 0xb8c23f405f85be 0x1cce16f87328ff3 0x1fee23184510869) (w 0x135e143828909ad 0x19b23a8c46f0ea1 0x195432b8661040e 0x64400342078bf6)) (q (w 0x64422447fd832a 0x5840ad47ff832a 0x774282823902fe 0x200e317800c9003) (w 0x199400580070c7d 0x2c0038640900b 0x15862b0861c8c83 0xfbe1bb83ef0589))) (q (q (w 0x19ac403c29705c6 0x202623784690cd2 0x1c089811102fd 0x18bc00541138016) (w 0x18bc003480b8a66 0x1b42401c8031016 0x8a432a46d1869a 0x34402480b8456)) (q (w 0x20364058560900b 0x34089480f83ee 0xece1d982c48227 0x150614b85410e7d) (w 0x130a395c72b0985 0x1b7430f45bb8b76 0x16ea409c80f1023 0x64a2ddc43f07f2))))) (q (q (q (q (w 0x88c32b419388d2 0x203e40786dd1026 0x117a409c46902fd 0x2056244848d0572) (w 0x1f7a40bc6a70989 0xc3c2e347df88e6 0xf3435083e89033 0x1b4618786d09037)) (q (w 0x64a39cc7390359 0x1ce4257481d88ae 0xb841728672895f 0xdfc1c086148ce7) (w 0x1ce63d8847e8c2b 0x1ec609284510e21 0x17e3ad805f0761 0x207e2fd80f30c1d))) (q (q (w 0x180634183570c01 0x1bda3f4c7e90831 0x23c04c482185c2 0x3dc17286a89047) (w 0x209e09987a6904b 0x20a633083810c1d 0xeca415c6f30589 0x11cc3a143b3852e)) (q (w 0x7bc005482d8a0a 0xe34342482f83ea 0x17c2308c6150c22 0xc3c2024615893a) (w 0x20c615d845c880b 0x20ce124824b073d 0x1d622d1c6110b45 0x20c427c47599066)))) (q (q (q (w 0xe84315483189ee 0xd5c07b847c906b 0x20e61c38628906f 0x61c0c6823f0c41) (w 0xbd417d8252831b 0x6400f818285eb 0x774394850905f7 0x1fea41dc50703c6)) (q (w 0xa343c447fb82ae 0x136241ec4d309aa 0x12c4193824b0f12 0xdfc3144327907a) (w 0x2064314483f89d2 0xc0412483029033 0x189c1a686aa8603 0x5940b4817e8607))) (q (q (w 0xb7c1d741698a12 0x210e1fc847a9083 0x18a2422c30f0c4d 0xa4c38d48478702) (w 0x123c23284188e37 0x152c1e044658916 0x1b3c42383ac9093 0x15840fe838a9097)) (q (w 0x12dc2b041fd881e 0x213e10086dc909b 0x12a4427884d09a9 0x7f630f81fd1006) (w 0x1c0436e82170ddd 0x103c2678803109b 0x21320fec1fd0c3e 0x133e30f856103de)))))))) (q (q (q (q (q (q (q (w 0x18e2427c29706ed 0x10f410684f109d6 0x19c034872889e3 0x13fc0c181dd03c6) (w 0x152c0a548518a02 0x1e3e1d0878e90a7 0x187c10f82390db9 0x132c42984ab099a)) (q (w 0x52408f862f09c2 0x215606a8289082e 0x1544253863905de 0x3fc40848578c5e) (w 0x1fcc1e188570c16 0x132c266862f0746 0x1c3c21f876e8fe7 0x140c28482a50c66))) (q (q (w 0x47c305871d01fa 0xb7431a841710aa 0x129c31c8367049a 0x189c12e83f70a8e) (w 0x189412583210f1e 0x3f631884c90fe6 0x1c3c1ea858f07cd 0x186a152c25d0c66)) (q (w 0x164401843702ae 0xbf420784830902 0x13243f984ab01fa 0x186c237843281fb) (w 0x214c02c82b909ba 0xa4c07e82f504a6 0xb7431782c3058e 0x1fcc31284cb0512)))) (q (q (q (w 0x187202cc5470992 0x69404d81d103c2 0x4ac1878497066e 0x1d7c002827481fb) (w 0xe8419081d1862e 0x3f41f541e18f1e 0x15742d685670b7a 0x16415240fd8ab6)) (q (w 0x784313825d01fa 0x13341fb849b05ba 0x189431884cb0512 0x17d202cc4c90fe6) (w 0x200c305820301e6 0x8f40e186cd0436 0x3f631084e1047e 0x1ca20f0c1671005))) (q (q (w 0x60c0f181dd00c6 0xb4c28482d480c7 0xd3426c86368407 0x168c1d742a58696) (w 0x11fc0c680e301f2 0x17442e982db0d9e 0x8341fb82e5107e 0x18e431584cd0936)) (q (w 0x1b24274418d89de 0xb7407182d3871a 0x864245823f0c16 0x103c401816d02ce) (w 0x1404315818d0c6a 0x18e40e4849b041a 0xca436084cd09de 0x13bc25884cb0a06))))) (q (q (q (q (w 0x524401418d8392 0x40411f82d5833a 0x13340e4818d0bba 0x724277821e831b) (w 0xc843c8841685eb 0x12c427f85030496 0x122c31a88410c4a 0x189c17a811f02da)) (q (w 0xebc1d682dd069e 0xe3427485d30d9e 0x41407d862b0c16 0x140416a823f01c6) (w 0x18e40e4849b041a 0x17d426684cb09de 0x7e40ee418d831a 0xbd640780c885ab))) (q (q (w 0xbf633683530bf5 0xd9e40684bd0c4d 0x8a41b383530c6d 0x20321b3c2290bea) (w 0x106a1b3c367096e 0x74c0be44818512 0x4ac37e4497847e 0x59c122870d1006)) (q (w 0x8ec11f81870336 0x55424b44a78c5e 0x125e0c880af0a66 0x184409806705fd) (w 0x74c08d8161092e 0x64411e8343015e 0x95425381ef1006 0xd4c3138341029e)))) (q (q (q (w 0xca418f87990c6e 0x8a431785f504a6 0xf0c15b880d06ce 0x46e1a583c705ba) (w 0x200c10c821b1065 0xade11f823d03de 0x8ec10a82171065 0xadc0c8880303de)) (q (w 0xca60fc838a856f 0xd2c1e182b70235 0x78208dc80d0452 0x135411d823f0392) (w 0xd4c31b81e183f2 0x46c1d085f50c4e 0x20341b382290696 0xd341a986028237))) (q (q (w 0x181c1a7868c856f 0xd5c2ff42b7856e 0xd5c2fa43c38cf2 0x46c0f086370c56) (w 0x20341b382290696 0x7860fa823e8237 0x203408d8497832a 0x704411411b8dba)) (q (w 0x105c243874c894f 0x93417f44878512 0xf0c33d42ff8496 0x7040ee42b7856e) (w 0xd0c25386d48787 0x132623987068963 0x132e350870f07d1 0xd0c0a780af0a65)))))) (q (q (q (q (q (w 0x133628e84e6829f 0xa0e1a082830ee9 0x13be2d8859107d1 0x8e228ec5c507d1) (w 0x342c7c1910436 0x1ce22d6c1c10132 0x61c0cc85dd05ca 0x16c637782390c6a)) (q (w 0x17741d2818d0a15 0xebc42082e50c4a 0x122c0b68112831b 0xb740c68635081e) (w 0x13a42e986cf075e 0x16c410682350392 0x126c31780e306fe 0xec0bf418d87ee))) (q (q (w 0x4bc38a80630077 0x1b3410d81071006 0x200a031c639046a 0x18c11c81950322) (w 0x18ac0c686390952 0xc8418b406383f2 0x12c414180af031b 0x18c284847508e6)) (q (w 0x189c0fc87990652 0x18ac1ab834f0c6e 0x18e31485f50696 0x189431985410c69) (w 0x12c623a846f08d2 0x1bc2218279058d 0xb8c3fc87830316 0x62c184829a80df)))) (q (q (q (w 0x9e63c1847f087e 0x1c42a9843f08e1 0xd2c037827904fa 0x174416d85c90de6) (w 0x164245406f89d2 0x101c0e4821f02da 0x1bc31a819b0dde 0x11c049831b0962)) (q (w 0xe241bb8049008a 0x14942b680d901ae 0x83c27485d50b92 0x188c30b84e1070e) (w 0x8a430580d30c5a 0x1bba022c3f70936 0x262037c1fd0436 0x1c60f181dd0116))) (q (q (w 0x1c4097858f1005 0xca402286390952 0x17d4071834b0f32 0x4142ee80ff0c52) (w 0x8841b3880d00c6 0x116114811b0dba 0x7f6038812f1005 0x1c3427682dd0781)) (q (w 0x95409581350a16 0x1d7c0ee818702f2 0x72425681c10472 0xe8411481fd109a) (w 0x8a40fe42798b1e 0x117427e427d8b1e 0x13f214dc24d0726 0x1fe20d4c3c10352))))) (q (q (q (q (w 0x18941fc870f0b16 0xe5c13482650c62 0xa6c3af82550352 0x61c31a83a10c5e) (w 0xa6e23787ac84d3 0x213410b823904d2 0x18dc2c7827904fa 0x130a134c3a10452)) (q (w 0x2e402480470c86 0x149435180d701b2 0x1c9c38f85d50b9e 0xd6431686230c2e) (w 0x9e631c863706aa 0x17d430586ef0c6a 0x83c13c427d835e 0x8a40698639070e))) (q (q (w 0x11c20084c28613 0x36439380b90092 0x173c29286a301ae 0x18d438884f10baa) (w 0x77409a86310612 0x38c13e8235037a 0x18b431186170c5e 0x83c258850b06aa)) (q (w 0x17741348639070e 0x182c069834b020a 0x189c1d0862901fe 0x17d4022863706a6) (w 0x203408d86dd00c6 0x484110822906ce 0x69c0dc4047835e 0x9e42ea81e90126)))) (q (q (q (w 0x18dc06987270e3e 0x8a431c820f070e 0x5fc09a87108093 0x87c08f816102da) (w 0x12431a819b0dde 0xe1c10784b1008e 0xd4c31382690c72 0x38c1a580450c6e)) (q (w 0x4142ee85f50c5e 0x18c07f860b01a6 0x46c1108367101a 0x11611486290dba) (w 0x5fc1e7815500d5 0xe8413881350306 0x11c3d884de808f 0x12c428580490c6a))) (q (q (w 0xd2c31c8387041e 0x34c08285dd01c6 0x8dc31480ff0c16 0xe840f781f51006) (w 0x7e431b83530c4e 0x1b7403185f5008a 0x8a41b3880d0236 0x11c40e40498442)) (q (w 0x15d41c4404788d2 0xfa41a18593060e 0x13f206cc12b03a6 0x5540b2814f0fb6) (w 0xd1c1668274829f 0x6040bf801b03a6 0xe841e0827f029e 0x189402a8806829f))))))) (q (q (q (q (q (q (w 0xe5c06c84f50306 0xfe4387814f06f6 0x18a4069862f0c62 0x142c26e86330c6e) (w 0xfc206cc2290742 0x36409a84b90836 0x200c28584dd0252 0x36611486350742)) (q (w 0x15b4161870306f1 0x1cdc261414f8de6 0x53c2ce85b708f2 0x18c4171829707f2) (w 0x11bc23986250c66 0x18d406c850108ea 0x189c1d08049008e 0x7d431b880306a6))) (q (q (w 0x7e411b823303de 0x182c069804503ce 0x18c08280ff0bba 0x1b7431785f50c52) (w 0x8a4110834b0236 0x116380880d06ce 0xf22023c28b004d 0x924125828b073e)) (q (w 0xbd406680ab004e 0x200c10a8217038e 0x8fc0ca81910332 0x12640781030476) (w 0xa441a683290c6d 0x2ac05680270c4e 0x200c0e382f5019a 0x8fc0ca81910332)))) (q (q (q (w 0x124315880f0476 0x14c436a40638696 0xd3431384bd068a 0xa4414283290c6e) (w 0x124315880f0496 0x1c0403180c30696 0x8a42b082210c42 0xd3431340d9808a)) (q (w 0x46e25b84bd0c6e 0x78c0978133004d 0x40440780c301b2 0x124315811b00c6) (w 0x11411086210e02 0x9e11485610696 0xd141a183a504e9 0x1e6431b834d0c4e))) (q (q (w 0x21c12583230656 0x77c06581350266 0x21e08d834b03c6 0x5b427485190915) (w 0x72431c821f071a 0x11a4377806f041a 0x30e24d860b0336 0x200c2c782d30c71)) (q (w 0x32e24d820d0392 0xe3440184a90c71 0x32c11c85b10322 0x48408f81fc81b3) (w 0x30c31a82e501b2 0xa9431b83f70f32 0x21c0568627069a 0x1774305811b004e))))) (q (q (q (q (w 0x18c071810101f2 0x203c1a580490c56 0x8a43108561008a 0x200a013c7010442) (w 0x1af2022c219042a 0xec0c1406382b2 0x14615e80508077 0x21e10282011005)) (q (w 0x26c05381df0c39 0xf9c2c9856b066a 0x74312825d0e1e 0x1aec24583f70566) (w 0x140c23480870336 0xbcc1b5834b09fe 0xdb42fa862f0e92 0x1b7431883610c4e))) (q (q (w 0x21e27f8070803b 0xc3c3de85b30931 0x1fbc24382d8814f 0x36612e87628187) (w 0xad208dc3db07a1 0xf743c4414f806e 0x6e625b87aa834f 0x1122100c0f90ac9)) (q (w 0x12dc3cc4205801a 0x9c6092881c84d3 0x9b213cc28704fd 0xe9427a426d874a) (w 0x9fe1d287c284fb 0x18a142c5091059 0x1c5c41e406388de 0xa961ec84428517)))) (q (q (q (w 0x100a15ac4630fa9 0xf643e742bd87ae 0x30e23a80c285a7 0xa1213fc36304fd) (w 0x4940c9428588ea 0x30e39a80c28327 0x6d4086802f0a79 0xdd41b98083014a)) (q (w 0xc3c3de84990926 0x1994402402f879a 0x436413880c8107 0x10120dac38f0549) (w 0x97c16342f581a6 0x9c17a405780ae 0x5b4089858484bf 0xbd6246848b07ba))) (q (q (w 0x17841e382e10c99 0x123c232807f051a 0x1614323816b02da 0xbd4284846908ce) (w 0x1d5440781f503f2 0x2034113823f047a 0x85c11c407f85ba 0xb842f8430983de)) (q (w 0x83c363431b8cee 0xcae0b2815a8647 0xd162e486a107d5 0xcaa191c0270645) (w 0x16da195c17f0076 0x7e431b84c70996 0x18c4022823903ce 0xcac0958135025e)))))) (q (q (q (q (q (w 0xfdc380880d004e 0x10f431c83230c16 0x7bc11c43558452 0xd8e31780450226) (w 0x10a441d86c30ef5 0x1044033817f0856 0x1c540fa812f0812 0xb84228862506c6)) (q (w 0x182c07d85dd06aa 0x1fc071880d0646 0x11a4245843d091a 0x8a431c82dd0e02) (w 0x1ac3f782d086cf 0x6428384bb097a 0x87c0de81db03ba 0x7bc089436b8472))) (q (q (w 0x10ac1b5437383ea 0xdae0c1817f0076 0x21221c7c74904d1 0x92c1d1839f9066) (w 0x13ac12e83448793 0x212425e837b0c4e 0x8a4317880d056a 0x122c21e848d07ee)) (q (w 0x206215ac70108d2 0xe8431383458e4e 0x18940358181056a 0x1064125828d0792) (w 0x18e4305820f071e 0x87c09081c9089e 0x18c4099812b0472 0x18bc1b9836b026a)))) (q (q (q (w 0x11a4246848b08a2 0xad61148701101a 0x141c1d080b303bd 0xf4608d850a8793) (w 0x92c14683c9073d 0xad4004838f0832 0x4841b581350266 0x8e410f81c9037a)) (q (w 0x2034228844f06e6 0x122c24682290c5e 0x117a15ac70108d2 0x10640b6839f8492) (w 0xf5e0ea84b70472 0x9243be801d0831 0x5b410f81bd08be 0x16e41bd85ca803b))) (q (q (w 0x92c14684c71092 0x79c0fc84190c6e 0x9c285801d0472 0x83c21e83f70c5e) (w 0x8a431c80ff0c16 0xcac09a812f07ae 0xf5e406870108d2 0x18a431282970a85)) (q (w 0x18cc1eb82290746 0x41407f860b056a 0x18e41b3862b0206 0x10f4246807f0452) (w 0xb7438084690916 0xcac097811280ff 0x1fc22b844d099e 0x1c0431784690916))))) (q (q (q (q (w 0x1b7416e880d0452 0xd9e1fb881a80ff 0x44c11c81bd03bd 0x1e8c388440186e6) (w 0x60409281650b4a 0x11a40c181350e2a 0x26400281368807 0xf741ef8488826f)) (q (w 0x10260ab8128880b 0x4ac2de870f07d9 0xb1c228832b0aba 0x1fc1f1825d0e22) (w 0xdcc201805503ea 0x1c04114862f08d2 0x122a208c80d0dba 0x594035823d00f2))) (q (q (w 0x4d40bf803b02c2 0x189420886310887 0x18bc23483730806 0x203436e87010452) (w 0x4a416683f48823 0x5fc0ab81650916 0xc0a224c469026a 0x18dc177862b0e4e)) (q (w 0x18ac1d183d68607 0x38c181848d06aa 0x9c4228816d047a 0x189c20884490e22) (w 0x100c0fa81e700fe 0x8a4317846906e6 0xc0e40686dd0e02 0xba41a4831d0a5d)))) (q (q (q (w 0x1144246832b059a 0xe9422487110fd2 0xb36234862f00ce 0x1c443f483551069) (w 0x1c0423482290c5e 0x9d41a3431d8dba 0xd561d0874705f2 0xd5431587270d55)) (q (w 0x8f4071831d091a 0x9c4228816d08b2 0x18dc03f80270e22 0x100c18182cd03ce) (w 0x7d4317846906e6 0x8a440686dd0e02 0x7d418182cd0886 0x18bc23483730806))) (q (q (w 0x203436e87010452 0x1fec1958710859b 0x13fc25d811b03aa 0xec4315430388d2) (w 0x436002810c863b 0x11a41b98303059a 0x1c04114862f03ea 0xc72166c80d0dba)) (q (w 0x1ac2e083cf0d9e 0x38c1fb8079098e 0x59411e84890916 0x74c0bf803b02c2) (w 0xdcc20182cd0032 0x1fc406802703ce 0x1c04234862f0dba 0x64a166c2290c6e))))))))) (q (q (q (q (q (q (q (q (w 0x11a40b681610a6e 0x4d40978710863b 0xf44219435588d2 0x1ac16782cb10a2) (w 0x76a167c03b0306 0x1600280190fe2 0xec03c815b059e 0x122c1aa818302fe)) (q (w 0xb3e18e84690c5e 0x41424682ef00d5 0xec4260862b07ee 0x174c2e786cf0d46) (w 0x18e4002872709ce 0x60c01d832b089a 0x18dc234807f004e 0xb3c21e820d01c6))) (q (q (w 0x1c04166823f0472 0xf3e114880d0dba 0xf9431483150925 0x189416282c70b6a) (w 0xfdc1ff848d05de 0x1bcc2eb86a30982 0x1c9c27385c90b9e 0x18dc3168617004e)) (q (w 0x177409a8631041a 0x18e43d2862b020a 0x38c3178113099e 0xd8c30582cf087a) (w 0x8e418e83cf025e 0x1fc406870108d2 0x8a436e82cd047e 0xe7c20c43d180aa)))) (q (q (q (w 0x40c09a848d056a 0x18e43d2862b020a 0x38c3178113099e 0xd8c30582cf087a) (w 0x8e418e83cf025e 0x1fc406870108d2 0x1b74166823f0452 0x18a43d08626873f)) (q (w 0x17242858563097a 0x1c9c0c084e70852 0xee422f862507a2 0x18ac1cf82b905de) (w 0x182c26786390f4a 0x4bc31883630226 0xb3c21e83cf026a 0x8e4071820d063a))) (q (q (w 0x203401382cd047e 0x8a431786dd00fe 0x18a215cc70108d2 0x136426a840700b2) (w 0x8fc25b8229077e 0x1b7440682b903f2 0x1c3c34f843680b3 0xfdc13483e906d2)) (q (w 0x122431885470196 0x4d403c860b020e 0x8640b681610256 0x7f4038811f0806) (w 0x12dc38084690c5e 0xec42bd86a10472 0x9c11480590c56 0x7e411f80e300fe))))) (q (q (q (q (w 0x32e36e880d0572 0x97429980af0c4d 0x604312870f02b2 0x1e417883eb07d2) (w 0x101c09581070c62 0x77400f80c507ee 0x854200826909a6 0x48409181c9037a)) (q (w 0xec42bd86a10196 0x1fc01380590c56 0x1c0423482290c5e 0x8fc0718239096e) (w 0x1b7440682b903f2 0x142c15a801c80b3 0x18ac1db836d020a 0x182c0e4832304d2))) (q (q (w 0x5b41b182f50c72 0x103c203806f087a 0x89c114848d0916 0x8e425b870108d2) (w 0xae40fc823f01c6 0x7602c86dd101a 0x135c0ee8135034d 0x12dc0e481bd09a6)) (q (w 0x1be045853280b3 0xec0f181dd000a 0x4d4145407f8306 0x10fc20f40cb896e) (w 0xc9c10d880283fb 0x32c09a812f0392 0x1e8c2ab870100fe 0x7411486dd03f2)))) (q (q (q (w 0x1fe40684b7097e 0xad60ee808b0fe1 0x19cc2f642b983c6 0xad2166c3b100be) (w 0x7e43d184b70196 0x12dc0fc8070856b 0xc8e3d181c9059f 0x4bc401858f064d)) (q (w 0x12fc25b85570646 0xad40e4822908e6 0x7403f81f90e02 0x18a215ac80d0f46) (w 0x1bcc2ee82e307aa 0x139c31585c9020a 0x18e4313843f0f36 0x1142d682850c16))) (q (q (w 0x4bc09984a70936 0xad40f181df0196 0x11d431886330c4a 0x1c0431a847308de) (w 0x8fc2ab820d01c6 0x9c11481f90f46 0x203425b84bf003a 0x32c0f1407f80fe)) (q (w 0x1fc36e4285896e 0xfc43ce841a80ff 0xf6c2048372856b 0x740f181f5056a) (w 0x203425d86dd00fe 0x1c4a191c47302fe 0xad21b1c3f704aa 0x7d40f788030812)))))) (q (q (q (q (q (w 0xc8c00c872903ba 0x11cc0c1817f0076 0x7440682290976 0x91a191c6dd00fe) (w 0x189c29c83330616 0x4fc13d80af0212 0x26c00c80bf0a66 0x20341128027044e)) (q (w 0x4c114862d0c46 0xd244228628827f 0x126424d84f70a06 0x1e9c0d2808f092a) (w 0x8f4071813f03ca 0x107c154843f0c72 0x16542eb83e90842 0x16dc29185630d42))) (q (q (w 0x1db426382550b86 0x18c4387863307f2 0x8a431a86370bea 0x1fc00e880d004e) (w 0x59440781e70dba 0xec191815702c2 0x200c0bf81510306 0x203411481f503de)) (q (w 0x64037413f8dba 0x8a409f81e303ba 0x1be01d8183101a 0x874305825f0c51) (w 0x9c17287450e4e 0x18dc00e86350dba 0x76a09fc07f0452 0x82c3de81a50136)))) (q (q (q (w 0x15dc2b8851b0ace 0x920f2c80d004e 0xa4c16882eb0826 0xc3c06981e506f2) (w 0x141c0a8873d0c52 0x3fc3058103041a 0x14035813f0c56 0x18dc1fc85dd0306)) (q (w 0x18c400e863500fe 0x5fc25e86270646 0x203411c80e30076 0x8a403786dd047e) (w 0x85c1a2863883cb 0x3fc30581e51006 0x38c2ee813f0c56 0x1b7411c8161047e))) (q (q (w 0x1bc25e862702fe 0x1fc31b83f9101a 0xc8c318801d0c6a 0xb7c37b413f8452) (w 0x1894315825d03cb 0x189c09f87d9020a 0x8fc07186350c62 0x1b7400e80270452)) (q (w 0x12f40c180550646 0x18e209fc80d00de 0x16dc35f859503fa 0x131c3878633095e) (w 0xfe40ab816102ca 0x18d431b86311006 0x1fc00e80270452 0x79c0fa81ef02a2))))) (q (q (q (q (w 0x5fc03784ff027e 0x1be19186dd101a 0x9741fc87230669 0x54616f80d8827f) (w 0x7740fec7f10471 0x40c02f862a8417 0x56c00180b30202 0x8e42bd808b02c2)) (q (w 0xcd40f3856303ba 0x9c313825d027e 0x7431a86dd101a 0x8a4312807f0c6e) (w 0x1b3202fc09b01c6 0x18ac0838733087e 0x82c406413f81c6 0x20bc03785050dba))) (q (q (w 0x2bc058853302aa 0x1b74406817d00be 0x1bc23a846f0a0a 0x8a419186310c5e) (w 0x5bc37485be80bf 0x7bc11984c71006 0x203401381e703ea 0x18dc00e86350dba)) (q (w 0xb8c105807f0452 0x14cc01980610bba 0x141436e880d015e 0x18dc1fc84750c4a) (w 0x18c400e863500fe 0x1bc0bd82290646 0x17720bdc05f0032 0xb7c171862b020a)))) (q (q (q (w 0x14fc0c7847e8417 0x11042c0839505b6 0x1ccc1d881eb03d2 0x40431585f50d52) (w 0x9c11385dd020a 0xfe431686170442 0x63e114820b01c6 0x7b61ca854503d9)) (q (w 0x4fc0c581b7016a 0x18e427b87f9098e 0x10fc24d82db0d46 0x16042bf843d0882) (w 0x18ac16687330e8a 0x185c1128221004e 0x8a431286350c5a 0x2ca036c06d01c6))) (q (q (w 0x17c0bd808b0032 0x141440681e303ba 0x82c0c7806d0206 0x18c431a83f90c4a) (w 0x18dc23786330646 0x140423a807f0452 0x17e36e801d00de 0x18a414b80d306ed)) (q (w 0x10fc31c84fb06f6 0x15b416d8479087a 0x8cc26385b70b7e 0x3fc305805f03ce) (w 0x9c105818f00da 0x11bc31985010dba 0xfe403784750c4a 0x7431a807f0c6e))))))) (q (q (q (q (q (q (w 0x17e11483230c62 0x18ac036c37b0dfd 0x10fc222873f08f2 0x86c37382db0c72) (w 0x131c40185b90b7e 0x1d540f381f5041a 0xfe402f823f047a 0x18dc31886330c4a)) (q (w 0x142423784750c6a 0x9c114832300de 0x1b7403f801d101a 0x5ac1af801480bf) (w 0x17741d0823d068e 0xb7416f82e30c56 0x1d9c3f68436802b 0x18e421f863308de))) (q (q (w 0x58410d835f06b6 0x18bc1d0823d068e 0x55c0b7406f887a 0x10fc022804f0c66) (w 0x3f407986390c16 0x18ac35b83b10bba 0x5423c843d00de 0x884013825d0c4e)) (q (w 0x170436785bf05b6 0xfac12a83e90796 0xfe409585b70d42 0x7431a807f0c6e) (w 0x7540e981350c62 0x7bc401880f0bea 0x203402f812f0dba 0x55c31940158452)))) (q (q (q (w 0x19431c8181087e 0x1adc1d885dd01fa 0x7431a8221004e 0x1452027c4750452) (w 0x17741c3818b05a6 0x182c31c80650c52 0x11410d85a504b6 0x1bc11e8627041a)) (q (w 0x11fc23c804f0c56 0x16fc16d86170c46 0xfa41e585c10d9e 0x16dc35083eb04aa) (w 0x17d40ea81d30256 0x1b740f78803101e 0x543128475025e 0x7431a83f9098e))) (q (q (w 0x203402f81350c62 0x8a403f8637004e 0x86c3ac82b0809f 0xf1416883c7008a) (w 0x1be31783a3047a 0x1940c0816300f9 0x1bc31586b70bba 0x189423a804f05ba)) (q (w 0x7bc2fa8803002a 0x1b3c09786dd101e 0x1a841f582550b82 0x4ac01384c70b6e) (w 0x18d403f863707f2 0x17c09a8631003a 0x1b7411f8229101a 0x1a7200ac6dd0ee6))))) (q (q (q (q (w 0x1aa2027c69507f2 0x3e431585f50db2 0x38c097804501fe 0x4d4318807f0c6e) (w 0x54105880d00be 0x8a436e801d0c6a 0x1f610b880280df 0x18e407ec58f0472)) (q (w 0x9640a081e705a6 0x1a8c385847f098e 0x16042bf86a105b6 0xec43a287330af6) (w 0x38c097812b004e 0x18dc1fc86170c46 0x17c09a863100fe 0x18d400a820b101a))) (q (q (w 0x4fe11486dd003a 0x240bdc1fd0da9 0x554026816e831f 0x1360f782331006) (w 0x13435787470f29 0x9c21e818f03ce 0x18bc00a812f0256 0x18c403f863707f2)) (q (w 0x7431a805f026a 0x203425e86dd0452 0x79c0bd404d8742 0x11e42d086a3098e) (w 0x18dc1fc8027009a 0x17c09a863100fe 0x7431a80150416 0x4fc315880d0dba)))) (q (q (q (w 0x13600482290c4a 0x5be387829b0e4d 0x1a8435183e90d5a 0x4ac013859d0b42) (w 0x18c403f863707f2 0x12f400e8635026a 0x8a409f862b0742 0x1f20bdc05f101a)) (q (w 0xf40c0407d8b1e 0x18cc23781590d26 0x10f403e8639087e 0x74c11c817b08f2) (w 0x18dc1fc812f009a 0x17c09a863100fe 0x18d400a820b101a 0x1b741148625003a))) (q (q (w 0xe241c18240807b 0x964130856d06f2 0x34c26386af0b6e 0x23c36a862903ce) (w 0x2040578743060e 0x12f41d0803d0a66 0x185c099812b004e 0x1fc31b83f90c5a)) (q (w 0x203402f81350c62 0x1bc305801d0c6a 0x8a4312813f0c56 0xb1c0168000807b) (w 0x7a426d81190586 0x62c2c9809f014a 0x1c2c37d86af0312 0xf4313825d0e1a)))))) (q (q (q (q (q (w 0x40c08285f50bba 0x1894105813f0c56 0x5409586dd004e 0xfe431686170c46) (w 0x4d4318807f0c6e 0x7431a880d00be 0x1c9c35640018452 0x9c38586a10b6e)) (q (w 0x1c9a016c2290c6e 0x6d4274403d8452 0x1ab42dc86e709ce 0x18e4016825b007a) (w 0x7a411c820d00fa 0x4ac01381e703d6 0x18d430b8623025e 0x18c403f8637003a))) (q (q (w 0x17d4406805f026a 0x1b7407f860b0206 0x1452016c229002a 0x18e401e820f1072) (w 0xf61148637004e 0x3f40ea846d0e1d 0x13609a8631025e 0x16dc35083e9007a)) (q (w 0x3fc305802d098e 0x5409586dd004e 0x18c403f863707f2 0x18d4406805f026a) (w 0xb60008229003a 0x177407d88470c15 0x1704367875b075a 0x38c0138229098e)))) (q (q (q (w 0x212c2e0403d87f2 0xeb2037c0270452 0x9c107838d021e 0x404358847e80fb) (w 0x5042c085f505b6 0xe3403e83ad0362 0x188c071802700de 0xfe4114862d0c2e)) (q (w 0x96c169406f807a 0x1a8416d870b08f2 0x7ac3a2857b0b02 0x17742fa82e50d6e) (w 0x1bc30580fb01f2 0xf40f380fd0c72 0x1b74013802d0c56 0x54071812f0256))) (q (q (w 0x18dc1fc86170c46 0x17c09a863100fe 0x8a400e8635101a 0x11e4271810e805b) (w 0x7ac3a2858105b6 0x17742fa82e50d6e 0x1bc30580fb01f2 0x185c31180e3004e)) (q (w 0x1be1fc82290c5a 0x16e4373883909d1 0x1f601382290d5a 0x8e4305820d0e4e) (w 0x18e4037862b01fe 0x4bc36e81e701fa 0x18c403f8637002a 0x7431a805f026a))))) (q (q (q (q (w 0x1f2040c229101a 0x13431c820f02de 0x1a8407f83e90c16 0x131c01e85b70c56) (w 0x189c25e83a50102 0x18c41fc8001005a 0x4d400a86350c6e 0x9c114805f0256)) (q (w 0x1b7403f801d101a 0x5639280768003 0x42200ec13100e1 0x4380402d8a72) (w 0x1360a280708003 0x177202fc1ab03b5 0x8a417286dd0332 0x134a03bc7010002))) (q (q (w 0xc3c198407d8392 0x2063df862880ff 0x9541f585930ad6 0x76c095817705b2) (w 0x7bc16e80270356 0x11d40ca81911006 0x177417186250746 0x1c0400086dd0332)) (q (w 0x12f431380770c56 0x18c425b863707f2 0x27e114880d0976 0x29603480670a65) (w 0x182c10b839909f1 0xf4c069849b0e4e 0xa4c314830f00fe 0x29416c82d704aa)))) (q (q (q (w 0x64440182dd004e 0x18941d18475032a 0x1b740cc85dd05c6 0x1dc31587010002) (w 0x18dc25d863109fe 0x203425e8627096e 0x1e7c39340d38452 0x11ec356843d0936)) (q (w 0x15a42b182db0b6e 0x6444018187004e 0x438086dd032a 0x12dc31b83f909fe) (w 0x8a440684bb0c62 0x43e3de862881fb 0x34c04f809b01fa 0x203401384bd0c4e))) (q (q (w 0x294137409f8452 0x8ec0d581030166 0x4d412281dd03c6 0x64440181ef0c5e) (w 0x1cc2069c3a3032a 0x73207ec47500d2 0x20cc0d5808509da 0xf04059823501fe)) (q (w 0x9dc1408049078e 0x6540c8880303de 0x203411480010e02 0x1ca40ee40498dba) (w 0x12416c817700ce 0x64440181ef01fa 0xe8c23a850b032a 0x438086dd01a6)))))))) (q (q (q (q (q (q (w 0x1632024c229101a 0x1fc319870f0412 0xb5c15182550526 0x5dc099853305b2) (w 0x1240f184850256 0xcbc31480d30c62 0x7bc31782dd004e 0x20340ca81911006)) (q (w 0xe8c23a809f0a16 0x6642ee82e30c4a 0x18ac38080010dba 0xb2203fc22900ee) (w 0x4cc29982d7053e 0x18bc0f1848502ee 0x6540c8880303de 0x137a069c3a308ea))) (q (q (w 0xcec12983c10726 0xb5c151829f04ca 0x3f4052853305b2 0x1fc31380d3015e) (w 0x11d41d1809f0a16 0x6642ee82e30c4a 0x1dc36e862f0c56 0x4406822905ba)) (q (w 0x1f7438640778e02 0x14cc20b83290086 0x2bc132826b0676 0x11dc0c3880d0452) (w 0x436e819500ee 0x10e12a870108ea 0x1fe31883f90c6d 0xb6c25d84b708fe)))) (q (q (q (w 0x189c19a85690092 0xb6416b82550086 0x61c40680270452 0x26c23a80770002) (w 0x43a024c70101fa 0xfe423f859d0ac6 0x12ec25b86310c6e 0x2bc0d5862703ba)) (q (w 0x9c0248177014a 0x200c0f78077030e 0x438081950322 0x26c36e880d0452) (w 0x18c428b86368093 0x17d425d84b70d6e 0x2940d580a903ba 0x1dc0c3802702ee))) (q (q (w 0x200c0f781990bba 0x438081950322 0x27e36e880d0452 0x17d4022809701bd) (w 0x3d407b837b0c16 0x189c3b186e501c6 0xb5c12a814f0086 0x124315809f05b2)) (q (w 0x1dc013809b01fa 0x64440181990bba 0x8a400086dd032a 0x1f8a021c70108ea) (w 0xa2c38640498976 0x78c0ef812b0382 0x12403b8477030e 0x6540c8880303de))))) (q (q (q (q (w 0x1c0436e82290002 0x2043134097901a 0x11fc2ce84bd0ac6 0x25c25b863707f2) (w 0x61c01382d904aa 0x124318847500ee 0x64440181ef0086 0x1c0436e8001032a)) (q (w 0x292040c229101a 0x10c040817700be 0x6540c8880303de 0x203411480010e02) (w 0x1bc31c40438dba 0xa8c14f803d0fd6 0xa2c29982030c6e 0x7040d582550476))) (q (q (w 0x18c40bb8133037a 0x1240f181df012e 0x64440181ef08ee 0x20340008701032a) (w 0x18ac28385030dba 0xf611480430746 0xccc1d5837d0485 0x16742d385630d9e)) (q (w 0x18e40dc863680bf 0x11fc3a083f707f2 0x80c151863300be 0x9c12a826304b6) (w 0x185c03b8187101a 0x6540c888030c5a 0x18a400087010dba 0x27c04d83a50c4e)))) (q (q (q (w 0x10c1d1862b007a 0x18e202fc02b0452 0x1c341bf83f70372 0x61c01386e50df6) (w 0x644401807708ee 0x4ac00086dd032a 0x1c0440681350c62 0x53435b406f8452)) (q (w 0x17c29980a90bea 0x4cc09a863100de 0x6642ee880d004e 0x18ac00087010dba) (w 0xe9431386290746 0xf404d82290086 0x158c2bd875a80bf 0x6f411d87bd01c6))) (q (q (w 0xf404d805f03ba 0xe9431586290c4e 0x9c02185070746 0x200c0f781990bba) (w 0x438081950322 0xf636e880d0452 0x38c30580450475 0x9c1d583b10702)) (q (w 0x6540c8880303de 0x203411480010e02 0x1c4c31840438dba 0x1efc022c25504ba) (w 0x158c16d847f07ee 0x8a4021857b0b02 0x40c3880d004e 0x8ea02fc0770e02)))))) (q (q (q (q (q (w 0x17c314406f8f0a 0xa8421b405f8452 0x774319817302f2 0x7043d4843f0a8e) (w 0x6e426983290c72 0x1c4c31883f90c6e 0xb6c21e847f07ee 0x1adc07b858108fa)) (q (w 0x2bc05685330bea 0x1dc0c380270162 0x7bc0cc85dd0c5e 0x1c040ca81911006) (w 0x12f436e82290002 0x134c31b4081901a 0x18a2052c3f707f2 0x11fc2d386cf0086))) (q (q (w 0x18c40e080a50087 0x1dc0c380490daa 0x6540c8880303de 0x1b7411480010e02) (w 0x4a2069c80d097a 0x11cc09a83f10ea2 0xca431b83f90c62 0xb6c02a847f07ee)) (q (w 0x1adc07b85811042 0x14cc2fa82550676 0x2c405780ad0102 0x17c31384bd01a6) (w 0x177403b8187004e 0x8a400087010332 0x1c7a02fc6dd101a 0x156c31c86e7041e)))) (q (q (q (w 0xf0416384dd06f6 0xe8419d80550a16 0x2cc30587510c6e 0x3fc299812909a6) (w 0x840e081ab0206 0x1c4c0ee823b04aa 0x4d412283f10092 0x200c0f7862f08e6)) (q (w 0x438081950322 0x34e36e880d0452 0xa9418585c70c51 0x200c0d786170c46) (w 0x1c0436e81950322 0x83c2bc82290002 0xd8407f86270c16 0x6e4194823b0c72))) (q (q (w 0x29431b849b0392 0x18c41fc83fd07f6 0x7bc03b818701a6 0x1c040ca81911006) (w 0x17c315880d0002 0x1b74114803d0c4a 0x12dc03f40a587ee 0x203411480a50976)) (q (w 0x1ab402286ea80ff 0x18c431b84150c4e 0x9c25d84b7097a 0x1b740ca8477101a) (w 0x8a401e86250e02 0x1a8c2ce86a10ac6 0x61c03f847f0b42 0x25a052c0770002))))) (q (w 0x9c02280978ee2 0xf43128701101a 0x11fc2ce85630452 0x1dc000818700fe) (w 0x45814a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1441851),(2,6973698022810101866631),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,203543699298603833271004418297796624095009789439967238),(14,9076838516946374131881),(17,693282995252667918627511648273),(18,4706014259679983407852216439144582),(19,729147),(22,14462490573459618586630),(23,276898478962446616517567581005264839135759746841460761),(29,1071953480082833547),(30,114363101749307),(31,9224444022773874122891),(32,299612925157454736733382311968),(33,34155991763773754052050974),(34,1044949470343258171),(35,941344690761965702),(36,1040432681274695830),(38,9076626847213930553513),(39,9298276032309361516649),(40,1067447679351627914),(43,12322816898391328563207),(44,616566682824886558957763993775),(46,12322888959833724805134),(47,62128917176379),(49,9224435015571264102539),(54,1013431972687224913),(55,106392593416077710786756688),(56,1107986675685294246),(59,7583965243),(62,9187586561771723751605),(63,114356793450555),(64,7932991747442038546491),(65,98967590600762),(67,1130504673822146726),(75,103372233884090201780305979),(76,12081062034),(79,7637632168682152796219),(82,135803645599803),(83,3615971714397513334806),(97,4726370957172189611122971573862534),(101,75264635363083714307678375),(108,255044967790932805512935505942),(126,8191291231260732743815),(132,10846928735012546469894),(134,135251675496583),(135,1540279456911048726),(136,91819019944070),(137,71939498793112749145948328),(138,98416089710726),(139,124804368777350),(140,14905419600110310195234),(141,16577749175),(142,99515601338502),(148,1917155),(150,14610325769466728251436),(155,8486313020257289437351),(163,136355079839911),(165,5111783788617578445619955035177160),(166,1589820702147141654),(168,279805582297415733729370046486),(169,2028384577127457100133599765872650),(173,128654404575370),(175,8781704117616959930506),(180,1067475718978773158),(183,614092616614597479034384048158),(198,16443400338),(201,9150670557827942441133),(209,1085473625417785504),(211,1080992019110232231),(212,42041784854065204142422912359483187372),(214,136355885252788),(220,1139547610493149365),(232,4990042282019735149659721414852808),(240,869295345208991904),(242,34155733468823776454246414),(246,2028399433919380983149711151349784),(255,869298094323531929),(256,106115020071065),(257,936862535504150670),(258,1026919683100868776),(259,4427650958442784800792),(264,14020088509750529400861),(278,47),(289,2028466291749516060052333485178886),(290,69823878667341090608521391),(291,14499591248083033849922),(308,1121530462130938039),(310,74357719529374510963351687),(312,9335169526511208620205),(313,977398780709625990),(316,1108007568553943241),(318,1108004270019043529),(319,136903627759817),(321,609136927743901839185151672526),(322,75264635363083714307678358),(325,75264709168105197135134887),(333,1139545961427353775),(338,2535581007851665260734022372622370),(339,71939720343210412343918790),(342,129661279064764051601571852),(343,4868367632043137972941084997845134),(346,614092617278964055144869986470),(347,1117015867252736089),(348,1107989424531497126),(350,2535600816102142132265419658395682),(356,609135416402128350015655600278),(359,1121502422369730726),(362,9187586540330844307622),(365,3481969),(371,9187505493132019638479),(372,1085492868750647503),(378,596759037696517176897878425646),(381,1071953480082710663),(382,1116976276444995642),(383,1080981022584717456),(384,1080987069898670224),(385,41211078221260508556003622977206067368),(386,1080987070167130256),(388,1139516820879220912),(394,247615513981987629636415406086),(397,9298086833846011830353),(398,74962292998031483535220909),(403,5111783788617578445619952887431335),(404,1121523865061171383),(405,8781717660852106420390),(414,73752592532275843088703636),(426,614091105974070521880817033383),(433,1040432130981437511),(435,1860114746390143014),(437,1544933619587448221433771068863425678618645020299555471504),(439,1121521666105114777),(441,589328374592835523715018383532),(453,1121523865061097655),(455,75264635309063060177035447),(458,14499591230488700059682),(459,1139536065151606984),(473,13614179061590926155790),(481,9076901567341157327014),(484,557140422082090715004756181126),(503,27808651518889292021841934),(505,9076870067984033980582),(512,40878588648430827526583838492031516822),(513,72844901899249360240484494),(514,132507124932784),(522,1117024664621465768),(523,1080992019110232232),(524,1117020816129196200),(525,1117024664621220008),(548,4990069519420350336630376365400207),(549,2515288693821595292415957181939756),(553,76473708734157126761087176),(558,1080994218401956012),(559,1135037413930401964),(560,1135039063399170220),(574,34156139337730741036646417),(576,1117024664621293736),(578,621514815614246400364538675347),(579,70428415436174596618125454),(587,869295345141883040),(599,9224489064268377325748),(601,16443138194),(612,1040432130981970062),(614,1670904189016703036),(631,1670892643272114214),(646,2028448957264014187361744988487686),(647,14647165183078376472610),(648,12765709898993713274909),(649,37783396411922746716946464),(654,1715928639545819174),(655,3547409),(656,3318037),(657,3547417),(658,3547421),(662,3547423),(665,80273610948638),(666,1080944184179867760),(669,10883876259756947619846),(672,309519165923766794971609792538),(675,1884387),(676,869289846577012881),(677,1085492869623087313),(678,104576695564619044209549341),(679,9076626847213594812551),(680,1026944424327389391),(682,36574286196931022469922898),(683,135255299653752),(684,136355885293748),(687,3481935),(689,3383639),(691,3449175),(694,3383643),(695,3416411),(705,3023201),(708,16617195862012035674647215093927985158),(711,1139516820946280621),(712,3481959),(714,3383659),(715,13873054991866326212696),(716,3481963),(717,74357535088955921857675465),(719,3039567),(721,138553498763357),(722,1071960626908471438),(725,1135011022362738844),(727,3449203),(730,12322888955985366491143),(733,309521584107542001946609549368),(742,1013416031648415897),(747,3383667),(751,36573400654127492019470361),(763,684627416971264024),(768,1116976276981891161),(776,138548934877277),(778,1134986279055695888),(780,37783396384898396348194841),(797,12654610566797003505678),(799,80273610948666),(800,8412526040113757700186),(802,1425454),(807,1630362445917511754),(825,1080977166776803345),(841,8781713157805858963626),(848,3383655),(849,3449209),(850,3088753),(851,1697910392007360544),(852,299615645461932312132019552281),(853,36574286124865180886564896),(854,13872496542763753201752),(857,9335178535360066453677),(858,869292046606532638),(860,9261202387537900388491),(866,851266649557827642),(867,37782916796574629366071325),(869,1126030764230295767),(871,3514721),(872,36573585126074031523758106),(873,3121499),(874,968375087236792470),(875,139105000005852),(877,3088727),(878,1572923),(879,8781442908839042203787),(880,869298093920985248),(881,1139516820342284448),(883,3416445),(886,7932924192900087103622),(887,1085473625686343855),(888,1126035162746593487),(889,3383631),(890,240188175867049786649616834577),(892,1292577078822649870),(893,31435871735624143372337174),(896,174),(898,9076843046385531412655),(900,9076798001593969721415),(902,614090803520588094463159877662),(905,1044962120432017583),(906,8781519474430888452238),(907,136905708314808),(908,1085498366644265136),(909,9224444022771391242315),(911,1711436585998450748),(912,3039601),(914,16616688715103144019930474951534026758),(915,138555109056542),(916,98416425255046),(917,4464634540575668240434),(918,1135033558055690342),(919,977373487780929670),(921,34156139369260888915304480),(925,2454451367624149555046293497446417),(926,569517102945257209550647640198),(928,13577366650333239574576),(930,36574286156395326617550880),(931,1026944424662982860),(933,1107986123713830951),(935,13872496542762007986201),(936,1058442130840731787),(937,1085491219147604166),(938,106115020226720),(939,14564352146),(941,12987016787981636993041),(942,12987052816778924392473),(944,9076626847213997441171),(946,104576031414278396255133725),(948,5756068777307792465944),(949,1035925232752582790),(951,34156139369264188121284678),(954,609136020754362200886062203080),(955,1121520017039089872),(956,74357424237336549335089320),(959,13208413754460270772294),(960,29319845722928921511723030),(963,9187586540330844209302),(965,1711502556964683868),(966,1589832797848731696),(969,1612380482799722594),(971,1107986675685277831),(973,37783211944479808718897181),(977,1121502422705299632),(980,1121521666105204940),(983,1139545961427427550),(985,12987016787981905403921),(986,34156139337732942207516704),(987,9076798001593164415059),(988,1121502422705299616),(989,34155991763778151360233489),(990,1540281106246066198),(992,1107986675685179443),(994,9335174032858675609781),(995,12765709898994048819229),(996,37783396411920545814413341),(997,76171514222283411609288884),(998,4612231004565740683320),(1000,1860030631871299598),(1001,9335178535359059763379),(1003,869295895300276381),(1007,9076852053584786088102),(1008,702614870398582801),(1010,8781438389294415822982),(1011,71939277558301698640953483),(1015,1049465171377447046),(1018,1035947225669755014),(1019,9224444022773874532522),(1020,13577312602188029493265),(1022,8412584591307564245127),(1023,68915892971992665942253714),(1024,4746561747726995048331190035857546),(1025,98967590600734),(1028,4847929202095150628793752051916814),(1029,1490975),(1030,182),(1031,1515673),(1033,1085464278964977830),(1034,76171219038350535755694252),(1035,36574286124867380446691360),(1039,702645111263543329),(1042,36574175471427282584936465),(1044,1008892084679827514),(1045,1860030631871332366),(1048,76473782561672416254722220),(1049,138553297805468),(1051,36574175493945280184918033),(1053,67404403669590202182320266),(1056,12987016787981905813536),(1057,13577348635934797389872),(1063,12765628834750780792858),(1064,75867732961627445029888166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1337628,get4 s1337628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1337628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a4380816f07cd 0xe1422382ac81a7 0xe5412383150096 0x69429c860b0932) (w 0x18a40ee810901fe 0x85c095813d0476 0x5bc24f872707d2 0x189c1d080d304b2)) (q (w 0x105435684c7008a 0x89401382270c6e 0x18b430b862308ee 0x64440181ef035e) (w 0x17c315880d032a 0x1a8c2eb86a10b4e 0x16d41f180a50b42 0x1fc23f859d0de6))) (q (q (w 0x1b740cc85dd030e 0xf431287010002 0x166a022c0770452 0xca413484170956) (w 0x25a025c3a106c2 0x114025862704ba 0x11dc406802707c6 0x1b740ca81911006)) (q (w 0x189402f862b0e02 0x16742b18229007a 0x40c3807f08fe 0x189a022c0a500ee) (w 0x26c1348361021e 0x142c1da84f88097 0x1304094872709ba 0x7040258637056a)))) (q (q (q (w 0x91402481dd0476 0x1143188473026a 0x16842b186a3014a 0x18ac03f847f0b3a) (w 0x9c01e862500be 0x18bc03b8477030e 0x6540c8880303de 0x203411480010e02)) (q (w 0x167c163403d8dba 0x1c9c3128055092a 0xcf4229826b0ea2 0xef405987290252) (w 0x7040d581bf0206 0xf2c12a8021034a 0x1c4c1f981dd0476 0x4d41228049056a))) (q (q (w 0x7bc317807708e6 0x203411481911006 0x65401e84770902 0x11636e80010e02) (w 0xee40d484dd09f1 0x85c11d83bf077a 0x130424d87270097 0xfe423f85a10d46)) (q (w 0x61c01380450c62 0x64440181ef00ee 0x20340008701032a 0x8a431b803d0dba) (w 0xfa424884c0808b 0x158c35086a30666 0x11fc313859d0b42 0x18c412a83f90102))))) (q (q (q (q (w 0x9c09581350e1a 0x1c040008187101a 0x8a431b807708ee 0x9c037405f8136) (w 0x64440181ef00ee 0x8a4315880d032a 0x1be38080010dba 0x4a401087510a65)) (q (w 0xfe431882b50e26 0x1bc2c082db08fe 0x17c0ee81bd0356 0x7bc03b8187013e) (w 0x18dc40681911006 0x11d431581950902 0x1b740cc80450602 0x1c0401e84770002))) (q (q (w 0xfe4021405f8452 0x61c02f80490c62 0x64440181ef00ee 0x18ac31b880d032a) (w 0x436e80450452 0xcec04040438e02 0xa1c062862b06e2 0x121c2558329077e)) (q (w 0x5dc09a81730196 0x16411d81df03ba 0x7bc23b8043007a 0x1c040ca81911006) (w 0x1b7440682290002 0x11fc2c1806e808b 0x134c13483f7077e 0x16411d80450382)))) (q (q (q (w 0x1dc23b81870086 0x6540c8880303de 0x203411480010e02 0x1d6a021c03d0dba) (w 0x12c11d862b01c6 0x1ab424d8727042e 0x169c2d086cf0d46 0x18c431b83f908fe)) (q (w 0xf402184bb096e 0x6542ee880303de 0x8a436e81990322 0x40c3880d004e) (w 0x1182013c0770e02 0x1f9201ec4350fee 0x6543fe800b001a 0x10fc23e40438322))) (q (q (w 0x9c35a86dc808b 0x611480010e02 0x131a013c43d0d8d 0xc841a140598d4e) (w 0x1be000861e80bf 0x864400812f0105 0x1de0008233042a 0xfdc16e837b0081)) (q (w 0x58c244848b01ba 0xdcc0e988130656 0x1e8c377866d03ce 0x11a40cd840500ee) (w 0x21404580890012 0x2bc32e834f01c6 0x10600080a90bf6 0xdcc0e981571025)))))) (q (q (q (q (q (w 0x1de234819b080a 0xc3c3c0837f0d89 0x10403b86ef0cbe 0x19741a780e3045e) (w 0x2a404d80af0bf6 0x1b1c33740418002 0x1fe000843d089a 0x196c09a80d90ccd)) (q (w 0xb7403c82f10306 0x20607184690002 0xbd436382170cdd 0x4bc0e986ef041a) (w 0x122c21e81710002 0x1bba04bc4690336 0xcac03b807f041a 0x41c040848b012e))) (q (q (w 0x19841a780410c1e 0x197407184690336 0x2a404d80af0bf6 0x11341b540418002) (w 0x204c195815700ee 0x11a40cd848b091a 0x109c159845e80ef 0x196c1d187530a16)) (q (w 0x5b417a825d042e 0x199c3f786ef0df6 0x4bc09a81d303b2 0x122c1fb80770256) (w 0xbec04d8171091a 0x432e819b08d2 0x20c0e486ee8103 0xcb4201871506e6)))) (q (q (q (w 0xef41df854b00d6 0x66c202800105de 0xbd204bc10508d2 0xbf437784d50392) (w 0x4bc0e981d90696 0x41404b80770102 0x2a432e804101fe 0xbec0b88001015e)) (q (w 0x234004819b08d2 0xa5c37c4041810a 0x104406407781c2 0xdcc0fc831c8083) (w 0x101411f823d1016 0x18fa040c4690336 0x4046c1d30076 0x25e0cd846905f6))) (q (q (w 0x19742bd825d0fa1 0x41c1c680ad075e 0x430780e30cc2 0xe3c1908282813f) (w 0xbcc1df854b0166 0x199c04f81030792 0x19c09a81d70cb6 0x204c24482dd00f2)) (q (w 0x18fc02a866f096e 0x5840b6821905ea 0x47c201858f063a 0x10140b880010246) (w 0x1bbc0cd846905f6 0x1bc0408041012e 0x144436984e8813f 0xc1c32f849d070e))))) (q (q (q (q (w 0x9d41c783410cda 0xbe417982ef077e 0xc5c1a040a58002 0x51c20c824b0e32) (w 0x34c1b0826881a7 0xf2405980a5091a 0x4d410684050206 0x183c0e481d703b2)) (q (w 0x20c10b866f042a 0xbec31f803b025e 0x1bbc04f819b08d2 0x1bc0408041012e) (w 0xa4401440a58002 0x94c1ae826881a7 0x1ec14482f70832 0x56401a881501a6))) (q (q (w 0x2cc08380610302 0x4d409782fb080a 0xd60cd84690076 0x19b41aa834d004d) (w 0x2b4062865d09aa 0x19bc0528661006a 0x72410a82170c1e 0xec09781d90106)) (q (w 0x38c20280010c7e 0x8340cd846905f6 0x20402080970dde 0x9e406809f00de) (w 0xd617882ef020d 0x196a020c06500f5 0xfdc12e848d006a 0xbf405184c1066a)))) (q (q (q (w 0x1ee000866d0bf6 0x40c330834d0d8d 0x173c2b186a300f6 0x127421e84e70b92) (w 0x19bc33683550cba 0x85c25b84bd0c1e 0x10140418401042a 0x20407184690336)) (q (w 0x199c097802700de 0x834000880d026a 0x974174865a80f7 0x9a41b483650cba) (w 0x1b9c1f584e90936 0xebc2bd857d0d42 0x8bc05a8207071a 0x4ac234819b080a))) (q (q (w 0x12fc00081350cce 0x24259409785ba 0xd41df806b09aa 0x77c1fb8097020e) (w 0x12dc244860f00f2 0x5b410c82f50cde 0x48c201858f063a 0x4377820d00f6)) (q (w 0x8ac234819b02e2 0x9c037808101c6 0x1ee4068133025e 0x12341d18147054d) (w 0x11a40328035020e 0x15cc2cc864e812f 0x196c32f82970a9a 0x203c333860f012e))))))) (q (q (q (q (q (q (w 0x25e00086690cde 0x123204fc49d0cdd 0x131416e85b706ce 0x19841ab809f0d56) (w 0x1164334809701fe 0x64c336843d08a2 0x7e42fd840304e2 0x1ec0f3880f06e6)) (q (w 0x409581350cce 0x38c234819b080a 0x1ee406806f0102 0xc0c22481650325) (w 0x66c202837303ea 0x3e4012409788d2 0xb4410f848305da 0x960b0842b089a))) (q (q (w 0x9424582cb0865 0x6ac0ad80830e7a 0x21440b0811b097a 0x1240f181db1076) (w 0x19431f80970dde 0x60c409800100d2 0x960cd84690076 0x183c330807f0915)) (q (w 0x3ec082807905fa 0x56c035865d0202 0x8340b08005097a 0x38c00086ef03c6) (w 0x11a401d81831026 0x203403d80250336 0x160378081004e 0x122c03c810d00d5)))) (q (q (q (w 0xdcc0fa830302ca 0x2042028025000a 0x204c406802700de 0x11a403d803b0306) (w 0x12dc3c340058336 0x9c406807b000a 0x963e58328800b 0x1b42002c0050e01)) (q (w 0x2b436a402781a2 0xd5c1c6881680d3 0xf3428e84e680f3 0x1864325407b887e) (w 0x13a4036847e80ff 0x16e42df86e705b6 0x3408b406d8d5a 0x2061ed80070016))) (q (q (w 0x1a6a04bc00d0221 0x1c8423d409f893a 0x2961e683f9092a 0x130a069c1950471) (w 0x11d437840d987f2 0x3d623986ca81bf 0x2ca07bc5830e81 0xd4c3de410f8676)) (q (w 0x6c00c81e28237 0xa2414384d88037 0x4f613382028263 0x4fe1b0836d0165) (w 0x10ea0a0c1330309 0xfe403d414788de 0xe54016407b893a 0x53e05786d4805b))))) (q (q (q (q (w 0x12ec0b1c13503b9 0x5ee2b1811a82df 0x131c25080b70029 0x168428f86a30982) (w 0x125200ac47f0b52 0x342fb40b7899a 0x181400386050016 0x7ec09781e2830b)) (q (w 0x6ac0ee418f8a0e 0x6c6000863e8353 0x14a20dac0010105 0x101408941b78b5e) (w 0x7660f781b483ab 0x19820f4c0010cd9 0x28c32e41fb8002 0x3a0fec5fb0c3e))) (q (q (w 0x85c11d400f8016 0x58e28381628413 0x1342105c22300dd 0x8f2107c3e107ba) (w 0x196a110c1050332 0x67411e42238002 0x5a609a8168833b 0xeba112c2ab0895)) (q (w 0xd8c163422786fe 0x91e1b684d48483 0x89a096c50f0259 0x6ec377422785ca) (w 0x5c39741bb837a 0x70c0e380c9018e 0xec17d8728802f 0x31e09a804903ba)))) (q (q (q (w 0x32614581c1064d 0x204a129c1c309ed 0x714129425986aa 0x94e01d883a838b) (w 0x12a420b828d09a9 0x1c20dcc4b70372 0x70c0ee425f825e 0x5c0ed4261837a)) (q (w 0x37200bc1bd0242 0x4cc129405180a2 0x996283854e83b7 0x19cc2f282df0bd9) (w 0xb941a6869884cf 0x19c2135c3af075a 0xeb41d8837f05c2 0xc94146837084df))) (q (q (w 0x60a138c4d509a6 0x1e5a0c1c197025e 0x4440ee41978a0e 0x9ee003800b04ef) (w 0x93c128839d0dad 0x1e34420424f8a06 0xdfc340425185be 0xdfc2f342818d36)) (q (w 0x3400742838be2 0x81413d400f800e 0x45413b427b8a0e 0x1c0068534822b) (w 0x5b421a42778016 0xa7e1c08764850f 0x199c33580d90cd9 0x3a407785da81b3)))))) (q (q (q (q (q (w 0x48c10b88308543 0x19bc1148638854f 0x7fe10b81fe8557 0x177213dc00d04f5) (w 0x19aa150c2a10fc2 0x39c30942ad8ff2 0x65c05481108563 0x44628381df03ba)) (q (w 0x13e2012c1490049 0x34320414984e2 0x3b407485f2832f 0x17d4079860a81d3) (w 0x1a4413b40e981d2 0x17f41ab867481db 0x65e33f819681e7 0x1762138c3570cd9))) (q (q (w 0x3cc17085ef06ae 0x1f12079c3ad075e 0x17ac007427783e6 0x19741d2865a801f) (w 0x18241ab869c8567 0x9c613885fa8587 0xc6a165c0a30235 0xb361d883ad06fe)) (q (w 0xb34079837f0585 0x7d409080248587 0x68e0fa81a2804b 0x196a102c5570409) (w 0x180413742298452 0x3cc16182830d0a 0x9be07d854881e7 0x45e05780b1022d)))) (q (q (q (w 0x7609084bb0039 0x20aa161c2550f6d 0x25a166c57b05c2 0x1aca04bc00b000e) (w 0x20942f142d18436 0xb4e33686670cd6 0x86c22a84af05a1 0x20a432f42d189ba)) (q (w 0x156402f81ac85bf 0x8419d827280bf 0x9ce0548760835b 0x12dc38b832700e1) (w 0x1de409b807085d3 0xbae1518114826f 0x1e2169c2d30bf5 0x19bc336860f093a))) (q (q (w 0x440f80010bf6 0x88e1d1822280f3 0x76a16ac4b705a9 0x48c16841db8a12) (w 0x31e23980c685a3 0x54a129c50904a5 0xf64096410b8216 0x5e0e18016825b)) (q (w 0x12a0a9c3d90449 0x4404404b8246 0x32638b80c8844b 0x31a017c001005d) (w 0x43438040c78976 0x9625b8024821b 0xbb6335847d0bc5 0xba177c3f90f75))))) (q (q (q (q (w 0x15ec2b1856d0bae 0x17ec32f82df0eba 0x1964333863d0cda 0xadc00086690cba) (w 0x6840f0402f8752 0x7860f782088343 0x17ec0bdc17b0cbd 0x82638f80010b92)) (q (w 0x1f34178c2fd0cb9 0xb6c42142f38002 0x197c1c3860e85eb 0xbce179800105ef) (w 0x6d2075c0eb0bb5 0x1da42fa42f983ea 0xbec07280ea85f7 0xc0e171805c81d7))) (q (q (w 0x1c005800d0361 0x360ca8644800f 0xf3409587c1016d 0x1ee03d849d087e) (w 0x1ab205bc0ff043d 0x5fa18ac8430d4a 0x18ea01dc03b02b6 0x8b4006415b81a2)) (q (w 0x197c1bf8208801b 0x1974362866103fa 0x7a4117820d0002 0x47c090821f01f2) (w 0x48405b81f50472 0x7d40068239023e 0x40178660801b 0x9ac17280f6805f)))) (q (q (q (w 0x1a7434c86970bde 0x197205bc68d0cf6 0x1984307865f004e 0x168c05b800100de) (w 0x9e07181870332 0x1a1c21f849d0629 0x2de347868b0d12 0x19a4337843f0cd5)) (q (w 0x61c05b800105da 0x1142f740b7856e 0x1a3434e86990d2e 0x9c07c82b7016e) (w 0x9e07181870332 0x7dc07181cf005d 0x27c39d872c808b 0x13a05bc8170c2a))) (q (q (w 0x1aac35184c7093a 0xa043ad82e50afe 0x1552027c0b70506 0x19f424e830f079a) (w 0x19e434586890d0e 0x1e0205bc04f0d1e 0x1a0c18780a306fe 0x19ec34e86370c0e)) (q (w 0x11407d80b70d1a 0x8e40f381f7056e 0x9e38080e3004e 0x12ec09a84730569) (w 0x340948027008b 0xbbc33040278e02 0x433586670bc6 0x19741a68660816f)))))))) (q (q (q (q (q (q (q (w 0x47e00080b701ef 0x7a40718239030e 0x1e2104c2390332 0x4330804f01f6) (w 0xadc0fb81e701c6 0x7a4380820903ee 0x197c1a680a6809f 0x7a4000865d0cc2)) (q (w 0x1240ee809b034a 0xf2c217817f046e 0x12ec09a850b056a 0x1c04013846f009e) (w 0x1ef432f4027801a 0x127435685b70ac6 0x19ac33381fd06a6 0x19b42fd865d0cde))) (q (q (w 0x9c081804f8002 0x194c03f860c8413 0x19242fc86510c36 0x2ca03fc129008a) (w 0x1240ee801b0116 0x10bc264817f046e 0x19142858135008a 0x82425d807f08d6)) (q (w 0x8b401380ff0206 0xd343e4400d801a 0x197433786610c1e 0x9e071820d0002) (w 0x7a401380f9009d 0x142c1308086804f 0x9c25d813508e6 0x9e00682330e02)))) (q (q (q (w 0x191203fc3590549 0x9c081804f018e 0x8b40068233046a 0x1e4330400d800a) (w 0x6540ec40278002 0x7bc11d404f8322 0x1141ed8081048a 0x18aa03cc191032a)) (q (w 0x47c15085e90562 0x61c0cc807903d2 0x79c0fb80268103 0x6d2013c081047e) (w 0x13c11d8081842a 0x21e0c88195004e 0x8f411f821905f1 0x1c0401380870eaa))) (q (q (w 0xfe40364027801a 0x19ac33382fd093a 0x9c000865d0cde 0x13c11d820d030e) (w 0x34116864500f2 0xe44286404f83d2 0xc2c189826304b6 0x1b9c19983350e3e)) (q (w 0x1ab42db85b90ac6 0x183c31f849d0056 0x19ac33186590c7a 0x1b6000865d0cde) (w 0x11e1e380470199 0x1b4043c0010ccd 0x2a405580470696 0x87c0e380170136))))) (q (q (q (q (w 0x8340c88199032a 0x9c04081f70476 0x191403c8191032a 0x13c0fb823b045a) (w 0x41034017801a 0x73c02780b5002e 0x5e01383a9045e 0x83400082f30cdd)) (q (w 0x1d5417c821903d2 0x8fc0fb81e7047a 0x75200bc00d002e 0x19140cd84690eaa) (w 0x58412c40278346 0x67c11e864502da 0x3400b8027024a 0x11bc285400d845a))) (q (q (w 0x19843ad85e2802f 0x13e10c86e0808f 0x16633680590cc1 0x1a84036c79303b9) (w 0x11ec052859d034a 0xfe424e83cd087e 0x130c05d84c08103 0x168428f86a300ea)) (q (w 0x1d617187f90b52 0x1c92052c2f50ba1 0x38403985b5019e 0x1284296851f0de6) (w 0x11fc03a85a90b3a 0x1da039c05b05c6 0x51409b407581a2 0x6540da407780e2)))) (q (q (q (w 0x19a404086668153 0x61c000866f0cd6 0x2060f4800d097a 0x19ac334807b0ccd) (w 0x1c241f5407b8002 0x26409581d7011e 0x23e25e81bd00e2 0x7a410684bd00f5)) (q (w 0x20400682390556 0x4ec018810a80f7 0xfa420e841f1086 0x6cc350859505b6) (w 0x36439585b70b7e 0x10fc1e685bb02ba 0x199c041849d07f2 0x19bc33586630cd2))) (q (q (w 0x79c38081710002 0x7a403d81f503de 0xb943c682268063 0x1ee0c381990bc6) (w 0x9c4350808f00d1 0x83438f879b0b92 0x191432f807b0472 0x1274006822d071a)) (q (w 0x5d416b407b87f2 0xbaa040c46f0d26 0x1d1c164826d015e 0xb7432d8081053a) (w 0x199425e847f0ff2 0x1fa040c18708de 0x364356830d03d6 0x16842b686a30a22)))))) (q (q (q (q (q (w 0x196421e80810b3a 0x199c1fc849d0c7a 0x139203fc65f0cd6 0x20c0d7807f014a) (w 0x19ac0c38191032a 0x1ab203fc49d0cce 0x1a8c06b80d90172 0x1c7c2ea85cf0a4a)) (q (w 0x34403f8239041a 0x178c380865f05ee 0x40c08285fb0c3e 0x34071807b0cc2) (w 0x19ac24e860f0062 0xbdc03f40818cce 0x3942f1807b0cc2 0x1a43bc85fb0332))) (q (q (w 0x59c0a2821f037a 0x8ec11f861f0572 0x19ac333860f0102 0x4018800d097a) (w 0xb0c288407b8556 0x4ac0e9865f07d6 0x1c04237815702fe 0x187c2db856d0d42)) (q (w 0x20c24e83f901b2 0x3425e86670c1e 0x7d40f781e70062 0xc6000807b046e) (w 0xc403fc0010cd5 0x83417b871e8063 0x1b9c3808191047a 0x20c24e80d90b72)))) (q (q (q (w 0x7d40f7800103ce 0xc6155803100f6 0xfe41ab82e50e89 0x17ec33085e3093a) (w 0x48412f407b8cce 0x8640c882388103 0x3e4000807a811f 0x1ee07180ff01f6)) (q (w 0x86410a80a900ed 0xc403d823b047e 0x20a03bc00d097a 0x1c0204cc2d304de) (w 0x1ec0008083009e 0x1dc0fa81ef0062 0xc60f482ab00fe 0x38200ec1f50039))) (q (q (w 0x12740688495036e 0x1bc337860f0cbe 0x77404d81a50002 0x5fc02a82370092) (w 0xf2c094842f0992 0x4d407a8473008a 0x38c00684bd0e02 0x1d200ec031003a)) (q (w 0x17ec32d865f01ca 0x16aa03bc60f0cd2 0x8fc11e817f02c2 0x1c0409a847300f2) (w 0x31a00ec031003a 0x90203dc1f5032a 0x8a42bd82510de6 0x1fc0fd80f304ce))))) (q (q (q (q (w 0xcc06e837b00de 0x45c0df80670072 0x3e402481dd00e2 0x8d40cc80e301fe) (w 0x1540c38079046e 0x4a421784c902fe 0x1ec02280f5003a 0x3425e8473026a)) (q (w 0x140f487010062 0x760f787d6801b 0x1cca018c1f50101 0x3c42ee407187f2) (w 0x1e607582fb0c16 0x1ee000811f0cd9 0x1ec04181870611 0x87406940a58002))) (q (q (w 0x163c0718107014a 0x433082d303ce 0x2a407d802e8153 0xea017c0e3039e) (w 0xee09780810a0a 0x163c08f80a5030e 0x38c01781f70202 0xea017c0010cda)) (q (w 0xf0c418403b832a 0x206280850502f2 0x15a40d2859100d9 0x1b632f811b014e) (w 0x126c260817b0b6d 0x85c03684ff1062 0xf342c7803b0106 0xee33583f90cd2)))) (q (q (q (w 0xfa404980110059 0x8c05e80bf066a 0x57429185630d42 0x131c00385c30b6e) (w 0xec0f381ef03ea 0x17ec0fe82f10bc6 0x3fc08181050c1e 0x19a41e683f9005e)) (q (w 0x19ac331863d0cce 0x433686650cba 0x1c040b8800d039e 0x60c041400781c6) (w 0x8e432d821700ca 0x19840fe819902a2 0x2a432e866b0cce 0x11bc15b80e30002))) (q (q (w 0x34380800705a2 0x440f782f88023 0x46006800705a2 0x1a8c25081ed098d) (w 0xfe4172857f0e8a 0x3dc09c8189008e 0x18f433386610bc6 0x1ec336866b0cc6)) (q (w 0x8bc0e78001014a 0x38c00880b50202 0x46003800d05a2 0xdec2db859709f1) (w 0x46c06885df0ac6 0x40c2fd82350cbe 0x46a016c0ff0c1e 0x1c5402a865f02b6))))))) (q (q (q (q (q (q (w 0x11bc11c82170226 0x183c01683730cca 0x19ac33385fb03fa 0x1bc33686650cba) (w 0x11bc16880e30002 0x1c0408180ff09ba 0x1e008800d000e 0x40c003800105e1)) (q (w 0x3dc33640078022 0x1b8c24b81b48023 0x34003802d83c2 0x66405b40078e02) (w 0xb7c02c402f830e 0x20c2c781e70132 0x19b433383f90cc2 0xec0fb858e8077))) (q (q (w 0x19b401783090106 0x1c04018800d0002 0x1fc0718007097a 0xee0068701005a) (w 0xc1c09584ef0931 0x1a41a181e3034a 0xf341fc80ad03ee 0x12f433386690bf6)) (q (w 0xec1a583570002 0x1c0400384bd0536 0xfb201dc1fb001a 0xc1c12a84990e96) (w 0x11e25e8343068e 0xee03f803b03d1 0x424048802b0a75 0x2bc01180bd0c7e)))) (q (q (q (w 0x11c009809b0162 0x1a842eb877f07d2 0x131c2e185b70a46 0x18f432c83f9039e) (w 0x12c25685508027 0xae13e83970782 0x1cc04e80a10029 0x61c015865b05c6)) (q (w 0x7ac2c780830612 0xc40b8801303ce 0x1964331866507f2 0xa6c33483cd0c7a) (w 0x116c27e4013897a 0x5604185590436 0x2bc19d86b90229 0x1f9a023c4bd0162))) (q (q (w 0x78c24286ed02ee 0x11e25e8047021a 0xb8c02d83b30ff1 0x12c023865a8097) (w 0x61c040850b0cbe 0x48c10b81ef0612 0xefc1dd8747002a 0x187c30785e30026)) (q (w 0x38c33286690bf6 0xc4082810301fe 0xfe400684bd0536 0x1c01d80870002) (w 0x232009c1e90e02 0x1dba00ac0b1015e 0xd1c27e8255087a 0x163c0c8801500be))))) (q (q (q (q (w 0xf3401880830436 0x5625e829b0cd2 0x540f7802b0611 0x9f41cb83c105ba) (w 0xae33284bd08ea 0xdec13a82790781 0x26c112810d068e 0x183c32f807701a2)) (q (w 0xa6c30f865b00b6 0x52023c5e3097a 0xfbc0c3837b0612 0x197c06882970096) (w 0xa6c3348103008e 0x16c07f860f097a 0xac32d82e30c3e 0x1c0400380130696))) (q (q (w 0xec08285e3001a 0x21c0f483f90002 0x1fc0068701005a 0x86c0ce4007800a) (w 0x4a401880448027 0x1c25d87af0e02 0x19a2003c005001a 0x13740a3400d80c6)) (q (w 0xae000865e802b 0x1f4a016c4510325 0x1b7c005403b8382 0x92c1cd400b8086) (w 0xb341d740438492 0x3bc17086f4808f 0xc7c19287748097 0x1661fc825080ab)))) (q (q (q (w 0x1563ba805503a1 0x135200cc0190281 0x41a02fc1f30786 0x10c4094406380d2) (w 0x2ca036c20307ea 0x1a039c0030012 0xa3c01440778652 0x5d40b9806c8053)) (q (w 0x1ee0fb85cc80db 0x2ca040c0010cad 0x12ec1fa40878032 0x127436d874e811b) (w 0xb8402340918236 0x2061058080808f 0xcca049c4b704ed 0x19b204cc3530146))) (q (q (w 0x7e42fd81fd0122 0x24600081e7101e 0x9ec10f80ff092d 0x140c0ab8286813b) (w 0x7d404e40a18a12 0x19b204ec6650106 0x32c30785fb0c32 0x7240de82150222)) (q (w 0x28401e809d02b2 0x24415c81350a8e 0x1bc28485070a06 0x19744068701000a) (w 0x4337865f0742 0xb1c02b85888123 0x14ac2b7855f0a22 0x38414a82990a4e)))))) (q (q (q (q (q (w 0x183c17b80d107de 0x432f86630c7a 0x74041409d80b6 0x28607f804f092e) (w 0x19a204ec2e30139 0x88c10680910a82 0x183c06880050cd6 0x28417b806f0cbe)) (q (w 0x43378701101a 0x178c0fe809c8123 0x24403d822100f2 0x19ac111806f0cde) (w 0x2841d0865d000a 0x1e60008701101a 0x11e41c1818902a5 0x90c1fb83750ff2))) (q (q (w 0x95c14a82990e26 0x15c162866704aa 0xb6c2af8303058e 0x384293852b0ade) (w 0x198c31e865900ea 0x16c17180d10002 0x1b8c041405781ce 0x7f408181ff031e)) (q (w 0x20a03ac3a10136 0x4140d0801303c2 0x138403a80570bc6 0x197c050860f00f2) (w 0x1c04406866b0cba 0x88c03780010742 0x7d40694013800a 0x12e14b804a80af)))) (q (q (q (w 0xec203ac1c300f9 0x15203cc34f029a 0xe843bb8361096a 0x1a02ac7771066) (w 0xa3420b407b896e 0xba4269812100fb 0x5640a3409189fe 0x91c059409d8546)) (q (w 0xdbc05940a186c2 0xefc15740a58f52 0x63426a40a785b2 0x28426a40a98eae) (w 0x38c13888168143 0x163c37181e703ee 0x1a400840b58002 0x40b1802f04e2))) (q (q (w 0x38c37781c1016f 0x20c0f081c50612 0x126c02b8001016a 0x140c27d837b09ee) (w 0x4bc0fa8252816b 0x8c413d40b9832a 0x93c05dc5090226 0x86c10e82170172)) (q (w 0xc405d40b5816a 0xf7c283821b042e 0x3c41b81848177 0x66c0cc81f701da) (w 0x1424089827b030e 0x109415a802e801f 0x2ac0588019056e 0xc2407180570a12))))) (q (q (q (q (w 0x70415381e103c6 0x77405a80bb0dde 0xbe28181ef0a0e 0x19c055c2670f69) (w 0x10f401781150ea2 0xc240cc818701c6 0x70415381e10352 0xdec05a80bb0dde)) (q (w 0x7bc28381dd0076 0x2ec377807f0a06 0x142017c1ef016a 0x22404281cd09e6) (w 0x6ac13981df020e 0x2da028c507022a 0x38c28182bb0076 0x7bc377830903c2))) (q (q (w 0xf7c21e8057001e 0x18a042c0b50176 0x2741d3803701ba 0x72c2a38015007e) (w 0x56284850309f2 0x73406d80c1020d 0x141c0ef801509e6 0xdec04e80aa802b)) (q (w 0x117400a803b0a8e 0x61c0718503010a 0x1bbc0b98051026a 0xc240cc802f0266) (w 0x15c00781e103de 0x2d405d83df087a 0x3c0f786ef00fe 0x2ec02b843d07be)))) (q (q (q (w 0x20942fd400f816a 0x1fc00086670bc6 0x562c781e708ae 0x19ac13880710cb5) (w 0x194000802f8cce 0x7dc0718181002a 0x64422b816902ca 0x10f4007858f0dc6)) (q (w 0x3e0f48509016a 0x7dc11f81990541 0x6d200ac0e901c6 0x5400ec01d009e) (w 0xde32280e3092e 0x7632284970039 0x1c1201dc0b90369 0xfe40f2866704aa))) (q (q (w 0x141c3fc805b07ee 0xfc16582b2807f 0x17ec2f181870cd6 0x80407d82390dde) (w 0xec0f7801d042a 0x160416d857b0ac6 0x4337837f075a 0x191400781e9006e)) (q (w 0xaf4427812c807f 0x84c15981430552 0xc3440b84c109ca 0xddc24e8513061e) (w 0xfc307851101a2 0x18f432c803b035e 0x15f4373857b0ada 0xdfc1d6857f0d46))))))))) (q (q (q (q (q (q (q (w 0x7a401b80010cde 0x430f8645001e 0x199c0c38058807f 0x6f4024866b0472) (w 0xacc03480ad000a 0xfc1a682710022 0x7bc000866f06fe 0x3c0f480370076)) (q (w 0x12c006403b8c8a 0x5b42d285e300d6 0x8fc11c861f0202 0xacc0fb8265074a) (w 0x140c1a682710022 0xdfc0c881e90a12 0x1aa008c00f0cde 0x5b42d2829f001a))) (q (q (w 0x8fc11c860f0202 0x140c0fb8265011e 0xe9415981910a12 0x19a2006c65d0c3e) (w 0x34414f83770e36 0x140c04782390c1e 0x187c15981910a12 0x5a4228802e807f)) (q (w 0xa4c0ab8439087a 0x34414f83770cd2 0x19aa017c5090a06 0x4d4333802d0d52) (w 0x12c334815702fe 0x183c13785e305c2 0x17ec01f81e7005e 0xacc1d2861f001a)))) (q (q (q (w 0x360c885090cba 0xc4408c85210129 0x8c05e84a3094a 0x17ec0fe874f0132) (w 0x9bc07c81e70bc6 0x57406a801d011e 0x161c291863d0cc6 0xcbc2bf86a30ac6)) (q (w 0xeb42bd856d001a 0x191401b866f06fe 0x743e3860e803b 0xeb42bd856d001a) (w 0xec337837f0022 0x191400781e9006e 0x52006c0010c3e 0x197a008c0e3009e))) (q (q (w 0x560008171001a 0xa442f180410cb5 0x69c3d988410262 0xd2c2e983290d9e) (w 0x19ac24d879b09d2 0x183c002838d0196 0x8340b580110cde 0x163c04780c704a6)) (q (w 0x400a81f90f46 0x460fd81910a0e 0xce40628035074d 0x9a4013819b0916) (w 0x5c428485070516 0x4a4022401d8022 0x141c09a805f0ea2 0xa14006802a8047))))) (q (q (q (q (w 0x141c0ef81bb0382 0xae0f781fb02e2 0x183a00ac01503f5 0x17ec2b682010a22) (w 0xb9411380790af6 0x178c30f865d061e 0x4335866f0cbe 0x6640cd809b03f6)) (q (w 0x12a016c0e30056 0x187c32d866906fe 0x4337865f0bc6 0x17c2a38173007a) (w 0x140c01683a50672 0x7ec00885090a0e 0xac00a81990336 0xce40628148805b))) (q (q (w 0x141c28180930952 0x7bc11a8015005a 0x120c020402d8056 0x141c145801d074e) (w 0x41c039824d00a6 0x1034062802906e2 0x5403a828b04d2 0x76c01581210022)) (q (w 0x7242838261042a 0x760f7802d0472 0x3434286010a25 0x2b4308826903d2) (w 0x8540e4801d0672 0xb41848239041a 0xac0f781fb02e2 0x19c1d3401d81c6)))) (q (q (q (w 0x2b4062811d0046 0x6a4015812104ca 0x4d428380c70336 0x27a014c1ef003a) (w 0x99c3a286150f76 0xadc20d8481027a 0xb61fb81fb03d2 0x432d82ad0bc5)) (q (w 0x99c1d8858105b6 0xd2c1b8830500da 0x13dc01682690816 0x2341fb84250862) (w 0x6c010815f0e26 0x140c0598073010e 0x49c122812103f6 0x7040cd81870352))) (q (q (w 0x38c015802902c6 0x142428380c70332 0xb60f7801d026a 0xe4021803301b9) (w 0x474007841b0046 0xce4058871300be 0xa4083802d067e 0x6a40cd8199037e)) (q (w 0x4d40638163048a 0x7ec283802b003a 0x3e0f781270242 0x724122828b0029) (w 0x9c11f823b04c2 0x141c09381ef001e 0x9ea007c01102e2 0x12fc0fc85570172)))))) (q (q (q (q (q (w 0x2e40cb40158a0e 0x440b88015001a 0x1c04006c00f03f6 0x31408780a6801f) (w 0x52c13f80c28023 0x5dc0cc801100ee 0x46003801f026a 0x11d406f800d0a15)) (q (w 0x1c111800e802b 0x1ea00ec08105aa 0xb9c07e40238a0e 0x38c3dd8661027e) (w 0x178c3dc834b07ee 0x664130805f09a6 0x22c3ff84b3030e 0x19ac332801d10a2))) (q (q (w 0x196c23a850b000a 0x7e401187010002 0x4200ec081000e 0x11d400086650046) (w 0x5cc3dc84ab0952 0x7e406581c90f46 0x1c040408007000a 0x30c3fa80768023)) (q (w 0x11d416c8011015e 0x5dc0b98135003e 0x7e406581c90f46 0x1c040408007000a) (w 0xabc19d87f48023 0x4409885510296 0x7243d181770332 0x199401184a90956)))) (q (q (q (w 0x4d400f84750002 0x1c0400381f90196 0xba2008c081000a 0x4400fc0830b1e) (w 0x7e400e8135025e 0x432d8005000e 0x32008c0810e02 0x20438080110446)) (q (w 0x1bc11580010caa 0x704097801e8023 0xa1402481e303be 0x54281800703f2) (w 0x203401187010cb6 0x404080050022 0x560e482e88023 0x760fc82b90f71))) (q (q (w 0x7e0f782610475 0x17a011c1f104e5 0x11c0084027896e 0xae107814a8053) (w 0x6e200ec4b70039 0x3c003402d83e6 0xbc0098006805f 0x7e425b804c800f)) (q (w 0x772017c121000e 0x12fc2ab8205012e 0xd600384b703f2 0xde0038309059d) (w 0x1f1401681ad0fbd 0x78c00882c10242 0xe600381f9096e 0x7c0e480cb0e01))))) (q (q (q (q (w 0x8fc0b384b7006a 0x9400387b903f2 0x7e00381f9047e 0xb0417f82890055) (w 0x7e41c584b70022 0x8441524025800e 0x1fe423c837b0316 0x9424d83f70782)) (q (w 0xd4418c82690716 0x167419b83350696 0x157437986e70ace 0x28c12e83030ab6) (w 0x183c337801303f2 0xea40e7820701fe 0x18f400384bf045e 0x16c17186670cb2))) (q (q (w 0x4408280010bc6 0x152015c01f00de 0xac32e8361004a 0x3fc08280070002) (w 0x1fc00882c1003e 0xfd4217815e803f 0xc00d80198032 0x12cc01380a1035a)) (q (w 0x11cc285808b0ffe 0x4d40b78049018e 0x4416087010026 0x12dc0fc84bf0aae) (w 0x7e00f8013800e 0x86c01a812f0e01 0x9601b83090f46 0x4da015c007003e)))) (q (q (q (w 0xbc01680350b1e 0xb600381f9096e 0x4e009801f0056 0xd200fc025000d) (w 0x4d4006829b0072 0x1c0fc84b70b1e 0x7c016802f0026 0x8400c401f8e02)) (q (w 0x12428587290036 0x12dc09a847302de 0x134a00cc00703f2 0xc40e0802700fa) (w 0x7c0fc84b705d2 0x1c04009800d0032 0x197a00dc00705aa 0x42fd865d00f2))) (q (q (w 0x38c04d814f0046 0x77c3dc81fb04ce 0x72411c81990192 0x6c145801f05d2) (w 0x4c0068019096e 0xb04380800703f2 0x6c09981b10022 0x4c0fd40198e02)) (q (w 0x10f43c580908037 0x95405486930682 0x5c23781590cba 0xa4c334805d058e) (w 0xa402586f30dce 0x89c1bf857b0afa 0x1c0fc84b70cbe 0x19ac38080190012))))))) (q (q (q (w 0x16c333801f0cde 0x42f1861f0022 0x44160801b04ce 0xa2a000c013001e) (w 0x1e8c00f84b7002a 0x400381f90332 0x5f40aa821e801f 0x8fc07d800f04c2)) (q (w 0x12dc0cc80610f46 0x6400f800703f2 0x2a000c7010002 0x5e40bb81450392) (w 0x12fc2ab828b0ed6 0x1ee411f801d0006 0x12dc0fc800101c6 0x1fa000c019000e))) (q (q (w 0xafc1bd81fb04a2 0x10b43a880a50066 0xfdc1fa81290846 0x9c26980e3035a) (w 0x1ffc25987b90602 0x142c0c382450332 0x1c0400680c708e6 0x4416082d503c6)) (q (w 0x12dc0fc84bf0aae 0x240018013000e 0x1c02001c0010032 0x140008003026a) (w 0x81101a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h79 h93 h95 h97 h109 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1337628 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1433,Z2656,(R Z3930 u109 109)⟩,⟨Z406,(R u98 Z1827 98),Z2891,(R Z4129 u109 109)⟩,⟨Z820,Z2061,(R u127 Z3254 127),Z820⟩,⟨(R Z1179 u95 95),Z2333,Z3761,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u63 (R u31 Z1557 31) 63),(R (R Z2726 u55 55) u61 61),(R Z3966 u79 79)⟩,⟨Z517,Z1888,(R u57 Z2969 57),Z517⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3418,(R u82 Z907 82)⟩,⟨Z1225,(R u127 Z2414 127),Z3828,Z1225⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),Z2757,(R Z3998 u109 109)⟩,⟨Z592,Z1958,(R (R Z3092 u59 59) u64 64),Z592⟩,⟨(R u18 Z981 18),Z2217,Z3560,(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),(R Z2482 u128 128),Z3863,(R u82 Z1323 82)⟩⟩,⟨⟨Z329,Z1765,Z2805,(R Z4056 u93 93)⟩,⟨(R Z746 u47 47),Z2020,Z3177,(R Z746 u47 47)⟩,⟨(R u82 Z1107 82),Z2255,Z3686,(R u82 Z1107 82)⟩,⟨Z1391,(R u98 (R u82 Z2587 82) 98),Z3900,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u31 Z1461 31),Z2680,Z3939⟩,⟨(R u65 Z443 65),(R u98 Z1837 98),(R Z2907 u128 128),Z4136⟩,⟨(R u18 (R u1 Z833 1) 18),Z2065,(R u127 Z3260 127),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1198,Z2341,Z3765,Z1198⟩⟩,⟨⟨(R Z191 u66 66),(R u63 (R u31 Z1569 31) 63),Z2735,(R (R Z3971 u79 79) u109 109)⟩,⟨Z541,(R u34 Z1911 34),Z3004,Z541⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2160 98),Z3463,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1256,Z2435,Z3832,Z1256⟩⟩,⟨⟨Z262,(R u98 Z1735 98),Z2776,Z4023⟩,⟨Z614,Z1985,Z3099,Z614⟩,⟨(R u82 Z1009 82),Z2222,Z3620,(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),(R Z2487 u128 128),Z3873,(R u82 Z1332 82)⟩⟩,⟨⟨Z345,Z1780,(R u127 Z2841 127),(R Z4060 u93 93)⟩,⟨Z781,Z2040,(R (R Z3200 u61 61) u64 64),Z781⟩,⟨(R u82 Z1115 82),Z2265,Z3721,(R u82 Z1115 82)⟩,⟨Z1410,(R (R Z2616 u55 55) u59 59),Z3909,Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1519,Z2692,(R Z3951 u109 109)⟩,⟨Z460,(R u98 Z1841 98),(R u57 Z2920 57),Z4146⟩,⟨(R u82 (R u65 Z859 65) 82),Z2077,Z3328,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1210,Z2349,Z3789,Z1210⟩⟩,⟨⟨(R u1 Z213 1),Z1643,Z2745,(R Z3975 u79 79)⟩,⟨Z558,(R u98 Z1936 98),(R Z3015 u121 121),Z558⟩,⟨Z952,(R (R Z2191 u47 47) u59 59),Z3489,Z952⟩,⟨(R u18 Z1290 18),(R (R Z2460 u47 47) u64 64),Z3839,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1742 98),Z2783,Z4032⟩,⟨Z622,Z2005,(R Z3118 u128 128),Z622⟩,⟨Z1023,Z2232,Z3641,Z1023⟩,⟨Z1355,(R (R Z2538 u97 97) u121 121),Z3877,Z1355⟩⟩,⟨⟨Z369,Z1792,(R u127 Z2849 127),(R Z4104 u109 109)⟩,⟨Z788,Z2047,Z3212,Z788⟩,⟨Z1129,Z2271,Z3737,Z1129⟩,⟨Z1423,Z2642,Z3917,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1540,Z2697,(R Z3962 u79 79)⟩,⟨(R Z510 u66 66),Z1867,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4163⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2119 34),Z3337,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1216,Z2371,Z3806,Z1216⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1654 u95 95) u128 128),Z2750,(R Z3980 u79 79)⟩,⟨Z581,(R u98 Z1943 98),(R u127 Z3061 127),Z581⟩,⟨Z970,Z2203,Z3500,Z970⟩,⟨Z1311,Z2470,Z3859,Z1311⟩⟩,⟨⟨Z308,Z1752,Z2795,(R Z4051 u93 93)⟩,⟨Z695,Z2009,(R Z3122 u128 128),Z695⟩,⟨Z1065,Z2243,Z3680,Z1065⟩,⟨Z1387,(R u34 (R u18 Z2560 18) 34),Z3895,Z1387⟩⟩,⟨⟨Z388,(R u34 Z1801 34),(R (R Z2880 u55 55) u64 64),Z4115⟩,⟨Z815,Z2054,(R Z3226 u128 128),Z815⟩,⟨Z1162,(R (R Z2302 u47 47) u61 61),Z3756,Z1162⟩,⟨Z1427,Z2652,Z3922,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1437,Z2664,Z3931⟩,⟨(R u1 Z417 1),(R u98 Z1828 98),Z2897,(R Z4131 u109 109)⟩,⟨Z822,Z2062,(R u127 Z3255 127),Z822⟩,⟨(R Z1180 u95 95),Z2336,Z3762,(R Z1180 u95 95)⟩⟩,⟨⟨Z158,(R u63 (R u31 Z1563 31) 63),Z2731,(R Z3967 u79 79)⟩,⟨Z519,Z1894,Z2977,Z519⟩,⟨(R u82 Z910 82),(R u98 Z2152 98),Z3439,(R u82 Z910 82)⟩,⟨Z1226,(R u127 Z2416 127),Z3829,Z1226⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),Z2767,Z4010⟩,⟨Z596,(R (R Z1979 u47 47) u55 55),(R (R Z3093 u59 59) u64 64),Z596⟩,⟨(R u18 Z985 18),Z2219,Z3570,(R u18 Z985 18)⟩,⟨(R u82 Z1325 82),(R Z2484 u128 128),Z3864,(R u82 Z1325 82)⟩⟩,⟨⟨Z332,Z1766,(R u127 Z2834 127),(R Z4057 u93 93)⟩,⟨Z777,Z2021,Z3195,Z777⟩,⟨(R u82 Z1108 82),Z2257,Z3716,(R u82 Z1108 82)⟩,⟨(R Z1392 u95 95),Z2594,(R Z3902 u93 93),(R Z1392 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1472 u61 61),Z2681,(R Z3940 u79 79)⟩,⟨(R u65 Z446 65),(R u98 Z1838 98),(R Z2909 u128 128),Z4137⟩,⟨(R u18 (R u1 Z836 1) 18),(R u57 Z2067 57),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1201,Z2343,Z3784,Z1201⟩⟩,⟨⟨Z194,(R u63 (R u31 Z1572 31) 63),Z2736,(R Z3972 u79 79)⟩,⟨Z546,(R u34 Z1922 34),Z3007,Z546⟩,⟨Z917,(R u98 Z2163 98),Z3464,Z917⟩,⟨Z1264,(R (R Z2456 u47 47) u64 64),Z3833,Z1264⟩⟩,⟨⟨Z263,(R u98 Z1736 98),Z2778,(R Z4024 u109 109)⟩,⟨Z615,Z1988,Z3111,Z615⟩,⟨(R u82 Z1011 82),Z2223,Z3632,(R u82 Z1011 82)⟩,⟨(R u82 Z1334 82),Z2488,Z3874,(R u82 Z1334 82)⟩⟩,⟨⟨(R Z348 u79 79),Z1789,(R u127 Z2843 127),(R Z4061 u93 93)⟩,⟨Z782,Z2042,(R (R Z3201 u61 61) u64 64),Z782⟩,⟨(R u82 Z1119 82),Z2266,Z3722,(R u82 Z1119 82)⟩,⟨Z1414,(R (R Z2619 u55 55) u59 59),Z3911,Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1520,Z2694,Z3952⟩,⟨Z471,Z1852,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4150⟩,⟨(R u82 (R u65 Z862 65) 82),(R u57 Z2080 57),Z3331,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,Z2367,Z3791,Z1212⟩⟩,⟨⟨(R u65 Z221 65),Z1644,Z2747,(R Z3976 u79 79)⟩,⟨(R Z560 u79 79),(R u98 Z1937 98),(R Z3016 u121 121),(R Z560 u79 79)⟩,⟨Z960,(R (R Z2193 u47 47) u59 59),Z3491,Z960⟩,⟨(R u18 Z1293 18),(R Z2461 u64 64),Z3840,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2787,Z4033⟩,⟨Z628,Z2006,(R Z3119 u128 128),Z628⟩,⟨Z1044,Z2233,Z3661,Z1044⟩,⟨Z1375,(R (R Z2539 u97 97) u121 121),Z3878,Z1375⟩⟩,⟨⟨Z377,(R Z1794 u97 97),(R u127 Z2850 127),Z4110⟩,⟨Z790,Z2051,Z3220,Z790⟩,⟨Z1156,(R (R Z2297 u47 47) u61 61),Z3738,Z1156⟩,⟨Z1424,Z2645,Z3918,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1541,Z2699,(R Z3963 u79 79)⟩,⟨Z512,Z1875,Z2965,Z4164⟩,⟨(R u82 Z902 82),(R u34 Z2126 34),Z3339,(R u82 Z902 82)⟩,⟨Z1217,(R Z2376 u109 109),Z3813,Z1217⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1655 u95 95) u128 128),Z2752,Z3982⟩,⟨Z585,(R u98 Z1948 98),(R u127 Z3062 127),Z585⟩,⟨(R u18 Z971 18),Z2205,Z3505,(R u18 Z971 18)⟩,⟨(R u82 Z1316 82),Z2474,Z3860,(R u82 Z1316 82)⟩⟩,⟨⟨Z309,Z1754,Z2799,(R Z4053 u93 93)⟩,⟨Z710,Z2010,(R Z3123 u128 128),Z710⟩,⟨(R Z1074 u93 93),Z2250,Z3682,(R Z1074 u93 93)⟩,⟨(R Z1388 u95 95),(R u98 (R u82 Z2577 82) 98),Z3896,(R Z1388 u95 95)⟩⟩,⟨⟨Z402,(R u34 Z1803 34),(R (R Z2881 u55 55) u64 64),Z4122⟩,⟨Z817,Z2055,(R Z3227 u128 128),Z817⟩,⟨Z1171,Z2329,Z3758,Z1171⟩,⟨Z1428,Z2653,(R Z3924 u93 93),Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1438,Z2665,Z3933⟩,⟨(R u65 Z434 65),(R u98 Z1829 98),Z2901,(R Z4132 u109 109)⟩,⟨Z823,Z2063,(R u127 Z3257 127),Z823⟩,⟨(R Z1181 u95 95),Z2338,Z3763,(R Z1181 u95 95)⟩⟩,⟨⟨(R Z189 u66 66),(R u63 (R u31 Z1566 31) 63),Z2733,(R Z3969 u79 79)⟩,⟨Z521,(R (R Z1900 u97 97) u109 109),Z2978,Z521⟩,⟨(R u82 Z912 82),(R u98 Z2154 98),Z3458,(R u82 Z912 82)⟩,⟨Z1235,(R u127 Z2425 127),Z3830,Z1235⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1669 1) 34),Z2768,(R Z4018 u93 93)⟩,⟨Z598,(R (R Z1982 u47 47) u55 55),(R (R Z3094 u59 59) u64 64),Z598⟩,⟨(R u82 Z997 82),Z2220,Z3582,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R Z2485 u128 128),Z3866,(R u82 Z1329 82)⟩⟩,⟨⟨Z336,Z1777,(R u127 Z2837 127),(R Z4058 u93 93)⟩,⟨Z778,Z2031,(R (R Z3198 u61 61) u64 64),Z778⟩,⟨(R u82 Z1109 82),Z2259,Z3718,(R u82 Z1109 82)⟩,⟨(R Z1393 u95 95),Z2597,Z3906,(R Z1393 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,Z2690,Z3943⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),(R Z2910 u128 128),Z4139⟩,⟨(R u18 (R u1 Z838 1) 18),(R u57 Z2070 57),Z3317,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1202,Z2345,Z3786,Z1202⟩⟩,⟨⟨(R u1 Z207 1),(R u63 (R u31 Z1573 31) 63),Z2743,(R Z3973 u79 79)⟩,⟨Z548,Z1929,Z3010,Z548⟩,⟨Z938,Z2166,Z3467,Z938⟩,⟨(R (R Z1286 u93 93) u121 121),(R (R Z2458 u47 47) u64 64),Z3835,(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨Z283,(R u98 Z1739 98),Z2781,Z4025⟩,⟨Z617,Z1991,Z3112,Z617⟩,⟨(R u82 Z1012 82),Z2229,Z3633,(R u82 Z1012 82)⟩,⟨Z1337,(R u57 Z2499 57),Z3875,Z1337⟩⟩,⟨⟨Z353,Z1790,(R u127 Z2846 127),(R Z4063 u93 93)⟩,⟨Z784,Z2043,Z3209,Z784⟩,⟨(R u82 Z1120 82),Z2268,Z3733,(R u82 Z1120 82)⟩,⟨Z1415,(R (R Z2620 u55 55) u59 59),Z3914,Z1415⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1538,Z2695,Z3960⟩,⟨(R Z484 u2 2),Z1854,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4157⟩,⟨(R u82 (R u65 Z864 65) 82),(R u57 Z2083 57),Z3333,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1213,Z2368,Z3801,Z1213⟩⟩,⟨⟨(R u65 Z226 65),Z1646,Z2748,(R Z3977 u79 79)⟩,⟨Z565,(R u98 Z1938 98),(R u127 Z3050 127),Z565⟩,⟨Z961,(R (R Z2195 u47 47) u59 59),Z3495,Z961⟩,⟨(R u18 Z1297 18),Z2465,Z3854,(R u18 Z1297 18)⟩⟩,⟨⟨Z300,Z1746,Z2788,(R Z4034 u93 93)⟩,⟨Z671,Z2007,(R Z3120 u128 128),Z671⟩,⟨Z1052,Z2239,Z3665,Z1052⟩,⟨Z1376,(R u34 (R u18 Z2551 18) 34),Z3879,Z1376⟩⟩,⟨⟨Z378,(R Z1795 u97 97),(R u127 Z2852 127),Z4112⟩,⟨Z792,Z2052,(R Z3224 u128 128),Z792⟩,⟨Z1158,(R (R Z2299 u47 47) u61 61),Z3739,Z1158⟩,⟨Z1425,Z2646,(R Z3919 u79 79),Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1542,(R (R Z2721 u55 55) u61 61),(R Z3964 u79 79)⟩,⟨Z513,Z1881,(R u57 Z2966 57),Z4167⟩,⟨(R u82 Z903 82),(R u98 Z2145 98),Z3341,(R u82 Z903 82)⟩,⟨Z1222,(R Z2377 u109 109),Z3826,Z1222⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1656 u95 95) u128 128),Z2753,(R Z3985 u93 93)⟩,⟨Z588,(R u98 Z1950 98),(R u127 Z3063 127),Z588⟩,⟨(R u18 Z972 18),Z2211,Z3517,(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),Z2476,Z3861,(R u82 Z1319 82)⟩⟩,⟨⟨Z310,Z1763,Z2802,(R Z4054 u93 93)⟩,⟨Z722,Z2011,(R u127 Z3152 127),Z722⟩,⟨Z1076,Z2252,Z3683,Z1076⟩,⟨(R Z1389 u95 95),(R u98 (R u82 Z2583 82) 98),(R Z3897 u79 79),(R Z1389 u95 95)⟩⟩,⟨⟨Z403,(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),(R Z4124 u109 109)⟩,⟨Z818,Z2057,(R Z3229 u128 128),Z818⟩,⟨(R Z1176 u95 95),Z2331,Z3759,(R Z1176 u95 95)⟩,⟨Z1429,Z2654,Z3928,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1439,Z2678,Z3938⟩,⟨(R u65 Z440 65),(R u98 Z1836 98),Z2904,Z4135⟩,⟨(R Z825 u79 79),Z2064,(R u127 Z3258 127),(R Z825 u79 79)⟩,⟨Z1182,Z2339,Z3764,Z1182⟩⟩,⟨⟨(R Z190 u66 66),(R u63 (R u31 Z1568 31) 63),Z2734,(R Z3970 u79 79)⟩,⟨Z522,(R (R Z1903 u97 97) u109 109),Z3003,Z522⟩,⟨(R u82 Z914 82),(R u98 Z2157 98),Z3462,(R u82 Z914 82)⟩,⟨(R u57 Z1242 57),(R (R Z2430 u79 79) u109 109),Z3831,(R u57 Z1242 57)⟩⟩,⟨⟨Z261,(R u34 (R Z1729 u2 2) 34),Z2769,Z4022⟩,⟨Z612,(R (R Z1983 u47 47) u55 55),(R (R Z3096 u59 59) u64 64),Z612⟩,⟨(R u82 Z1000 82),Z2221,Z3596,(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R Z2486 u128 128),Z3868,(R u82 Z1331 82)⟩⟩,⟨⟨Z342,Z1779,(R u127 Z2840 127),(R Z4059 u93 93)⟩,⟨Z779,Z2039,(R (R Z3199 u61 61) u64 64),Z779⟩,⟨(R u82 Z1113 82),Z2261,Z3719,(R u82 Z1113 82)⟩,⟨Z1394,(R (R Z2615 u55 55) u59 59),(R Z3908 u109 109),Z1394⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1510,Z2691,(R Z3945 u93 93)⟩,⟨(R u65 Z452 65),(R u98 Z1840 98),(R Z2911 u128 128),Z4140⟩,⟨(R u18 (R u1 Z840 1) 18),(R u57 Z2076 57),Z3325,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1203,Z2348,Z3787,Z1203⟩⟩,⟨⟨(R u1 Z212 1),Z1606,Z2744,(R Z3974 u79 79)⟩,⟨Z554,(R u98 Z1932 98),(R Z3013 u121 121),Z554⟩,⟨Z948,Z2170,Z3488,Z948⟩,⟨Z1288,(R (R Z2459 u47 47) u64 64),Z3837,Z1288⟩⟩,⟨⟨Z287,(R u98 Z1740 98),Z2782,Z4027⟩,⟨Z619,Z1993,Z3117,Z619⟩,⟨Z1021,Z2230,Z3635,Z1021⟩,⟨Z1341,Z2511,Z3876,Z1341⟩⟩,⟨⟨Z356,Z1791,(R u127 Z2847 127),(R Z4064 u93 93)⟩,⟨Z786,Z2045,Z3210,Z786⟩,⟨Z1126,Z2269,Z3735,Z1126⟩,⟨Z1421,Z2630,Z3916,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1539,Z2696,(R Z3961 u79 79)⟩,⟨Z497,Z1866,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4160⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3335,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1214,Z2369,Z3803,Z1214⟩⟩,⟨⟨(R u65 Z227 65),Z1649,Z2749,(R Z3979 u79 79)⟩,⟨Z573,(R u98 Z1942 98),(R u127 Z3051 127),Z573⟩,⟨Z966,(R (R Z2196 u47 47) u59 59),Z3496,Z966⟩,⟨(R u18 Z1303 18),Z2468,Z3858,(R u18 Z1303 18)⟩⟩,⟨⟨Z307,Z1751,Z2794,(R Z4050 u93 93)⟩,⟨Z694,Z2008,Z3121,Z694⟩,⟨Z1053,Z2242,Z3677,Z1053⟩,⟨Z1381,(R u34 (R u18 Z2557 18) 34),Z3881,Z1381⟩⟩,⟨⟨Z379,(R Z1796 u97 97),Z2859,Z4113⟩,⟨Z795,Z2053,(R Z3225 u128 128),Z795⟩,⟨Z1161,(R (R Z2300 u47 47) u61 61),Z3741,Z1161⟩,⟨Z1426,Z2647,Z3921,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1551 u93 93),(R (R Z2722 u55 55) u61 61),(R (R Z3965 u79 79) u93 93)⟩,⟨Z516,Z1882,(R u57 Z2968 57),Z516⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),Z3399,(R u82 Z906 82)⟩,⟨Z1223,(R Z2380 u109 109),Z3827,Z1223⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1657 u95 95) u128 128),Z2755,(R Z3986 u93 93)⟩,⟨Z590,Z1955,Z3071,Z590⟩,⟨(R u18 Z973 18),Z2214,Z3546,(R u18 Z973 18)⟩,⟨(R u82 Z1322 82),Z2479,Z3862,(R u82 Z1322 82)⟩⟩,⟨⟨Z320,Z1764,Z2804,(R (R Z4055 u93 93) u109 109)⟩,⟨Z723,Z2019,(R (R (R Z3175 u93 93) u109 109) u121 121),Z723⟩,⟨(R u82 Z1103 82),Z2254,Z3684,(R u82 Z1103 82)⟩,⟨(R Z1390 u95 95),(R u98 (R u82 Z2586 82) 98),Z3899,(R Z1390 u95 95)⟩⟩,⟨⟨Z405,(R u98 Z1826 98),(R (R Z2884 u55 55) u64 64),(R Z4126 u109 109)⟩,⟨Z819,Z2060,(R u127 Z3253 127),Z819⟩,⟨(R Z1177 u95 95),Z2332,Z3760,(R Z1177 u95 95)⟩,⟨Z1432,Z2655,Z3929,Z1432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
