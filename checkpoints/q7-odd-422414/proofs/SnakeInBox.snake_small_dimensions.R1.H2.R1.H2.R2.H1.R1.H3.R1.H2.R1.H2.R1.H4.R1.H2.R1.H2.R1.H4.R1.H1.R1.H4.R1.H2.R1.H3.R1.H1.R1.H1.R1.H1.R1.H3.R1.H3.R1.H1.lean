import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3219847) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633859947400709554314) (lf 1053955576194228362) (lf 13282196222757233557544)) (node (node (lf 11745239183) (lf 1425443) (lf 11745239183) (lf 11745239183)) (lf 8929061900174174208146) (lf 102158438002440724053245970) (lf 134706483716275)) (node (node (lf 48929945346069) (lf 123158187999296) (lf 48929945346069) (lf 48929945346069)) (lf 33539064487979) (lf 123709622509781) (lf 1056831)) (node (node (lf 319523) (lf 16108044394) (lf 319523) (lf 319523)) (lf 581699) (lf 139103053717661) (lf 3211591))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 15906513101) (lf 1630361895557480490)) (node (node (lf 936845489248256140) (lf 15704809578) (lf 936845489248256140) (lf 936845489248256140)) (lf 31339772796967) (lf 6241820755) (lf 112434528969722038816768052)) (node (node (lf 50031738707987) (lf 13825253454) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 8265118743802991411352) (lf 3482023)) (node (lf 1876141) (lf 56630687948871) (lf 53332555800609) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 10939990040) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783085) (lf 13893198023) (lf 139104396091565)) (node (node (lf 14161240211) (lf 15436464230) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 1761367) (lf 66528306077785)) (node (node (lf 8043618171440365453450) (lf 138552827412566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 139100906021045) (lf 120960977617050) (lf 3326245)) (node (lf 8486322021408760414342) (lf 7047028807) (lf 106994141370980030466244642) (lf 3539297))) (node (node (node (lf 15944059559947) (lf 138548666662936) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 123709085556881) (lf 16175177905)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719513) (lf 118761685827734) (lf 70926889558125)) (node (node (lf 10335993998) (lf 136354475212896) (lf 10335993998) (lf 10335993998)) (lf 4228341815) (lf 68725987057693) (lf 3440955)) (node (lf 12416524425) (lf 1663051) (lf 1612345848116297798) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 6241755211) (lf 136905372803273)) (node (node (lf 11745222791) (lf 12885426211) (lf 11745222791) (lf 11745222791)) (lf 7852204085) (lf 118211795902611) (lf 134156727894194)) (node (node (lf 84628054252200188107210760) (lf 128655746220096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11584834534455804051482) (lf 136904298930391) (lf 8658067553)) (node (node (lf 1368227) (lf 16644964472) (lf 1368227) (lf 1368227)) (lf 11953940565911115726914) (lf 9298167940976811344028) (lf 3408207))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 8707854109071898132620) (lf 15772442795)) (node (node (lf 1812127763) (lf 16644333688) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835947542) (lf 7852499029) (lf 136905641320661)) (node (node (lf 14698127515) (lf 16107814990) (lf 14698127515) (lf 14698127515)) (lf 68723839311931) (lf 51133398278219) (lf 3522823)) (node (lf 56628540153895) (lf 118211393167559) (lf 106390194929471084095537184) (lf 3391835))) (node (node (node (lf 1812062219) (lf 105563317338136) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 936862535504150670) (lf 1974503)) (node (node (lf 117108525703317) (lf 16644423800) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558553) (lf 12617996333166656897094) (lf 13872528070710125068344)) (node (node (lf 103914386186389) (lf 126458467762266) (lf 103914386186389) (lf 103914386186389)) (lf 106115557138589) (lf 53332555817045) (lf 3309867)) (node (lf 3825541159) (lf 7047159881) (lf 1089999767986790562) (lf 3424615))) (node (node (node (lf 112710479093899) (lf 102265050841116) (lf 112710479093899) (lf 112710479093899)) (lf 92487031319405306755432466) (lf 132505178546321) (lf 132507057856689)) (node (node (lf 100615582834823) (lf 119859250413626) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297241) (lf 66526426882133) (lf 14020102025498824900668)) (node (node (lf 1228942) (lf 15705350250) (lf 1228942) (lf 1228942)) (lf 96718788228421268288241712) (lf 123709890978005) (lf 3375425)) (node (lf 58827831877675) (lf 50033081278475) (lf 15638257891) (lf 3424627)))) (node (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 5436448781) (lf 9150634525732254580904)) (node (node (lf 44533509398541) (lf 14362632278) (lf 44533509398541) (lf 44533509398541)) (lf 12148170901) (lf 120410953375891) (lf 133605831098546)) (node (node (lf 828746454143238280) (lf 138551351017536) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916399648923) (lf 136903762043033) (lf 8657838145)) (node (lf 10773348927599370633250) (lf 1745101) (lf 6510338139) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 126453501706256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745452199) (lf 12322848423588720623630) (lf 68726792478797)) (node (node (lf 5570453523) (lf 12886327360) (lf 5570453523) (lf 5570453523)) (lf 101717107957911) (lf 14295916693) (lf 139104933028053)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 35738221912093) (lf 12765570287955624935450) (lf 3522841)) (node (lf 96218610196615) (lf 127008023109831) (lf 123709823844560) (lf 3539291))) (node (node (node (lf 9597722763) (lf 123155503644696) (lf 9597722763) (lf 9597722763)) (lf 132504104607917) (lf 53331750412361) (lf 1925327)) (node (node (lf 30238247673875) (lf 113261912113206) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542169) (lf 119311441748167) (lf 136905641107641)) (node (node (lf 121508719730837) (lf 136354072559706) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472861) (lf 68725718605909) (lf 3326259)) (node (lf 7046832169) (lf 15638012103) (lf 958565) (lf 3228009))) (node (node (node (lf 918828891648401546) (lf 119857237147676) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 50033618231379) (lf 1990771)) (node (node (lf 14429642899) (lf 128655343566906) (lf 14429642899) (lf 14429642899)) (lf 136902151184553) (lf 53332287348761) (lf 139104664527037)) (node (node (lf 53328528777241) (lf 16643981413) (lf 53328528777241) (lf 53328528777241)) (lf 96718788228420168508112928) (lf 139103053766869) (lf 3522881)) (node (lf 102816082665643) (lf 120410416455883) (lf 15504007335) (lf 3309941)))) (node (node (node (node (lf 4764852231) (lf 83572547584016) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 14832738507) (lf 59930564976683)) (node (node (lf 97316511015049) (lf 15033720928) (lf 97316511015049) (lf 97316511015049)) (lf 16443187381) (lf 1089988771796639890) (lf 66528306159669)) (node (node (lf 972878684850651272) (lf 1966147) (lf 972878684850651272) (lf 972878684850651272)) (lf 103366643826858) (lf 136904298930377) (lf 3326211)) (node (lf 1417385) (lf 1630279) (lf 6376087631) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 136349106503696) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 14027448523) (lf 139104396091627)) (node (node (lf 10403111059) (lf 14631157850) (lf 10403111059) (lf 10403111059)) (lf 101167352135846) (lf 16443482325) (lf 9298262528114529304756)) (node (node (lf 14698111115) (lf 128657222615126) (lf 14698111115) (lf 14698111115)) (lf 106115557187757) (lf 121510733373595) (lf 3195173)) (node (lf 127005875364007) (lf 1035941177416278150) (lf 123709823844560) (lf 3408225))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 123709085573321) (lf 1695919)) (node (node (lf 47832446984211) (lf 15369420854) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719541) (lf 118761685926086) (lf 136905573990584)) (node (node (lf 990895282651873420) (lf 126458870415456) (lf 990895282651873420) (lf 990895282651873420)) (lf 9298010295745849426076) (lf 68725718605853) (lf 3506487)) (node (lf 15637749927) (lf 14027399305) (lf 2007269) (lf 3391851))) (node (node (node (lf 43431850270727) (lf 128653330300956) (lf 43431850270727) (lf 43431850270727)) (lf 133602945163411) (lf 50033618214931) (lf 1666395641519816754)) (node (node (lf 14429905047) (lf 138550948364346) (lf 14429905047) (lf 14429905047)) (lf 9150449853405433594024) (lf 66526426865689) (lf 139104597409980)) (node (node (lf 35736342700049) (lf 16108011622) (lf 35736342700049) (lf 35736342700049)) (lf 12953551032) (lf 123709890928797) (lf 3227973)) (node (lf 102816082649227) (lf 129207314800843) (lf 1908841) (lf 3424633))))) (node (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (lf 8633913990596238000266) (lf 1053962173263995018) (lf 136905372803303)) (node (node (lf 13892722831) (lf 1425571) (lf 13892722831) (lf 13892722831)) (lf 1482805) (lf 102158438020455122562727954) (lf 134706483585203)) (node (node (lf 48930482233367) (lf 12885729344) (lf 48930482233367) (lf 48930482233367)) (lf 33539064487963) (lf 136903762043093) (lf 778303)) (node (node (lf 352291) (lf 136355146301546) (lf 352291) (lf 352291)) (lf 614467) (lf 139103053652125) (lf 3424585))) (node (node (node (lf 13355786375) (lf 102264245534736) (lf 13355786375) (lf 13355786375)) (lf 97318524510375) (lf 14027432077) (lf 15906726115)) (node (node (lf 936845489248256136) (lf 1966115) (lf 936845489248256136) (lf 936845489248256136)) (lf 31339772698647) (lf 7852433491) (lf 112434676543674628493180980)) (node (node (lf 10537361555) (lf 15369617486) (lf 10537361555) (lf 10537361555)) (lf 35738222026805) (lf 9150562459341049888920) (lf 3514795)) (node (lf 1876149) (lf 47834057990151) (lf 53332555735073) (lf 3539287))) (node (node (node (lf 900812294115631238) (lf 11678187544) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524526737) (lf 113813078204559) (lf 139104127393965)) (node (node (lf 14161436819) (lf 15704899690) (lf 14161436819) (lf 14161436819)) (lf 35737953558581) (lf 52232775721043) (lf 66527500640313)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 103916399599773) (lf 120960977551514) (lf 3211559)) (node (lf 8486322024707295297670) (lf 4899528713) (lf 133606435250403) (lf 3162467))) (node (node (node (lf 24740957921293) (lf 10940022812) (lf 24740957921293) (lf 24740957921293)) (lf 63225878470707) (lf 132505178579089) (lf 16175145169)) (node (node (lf 10268893319) (lf 138550679928886) (lf 10268893319) (lf 10268893319)) (lf 136902151184567) (lf 118211594469526) (lf 70926889492573)) (node (node (lf 10335993998) (lf 138553498501216) (lf 10335993998) (lf 10335993998)) (lf 1581121) (lf 68725718556701) (lf 3506491)) (node (lf 15637881001) (lf 50033081294923) (lf 1612345848116297766) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (lf 4094042157) (lf 7315497035) (lf 136905372803241)) (node (node (lf 13892706439) (lf 12886237248) (lf 13892706439) (lf 13892706439)) (lf 7852236853) (lf 133605361361107) (lf 134156727763122)) (node (node (lf 101715094462613) (lf 16107700288) (lf 101715094462613) (lf 101715094462613)) (lf 11584834534455803985946) (lf 123709622509721) (lf 8658067521)) (node (node (lf 1400995) (lf 16913399932) (lf 1400995) (lf 1400995)) (lf 1679561) (lf 9298167940976811278492) (lf 3440975))) (node (node (node (lf 11208417415) (lf 119856431841296) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 1695823) (lf 129207851638955)) (node (node (lf 5570224147) (lf 16912769148) (lf 5570224147) (lf 5570224147)) (lf 11437260579666835849238) (lf 14564368595) (lf 136905641320629)) (node (node (lf 102814874558611) (lf 133054732320846) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860077) (lf 51133398278171) (lf 3375377)) (node (lf 56628540137479) (lf 113812943986823) (lf 106390194929471084095471648) (lf 3440987))) (node (node (node (lf 2885804043) (lf 113259898847256) (lf 2885804043) (lf 2885804043)) (lf 106114751783057) (lf 1712209) (lf 1974479)) (node (node (lf 954862087250813074) (lf 16912859260) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524816023607) (lf 12617996333166656897046) (lf 13872528070709319761976)) (node (node (lf 121506572230805) (lf 128657491050586) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472885) (lf 53332555817037) (lf 3211569)) (node (lf 2751782921) (lf 99135754527527676485877768) (lf 827491) (lf 3457383))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 102816619602099) (lf 132506252353681) (lf 132507057660081)) (node (node (lf 118207768879239) (lf 123157785346106) (lf 118207768879239) (lf 118207768879239)) (lf 106115288703129) (lf 48934106603545) (lf 14020102025498824769596)) (node (node (lf 10335993998) (lf 1966181) (lf 10335993998) (lf 10335993998)) (lf 96718788228421268288241696) (lf 123709890977997) (lf 3408193)) (node (lf 58827831861259) (lf 58829174300683) (lf 128108608643271) (lf 3506547)))) (node (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (lf 12684992683) (lf 7315628109) (lf 9150666052578913616040)) (node (node (lf 82209907429036952849072140) (lf 14630469667) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16443154611) (lf 133605092909203) (lf 2007157)) (node (node (lf 972861642219094152) (lf 13825065027) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399583387) (lf 136904298930389) (lf 3162371)) (node (lf 1384611) (lf 1876173) (lf 6510338135) (lf 3162451))) (node (node (node (lf 13745036271623) (lf 128652524994576) (lf 13745036271623) (lf 13745036271623)) (lf 11745452175) (lf 12322848423588720590862) (lf 68726792478765)) (node (node (lf 10134659219) (lf 1425475) (lf 10134659219) (lf 10134659219)) (lf 101717107859607) (lf 14832836821) (lf 139104933028021)) (node (node (lf 12550627475) (lf 123159664394326) (lf 12550627475) (lf 12550627475)) (lf 68723839311917) (lf 12765570287405265141786) (lf 3375389)) (node (lf 100616656707719) (lf 118211393151111) (lf 15101296856) (lf 3244381))) (node (node (node (lf 10403029131) (lf 10201374744) (lf 10403029131) (lf 10403029131)) (lf 132503030833297) (lf 44535523123217) (lf 1925295)) (node (node (lf 47830433718291) (lf 117659958689846) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 119311441748119) (lf 136904835801273)) (node (node (lf 846763051944411276) (lf 138553095848026) (lf 846763051944411276) (lf 846763051944411276)) (lf 139100905971869) (lf 51133398294557) (lf 3359031)) (node (lf 7046897705) (lf 13490512009) (lf 1876195) (lf 3309929))) (node (node (node (lf 918828892453707914) (lf 123155772080156) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602810945683) (lf 63227757764691) (lf 64329148555347)) (node (node (lf 118209782145171) (lf 16107651130) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184537) (lf 48934106505241) (lf 139104664395965)) (node (node (lf 35736342732817) (lf 16644874360) (lf 35736342732817) (lf 35736342732817)) (lf 106115557171377) (lf 139103053766861) (lf 3547567)) (node (lf 96218878664843) (lf 129206509478091) (lf 127008828350631) (lf 3342709)))) (node (node (node (node (lf 79187223900077411688054791) (lf 85771570872336) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906250925) (lf 15906480331) (lf 1630362445917470794)) (node (node (lf 114908697059465) (lf 1876131) (lf 114908697059465) (lf 114908697059465)) (lf 12685058197) (lf 1089990970819895442) (lf 68727329415221)) (node (node (lf 1269787) (lf 117661569302606) (lf 1269787) (lf 1269787)) (lf 103366643826842) (lf 123709622395033) (lf 3350935)) (node (lf 1482921) (lf 47834058006599) (lf 6376054863) (lf 3408215))) (node (node (node (lf 92919001391241) (lf 138548129792016) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 14027448519) (lf 139104127639757)) (node (node (lf 12013723795) (lf 15033811040) (lf 12013723795) (lf 12013723795)) (lf 101167352135830) (lf 14832803989) (lf 9298276040562678857908)) (node (node (lf 14698373275) (lf 16107880534) (lf 14698373275) (lf 14698373275)) (lf 106115557187741) (lf 120410684874907) (lf 3227941)) (node (lf 127005875298439) (lf 1035945575462789254) (lf 1859683) (lf 3440993))) (node (node (node (lf 11476885643) (lf 16107372568) (lf 11476885643) (lf 11476885643)) (lf 132504104607889) (lf 132506252353743) (lf 1080992568866095278)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974297) (lf 972895731106496662) (lf 136904768684216)) (node (node (lf 8117414155484147122316) (lf 128657893703776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808193998979228) (lf 68725987057749) (lf 3522871)) (node (lf 12416589993) (lf 15638143177) (lf 1892455) (lf 3457387))) (node (node (node (lf 9731956875) (lf 16107405340) (lf 9731956875) (lf 9731956875)) (lf 133603213598867) (lf 63227757748243) (lf 1666395641519685682)) (node (node (lf 118209782145159) (lf 113262583201856) (lf 118209782145159) (lf 118209782145159)) (lf 9150418326558640242840) (lf 66526963769417) (lf 139104597278908)) (node (node (lf 53328528744465) (lf 133056342933606) (lf 53328528744465) (lf 53328528744465)) (lf 12953551024) (lf 139103322218701) (lf 3260741)) (node (lf 129205167055019) (lf 120410416439435) (lf 66527500755017) (lf 3449251))))) (node (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1053962173398212746) (lf 136904835915977)) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (lf 4094107701) (lf 120410953392339) (lf 133605898215603)) (node (node (lf 48932092911641) (lf 15369502784) (lf 48932092911641) (lf 48932092911641)) (lf 32439015923739) (lf 119311441764505) (lf 210015311609918)) (node (node (lf 417827) (lf 138554169589866) (lf 417827) (lf 417827)) (lf 680003) (lf 9298167940976811344076) (lf 3244363))) (node (node (node (lf 10134610055) (lf 105562780467216) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 15906611405) (lf 15906726091)) (node (node (lf 936845489248239752) (lf 1966243) (lf 936845489248239752) (lf 936845489248239752)) (lf 30239992635415) (lf 7852466261) (lf 112434676557187076642734132)) (node (node (lf 10537361547) (lf 126457662455886) (lf 10537361547) (lf 10537361547)) (lf 35738222026797) (lf 9150593986187708924056) (lf 3547567)) (node (lf 1026919682631073954) (lf 56630151012359) (lf 53332287299617) (lf 3178841))) (node (node (node (lf 900812294652502150) (lf 100065759117336) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030849709) (lf 13893197967) (lf 8855504637150434525356)) (node (node (lf 15944596496403) (lf 1966254) (lf 15944596496403) (lf 15944596496403)) (lf 31339772813337) (lf 52232775720983) (lf 13872528070710125199448)) (node (node (lf 85837127663781805736280084) (lf 14630559834) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021037) (lf 120410617757850) (lf 3260711)) (node (lf 1384489) (lf 5973352521) (lf 1053968771944571042) (lf 3309923))) (node (node (node (lf 112709673787531) (lf 11678220316) (lf 112709673787531) (lf 112709673787531)) (lf 63225610002451) (lf 132506252353737) (lf 16175145137)) (node (node (lf 12282175639) (lf 105565599039546) (lf 12282175639) (lf 12282175639)) (lf 101717107875993) (lf 1777753) (lf 68727329366109)) (node (node (lf 1261718) (lf 15436914790) (lf 1261718) (lf 1261718)) (lf 35738222010417) (lf 68725718491165) (lf 3522875)) (node (lf 15637749897) (lf 58829174317131) (lf 1612345848116068390) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 6241787981) (lf 136904835670185)) (node (node (lf 13892968591) (lf 13825064995) (lf 13892968591) (lf 13892968591)) (lf 12416622771) (lf 120410819158163) (lf 1099011914909499570)) (node (node (lf 101715094462601) (lf 133053792796736) (lf 101715094462601) (lf 101715094462601)) (lf 11584834533905444192282) (lf 136903762043081) (lf 8658034785)) (node (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (lf 1745097) (lf 9298154428528259072156) (lf 3457359))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 11879702671) (lf 44535523139655) (lf 1062978719843958954)) (node (node (lf 3422773267) (lf 12215238710) (lf 3422773267) (lf 3422773267)) (lf 11437260579116744491030) (lf 14832804051) (lf 139104664576213)) (node (node (lf 102814874558603) (lf 136353267253326) (lf 102814874558603) (lf 102814874558603)) (lf 68723570860061) (lf 12765570287955625001034) (lf 3375385)) (node (lf 10846928731713944436742) (lf 127008023060679) (lf 106390194929471083827036192) (lf 3473755))) (node (node (node (lf 5033287691) (lf 117657945423896) (lf 5033287691) (lf 5033287691)) (lf 132504104607919) (lf 53331750412365) (lf 1974447)) (node (node (lf 954862087519248530) (lf 102266795671606) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772715033) (lf 12617996333166656798742) (lf 136905641238745)) (node (node (lf 121506572230797) (lf 16107913306) (lf 121506572230797) (lf 121506572230797)) (lf 106115557073053) (lf 68725987057755) (lf 3162419)) (node (lf 7046766631) (lf 14027399367) (lf 860261) (lf 3506535))) (node (node (node (lf 112710479126669) (lf 113260167282716) (lf 112710479126669) (lf 112710479126669)) (lf 100617462112403) (lf 8855378520966094717072) (lf 132506789224625)) (node (node (lf 118209782161559) (lf 15369453626) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184565) (lf 53332287348809) (lf 14020102025498287898684)) (node (node (lf 18143888220177) (lf 1966309) (lf 18143888220177) (lf 18143888220177)) (lf 96718788228421268288176160) (lf 139103322218715) (lf 3440961)) (node (lf 10994520700901422022666) (lf 58829979607051) (lf 15638257863) (lf 3539315)))) (node (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 7315496973) (lf 1925227)) (node (node (lf 82209907429036952849072136) (lf 14631067738) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685090997) (lf 133605361344659) (lf 68727597867123)) (node (node (lf 972878684850667668) (lf 14630469699) (lf 972878684850667668) (lf 972878684850667668)) (lf 102816351084699) (lf 123709622493337) (lf 3187075)) (node (lf 1417379) (lf 1876181) (lf 6510338127) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 16107307024) (lf 40133852274697) (lf 40133852274697)) (lf 11745419407) (lf 12322848423038629232654) (lf 59930564993069)) (node (node (lf 10403094675) (lf 13825851470) (lf 10403094675) (lf 10403094675)) (lf 100617327796375) (lf 16443449557) (lf 9298276040563618513076)) (node (node (lf 14698111123) (lf 15369683030) (lf 14698111123) (lf 14698111123)) (lf 68723839311901) (lf 121510733439179) (lf 3522845)) (node (lf 127005875314855) (lf 127008023044231) (lf 15101296848) (lf 3318163))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 106114751733905) (lf 53331750412305) (lf 1892559)) (node (node (lf 47830433718279) (lf 119858981978166) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023593) (lf 119311441649815) (lf 136905574121688)) (node (node (lf 990878240020267148) (lf 15033213024) (lf 990878240020267148) (lf 990878240020267148)) (lf 139100905906333) (lf 68725718605901) (lf 3408183)) (node (lf 11879653543) (lf 14564335817) (lf 1908965) (lf 3342697))) (node (node (node (lf 1171471) (lf 15369207836) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 63228026200147) (lf 64329148424243)) (node (node (lf 12282159239) (lf 133053390143546) (lf 12282159239) (lf 12282159239)) (lf 136901614182553) (lf 66526426882073) (lf 139104127525053)) (node (node (lf 53328528777233) (lf 16913309820) (lf 53328528777233) (lf 53328528777233)) (lf 106115490054320) (lf 139103053766813) (lf 3178821)) (node (lf 102815948431499) (lf 129207314784459) (lf 15503777959) (lf 3252619)))) (node (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 13758980237) (lf 1630362445917470762)) (node (node (lf 792713258540826760) (lf 15435874339) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443220149) (lf 1744981) (lf 68727597867093)) (node (node (lf 50029725442067) (lf 119860592590926) (lf 50029725442067) (lf 50029725442067)) (lf 103366643761306) (lf 136904298930329) (lf 3416479)) (node (lf 1876137) (lf 56630151028807) (lf 1843297) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 114912858267791) (lf 139104127639725)) (node (node (lf 14161207443) (lf 1425509) (lf 14161207443) (lf 14161207443)) (lf 101167352037526) (lf 16443416725) (lf 2039929)) (node (node (lf 120409073868947) (lf 133055269191766) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 120960977617098) (lf 3260709)) (node (lf 6715398561535624495238) (lf 1646665) (lf 63229100089443) (lf 3490145))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 8855234388183685070992) (lf 123709085573265) (lf 16175177961)) (node (node (lf 10268893331) (lf 128655075131446) (lf 10268893331) (lf 10268893331)) (lf 136901614297269) (lf 118761685926038) (lf 1121530463204868280)) (node (node (lf 990895282651824268) (lf 16107962464) (lf 990895282651824268) (lf 990895282651824268)) (lf 4362592315) (lf 53332555767837) (lf 3359035)) (node (lf 11879653513) (lf 14564270217) (lf 57731273482311) (lf 3244397))) (node (node (node (lf 9731956871) (lf 136349911810076) (lf 9731956871) (lf 9731956871)) (lf 6863008549520194945170) (lf 63228026183699) (lf 1666395090623021106)) (node (node (lf 7896026202252887867526) (lf 117660629778496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9150449853405299277976) (lf 66526963769369) (lf 139104060407996)) (node (node (lf 53330676293657) (lf 136354877866086) (lf 53330676293657) (lf 53330676293657)) (lf 12953518256) (lf 123709890863261) (lf 3293509)) (node (lf 129205167022219) (lf 129207314768011) (lf 66527500754985) (lf 3506553))))) (node (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 1679437) (lf 136904835915945)) (node (node (lf 13892706443) (lf 12483584058) (lf 13892706443) (lf 13892706443)) (lf 3825639445) (lf 133605092925651) (lf 134156727894226)) (node (node (lf 84628054252200188107210772) (lf 126456722931776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11584834534455804051498) (lf 123709622509769) (lf 8658067577)) (node (node (lf 811043) (lf 16242311282) (lf 811043) (lf 811043)) (lf 811075) (lf 8265136760400524181660) (lf 3359055))) (node (node (node (lf 11208351879) (lf 113259361976336) (lf 11208351879) (lf 11208351879)) (lf 11879702699) (lf 14832738445) (lf 15906726059)) (node (node (lf 1204243) (lf 16241680498) (lf 1204243) (lf 1204243)) (lf 11437260579666835947558) (lf 5973385237) (lf 139104933028083)) (node (node (lf 12550643867) (lf 128656685744206) (lf 12550643867) (lf 12550643867)) (lf 35738222026781) (lf 1794139) (lf 3383707)) (node (lf 1368103) (lf 98531217821732469624815622) (lf 106390194929471084095537232) (lf 3359067))) (node (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (lf 106114751783081) (lf 13893165199) (lf 1974507)) (node (node (lf 46731190542357) (lf 16241770610) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558569) (lf 52232641470487) (lf 13872528070710125199416)) (node (node (lf 85837127663781805736280076) (lf 15369715802) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100906021021) (lf 1810525) (lf 3244331)) (node (lf 3288670247) (lf 7047094345) (lf 1089997568963535010) (lf 3408231))) (node (node (node (lf 95118293049483) (lf 100066027552796) (lf 95118293049483) (lf 95118293049483)) (lf 92487031301390908245950482) (lf 123709085524113) (lf 132507057856721)) (node (node (lf 14429659287) (lf 113262180548666) (lf 14429659287) (lf 14429659287)) (lf 136901614297257) (lf 53332287348821) (lf 14020102025498824900700)) (node (node (lf 1261710) (lf 15704342629) (lf 1261710) (lf 1261710)) (lf 35738222010401) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 1400875) (lf 58829979639883) (lf 1612345298024710182) (lf 3391859)))) (node (node (node (node (lf 89070240874630) (lf 3408255) (lf 89070240874630) (lf 89070240874630)) (lf 7315267629) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 7600842263877932630150) (lf 13825761358) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685058227) (lf 133605361377491) (lf 1099011914909499570)) (node (node (lf 119309428007061) (lf 136352327729216) (lf 119309428007061) (lf 119309428007061)) (lf 103916399648939) (lf 119311441666201) (lf 8658034753)) (node (lf 1859747) (lf 1876169) (lf 9298167940976408625308) (lf 3490127))) (node (node (node (lf 13356032135) (lf 15369109520) (lf 13356032135) (lf 13356032135)) (lf 96218744414351) (lf 12322848423588720623686) (lf 1941613)) (node (node (lf 5570256915) (lf 12483674170) (lf 5570256915) (lf 5570256915)) (lf 101717107957927) (lf 16443416787) (lf 139104664576181)) (node (node (lf 120407060603019) (lf 138552290541646) (lf 120407060603019) (lf 120407060603019)) (lf 68723839311925) (lf 12765570287955625000986) (lf 3490073)) (node (lf 100617059377319) (lf 118210990497927) (lf 123709890961617) (lf 3490139))) (node (node (node (lf 2885902347) (lf 119856968712216) (lf 2885902347) (lf 2885902347)) (lf 106114751766673) (lf 44535523155985) (lf 1925351)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 12617996332616565440534) (lf 136905641238713)) (node (node (lf 121508719730843) (lf 133055537627226) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472877) (lf 53332555816989) (lf 3277107)) (node (lf 3825606697) (lf 14564270279) (lf 893029) (lf 3211625))) (node (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (lf 133602945179827) (lf 1728595) (lf 1085497268139327664)) (node (node (lf 12282159251) (lf 126456320278586) (lf 12282159251) (lf 12282159251)) (lf 106115288604825) (lf 66526963769431) (lf 139104664527069)) (node (node (lf 35736342732825) (lf 16242221170) (lf 35736342732825) (lf 35736342732825)) (lf 96718788228421268019740704) (lf 123709890977949) (lf 3506497)) (node (lf 10994736873683535806474) (lf 99740291233316286277107722) (lf 15504007367) (lf 3277173)))) (node (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 14027432139) (lf 59930565173323)) (node (node (lf 114908697059469) (lf 15033172003) (lf 114908697059469) (lf 114908697059469)) (lf 12416622741) (lf 981902380739747986) (lf 66528306159701)) (node (node (lf 972878684850667656) (lf 15704342595) (lf 972878684850667656) (lf 972878684850667656)) (lf 846779546229620890) (lf 136903762026649) (lf 3293443)) (node (lf 1482915) (lf 125358554317000) (lf 6376087639) (lf 3342675))) (node (node (node (lf 84122371432583) (lf 133050571571216) (lf 84122371432583) (lf 84122371432583)) (lf 792729753094504590) (lf 114912858300615) (lf 13429788191944442740780)) (node (node (lf 12013707411) (lf 14362722390) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 14564368533) (lf 9150688575524852891828)) (node (node (lf 12550627467) (lf 126458199326806) (lf 12550627467) (lf 12550627467)) (lf 106115557187765) (lf 121510733439131) (lf 3178789)) (node (lf 100617059360903) (lf 963883583378350214) (lf 15101264080) (lf 3375457))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 132504104607913) (lf 123709085573325) (lf 1892527)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 118211661586583) (lf 136905574121656)) (node (node (lf 990895282651873428) (lf 15369764960) (lf 990895282651873428) (lf 990895282651873428)) (lf 7084401006900703232156) (lf 51133398229021) (lf 3424567)) (node (lf 12416524455) (lf 15638077641) (lf 1941733) (lf 3359083))) (node (node (node (lf 43431850270731) (lf 126454307012636) (lf 43431850270731) (lf 43431850270731)) (lf 133603213631667) (lf 63228026216531) (lf 1666395641519816786)) (node (node (lf 14429642887) (lf 136351925076026) (lf 14429642887) (lf 14429642887)) (lf 7084382990303170461848) (lf 66526963769429) (lf 139104597410012)) (node (node (lf 53330676293661) (lf 128658296356966) (lf 53330676293661) (lf 53330676293661)) (lf 106115490054320) (lf 139103322218709) (lf 3195205)) (node (lf 129205167038635) (lf 120410282221707) (lf 1044962122311188646) (lf 3375481)))) (node (node (node (node (lf 10134560903) (lf 11678122000) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 14832771277) (lf 1630362445917274154)) (node (node (lf 936828446616682632) (lf 15436374118) (lf 936828446616682632) (lf 936828446616682632)) (lf 1499191) (lf 5973385299) (lf 68727597867061)) (node (node (lf 50031738724379) (lf 123159127523406) (lf 50031738724379) (lf 50031738724379)) (lf 102816283967642) (lf 9150593986187843240136) (lf 3449251)) (node (lf 1482925) (lf 56630687899719) (lf 53332555800657) (lf 3473751))) (node (node (node (lf 110512261177481) (lf 10200834072) (lf 110512261177481) (lf 110512261177481)) (lf 1369121227708629008) (lf 14027448463) (lf 139104396091597)) (node (node (lf 12013756563) (lf 1876142) (lf 12013756563) (lf 12013756563)) (lf 100617260679318) (lf 9003002018649834406036) (lf 70926621122665)) (node (node (lf 120409073868939) (lf 136353804124246) (lf 120409073868939) (lf 120409073868939)) (lf 103916399665309) (lf 990912328639266970) (lf 3309861)) (node (lf 8486285992611741450374) (lf 5973286983) (lf 106994141352965631956762658) (lf 3514795))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 132506252353741) (lf 16175177937)) (node (node (lf 100615582834835) (lf 16107618358) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 972895731106496662) (lf 2072701)) (node (node (lf 10403111055) (lf 133055940280416) (lf 10403111055) (lf 10403111055)) (lf 4362592311) (lf 68725987057741) (lf 3391803)) (node (lf 15637815465) (lf 15638012041) (lf 56631493189671) (lf 3342701))) (node (node (node (lf 96216999387271) (lf 138548935098396) (lf 96216999387271) (lf 96216999387271)) (lf 8929043885775664726162) (lf 102157552558725185994768402) (lf 134706483716307)) (node (node (lf 1253401) (lf 119859653066816) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 103972048137830297449857048) (lf 1056863)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 106115490054320) (lf 139103322218653) (lf 3342661)) (node (lf 8633913991695816810658) (lf 981897982156300426) (lf 13282128667113555558440) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13724c7c48f09b1 0xe5a4c8c2bb0d06 0x20343b4499387aa 0x257427e885a932b) (w 0x1c943b849979312 0x266608d831a8ee3 0x1db44cdc7fb0ff1 0x267628783968edb)) (q (w 0x1eea4cfc35f1159 0x16b44d0c7f90ff6 0x202c38249a38d92 0x20343fb49a58e4e) (w 0x26a6406880a934f 0x16b44d5c7050f6e 0x1d76406875c935b 0x6443be87b50e7d))) (q (q (w 0x1f2a4d8c389135f 0x1f2e2f387218e42 0x1fda4d9c1d70575 0x269c3a949a99352) (w 0x26d61fc853c934f 0x264a4dbc2c10575 0x153c43d49b9882e 0x205438249bb929a)) (q (w 0x26fe193887a937b 0x13824e0c0e302d1 0xd7c46649c381d6 0xd7445749c586ba) (w 0x63413d800e938f 0x1cdc3ff874c9393 0x5aa3a6c19104ce 0xb2c15349cb81f2)))) (q (q (q (w 0x273e14c86ba939b 0x27461e683d509c1 0x9f24e9c3211331 0x85437c49d5851a) (w 0x1d743b449d78426 0x24042b6891093b3 0x12ac4dc49db91fe 0x150c2a085b30b6a)) (q (w 0x277e17581a493bb 0x1ee24f0c51b0b6d 0x5a23dcc805100e 0x39c0b249e381ce) (w 0x246a4f3c8b713cb 0x5940b380e7011a 0x27ae046816693d3 0x3a4f6c891001d))) (q (q (w 0x22b444289ef810a 0x22ac4f788ca93e3 0x27d6393880293e7 0x1ef24fbc35d06d9) (w 0x27e63b787bd8f7e 0xdf23c6c7e30f19 0x11942db49fb84ae 0x1e3e3df878e93fb)) (q (w 0x1daa3abc71f0ead 0x1e9a3b5c805100e 0x27fe3db87a7901a 0x23aa500c8070ebd) (w 0x258a501c8e50e22 0x1c4447f4a058e16 0x22540074a079286 0x28263d38802912b))))) (q (q (q (q (w 0x3a505c8ab001d 0x22640074a0d9116 0x283e443800e9133 0xd62508c123024a) (w 0x284e1bc837d042e 0x15dc50ac459072d 0x285e2d985b70af6 0x1c1250ac56b1429)) (q (w 0x115c2da48119022 0x14541cb857b1433 0xe5a50dca170a36 0xdea50ec57b0aee) (w 0x287e1a786fd0436 0x23ea4efc2ef13bd 0x14144ce4a2187f6 0x16642cd8930933b))) (q (q (w 0x28962b689dc9447 0x175c2ec83570df1 0x24ca513c1a10346 0x23f2514c5950b36) (w 0x22c2515c9010b26 0x28be47d8a2d8cb2 0x23ec518c457072d 0x226c0074a33920a)) (q (w 0x3a51bc397146b 0x1d4a51cc1350272 0x1db43644a3b901a 0x28ee51d87688edb) (w 0x1bda3acc7230eb1 0x26e451ec5d70bb2 0x28fe2b685b50a7a 0x1e623cec7fb0f39)))) (q (q (q (w 0x108437b4799901a 0x290e1cb86b71483 0x442522c885001d 0x1e2a523c2e101ca) (w 0x9041bd4a498f3a 0xe5a526c34f1497 0x13bc4704a4f8ae6 0x1eda528c8d711a6)) (q (w 0x201c4024a538f32 0x295e043816694ab 0x22ba52cc2410349 0x221c47689df0482) (w 0x24d444881a493bf 0x296e3ba83889123 0x29762eb85d90df1 0x22ae4ba88ab0349))) (q (q (w 0x1d0252fc34f06f5 0x26ba38dc1910e36 0x59a143c389050e 0x26be4588741810a) (w 0x4cc530c0dd02c9 0x299635386d894c7 0x1a2252cc24714b1 0x29a62e98a678bb2)) (q (w 0xc7a535c33d0635 0x298c0074a6d80ae 0x5aa442c8cd110a 0x21c5064a6f8276) (w 0x21c04288b494e3 0x6240c682be94e7 0x4dc099889494eb 0x2140b54a778276)))))) (q (q (q (q (q (w 0x23ea53dc13714f3 0x2344584a7194e2 0x28341af8a4494fb 0x3a53fc1370266) (w 0x5aa540c1370266 0x2fc0074a83811a 0x5a40b282bb00aa 0x9341bb4a8581f2)) (q (w 0x2a265008754950f 0x27ba545c6a70d11 0x27be0b2816701e2 0x1e1a546c13502c9) (w 0x10cc3c3c7b7101a 0x2a3e40387a8901b 0x2a4e2978a918f36 0x2a563858707121d))) (q (q (w 0x2a5e497845b1315 0x243a54cc6a70da9 0x258254dc9010e1a 0x2a6e54d87110e1e) (w 0xdea54ec4190b69 0x2a861a78a9f84a2 0x2a8e0c4818d0571 0xa6c25d81510199)) (q (w 0x8ac14782b882a3 0x54252ccaa314b2 0x45c2d981518166 0x5240664aa38232) (w 0x59425b829b016a 0xde40728a471546 0xfec29e4a4785c2 0x25ec23b89489547)))) (q (q (q (w 0xca4193887e954b 0xdb44ca880a954f 0xc9c43b480b8e0a 0x11dc4864aa991de) (w 0xcd44654aab91fe 0x220c0074aad90ca 0x2ac653a800e955f 0x2d425d814b0199)) (q (w 0x223e447800e9567 0x1a1a55ac5bd12b5 0x137255bc5d30bb2 0x6fa55cc5050912) (w 0x1efc40a41bf8312 0x25743868988902b 0xcdc13583189577 0x17542ec86d6957b))) (q (q (w 0x22dc27788c8957f 0x258c2ac89429583 0x67c17d4ac390e6 0x1fec3f44ac58332) (w 0x1f5a3b0c7610fd3 0x10023ebc36b132a 0x26562a085450832 0x2b1e44780891169)) (q (w 0x1d523b5c76b06d5 0x27d43f24ac9900e 0xa541ac49f58dd6 0x1bac38f88089597) (w 0x3c4007471f8ff2 0xa5418d47f981ee 0x4ec0b34809851a 0xdac4ec8308959b))))) (q (q (q (q (w 0x247c2cc894293b3 0x2b463ff8712959f 0x2b4e0c880010e6e 0xaa256ac8070fcd) (w 0x1fdc3aa86c9098a 0x1f943f387270e3a 0x1b22262c7030dfe 0x131c26182a9134e)) (q (w 0x1c0c37f84c50cf6 0x1f9c40387c68987 0x442262c67d0bce 0xf7402144c78132) (w 0x1c5438980008fcf 0x1c5634a867a8e27 0x80a4d3c1351131 0xb2c42f4ad78422))) (q (q (w 0xd641bb4ad98592 0x22b416588b095b7 0x2b7e09d854095bb 0x2b3c2c885951239) (w 0x1c963928764959f 0x171a3b2c0cf02d5 0x23ea2e3c18f0ba6 0x1d744014ae18652)) (q (w 0x2b8e04581688ebb 0x2b9613186950985 0x2b9e48f85931235 0x2762574c6930ded) (w 0x276638186ff064e 0x2bae34983210df5 0x293a576c6390ded 0x28a45734a4f8ae2)))) (q (q (q (w 0x4f424885449453 0x2bbe05e816495cf 0xaa2578c4b50d6d 0x2ba251dc36b1476) (w 0xc72579c6770c5e 0x4f42a04af58a6e 0x1f6e3f187da95ef 0x1bf437b829d0d6d)) (q (w 0x2be613183088fc7 0x223a3ecc8070fb1 0x126257dc8990b2a 0xb7c1bb4afd895e) (w 0x19ae335864495ff 0x1e4a580c4b90df9 0x2c0e3ba87938ffe 0x2852582c695125d))) (q (q (w 0x16cc2db8a158ad2 0x22c0468aae960f 0x2c2e19e86fa9613 0x150c06081391419) (w 0x166c5174b0d8a7a 0x1aec3444b0f91fa 0x2c4e167890e9623 0x2c5632c86550385)) (q (w 0x13741d48501072d 0xf3c1dc4b1789c6 0x2c6e27184dd1633 0x23fc07c8a3902c9) (w 0xea42704b1d8b32 0x10dc27043a98a0e 0xe5c25584ad0b62 0x16d221bc3a9162e))))))) (q (q (q (q (q (q (w 0x14ec0b54b1f9372 0x2c8e0db88b09643 0x22c2592c48f0a89 0x2c72593ca0d010a) (w 0x2c765918b0f1116 0x6fa3e4c7fb0f91 0x2c7451749b39366 0x23ec22c8a32963b)) (q (w 0x2c8e2b583969467 0x21aa594c56b0a79 0x15a429e4b2b865a 0x2cbe32c81c2965b) (w 0x140444584d90762 0x2c3c58e842b1466 0xac01784da9663 0x2c3c51985011662))) (q (q (w 0xbc27144db8856 0x12cc1cb4b318056 0x2cc451c85449667 0x24042c88b3591fe) (w 0x136e587888b09b6 0x195458e888b165d 0x9c0178448966f 0x136e26d8b371673)) (q (w 0x136c47d85991669 0x29c226dcb0f1116 0x1382538c8fb0116 0x2c540158b35805e) (w 0x140447f859911f6 0x2c74587888b090a 0x2ce45974b3789b6 0x222c47d8a330caa)))) (q (q (q (w 0x27ba597cb37163a 0x23fc44588b11472 0x2ce65878b2f0b32 0x1a5419086fb1221) (w 0x1d7c36483090d26 0x1d54393871d0fee 0x239413182a70ea6 0x15ac2a1811b0276)) (q (w 0x21244878397059e 0x139428585090a0e 0x69c48287030dfe 0x243459b8b1d119e) (w 0x2cbc2cc88ff091e 0xbc2708b0f09b6 0x136e5878b390056 0x136c4808595145d))) (q (q (w 0x1a5436a890e89b7 0x1934485471d8d26 0x222c2fa81c30ebf 0x138a0e1c02f163a) (w 0x70c587849101e2 0x2c5658a88fa965f 0x2c7459788ff0b32 0x4d40b54b2f801e)) (q (w 0x2cbe4458b2e966f 0x141c26c853513b9 0x16542cc890111fe 0x2cbc02e81c3120a) (w 0x222c58a8b0f09b6 0x288447f4b39963a 0x1362510c5910b2a 0xfdc1cb84850a02))))) (q (q (q (q (w 0x2c3c482859911fe 0x28844808b390386 0x222c58a84db165e 0x2c8459841c3963a) (w 0x166447f802b004e 0x136c0e18a2d11f6 0x12d41cb41c3961e 0x30427188fc89b7)) (q (w 0x288647f81410b2e 0xfd447d859911fd 0x141c1cb43f387e6 0x23f426e8b158a02) (w 0x16542cd853b1202 0x17448288fb07fe 0x23f421b89008a77 0xfe447f85970b22))) (q (q (w 0xfce48283f30a76 0xfcc02e86590801 0x242c32688b0886f 0x2c762da89008a77) (w 0x105c20c88fb0b2a 0xfc42208a209643 0x22c2220c05d1642 0x2c7221bc441086e)) (q (w 0x100c2c88419082e 0xfcc02e812911fe 0x17409d84048883 0xfcc2208437145a) (w 0x14641cb43f382d6 0x110656487a8886f 0x29c23d4ca7d07e5 0x28862c888ff0922)))) (q (q (q (w 0x22c2516c19905f9 0x12445068ac98112 0x23fc1f9805909c6 0x23ec2cd88fd0b32) (w 0x10642a04b1d8f52 0x124426e8b151643 0x2c740148a39001e 0xfcc02c888b120a)) (q (w 0x166447f85951202 0x1ea447d859b11fa 0x1ea658a84e087e7 0x5a41f98ac91619) (w 0x112422b87a89593 0x16444808a7d161b 0x24141f9859711fa 0x2b2447f859911f6))) (q (q (w 0x2c7625683969593 0x240447f856b0f51 0x241451785950b32 0x29f422447a99592) (w 0x23ec47f85691466 0x23f4515859b0b2e 0x1ea61f98ac90f52 0x1b5436d82990d71)) (q (w 0x30c02b800e9467 0x5ac18d831d0052 0xcb4472813b0a8a 0x29c253ec88b0642) (w 0x12540b588fd0b36 0x23ea538c537091e 0x28e447e83ab0b36 0xfcc445854509ba)))))) (q (q (q (q (q (w 0x3a1d5c7a9079e 0x98c24888e514da 0x97c15f88cf11fa 0x200c39387e50cf6) (w 0x1c7447d86eb0b36 0x5ac4868029088e 0xeac237853714e2 0xe5c1e783d114fa)) (q (w 0x15bc2b4856b10d6 0x241437f854713b6 0x1ea41f981c31116 0x2c3a0e1c8ff0b3a) (w 0x70c2d8853d09a2 0x70e47f87a907e6 0x2c8a1d5c3f30a79 0x1664517471d8ad2))) (q (q (w 0x1b220e1c1c30fcb 0x10ec47d4a7189ea 0x8da53ec7a90386 0x117c4854ac98426) (w 0x24141d58485072e 0x23fc3d481c3079a 0x29f42cd88fd0b32 0x29f621e81688757)) (q (w 0x15a447f859911f6 0xf341d5841f072e 0x70e3d489050386 0x28e40b58a210a89) (w 0x23fc1f9888b0766 0x24042ca88fb0b22 0x70e0e18a2b0f52 0x24221d5c13914ad)))) (q (q (q (w 0x19ea1d9c9070b7a 0x1bfc131832d13ea 0x1fe409c89ae87e7 0x1fe20e1c1c31116) (w 0x2bcc30d47a99116 0x70c3f288fe9117 0x1f9614682f68387 0x1b5436c81e30c1d)) (q (w 0x27d60ef86da935f 0x11220e1c1c3161d 0x288651c815f005a 0x116432c88bf072d) (w 0x15ac2a28a211457 0x116451b4a218a7a 0x14f40af856b0892 0x11645184af38a8a))) (q (q (w 0x28dc1e78af29463 0x28c42da85b70ad6 0x1c005800d1136 0x2aba510cb2d1442) (w 0x22c0468087026a 0x2886510816902ca 0x2bce22e80830891 0x2c3e44a859713d9)) (q (w 0x3a596c9b3057d 0x196455748419082 0x3c444a8599111e 0x176413e8688965f) (w 0xe5c24d81a30ba6 0x16cc22c8457095a 0x135e26b84d30892 0x16dc21dc43b09b1))))) (q (q (q (q (w 0x2cee45f8a309673 0x2ce426a85010892 0x59c02e8a8109ae 0x3c407c8659010e) (w 0x16644a344d78016 0x16644a64b3d9246 0xdf414a837a967f 0x66c0cf825d1683)) (q (w 0x2cfe59f89289687 0x2cfa5a2c5991171 0x135c59e839708be 0x2d1e2838b2f0a02) (w 0x28412a8045013d 0x193445c4b4980f6 0x2d362cc894d1697 0xe240008ad10ee9))) (q (q (w 0x31401a80330eeb 0x5b40838109018e 0x1a54345892a806b 0xaa4364825f0d26) (w 0x1c9c39187530ffa 0xb3c01a872d0e5e 0x209c496886d125e 0x244c49088d11096)) (q (w 0x109c5a48b4d111a 0x2d1c2da8a1d0afa 0x14042838397080e 0x1c0c37f84e50a12) (w 0x11c07380f9019e 0x31659784d7167a 0x195c063cb451169 0x16dc26c83cd0772)))) (q (q (q (w 0x31659784d7018a 0x275413e828f06f1 0x195c32985c4820f 0x41c34488b90e47) (w 0xa7435d47278b32 0x76c0d2472d8de6 0xdec1bc8ac50532 0x1af4393872f8e5a)) (q (w 0x19c1a681528e4f 0x163406581a5024a 0x1b6c35386ab05e2 0x25423a9c00b0daa) (w 0x1a223fec92d0b32 0x974146888d8e46 0xde40ed8ac505f6 0xa3c446491386f6))) (q (q (w 0x41c344488d9686 0x24864f787231502 0x27be19e833b0b19 0x24844f787271169) (w 0x1d4c3fe872f1226 0xe5c23383d708ca 0x16cc256841f0936 0x2cf406284d30b6e)) (q (w 0x3c4597800b09ae 0x16ca062c0f901ce 0x1c9e26e84d7895a 0x3a397cb15072e) (w 0xbec06087538326 0xdf41bd84e3052a 0x142c32b822d0772 0x107c23085b3011e)))))))) (q (q (q (q (q (q (q (w 0x10fc4e88b3d0e5e 0x64c490472f80aa 0xbec4e780c10936 0xdf41bd84e3052a) (w 0x59432b822d0772 0x22542cc888e8327 0x28740c980c69227 0x142c2da84b3167a)) (q (w 0x59439785b70a0e 0x2aba0c9c0c502d2 0x196422384e30182 0x5a40b280550326) (w 0x8d40df4193818a 0xb7c27182bf0bea 0x29d454280c1017e 0x5a40b280551562))) (q (q (w 0x111c06089128e5f 0x64c28484e109ba 0x5a40b280550e5e 0x8b41bd40c5818a) (w 0x5a404783590327 0x134c28484611486 0x16cc58a83d51462 0x6540cb889b0b6a)) (q (w 0x4ec0948a390a6e 0x1cbe242848f0272 0x1a5418f83f3110d 0x63445388631152) (w 0x3c5228a0b0316 0xde40ed82fa87e7 0x85c1be488786f6 0x24864438359158a)))) (q (q (q (w 0x2d0c53ac465072d 0xc7c4904a818346 0x1ec02b8a8104fe 0x59c1f9800b010a) (w 0x1b542ec8a3287e7 0x17541eb8396950b 0x15b42b583f3150a 0x16dc2d985470ade)) (q (w 0x59407c80e709a6 0x123c24284910e5e 0x59a1f9c0c508de 0x4e4236872f80f6) (w 0xf341dc8a370c92 0x16dc26c8b3901e2 0x2b462b5856909ba 0x5940b380590ff1))) (q (q (w 0x2c5444d8a390a8a 0x3141f9856b15a2 0xf542808a3695a3 0x16cc20b805d026a) (w 0x2b4429e85410b6a 0xafa062c0c507e6 0x28f41f9c9210502 0x142c2848b151502)) (q (w 0x2d0c52183f29243 0x16d4490839308be 0x4ec094848f0a6e 0x142c28484ab02ca) (w 0x166446843f38a0e 0x1664427492191aa 0xfcc0634a439096 0x224013807d09c6))))) (q (q (q (q (w 0xa42708005000e 0x31407b81690116 0xfce13b82be818b 0x2a062db841f0b65) (w 0x2b461c583910a46 0x288c48e85971235 0x100c21c8a9c9447 0x196445b4a9d8ca2)) (q (w 0x22e2597c0c51446 0x288c59785970cb2 0x2e40b44b2f818a 0x248a5a3c167168b) (w 0x22da49ac9350b36 0x194c5a4c8b50b36 0x150420c84450802 0x5940b380bd0a8a))) (q (q (w 0x2cbc0628009026a 0x16d44dc85b2969b 0x223c2cd89ec969f 0x2d4e13b831e96a3) (w 0x223a5aac3390639 0x594012859b14e6 0x85c1bc4b57969a 0x21445b4b5986fa)) (q (w 0x5940128b5713da 0x19ba5abc0c5169a 0x22445b4b5b8472 0x4e45a680c513da) (w 0x2b1a5aecb2f16ae 0x4e45a68b5d0b36 0x16ca563cb2f16ae 0x1bda5abc5b507aa)))) (q (q (q (w 0x197c1cb8b5d896a 0x12ac29e465f88be 0x226c28c8b1096bf 0x3c51b818d031e) (w 0x12ac24c856d0ad6 0x2d0c51085b50b6e 0x111421f80870116 0x2b1c32c864b0106)) (q (w 0x10fe5a68b2f018a 0x226e29c85371441 0x10e451084ab1675 0x196444d85b50b66) (w 0x10fe597843f02ce 0x20a6414859b104d 0x226e49d859b1251 0x226a510c7250611))) (q (q (w 0x10fc51bcb490c9a 0x192c5a440c5818a 0x192c45a443f918a 0x22dc2cb88b8958f) (w 0x1bcc14e835a9623 0x17162e985c4965f 0xfe0ce803f072d 0x151459280bd01f9)) (q (w 0x1c2438889109677 0xede1e783b6969b 0x16262c483910b15 0x270a2c5c08702d1) (w 0x12e43434b61933a 0x2d962b686fa96c7 0x2d9e306850d0da9 0x2da636a81e30db1)))))) (q (q (q (q (q (w 0x2dae27183cf09b9 0x15125b6c6fb1195 0x9dc3484b219642 0x2dc623085b496df) (w 0x26a638289a90d91 0x26ac2d44b738d2a 0x2dde547880e96eb 0xaa25bcc7050a5a)) (q (w 0x11dc131852f0882 0xfa43ba444186c2 0x142426e4b7b87c6 0x14f402e840096fb) (w 0xcd41b54b7f8a82 0x1a0c35b4b818e16 0x1db41b54b838526 0x4ec18d476d8e1e))) (q (q (w 0x1884182867c970b 0x1514315831e970f 0xf4c022462b8276 0x294c2d640238046) (w 0x11c43ba4a53899a 0x14541cb4b8988f2 0x144c21b4b8b8a36 0x29d622f8a74886f)) (q (w 0x2e362d483670d91 0x2e3e149829d0631 0x294050801d0089 0x2e4e1d884e29723) (w 0x1baa5cac54d0a61 0x2e362778695171a 0x2e5e29789ff0b51 0x1ebc33b87bf0fd5)))) (q (q (q (w 0x2e6e13b86889733 0x5825cec12902cd 0x1e1c2174b9f80f6 0x1d643d04ba18b5a) (w 0x2e8e2a788648eb3 0x16b25d2c1fd16a5 0x13f42d44ba788a2 0x2eae0ea81be9753)) (q (w 0x1e825d6c35106f1 0x1c1240ac705102a 0xee426f4baf901e 0x2ece2b08b749763) (w 0x153c465834710c9 0x15345b68bb58a9a 0x210c0678114976f 0x2eee2a68b749773))) (q (q (w 0xde25dbc547176d 0x201c4074bbd8676 0x1b9c402c705100a 0x1dfe3bf8388900f) (w 0x210a407c1151085 0x43404e4bbf81da 0x2f06043816a821b 0x16ca3d0c7bf0f41)) (q (w 0x2f1625a8bc38972 0x205a5e3c44b085d 0x1c141868bc98e4a 0x28e64418a38861b) (w 0x1d6a5e5c7711701 0xaa440b875b8ee6 0x35c1678bcd8e0a 0x2f461968864979f))))) (q (q (q (q (w 0x2f4e26c802d09b9 0x271c5eac17d16e9 0x2f66196830897af 0x22ba5edc99f1161) (w 0x2f76190832d0632 0xdda5efc4e50b65 0xee426c4be184ae 0x2f962728be397a6)) (q (w 0x26ba5f3c2e70db5 0x14242d84be98a12 0x2fb601581be97d7 0x2fb25f7c2b90576) (w 0x2fb615c82bb0336 0x23125f8c9ff0b55 0x10842d84bf38c8e 0x4ec4574bf5884a))) (q (q (w 0x2fe621085b497ef 0xae226bc4ab09ad 0x1de41c44bfb85be 0x2ff614e831a8ef3) (w 0x1bda5ffc6030da9 0x220c3fc4c018d4e 0x2fde1b08bf69807 0xaea602c9c71161)) (q (w 0x33c0b44c078da2 0x302e2a385b29813 0x183a594c3f51651 0x303636d81d983b2) (w 0x26bc607c6930dd5 0x304e22585b49823 0x1a1a3bec77d0711 0xa4c35d4c158b76)))) (q (q (q (w 0x180260bc6870d22 0x30662f085e7039a 0x210a60dc50917c5 0x139427e84dd01c2) (w 0x48c03e800e983b 0x207c09287f902d2 0x5dc0bf89e710ca 0x16aa3fcc4c11106)) (q (w 0xe223c3c4310f0e 0x20342d648839606 0x145e28b86d8901b 0x15123d7c7bf0f5d) (w 0x2f2438247bf827e 0x2f261b088ae9607 0x32425f4c1f915a 0x12fe2808be28193))) (q (q (w 0x267a610c16f13b1 0x592611c9c704ee 0x2c0c1844c25817e 0x309e07c899e9607) (w 0x22c456e82d7177d 0x30a609d89c6977f 0x232a615c5770ded 0x151c2a68c2d8dee)) (q (w 0x30c612f8306985f 0x2dde3828b770a5d 0x16d4619c4b30b6d 0x30de19d831a986b) (w 0x2ec0b24c39824e 0x30f650e86f69877 0x59261fc3a1085d 0x592620c0bd0182))))))) (q (q (q (q (q (q (w 0x1540b44c438236 0xe5a623c165188b 0xe642194c499502 0x313618588ae9897) (w 0x1b62627c8150991 0x63c2e24c5185c6 0xa060c682808b8b 0x1ada0dec1890379)) (q (w 0x176435c46b78bb2 0x17260c785c88d73 0x7fa13fc18d04fd 0x62c10141ff8316) (w 0x8060c582008407 0x1ad20e0c1890381 0x63413e46b58bb2 0x273e2ec89ce84fb))) (q (q (w 0x191235dc5d90d75 0x175430746458bae 0x184e2ea86128c1f 0x2752308c5d50c21) (w 0x21c58449d5831a 0x2bc62ec8af09613 0x1c8a56bc18b15ad 0x17645c14723831e)) (q (w 0x1cb625c872c9707 0x17fa0f7c18303dd 0x174435145ff8b9a 0xe061c083a68d47) (w 0x18021d3c38307dd 0x174435243ef8b9a 0x1a862e886a08c03 0x99a134c18504d1)))) (q (q (q (w 0x6040d64267830a 0x18de2e78636835b 0x11fa241c3850905 0xe14240447f870a) (w 0x7b60c181ec8903 0x17022dfc1870b7d 0x38455c45c1830e 0x19ae2eb866a8d4b)) (q (w 0x273255cc5911729 0x63408349cd86be 0x6160c2874c820f 0x2dea3a6c59314a5) (w 0x16bc32f43838706 0x294e2ca8ba08cbf 0x2e225bdc5911775 0x16445cb4b89870a))) (q (q (w 0x22360cb888c972b 0x238bc7170001 0x1ca400d40018e32 0x1c6639b81908037) (w 0x642394c7390321 0x1cf40c847378e76 0x64639f81908e73 0xe2239dc7770711)) (q (w 0x1e0c1e543898ef6 0x1cf640b87048797 0xf2a382c8130e09 0x1dcc39843cb8ff6) (w 0x1cd63b987348e63 0x1f0a00dc7730035 0x2004394473f8ffe 0x1cee400873a8e53))))) (q (q (q (q (w 0x1cda3b9c7f50fa1 0x1fd43bc47378fea 0x1d163f087448eef 0xe2239cc7e10e71) (w 0x1ed438b43898fc2 0x1de63da877c8e2f 0x23a8c7670ea1 0x62400740018ece)) (q (w 0x65e0cb800e8313 0x3a0c7c18f001d 0x634007418b8316 0x6560ca800e831b) (w 0x3a3b3c89f001d 0x2294007477b914e 0x1e0e431800e8efb 0x3a3dac8a9001d))) (q (q (w 0x207400747c39142 0x1e00381a4801f 0x692005c00b0349 0xe1c2df400d801a) (w 0xe1e1c385c0834b 0xe1a0d2c5cb0349 0x174c2e443878b96 0x17062e987228b7f)) (q (w 0x1cb22e4c4af1705 0x108433547238bb2 0x1cb61b98a588cd7 0x2dea32fc4650cbd) (w 0x165c22047d18e12 0x1f8614e888c8883 0x22d43fac3e7187d 0x17145e286868ff7)))) (q (q (q (w 0x22fc1cb84d717e6 0x1ffe547878889af 0x2006225845b0ff5 0xd8445882e31159) (w 0x205e08f8bd89027 0x20761b080f91159 0x1a1a431c2b113a9 0x227e5f9888d8b8a)) (q (w 0x221a450c0c30d11 0x50413882770622 0x196c22f85b50afa 0x311c0b288b11612) (w 0x142c3448c2302d2 0x228424b8a8109a6 0x135c44f83910b8a 0x1c0c648a597e6))) (q (q (w 0x228424b48a78016 0x1424454c6871143 0x2fcc2e28a81114a 0x2312452c4d70722) (w 0x2dee2da8a5988be 0x117c29785470b69 0x1ebc0b288c50236 0x2a745864b83937a)) (q (w 0x166445a858b1612 0x30f22c5c8b9117e 0x2a76465857b17f2 0x1344269858b1705) (w 0x125c23788b91502 0xdaa586c3910186 0x2c343444b83864e 0x229426b8bf30b8a)))))) (q (q (q (q (q (w 0x115c3fd489f913e 0x21942be85b50896 0x2ebc3c68a01102e 0x2a3c5d747fb8e0a) (w 0x2c361f38b78914b 0x2a7645f87071539 0x22825bcca8109ad 0x2a744648b790a12)) (q (w 0xe442e2889f0d0e 0x196a44fcbf309ae 0x16d4450c45f08ae 0x22fc60b857b153b) (w 0x2fcc26b83910b8a 0x2e861bc88b0972f 0x2eee2fd85fd1361 0x5945e2c02501f9))) (q (q (w 0x9ec1888c3d82ce 0x2d641bc835904ee 0x147436888b10afa 0x2a046118a9d0a12) (w 0xdda61fc6a70d56 0x18cc30d46cf8d9e 0x1de45c4819107da 0xb140d585df073e)) (q (w 0xab426684710392 0x22b406b84cb179a 0x1f643d0875b04ee 0x2ebc4de873d115e) (w 0x22dc58888430ff6 0x2de427285090a3a 0x22f4348825f187e 0x23042e288811166)))) (q (q (q (w 0x230c45c84d7080e 0x2e5c35388cb17e6 0x3d45d541c9913e 0x22b41be82bb0572) (w 0x22bc4e383611162 0x15f45e886ea855b 0x16c10043ed8a8e 0xc6c18c819f0bbf)) (q (w 0x1fee50e87230d76 0x2e5e00280bd1659 0x28743fd89cf0559 0x8025d5c5b5117e) (w 0x2f4618f831b0426 0xab461fc0090182 0x2eac28486d1092e 0xe445f988a116f2))) (q (q (w 0x227c0e4868309ae 0x22864d28768855b 0x14ba3fdc8bf0ff5 0x200c54786eb13a6) (w 0x1fea4e9c9a5175e 0x16d4341839117e6 0x135c44f8a590392 0x1344269858a8ff7)) (q (w 0x200c4d28b110926 0x22fc50e88cb07da 0x29643fd88af0b6a 0x227c0e4869309ae) (w 0x22b21f6cb79055a 0x1e8426580d7172e 0x2c4424b8843137a 0xfb4284851d116e))))) (q (q (q (q (w 0x1a0c1568b7909ca 0x135c1c881c908de 0x117c2da41c9913e 0x1c1c46588c50af6) (w 0xfb626b82ad9192 0x19bc5ac8257114d 0x109454086cd0da2 0x9ec2da845f117e)) (q (w 0x1aac5f985c50d22 0x284a268c4d708be 0x22c42be8a810da2 0x13442da88cb0e16) (w 0x1c2c46288b108be 0xfb435586a71196 0x95c00643ed89ae 0x1b44337849716b2))) (q (q (w 0x109454086cd0a12 0x16d422f8391117e 0x1c2c46288b108be 0xab435586a71196) (w 0x135c44f81c907da 0xab60d382bc8393 0x4ec1f6c3f70a85 0x15ac5f98a9c89a3)) (q (w 0x10d20e4c1c909ae 0x12b45b144d79492 0x1a2425786908b17 0x227e54885328ff7) (w 0x724524c6491189 0x296610f86448393 0x2d666158a9d8df6 0x1dd25b1c1270635)))) (q (q (q (w 0x5525bcc3a30736 0x2eae092816700a2 0x1c615c34d06f5 0x31562dd861a98a7) (w 0x32a62bc0bd092d 0x5540ac80b30536 0x15f45b84c5982ca 0xce402b820098b7)) (q (w 0x31760b3831b063e 0x1e5a62fc8a106dd 0x1c5574c618002 0x944631c00b001a) (w 0xde41bd82ef05d6 0x11bc3454c65917e 0x31a6002814098cf 0x16d2635c07502d1))) (q (q (w 0x97c4db4c6d8af6 0x31be2b585b4936f 0x14f2638c12910c9 0x124c2714c73882e) (w 0x31de1da84e298eb 0x31e633b87e90f15 0x191c46185bd1002 0x231c5f188b708ee)) (q (w 0x22d42cc88c10392 0xe942194c7b88b6 0x1ffc2964c7d80f2 0x12b42598c7a98ff) (w 0x232c0e488c70d2a 0x22e446488c50aee 0x31ee45f83970ad2 0x30ce45f8c33072d))))))))) (q (q (q (q (q (q (q (q (w 0x14ba640c77106d5 0x2a442654a099412 0x191c4614c838a5e 0x292463d8c32990b) (w 0x14b43d787cc9867 0x31ee1f383a10bc2 0x192c46188b50b7a 0x306a643c4770c8e)) (q (w 0x321c45b8c1b8c96 0x72446386d50bf2 0x15a445c84ad0a8e 0x12cc4628bff1182) (w 0x30cc45f83970972 0xbb41788c62990f 0x306c5884c89917e 0x30cc4628bff190e))) (q (q (w 0x15a425c84ad0966 0x1baa5ffc8bf072e 0x2826196811f1412 0x204a40ec81d115d) (w 0x19ea409c8af138e 0x2ebc4e98ad504be 0x3d40778aae93a7 0x2efc16b880e9837)) (q (w 0x16ca407c8b10582 0x35c2654c3397fe 0x1c7e38f86c8990f 0x322e34a8559066a) (w 0x32361d1839b0705 0x31e2647c7790fa5 0x232c40085bd0d2a 0x192432f88c31182)))) (q (q (q (w 0x11dc45f85b50c8e 0x14040e488c7116e 0x2ffc45f83971866 0x2302400c8c51192) (w 0x32461d08c798c92 0x19245f14c938992 0x186c3ed879e992b 0xf9c1d085bd0992)) (q (w 0x193c4604c9788ee 0x326e03e81689933 0x2aba64ec13b0a85 0x327e26e8bd30172) (w 0x328629e854100ba 0x3a40894ca3890a 0x2abc1318037115a 0xde098812f115e))) (q (q (w 0x192c652c64716fd 0x22e461984ab118a 0x2ffc45f83971002 0x329e07a81689003) (w 0x14f45a484390b69 0x16cc28084ab1622 0x2ffc45f83971002 0x28262ac8a089003)) (q (w 0x2ffe08d80cf02c9 0x1db2654c32106f1 0xdea655c2d70652 0x30ca656c2510672) (w 0x22fc1cb88010a26 0x2a7654e86f69003 0x14f2619c6b10ded 0x10bc2378caf87c2))))) (q (q (q (q (w 0x26f43ce878f099e 0x11bc26e4cb19022 0x32d634986d89967 0x30b265bc3291015) (w 0x2002616c6930d2a 0x30c5cb4cb99502 0x32ee14e86b6972f 0x14b265ec7e90f55)) (q (w 0x97c5ee4b999732 0x188433c86eb03ce 0x1e9c3ed87e91006 0xc723d6c7ad0f56) (w 0x317402b827f066e 0x3e407888b1155e 0x59c45780f7184e 0x14c408d811f02ca))) (q (q (w 0x2e6423b88b70f5a 0x230446185bd07ce 0x219446286490c8e 0x1a5445a85470afa) (w 0xde23d6c8c9118e 0x1eb45bd4bdd85c2 0x1eb60e488011172 0x15ec2da84210fc5)) (q (w 0x72445f87ad1196 0x9723d6c8010722 0xde41be821703ba 0x138a65fca4705c2) (w 0x274c4574cc18052 0x21942a386951412 0x32a445849d38afa 0x295416082d70dd6)))) (q (q (q (w 0x210c34a8baf16e6 0x274c23b88b70a16 0x20045bd84e50a8e 0x274e46481c9118e) (w 0x282637b8cbb0df9 0x1f8c400857b17f1 0x15ec0e48391117e 0x1eb44e988cb1002)) (q (w 0x27a3d6ccb91172 0x16400580a103ba 0x10a43578355080a 0x207c03686f70dfa) (w 0x23043fa844b08aa 0x151c2a788650c92 0x230c45c88b5117e 0x1d421a406d8c7e))) (q (q (w 0x23041d08167080b 0x1b4298811b0c92 0x2ebc54788b907ce 0x22d446189bd0f1e) (w 0x6941cf84c880db 0x64439f846f0ef2 0x16ec16987190d0e 0x187c30d88b103d2)) (q (w 0x219431788af06a2 0x153c6178bb70df6 0x22cc45e85470a96 0x17fa1cfc8c71102) (w 0x1a1c3e785c50bb6 0xf1c226846f0e76 0x1ab41cf85a70a5a 0x74c0368397093a)))))) (q (q (q (q (q (w 0x2a3c3ec87bd0d8a 0x26f44d4879d1336 0x230c1f38811175e 0x22d445988bd117e) (w 0x232432388c71172 0x4845bc406d916e 0x97c23783090992 0x7ac2dd87fb0d0e)) (q (w 0xc8430f861b072e 0x1bec317863f115e 0x152c2548c2f176e 0x22cc45e88bf0a8e) (w 0xe7e1f386931102 0x188430d82090c6d 0x1ddc2dd87dd13a7 0x11c4228844d0d0e))) (q (q (w 0xe7c29685a708de 0x1e7454787d90f7a 0x20445d789bd0e4a 0x22cc45e83e70e7a) (w 0x1b464286931196 0x232c45c88b5116e 0x264456e406d918e 0x30bc37e8351177e)) (q (w 0x21942a382c10c7e 0x18bc62a439f8a9e 0x1ab42438c2f0d0e 0x264645f839f072e) (w 0x19bc12d8bbf09b9 0x16ec356868696f7 0x18bc31f861b072e 0x112c22a881f16f6)))) (q (q (q (w 0x264429685a708de 0x1f643de86c50bf2 0x26f44d4899b151e 0xf9c45f8811175e) (w 0x2ede45f8c629323 0x231a240c8830901 0x26464648c851322 0xe5c24386491119)) (q (w 0x151c6178aed0c7e 0xf9c296488d917e 0x2a3c5f188c308de 0x1924576cbaf0c8e) (w 0x1a4c45a888d17f3 0x22d4462806d1322 0x223646388cb1172 0x26462a38bb50df9))) (q (q (w 0x14cc02780a90001 0x152c3bf83e70c3e 0x132c296839b0746 0x1e7454787d90992) (w 0x12741f38811175e 0x18fc31c83971186 0x22cc45e88bf0c5e 0x2ee426540a99102)) (q (w 0x26a43ce82c105ae 0x12f41a888b11022 0x282461686fd10ca 0x19c42a3854f185e) (w 0x22d446484770152 0x10b42d340a99176 0x2a3c3de84c90a5a 0x20445d789bd0f3a))))) (q (q (q (q (w 0x11dc46280a9176b 0x2a645a88bb116e 0x203a00cc0190701 0x1bf425e89a906a2) (w 0xe066178a09185a 0x18bc30d85bd18f1 0x19c41c04bb987ce 0x153c43285471192)) (q (w 0x18e45dc88c28703 0x2ebc3ec8381185b 0x2a445a88bb118a 0x1b140e985fe8153) (w 0x266c2de86731352 0x1f3c3ee89d31022 0x2c3423a873b0eee 0xe065d787d907ce))) (q (q (w 0x169c228844d190a 0x22cc45e89bd0f7a 0x2a446488c50bff 0x2a646588b51176) (w 0x230c1f385bd0c35 0x2232339c62f0c72 0x2a645c88bb0152 0x203c3e7c36b1161)) (q (w 0x1bf425e832106a2 0x151c4648c2f1412 0x62407c54f10ca 0x186c218842f0b7a) (w 0x231431c88c307ce 0x1f643c7880f0c5e 0x1cf45d789bd0ee2 0x167c39d87810ce2)))) (q (q (q (w 0x22cc45e854b0b42 0x13dc27784fb1582 0x39c26e488d9192 0xe5a62ac46f13a7) (w 0x58a631c5810b06 0x2312642c11b00ea 0x2eda5fcc8b517f2 0x32e61a5837d05de)) (q (w 0x2fe265dcc550a59 0x2b0445c88b5111a 0x2fe662a8b0c911b 0x193c46183e71975) (w 0x210c5d78a8f15da 0x22e446288b509fa 0x32265dc8c91582 0xdaa064c6ad090e))) (q (q (w 0xd444588321073e 0x21942a3863f0dfa 0x3241cb88a10a9e 0x16842a78865118a) (w 0x22344638cbb0a8e 0x2a456084fd1086 0x22e446488bb117e 0x1f645dc40a99196)) (q (w 0x32631c88c3175e 0x22ea1cfc4b316b9 0x17fe27288c90bfe 0x2ebc3ec8c150c35) (w 0xe5c35684ab07ce 0x18bc5f9863f1186 0xe64202488d917e 0x11bc08d84e302c6))))))) (q (q (q (q (q (q (w 0x230c1f38b0d0a62 0x2a3c3c780e70c8e 0x2eda202cbaf137a 0x101428f48a184a6) (w 0x231c446839f0a4a 0x231446588b50bfe 0x2822202c8b90152 0x19c406485ff873e)) (q (w 0xb5c3eb861a8193 0x1a1c42185bb02fa 0x22c403688bf133a 0x12ac37d832106a2) (w 0x230c1cb83e70d5a 0x22fc3178bf30c7e 0x139445c88b51192 0x30c2036c8cb118e))) (q (q (w 0x1de40c882bb03d2 0xb4c5df86c50bf6 0x1c944cd82c115ba 0x230c39e88111352) (w 0x191c45881c51182 0xd541a88bb70c92 0x1a4c357851f0642 0x30bc1cf86fd115e)) (q (w 0x324463806d1322 0x152c2a4854f10ca 0x139446284050a8e 0x220445988bd0152) (w 0x22e445a88c91176 0x2e1c299406d9196 0x10bc3c080188153 0x13ec2cf873b0862)))) (q (q (q (w 0x3260be88428033 0x169c228844d0701 0x10160be836a8703 0x136228fc7f91085) (w 0xd441bd478188de 0x136405e849a8faf 0x2fcc46147f989c2 0x13f44218bf9111b)) (q (w 0x2b7646484e51582 0xa140e986330321 0x1de436286e70dd6 0xe0423a869516e6) (w 0x113432388c3161a 0x295456e85a708a2 0x20445d787bd1336 0x220445988bd137a))) (q (q (w 0x14ba1c0c8c51192 0x2ee608d8b5d88de 0xd445fcc25b06f5 0x5c4458881f10ca) (w 0x147a60ac17d02f6 0xf9c00c451f82fa 0x22f431c86731186 0x232c2a4854b1166)) (q (w 0x232a339c4ef0a9a 0x2b04272854d101e 0x1dc43ec86730b42 0x26f439e8baf0f1e) (w 0x23141c088c90ce2 0x203e61688ca8ce7 0xe341cf84af17c5 0x203c32487e30dee))))) (q (q (q (q (w 0x232c338842b117e 0x22dc23b8c928fc7 0x2ebc3d087d90fc6 0xe042a68547137a) (w 0x230a1c0c673118a 0xbac5db467387ce 0x39c27047e385de 0x96c1b788b0901f)) (q (w 0xed44e14c2d8472 0x1b9c31f88ca9387 0x22fc24e84a3072e 0x143c4e9449d8c5e) (w 0x1b9c4658c151086 0x113424084a3093a 0x14c42d380af08a2 0x11bc5478a550f7a))) (q (q (w 0x2c345d789bd16ea 0x18bc32388c307ce 0x127626088b3117a 0x19bc12d851f1161) (w 0x207c25186c50bf2 0x114422684550902 0x14c42d380af0896 0x2dd44cd8a8f0f7a)) (q (w 0x2c344088baf137a 0x12745f988c307ce 0x232445988bd0982 0x12764628add0702) (w 0xe8c26680150869 0x18841d081a48a3f 0x1240278c31886a 0x296c3e2851f0e26)))) (q (q (q (w 0x169c228844d0ef2 0x1f643c787bd0a62 0x2ebc4de879d151e 0x191c46183e71022) (w 0x22dc5da847908e2 0x220445988bd093a 0x12764628add0702 0x14cc08d80e702c5)) (q (w 0x1e3c218807518aa 0xf9c5d789bd151e 0x232c46286391186 0x210c2cf84e50a9a) (w 0x4841334add89fa 0x644103830b060e 0xdac1b682d30596 0x71439e87710e4a))) (q (q (w 0xd4c45788b1176e 0x2644190835506a2 0x151c4408add0dfa 0x1534465854f10ca) (w 0x1de41c08ac10b42 0x232427d83890e9e 0x15242a588b3117a 0xa2435141c5893a)) (q (w 0x121c34342678d96 0x99c36243538d5a 0xa2c1a887ce84cf 0x26a434986a30df6) (w 0xa2e39e87711196 0x210c287803d022d 0xb044588bbf05ae 0x96c1a8837e86ab)))))) (q (q (q (q (q (w 0x207c14582c106aa 0x177421784550b46 0xef41c487ef04ce 0xf9c30d8353072e) (w 0x18e431f88c30b8a 0x22cc45e88bf0c5e 0x15242a58547118e 0x1534465854f10ca)) (q (w 0x2ebc3ec88111336 0xa2e46089bd0f1e 0x5fc0368355103d 0x1b6458859d1192) (w 0x16b41b6844b16b5 0x26a436285f900da 0xc841a886931162 0x1ef414586fd185e))) (q (q (w 0x20444de87711336 0x10ac4628a490e7a 0x21942a385271192 0x12742a688cb0a9e) (w 0x2312036c1c50702 0x187c461428b98f2 0x31321aac62f0c72 0xd5437e89910642)) (q (w 0x10d42288b890096 0x14a4295851f085e 0x1e743ec878f0992 0x20445d789bd0e4a) (w 0x231414583a10e7a 0x220445e806d116e 0x1534465854b0a8e 0x1a22025c1c5093a)))) (q (q (q (w 0x18fc5bf406d8d5e 0xd562158639038b 0x72c00982a30359 0xf2c21985e50d96) (w 0x1d141c484510bf6 0x266c3e488b3117a 0x6441998ba08027 0x17ec19082850ef2)) (q (w 0x1b1437482c103a6 0x1e54241869516e6 0xd54465855f0026 0x220445988bd0c5e) (w 0x29544cd85471172 0x11bc4de878f175e 0x132426680ab0942 0x72e1d088110f3a))) (q (q (w 0xa162068409085d 0xa8e50483911949 0xb2c28f81ad0bcd 0x230c45883e10b7a) (w 0x207c323825b0a7a 0x232422584550cde 0xe8456084c908de 0x5400041ad916e)) (q (w 0x56219842f009a 0x133426480ab035a 0x220445b83a11582 0x1cec3bf87431166) (w 0x1b140e985f90bf6 0xa8c465869516e6 0x4c3ca84830ce2 0x128405581cb050a))))) (q (q (q (q (w 0x1e3c26484cd08de 0x26f43ce87c91336 0x22cc45e83a11022 0x12c45c88c90856) (w 0x4e56088b70a8e 0xa0c19882d50321 0x22c45db836d06de 0x22f411c825b04b2)) (q (w 0x2ac24141ad9102 0x31920e5c4c9099a 0x22c440f825b1972 0x3054421817702ea) (w 0xa0e094816284b3 0x2ac24180150f2d 0xa0a055c4c9099a 0x2822141c0cf00ea))) (q (q (w 0xa8e15186f7095e 0x72a009c01318f1 0x94c0d643319106 0xe060948540835b) (w 0x16403e80bd155d 0x59c2a0854302ca 0xd2c12a8bb68797 0x207c50f837906fa)) (q (w 0x120e0bb81751162 0x12763bb87b30acd 0x2312294c46f0d0d 0x2c423f40138026) (w 0x327a23fc6790cee 0x15041fe83f5133a 0x2aba295c8bf0a7a 0x14f42a18491025e)))) (q (q (q (w 0x159e1a4800a825f 0xccc374820f06d9 0xdf20c8c2d30322 0x644458833384b6) (w 0x22f422a85a3103e 0xe9a0c8c2c11102 0x136219842f009a 0x64423f85dd0b7a)) (q (w 0x1de452d87850f26 0x1b142fe85fb0eee 0x22cc45e8b730d2a 0x266c3f4873d0ee2) (w 0x1e3c5d78a551022 0x6462ad855f137a 0x21942a3848f0701 0x64446043a78ac2))) (q (q (w 0x231c26088c90c92 0x12c45c8013074e 0xe40184191918a 0x28e407b807d075e) (w 0x10b440f85e7034e 0x127412c85ad08aa 0x1a5c1f083e50a86 0x23042de86770c36)) (q (w 0x12141cb83bd0c92 0x18fc4618b7f08de 0xa8c31786390c82 0x10ac45988bd117e) (w 0x1f2400985471192 0x2ebc3ec88110fd2 0x64446589bd0f7a 0xe6338804b1172)))))))) (q (q (q (q (q (q (q (w 0x120c45887e31085 0x23122eec17702e2 0x6b433740398072 0x17e43238b7f0c7e) (w 0x12743bc87f104ce 0x22e42a388b3117a 0x157463841ad9196 0x168c462881f035a)) (q (w 0x112c228844d08aa 0x151c2a088c90856 0x6b645c88c7091e 0x10bc1cc8c0309c5) (w 0x15041f0805d035a 0xe4463848f0a7a 0x1dc44cd878f0322 0x151c39e8811137a))) (q (q (w 0xe602588b90026 0x4ba0c8c0fb18ed 0x230400c83e11386 0x13dc26088b3117a) (w 0x151c27284fd1086 0x2d842488aae8033 0xff41fa88bf0a56 0x6b4075812e835b)) (q (w 0x230c026839909c2 0x1e142cf80190b7a 0x13dc45988bd0eee 0x139427e884309f6) (w 0x21942af88b90a8e 0x1fa43c7847f0ac2 0x296c3c98811137a 0x22cc45e855f0d2a)))) (q (q (q (w 0x6627b84fb0982 0x39c2f0839909c1 0x2dfc23786770d82 0x23246518a090c7e) (w 0x230c2de867109ca 0x104c204861a809b 0x1f2402688b8825f 0x2fcc46288110fd2)) (q (w 0x10ac00c88cb0516 0x210c02580130a8e 0x66464803909fa 0x231a026c48f1941) (w 0xe4272804d0032 0x12c45c85470026 0x663b987dc8027 0xc84458825b06fd))) (q (q (w 0x1bac5c682c10073 0x324a0d6cb730d2a 0x18e431f8b7f08de 0x207c0d688cb0546) (w 0x29543de85a708aa 0x2ebc4de879d1336 0x22e4464842b1022 0x4c46288b70096)) (q (w 0x297c45842678ce2 0x219412c817704a6 0x207c0d688cb0aea 0x29543de85a708aa) (w 0x2ebc4de8b751336 0x22e446482671022 0x4c46288b70096 0xb041b38038835b))))) (q (q (q (q (w 0x2ebc52a89a90dd6 0xe434e83308073 0x22cc45e828b0742 0x231445b804b1192) (w 0x20443ce8b75035a 0x115440f844d08a2 0x4c4de87bd0b4e 0xa0c6578434835b)) (q (w 0x1bda129c48310ca 0xb044d4869306aa 0x1324266846f04a6 0x1e745ba828b0742) (w 0x232c4de878f1022 0xd3c6324253918a 0x219412c81771162 0x305442182530aea))) (q (q (w 0x23145ba81ad1196 0x12c45c88c9116e 0x191c2e241ad8026 0x99e34382538c92) (w 0x1a4c34a88c7091e 0xa8a01ccb750072 0x39c08b41c5838a 0x714527803d0a1e)) (q (w 0x230c2de867708de 0x22fc4d482c10c8e 0x210c40887e91192 0x19c432488c1182a) (w 0x150c0a480368507 0x267433e83e110ca 0x11bc248861b04b2 0x1bec31786410c7e)))) (q (q (q (w 0x210c45f82a3038a 0xde4618671182a 0x1904458834f0df1 0x15d4432825902ee) (w 0x191c46185bd006e 0x192446082830d26 0x2ebc3ec88110fd2 0x15042418c70806f)) (q (w 0x143c5bd41c5891e 0x1a1c0e28a4f0dde 0xb042fc86470b8a 0x22fc4d486490d8a) (w 0x305442188111336 0xeb426c41c5891e 0x714349826684b3 0x232c01b88c7091e))) (q (q (w 0x112c22a881f0072 0x26f45ba87bd0b4e 0x4c464842b118a 0x4e02588b9035a) (w 0xde37587b90b51 0xe61b589f90b51 0x19e423f80b118c1 0x11c36081ab0cee)) (q (w 0x2abc45685e10bce 0x13645e980ed0732 0x22044598c1d09ba 0x210c27b84ef09ca) (w 0x18d430d41ad89fa 0x1c4c3bf871907ca 0x9940d480470002 0x3b407588ad155e)))))) (q (q (q (q (q (w 0x178c1cc83a509c2 0x19f436086990bc2 0x6b423784910cee 0x139444088b3117a) (w 0x210c45c84f709f6 0x192446085bd09fa 0x2ebc3e487e90fb2 0x231c32388c31022)) (q (w 0x12c46480131582 0x11c24789d2808f 0x12c45c8ac109ca 0x232400984fd1086) (w 0x4ec0b24013918a 0xc7c1a28200808f 0x1a2c379831a8097 0x1aec4e78bec835b))) (q (q (w 0x9961da84e0838b 0xc74133c28f04fd 0xebc2704283863e 0xd561d783968547) (w 0xc721bfc9c9063d 0xff60fe83e5825a 0x1262204c76906dd 0x2ca4209c5430182)) (q (w 0x120e1c8856b07ea 0x1baa24ec0bf0575 0x22fc4ee44f7900a 0x126406080131176) (w 0x157653a85b48a57 0x157230fc8bf0722 0xe3400988bb117e 0x187e30f88008c6b)))) (q (q (q (w 0x15ac45c84771619 0x191c461861f0a8e 0x22dc00988bb1002 0x14ac652461f918e) (w 0x14ae1c6838b0856 0xde427282c11351 0xc8455688b10b6e 0x14ac2a3856f0dd6)) (q (w 0x119446488c70d2a 0x232c30f80131176 0x18d2295cbaf14aa 0x22e423b8b0d0a8e) (w 0x187c32388c30a56 0x1322295c8c7116e 0x11bc264461f8742 0x17141d08c170c6b))) (q (q (w 0x22fc27286491182 0x1e742db838d116e 0x72423286471022 0x14ae00988bb0a56) (w 0x231234bc0c3187d 0xe84266452b8a56 0x45c0a881188d47 0x14042d9415186f2)) (q (w 0xf343fc46c18aba 0x141c4fe46c5871a 0x1fe23a1c7ad0e77 0x16da3a2c38d075a) (w 0x27f4462474f8d8a 0x22fc360852a8ee7 0x1d0a3bbc0131176 0x10ac40087770ad6))))) (q (q (q (q (w 0x1cec00988bb0a56 0x231400988bb0a56 0x10841c88a088a57 0x1cee5ab85b51002) (w 0x13a41d1c3a30705 0x59406784cb099e 0x14bc296811b023a 0x20445d7879d151e)) (q (w 0x232444088bd08ee 0x141c3a7411d877a 0x219445c811d116e 0x151c50e857f0ada) (w 0x22ec29588bf0e76 0x150a08ec8c70026 0x33c35144018802 0x19240b288c109d3))) (q (q (w 0x1e7454785310236 0x230c1f38811175e 0x1d0c32384e5116e 0x22e42a3842b13fa) (w 0x4740e48b570ada 0x231429580131176 0x47613b82b88027 0x45c08c80b30199)) (q (w 0x14ae1a28bb68167 0x1a8e4d48aeb06d5 0x58a39dc0f7155d 0x16ac03a856118e2) (w 0x1e343de80cf0866 0xe8438289bd1962 0x219423783808e87 0x2dd43ce85610992)))) (q (q (q (w 0xcca1c0c3a11022 0x22c440f884305e6 0x1d3e0bb817502e2 0x7be39b874703dd) (w 0x207a39bc9ab0b55 0x300c421807b02f6 0x22dc0b289e702ce 0xf417981508e8f)) (q (w 0x1394458881f1086 0x169c0bb817502e2 0x1e1609481648eef 0xf84372c6e50c35) (w 0x4a43c9854308fe 0x167c4328a5b0702 0x22cc45e85610ab6 0x20443f485bd1172))) (q (q (w 0x11342288baf0fb2 0xf2e09483ca8703 0x11fe37582c11969 0x29544658aad1702) (w 0x219439e8771175e 0x19bc3048b908f2f 0x3224179821f043a 0x96c1be837b05e2)) (q (w 0x13941e587971162 0x115440f838116ea 0x4c46588b90896 0xf8437286768703) (w 0x4a42a0854308de 0x2312372c56110ca 0x1ef437285ab0702 0x2ebc4de87e90fb2))))))) (q (q (q (q (q (w 0x292446085bd1022 0xe0646588c31172 0x22da3cbc7b90dd9 0x1ec1d08aaf01e2) (w 0x5940b38c19004a 0x22f42ad87790fa6 0x207c22684511166 0x13c442147ad88aa)) (q (w 0x2abc07880dd116e 0x5940b3802500f6 0x1af43d68b750f67 0x20443e488cb0026) (w 0x31623d6c455103e 0x2eac4f3853f0962 0x23c1d083e100a2 0x1d401284330862))) (q (q (w 0x10ac0b281670f66 0xe0446347b98252 0x21921c0cbf31176 0x231440f874f0796) (w 0x23121e5c01308aa 0x169c3dc88650e9e 0x1f643c687bd0dca 0x2ebc38289bd0fd2)) (q (w 0x292446085bd1022 0x232c46180130796 0x1b9603a84328797 0xe023dcc07502cd) (w 0x22ec45c88c70796 0x18fc37b438197e6 0x19e4237869316fe 0xf8444543cb8cfa)))) (q (q (q (w 0x1f3e2a0854308de 0x1f41318ca71159 0x1f3c09d8a39115e 0x2ebc3f487d90796) (w 0x192446085bd1022 0x10ac22a88c5103e 0xa3414043cb9186 0x6ec3eec2bf057a)) (q (w 0xe8445b47e381ea 0x69c01785e709c2 0x98c45680f5057e 0x2bac33c488384be) (w 0x139445788830612 0x16b408d813b1472 0x28043ec87bd0f9e 0x2ebc4de87c90fd2))) (q (q (w 0x292446085bd1022 0x22e446188c70796 0x5dc50f88b08797 0x1f3c09488650bba) (w 0x20445d787e90fb2 0xf2c52488c10b7a 0x22e445d88c70702 0x2f621c0cbf31186)) (q (w 0x4a445788651106 0xf2e08d813b1472 0x16ac5ba87ad09ca 0x280440887c91196) (w 0x17764de87bd175e 0x4a43a384e902c9 0x1694462874f10ca 0x59c1d086e489d3))))) (q (w 0x169c27283cb0e8e 0x1e343de85dd09d2 0x26f43ce87c91402 0x16f44088baf0e0a) (w 0x4c4658a491182 0x1e5c5471186 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,9150368757270153125950),(10,67963555842068352477073370509482319890),(12,2990441),(13,130868802688602808906743815),(17,109412682498185),(26,3122240455364105195389349438561857214248787978),(27,2596457949339663019897467078934560),(28,21269615559050744104914389037461471264),(31,954875282531164297),(35,14698373270),(37,626468389012561405766419038346),(38,8966108532151884112046),(54,1139544311555596466),(84,503678057627796674783938580335646133010491),(85,31243321877580584061201579937868077580969868541986),(89,65289816507438526236926088),(98,15101075551),(99,119860593279071),(100,783709904556269601),(131,869296994879168658),(134,55919313100224310939861132),(142,1094477526137757862),(151,1630361895557636173),(168,8154433764214355206280),(194,282280554095039643588122443794),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,1040449725516931207),(201,106115489980559),(202,95117554827398),(203,99515601338502),(210,194621209362531),(214,76473524203656097062863002),(222,819750800968704134),(223,1035923583082487942),(224,1035927981128999046),(225,12885680192),(226,623996742240588306150480822446),(228,133605763907758),(229,6937420966373282454330931436748870),(236,8855486620552901755047),(246,1342104577746755594),(247,262473513392650549699564290058),(255,1053944579064430763),(256,1053937981860438154),(257,1053944578930204810),(297,1974499),(300,1040450275608510665),(306,1040450275608019079),(307,1089975025887764626),(308,11289920815357093109778),(318,837769598330101906),(319,1089971177462849682),(320,1089973376486105234),(321,8929066404872709161106),(322,12322848430735546228806),(323,16617053857906804222971012032785301525),(325,1425510),(337,972895730502123655),(342,101167351906343),(390,38689094494809606832078874),(408,3813582614325309221811945441273082303073534018),(409,132504104665233),(425,1139544311555875029),(426,8412683688093364576391),(447,8965959886421984624774),(448,4908897787718644215213080542044222),(449,2028466290842674116885172300431366),(451,194621209395299),(452,14794739153262386675778),(463,139104060383445),(465,16617195862012337906097615703833329682),(467,73450324183862592932683869),(468,1013428127551529110),(469,14698537099),(473,8634112159971199967296),(475,977398780709625990),(485,343043510258137472697586238587012423213118),(498,846779545692643467),(502,990912328303329419),(503,1621361843598065704),(505,1094477526070509718),(510,1058449279075721355),(512,70730278001249820706291850),(514,792320314347832162433349648409),(516,124524082079557739037982752),(521,73148129640483477639553226),(539,1121521666642092236),(541,972895731106586831),(543,14362722399),(544,2332704912893443004169322554933270),(575,940909693458729988909940834361),(576,2312442308819152052944432278290450),(577,8929282601297611768013),(590,828762947153215635),(607,69521536631065378811396296),(609,299616552599009877521965965362),(610,34760417784597621097512998),(611,55617118538808251510825103),(616,990912328303599755),(619,12654889816365401161742),(621,1103507267595632840),(628,56829547682066792113189291497976619041),(635,38690238436155800974508092),(651,1121530461929537689),(655,846851935645522180025751257095),(660,134156727894099),(661,9334903784443024359592),(669,1572928),(686,1085492869623152852),(691,68915893012521213693763723),(708,1135030266232520860),(709,133605831188693),(735,16242262243),(736,1859759),(738,15705358563),(739,16242229475),(740,136355885244595),(751,1053937981860438171),(767,9335169527061367455961),(768,13724936103172250435636),(775,1080992019110232232),(776,1117020816129196200),(777,1117024664621220008),(783,103366958029716727928602703),(789,8670992152169519997106),(794,12618523257621661278278),(795,1639378441399271468),(802,1080994218401956012),(815,9335137994166656245969),(821,1067481768574460076),(825,1053937976423866443),(843,1053958323832209555),(848,13724918087124272185396),(849,435603470956614993224499058610609563566112),(850,118211795427475),(858,1135043461982863540),(859,1117027414004367540),(860,1135041812513849524),(861,1135043461982617780),(864,1085492869623152855),(866,8929206035155875668169),(871,9187582058722120663216),(898,233105055793214),(905,14351864145614343323654),(906,13651153631026661179442),(907,14942159955973048975366),(908,14315123789751604543522),(909,15089887040847405711394),(910,1026944424931451080),(911,316950433453554841513812787256),(912,3481959),(913,136355885326525),(914,3547451),(915,1013428677844312214),(916,14499591230488700059682),(918,8412584596255769239727),(919,10335953035),(920,3547417),(922,3547421),(923,38689205319407381120532512),(924,14794739135668052885538),(925,968369587530907786),(926,237503102304318),(927,3187043),(928,11745312907),(929,20098089681756951788996639259946030929132999131168),(930,8929264583050610270409),(931,783711004068069409),(934,316941969755201819257287737366),(936,3350835),(937,92918531571846),(939,3449143),(940,2810167),(941,3547447),(942,3121467),(943,12886335552),(944,3039547),(946,10335928343),(947,1035908187906162790),(949,115154906977544363202510880),(950,299616551602750575809202159648),(952,3547457),(953,123709555286190),(954,2028448957264014187361744988487686),(955,3925270112902843506350353788449740149959696413),(956,14942313105852063088706),(957,1089951383434608754),(958,131951194357894),(959,15052993570294320398402),(960,118761685827667),(961,702641815480746012),(962,14698127510),(963,2596388618048186500223332623056910),(966,3481935),(967,3514703),(969,3187027),(971,13023977845517972111420),(972,3383639),(974,3449175),(976,3514711),(979,3383643),(980,968379483135492160),(983,3514715),(985,783711007289385049),(986,1116972981198831736),(988,1261583),(990,3514721),(991,986403780672577675),(993,1053922586415644778),(996,3449191),(997,1914086473058533414),(1000,4612122917624927993888),(1003,139101174366365),(1004,3416427),(1005,3481963),(1006,8929061901822569136274),(1008,73451099005670933545787536),(1009,8929264565456209068167),(1010,7084382990303103352984),(1011,977373487780929670),(1012,3449203),(1018,826976288808761382545797021775),(1020,8929206035155875692742),(1021,133605831123122),(1022,1117012568180719711),(1023,2842959),(1024,123708749971630),(1026,209465555796030),(1027,38690238436163497690366014),(1028,102816753819802),(1029,38689094508322055652769824),(1030,2596388618048038926270742678208526),(1031,118761685827737),(1032,230906032537662),(1033,1121498574213201983),(1034,188574834868286),(1035,94905288935628472513347613),(1038,968376186144219199),(1044,963883579619401744),(1056,684627416971264024),(1073,837771247530205330),(1090,6715303969448559853622),(1091,9150454358654328406168),(1094,1425514),(1095,927821796849270862),(1096,963869287847886934),(1098,981864992377716826),(1100,1008886590141939808),(1101,131955758317663),(1103,12654889822963007832090),(1104,8892141388779387945105),(1106,190773858123838),(1107,8412526043962317013138),(1108,9003105606939157643476),(1109,1135006073687965820),(1161,8043708237934213775455),(1168,981897980679020598),(1178,125908444364895),(1223,1094495120471548102),(1224,76473265796096880548749403),(1225,1026940026280878284),(1226,8634062630277010899082),(1227,1117024664016846937),(1228,103366643826715),(1229,3449209),(1230,1026940026482163865),(1231,100067235602495),(1232,3088737),(1233,2596448045819348736853068325781536),(1234,227057741840446),(1235,8265127718561686536288),(1236,38690090862203211029659704),(1237,194072393007166),(1238,38689205319405182097276960),(1239,75264635363109006095352008),(1240,2028448957264014187371642338213922),(1241,69519986937908557633470598),(1242,1058466873409683663),(1243,100615380738099),(1244,1026940026280878283),(1245,1080983767806124125),(1246,235304079048766),(1247,1080949676838461499),(1248,10268819591),(1250,102266795728959),(1251,102266258858047),(1252,1094477525801844870),(1253,118209782169742),(1254,11437526296992653131814),(1255,1135043461982617785),(1256,118211527385238),(1257,118761685926041),(1258,837771247731761298),(1259,139104596893867),(1260,235228254685759019721720832026),(1261,8154325639884241059904),(1262,1026944424864342170),(1263,7121280983699282927674),(1264,123709018415257),(1265,14429659278),(1266,14429667481),(1268,788214607453536334),(1269,13892968602),(1270,963850593868234838),(1271,66801195268999683409158331),(1272,819735406127923254),(1273,1134987380043858044),(1274,1121515066820534441),(1275,96718788228420168709439520),(1277,132504104665257),(1278,132506252411081),(1279,2892123),(1280,3416379),(1281,1008911882130563130),(1282,1135030260057505857),(1283,1008926176184377434),(1284,9335169527061367455956),(1285,1134987379708313724),(1286,864771402066083904),(1287,837749804301860922),(1288,837755852756664378),(1289,9298028310144627409052),(1290,8412728729038447321295),(1291,1139536065151566031),(1292,123709823770829),(1293,1139536065151492249),(1294,1139536065151606984),(1295,139102986444973),(1296,15975159623998677336090),(1297,119861130412127),(1298,1139536065151590554),(1299,1139536612692541596),(1300,123159665295455),(1301,1013426478418354380),(1302,9150449853405299318936),(1303,12885540928),(1304,1026944424327389391),(1305,76171514204269013838266580),(1306,125903880405126),(1307,14362984543),(1308,120408201453702),(1309,2596309380213084979248401463115798),(1310,16980418780),(1311,9335065931624279081170),(1312,1139544860908986573),(1313,981897978665754648),(1314,819735405792378934),(1315,1013416031312617608),(1316,1892526),(1317,106115489980589),(1318,139101174358189),(1319,1139536064883155144),(1320,9150593984536427307062),(1321,316941969755170293510409076768),(1322,3416445),(1323,13892796555),(1324,1080994218401956029),(1325,14315123807345938333762),(1326,16980418748),(1327,139101174366381),(1328,10336018579),(1329,12550611091),(1330,1139547611231617208),(1331,133606032556210),(1332,16309330098),(1333,1139516821147631770),(1334,842270997189091467),(1335,120409073827982),(1336,113643749955257344492765209),(1337,9597706318),(1338,1085492869623087313),(1339,102814740168794),(1340,96217603424395),(1341,102816082477195),(1342,114912858267798),(1343,7084391997500747202623),(1344,15101264077),(1345,113811198787734),(1346,9298280542513307254996),(1347,1085473625686343855),(1348,2580791),(1349,1139547611231699122),(1350,14698070163),(1351,3416411),(1352,2842967),(1353,12654889823513367691290),(1354,136352327803005),(1355,1135030815182258254),(1356,1139547611231748312),(1357,136354475802753),(1358,9335151511563212128460),(1359,132504104698029),(1360,139104395731117),(1361,990912328639307915),(1362,8929260079443331440723),(1363,1134992872366907451),(1364,8486340029205837258813),(1365,8929206021953145167936),(1366,1135002774078496829),(1367,95667310641286),(1368,824241204979908742),(1369,121508115734677),(1370,8634085096041432768608),(1371,16309330130),(1372,12765709902292852490266),(1373,136355549806721),(1374,869297544702107818),(1375,16711983288),(1376,1117010367009792089),(1377,9298167939323382202461),(1378,1116994424628682904),(1379,16174661710),(1380,6973661989615506342030),(1381,9298010295746184970396),(1382,14698373262),(1383,123159933730911),(1384,1117016417008984216),(1385,2028404384168011861222355525255174),(1386,3416435),(1387,1053944579265749130),(1388,1116976274834137143),(1389,623980117333645621126086623388),(1391,120960977617083),(1392,7600923318221502128187),(1393,13892763783),(1394,309521584070567438007828676663),(1395,986406529451647123),(1396,139104060407925),(1397,139102985822269),(1398,22016433292034248427853438407784520732214215434302),(1399,14161232019),(1400,1117027414004408500),(1401,1013423729169449105),(1402,8154447284909110681770),(1403,990912328639144083),(1404,94904919870141509616984090),(1405,8265069166818728394847),(1406,1103514963975757970),(1407,869298094457880745),(1408,1139545411738575036),(1409,38689094494810157191938074),(1410,9298086821201158496334),(1411,1026944424797208783),(1412,13892731023),(1413,1139544860908855483),(1414,316944992291134308760995618878),(1415,8043744266731232739423),(1416,119861130149983),(1417,9150449786876590481433),(1418,1026944424662982860),(1419,68917073721256414755258518),(1420,1035947225132884102),(1421,8486470663288824971398),(1422,1026942225236984008),(1423,8412728728488557314251),(1424,120410617782426),(1425,8412728729038447345864),(1426,1094495120404332698),(1427,864771402401628224),(1428,1058469622188753101),(1429,7084252354570109820987),(1430,8486326530506415587462),(1431,9039899997201130422428),(1432,118211594215559),(1433,1026942225639637192),(1434,972895728220422279),(1435,120406590775438),(1436,1013428677844287695),(1437,601705055234623060131726942342),(1438,125908712800351),(1439,131956026753119),(1440,12953493680),(1441,1080970025589129360),(1442,10403078286),(1443,1204366),(1444,117661570023519),(1445,16175022170),(1446,138551351058529),(1447,1026944424864284875),(1448,7896134285344537362527),(1449,1094477526070542490),(1450,869297544030929050),(1451,15101296841),(1452,626471413208890032881827225804),(1454,12766097210211606159386),(1455,990912329109119178),(1456,8412683683694915035271),(1457,103366643826845),(1458,1139544861244612796),(1459,1121530462063894697),(1460,136905573990569),(1461,118211594494102),(1462,1098999267975348348),(1463,1094498968359362743),(1464,123709823754385),(1465,316950433453550339013697060920),(1466,38689205319407381657403424),(1467,38689094629935189986885658),(1468,16617114724944771795730637837180223498),(1470,1121520016703504534),(1471,8634067138824709456076),(1472,96718677547956825762299933),(1473,792320313167227029267520159773),(1474,120409141239986),(1475,7505387856700126030729720984199195),(1476,2028466291749516060052333485178886),(1477,1026944424662892697),(1479,134702725243050),(1480,62871522110316104501043340),(1481,1040449725517127830),(1482,316941969902793790644325449754),(1483,1035943925054292115),(1484,287236849347507371761057022026),(1485,1099011914909311159),(1486,14698127502),(1487,84672462856331),(1489,783712103579754587),(1490,8966176068551893532811),(1491,871548476862227118711013711904),(1492,871548477747684348347361263641),(1494,139101174431901),(1495,228707009282110),(1496,569517707998579937309006938246),(1497,316950432568012044583183843357),(1498,21269615559050744215698450016520233022),(1499,98967724851368),(1500,12766097243746845032539),(1501,20106703344301110340738612848971055138),(1502,106115422945437),(1504,113809789468811),(1505,134705275666645),(1506,7896026202252887867535),(1507,12323366345242449625158),(1508,102266258841655),(1509,130870831952070099947749405),(1510,38689094494807957900247062),(1511,316949223531480426020239458329),(1512,8633918497494601515146),(1513,118761685926023),(1514,316941969976585270537650421785),(1515,3772959028102087330597235291856921),(1517,105565331505215),(1518,106115490046105),(1519,15101296729),(1520,1085473625686343849),(1521,8486475169637500305608),(1522,8486470663288825380953),(1523,1121523865061089449),(1524,616567892894588977933727752392),(1525,1121520017039089872),(1527,8486331036855090659496),(1528,104879037654952797627088928),(1529,1925294),(1530,130307229155533),(1531,986383986308145207),(1532,132504104698001),(1533,869295345343209638),(1534,1103484725191131290),(1535,221207),(1536,1139547611231781084),(1538,105565599940671),(1539,9187582049925356470422),(1540,1163287),(1541,15101263965),(1542,616566683599825468032359530663),(1543,14020628948305098539068),(1544,517270574809543096182087323228840905113660),(1545,15101296721),(1546,9335137964471250853913),(1547,76171477315282266889027794),(1548,891425031574011810672575840326),(1549,100616992120970),(1551,102266796621887),(1552,235228254685759019721519480857),(1553,1094473127419191359),(1554,12013715603),(1555,968369587530244159),(1556,986383986308161599),(1557,106114684657821),(1558,6490967813768857726932932568219680),(1559,9003074053146342563931),(1560,492787692414939467913191467758467781312526),(1561,1139547610761887957),(1562,15101239504),(1563,869297544366366874),(1564,106115422896285),(1565,12013748371),(1566,963870386151424146),(1568,1728659),(1569,1228827),(1570,10403102859),(1571,1228939),(1572,1026944424595849416),(1573,12323321309246243069966),(1575,38689094611918592454213694),(1576,1121530462130938039),(1577,68915892971991016070684807),(1579,981902380739747991),(1580,8117522241875204046988),(1581,123708816728209),(1582,8633945524040436662426),(1583,38689094508322055384334368),(1585,1139536064882999453),(1586,1085473625686261913),(1587,134156727500883),(1588,8043618171440365387911),(1589,1228815),(1590,139103322112205),(1591,123709756670157),(1593,990912328639324365),(1594,1094492920239800467),(1596,16174661734),(1597,17780534069267299817583672046115242063),(1598,100949106390483070995275783),(1599,12359741918334014865482),(1600,130870942632534542473691168),(1601,232760536037206414168659542038),(1602,10066550799),(1603,103366625961301253300871193),(1604,1121502422503899308),(1605,2596457950851484363689407642271773),(1606,2028466291749552967052931537059858),(1607,13318999627365622546498),(1608,1085463173547024455),(1610,8892303539259110441160),(1611,2332744531810993868252225357930575),(1612,15772008550),(1613,10067517575),(1614,120960977551547),(1618,8892321555856643178700),(1619,12282085511),(1620,12953518141),(1621,2535600817008061553569215545606169),(1622,132504104689837),(1625,118761685434451),(1627,316950432457200961457880432672),(1630,3039579),(1631,72543851081006264855240848),(1632,968389378673074311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc1608c2d0cdd 0x207c30486d50db6 0x112c22a84e5118a 0x4c2a385ab16ea) (w 0x1cf43b889bd0f7a 0x177427487768bbb 0x20444de879d0f7a 0x15d44328a491182)) (q (w 0xe042a383cb149e 0x231c00988bf17e6 0x312a1c0c8b91176 0xf2e0b584e100ea) (w 0xe5a2eec7b3103d 0x992372c50d0a06 0x139c2d3474f81f6 0xbcc1be47778ab6))) (q (q (w 0x1ece25c8a328f5b 0x1f3e259841f1325 0x2eda209c4130a79 0xca41b54883852a) (w 0x75c15981bc9117 0x264e27085f70056 0x270e35982dd0dad 0x279e31e83450df9)) (q (w 0xc6418e80bf04fd 0x2b7632785c693f3 0x2d6e1c683d71465 0x16da5bdc5b30701) (w 0x15ac40088bf16b6 0x4c1c088b916f6 0x17842fc8a8496f7 0x2e362b685b2950b)))) (q (q (q (w 0x2dee1c088b916f6 0x2e8640887e90ced 0x144c58fcb1f0825 0x22e445f84370ad6) (w 0xe040098b7b0a12 0x2dee13a82be8703 0x1ae25d5c2dd0db1 0x1acc5db4bbf853a)) (q (w 0xe341c8880097b3 0x105c20c8bea97db 0x183c0cd86b89807 0x13c3188774983b) (w 0x188430d83a5073a 0x180c46085bd0bc2 0x1f243ec8ab9118a 0x2ebc23a847d0f5e))) (q (q (w 0x22f458689bd1022 0x231c00988811166 0xe042a688c307ce 0x325446244758bf2) (w 0x11dc45b8a33071a 0x10ac45f8b0d08de 0x153446188c70026 0x22ec46584750702)) (q (w 0x180c4624c2d97e6 0x2625c013187f 0x22bc05481eb08fa 0x152c2a489910efe) (w 0x188444088b3117a 0x2c32000c61b0c5e 0xe7445b80010f02 0x17841cc83a1074a))))) (q (q (q (q (w 0x1f6462588c10b7a 0x2ebc3d787c90fd2 0xf9c46389bd1022 0x22ec1c08bf31186) (w 0x22c2054c5f9185a 0xba41718843080a 0x19e41808263115a 0x1b5436d86930582)) (q (w 0x18843178991115e 0x292446085bd0c36 0x2ebc3b487e90fb2 0xf9c46389a51022) (w 0x22ec1c08bf31186 0x11f60548013185a 0x97c182831f115d 0x79c36a86930cf2))) (q (q (w 0x1f6429886210236 0x20445d787af0fd2 0x292446085bd137a 0x231c00980a908fa) (w 0xe045f988c307ce 0x22fc61f8a328153 0xc160548bed0026 0xe641d087f9116d)) (q (w 0x20443e48a8508fb 0x149c18288c10b7a 0xe045f988c3118e 0xc160548bed0026) (w 0xc143c0ca1d0b65 0x4c30280a9117e 0x11dc6058b0c9323 0x230c1c080a9118e)))) (q (q (q (w 0x2f1c5f54a8597e6 0x1d144c98a1d0732 0x26f43c78a85116e 0xf9c2df8527117e) (w 0xc141c08bf31186 0x4c05489910db6 0x306400c86368e8b 0x18841e3840f0412)) (q (w 0x1f6421785e10c36 0x20445d7878f0f92 0x23042de847d137a 0x2fb418286df0e8a) (w 0x2fcc46183e70152 0x149c00986bd117a 0x14ca00cc8c70702 0x2312054c4cb17fe))) (q (q (w 0x187a182c5a9182a 0x418243c788ee 0x232c2f083a5073a 0x230c23a83e70b7a) (w 0x1edc45d85f917e6 0x1fa43e487af134a 0x210c5d787d91022 0x1e841e388b70a22)) (q (w 0x139452488c1137a 0x6400988c70702 0x207c12d866e881f 0x11d60bd844b1162) (w 0x23143e885a702fa 0x26943db88bb0a9a 0xf1c45b85111086 0x4c27289bd0f42)))))) (q (q (q (q (q (w 0x186c317840f0032 0x231c5d787d90b7a 0x230c1f38a491182 0x22ea207c38117e6) (w 0x210c4d287b7060a 0x1e841e388b70a22 0x139452488c1137a 0x232c00c88c70702)) (q (w 0x2182c013081e 0x16f41f383a5073a 0x114400b8000873b 0xe7421784350bce) (w 0x16f420788cb060a 0x1f645f988c307ce 0x1e3c3d787c90fd2 0x23044de8811175e))) (q (q (w 0x231c1c088bb1492 0xc1640a83c68003 0x428488b71932 0x231c1c0801909ca) (w 0x1ebc054439d8026 0x230c1f389bd0f42 0x142445b8477073a 0xe0400c84e50002)) (q (w 0x1a22000c013118e 0x1aac5d54019980e 0xe063b586ea8153 0xe7613b81f70631) (w 0x196a1d2c4950d21 0x1bea207cc2f0c7e 0x9dc4cc447d843e 0xca43d388af0a62)))) (q (q (q (w 0x16a41c087b70642 0x210c45884f102fa 0x1a4c16082e905c6 0x4c00086d50db6) (w 0x180c2e2461b8a9a 0x187e3668687118a 0x1d16212841b0a79 0x16b23b5c5731801)) (q (w 0x1d14372481582fa 0x30fc5f14745891e 0x264626c842b07a2 0x210c45884f11029) (w 0xc6a40ac2e905c6 0x46c3a3499984ee 0x26f43e887af1572 0x130432388c307ce))) (q (q (w 0x1d1e27288bb118a 0x13c02487c51861 0x11442268b890ef2 0x1f642d3851f1572) (w 0x1edc3c787a10f5e 0xf9c4d289bd175e 0x2ed42388bf31186 0x22f42a68747116e)) (q (w 0x433888811166 0x231228fc4e51176 0x187c2d38bd708ea 0x1edc1d3813b16ea) (w 0x2c845f98843134a 0x123c37285110e8a 0x139445d8013117e 0xe9e000851f1172))))) (q (q (q (q (w 0x17141d086350d0d 0x1ddc05544759182 0x22ec2748b748c3f 0x13a600989bd0f42) (w 0x1134274855b0661 0x31e41d0861f08a2 0x1edc3c787a1118a 0xe9c45b89a5137a)) (q (w 0x22f4465851f1172 0x433888811166 0x2c321d3c4e51176 0x1714343846f081e) (w 0x10ac45f86e51492 0xe9c00986a71176 0x103e5f988c30002 0x103c45b8a4908e9))) (q (q (w 0x1a9c27289bd0f42 0x2fcc00083a70026 0x1b943a2876a881f 0x13a609d831c88eb) (w 0xe84343846f189d 0x22dc52488c10b8a 0x2fcc20788b908ea 0x22fc27283a70d4e)) (q (w 0x2c321d3c0130002 0x103e46185c50a52 0x11d61588bcd1159 0x10ac462860915d9) (w 0x22ec2a683a70026 0x147e4658a49116e 0x10bc24f83bf0901 0x76c45043bf8b4e)))) (q (q (q (w 0x112c22a866f103e 0x2ae405783bf0903 0x230c1f38b0d0c62 0x1b9c31788c50c8e) (w 0x1b5436d86930d56 0x200c3c787af0a3e 0x22f44d289bd0f6e 0x4c00086711166)) (q (w 0x22ec465854d074e 0x12400b8774877f 0x11c423c8451089a 0x2c343fa8ab9086a) (w 0x1ebc3c7854d07ce 0x223424fc3a1137a 0x23043e483a10bca 0x22f42fc8c4b1022))) (q (q (w 0x147e45d88811166 0x127c348825f054d 0x22b432488c10b8a 0x231436d861b0582) (w 0x230c1f38b0d08de 0x22f4408875717e6 0x4c00088811166 0x147c45d854d074e)) (q (w 0x26421dfc8cb077e 0x97c23a449f891e 0x231432485c50d22 0x127c36d82c117e6) (w 0x4c24784dd019e 0x41df88b9074e 0xcbc2d2836a88eb 0x6a406c871b002a))))))) (q (q (q (q (q (q (w 0xbcc17488b1115a 0x101c102877f1086 0x2edc27684e709e2 0xa3426484cf072e) (w 0x1a24160846f0916 0x22f445f86d90d0e 0x22ec00988811166 0xefc45c88cb074e)) (q (w 0x28200ac3a10002 0x1d440f866500de 0x10bc21a844b08aa 0x1b9c1cb8bb70c2e) (w 0x5434986a90d56 0x17141d085e10bca 0x180c30586091182 0x17e45f988c3118a))) (q (q (w 0x22ec0008013117e 0x269440187691196 0x1f244de87a10f1e 0x5623a88b71022) (w 0x5fc45781310bb9 0xbcc4588329155a 0x169c2d584f11086 0x1bac31784811196)) (q (w 0x1b6c34986ab0dce 0x22dc00a88c50daa 0x26943db880308ea 0xe9c45d80130002) (w 0x561df88b91196 0x22cc05585a10e85 0x232c2ad86711102 0x180c46083a11176)))) (q (q (q (w 0x542a3804d116e 0x22e44de878f0f42 0x231400083a7077e 0x167c198406f8026) (w 0x23041d0806f08a2 0x22cc45e88c50c06 0x156c4de87a10ce2 0x22dc45d88cb0abe)) (q (w 0x4c00a8547009a 0xe9c00083bf1172 0x22cc648861e80df 0x9a2055c6711102) (w 0x71c15382ab01b2 0xdac194832f0e36 0x2edc458820506de 0x210c3a882f505e6))) (q (q (w 0x13b427885a10efe 0x22f440a88ad0156 0x1da433888811166 0x20443ab89a50f6e) (w 0x1b6c16086d50d56 0x13445b806f118a 0x232c2ad855f0a8e 0x544de878f0f42)) (q (w 0xefc00983a71172 0x72a037c0011176 0x167c1c487951922 0x22dc462806f08a2) (w 0x151c2ad855f009a 0x22f44de80150f42 0x232c45d86711166 0x41d383bf1172))))) (q (q (q (q (w 0x1be41a38586802b 0x1be2026c6a71802 0xa54295406f8c82 0x2314301840e8157) (w 0x41d386a70daa 0x3002134c013002a 0x122c52783970c7e 0xa9c13488b8854f)) (q (w 0x182432385c50d0e 0x1b5445f88c50c06 0x41d380150d4e 0x87c44142698026) (w 0x9a42a38c010df6 0x543538b690db2 0x560098001074e 0x2fba134c33906ed))) (q (q (w 0xf342db42a784ee 0x72428c877285eb 0x600980150002 0x4e14686230d11) (w 0x104a00ac08302cd 0x183a198c9b50956 0x192c462438983be 0x41dfc8b5074f)) (q (w 0xfc61f884128003 0x8fe11f87290e95 0x1be2207c6b1072d 0x13c464344758c7a) (w 0x127e1eb86d48903 0x147e5278c33072d 0x14a61cb863b1411 0x16a2295c6950dd5)))) (q (q (q (w 0xd2c5db459f9342 0xe342c345a1869e 0x17f40d485e28bbb 0x185e17183788353) (w 0x186e3bc87f10d41 0x137230fc4191665 0x1a1a31ac49301e6 0x95c5db46a18d52)) (q (w 0x1ca624984dc8dcf 0xc7a3a1c28f04f9 0x106458e474584f6 0x1d2e12f86888e8f) (w 0x150204cc0990085 0x7ac310448d891a 0x1d5e255849a8ea3 0x1dae06080b91725))) (q (q (w 0x6f23b9c7a10fd5 0x108452c41bd83aa 0x19123bac6fb0dee 0x11dc26547778722) (w 0x1f164ce880e8f2b 0x1db23f5c4770991 0x272418d47f18d2a 0x20560778164901f)) (q (w 0x220e2968a91099d 0x10dc284856b0825 0x264650e85b49143 0x287429449a18a32) (w 0x26d62d083788a53 0xe5c2d084250df1 0x22fc1ed860b0d9a 0x18fc20746cd8966)))))) (q (q (q (q (q (w 0x182c2d086fd0df6 0xe5a207c8bf0c12 0x107c37c8a598972 0x199c305840f0b42) (w 0xdda333c8bf07ae 0x1b3c37c4a858de2 0x182c32e86650b42 0x2edc35986d68cbb)) (q (w 0x199612882571912 0x19046448a850dad 0x1f3c36a46cf8cca 0x1b441be4a858dee) (w 0x1c3446487111162 0x11dc36288b695db 0x151c20f8b99072e 0x1b6c17885a10dfa))) (q (q (w 0x1ac446385bd15da 0x19bc54286930d4e 0xf9c32e86650d9e 0x192432388c11186) (w 0x22c446488c51196 0x22ec388870d0e12 0x2bb645a88b9117e 0x1fd24d0c9a10b6d)) (q (w 0x1bea58ec3e718fe 0x1abc37c4b938d5e 0x1b843718b989757 0x231c23b8c970b7a) (w 0x146428481c9116e 0xf9c38388c909ca 0x191c46088c30b6e 0x1b8600088c50c92)))) (q (q (q (w 0x1b8446588bf1341 0x31ec35f8b988dc7 0x1afe1f385bd08ee 0x1bbc33782510dcd) (w 0x1afc46388a90d5e 0x287428383db116e 0x17142da85470aee 0x192432388c11186)) (q (w 0x232438788b1118a 0x1b8446588bf0dc6 0x22e445a800115da 0x1afe0008aed0b6e) (w 0x198c2898bc30da9 0x1c1c46288c914ea 0xc2a370c001117e 0x197c46246e38e4a))) (q (q (w 0x197e37088cb117e 0x231453a85770b65 0x1afc37088cb0cbe 0x197e00088bf15da) (w 0x197a220c0d70881 0x287450c465f874e 0x19ba35fc519086e 0x103c367c6650d9e)) (q (w 0x103c36686ce881f 0x1c3446487111162 0x103e38488cb118a 0x18e41cb84ab16fd) (w 0x98c510463f8c7e 0xaec33b88ad0fda 0x124426985bd0502 0x230c457811b08de))))) (q (q (q (q (w 0x104c2a1853d1182 0xd2c19e86930da2 0x192432388c70642 0x300437e86f7082e) (w 0x1f3c31f851f073e 0x2314465840f07aa 0x1c3438488b11192 0x197c00088bf0e22)) (q (w 0x144c2b5855c873f 0x1c1c46288c9086e 0x18fc2ff440f917e 0x147e2b688bf0392) (w 0x232c31fc56d0b69 0x41cf88bb081e 0x105c20946cd8cbe 0x1b8621b85090a26))) (q (q (w 0x724370851f1189 0x232c2b686cd07aa 0x22fc1cf88bb081e 0xe7e1d3865f0002) (w 0x1b3a1d3c457086d 0x232446288cb0cba 0x1c4438687091162 0x103c2db88ba881f)) (q (w 0x16ca207c39f0002 0x22ec4628a750ad2 0x445f88cb0e12 0x147e207839f0cbe) (w 0x1bf42d082f10db5 0x190464486da8cbb 0xdea32ec6670cba 0x199c33286d50de6)))) (q (q (q (w 0xe7c38888b10cba 0x4462840f0a3e 0x2e3428f440f9176 0x103e207839f0cbe) (w 0x197c3838b8d1195 0x232438688bb073e 0xde2000c001081e 0x86c37c439f8532)) (q (w 0xde425c8bbe881f 0x1e5c2d4451f8db2 0x12d435c465d8ac2 0xa02332c6d70cbf) (w 0x199e15c82bd01de 0x5a201bc561006d 0x1a5438f46cd81ca 0x20c0b446cf8e02))) (q (q (w 0x1b9e08f852e8dc3 0x3222377c4f1116d 0x22b23cbc8130672 0x7e418e47ed8102) (w 0x1fb63f681669433 0x83420884a7050d 0x8360a38145039e 0x1382143c1231489)) (q (w 0xb5c47044118a16 0x28860738844894f 0x62a576c1fb063d 0x13f45104b8d80b6) (w 0x28862ce88e114a2 0xa1a528c32d0dd9 0x7f418f4287824a 0x13f416b8038976b)))))))) (q (q (q (q (q (q (q (w 0xdac14486ea8073 0x15e41cb4289865e 0xb441b5432f8afa 0xa3c18f42d18646) (w 0x2c5224bbf863a 0xc725e1c8d9001a 0x8a40de41318262 0x153c5ca41bd804e)) (q (w 0x2f0e0038bc2978f 0x2f5e25a84ab0d0d 0x2a4a603c4ab092d 0x612549c7eb08ee) (w 0xfe419840b18162 0xcc62598b22830b 0x315a1fcc12702cd 0x11545294b238956))) (q (q (w 0x16a44ff852c94a7 0xe8426b83c693ff 0x11dc44f83c689af 0x30561388318913f) (w 0x30b609b81331489 0xdf25e1c8d91785 0x30c612a8c2f85de 0xd24619c2eb06f1)) (q (w 0x30ae1278c2a987f 0xde2625c27b0635 0x7740114c4d8692 0x2f0a011c09f0142) (w 0x2e42627c34d0692 0x315605281e507be 0x315e13886ab0d11 0x31860b4802909c1)))) (q (q (q (w 0x31c618e80bf0631 0x5540ab821d00e1 0xbac1778bc280e3 0x31de527854082af) (w 0x26ba3d9c7b30da9 0x9fa60eca33183a 0x940c64c878526 0x12cc2a04c918176)) (q (w 0x3c459b4c93872e 0x1bfc1648a3a966f 0xa3c1ad46ff8e06 0xc9c37f4a3b842e) (w 0x32563ab84e08dff 0x63264cc0f71131 0xa4c13e4c9f8176 0x1ba2650c6910d0e))) (q (q (w 0x4e457d4ca38c66 0x2cdc0b4816701ee 0x2a3259bca29159e 0x22457d8a8d81e2) (w 0x28a45678b37010a 0x12462488b1a9453 0x1a42567c239046d 0xa4c3484afb891e)) (q (w 0x1a4259bc48f0d0e 0x32be2478b3704fa 0xa0a514c6591451 0xf3c6494cb183f2) (w 0x324e27184dd1642 0x32d607b80f11129 0x22e265cc17d109d 0x3dc0b44cbb9452))))) (q (q (q (q (w 0x32ec2c888ba9987 0x4e44d34cbb9452 0x331651488ba934f 0xafc15e82d90501) (w 0x33262228544998f 0x2102665c0f102c9 0x22da666c84d01e2 0x333e66285931452)) (q (w 0x2c22668c13902cd 0x22d465d8ccf151a 0x331666285951452 0x59c0b481390e75) (w 0x32ec6678a8d198a 0xa0415d473b9452 0x1f740df819b03ae 0x1be421285869453))) (q (q (w 0x1a241888cbb8df6 0x333e131867a998b 0x19ea669cabf12e5 0xf442704cd595aa) (w 0xa458c4cd787b6 0x1f7258cc4e309ba 0x5aa66cca29004e 0x1a1a66dc135017a)) (q (w 0x15d42a14cdd8d4e 0x3bc4f64cdf8252 0x12c18d4ce181ea 0x126425685428097) (w 0x2407e47bf8f7e 0x33840b54ce38006 0xae407a8c9e99cb 0x75456d4ce7857a)))) (q (q (q (w 0x3d40df819b0332 0x1bf256dc2bb0572 0x3bc5874ce98c86 0x1a544a94b0f81ea) (w 0xe9c2da4ceb929e 0x1bfa676c73b0b66 0xf3c1dd46ff84c6 0x33be32c8b108777)) (q (w 0x18c5694cf19446 0x16f433c406180c2 0x2b4e3538b9a80c7 0xa3c316830f04f9) (w 0x18ec37b86f90832 0x14d4187862c99e7 0x2bd267ac6f70df2 0xc442a14af58dea))) (q (q (w 0x18943138af50df6 0x22a436b89d519ea 0x33cc1cb86e507b6 0x1a9c34486870186) (w 0x142c17b462597ae 0x33d419e88a9009a 0x175c669827d0df2 0x2f5c31281a3033a)) (q (w 0x1a1c0618cf30d7a 0x1be2312c6a70d12 0x1754453863d068a 0x2da436a89d5051a) (w 0x1a1c06186250db2 0x10ca312c6a70d12 0x72439d46278742 0x2fce3298bf295eb)))))) (q (q (q (q (q (w 0xfd4679c56b0a85 0x33d6093816487eb 0x10d267bc0e705ed 0x33e649489790742) (w 0x1c042a78bf10a61 0x1c5c3a44bf18e06 0x1c3bd41ed83da 0x1a38bc96f0016)) (q (w 0x229a3a4c2470482 0x283a3bdc2470482 0x33ee476800b000e 0xc7a67ec64d0ef9) (w 0xd845074cff8276 0x340e04289f11a03 0x38c682c08902d1 0x34066808a449a0f))) (q (q (w 0x307a684c13514c1 0x195c0e04c1f85c2 0x1ffc21841c1846e 0x237a3ffc7030a62) (w 0x307c1708d0b8c9a 0x23ca686c37b0672 0x34461b08d0f8c9a 0x33f40fc80850381)) (q (w 0x2e52689ca631a0e 0xb846894d1589de 0xce45db4d1385de 0xbac689837b1a2f) (w 0x307e60f8d1385de 0x34361708d0d02ad 0x343268cc00d19f5 0x307e6898c1f1a22)))) (q (q (q (w 0xd840ab82411159 0x63418b4d0d85c2 0x341c0b38225010a 0x63418c431794c6) (w 0xc5c68381370316 0x34344ef837314c6 0x31944624317983e 0xc5e60f8373062e)) (q (w 0xc744efc1f90315 0x319609b831c983f 0x343629b84ad0935 0x1c005800d1419) (w 0x1fec4e74d11920a 0x194c4844d138d12 0x34760448a0c9a37 0x5aa18bc3170a75))) (q (q (w 0x347e06e853b8266 0x2fc61f3845517e1 0x34860428089032d 0x3472691c0bf057d) (w 0x2240c54d1d810a 0x349e68e88b09a4b 0x5940b480c11a39 0x167e2cf86c89a53)) (q (w 0x5a4571808d037d 0x4cc09b8a0c9a57 0x11541f387869a5b 0x22c23c3c7030e02) (w 0x2fc40a4d2f8cae 0xe8447e4d31857e 0xa5418c4d33920e 0x1c0423b8d149a6b))))) (q (q (q (q (w 0x34de13f83189a2b 0x125a69cc34513f1 0x2c0435b4d3b895a 0x109432686449603) (w 0x275c37d86f90402 0x34f6013816893af 0x1a5a23ec47d0ded 0x5aa34bc31f03ee)) (q (w 0x195c3b346f78112 0x17dc32785be9a7f 0x266c36585f91a83 0x99456085ad0f76) (w 0x350e46487030e02 0x22dc56083a11019 0x230427087030e02 0x9c01483f31a86))) (q (q (w 0x8cc18f480d80ea 0x59a6a2c0c31a87 0x39407180dd13e2 0x351e18b835f02ca) (w 0x2e5269ac28d1a69 0x19644684b9588de 0x76c0eb82369a93 0x23346838c2c9a97)) (q (w 0xc5c1af835d133e 0x2c0435a499f9a8e 0x2c0622a89288d6b 0x35362a6854f10fd) (w 0x23ac09b81331131 0x3546366899e9a9f 0x4cc18b835d1a1d 0x22404281951a8e)))) (q (q (q (w 0x190c37c4d539aa2 0x2e2c64588cb0156 0x33435b811309ca 0x23240d082c117da) (w 0x2c62055c8c710ca 0x13945ca80cd8322 0x115468a880d116e 0x231c05588bb0a9e)) (q (w 0x22d440f83f302e6 0x22c00e807d004e 0xb6c08d82c10e02 0xba446480e505ca) (w 0x2abc61488b9133e 0x49c4328133026e 0x354c18b8d47138e 0x23b400640ab9aa2))) (q (q (w 0x224558480d8266 0x2edc0728d04972b 0x203467d81371562 0x351c18b835d0156) (w 0x267c07282e505b6 0x62c69e82be8157 0x39402d8133062a 0xb96247814085b7)) (q (w 0xafc0dc86590771 0x138c26e83cf017e 0xc5e07c8ab10182 0xafc18b85f51659) (w 0x2ac406084e3017e 0x5c4421431781f2 0x5c4434480d90ca 0x17043444c29908e))))))) (q (q (q (q (q (q (w 0x2f1e3808bc69917 0x33ee43e84fd1079 0x34564a884fd109d 0xc5a6a3c6591635) (w 0x2c6a18bc0f9188a 0xc5c0b24c458cae 0x1924309431781f2 0x1a142fb81e319ae)) (q (w 0x6ec0c883b5057e 0x354600280f90fc6 0xbf40db828d057d 0x80a6a9c0ab180a) (w 0x301404482370ca6 0x66416f81db03ae 0xe3c6294d558006 0x722629c0ab0a4a))) (q (q (w 0x314e6298d578a0e 0x86c128862d0cb5 0xe3c1ff80070422 0x314c6ab85250716) (w 0x1a1424784870282 0x22401480cd09c2 0x331c571816902ca 0x1400180ab057e)) (q (w 0x35546a982d91aa2 0x3e469e80f9062e 0x1b443434c53862e 0x34146024cc789ba) (w 0x3e418b8c5305c6 0x23941b088ce862f 0x22468149c5938a 0x340e32b8d4698a7)))) (q (q (q (w 0x351e0e0802b02d1 0x352c0e0824d11bd 0x3c407b8d0100b6 0x22b44e2816902ce) (w 0x3112680c361062e 0x23407881650182 0x22b4680808913e2 0x10ba622c361062e)) (q (w 0x48c6654d0187ce 0x16d4211815c9aa3 0x16c101415d8afa 0x2c6a6a9c1671a96) (w 0x343c5e44d558926 0x311618b8c45119a 0x332a6abcd4b0381 0x2140074ccb8266))) (q (q (w 0x1bda6acc0890102 0x3e45584d5b81ee 0x357e0db82be9abb 0x2fc643a8bf112ad) (w 0x358617682f1000d 0x22468e835f13e1 0x59c07b8a7e93e3 0x29fe66589f102d2)) (q (w 0x2e5607c8b9502d1 0x34960fc8ccb1a49 0x34940b480f70315 0x349662281f91996) (w 0x7041b98c9f0631 0x352c07b80f9026e 0x3114692816902ce 0x2140448cfc8383))))) (q (q (q (q (w 0x7066228ccb0382 0x3e45ca813702c9 0x311466581c114fe 0x4cc69e8ab08383) (w 0x3114157831f026e 0xabe0e08bdb01f2 0x3e403d807d1561 0xa464a80cc94ff)) (q (w 0x4dc09d8ab10116 0xabc5bd83f302ca 0x31140e08bdb01f2 0x7045ed80f902d2) (w 0xabe07c8168819b 0x2e5602b80291561 0xc545588b31057d 0x138c5ca89cb026e))) (q (q (w 0x2eda598cccb01f2 0x2f6c13a86971012 0x3e40998b7b03ae 0x7045ed80cd1662) (w 0x3e40b24697988a 0x34960e08bdb172b 0xa6410086290d11 0x358e05582fd033e)) (q (w 0x645db81f70b89 0x12ac24d8d6305ba 0x6ec0eb802f09c2 0x4ec18a8ab1057e) (w 0x2cc434b8d25026e 0x31145ed80f9019a 0x17dc32d40cd8382 0x126c18c868517e6)))) (q (q (q (w 0x138c27084ab0da6 0x2b8c0b481bd0052 0x2abc2748ccb01ee 0xdec108831d026e) (w 0xce41718cad1996 0x33462281c11912 0x1c0c63f8434837b 0x23143c38ac68d2f)) (q (w 0x17123c3c81f1186 0xc6468981bb0c52 0x254a563c27707e6 0x2cc66a688710ac2) (w 0x20da582cb051255 0x167a41bc83b0d2a 0x1be22cfc7030e02 0xbec12e82990cc2))) (q (q (w 0x12ac24d83f3158a 0x9c09d84e309c2 0x5a40b2807d0052 0x19860ed8ccb01ee) (w 0x4dc0b380570639 0x804323825c98ff 0x2aba692c1db0422 0xcf41bd8c7f0cc2)) (q (w 0x6f406681c10156 0x1d5a330cc451996 0x221c27184e1158e 0x6f406680ab1a6a) (w 0x5a401486611996 0x311407b81650276 0x1d5c692837a8eaf 0x1f400180cd0382)))))) (q (q (q (q (q (w 0x23123abc0f702d2 0x273c24d868904a6 0x2b1e27184e10956 0x232446385590d9d) (w 0x2b1a692c8651196 0xa409d87570622 0x70407b816902ca 0x19846228ccb037a)) (q (w 0x16cc540858c8eaf 0x23143238786958f 0x2fb456347879176 0x232c2ac816d0f0e) (w 0x22e4421881f10ca 0x31fc19d807b00ea 0x3e40b380591676 0x332c557813702ca))) (q (q (w 0x94c5eb8c168f0f 0x6743c384d3118a 0x202418f82fb04fe 0x19840de80cd0156) (w 0x59407c816700ae 0x7043ab8aaf026e 0x320a066cc451996 0x1a3c46341bd8e06)) (q (w 0x18a423784770cc3 0x2db23abc8b9116e 0x1d5c0de85470ab2 0x210c43288c909ea) (w 0x33c10088b9116e 0x4ec093811b19c6 0xa6417688090632 0x2ac5ed819f051a)))) (q (q (q (w 0x13940de4757819a 0x49c4328ac70ab2 0x2fb446585270236 0x59c648831a8f0f) (w 0x2edc65688c496db 0x320e5ed837b03b6 0x1a9c37c47578eae 0xbb41088d369923)) (q (w 0x108c0394d379ac2 0xefa6a6c09d0146 0x133429883c30706 0x1cc43cc87a70212) (w 0x11e423887c10f6e 0x13c440681bd0b52 0x22f416087030e02 0x2ac42180d71102))) (q (q (w 0x49c08d80cd116e 0x2abc0088bf71172 0x42609988ad026e 0x97437c86390401) (w 0x320c0cf82991a6a 0xdec0b481db00fa 0x2d5c2c689ef0eae 0x2abc09381c90716)) (q (w 0x2f6c5fb8133026e 0x23221dfc8ad17da 0xcf427a837b1a6e 0x231c23b8787037a) (w 0x210c06b88bf077e 0x46c06688b70156 0x22e40998137155e 0x22ec5ed88ad17ee))))) (q (q (q (q (w 0xa6457841098212 0x1bec2d983bf1912 0x232c45d833d143e 0x4242a385590a9e) (w 0x2fdc09388b910ca 0x1a3a084c8ad17b6 0x1d143498c5d0c52 0x13d42ac8d250e3e)) (q (w 0x232443288cb017a 0xcec19e80fd193e 0x1d5c01283210f2e 0x1c040b2816719c6) (w 0x33445b82c117b6 0x6f608480ab1086 0x151c39186cf0cc1 0x317427a8af70c56))) (q (q (w 0x327c46488cb017a 0xc843cb833d01fa 0x59c6718757004a 0x4240de88b902ca) (w 0x2ac06688b71086 0x2db2084cbdb0582 0xcdc68b41bd98fe 0x23121e1cbdb077f)) (q (w 0x2f6c084837d04ae 0x4245ed83790786 0xdec18982368213 0xf0e19b83788627) (w 0x11e61f483e31711 0xcdc1bc82271a69 0x18ae01583130e92 0x341c0b4884910aa)))) (q (q (q (w 0xd7c084808902ce 0x1b3e21286448cc3 0x1c7e37d86f903f6 0x4243308d071089) (w 0x1d5e04288848cc3 0x4243ab8c2d02cd 0x774088475785fe 0x19843ab88448f0f)) (q (w 0x1e5e09b81668eaf 0x22161be824d0ef9 0x347c0848797141a 0x63418f4b6d933e) (w 0x30b6042822517ef 0x22144f84c5d86fa 0x298c0848085133e 0x4cc6a1488596da))) (q (q (w 0x2db664f8164933f 0x2144208133133e 0x1d5c1af88850212 0x4cc0b34c7f8cc2) (w 0x22143cb88409907 0x31fc330875706be 0x59a330cc7f1906 0x49c084875793e2)) (q (w 0x22461683748f2f 0x33407e8164910b 0xcec0b38089110a 0x3fc08481270f2e) (w 0x70462e47978cc2 0x424044816501fa 0x1d5c0b3866101fe 0x342c08447578212))))))))) (q (q (q (q (q (q (q (q (w 0x22141af875e910b 0x34d41bc475f8212 0x22411b8749066e 0x27c61138312910b) (w 0x5a2616c69318cd 0x1f0c4b480890c56 0x1d5c09b81090ca6 0x27bc18c462b8ebe)) (q (w 0x5b45f885b504fe 0x251c491846d1152 0xe4c1ca8875105e 0x22140d1838f0bb2) (w 0xac18989f10496 0x170432c816901ee 0x198408480890c9a 0x1d5c09d811b0f2e))) (q (q (w 0x33f2189c62b0ebe 0x4243ab8313026e 0x23541af88fe8627 0x198664183128c57) (w 0x23fc48684771639 0xc4a3abc70311fa 0x4260848661133e 0x19860048aef1329)) (q (w 0x1d7e1c5838d0b19 0xc4c0998c3b0211 0xc4e5988ac28213 0xdf23cbc75f16ad) (w 0x1b3c37d488585e2 0x151c5ef46cf8df2 0x27be03f8236933f 0xe5a4f8c2490362)))) (q (q (q (w 0x161a561c46108ce 0x318c20f8a1d149e 0xf6c0ec45878972 0x30320ecc6d70db2) (w 0x76435c84b5071a 0x1a0634085c695df 0xdda58ec03d0225 0x18243374bdf867a)) (q (w 0x1be42c386fc97e3 0x19bc32486108b0f 0x1c441af8bd48c23 0x2f7a606c59d0e76) (w 0x29d42d84c3b85e2 0x319e1f3853098bb 0x10ea234c469072d 0xf6c309443b895e))) (q (q (w 0xe5a0f1c6d303c6 0xb8c13446138c0a 0x2d3450289008da7 0x2d3617182b8940b) (w 0x5f438882c918bd 0x16f43e5870498ff 0x320e23b88828f97 0x452560cac11175)) (q (w 0x13d44234c898156 0x13d44224cfd91ee 0x11dc3734d1791c2 0x16dc23288de9a3f) (w 0x198c32b89ae9a4b 0x20423646638daa 0x12e43314d37811a 0x16dc2d98d25072e))))) (q (q (q (q (w 0x2f0a331c8d91502 0xdf414e81df042e 0x311436c86db06f2 0x198c46b84f111a6) (w 0x22b41ae88cf09ca 0x59a331c36105fe 0x1364078853718a6 0x314e1e689d10ebe)) (q (w 0x314c692c65908d9 0x92c6278bc30696 0xdf4123824d042e 0x2a042db85b306f2) (w 0x13f446988d7188a 0x211433188e11a2e 0xbfc27288cf115a 0xdf2331c36106ba))) (q (q (w 0xc5c0b482bd0452 0x1934236422981f2 0x8da18bc08d0102 0x11b2622c37d0566) (w 0x16c622824d0496 0x59c6708659189f 0xbfc114831702d2 0xb8c396837c98a7)) (q (w 0x210451a84f50f6a 0x3bc07a8659189e 0x2a042db816902ce 0x13d43da4c4f89ca) (w 0xc5c6274d179082 0xc5e2728a810b6e 0xdec126824b1a49 0x16dc3318c53062e)))) (q (q (q (w 0x311218bc4e51502 0x1cb41bc4c4583e6 0x1b6a627c38f05b2 0x3468b4c5385c6) (w 0x313c3a4800b1122 0xe3c1bc837d042e 0x3d40db8030989f 0x297c3cb40318112)) (q (w 0x3409181350482 0x311252fc38f102a 0x21400581690482 0x311468b89ec988b) (w 0x313c16c803114be 0xf341ec822918a6 0x16dc18b838f07ae 0xc5e33182ff09ca))) (q (q (w 0x3452fc18919cd 0xa7410b87490016 0x2afc36c837906fa 0x13bc6694c4585c6) (w 0x13d44284c4f92ae 0x13c44b04d2589de 0x24fa692cd2510be 0x13f44264d438452)) (q (w 0x350c1148d639266 0x139418b8c451a4a 0xdf218bc66305fe 0x350e1238c4585be) (w 0x312218bc663062e 0x1b645f386a90c1a 0x13d4278890f1202 0x3bc07c828111fa)))))) (q (q (q (q (q (w 0x241427282bd0572 0x13d44874d658336 0x35940e082e711fa 0x125c3484d65835e) (w 0x171415881390eae 0x194c0b481671212 0x241c0e08a0d1a3a 0x34c60778d308eaf)) (q (w 0x90c236838d0ead 0x8dc32c8a2f0cae 0x5a407a8a0d03e6 0x112c6988d1d0c9a) (w 0x354019801a83e7 0x1ffc21983830f22 0x29c41288ff0742 0x20408d813511f6))) (q (q (w 0x59469580751a3a 0x6e4159890702d2 0x112c2a381f3034e 0x34442db8a810b66) (w 0x13cc487890105ba 0x23f427a84eb09e2 0x222438184e50382 0xf5c52c401b9206)) (q (w 0x3562db8a810b66 0x70607c8d2909b9 0x240436c80d50db5 0x23f427a84f1121e) (w 0x21246b2801b0382 0xbfc2728317120a 0xa0200dc66306ba 0x70614986830186)))) (q (q (q (w 0x7ce1c6839108d9 0xa063d98a330b62 0xc5e09a81390311 0x1a0e6928d63127d) (w 0x1d5e42584f11235 0x70626e81c10575 0x1e460d78247046d 0x14fe2b583f70a7d)) (q (w 0x1ece26c83d117c5 0x1ffe4ad84f110b1 0x2742481c5c50d21 0x232427a88b701f2) (w 0x16dc1cb83d718a6 0x22fc2728bed1502 0x314407c81c09467 0x13c446488b71026))) (q (q (w 0x210c51988bb09fa 0x1394331801b180a 0x7745db401b85fe 0xde41be82170536) (w 0x22b40728c89022e 0x45e05584e5180a 0x5a405b80850311 0xaf415d81b71912)) (q (w 0x2ac27289c501ca 0x2244627877a8383 0x322415d8291016e 0x91c27280e50452) (w 0x2de055837d0482 0xa7464486d91441 0x2dc46b8bc30536 0x904123837909ca))))) (q (q (q (q (w 0x45c0e080ab06fa 0x2de00d836105fe 0x92c08bc3d90085 0x7061be8151048e) (w 0x32240b280b51a39 0x8a64e280e502d2 0x8a42db81c10b65 0x16da0e0c0ab1a0e)) (q (w 0x2a04523839707b2 0x301445f88ad17da 0xbfc27280b70382 0x6e00d836106ba) (w 0x2de1c58b8b13f9 0x11dc3ca87730cf9 0x4dc0998ab08383 0xde2114c0f91396))) (q (q (w 0x343e1429185e6 0xbb44b48d610016 0xf4436d466385e2 0x4dc0b543d189b2) (w 0x1d3229dc53b0312 0x7e464f474d8742 0xc4a3bdc31b063a 0x2ef2409c5470a82)) (q (w 0x9545e14a2185e6 0x15bc4ee4a33849e 0x16d42808a30948f 0x2ef658a85b694b3) (w 0x313e53a8ac304b9 0x234c644c5070661 0x2364215859b1242 0x38c52249218e76)))) (q (q (q (w 0x13046784d1181ba 0x19ae10d866a9a4b 0x2c8a062c0c50e75 0x3046864b2389a6) (w 0x338607c8ce09a1b 0x34420abc2e102ad 0x344534d1181ca 0x14ae383852a914f)) (q (w 0x326a3cac5970f29 0x3ec6af4d2981c6 0x1fd62cc87f49a57 0xf1a362c3d50d89) (w 0xd7416843c78b32 0x33964e58ce485a3 0xf42202c7110809 0x2adc60b43d18a1a))) (q (q (w 0x1f8e00287e2982f 0xc1230dc5d10c35 0x60c0f643058b32 0x1bfe0b786fe83db) (w 0x76206ac5d501a9 0x4d433041d9957e 0x1f860d187e08cc3 0xe025b9c70716e5)) (q (w 0x166444f43818e16 0xe63868038913f 0xa22441c5971105 0xd7465b42898e16) (w 0x2eee2e68bba996f 0x228263fc35f18fd 0x1c445ea48a18a26 0x31ee2cd8c7a97ab))))))) (q (q (q (q (q (q (w 0x1faa240c5930901 0x2465845938b2e 0x2c362cc8b0c8fd7 0x2a4a01cc17d0071) (w 0x166c26b4a938b2e 0x32c63858cb689af 0x325a641c5971905 0xc9c4054c978b36)) (q (w 0x17429c8402996f 0x100e4768d1880bb 0x34663fd86bb0d11 0x1f72660c0251981) (w 0xcd41c04d5f836e 0x342e68588ac9ac7 0x351c11b436186c2 0x2f1e23b8bc69a8f))) (q (q (w 0x15023b2c0750ec9 0x16f42f14d658a8e 0x31a60018c689acf 0x207c2db84551175) (w 0x19bc3088c5507b6 0x2edc45a821d043e 0xb7c171864d0c96 0xdf41bd8b410156)) (q (w 0x22d2308c44b06c2 0x192c40f88bb08aa 0x1c0432e4c558c9a 0x115441d465d8e06) (w 0x11544364d69925e 0xcb432e4d6b9036 0x1934602465d8036 0x184617f86111adb)))) (q (q (q (w 0x2eda6b6c2ff1ad9 0x31e26b7c2df05b2 0x51c36584151776 0x1a7434f87351336) (w 0x1f043dd865d0ac2 0x8142d688cb1346 0xc8440685a11192 0x2ac16f82e31ade)) (q (w 0x1c041be837b0582 0x18441b0801b0e06 0x219445988811ada 0x35ba20ac8bb0236) (w 0x19761be837b069a 0x1684568858d0ab9 0x3d416f82e31472 0xdf41bd80e5103a))) (q (q (w 0x197420a8bed02d2 0xbfc0b3864d117e 0x35b220acd6d06c2 0x28e44ca45a186fa) (w 0xf1c00280091172 0x33c34388c719b2 0x1324266869308de 0x1e2c4cd879d0d92)) (q (w 0x22dc46483a10866 0x168416080cd05c6 0x191c32588c1116a 0x1d4324864d04a6) (w 0xbfc3818701082a 0x35b430883610036 0x10561dc84e08037 0xda2d0c0250579))))) (q (q (q (q (w 0x205201bc7030e02 0x6e40ec46118246 0xd84171837c8cbb 0x1eee11a81688d93) (w 0x242a40ec65d0579 0x1b261ae86c90036 0x21aa4cdc74119cd 0xd7448549a382e2)) (q (w 0x2b240054a398036 0x1f7407a877d010a 0xdec5a08d3105be 0xd8417f896d06fa) (w 0x1df2564c01b1472 0x5a46238c798112 0x2c3918a1e9adb 0xac43be86891a26))) (q (q (w 0x34c416f8d6d01ea 0x2b241be837b1682 0x1b2400d836112da 0x1d32364c5c11472) (w 0x151c609474d8e02 0x3bc24e88149593 0x304e0928166893b 0xdf451c4d71810a)) (q (w 0x28e415987ba9473 0x16c2159c3610d92 0xe341c884ad08da 0x1eee07281648d93) (w 0x6e159801b1189 0x32a2159c2c106f9 0x1e404a4a398582 0x32a66b78378812b)))) (q (q (q (w 0x35ce3978053013d 0x26d41bc828f15b5 0x95c5db8c4d1492 0xd8400d82511ade) (w 0x231417f835d1162 0x339c0db8188936b 0x35be040816895b7 0x276a6bac32d0a55)) (q (w 0x1ed268fc5471a3e 0x25cc003800b001a 0x90416c82e31aef 0x348c0b54d7983b6) (w 0x348e077822d0456 0x24ca6bdc08519a1 0x257c499c9430f2a 0x35f61f3853292bf))) (q (q (w 0x35fe49e86951281 0xaea6c0c3e70c41 0xb641bc4d83819a 0x348c07a877d0016) (w 0x1cb411682270f22 0x242c120836112da 0x26d4326801b06ba 0xd843268d231ada)) (q (w 0x11200dc9b50036 0x944369435d87be 0xf7e05c831a86c3 0x67c55e85df0635) (w 0x95c57f46d3866e 0x26d607682ba8f23 0x171257fc2771a25 0x1ba691cd19036a)))))) (q (q (q (q (q (w 0x167a037c6410d6a 0x2c522cfc4fd0ac2 0x75408e4d858afa 0x1a544ba42a7854e) (w 0x1c5a6c3c97312de 0x343da8a0b0d2a 0x36266c380070016 0x1c005800d031d)) (q (w 0x9ac4534d8b8ba6 0x363e00681889b1b 0x1ae2134c24104d1 0x1a544c34d91895e) (w 0x88c1bb4d939316 0x1712111c337157a 0x12e460e4abd8cae 0x365e24786869b2b))) (q (q (w 0x18b26ccc48f17a5 0x9dc18c4add95ba 0x47401582ba9b37 0x363415d4d9d84ee) (w 0x1be26cfc02b0366 0xf3c59946b58d6a 0x1e52599c4dd09c6 0x1ddc35b4da189ea)) (q (w 0xa643bbc6cf0d6a 0x369632986ce9b47 0x369e35884b30db1 0x1b6a2d0c0270b41) (w 0x1ae26d4c3d707aa 0xc7a35cc27704d6 0x86c35a4dab8172 0x11bc6b247778eee)))) (q (q (q (w 0x1c1c402852a9acb 0x14bc61686ea9b5b 0x26943d78803185b 0x19946294daf937a) (w 0x1b6a629c60b0ccb 0x5426d8c6d70cbe 0x36ce1be85b303ba 0xaa26dac2f10dad)) (q (w 0xbb46c54db784c6 0x362a6dac6d71b6a 0xc6a6dcc2dd05ce 0x2ff45cd4dbb8682) (w 0x16c02f8b2497fb 0x6c0848846964b 0x36fe32c88429b7b 0x213442a8b1509b1))) (q (q (w 0xcd456c83809b83 0x217c424869502e6 0x3e41408845018a 0x151c6e0853702ca) (w 0x21842b7883d0e06 0x206423283d70ada 0xf344c7885d1586 0x15ac58a8569072e)) (q (w 0x2134521873b10aa 0xa066df884b0b36 0xa046e0c5b70e75 0x2154521856b162a) (w 0x212c2cd884d0e76 0x170442142819b7e 0x130407b8ccc9487 0x2c0068840999b))))) (q (q (q (q (w 0x36fe42a800710aa 0x3400580070f85 0x1c0c54dc392d2 0x362c68c4dc5801a) (w 0x223a6e3c2e305be 0x248c006800b000e 0x400d88ae9b93 0x1b5a6e6c73b1b97)) (q (w 0x2f641bb86f90cd2 0xddc1288be1150e 0x19a63268bb684a3 0x2a1e128834b069e) (w 0x19bc53a864d1b99 0xcf436b86f10d62 0x95c128860b033a 0x1a9c36b4251950e))) (q (q (w 0x1bc63268dca8d63 0xc62543cc8f07dd 0xcf437c4bd9867a 0xbc4176866897c3) (w 0x1cda128caa104a2 0x153c44a46698e1a 0x2262550c7831132 0x323e005800d000e)) (q (w 0x37363c18175001d 0x373e0ba81711031 0x3a6e8c70d1359 0x255c6474dd38016) (w 0x340038766991f 0xde24b2c9650016 0x3438b4dd58696 0x324e2478c928e2f)))) (q (q (q (w 0x263e1e683d5131d 0x1b2581c01b1605 0x12d44e7427184e2 0x376601281649baf) (w 0x38607080eb0315 0x1b6a075c477199d 0x147436c80d581aa 0xf6404d8042999f)) (q (w 0x17642ea86d48137 0xe841f389768bab 0x26226edc4330862 0xb2c62f4ddd8e1e) (w 0x377e125837a98bf 0x378600d810911cd 0x8026f1c2770d15 0xdea6f2c5c10c52))) (q (q (w 0x67c5164de7849e 0x37a63b88404945b 0x49c0dec1bd02c9 0x157c2ad877e9bd7) (w 0x1d2e349874a9bdb 0x298227dc4fb174d 0x125457b4ba78246 0x37be040816695ef)) (q (w 0xda6f8c1250e5d 0x180c36b403782e2 0x37d628e86d89be7 0x24ea371c6e30e79) (w 0x2eec2f14df78c9a 0x37ee22e85b69bf3 0x37f62d985791585 0x1840494dff8b6e)))))))) (q (q (q (q (q (q (q (w 0x1a443fd849680c3 0x1bb430c85308127 0x29545478c2c8c33 0xe442b583f0985b) (w 0x1aac17686d887e3 0x380e1768c4c9c03 0x2e2a702cac30b6d 0x22407e4e0788ae)) (q (w 0x382e10c81529c13 0x45408880210fcd 0x2d72010c2950536 0x6c4d24b5d951e) (w 0xc0e1818bcc9c1b 0x1802707c54f0dcd 0xa4c37d46018946 0x6c57c4e11851e))) (q (q (w 0x16d428a8ac295f3 0x1a9c37d4e138b66 0x385e14c86fa9c2b 0x386600d854f0e6d) (w 0xfba70dc2ed06f1 0xf062f185e70782 0x179a06ac0d51be9 0x10dc2db4387870e)) (q (w 0x15e42be8a3107df 0x16dc2be84368bc7 0x37dc45b4df58b6a 0x19e4300867c9bef) (w 0x3876061827c8c03 0x16d270fc6ad0df5 0x118c2344e2188d6 0x7641498aee88c7)))) (q (q (q (w 0xa6414a86f883b3 0x11a62de867c8527 0x299435883db0711 0x38541ed8c628713) (w 0x1b62577ca650d62 0x270c359860f07b6 0x388e137806c9387 0xae2205c40b0c6d)) (q (w 0xe9231bc28f052a 0x6bc33343a584f2 0x38962578b7e8ccf 0x316c6fa84371bf9) (w 0x38a621b85b29c4f 0x2872715c5b508c2 0x38b64d08e2b08ce 0xa3c0cd8021056d))) (q (q (w 0xade5ed80008043 0x38be4c6854d12a1 0xd6a1f2c1f907c9 0x38c618d831f0426) (w 0x21b211ec23d06dd 0x2c0441a436f866a 0x38ce1d08dc89603 0x247271ac4b90d71)) (q (w 0xf6c2904e3788aa 0x38e636c86d70966 0x211227bc54d09ed 0x2122253cad9094e) (w 0x371256ccad91626 0x1a9c4544b138016 0x1c5e4b787169153 0x22d446383c71181))))) (q (q (q (q (w 0x25be3db87991172 0x371641d854d1055 0x38ee43d83351315 0xe1448a8b0d122d) (w 0x245e16086da870b 0x1b6a71ec25f1605 0x36345f746038c06 0x2c6c68dba9c7f)) (q (w 0x1c0068dd29b77 0x390600183b89ba7 0x2f32721c2631605 0x21e2722c25f019e) (w 0x5fc40d4e4787ce 0x13bc3654e4982ee 0x179a725c7110596 0x1f40b04e4d8742))) (q (q (w 0x1f3c0aa4e4f81c6 0x2f0c1658d7682ab 0x1c00687829ca3 0x4945cf4e538016) (w 0x1c006877c973f 0x5dc4364e558016 0x1c440bb8cb69caf 0x224c48a89b09cb3)) (q (w 0x24644d84893928a 0x252a48ac8a312d6 0x27524a2c9850a9a 0x26c634386890186) (w 0x131272dc4190df9 0x1b5a262c3a10b7a 0x153c4354e5d8d56 0x39861088b129cbf)))) (q (q (q (w 0x398e1a7834b1b15 0x39961a7834b1aed 0x399e0cf834b0d9d 0x24a26fc67f09bd) (w 0x1c244c54e69914e 0x30ce1a58c329cd7 0x379a736c1091b95 0x5f44854e6f8672)) (q (w 0x362c7344e7190b6 0x1c44a4e69801a 0x3952739c00d0016 0xe844bc4e7592da) (w 0x212c27e892c9cef 0x39ce4a38e729cf3 0x115441c84fd1031 0x39ee2d485ab1cf2))) (q (q (w 0x363473ecb1317b1 0x20bc6e94e7f94ba 0x20f40bd881a9ba7 0x5c47294dcf9b9e) (w 0xd3c6f34e819b7e 0x218427e898c9d07 0x262c2b0887a9d0b 0x218427889409d0f)) (q (w 0x93c12d8e749d13 0x3a3612a88849d17 0x7540ef811d0cc9 0x16a20eac2df0336) (w 0x27ea0efc59d132e 0x13c442b466585be 0x3a3e5b9871693f7 0x3a4642d817110f5)))))) (q (q (q (q (q (w 0x3a046df817110e9 0x24fc6bf86ea9d03 0x12ec06549419282 0x229a25dc15302b2) (w 0x229c5454d7f99a6 0x2f5c30685209d27 0xe72306c6b114ca 0x941f94bd78672)) (q (w 0x138c0178b1a9d2b 0x12e45bf4e97857a 0x382a74cc9cf0722 0x348c5fd4e0b869a) (w 0xb646e34d238336 0x3cc07d818e9b8f 0x22ac7478d769d37 0x159e1a685669d1f))) (q (q (w 0x3a764c58b73130d 0xb8c55f83611c7d 0x1b4e13586d286c3 0x314a71fce9d1311) (w 0x363a629c2df0336 0x14926c7c00b000e 0x138c1e785ef06a6 0x103c3674e9d89ba)) (q (w 0x29945918686881f 0xd3c23a4e9f8d4e 0x138c1e7852488eb 0x190c7124ea189ba) (w 0x190e37d86fd0d6e 0x2e5c16f8d9d0315 0x18a47118b6f1626 0x16c52e865b17ae)))) (q (q (q (w 0xcf46cd82770636 0x30fc1a68e7497af 0xb426a83b69c4b 0x26046c98062876f) (w 0x17c468c4ea3930e 0x193c13b811d0da6 0x394e43a8e529d4b 0x24ea753ce8716e9)) (q (w 0x297a753cea709de 0x15846b54ea987f6 0x2dd44d68d699ad2 0x3a142b08cfa9d57) (w 0x1edc6e78eab1cf6 0x13c449d4e85934a 0x1ffc49c4eab90b6 0x20f4278886e8fff))) (q (q (w 0x3ab603d8cd090df 0x3abe52f81bb19cd 0xaba758c0f51935 0x3a445ba42af94fe) (w 0x4e455b8c929d67 0x1a142fb4eb5891e 0x23c3b58ab09d6f 0x1540a0476b80aa)) (q (w 0x3aee09a88149d73 0x27405083d90089 0x21a434a859e9d7b 0x211c47c88f511ee) (w 0xd3454f48f58036 0x5943b58168953f 0x30a447a476b81f2 0x106402e48f58036))))) (q (q (q (q (w 0x7960f2835c80bb 0x360a04dc01d0135 0x39c666435d81f2 0x333612a8e8a9853) (w 0xc2a184c01b0611 0x6c183430b8036 0x205e00d8816860f 0x3402313c59b0c4d)) (q (w 0x16447074d018b32 0xf7e05d83de9b07 0x2ff26d9c2ef1b65 0x165427d4bfd84d6) (w 0x16561288c5289f7 0x2d6a5acc57716b1 0x19346b64b5b871e 0x1be0cf806e98a7))) (q (q (w 0x167a364c4ab0d91 0xa54010459f82e2 0xc3600d830c8043 0x317a6b6c5971bb5) (w 0x1c2427b4c5f86be 0x1b8e00d86e289ef 0x32da6a9c1991aa5 0x70c68f4cb78036)) (q (w 0x76655f81d89a3f 0x2da6edc7031cd9 0x6c6db40b7871e 0x13ee38684fa871f) (w 0x2d62633c59918cd 0xf545ad4b598d5a 0x88e16c822287ab 0x317a0e0c5970381)))) (q (q (q (w 0x164427b45978e1e 0x164602c87be89ef 0x2d6e07a80ef0315 0x317e4c48ea312f1) (w 0x126425683910801 0x364c5384401932a 0x36de42d89891276 0x942c88b5b17ed)) (q (w 0x4ec0b38165102a 0xdec10c825c97ef 0x49c19d86110976 0x97617082d905be) (w 0x383e3c181711081 0x325666080291929 0x39f2736c2151625 0x5ec4234e7d914e))) (q (q (w 0x188c2e24e8b9046 0x311612a8c448c47 0x2ac26eac2d91ba9 0x5a402a849d0b42) (w 0x1642751c0f902ca 0x15b42d84ebf8012 0x3b0e6f888989d83 0x702762c2d90785)) (q (w 0x30d42914ec78b7a 0x3b26568846d0b6e 0x3b2e56e865107fd 0x224400d84f51351) (w 0x100c6df8d891aee 0x31c4096818c9123 0x2242766cb550632 0x4c2767c2c105be))))))) (q (q (q (q (q (q (w 0x14542ae41318676 0x6245a645158b66 0x35fc003800b001a 0x2afc35e833703aa) (w 0x25220eac21705c6 0x13343ca8b4d8742 0x39b46c68bd89da3 0x297435a87770c7a)) (q (w 0x336666c81689cdb 0x9dc6cd82111b8d 0xa9e75282a69da7 0x371e13b83391b8d) (w 0x39fa752c56514a1 0xcf46cd837b0422 0x47c4a44ed59baa 0x9d40c64ed790ee))) (q (q (w 0x36fc2cf8e529db3 0x215a2cfcd891156 0x218276dc93709ea 0x217641e885d1aea) (w 0x3a9a6bac6531b95 0x36244558dbf006e 0xcdc19c8c8f1ca6 0x23ca01bc6830642)) (q (w 0x3a9c4ae48ab8036 0x39d201bc0371156 0x372a6c4c3370672 0x23d447543bf877e) (w 0x193400048f58036 0x3a3c2cf8c8e9d4f 0xde416082d91af2 0x91c6c48241048e)))) (q (q (q (w 0x167c7474d798d06 0xb0416f8c8f1aee 0x2d041bd837d0672 0x39d22cfc6831af2) (w 0x9a46bbc247066e 0x167c170837d06f2 0x90473a459f918a 0xde41bd82d903b6)) (q (w 0x167e462859f0676 0x91c16082d91121 0x373c4ae48918482 0x22441bc8989006e) (w 0x8201bc24b048e 0xb841bc835901ca 0x861258241006e 0xb8434188f51c7d))) (q (q (w 0x86010837d0582 0xde401bc3491ce9 0x90412380211122 0x23d47128bdc91eb) (w 0x3b3a47ac021048e 0xdf41a68bdd85c2 0x8447a8b4106f6 0x1e5a010c8c50b3e)) (q (w 0x84568880117ee 0xde416c8e748b3f 0x362447ac241048e 0x32fa2cfc59f048e) (w 0xde401083bf188a 0x91c73a4c4585c2 0x35de10b8d76997f 0x167c1708379188a))))) (q (q (q (q (w 0x2edc127825c8b3f 0xde447a81db05b2 0x362212ec59f0676 0x9741bd837d05be) (w 0x167e0d1872c84bb 0x1cb61bc824106b2 0xdc12e8dcb1122 0x904123889106f2)) (q (w 0x462448c25d1b96 0x1cb208bc5b7022e 0x372c1238e2505c2 0x2244170837904ba) (w 0x33f427a885c8233 0x16cc2a388051282 0xc844558e3f09ca 0x845ee834d1312))) (q (q (w 0xb041bd8b4104ba 0x8608c837d05c2 0x199432683bf1951 0x46465686f08233) (w 0x3b4c1bd40218042 0xa9c1be425d86f2 0x47212ec25d1b8e 0x2bfc111cd190446)) (q (w 0x97613b825d0b82 0xd62153c0211156 0xde412582410fc2 0x8412e8dcb06fa) (w 0x2eec3188ea48ccb 0x1b2c34f869d040a 0xb6416f8a711caa 0x1fdc43d86650582)))) (q (q (q (w 0x228c15389a51006 0x25e44c5896d1232 0x372c329898111e6 0x216c27a802104ba) (w 0xda153c93b1312 0xdf41bc82470482 0x19961a68a4a806f 0xdc16c82df1caa)) (q (w 0x9746e5896d054e 0x167c1bc40378042 0x90473a82e106fa 0xdc170837d048e) (w 0x8412e8dcb0cae 0x19346918bee806f 0x191c2e2827715fe 0x192401080370de2))) (q (q (w 0x25b41cb4021806e 0x15e42b786c5006f 0x97654085b70b66 0x2c6409d86c90935) (w 0x5a40b28ccb14fe 0xa9e01080f912ba 0x2b6c0db80850451 0xd740668275057a)) (q (w 0x3a14153459f81f2 0x594157808d024e 0x3e42cf8ccb02d2 0x88a153c8c50042) (w 0x17141538aff04ee 0x39d2111c8c50ca6 0x9ac4628269035e 0xb844da80ed057a)))))) (q (w 0x32fa111c0210446 0x8ac3ee42698482 0x9a4010826d01f2 0x3e415d422b8446) (w 0x84462822b04db 0x457 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,9003105612987612209333),(10,13892796561),(12,75264598406563314047271062),(13,516155),(16,76171477184658633355427934),(17,7674741834561635860620),(24,891813343278465159),(26,3122240455364105195389349438561857214248787978),(27,131955624083656),(28,299610809426589934044477620249),(31,954875282531164297),(35,14698373270),(37,76473192009122789901680778),(38,5132066197314388150353245138157755),(46,128657693171867),(48,203543699298603833271004418297796624095009789440016390),(49,13651113095330943262770),(54,1139544311555596466),(55,9335169527061702738093),(56,66498447057536491931697290),(73,8966135553199758000274),(74,673463562802440916150167601159),(76,7379494858986439647366),(77,114910240563337),(84,1121529912375042229),(85,12416393279),(88,282280555164959807612756787240),(89,65289816507438526236926088),(91,132506252288153),(98,1581151),(99,119860593279071),(100,783709904556269601),(102,14429921343),(106,1121520016770400409),(112,968367938397724810),(117,111829918476942290041921591),(131,869296994879168658),(132,12550848575),(134,55919313100224310939861132),(139,557138306461838821665126088838),(140,1085473625350701150),(142,1094477526137757862),(151,1630361895557636173),(152,986394433816969373),(168,8154433764214355206280),(170,68916778546300497022845068),(171,869296444452053046),(174,1013422628717961364),(194,73148683047312037668110543),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,1040449725516931207),(201,106115489980559),(202,95117554827398),(203,99515601338502),(210,194621209362531),(212,13208413748962376736809),(214,76473524203656097062863002),(222,12617998490),(223,1035923583082487942),(224,34760233285634986286137366),(225,12885680192),(226,623996742240588306150480822446),(228,133605763907758),(229,6937420966373282454330931436748870),(234,76171513983568989845381297),(236,623997044361407791257462661287),(239,7140022271286031101436025530712096),(241,131957033476281),(242,128103306305670),(246,19949416044135956002979846),(247,262473513392650549699564290058),(249,1080981022584717456),(255,1053944579064430763),(256,1053937981860438154),(257,1053944578930204810),(262,212523165492200682788326650029407069528578917757329434),(273,5111781310923742043900258867478622),(276,968376736503939206),(277,343045836833112708386058747253855500632158),(286,792320313167227027617246085137),(287,30225064172449968842620944),(296,139104932995265),(297,1974499),(300,1040450275608510665),(302,8929305119295547302045),(306,1040450275608019079),(307,1089975025887764626),(308,1080970025522045103),(310,118209849516210),(312,1139544311555645621),(318,837769598330101906),(319,1089971177462849682),(320,121506236194840),(321,8929066404872709161106),(322,12322848430735546228806),(323,819741454247182390),(324,940931148534558564588705980448),(325,1425510),(328,136902151209113),(329,139104060121269),(337,972895730502123655),(342,101167351906343),(343,118209782104209),(345,12953452601),(347,105565331505246),(360,96718788228419618550841369),(365,842273747109109913),(370,601703846640862854327546560650),(378,123709555286215),(385,2596381180735400438303842004852758),(386,316947410474810426097557692478),(387,1414163272303001642),(388,1414163272303001626),(389,1414163272302936090),(390,4722789853673566847002),(393,1135030266030686301),(395,120407731691654),(407,1026944424931295389),(408,8412728729038447386824),(409,132504104665233),(425,1139544311555875029),(426,8412683688093364576391),(430,118209782366271),(432,616566985831122729758635704488),(439,7600761188634916823101),(447,8965959886421984624774),(448,309520072064607570598071566368),(449,2028466290842674116885172300431366),(450,70730203804383279225266238),(451,108211921663782136048042022),(452,76473745663680668939780273),(455,11437499272096421175318),(462,8966176069101918019757),(463,134703127953589),(465,16617195862012337906097615703833329682),(466,1094498968963309715),(467,9187505493132019638479),(468,1013428127551529110),(469,14698537099),(473,8634112159971199967296),(475,119310837670039),(477,1035947225669755014),(479,869298643609649246),(480,108816532174561988472799270),(481,106115422945461),(483,103367400792108542938767439),(485,827009236169686802115452338255),(488,1121514518809747640),(490,1135044011537080521),(495,103366643605651),(498,846779546028187787),(502,990912328303329419),(503,1121521666642018508),(504,8929237562002467578061),(505,1094477526070509718),(506,1058469622188712090),(508,12550643854),(510,1058449279075721355),(512,599233709255209296722970951818),(513,837768498281513018),(514,96717644530288698296041497),(516,124524082079557739037982752),(517,1639378441399263276),(519,9335151511563211866289),(520,1013428126947156118),(521,8929215044004330766538),(522,69521204589668203077222534),(539,1121521666642092236),(541,9039877491848988205263),(543,14362722399),(544,2332704912893443004169322554933273),(561,1085492868750647441),(564,13651108587333000773682),(570,1139544861915488429),(572,2028466291749516073564784185065478),(574,139104597278893),(575,940909693458729988909940834361),(576,12618009843415447429145),(577,8929282601297611768013),(582,990912328840200339),(584,69521315270132641979064454),(590,12349530259),(591,1121530462131069129),(595,1116992773347090489),(605,56826155056903920744022156),(607,69521536631065378811396296),(609,299616552599009877521965965362),(610,284758551601733291994249576486),(611,55617118538808251510825103),(616,990912328303599755),(619,284757342233196325944452268046),(621,1103507267595632840),(623,74055672591451736891768982),(628,120409141239978),(635,4612208489316584243260),(637,12987052816778052313120),(650,1085492869623152793),(651,1121530461929537689),(655,76171514204262965718819000),(660,626472622208501129055070486728),(661,14020088512500852293692),(669,842264949606695046),(671,8302021236950171861131),(686,1085492869623152852),(691,8412584596254762442891),(707,9335115476167445512380),(708,1135030266232520860),(709,133605831188693),(712,599229175598796675348692066443),(713,12618090910408166268998),(714,9187568552321285021865),(715,4464535439940503601184),(719,968376736504209471),(720,101167351849095),(735,16242262243),(736,1859759),(738,15705358563),(739,16242229475),(740,136355885244595),(746,16711983320),(750,8265136760399987286172),(751,1053937981860438171),(753,9187505493132288057501),(767,9335169527061367455961),(768,921139219441970303187357696050),(769,1121528813870317752),(774,5132066197314019215469570044534936),(775,1080992019110232232),(776,12282208403),(777,9187528014429429596364),(779,136902151209143),(780,517286689427102108695301729244003095109658),(781,297140974714950986839901093940),(783,1026942225639629000),(785,15906685155),(786,9335174031210683580598),(787,12322888959833724805134),(789,981890284097585215),(794,1094493471136735379),(795,103916131229862),(799,139103322202320),(801,42041866003513379386973340070493716653),(802,1080994218401956012),(814,75264635363083714307678375),(815,1135041812513890484),(816,128657558978707),(817,9187532497135450030186),(818,106114617548957),(819,73146875104243433854066857),(820,36573585135081780064796704),(821,130307833077937),(825,1053937976423866443),(832,134705611301043),(833,1117015867252736089),(843,227808473316528056540720521230),(848,1121529913046376658),(849,435603470956614993224499058610609563566112),(850,118211795427475),(856,1139547611231748280),(858,9335169527061367193780),(859,1117027414004367540),(860,9298262511619103187123),(861,1135043461982617780),(863,9335174022963675209935),(864,1085492869623152855),(866,1089990971021205705),(868,8855450582408893153424),(870,12282175630),(871,9335151511563211866284),(873,8633945524040772264110),(880,13892763793),(881,4722789854223926640666),(882,1121521666105204940),(883,104575551798932480008347677),(887,963865984279191577),(888,16174760030),(891,96217603424391),(895,284754923422195782868470538262),(898,233105055793214),(905,14351864145614343323654),(906,13651153631026661179442),(907,1089970077414260850),(908,14315123789751604543522),(909,15089887040847405711394),(910,1026944424931451080),(911,626471413208682846405227020459),(912,3481959),(913,136355885326525),(914,3547451),(915,1013428677844312214),(916,1094493471136465043),(919,10335953035),(920,3547417),(922,3547421),(923,38689205319407381120532512),(924,14794739135668052885538),(925,1835103),(926,237503102304318),(927,3187043),(928,11745312907),(929,851282596369686674),(930,1094477525197996179),(931,1026942225236975816),(932,8412584591307564245127),(933,133605830336563),(934,2089328376143321542761969745133590),(935,1040450275608289415),(936,13355924648406880313355),(937,92918531571846),(939,7896134288640320413774),(940,2810167),(941,3547447),(942,3121467),(943,1135028616763613340),(944,3039547),(946,10334953487),(947,1035908187906162790),(949,8523364136590689566854),(950,299616551602750575809202159648),(952,3547457),(953,3039575),(954,9335151511563212128465),(955,626472622208523650349258932401),(956,14942313105852063088706),(957,6936818041062713122950),(958,131951194357894),(959,15052993570294320398402),(960,1139536065151566024),(961,702641815480746012),(962,14698127510),(963,6789199049178161004692),(966,3481935),(967,3514703),(968,1085473625686335657),(969,3187027),(970,12618090910408166268950),(971,1135030815786868892),(972,3383639),(974,3449175),(976,3514711),(979,3383643),(980,968379483135492160),(982,136902151110809),(983,3514715),(985,8597218685024632193230),(986,1116972981198831736),(988,1261583),(989,12282183833),(990,3514721),(991,599229175598864247485581377675),(993,1053922586415644778),(994,1026938926232289433),(996,3449191),(997,316947410622438425180156444710),(999,125359158403281),(1000,4612122917624927993888),(1003,139101174366365),(1004,3416427),(1005,3481963),(1006,8929061901822569136274),(1008,8966198589848968142992),(1009,1089998115900416135),(1010,7084382990303103352984),(1011,977373487780929670),(1012,3449203),(1013,8929066404873044705419),(1014,100065894080566),(1016,2535600816705830098665558319235104),(1018,100949254004974105169363023),(1020,8929206035155875692742),(1021,133605831123122),(1022,1117012568180719711),(1023,8634085150470546735193),(1024,123708749971630),(1027,38690238436163497690366014),(1028,102816753819802),(1029,38689094508322055652769824),(1030,783712107270774817),(1031,8965964399367460831366),(1032,230906032537662),(1033,9298167934925336166493),(1034,12282183827),(1035,11585118278274758623261),(1038,75264635363083714307678358),(1044,963883579619401744),(1051,9298248963432396005392),(1056,684627416971264024),(1073,837771247530205330),(1079,7895909108658951888924),(1089,27808651550416138681237526),(1090,136902151110825),(1091,9150454358654328406168),(1093,792320315380849830561017430048),(1094,1425514),(1095,927821796849270862),(1097,539769061058762446553242501160),(1098,981864992377716826),(1100,1008886590141939808),(1101,131955758317663),(1103,284757342233196325944452268058),(1104,75264561522086766345658570),(1106,190773858123838),(1107,1026919683100868776),(1108,76473745663672971553325268),(1109,16107651135),(1153,1094503367748239538),(1161,8043708237934213775455),(1162,72538648572195291275821096),(1163,136904768684089),(1168,8154438261760695328822),(1177,846818694760842776950768074774),(1178,125908444364895),(1186,9298212975316300472413),(1199,846824135148410040490903928854),(1202,1035926881885814886),(1207,874058816234049331030387261527),(1223,1094495120404390089),(1224,1139536065151500488),(1225,574474002033400409435051335854),(1226,8634062630277010899082),(1227,1117024664016846937),(1228,1094478076094898330),(1229,828762948495523994),(1230,1026940026482163865),(1231,15100256345),(1232,1139547610225058000),(1233,7084252339176946802713),(1234,227057741840446),(1235,1008926723457204320),(1236,38690090862203211029659704),(1237,194072393007166),(1238,38689205319405182097276960),(1239,75264635363109006095352008),(1240,9003105606937009922230),(1241,69519986937908557633470598),(1243,100615380738099),(1244,1026940026280878283),(1245,1080983767806124125),(1246,235304079048766),(1247,1080949676838461499),(1248,10268819591),(1249,626472924366146514227314466984),(1250,105565600006207),(1251,102266258858047),(1252,1094477525801844870),(1253,118209782169742),(1254,11437526296992653131814),(1255,1135043461982617785),(1256,118211527385238),(1257,118761685926041),(1258,837771247731761298),(1259,9335151508261589835914),(1260,235228254685759019721720832026),(1261,8154325639884241059904),(1262,1026944424864342170),(1263,842269349062525062),(1264,123709018415257),(1265,14429659278),(1266,14429667481),(1267,1139539913106481325),(1268,788214607453536334),(1269,13892968602),(1270,963850593868234838),(1271,6494042137350181625991),(1272,788223404620783751),(1273,1134987380043858044),(1274,1121515066820534441),(1275,96718788228420168709439520),(1276,8929070911221921120426),(1277,8486186877131357364311),(1278,132506252411081),(1279,2596388618048186549767876863672352),(1280,3416379),(1281,1008911882130563130),(1282,138553499058305),(1283,1008926176184377434),(1284,9335169527061367455956),(1285,1134987379708313724),(1286,864771402066083904),(1287,837749804301860922),(1288,837755852756664378),(1289,9298028310144627409052),(1290,8412728729038447321295),(1291,1139536065151566031),(1292,846779546028163211),(1293,1139536065151492249),(1294,1139536065151606984),(1295,139102986444973),(1296,1121502422637977753),(1297,119861130412127),(1298,1139536065151590554),(1299,1139536612692541596),(1300,599232499111764944048062873734),(1301,1013426478418354380),(1302,1116998273120706712),(1303,12885540928),(1304,1026944424327389391),(1305,7121262966551994310710),(1306,125903880405126),(1307,14362984543),(1308,12952510521),(1309,9298023808193931911324),(1310,16980418780),(1311,9335065931624279081170),(1312,1139544860908986573),(1313,15234957336),(1314,819735405792378934),(1315,1026944424796725402),(1316,1892526),(1318,139101174358189),(1319,1139536064883155144),(1320,114852675792881974466011165),(1321,316941969755165787161733890065),(1322,3416445),(1323,13892796555),(1324,8412728728488557338831),(1325,14315123807345938333762),(1326,16980418748),(1327,828762946549137542),(1328,10336018579),(1329,12550611091),(1330,1139547611231617208),(1331,133606032556210),(1332,16309330098),(1333,1139516821147631770),(1334,842270997189091467),(1335,120409073827982),(1336,113643749955257344492765209),(1337,9597706318),(1338,1085492869623087313),(1339,102814740168794),(1340,96217603424395),(1341,102816082477195),(1342,114912858267798),(1344,15101264077),(1345,113811198787734),(1346,76473745668182069678473425),(1347,297137347420983308888509530152),(1348,2580791),(1349,1139547611231699122),(1350,14698602643),(1351,3416411),(1352,2842967),(1353,34760011924706101771681818),(1354,136352327803005),(1355,1135030815182258254),(1356,1139547611231748312),(1357,136354475802753),(1358,9335151511563212128460),(1359,132504104575133),(1360,67707889381477186628796509),(1361,990912328639307915),(1362,8929260079443331440723),(1363,1134992872366907451),(1364,8486340029205837258813),(1365,8929206021953145167936),(1366,1135002774078496829),(1367,95667310641286),(1368,824241204979908742),(1369,121508115734677),(1370,8634085096041432768608),(1371,16309330130),(1372,12765709902292852490266),(1373,136355549806721),(1374,15705333935),(1375,16711983288),(1376,1117015867252916313),(1377,1026944424327389329),(1378,1116994424628682904),(1379,9298172442927037055132),(1380,15100256337),(1381,9298010295746184970396),(1382,14698373262),(1383,788223404419432497),(1384,1117016417008984216),(1385,9335174031210079281335),(1386,3416435),(1387,1053944579265749130),(1388,1116998270905163831),(1389,828762948495360138),(1390,1090000867967975594),(1391,120960977617083),(1392,7600923318221502128187),(1393,13892763783),(1394,309521584070567438007828676663),(1395,986406529451647123),(1396,139104060407925),(1397,139102985822269),(1398,1058448728716075162),(1399,76473745663674069051441309),(1400,1117027414004408500),(1401,1013423729169449105),(1402,133604085973087),(1403,1094495670428459155),(1404,11585073225236054728730),(1405,1094498968963571890),(1406,1103514963975757970),(1407,76171477315281164759933111),(1408,1080977169931051089),(1409,4722789854223926706202),(1410,9298248997517256466510),(1411,1026944424797208783),(1412,13892731023),(1413,1139544860908855483),(1414,38689574245281106435366974),(1415,8043744287073070301279),(1416,119861130149983),(1417,1026919682631098536),(1418,1026944424662982860),(1419,68917073721256414755258518),(1420,8486470663288824971407),(1421,8486470663288824971398),(1422,7969898747490334834833),(1423,599231896087867832412541731028),(1424,120410617782426),(1425,119861331779735),(1426,1094495120404078731),(1427,864771402401628224),(1428,1058469622188753101),(1429,7084252354570109820987),(1430,8486326530506415587462),(1431,9039899997201130422428),(1432,1135026963334570077),(1433,8412710711340798935190),(1434,972895728220422279),(1435,1094498968963571893),(1436,1013428677844287695),(1437,601705055234623060131726942342),(1438,125908712800351),(1439,131956026753119),(1440,12953493680),(1441,1080970025589129360),(1442,10403078286),(1443,1204366),(1444,117661570023519),(1445,16175022170),(1446,8486484108109022879815),(1447,1026944424864284875),(1448,7896134285344537362527),(1449,1094477526070542490),(1450,869297544030929050),(1451,15101296841),(1452,76473524289237686672859340),(1453,100616790794378),(1454,15385534868678362488858),(1455,990912329109119178),(1456,8412683683694915035271),(1457,103366643826845),(1458,1139544861244612796),(1459,1121530462063894697),(1460,136905573990569),(1461,118211594494102),(1462,98416626581638),(1463,1094498968359362743),(1464,123709823754385),(1465,37783396492988639521259576),(1466,38689205319407381657403424),(1467,38689094629935189986885658),(1468,16617114724944771795730637837180223498),(1469,842273746773524627),(1470,1121520016703504534),(1471,8634067138824709456076),(1472,96718677547956825762299933),(1473,792320313167227029267520159773),(1474,120409141239986),(1475,7505387856700126030729720984199195),(1476,2028466291749516060052333485178886),(1477,1026944424662892697),(1478,94018647244934),(1479,134702725243050),(1480,62871522110316104501043340),(1481,1139544311153000629),(1482,14429905050),(1483,1035943925054292115),(1484,287236849347507371761057022026),(1485,1099011914909311159),(1486,14698127502),(1487,86321730297995),(1488,38689906390261073732845630),(1489,783712103579754587),(1490,8966176068551893532811),(1491,10537345171),(1492,871548477747684348347361263641),(1493,1139544312226742453),(1494,139101174431901),(1495,228707009282110),(1496,569517707998579937309006938246),(1497,316950432568012044583183843357),(1498,1058448728715903115),(1499,98967724851368),(1500,12766097243746845032539),(1501,2454431560583041301546289728946210),(1502,1026944424528707788),(1503,102816485294234),(1504,113809789468811),(1505,819754099772031030),(1506,7896026202252887867535),(1507,2332717292293872877564855278870554),(1508,102266258841655),(1509,130870831952070099947749405),(1510,38689094494807957900247062),(1511,316949223531480426020239458329),(1512,8633918497494601515146),(1513,118761685926023),(1514,29319919527920163474620441),(1515,5132051341127000919071551087108270),(1516,1139516821147631786),(1517,105565331505215),(1519,1139516821147680944),(1520,1139544861982597307),(1521,8486475169637500305608),(1522,8486470663288825380953),(1523,1121523865061089449),(1524,616567892894588977933727752392),(1525,1121520017039089872),(1526,15101239470),(1528,9187564045973885362352),(1529,235),(1530,130307229155533),(1531,1089991520709730487),(1532,132504104698001),(1533,869295345343209638),(1534,8966135536155247419546),(1535,221207),(1536,1139547611231781084),(1537,1121520016703463627),(1538,105565599940671),(1539,981904030141407378),(1540,1163287),(1541,15101263965),(1542,3579082729848245248025),(1543,14020628948305098539068),(1544,517270574809543096182087323228840905113660),(1545,10537255051),(1546,1094478076094881962),(1547,9298276039463033012434),(1548,891425031574011810672575840326),(1549,100616992120970),(1550,5111783787408652626005325860470984),(1551,6936818041062713081990),(1552,235228254685759019721519480857),(1553,1094473127419191359),(1554,12013715603),(1555,968369587530244159),(1556,118207634554904),(1557,106114483200145),(1558,69290938346567771454956415572857290778),(1559,106114684625049),(1560,106114214731921),(1561,139101174407321),(1562,15101239504),(1563,869297544366366874),(1564,106115422896285),(1565,9335174003719671251113),(1566,963870386151424146),(1567,106115020071065),(1568,1728659),(1569,1228827),(1571,1228939),(1572,1026944424595849416),(1573,1094478076094660755),(1574,106115221594269),(1575,564568667813847565138505597096),(1576,1121530462130938039),(1577,11745280146),(1578,132506184712273),(1579,1121529913046163637),(1580,8117522241875204046988),(1581,123708816728209),(1582,8892357587952868196564),(1583,916151800548492188690220367922),(1584,118761685434503),(1585,1139536064882999453),(1586,103366643761291),(1587,12765628834750780792858),(1588,981886983818403975),(1589,1228815),(1590,139103322112205),(1591,123709756670157),(1592,103366643761299),(1593,990912328639324365),(1594,1094492920239800467),(1595,9335079442422691332250),(1596,1080960127635415178),(1597,2170475350252355925755882562535503),(1598,100949106390483070995275783),(1599,3579091724402445123609),(1600,130870942632534542473691168),(1601,34760011924705551143452694),(1602,10066550799),(1603,1103514961828012178),(1604,8412728729038447386839),(1605,134156727500975),(1606,2028466291749552967052931537059858),(1607,1008905284121591904),(1608,1139547611231781052),(1609,8966144560948835467414),(1610,73148055835457595490033799),(1611,284758853980834210783664201807),(1612,8265109701964690702432),(1613,10067517575),(1614,120960977551547),(1615,98416425255046),(1616,8966135548799832473746),(1617,114852675792886373519163437),(1618,8892321555856643178700),(1619,12282085511),(1621,2535600817008061553569215545606169),(1622,132504104689837),(1623,73450582456316567458594962),(1624,4612109392530448449568),(1625,118761685434451),(1626,981902926401323098),(1627,38689094508320405579890717),(1628,8043465016613079097377),(1629,76473561110659443088392348),(1630,3039579),(1632,118211594018951),(1633,14429569159),(1634,42041784876348427154792627861454028955),(1635,75264598406562216347639958),(1636,986403781007851663),(1637,14429937811),(1638,106114953126033),(1639,136904298659993),(1640,14698004619),(1641,15369437304),(1642,1878064824006098994),(1643,128107534688406),(1644,73148498426729119146492050),(1645,120410684416142),(1646,1139547611231699154),(1647,139102919409821),(1648,100615448510550),(1649,963870386017198219),(1650,824243403734728790),(1651,101167352037514),(1652,1139531665762648237),(1653,9298249004114326233178),(1654,1121521666306465887),(1655,119861130420319),(1656,14631485535),(1657,1013430326440575130),(1658,12550643862),(1659,64986847187276621310918807),(1660,827016490278240968495615000590),(1661,9150287705671201398812),(1663,120409074057386),(1664,12322906976431257542726),(1665,968389380350853254),(1666,11745280135),(1667,11745304711),(1668,14698094739),(1669,1490998),(1670,133055739748507),(1671,12483682362),(1672,84122774093878),(1673,9298276039463032791218),(1674,9150566928848098377817),(1675,74959009283906837427200087),(1676,9298276039463032750258),(1677,105564861186112),(1678,864787345521631296),(1679,57493593705626474551430957115814404125),(1680,99517547561103),(1682,14630510679),(1683,105562915332160),(1684,10268844167),(1685,968374537145409671),(1686,864793943195304000),(1687,15503720512),(1688,12282282131),(1689,8486466149785069477952),(1690,102816753819818),(1691,8855378519866314449039),(1692,76473487157030168680571050),(1693,995415378779332754),(1694,11208409223),(1695,788210208400785510),(1696,1089998668676251814),(1697,106115154436265),(1698,7785368268453352464527),(1699,6715407572583371309198),(1700,100067302817846),(1701,833262149740863630),(1702,53199082445646305766228104),(1703,1008891537675518010),(1704,14429692051),(1705,8633913997743332073614),(1706,73450730012249808406995078),(1707,55919534564749182701256838),(1708,96217066496016),(1709,118209245298823),(1710,968374534997622918),(1711,73146875099735434166681735),(1712,9187505475537685807239),(1713,309520072064607570597802934301),(1714,120406858768467),(1715,13208386729564038815782),(1716,76169927396920719559073873),(1717,7600761199081552486428),(1718,827014676888993628745944915982),(1719,11745280145),(1720,11745337483),(1721,936828446616674440),(1722,15772106846),(1723,8855306454025066913967),(1725,14698274955),(1726,104576031423285595711594522),(1727,6789212565475876470904),(1728,13355924648408021327914),(1729,12765583798204147130397),(1730,8412728729038313152669),(1731,1135043461781430389),(1733,124806650757288),(1734,8412557571359201657000),(1735,1026919682631073959),(1736,1135041812513841332),(1737,1135040163111444597),(1738,41875732793879927379801613684080050376),(1739,1099011914909573335),(1740,1094495120471548039),(1741,1094478076094898346),(1742,1094477526137757831),(1743,68915671629080378624761991),(1744,103367622207080622914215958),(1745,5132063722038993922395282962063532),(1746,9335151511560124752044),(1747,1139547609755197624),(1748,136903225057464),(1749,842270998262898835),(1750,37783396492988639789695036),(1751,40378910957826702094111176657683841050),(1752,9298280542513306992820),(1753,1013428676367556761),(1754,9187577554575019221164),(1755,7626810007715158032282968411603000),(1756,1121521114201645228),(1757,626466575550026989830371754123),(1758,100065759191064),(1759,810742502202212376),(1760,14497218655),(1761,1053941280395296874),(1762,9298140877039728304144),(1764,927840490828922958),(1765,12483674206),(1766,47153494062834282639663137),(1767,702645114417979425),(1768,36573585135079581041541152),(1769,810742502202146832),(1770,139101174423733),(1771,1135043461982658745),(1772,10335936647),(1773,12215238719),(1774,136355549028417),(1775,106115489980561),(1776,113261912113215),(1777,1099011913835569335),(1778,124806113878154),(1779,106115489964177),(1780,130869798934401972481490969),(1781,12617998493),(1782,123315045737123898500644930),(1783,11745312913),(1784,10537279627),(1785,1121530463808970936),(1786,1121521666642018461),(1787,1753174),(1788,487304456093550977346198510397108112375842),(1789,123709555335313),(1790,8412728726288996737169),(1791,1026944424595398801),(1792,1121529912375124149),(1793,136902151151773),(1794,1026944424595849361),(1795,8412728726838752960665),(1796,64684246752438998931751055),(1797,7121240444704224657556),(1798,227057741840443),(1799,47153715432770366409023521),(1800,139102986346675),(1801,1026944424863801489),(1802,1139547611231649980),(1803,1139531664621772981),(1804,316941969976580762539573641245),(1805,136902151209141),(1806,950361788171845811),(1807,1139544311153205436),(1808,132506252443793),(1809,1139544311555612853),(1811,1121521666641600657),(1812,1121521666642116812),(1813,1121521666642116753),(1814,1139547610225057937),(1815,9298276025712023183453),(1816,76169411027718040785748122),(1817,62266321312731439733334087),(1818,9298262516566905512115),(1819,8043708210992957235217),(1820,75264635291046463315312792),(1821,1135039057962213437),(1822,6604510890821396422682),(1823,623996742129952812826934886456),(1824,1035941177416278155),(1825,38689869402176441069002778),(1826,54105001920977349363826743),(1827,8633778838071021232156),(1828,702640713217089569),(1829,113643491624268673533354039),(1830,13208332681419566997542),(1831,84672664182919),(1832,74960116241692341310070841),(1833,810742502202245148),(1835,7600761173241754034209),(1836,29319919406308679481688093),(1837,1139540461855793340),(1838,1121529913448792245),(1839,7084252339178893434944),(1840,1026919682966642856),(1841,1139535513248047272),(1842,9335169500120178032760),(1843,9335151511563211907253),(1844,73450656238788712510881960),(1845,138554572284001),(1846,344406966300796451057163960318324695769256),(1847,106115422855313),(1848,1080969473886527521),(1849,981883686357368922),(1850,131953476337832),(1851,1080990360245231687),(1852,9150512885652569923662),(1853,58491062362195244701993486051009331232),(1854,76472970675220451356410024),(1855,626455997486016870419141066920),(1856,54408008319310178454085665),(1857,139101174341777),(1859,1135039057962475613),(1860,9298122867041077305433),(1861,6862873421734660751393),(1862,136902151053457),(1864,1080949682677227553),(1865,626472924476817994559859818664),(1866,8965959893569615552647),(1867,69521167673662056447795350),(1868,623996742240606324399093170361),(1869,1022435325195247754),(1870,5132063721434125112150308842307734),(1871,76473745663672971553079447),(1872,74961665925842512922214550),(1873,14429913271),(1875,16174006334),(1876,66196326490279354777616518),(1877,1080981568514433113),(1878,14698029195),(1879,1040432681274458250),(1880,12282110087),(1881,4868164588112561889132734195630142),(1882,1094495120403906699),(1883,73450803871286449283686566),(1884,8043618171440365453455),(1885,14698340499),(1886,53198934853679317580349574),(1887,73148092724462484783751307),(1888,1139534415481471184),(1889,8264848490437457002592),(1890,106115422937269),(1891,284758551601751309691830812694),(1892,614090803336724210853124178064),(1893,73148720008353628869181578),(1894,58337607614445821954859142),(1896,6937153602757642903437406078885910),(1898,9335146982121907085480),(1899,8486484144393913065499),(1900,842273747645841542),(1901,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae425081a71bf1 0x16f412f82611742 0x36b437486310c66 0x364c4c08c5f11e6) (w 0x25e44c388a31232 0x20444018ad50f92 0xc8445589a5175e 0x88c1bb898b1312)) (q (w 0x1594403422b8456 0x9745dd887b0c62 0x265c36384f904c2 0x260442d8c5f11e6) (w 0x228c48c898b1b26 0x39d41028979130e 0x38fc3fb8ad509ca 0x8445589a5175e))) (q (q (w 0xb8416c82c10446 0x8164c4822b05be 0x88c6e5826906f9 0x8ac137835c8457) (w 0x9b2115c021040a 0x41be826904de 0x8ae10280210456 0x365c24786591d31)) (q (w 0x47c30c86e284bb 0x231412e894d0ab2 0x200c4c0898b065a 0x6c5d78a8f134a) (w 0xdec1208dca84bb 0x39d412e887b069a 0x8ac16c82df11e6 0x81411185c50042)))) (q (q (q (w 0x199a010c2231aea 0x311c0a042058336 0x195c6e5422382ca 0x2b0c58a87268457) (w 0xb94660425d88c2 0x1a32130c055000a 0x9e427185f31bae 0x2ac42498d310c6a)) (q (w 0x5940b4805504c2 0x195c462426181f2 0xafa010c02104d3 0x6ec1da81e31d6e) (w 0x5a45588cc104ca 0x3a8c3088165024a 0x9641cb426581f2 0x3a8c132826084b3))) (q (q (w 0x9962728cb284c3 0x372c0108cad0231 0x81616f82048233 0x86010864d0231) (w 0x3b141bc82df1cd9 0x466010833d06f6 0x194410081991da9 0x366c5eb831b00b6)) (q (w 0x8419e811904ee 0x39fc32386d28233 0x3b5419e879100de 0x8419e81190f22) (w 0xdec76287768233 0x8408c8653067a 0x7c45fd8e7e84db 0x366c2e2806d0462))))) (q (q (q (q (w 0x1934136865304ee 0x1b6010833d0232 0x362c2eb88a70d11 0x372a08cc4750df2) (w 0x13bc4ae426d80da 0xdf2153c9891276 0x47c63342e1848e 0x128632c892885cb)) (q (w 0x8146ea8a4d1ce9 0x29346a18e74840b 0x194c2e282051c46 0x1b6036802104da) (w 0x1b6036864d04d9 0xde43bb82df1da9 0x372c6ea833d06f6 0xdec33586fc840b))) (q (q (w 0x9b62bf83510b6a 0x84036864f0409 0x1b4324806d0cae 0x8160668ea280db) (w 0x3a8227cc1f11625 0x9e4079868b096a 0x20922f9c4930c6a 0x4e42a1463182f6)) (q (w 0x5fc6ac466787f6 0x5f442346c79a3a 0x8c45c746d391ca 0x322c57f8d19023a) (w 0x346208ec2770b82 0x9dc5d285c517fa 0x9dc4d983f28463 0x9d40798b2c8e4f)))) (q (q (q (w 0x39436381688e5b 0x3b60768ab08eef 0x20160c78aff14bd 0x2c023bbc6110eed) (w 0x26cc5bd48079ade 0x1bcc2a1485d84ea 0x171402f8b9b0126 0x22465d2831b063e)) (q (w 0x23d618e83451b75 0x5924a0c1370e81 0x25043be49b38266 0x26cc3be49b581de) (w 0x23cc46289b514f6 0x9dc44849b38036 0x23d40fa8dba9123 0x26d64d9800091eb))) (q (q (w 0x37aa448c0091121 0x9d40c54a4b868e 0x1e0a53fc31d0636 0x212257fc133024e) (w 0x1eec3978bdd8c62 0x13bc26e8df697df 0x33845584bfb89ca 0x48c4dd4bfd826a)) (q (w 0x121c3454c45826a 0x3b607688409953 0x1d4c0cb80ff05f9 0x23fa076c0ed14be) (w 0x35f447d4cad9cbe 0x442659c90911fe 0x12823f3c1150fce 0x24ec15384cd0742)))))) (q (q (q (q (q (w 0x5ac4e587a1019e 0x25e42ce8085137a 0x13941e582a68943 0x2c044de8dd10f1e) (w 0x5ac54180811252 0x1674250877d01de 0x51a1e5c9b51366 0x396470c87330122)) (q (w 0x35bc41a8327134a 0xc9c01c885b01ca 0x23cc43d894d1376 0x242c09b81250272) (w 0x2fec5ba40398236 0x1df405c80c1188a 0x26cc03683cb0072 0x1ddc43d4039936a))) (q (q (w 0x242c01c8e7102ee 0x272a01cc06d136a 0x3bc5414091810a 0xe601c8988828f) (w 0x1ed21e5c8910461 0x1ed2250c133026e 0x25bc2d447779be2 0x192c2ce8ac1116e)) (q (w 0x25bc5d188b892df 0x294a1e5c64d0796 0x22d440f83a107ce 0x230456088c3116e) (w 0x12f40ad496f8b3a 0x12f6325803882b7 0x37c425e864d12dd 0x24aa1e5c0390796)))) (q (q (q (w 0x191c1e544bd8742 0xf2e01c8b4b0072 0x126c1c684ab0829 0x21c3938b19082b) (w 0x244e5809101f2 0x3bc42e43cb8796 0x11dc234496f955e 0x19341e5896e88d3)) (q (w 0x12f44bd43cb8072 0x2c6a25ec795099a 0xf2c6e54415882a 0x8f616a823c8797) (w 0xb5601c864d0795 0x1a8a1e5c6f10071 0x2422351c9a50ed2 0x243df496f8c8e))) (q (q (w 0x25ee2748a7f00be 0x2fda4d9ca1914fd 0x19346e582d5172a 0x8c440249b58072) (w 0x201669988fa8463 0x150424a82310795 0x378a1e5c2d5136a 0x8c418d84950e46)) (q (w 0x26d41e58dcb04ee 0xf2e01c864d05aa 0x191c0258b251121 0x26d46e5827716a6) (w 0x193401c83cb05aa 0x4cc557404b8072 0x372c02581370096 0x27b2025c0390c9a))))) (q (q (q (q (w 0x38dc41542d581da 0x130409c8bfc8797 0x2fc06086909123 0x59407280c8936b) (w 0x5f440c40c997de 0x20545574a1982fe 0x326025806d0192 0x34b409b817715fd)) (q (w 0x12c0368dcb14a7 0x5dc3c1404b8192 0x29fe2de8d808193 0x5d44124ac191f6) (w 0x12a592ce4910d6 0xc22025c0390c9a 0x1dbc3b1836b136e 0x1cec284874e972b))) (q (q (w 0x2e8c32a8a229747 0x239c610884a97df 0x37dc12f859b10da 0xb8c17482bf0386) (w 0x3abc07a81290582 0x2e8c5f7813b0caa 0x46c00280030376 0x11f41ab86fa9747)) (q (w 0x2b8a5f7c6a70ada 0x3d46828b4901ea 0x2c1e583873a97ef 0xe5c60e8bf50b0d) (w 0x1f722c3c73b18ba 0xc4415f4bfb800a 0x2fac2ea858717f6 0x14dc242802f075e)))) (q (q (q (w 0x142426e8d9909c2 0x2e8c39d8bf701f6 0xc5878ae2805f 0x3182017c02f1446) (w 0x1cec01780fb0a12 0x2240458b48805f 0x161e01780f502d6 0xebc1cb8c0319e5)) (q (w 0x137427085d5090a 0x1cec2c380fb0a12 0xa46724b0f805e 0x161c07d850909c2) (w 0x1cec0178b0f1a4a 0x194c21f402f8006 0x161e682865a887f 0x161c587c64d1691))) (q (q (w 0x276221fc0f5087e 0x166c43688e702e6 0xb0412f81c31bee 0x10fc0dd8eaf057e) (w 0x14001811b0252 0x314758882901ea 0x5ac0448b48887f 0x10fe07a843f0b0f)) (q (w 0x3d421f813b0b0d 0x1aea21fc0f515c6 0x2cdc6cb8501147e 0xbc39d848f1b32) (w 0x12141aa402f887e 0x1cec58a8bd309c2 0x10fc07d8ae28b0f 0x1f7409d89ca9053))))))) (q (q (q (q (q (q (w 0x3ec00281b70112 0x10fc414865b13b3 0x1fc2414c5c5005e 0x2cde46388cb155a) (w 0xbc07d800519b1 0x10fc414864d0b8a 0xbe21f80fb008e 0x17dc32481e30579)) (q (w 0x1d3c1da848f0b7e 0x3ec01781bb0322 0x2adc2c3402f887e 0x11e39d848f1652) (w 0xbc02389d9117d 0x2cda0f1c43f01f6 0x33622fbc8c90e06 0x78c2c383f50276))) (q (q (w 0x11c002873b13b2 0x193c21f80fb005e 0x121c1aa402f805e 0x1cec58a8bd309c2) (w 0x2fdc07d8168808f 0xe2c6828af483c7 0x11e5fb80fb008e 0x78c1aac0051929)) (q (w 0x2fdc07d802f008e 0x2cf404581e2808f 0x33aa017c02f008e 0x1122023cb050b32) (w 0x1d4c1e783fb010e 0xa6436882fd0a46 0x394077802f160e 0x1cec3fd8a31018a)))) (q (q (q (w 0x295a0f1c5c50d12 0x78c15c8a5f062e 0x6320f1c0ef005e 0x3bc01781e30756) (w 0xc5e1d58a3483c7 0x78e01780ef03c6 0x2aba1d5c1391781 0x78c32c83ab005e)) (q (w 0x223a0f1c5c5074a 0xeae0178ce10b36 0xeaa1fac1f9063d 0x17141d28b491af6) (w 0x78c5a443ab83c6 0x2d4409c8a78887f 0xe940f183ab087e 0x226c328802f0b8a))) (q (q (w 0x305c1e8839683c7 0x14f42b6856b0ad2 0xbc39d82b11d52 0x123c34883a5156e) (w 0x6342b58aa28757 0xbc39d83ab162e 0x123c34883a5156e 0xeac07c8b1a8757)) (q (w 0x13721d5c48f005e 0x17145948b1501f2 0x123c55b873b0756 0x3e467841e383c6) (w 0x1ab465443ab83c6 0x14045918c1687a3 0x1aa45f4443f8a12 0x9e424986908b0f))))) (q (q (q (q (w 0x1d3e32c81c88d5b 0x33c439d83ab0752 0x311c55843a983c6 0xeac6788b1b0926) (w 0x78e0f183a9005e 0xea6004813f0f7d 0x12621d5c6591451 0x1cec2a285430ad2)) (q (w 0x20a632c8b968f7f 0x19140cf821f0c85 0x15b45bf84851412 0x196445f46438e76) (w 0xfde1fb853c93b3 0x67c10f8af116c9 0x191229ec56d0bfe 0x15b42ff853d030a))) (q (q (w 0x12320c2c73b07e2 0x39417e43f1826a 0x6240c68a5f057e 0x3322246c1970ea6) (w 0x4d40a3816b172e 0xfec3df414781de 0xbc0a3877d0272 0x22440b2414783c6)) (q (w 0xbc0a383fb81f2 0x3aec6688b50828f 0x2d2229ec147005e 0x3aec5a8853d010a) (w 0xbc1fd8147005e 0x14f61ea846c828f 0x272a3dfc14719dd 0x138c5968447017e)))) (q (q (q (w 0x3e401788290cb2 0x1efc07c802f1562 0x21c11483aa9053 0x1efc07c88290012) (w 0x272a043c1e3005e 0x2e5c06082bf046a 0x3e458d84150186 0x78c0a380871446)) (q (w 0x51e3258087805e 0x78e0a38b0f010d 0x1db21d5c13907d9 0x3cc24843ed866a) (w 0xfee01783fa8923 0x166449747bf83c6 0x311c489482992a6 0x2c6c043864d172e))) (q (q (w 0x51c0f1802f01f2 0x51e32a80878f7e 0x51c04386571691 0x63c74d8c7483c7) (w 0xfdc5bf45bf8b7e 0xfee1fd81e287ef 0x29b23dfc5b50e75 0x8a61148277026e)) (q (w 0x138c55885f51a61 0x5940b48d0d00aa 0x21c0f180f9005e 0x332c13045f58f7e) (w 0x141c02a8a1d1562 0x16dc0b281690a12 0x2cf4017873b0bea 0x78c0a383fb01f2)))))) (q (q (q (q (q (w 0x244a0a3c7bf010e 0x5940b480c100aa 0x21b42cc887083c7 0x16663818caa84c3) (w 0x51e0438649028d 0x142458a84210bfd 0x6e469889128beb 0x5940b4876b00aa)) (q (w 0xbc39d85011586 0x2cf404380f9028e 0x137401781e2828f 0xfec51180f9028e) (w 0x2dfa017c0870caa 0x2fd4321408798e6 0x51e53a873b1412 0x19f20f1c32115f1))) (q (q (w 0x10ec4d743fb8ec2 0x141c4b983968877 0x36544d745ff8a12 0x20a402383ec8c87) (w 0x19340e440478e06 0x6f23b0c73b07db 0x5cc40c476b8276 0x244e07b8c9a9053)) (q (w 0x2342023c16f008d 0x1db2490c02f1242 0x361c43a833502de 0x1394198870312ea) (w 0x1db639d856f0ada 0x28262478ab70661 0x1db4514c0c50385 0x142c14082cf1412)))) (q (q (q (w 0x1cec280856b0bfe 0x11c3b08b3e8bff 0x70c58a857d04c2 0x139459e8a1d018a) (w 0xa042ff87fd059e 0x1efc490873b0a16 0x98629b8164808f 0x1cea023c0471b81)) (q (w 0x193406347619d82 0x1db60738d6e818f 0x1efe1c8848b16fd 0x288c3fec71d0b69) (w 0x11e39d8047126a 0x24865a88d071691 0x11a504c4f51095 0x206a51ac73b0e9e))) (q (q (w 0xe0240dc16f02f2 0xe063818d931c76 0x1cec57980830045 0x8c40d83808047) (w 0xa042a3858d084e 0x196401784a71196 0x192c30f832f1452 0x16dc61a85b50a16)) (q (w 0x8e51a80470e76 0x11c01186591191 0x1cea011c04713b2 0x11c4ec80231322) (w 0x187e07887288047 0x262c4a685590701 0x21ec41a817310f6 0x1ca6414883c8703))))) (q (q (q (q (w 0x20a641a817910b5 0x8c39d83310b69 0x17fc2da43319b82 0x1cec6e0833111b2) (w 0x11a011c023005e 0x1cea198c02319de 0x2b8a2ffc3310ffa 0x342418b87fd81c6)) (q (w 0xcc42ff83950a46 0x8e01180471b82 0x288c023c5070b6d 0x1cea18bc0230e76) (w 0x2c44023c023008e 0x1ca18bc3170cb2 0xcc604f80a30432 0xe5649e859b1255))) (q (q (w 0x28da2ffc64d1191 0x8c39d85b70a0e 0x1d824c8c655127b 0x192c49e4185830a) (w 0x288e0bc800e8ec3 0x59c0b2808b1675 0x15b460b85370a6a 0x19444f08b570b8a)) (q (w 0x8c1c6802f0e76 0x14d64c88317127a 0xc5c0b385390891 0x16dc1e78b57127a) (w 0x17da29cc0230e76 0x129c29c80831036 0x70c272856f0502 0x196406285b716ae)))) (q (q (q (w 0xc5c011802f0e76 0xc5a0e1c535127a 0x1d84023893d030a 0x27840e140478a6a) (w 0x8e39d8023008e 0xbc469859b11a1 0x212c2cd884c808f 0x2da43f28688830b)) (q (w 0xbdc55f41c38db2 0x239a18bc1a3033a 0x37dc2cd80d70dfe 0x14246784047808e) (w 0x14d6011873b0b6e 0xbc38e80c5062d 0x16dc28e85190b6a 0x8e29a80230e76))) (q (q (w 0x16ca062c7031ac5 0x16cc39d43178a16 0x31e0638b3e8a6b 0x28c229cc3170e75) (w 0x1714011873b0b16 0x1cec22d896d0caa 0x26222fbc0c70046 0x31c22e845b0702)) (q (w 0xbc25380230e76 0x25b41978a2901fe 0x1cec22c845b0bee 0x10421c0c0c70046) (w 0xe0414080e714fa 0xa0606380230e76 0x16bc50b845b12d9 0x31c14080230e76)))))))) (q (q (q (q (q (q (q (w 0x2d6451e8a308503 0x1cec011845b08ae 0x16cc4b68b148703 0x31c011845b08ae) (w 0xa0667882810e76 0x104609981370ef9 0x116421d8655018d 0x14242ea8a3108b6)) (q (w 0x8c06382810e76 0x2d1c07e8168818f 0x31e0638cf08503 0x263c247871d010d) (w 0x10ee06380230e76 0x1cec232871d0d81 0x5cc06245f78046 0x2b0c43d8835018b))) (q (q (w 0x1cec2a385690ade 0x3dc63046ff8046 0x38ec09481588ec3 0x108c41487f10642) (w 0x142c2808b151586 0x364c37f853509ca 0x237c4c489870596 0xbc39d87030bee)) (q (w 0x566063843b0046 0x151c2b780c510e9 0x1dac47640c58e76 0x5e43f885990642) (w 0x16cc29c84e510aa 0x11ac6c3882f018a 0x25b47288d970e2e 0x6742ec81a112e6)))) (q (q (q (w 0x1c0c0ac81a30ba6 0x31c011802f0e76 0x25d42fb898a818b 0x31651480c7018a) (w 0x56606389dd0e75 0xdf41bd8ac51595 0x12142fa81468877 0x15b451e8087091e)) (q (w 0x31c011873b018a 0x115c58a8b06818b 0x31406380230e76 0xf52062c0c513b2) (w 0x8c2b6871d131e 0x51e39d85090baa 0x16ca235c5ed09c1 0x1cec0628509028e))) (q (q (w 0x29d444d40c5818e 0x15a401180c5126a 0x28ac063873b028f 0x107c39d80c70ad2) (w 0x4e449045358046 0x27742558523026a 0x24d40438b570b66 0x31406380230e76)) (q (w 0x11643a740878a6a 0x14e604380230e76 0x116c46f82cb1451 0x166601780230e76) (w 0x16645728acd11e5 0x1df40458539130e 0x31c54b866707e2 0x31449d842b0a6a))))) (q (q (q (q (w 0xdc01788df1312 0x21c22b845908b6 0x23ca045c73b0046 0x130c63b82630276) (w 0x16644c38693095e 0xdc0458381153a 0x24ec4b6898911be 0x14d406280c7005e)) (q (w 0x21c22c845b08ae 0x150a043c0230e76 0x1c743df408b8872 0x8c39d846514ea) (w 0x226c0628935018e 0x15bc0ac4381818a 0xe54023886d0252 0x1cec49a81850702))) (q (q (w 0x3146fb859b018e 0x25b450a8cec808f 0x1cec22d8087018e 0x28a402381598046) (w 0x5943308bc4808f 0x4ec062802f02ce 0x175450a402f818e 0x1cec04380230b5e)) (q (w 0x4ec017808b018e 0x8e0638023008e 0x21c28e81470b65 0x564063873b0046) (w 0xbe2568be28047 0x8a023c1fd0315 0x2a2457c402397e6 0x206c3944087871e)))) (q (q (q (w 0x211c0b788688117 0x31e56c88ce818b 0x254a0a3c7071315 0x5664c2892f18ce) (w 0x372a0c2c8a518cd 0x9427043818e82 0x1c1c4c440298052 0xfc62378b0c872b)) (q (w 0x272c27080290771 0x5fc413443981f2 0x23fa22bc91f11f6 0x20ca22dc82b02fe) (w 0x6c44544c382fe 0xe0609283808a6b 0x21c229cc0231149 0x23fa2ccc84f02de))) (q (q (w 0x5f442c459b9972 0x27f419745ed9212 0x1924017858c8bef 0x36ba017c75f1502) (w 0x199e011801b1c7a 0x1bfe01182ff0de1 0x1c0e1c5838d0b09 0x20b2261c4c312b5)) (q (w 0x1c5e50c885102f2 0x186a394c0231961 0x129422684510512 0x1f4439b877114aa) (w 0x8c39e8baf09ee 0x247c0c2895a8513 0x2ec5d841858046 0x182c5f344a5800a)))))) (q (q (q (q (q (w 0x1b6425289d489ef 0x12b425c868b18a2 0x319c1948908894b 0x6c5d78a8f0cce) (w 0xbfc115473b8046 0x2adc12c474f8046 0x199c39d8ae084b3 0x1dae1f389808e77)) (q (w 0x2ebc547852d1252 0x8c1ca801b0a8e 0xc243a586ea8f7f 0x305c23787be8e97) (w 0x1bfc3a785c50b16 0x39c23dfc6ff129a 0x2c34237895d13a6 0xee663083b88fcb))) (q (q (w 0x1fc6196811f0ccd 0x3462413c4670b6d 0x9f2445c1a30ba6 0xbfc6ba489b8926) (w 0x1efe01187bf11a7 0x1b52490c02311a5 0x15e42be85d50c26 0x26043f28288926b)) (q (w 0x1f0a144c67112ba 0xca414447e580f6 0x1a4c49a801b1216 0xe1443d83290dd6) (w 0x1fc452a89291216 0x1bfc00d8547175e 0x193c01187bf0d7a 0x2fa424f8df48513)))) (q (q (q (w 0x26bc1948c0e870b 0x17542a3875f10d6 0x233c181852e893f 0x33c07c832908de) (w 0x274437582c109b2 0x16dc3498da9079a 0x2ebc52a8a8f070a 0xcbc01185d50036)) (q (w 0x151c3f885d5093e 0x8c00d8baf14aa 0x2ebc52a8c108607 0x12ea24fc0230036) (w 0xc844d786ab13ca 0x46c1c98427093e 0x11bc256852f0b0a 0x2a3c2a3861f17c6))) (q (q (w 0x1c0c2c4801b175e 0x1bfc3df82890606 0x37c43e142898046 0x127e05d88628607) (w 0xee607c83b909c1 0x242a49ec5d5135d 0x1bfc14489918e16 0x162c2f486d48513)) (q (w 0x19fc4c949af8972 0x24d430283ad1b52 0x26bc2c6839704b2 0x2b1a2c6c5d50cae) (w 0x38324d7c75f094a 0x199473a49d98046 0x382a4eec2f10cb6 0x313c0ca8a19824a))))) (q (q (q (q (w 0xc841bd89dd0ca6 0x32c4ec88030dd6 0x1a4c17882f301ee 0xcbc1c28da913a2) (w 0x16344d785791c06 0xbfc2a38a810b6e 0xa2430f85d50dfe 0x398431643858f7e)) (q (w 0xde41bd82f113ba 0x276440186eb0642 0x161433f8747084a 0x24f42528be30d26) (w 0x16243818e030e9e 0x1bfc17f8547070a 0xe163df82890baa 0x129636a85eb0d0d))) (q (q (w 0x1a1c34482ed1135 0x37d22c6cc510db2 0x2fa436a875f07ae 0x27d444247478baa) (w 0xbfc4d749dd85e2 0xdec50c877c935f 0x124c065834d01ee 0xbc417984d91cea)) (q (w 0x16dc6d483cd13a2 0x12e435589af065e 0x1c244ae874f0e8e 0x1bfc14485d5070a) (w 0x129426c42898f7e 0x25321c2c4ad0972 0x264a144c6ff0512 0x3122252c6db0cae)))) (q (q (q (w 0x1d7c3dfcbe3095a 0x51c4c6499392ea 0x3dc1c08a0a828f 0xf3426c849313a2) (w 0x8c4ba832f0b6e 0x1d3c14482ff1326 0x59c01489f28703 0x2ebc547852f0236)) (q (w 0x124c011801b0a8e 0x258c5f18e6b08de 0x254c3a783810e06 0x1cda144c2890dfe) (w 0x124c11143818046 0xbfc2e2843f182e 0xa2425989210a12 0x191c4b647378e9e))) (q (q (w 0x2adc2378b0d12d2 0x1cdc6c289471246 0x142400d8547152a 0x1b413e47378512) (w 0x25cc44584930e0e 0x25d601181a3156e 0xbfc3f886f110f5 0x1c1c2ff47f18046)) (q (w 0x252a2ffc7f1072a 0x253444986470c66 0x1a7c34e85fd0bf6 0xb3c52886eb0d96) (w 0x269446a8a550fee 0x1c1c196806d175e 0x254442788711292 0x2c543a784070bfe))))))) (q (q (q (q (q (q (w 0x142c39b89751b0a 0xbfc00d85470a12 0x101e011828909ca 0x8c4ae8bd510b5) (w 0x2814621873a8bf7 0x1ec03e818c8bfb 0x46c34981630d12 0x295422d874b0dd6)) (q (w 0xca45d78b751402 0x124c2fe88ff1286 0x6c2e28c171646 0x116e0118a0509ca) (w 0x17f65028c430ccd 0x191c2fe83291215 0x12cc292854701ce 0x17f4323894c8bfb))) (q (q (w 0x12cc381854708b6 0x116e3a784070512 0x139400d85470bf5 0x116c37f890b0a22) (w 0xaba22dc289080e 0x91c44245fb8c22 0x17fe37f895c8bfb 0x223c5d78b5d1981)) (q (w 0x11bc66046678046 0x8c633852f0f86 0x8c33388a50d3b 0x20ac22a85a68d3f) (w 0x22544de807d0f7a 0x494091869f123a 0x278c07381650236 0x6c2a385250046)))) (q (q (q (w 0x12cc381858909ca 0xa2420385ff0e12 0x33347468b908d3f 0x26f43de85a71602) (w 0x151c70186ff0046 0x1c24213841f0036 0x1614381858909ca 0x109e28885ff0966)) (q (w 0x1a7a365c0230de1 0x116c1448407084e 0x2c645dc81648513 0x101e01189e301ce) (w 0xb82144c9210511 0x1bfc4c5442785de 0x1b9c43c42898512 0x116e011801b161a))) (q (q (w 0x187c26e80f91941 0x2ebc547845a8d3f 0x116e4a680230036 0xf3426c846f1252) (w 0x28742a386ff0b6e 0xa2417f857f144e 0x1cee6ee890a8e6f 0x1cea3a5c3af16c1)) (q (w 0x138239bc7370dfe 0x10e407c81411c82 0x260c5d488588873 0x26f458687bd12b6) (w 0x2f523f8c5470046 0x23fc4a1884f1a2a 0x17b44ad48938046 0x224c3f88b0d0bdb))))) (q (q (q (q (w 0x20ca3f8ca9b0a8e 0x11541d781630fca 0x14bc2d58c630236 0x2a3c3de896912b6) (w 0x151c5d789bd161a 0xebc3f248938046 0x46c63184c302c6 0x2c3429789691212)) (q (w 0x21ca452c0230a8e 0x5dc4a142e585ca 0x21b24bac8ff10e2 0x264e48f891d1b06) (w 0x11bc5d78a8f08b6 0x151c3a785c50d3e 0x1cdc54d82ff0036 0x8aa22dc0230dfe))) (q (q (w 0x27a46e5422b8046 0x26be01182ff03be 0x58c1d7807b111d 0x5f442580e70f8a) (w 0x14bc08d89af08ae 0x2ebc4de8a8f0f7a 0x247c49188fb18c6 0x2a6c00d85470982)) (q (w 0x22921d7c0230b06 0x8c5d78893151e 0xebc3f880e709c2 0x1cdc54d82890036) (w 0x11bc22d86ff0c3e 0xbfc3a785c50d3e 0x8c46986ff129a 0x115e1c585dc875f)))) (q (q (q (w 0x2a2a151c0fb0545 0x1c94184825f157a 0x116e6e58c670f62 0x175450e83d71341) (w 0x11aa2eec6a70daa 0xa5467b446b81f2 0xf442f58cbb09c2 0x299423589d51516)) (q (w 0x187c3538b690daa 0x10e44ea868887a3 0x1a9c30f83d10b8a 0xbfc22b83d194ca) (w 0x10e614483af0bba 0x1ecc344849310c5 0x318c3028cd70b8a 0x175453282ff0872))) (q (q (w 0xa241d786a70daa 0x10e6388890a875f 0x11ae38b8bdd1201 0xda1d7c921075d) (w 0x372a270c57b0aee 0x88c07c827d1916 0x8c73382ff0c3e 0x322c44d868684fb)) (q (w 0x372c34fc6570b8a 0xa2437f827c8e6f 0x1b439b427d875e 0x15fc37f8e671576) (w 0xbfc1d7828904fa 0x39c443427d8046 0x187c11180f90446 0x1abc39183af05fe)))))) (q (q (q (q (q (w 0x44a39bc28904fa 0x1f140b283d30296 0x318c2c1888701ce 0x1cdc3578723075e) (w 0x9f613e85d90512 0x9f403686f11575 0xebc17f87370afe 0x46213ec0230512)) (q (w 0xf4e0d1819d0bb2 0x8c17f8d7504f9 0xe5c25684d884fb 0x171421286050bd6) (w 0x362c73184751922 0x1b545b4858d05da 0x9f43538a650baa 0x9f614482ff075e))) (q (q (w 0x23ea1d7c5071439 0x3034425458d9cae 0x25a22f5c8fb11a2 0xfc64918ab707e2) (w 0x2a3c4ad82e5123d 0x151c1f88baf075e 0xeba172c0230036 0x5dc43d46f1944e)) (q (w 0x1cde0118b751216 0x25723d9c9bf1215 0x139400d85470e6e 0xa2437886ff0e76) (w 0x235a378c27d05fe 0x33c07c825f179a 0x11bc3498b330d16 0x6c2a38b0d1352)))) (q (q (q (w 0x8c4ad891f12ae 0x1bc42bf85fe8fe3 0x39c45ba45ff8512 0x218e011873b09ca) (w 0x17fc431896d1339 0x1bfc13e801b0a8e 0x17fe14486f10b06 0x1b43f882cf11ad)) (q (w 0x1382378c02312c2 0x2aec17244e18a0e 0xa2413e86ff09c2 0x143c378885085cb) (w 0x255c1728c630b06 0x139437f84e11576 0xb9614485ff04fa 0x2572270c64709c1))) (q (q (w 0x9f417284e10c8e 0x2a3c20342e58512 0x2aec00d874f175e 0x149437f80230b3a) (w 0x9f4259854708ae 0x103a203c2e50b3a 0xd441bd88870d5e 0x267437f8abb00da)) (q (w 0x101c2c1835114ba 0x167414485ff04fa 0xa4a270c02305ca 0x2eb444386af0026) (w 0x167455d806d06a2 0x191c1e9899d0046 0x1384203858306a2 0x17fc13e828905ca))))) (q (q (q (q (w 0x4c37f894c8027 0x21cc08f845a8027 0xbfc284891f12b6 0x39c42d442e58046) (w 0x264a1e9c0230872 0x11bc373852d1c8e 0x372c32b85c50d0e 0x1bfc1e987b70f4e)) (q (w 0xb9417f851109ca 0x1a9c2598cbb0642 0xa2413e80130a12 0x2072172c0230a8e) (w 0xb8c1e9c5c51d3e 0x944733869f0cae 0x181c6da44078d4e 0x101c6e5445b8b8a))) (q (q (w 0x4c14482ff05ca 0x195c1e942e58046 0xb2446a86ff1b96 0x1f043b884050582) (w 0x151c47f8a070b52 0xc8427282ff0036 0xa2435384b31976 0x1444427887102e2)) (q (w 0x4c28482e51286 0x25321e9c02304fa 0x4c17283d304a2 0x37a43d842e58512) (w 0xc841a8852d120a 0x297423782c107ce 0x2adc55f896910aa 0x318c4ab89471246)))) (q (q (q (w 0xa2400d854705ca 0x4c28685110a12 0x8c469802304fa 0x9f601182b68027) (w 0x2a544c6870f1221 0xb966028b0c8513 0x7165cd82770389 0xf4e2c4875f07d9)) (q (w 0x1d7c2c486570391 0x47608e81c487db 0x2a3c08d869d0ccd 0x2ebc53d816502d2) (w 0x124c5638109087e 0x196c202c023182e 0x16241f685c5023a 0x4c1e988f30512))) (q (q (w 0xdbc49744078a8e 0x13642f78be286df 0x101c256858b0a02 0x2f2a203c5890ebe) (w 0x12fa26cc73d0596 0x2cd439344bf895a 0x194c0e444e187e6 0x1d7c2c484070393)) (q (w 0x235431584d8880f 0x19242e284bf023a 0x23a44a982890ebe 0x23fc43889510026) (w 0x13660118589080e 0x192428584bf158d 0x1d7c26c816f109e 0x101c47f88710b12))))))))) (q (q (q (q (q (q (q (q (w 0x1d7c0e48407129a 0x171421f44078b12 0x46c01781650c92 0x2f245d78a8f18ce) (w 0x239c47485470c9a 0x8c2c4801311e2 0x1c1c01088cd11e6 0x101c00988f911ee)) (q (w 0xe540a3402f8046 0x8c0108404828f 0xfb42e284bf0cb6 0x1d7c2a383d3028e) (w 0x862c48407005e 0x8601083d31299 0x842c4875f0391 0x3e41148ab08043))) (q (q (w 0x17541c28586805f 0x1d7c1e98ac70a12 0x862c480210a12 0x203a0e4c0231b95) (w 0x39e42f5422987ca 0x3ec1f94385923e 0x4ac0c541bb8376 0xe566cd899900b6)) (q (w 0xb9647382e511e1 0x1934172811d056d 0x17142c58c1708de 0x151c00986490512) (w 0x17542fb411d8046 0x193415b42898a12 0x3e400c42e58046 0xb941dcc3b904ee)))) (q (q (q (w 0x47436582890e06 0x47601086490b8a 0x279200ccb230031 0x4745a54289824e) (w 0xf4e28585b6823b 0x1b2c1f6c33b1bd5 0x16da08ec021023a 0xada202c50914ea)) (q (w 0x63a203c0230cae 0xeb4252443f8256 0x175433f832f0c0a 0x15f4284893504b2) (w 0x2f4c4e442598af2 0x62c18c43ad8d22 0xf9411489c90256 0x8a6096843e8257))) (q (q (w 0xf96011876b0869 0x9dc6dc81b50571 0x10fe0118000836b 0x6613b801916dd) (w 0x2602252c11d04d1 0x2e6c0848929161a 0x11bc0a385470e46 0x37ac2e2858b182e)) (q (w 0x4c08e84a511e6 0x12fe08e894d0042 0x1d04044823306fd 0x23cc15b812707f2) (w 0x8c010811d0026 0x13664c8898a86ff 0x196c0a789df16a5 0x171415186ad072a))))) (q (q (q (q (w 0x14242ea832f06fe 0x129400984bf11e6 0x4aa286c021023a 0xcec1bd865b0e92) (w 0x315c28485d50a1a 0x4c010811d11e6 0x143625285c5097e 0x12fc47983b906fd)) (q (w 0x14343818013023a 0xdea1bfc4a50b8a 0x231419d812b0e92 0x14342c2839306fe) (w 0x8400988f318ae 0x12942e2858b023a 0xdfe329811d897e 0x4721dcc0231b96))) (q (q (w 0xdfc15b44a58c8e 0x38476644bf8046 0xbec4e88c4f0e96 0xde42db8b4303b6) (w 0xcec413837b07fa 0x4746c2832f097e 0x15f42bc837f0772 0xdfc45f84a50042)) (q (w 0xa8c114823081c3 0x7146c2832f0c6a 0x38413b864f1116 0xee408e80210af2) (w 0x12cc5f140e186fe 0x18a468c4229895a 0x8c618d831f067e 0xee401083ed097d)))) (q (q (q (w 0x18a40a78d9a867f 0x8411481c50462 0x9dc08e864f0e06 0x12b425c8de2838b) (w 0x3840e2833e8453 0xc62070c3b906fe 0x86c108862d0d02 0x37d43a38c4f07fe)) (q (w 0x10144ee83fd06f6 0xee41bf84bf0676 0x9642be8579023a 0x38428485d50042) (w 0x2d4c5d2818a838b 0xa8c1dc8395029e 0x175419781c50c6a 0x38408e80210a12))) (q (q (w 0x2f8c33f893c838b 0x96632982b68463 0xdfe00986cb11e5 0x18b21cace6b12b9) (w 0x8c431a80fb008e 0x53c5a9404789c2 0x11c00c86291b36 0x106421287030042)) (q (w 0x8a42c286470ca6 0x3840e2864f067e 0x3a9a00cc3b9023a 0x8601188d106be) (w 0x24a2023c6570001 0xfc2010c8fb0042 0x251c4b989050e1e 0x1c8c09b877a81c3)))))) (q (q (q (q (q (w 0x2ccc3438bd3075a 0x2604586894c823b 0x15ec32d811d08de 0x3841d785c50e76) (w 0x165a070c0190a8e 0x3841bf411d8046 0x424203802105ca 0x201c45a402186fe)) (q (w 0xe142c6866901ce 0x386011891f125a 0x592023c023008d 0x319c08d81ad1c8a) (w 0x2c342378baf151e 0x2f920a7c0230a8e 0x8c5868b7508de 0x39c58c8168835b))) (q (q (w 0x2c340a7846f15b2 0x5dc484414f8a8e 0x8c75341c590f2 0x25740d689808453) (w 0x25720d6c94d1536 0x25d454d814f038a 0x38400c8457035a 0xdfc01080470452)) (q (w 0x42411488df0a8e 0x194c000402186fe 0x2f6c011802101c3 0x2572010c0210ca6) (w 0x3820a7c87b02ee 0x26ac0ef40e18046 0x84525837e835b 0x8c0d640218032)))) (q (q (q (w 0x221c0c989e2835b 0x842e08271067a 0x8c000801906fe 0x7160118b768043) (w 0x861bf81090041 0xe22118c5090bb9 0x2c8c0b2427183b6 0xd4c3438cc5127a)) (q (w 0xdfc32686570b8a 0x8411884570d4e 0x601180010032 0x592172cd8b1d25) (w 0x369c2e28cc51d3e 0x2f6c06686570462 0x84353837f0002 0x601182590032))) (q (q (w 0xbb408c840f06f5 0x1b945328b690233 0xcf45f08a5d084a 0x1a9c1bf800104a2) (w 0x54a000c0190042 0x1d2c085818d025a 0x2a2c0e1827b19ae 0x2bbc36785c50442)) (q (w 0x1b9436a86050c12 0x42e353834714ba 0x42c31285c1056d 0xd1c52e8c630b06) (w 0x1b5430481190046 0x318c3728aef16ce 0x15fc1a3804d14ba 0x1a9c00085830b02))))) (q (q (q (q (w 0x600c837f0042 0x26646cd82a31719 0x17643918a1d075e 0xba010c6ad1736) (w 0x17141d781bb0c6a 0x400c80210ba6 0xb6c516404d86fe 0x16c07682011b3a)) (q (w 0x2e6c39189991b36 0x3b632682530d5a 0x42e4cc805b1b35 0x41bf81bb005d) (w 0x1c8c08582d4805f 0x171432d8b9b1a56 0x3b413b84c1005e 0x2c6a017c00106fe))) (q (q (w 0x37c35685bf0bde 0x1400485f30926 0xbe000804d005e 0x1c9a026c0231aea) (w 0x37e07c83f31a7a 0x37a076c3450739 0x134017864f0ca6 0x3a6c26f402f8002)) (q (w 0x841d785c50bde 0x2aec3c88ed48043 0x2f6403689d70042 0x2974000810b04ee) (w 0x64017837f067a 0x193c5eb40218046 0x9dc5ec81fb0c8e 0x64017837f0042)))) (q (q (q (w 0x13941e840218002 0x1714343846f13fe 0x21a422b81770456 0xf9c47286a70a8e) (w 0x23ac47388e911e2 0x6401082311406 0x2a2a017c0230026 0x181466b85c50562)) (q (w 0x318c3728a650daa 0x1a9c000802f0b06 0x4c47680190042 0x362a009c0231aea) (w 0x42c1a08345036a 0x124c56981bb031e 0xaea017c6a71bc6 0x36e4532804d9646))) (q (q (w 0x378c01785c501da 0xbe3538ad304ee 0x3a7c06fc6530b89 0x9446e5881d0cae) (w 0x1a9c017801305c6 0x8c00c80010042 0xc243ae852a8003 0x6601184c88027)) (q (w 0x16a2010c0230b59 0x8c298402f8046 0x4b6011852e8233 0x16aa0dac0230a59) (w 0x8c2d341bb8046 0x88601184cc8387 0x132a115c023099d 0x8c29942318046))))))) (q (q (q (q (q (q (w 0xa8e011843084b3 0x10ba15bc0230865 0x8c21a42d58046 0xcfe0118b7485b7) (w 0x2f321a9c02316e5 0x8c5e7437f8046 0xe2601189a4870b 0x1cf21cec0231351)) (q (w 0x8c40843ad8046 0xf460118bae8773 0x1c121f8c0231379 0x8c5cc43ff8046) (w 0xc36011830c880b 0x31f20e5c0230395 0x8c14244078046 0x10660118cf8850b))) (q (q (w 0x1b9a212c0231359 0x8c3e5442f8046 0x10ce0118ba08863 0x32da21ac02318fd) (w 0x8c6d644578046 0x12fe0118b02894b 0x202a264c0230c31 0x8c61644cb8046)) (q (w 0x133e01186e2899b 0x77a26fc0231cf5 0x8c72c41df8046 0x14360118e4289c3) (w 0x3b42292c0231c7d 0x8c1df452d8046 0x14be0118bb2877f 0x1b2298c0231d65)))) (q (q (q (w 0x8c025406d8046 0x14ce0118cb28097 0xe225ec0230979 0x8c35140398046) (w 0x1dc03c8b888047 0xf9c3fa82db089e 0x193446340778742 0x15e63d0822080f3)) (q (w 0x8a2026c04d0d19 0x35b449c42298e02 0xbb473a458587ce 0xbb44fc42f185e2) (w 0x13e22c3cbdf067a 0x30ec2c382ed14ba 0x183a27ccbdf067a 0x941aa45878cae))) (q (q (w 0x162e6b7843e86ab 0x5a22c6c56d0d89 0x1ec04e459781e2 0xfc43de81c28b4f) (w 0xcca2d4c70d09de 0x27a086c25b021a 0x1964764414d829a 0x16b637a866e8b57)) (q (w 0x16fe2d98ab30225 0x2ed203cc079130d 0x146c41345dd826e 0x1e343dc82da8a37) (w 0x14cc08d83e70f3e 0xe84115879b151e 0x17ae30a842b0a4e 0x1e245478c430a65))))) (q (q (q (q (w 0x10ac604807505b6 0x18541f38527019e 0x23fa2f5c5eb0742 0x9d46d545ef8f2a) (w 0x4f405e89948be7 0x19f465e8258827b 0x6dc13a81888bef 0x1a422ffc2bd0576)) (q (w 0x17ac68d46198b82 0x19642f5c8fb08ee 0x195c47f8bdb120e 0x4f2312c90d17b6) (w 0x189418f81fb0cb2 0x2ec09980090c32 0x23940778bdb017a 0x42447246198036))) (q (q (w 0x186459346258036 0x34b40b3862501ea 0x6c472862501ea 0x9d42c8818c8c33) (w 0x4ec4bd8213063e 0x189617382ba8b23 0x239409d861902c9 0x194c4ca46298036)) (q (w 0x18a631488fe8c57 0x10ac31485eb120d 0x17ae51788b10cae 0x4241f981b70a75) (w 0x17ac48688b10c32 0x360229dc01b11ca 0xfcc08441a5834a 0x34740998745045e)))) (q (q (q (w 0x186400d88e50a76 0x8be2f5890d1162 0x29c229dc3e70d2d 0x194402e45eb8d2a) (w 0x814084405d8892 0x18a60d38ace8c33 0x2394117861911f9 0x11dc0e2422f8036)) (q (w 0x18d623b82588c33 0x31ea333c2950df5 0x8a426c46698b7a 0x19be32c843e89b3) (w 0x257233fccdb0931 0x46c09644398872 0x24ec23b894c8d03 0x1a76380866e8d1b))) (q (q (w 0x23ca34fcd3513f1 0x146421c46a384c6 0x1ebc63346e38e76 0x80402f83a88dcb) (w 0xea611484388403 0x1b9e42480d7119d 0x22a2063c4a7018d 0x1cec2898509157a)) (q (w 0x185426c83a90452 0x2b40f644a78a4e 0x18845c38209002e 0x325c2f380490382) (w 0x25e420c85bd0742 0x1f6c390878d1232 0x2a3c12c8ad50f3e 0xf9c23b82310f36)))))) (q (q (q (q (q (w 0x261c272869d0cae 0x1cec284893b094e 0x227a00bc2290752 0x25e2056c4d7190a) (w 0x5c06780ad0cae 0x24ec27284a7130e 0x8a41d4873b0a12 0x2b0c2da401787ce)) (q (w 0x1c0400b843e8383 0x12646a2867e802f 0x2b7c09d841b1802 0x105c4d041ed993a) (w 0x144c37180370726 0x8a426c873b0752 0x2fbc7088c8a8413 0x8242098cdf0d4e))) (q (q (w 0x1424380843f03da 0x1cec28980370af6 0x5c4a683a90dc6 0x24a200bc4d90452) (w 0x3844c040378d3a 0xdc00b870103db 0x1c0407040178452 0xe4e2bf85b28413)) (q (w 0x11a1d4c64f1211 0x32f407540478e02 0x209c3c044179a3e 0x10e400b85b28833) (w 0x181407085c48837 0x1cec3808a991152 0x25b42bb856d143a 0x136421c841b002e)))) (q (q (q (w 0x17e433481ec81c3 0x15b44a685470e02 0x261c26c84390836 0x16f420241ed92f2) (w 0x1a4c104898107ce 0x5c4bc81ed0daa 0x24ec4a685470e76 0x15b407089870d1a)) (q (w 0x11c26c84390836 0x436289a0802f 0x106c50e856d002e 0x136439d843912da) (w 0x1e0200bc2290d3a 0x124389404793fa 0x19ec65e812c8093 0x7fa070c25f0236))) (q (q (w 0x8a401b41ed8402 0xe242044017802e 0x7fe09b88f4806f 0x8aa100c4770259) (w 0x1fa41dc440588ee 0x156426644098cf2 0x10e63d0822a8837 0xa8a253c34519d1)) (q (w 0x33541e844cd8b0a 0x136664083ac89af 0xc7219dc33b0639 0xcbc28a4585824e) (w 0xe243b440b7816e 0x17e62a6802e8a2b 0x397204bc09702a9 0x1f6c1ff415585da))))) (q (q (q (q (w 0x9fe061827e8c2b 0x146e709851b1439 0x35ba334c54f0231 0x1a4c031467f819e) (w 0x67c35986ce8d1b 0xa8615083c08d3b 0x180a1e0c78f07e1 0x177a301cdf30cbe)) (q (w 0xa4c69a88090c72 0x14dc06084968527 0x15341c045df895a 0x14ce55585328c73) (w 0x237423b83e704b1 0x233232fc8d511a2 0x1dfa359c01b0212 0x1fd2371c4e709da))) (q (q (w 0x76c73046f18782 0xe0237ac37b06f2 0x19a237fc7090ac2 0x15e41f84669823e) (w 0xa1c0b245798742 0x1c160448cc28e07 0x59a232c4650e39 0x195c01c405d80ba)) (q (w 0x6dc20889b28e77 0xd041a28e748e7b 0x1cf60d7873d0e8f 0x363473a82950575) (w 0x10423a4c1af12da 0x76462f474b836e 0xdac16082bb04be 0xee41d687e90ee2)))) (q (q (q (w 0x35bc41a41d98642 0x14ea3a7c87b02e6 0x25341d0855908ee 0x24ec03a85911252) (w 0x7642cf816b1506 0x261c32989810e9e 0x242c43d874b16a6 0xce41098343002e)) (q (w 0x6e44bc81b70e92 0x26ca0ecc73d1316 0x6dc20881d9036e 0x14ee5bd8c7883b3) (w 0x39d410b8213046e 0x164614a8a7b03b2 0x29ec0ec853b1a95 0x2b61f380ac8a77))) (q (q (w 0x164429d830f057d 0x14ee53d85ff03b2 0x26041f385bd0bed 0x194c49489790236) (w 0x22432c865702d6 0x29ec12f82750efa 0x14ec274894d08ee 0xfcc4c3859f1276)) (q (w 0x13a60ec82bf03b2 0x9d418a86f70ef9 0x76427482bf14f6 0x14ee19e837a89d3) (w 0x76415f827518a5 0x1df420883f483b3 0xfd60ec80ef01ea 0x266c2c8c1d90562)))))))) (q (q (q (q (q (q (q (w 0xfd418881d9056a 0xc446328ada8623 0xc462c881d90be6 0x76418881f916b5) (w 0x26142ac887883b3 0xfd630a86208623 0x10fa2c8cddb087d 0x98c186459f95da)) (q (w 0x185c0ea837c861b 0x1d641c741d585c6 0x14403945f78442 0x1bd2039c0a3014a) (w 0xd1c18e8bad1012 0xd1c2c240a3824e 0x16161a38b62814b 0x10222ffc1fd18c9))) (q (q (w 0x16541b044098b7a 0x2494234891a86c3 0x165648e892b124e 0x1b6230acab512b1) (w 0x18866c884990956 0x8c239ec4f11031 0xee43ce833f1aca 0x10161d084048e93)) (q (w 0x285a3a5c1d91189 0x17bc47e46bf8d7e 0x129e2bd84a68bdf 0x252a3a7c0f51db1) (w 0x1ae2031c94f00c6 0x12ea0adce3502b6 0x39413a834300ce 0x182c453874f026e)))) (q (q (q (w 0xac455f82771b62 0x373c19f475984d6 0x1d761dc879d12be 0x23045398c550e99) (w 0x8bc45d881b116e 0x204c0b3875d1086 0x169e2d380170a82 0x144c2598c65042e)) (q (w 0x9d43108137019e 0x19341b080e503ca 0x1d3c0fa80f90006 0x2afc6d8860b114e) (w 0x9dc158826b0c06 0x22e2259c75909ca 0x22dc46188c11d8e 0x148429f874d918e))) (q (q (w 0xc72290c4e5072e 0x97c29084b3043a 0x188409b80e5019e 0x3e4326860904ea) (w 0x229c3a781f50c8e 0x180c55f8db10c16 0x12ce13b82b104d6 0x22ea290c05102cd)) (q (w 0x3192304c8430dde 0x7d432683611476 0x36c430588a70e9e 0x9dc1358603157e) (w 0x18242d341f58562 0x4dc067852103ea 0x3940f282750c42 0x19341b080f90006))))) (q (q (q (q (w 0x9ac3018db10e9e 0x12cc36c8e3504ee 0x19c0ad41f58562 0x2fb40fa40678686) (w 0x12cc36c86b900ce 0x9dc6d8860b114e 0xac455f864d04d6 0x1d32033c74f026e)) (q (w 0xedc6a0864715be 0xc740528b2f0c96 0x139412880f9019e 0x19244bd874c814b) (w 0x2bf4052830f03fa 0x182c27b86d709ca 0x4dc03381ff0332 0x97c55f864d01f2))) (q (q (w 0xac4067827504ee 0x19e3a78003056a 0x18a052ceab12b9 0x2472031c67b08ee) (w 0x19c3a5415b8a5a 0x7d62a7838080cf 0x22ea187cb0112b9 0x17547024343901a)) (q (w 0x75c4048b1286c3 0x1aac02680a8876f 0x1b6a026c2dd04de 0xdf2054c2e90a3a) (w 0x35c11044b38496 0x2345a289ea89ef 0x196414f8de0811b 0x148408488ae8a43)))) (q (q (q (w 0x2aba290c01b053e 0x4dc0998c1b15c6 0x169e00d88af115a 0x22b40778b0902cd) (w 0x148445a85a702ca 0x185c19e81d48b4f 0x169c2908d4883ab 0x180e32c85a68a43)) (q (w 0x22411a8b7b111d 0x169c00d88e702d2 0x169c53d86030a42 0x8d600d860311ce) (w 0x223c00d894111cd 0x148411a80f501de 0xeea11ac6030b4e 0x1a9c20743bb89aa))) (q (q (w 0xb6431b837889ab 0x148603382bc85b3 0xec424980f309c5 0x9e0138e9481e7) (w 0xec62f9821307bd 0x84c1db8d8b14cd 0xa540eb827716a6 0xec46f28b6e876f)) (q (w 0xec600485f3017a 0xaec15f83b71331 0x17c439343b784ee 0xafc1db89b50b82) (w 0xafe13b80050762 0x23fa1d8c05702cd 0x241c47e890d08d2 0x102448643df9212)))))) (q (q (q (q (q (w 0x102600b8909120e 0xc7a2d3c19f1a71 0x134402f8a9d0b92 0x4fc2b685410a86) (w 0x1346277802e80bf 0x2602290c5210571 0x3d40b545438c9a 0xb9c29045c98112)) (q (w 0x17d458f41b38366 0x17c62d9863f096a 0x17ce12a82ef06e9 0x2bfa301cead0f85) (w 0xe445ac460b826e 0x18de002872c8c43 0x12421d5c56b0755 0x1c2c29a4491800a))) (q (q (w 0xbc617880168a6b 0x17e235cc57f0b69 0x1a5c11a45f98e12 0x12e386804a8d2f) (w 0xfda377c00510b9 0x1c1c2f543f79546 0x4f6004813c8bd7 0x8f2383c01b1705)) (q (w 0x193439d423d8e1e 0x138600d84e08e17 0xa4a0c1c18303dd 0x51c6db41ef833e) (w 0x14be384852e8527 0x190a204c22f0811 0x5c39b46438baa 0x1cb600d8b948e4f)))) (q (q (q (w 0x37ea011c70f0045 0x5a432a802d0776 0xb622e80830892 0xdb61b1801706d9) (w 0x12a178c2f1028d 0xb744e1404b8d7a 0x112609f8ebe8777 0x1bda2d7c5af0be9)) (q (w 0x181c2e245f581c6 0x2240d882368c0f 0x4d41da818e8363 0x123c75a8c9309c6) (w 0xcae1958ca2876b 0x329232ac22900d9 0x28f42ae845f0956 0x8a40a3445f8c7e))) (q (q (w 0xadc5a689308def 0xd2c5c944cd899a 0xcf452e8e7c8e1f 0x12ee02884ba8e6f) (w 0x1b239dc6551ce9 0x86c35a874d828e 0xce437a837b1b36 0x1ad676286550342)) (q (w 0xb7c1bc833d0e99 0x195476286b50e76 0x1ad66a181c885bf 0x29340e4473b85be) (w 0x51c6ea873b1cea 0x1b632a82df00da 0x334c6bf8d8f0571 0xb7e03682e30d7a))))) (q (q (q (q (w 0xb6414e865d077d 0xb8c1be821705be 0x75435a806d0c2e 0x9040e442d980da) (w 0x3a2437f886e85bf 0x75403642e3884a 0x10da036c2d90d96 0x35a419f41d58342)) (q (w 0x18c55242d9884a 0x1a2a031c4d715aa 0x15344274617893e 0x840dd84f11d12) (w 0x1b4c47546558982 0x1ad6167839c8cbb 0x229a095c3470255 0x2a2c70a8c01043e))) (q (q (w 0x242c1658988868f 0x12d435d46cb91be 0x385410f8c00896b 0x1b4e2a6892e8d77) (w 0x2a9c434833511f1 0x1b4e369891c866b 0x1bfe09c81351419 0x2ca39dce771251)) (q (w 0x5cc41640418082 0x2ce59288731202 0x5a23a6cdef087d 0x37b200ec0e3003a) (w 0x1d3e017802108a2 0xc1c02782070305 0xf14106404f8612 0x81e067837e8307)))) (q (q (q (w 0x316c5de8b151bf9 0xab615685e4841b 0x9e424980f31205 0x2e2c0208a1c81e7) (w 0x15fc0cd819d05de 0x183a020c57b0aee 0x1bf213cc3d70cda 0x184a183c2170436)) (q (w 0xc1c2bd85770342 0x179413c85b68bcb 0xc7447842798332 0x1e22f2c11b023e) (w 0x85c10d86139922 0x7fe0ff81948cdb 0xda23acc2ff05bd 0x8e436d82c10a2a))) (q (q (w 0xda6193801b04f2 0xda4467841713b5 0x1be434986df0b3a 0xc1c10b821b002e) (w 0x11dc13184d686d3 0x15fc1b4887110ce 0x1be434983070ada 0x5c00d82170436)) (q (w 0x106440d803686d3 0x68411c886b107a 0x5c00d83070afe 0xda436d82c10152) (w 0x47c30c441784f2 0xda26bc01b0a8e 0x135c42788ff02de 0x2a436d82c1082e))))))) (q (q (q (q (w 0x6c3ac801706d2 0x15b433682790472 0x9142744369860e 0xc6415880371172) (w 0x23a442788ff02de 0xc1c2b682110472 0x1b400b80a9042e 0x91613c86db0582)) (q (w 0x194c55485bd11e1 0x97c18c8c050cae 0x1b4117867b0cee 0xf9c56e85e4882f) (w 0x135e09681b507c2 0x97c1b883190189 0x1dc43f4867b082e 0x8bc26b87b10f56))) (q (q (w 0x3160368017046a 0x135c18e866f11cd 0xf440e28a8f0236 0x1b400b8c91018a) (w 0x84411c824508ee 0x1be4349857f0a8e 0x2a410b821b060e 0x2a613c86db0582)) (q (w 0xc7418c847701c1 0x844054886910e2 0x1a4c2b6857f0a8e 0x85c10d83070df2) (w 0x3162d388688153 0x86c64882110b4d 0x5cc01b40e1842e 0x2392122c4191046)))) (w 0x68411c824505be 0x86c64880c501c2 0x85c10883070afe 0xc58152)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,309521584070553912365539541018),(10,13892796561),(11,1572993),(12,1540279456911474758),(13,516155),(14,10268778631),(16,12987084341976047943712),(17,626464155262989642046774902816),(19,1094477526070321287),(20,118761685377159),(22,123708951314577),(23,12987084341976316444704),(24,891813343278465159),(26,3122240455364105195389349438561857214248787978),(27,4722659250934043246624),(28,74962256289190918019350625),(31,954875282531164297),(32,9335065932722179743897),(35,1139543212178546904),(36,117570471080877648846643206),(37,1035928528602734689),(38,9187573047676252905653),(39,6368939089060312379133258705018920),(46,995409880751325326),(47,626472622134709647510934610059),(48,203543699298603833271004418297796624095009789440016390),(49,567631201917651216325806397450817454456882),(51,1121499123834839191),(54,1581239),(55,9335169527061702738093),(56,66498447057536491931697290),(57,62871669684270893469147272),(59,454635022720153215127120197213664087130129),(60,1982578),(67,34758831188952601950634006),(69,702645114417717281),(70,13892968595),(72,968374536943911051),(73,8966135553199758000274),(74,673463562802440916150167601159),(75,564566249851293671611146838159),(76,7379494858986439647366),(77,114910240563337),(81,1139536063003844765),(82,1080987070233772121),(84,42041886243827580171504338054190653498),(85,12416393279),(86,371416772350995155627658633295),(88,282280555164959807612756787240),(89,1008911880117420065),(91,1085492869622636697),(98,2821383226240495902322090240437560634113474616),(99,1116998272919207993),(100,47153494035810483368894497),(102,14429921343),(106,1121520016770400409),(111,15436898479),(112,9335174000420800831661),(117,111829918476942290041921591),(118,9335147005211651268781),(121,8966171580347039801491),(131,869296994879168658),(132,12550848575),(133,1094478076094898315),(134,72844901764127625510502540),(139,557138306461838821665126088838),(140,1558296054712582170),(142,544971292731113504),(149,9335146978822566682758),(150,1558296054712647706),(151,1630361895557636173),(152,986394433816969373),(158,8634062628076712550547),(163,138555110064257),(166,66800826086393288456257672),(167,1080987066340745249),(168,8154433764214355206280),(170,1121529913448865973),(171,869296444452053046),(172,856730678146176996341057290266),(173,6937153602761000305435512970862614),(174,1013422628717961364),(193,25942769225122153660669548427196984680334556897306),(194,4746638506656493238599231621021722),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,1040449725516931207),(201,106115489980559),(202,95117554827398),(203,99515601338502),(210,896375582583990803756034416682),(212,13208413748962376736809),(214,614090800643112206592943570976),(216,792729753094529159),(217,1121499123834757255),(218,1558296054712647754),(221,12987084341976316379168),(222,12617998490),(223,1035923583082487942),(224,1026944424864284817),(225,12987084341976316444752),(226,4722780864068645797914),(228,1523886),(229,846853145309220565352855535686),(234,1121520016837673133),(236,131953946189999),(239,871584749912845593437014818848),(241,11585406521845049909274),(242,128103306305670),(246,73148646149317538956542123),(247,9335137971623983227054),(249,1080981022584717456),(250,38689205305889983960449053),(255,626466575550026990380127502470),(256,12765664863547799822362),(257,1053944578930204810),(258,14429904959),(259,5571493205101207019570),(260,1925249),(262,1026944424528289937),(272,1540279456911376406),(273,981886983818363026),(276,1974401),(277,1540278906820018198),(279,12885426239),(280,1540279456911474710),(282,639039),(286,96718529974004235079254033),(287,30225064172449968842620944),(296,139104932995265),(297,1974499),(300,1558295504352788506),(302,8412728725739240865937),(304,121510733439126),(306,118207567044691),(307,1089975025887764626),(308,1966311),(310,1139539363686260893),(312,76473745663680668939722921),(316,76473745618636425389285549),(318,12886393006),(319,1089987120515678387),(320,963870386017124486),(321,8929066404872709161106),(322,1504253408134668358),(323,819741454247182390),(324,118210050629785),(325,1425510),(328,136902151209113),(329,931007081019916751987667042360),(336,7302553858654304744000000899833896),(337,1504246261309063182),(339,1117024664017354841),(342,108205650081569638412247110),(343,118209782104209),(345,12953452601),(347,1504246261309030414),(351,133603213631635),(360,96718788228419618550841369),(362,1504246261309063238),(364,5111677298569826727285816451121184),(365,1504245711217672206),(367,106115355779245),(368,106115221545129),(369,5111697105610750441275393653063712),(370,76473745663674068514472104),(376,1135039059909247105),(378,123709555286215),(385,8633783371911648034922),(386,316947410474810426097557692478),(387,139102986313901),(388,1414163272303001626),(389,1414163272302936090),(390,4722884429266077171738),(391,1080987069696835665),(392,9298212941231439978587),(393,1135030266030686301),(395,123709823836313),(405,114852675792886373519155245),(407,1026944424931295389),(408,62871669594184056575180936),(409,132504104665233),(410,1135009371148263485),(413,869297543829495962),(415,4722803382616941117472),(417,1008901984512835617),(419,626472924476817994562544238760),(425,4612231017210124419128),(426,1089990971020664967),(430,118209782366271),(432,1121520016770629777),(436,626472923812681137772282175547),(438,11806208975238779502624),(439,9298086840439994327101),(447,4722645736836559159318),(448,4722803382616404246560),(449,2028466290842674116885172300431366),(450,38690090731581227435180057),(451,108211921663782136048042022),(452,27717009470),(455,11437499272096421175318),(457,139103322177693),(458,138554573062273),(462,4722911482202137542712),(463,134703127953589),(465,16617195862012337906097615703833329682),(466,1094498968963309715),(467,9187505493132019638479),(468,127006478778432),(469,123709756645515),(470,28992077886),(471,9335079445721964552407),(472,11476877451),(473,8634112159971199967296),(474,73450766964296300485075094),(475,1094477526070411414),(476,28186771518),(477,76473745650164369345388712),(479,106115557081256),(480,22482518078),(481,106115422945461),(483,103367400792108542938767439),(485,8043708236831950323793),(488,27918336062),(489,123709488234649),(490,1135044011537080521),(495,7505090787060779112545626662371378),(498,100954161428869262558674958),(502,12953542813),(503,1121521666642018508),(504,28723642430),(505,1094477526070509718),(506,4722848421910810181674),(507,1053963273782313099),(508,12550643854),(509,1418697111117643826),(510,1058449279075721355),(511,28455206974),(512,599233709255209296722970951818),(513,837768498281513018),(514,103367400792108542871592982),(515,12322888955985366491143),(516,73148646198845036336513074),(517,1639378441399263276),(519,9335151511563211866289),(520,131953945960582),(521,8929215044004330766538),(522,599232500292500697545736077446),(524,1139536065151565969),(525,8458366497383761163933457907425306),(530,4722803380417380991008),(531,106114617516185),(535,12765561280206010277917),(536,38689869460746876463071270),(537,4722888963654916128830),(538,436884901674221593),(539,1121521666642092236),(540,1932092074401251350),(541,623996740321928747607938793624),(543,1425470),(544,2332704912893443004169322554933273),(548,8929210537654111821963),(555,4722659249284238802973),(557,75264635336085756714516649),(559,76473450434699700440080590),(561,1085492868750647441),(562,8892357587952935330001),(564,111829881547431942942285874),(565,1008911879848984609),(570,1139544861915488429),(572,2028466291749516073564784185065478),(574,139104597278893),(575,940909693458729988909940834361),(576,12618009843415447429145),(577,8929282601297611768013),(582,9150449852303505703046),(584,8486488680436113793171),(590,12349530259),(591,102266997989527),(592,1116995522328051832),(594,4612231017210392854588),(595,1139534414541709485),(601,106115221545105),(602,1135043461982658740),(605,465519862226156918735029526667),(606,846824135369716858559388114966),(607,576493741612089370),(609,8634085111984552419361),(610,284758551601733291994249576486),(611,55617118538808251510825103),(612,63145347830456800377835441619514777626),(613,4722659250934311682080),(614,827014676889565655717609332750),(615,576493741612023834),(616,106390195037559124419862560),(618,76473745663680669208248497),(620,4722659250934311747616),(621,1103507267595632840),(623,7140022261010161706786314215194656),(624,436884901942657053),(635,12617969311017995788313),(636,626472924439766858985140256943),(637,12987052816778052313120),(646,4722884429816101527578),(651,1121530461929537689),(653,1139536065151049873),(655,76171514204262965718819000),(656,1121499123901980838),(658,76171477310785255069171768),(660,626472622208501129055070486728),(661,14020088512500852293692),(662,846820508149126327687409426454),(663,4612122915973915475997),(664,594258372572334214981888966718),(665,7018312956572696246457826399485978),(666,11806479192865622130720),(668,23287824446),(669,139101174456496),(670,623997044361407779714067169424),(671,8302021236950171861131),(673,15704907882),(686,1085492869623152852),(691,8412584596254762442891),(700,38689426653311919024750614),(706,139100771729565),(707,1080992017096761512),(708,1135030266232520860),(709,10067517502),(710,76473487328188397346496713),(712,1491118),(713,12618090910408166268998),(714,7505090787060779112545627602010162),(715,14429610126),(716,8043483061248158343201),(717,8043645190835213647905),(719,1058448728715903038),(720,101167351849095),(723,9335142475223409205418),(724,4464548965584940433470),(725,614090803336724207552911573136),(726,76473450466225446849061040),(727,76473487341701395386130641),(735,68010047157495888950247560),(736,1859759),(738,15705358563),(739,16242229475),(740,100617059254407),(746,16711983320),(750,129205167079563),(751,121510397894811),(753,9187505493132288057501),(757,113643639274792352479641625),(758,8634085138375918829601),(759,846816881224440323224990384150),(760,76473598085217882230980827),(761,869298093518168209),(762,96217603448967),(763,284752808613717738307371589654),(764,12987070831177367224352),(765,118209782194321),(766,136902151102633),(767,129205234262155),(768,921139219441970303187357696050),(769,8634062595088545005674),(771,1121524965713928361),(772,1008923975953350745),(773,102814740168732),(774,5132066197314019215469570044534936),(775,1080992019110232232),(776,12282208403),(777,1139547610761625714),(778,8634112177563386011744),(779,9003105598140916899991),(780,38689869393186286123597850),(781,297140974714950986839901093940),(783,133605160050835),(784,9335147007963584798933),(785,15906685155),(786,1121496924475957398),(787,12322888959833724805134),(788,788223402808057895),(789,8080619773467974385802),(792,7084198295981418356761),(794,12765664862997775466522),(795,8486470650642897944723),(796,38690238350585757981720608),(799,139103322202320),(801,623997044361407791259945992392),(802,1080994218401956012),(810,7140032168157253376597763792961568),(814,8265006138415116664865),(815,7018293144695921571928420030791706),(816,128657558978707),(817,9187532497135450030186),(818,106114617548957),(819,1139544860908789941),(820,12765583798203610259485),(821,130307833077937),(822,1139547606802079858),(823,1695806),(825,1053937976423866443),(831,11745239063),(832,1558330689396105298),(833,1117015867252736089),(838,13651694059682874056754),(843,27808651527893742229381134),(846,9335174029561348718773),(847,8929070911222122463402),(848,1121529913046376658),(849,1080966172868272179),(850,118211795427475),(854,1094498968694874259),(856,1139547611231748280),(857,12214329398),(858,38690090862199910749888537),(859,1117027414004367540),(860,139103322112157),(861,1139547611231649965),(863,1139547610225057999),(864,1085492869623152855),(866,1089990971021205705),(867,7084337934513203847201),(868,8855450582408893153424),(869,1117024661869609017),(870,12282175630),(871,9335151511563211866284),(873,9298140911124588765262),(880,13892763793),(881,123314123386405015691821122),(882,15827788350986566361114),(883,7084369463005371957271),(887,8486344547653704138899),(888,316944992623171196288982704190),(890,1026926830530494635),(891,16913465473),(895,986393881913376832),(897,819741453911638070),(898,14429839495),(899,96718788228419618752167965),(901,9150409315508007469153),(903,1139544311153041589),(905,14351864145614343323654),(906,13651153631026661179442),(907,1008889889078911009),(908,14315123789751604543522),(909,15089887040847405711394),(910,1026944424931451080),(911,626471413208682846405227020459),(912,3481959),(913,136355885326525),(914,3547451),(915,72542633429216929308672062),(916,562985691509030944),(918,8681324441756734285428465414176794),(919,10335953035),(920,3547417),(922,3547421),(923,9334921798841533825192),(924,14794739135668052885538),(925,1080990368231252039),(926,5608458770086332391440),(927,3187043),(928,11745312907),(929,851282596369686674),(930,1094477525197996179),(931,1139542659805175976),(932,4442229027421021012352150330933270),(933,16107659447),(934,10335952958),(935,67797767510161627584789409332214644768),(936,13355924648406880313355),(937,92918531571846),(939,7896134288640320413774),(941,3547447),(944,14497276039),(946,10334953487),(947,1035908187906162790),(950,118209245290641),(952,3547457),(953,3039575),(954,9335151511563212128465),(955,9150292205975515480184),(956,14942313105852063088706),(958,131951194357894),(961,702641815480746012),(962,14698127510),(963,6789199049178161004692),(966,3481935),(967,3514703),(969,3187027),(970,12618090910408166268950),(971,1135030815786868892),(972,3383639),(974,3449175),(976,3514711),(979,3383643),(980,968379483135492160),(982,136902151110809),(983,3514715),(985,1080969474154668091),(986,1116972981198831736),(989,12282183833),(990,3514721),(991,569521335145023207765188395208),(993,1053922586415644778),(994,1026938926232289433),(996,3449191),(999,125359158403281),(1000,4612122917624927993888),(1003,139101174366365),(1004,3416427),(1005,3481963),(1006,8929061901822569136274),(1008,8966198589848968142992),(1009,1089998115900416135),(1010,8633733831765856927850),(1011,55616786497414924738887814),(1012,3449203),(1013,8929066404873044705419),(1014,100065894080566),(1020,8929206035155875692742),(1021,133605831123122),(1022,13892788359),(1023,8634085150470546735193),(1024,123708749971630),(1026,8486466157489234174016),(1034,12282183827),(1035,11585118278274758623261),(1038,75264635363083714307678358),(1043,123709555286161),(1044,1080947483116838945),(1051,9298248963432396005392),(1056,684627416971264024),(1079,7895909108658951888924),(1089,27808651550416138681237526),(1090,136902151110825),(1091,9150454358654328406168),(1094,1425514),(1095,927821796849270862),(1096,986406528176316550),(1098,981864992377716826),(1100,1008886590141939808),(1103,284757342233196325944452268058),(1104,75264561522086766345658570),(1107,1026919683100868776),(1108,76473745663672971553325268),(1109,16107651135),(1161,14429593735),(1162,72538648572195291275821096),(1163,136904768684089),(1177,846818694760842776950768074774),(1182,9187577558973267247304),(1184,12550791307),(1186,9298212975316300472413),(1202,1035926881885814886),(1207,132504036917312),(1223,1094495120404390089),(1226,8634062630277010899082),(1227,1117024664016846937),(1231,15100256345),(1232,1139547610225058000),(1233,7084252339176946802713),(1235,1008926723457204320),(1240,9003105606937009922230),(1242,133605830647955),(1243,100615380738099),(1244,1026940026280878283),(1245,1080983767806124125),(1248,10268819591),(1250,105565600006207),(1251,102266258858047),(1252,1094477525801844870),(1253,118209782169742),(1254,11437526296992653131814),(1255,1135043461982617785),(1257,118761685926041),(1258,837771247731761298),(1260,27717009467),(1261,8154325639884241059904),(1262,136903694753961),(1263,842269349062525062),(1264,123709018415257),(1265,14429659278),(1266,14429667481),(1267,1139539913106481325),(1269,13892968602),(1270,963850593868234838),(1271,6494042137350181625991),(1272,788223404620783751),(1275,96718788228420168709439520),(1277,8486186877131357364311),(1280,3416379),(1284,7600743172038122463310),(1285,1134987379708313724),(1286,864771402066083904),(1287,837749804301860922),(1288,837755852756664378),(1289,9298028310144627409052),(1290,8412728729038447321295),(1293,1139536065151492249),(1294,1139536065151606984),(1295,139102986444973),(1296,1121502422637977753),(1297,44131105699797613446176793),(1298,1139536065151590554),(1302,1116998273120706712),(1304,1026944424327389391),(1305,7121262966551994310710),(1308,12952510521),(1310,16980418780),(1311,9335065931624279081170),(1312,1139544860908986573),(1313,15234957336),(1314,819735405792378934),(1315,1026944424796725402),(1316,1892526),(1317,16980074653),(1318,139101174358189),(1319,1139536064883155144),(1321,7084391982655930638369),(1322,3416445),(1324,8412728728488557338831),(1325,14315123807345938333762),(1327,828762946549137542),(1328,10336018579),(1329,12550611091),(1330,1139547611231617208),(1332,16309330098),(1333,1139516821147631770),(1335,120409073827982),(1338,1085492869623087313),(1339,102814740168794),(1340,96217603424395),(1341,102816082477195),(1343,109412029908202684592807978),(1344,15101264077),(1346,76473745668182069678473425),(1347,297137347420983308888509530152),(1349,1139547611231699122),(1350,14698602643),(1351,3416411),(1352,2842967),(1353,34760011924706101771681818),(1356,1139547611231748312),(1358,9335151511563212128460),(1359,132504104575133),(1360,67707889381477186628796509),(1366,1135002774078496829),(1367,95667310641286),(1368,824241204979908742),(1372,12765709902292852490266),(1373,136355549806721),(1374,15705333935),(1376,7342742365850772844723108072390698),(1377,1026944424327389329),(1380,15100256337),(1381,9298010295746184970396),(1384,1117016417008984216),(1385,9335174031210079281335),(1386,3416435),(1387,1053944579265749130),(1389,828762948495360138),(1390,1090000867967975594),(1395,986406529451647123),(1396,139104060407925),(1397,139102985822269),(1400,1117027414004408500),(1403,1094495670428459155),(1404,11585073225236054728730),(1405,1094498968963571890),(1408,1080977169931051089),(1413,1139544860908855483),(1414,38689574245281106435366974),(1417,1026919682631098536),(1418,1026944424662982860),(1420,8486470663288824971407),(1421,8486470663288824971398),(1422,7969898747490334834833),(1424,120410617782426),(1425,119861331779735),(1429,7084252354570109820987),(1430,8486326530506415587462),(1432,1135026963334570077),(1433,8412710711340798935190),(1436,1013428677844287695),(1440,12953493680),(1443,1204366),(1447,1026944424864284875),(1449,1094477526070542490),(1450,869297544030929050),(1451,15101296841),(1453,100616790794378),(1455,990912329109119178),(1460,136905573990569),(1461,118211594494102),(1462,98416626581638),(1463,1094498968359362743),(1464,123709823754385),(1468,16617114724944771795730637837180223498),(1470,1121520016703504534),(1471,8634067138824709456076),(1472,96718677547956825762299933),(1474,120409141239986),(1477,1026944424662892697),(1479,134702725243050),(1486,14698127502),(1487,86321730297995),(1491,10537345171),(1493,1139544312226742453),(1494,139101174431901),(1499,98967724851368),(1501,2454431560583041301546289728946210),(1502,1026944424528707788),(1503,102816485294234),(1505,819754099772031030),(1507,2332717292293872877564855278870554),(1508,102266258841655),(1512,8633918497494601515146),(1526,15101239470),(1528,9187564045973885362352),(1529,235),(1532,132504104698001),(1535,221207),(1538,105565599940671),(1539,981904030141407378),(1541,15101263965),(1545,10537255051),(1546,1094478076094881962),(1548,891425031574011810672575840326),(1549,100616992120970),(1551,6936818041062713081990),(1553,1094473127419191359),(1554,12013715603),(1555,968369587530244159),(1556,118207634554904),(1557,106114483200145),(1559,106114684625049),(1560,106114214731921),(1561,139101174407321),(1563,869297544366366874),(1564,106115422896285),(1566,963870386151424146),(1567,106115020071065),(1568,1728659),(1571,1228939),(1573,1094478076094660755),(1574,106115221594269),(1579,1121529913046163637),(1580,8117522241875204046988),(1583,916151800548492188690220367922),(1585,1139536064882999453),(1587,12765628834750780792858),(1588,981886983818403975),(1589,1228815),(1590,139103322112205),(1591,123709756670157),(1592,103366643761299),(1601,34760011924705551143452694),(1603,1103514961828012178),(1604,8412728729038447386839),(1605,134156727500975),(1606,2028466291749552967052931537059858),(1607,1008905284121591904),(1608,1139547611231781052),(1609,8966144560948835467414),(1612,8265109701964690702432),(1615,98416425255046),(1616,8966135548799832473746),(1619,12282085511),(1622,8043645193034236928064),(1623,73450582456316567458594962),(1626,981902926401323098),(1630,3039579),(1632,118211594018951),(1633,14429569159),(1635,75264598406562216347639958),(1637,14429937811),(1638,106114953126033),(1639,136904298659993),(1640,14698004619),(1645,120410684416142),(1646,1139547611231699154),(1648,100615448510550),(1649,963870386017198219),(1651,101167352037514),(1658,12550643862),(1661,9150287705671201398812),(1663,120409074057386),(1664,12322906976431257542726),(1665,968389380350853254),(1666,11745280135),(1667,11745304711),(1668,14698094739),(1669,1490998),(1671,12483682362),(1672,84122774093878),(1673,9298276039463032791218),(1675,74959009283906837427200087),(1676,9298276039463032750258),(1680,99517547561103),(1683,105562915332160),(1684,10268844167),(1685,968374537145409671),(1687,15503720512),(1691,8855378519866314449039),(1693,995415378779332754),(1695,788210208400785510),(1699,6715407572583371309198),(1701,833262149740863630),(1702,53199082445646305766228104),(1703,1008891537675518010),(1704,14429692051),(1705,8633913997743332073614),(1706,73450730012249808406995078),(1707,55919534564749182701256838),(1708,96217066496016),(1709,118209245298823),(1710,968374534997622918),(1711,73146875099735434166681735),(1712,9187505475537685807239),(1715,13208386729564038815782),(1717,7600761199081552486428),(1719,11745280145),(1720,11745337483),(1721,936828446616674440),(1723,8855306454025066913967),(1725,14698274955),(1729,12765583798204147130397),(1730,8412728729038313152669),(1733,124806650757288),(1735,1026919682631073959),(1741,1094478076094898346),(1742,1094477526137757831),(1743,68915671629080378624761991),(1744,103367622207080622914215958),(1745,5132063722038993922395282962063532),(1746,9335151511560124752044),(1753,1013428676367556761),(1754,9187577554575019221164),(1758,100065759191064),(1759,810742502202212376),(1761,1053941280395296874),(1762,9298140877039728304144),(1764,927840490828922958),(1766,47153494062834282639663137),(1767,702645114417979425),(1769,810742502202146832),(1772,10335936647),(1773,12215238719),(1775,106115489980561),(1779,106115489964177),(1783,11745312913),(1784,10537279627),(1786,1121521666642018461),(1787,1753174),(1789,123709555335313),(1791,1026944424595398801),(1792,1121529912375124149),(1793,136902151151773),(1795,8412728726838752960665),(1796,64684246752438998931751055),(1799,47153715432770366409023521),(1802,1139547611231649980),(1803,1139531664621772981),(1805,136902151209141),(1806,950361788171845811),(1807,1139544311153205436),(1808,132506252443793),(1809,1139544311555612853),(1811,1121521666641600657),(1812,1121521666642116812),(1813,1121521666642116753),(1814,1139547610225057937),(1815,9298276025712023183453),(1816,76169411027718040785748122),(1817,62266321312731439733334087),(1820,75264635291046463315312792),(1821,1135039057962213437),(1829,113643491624268673533354039),(1830,13208332681419566997542),(1831,84672664182919),(1833,810742502202245148),(1837,1139540461855793340),(1840,1026919682966642856),(1841,1139535513248047272),(1842,9335169500120178032760),(1843,9335151511563211907253),(1844,73450656238788712510881960),(1847,106115422855313),(1848,1080969473886527521),(1849,981883686357368922),(1850,131953476337832),(1856,54408008319310178454085665),(1857,139101174341777),(1859,1135039057962475613),(1861,6862873421734660751393),(1862,136902151053457),(1864,1080949682677227553),(1867,69521167673662056447795350),(1870,5132063721434125112150308842307734),(1878,14698029195),(1880,12282110087),(1884,8043618171440365453455),(1885,14698340499),(1886,53198934853679317580349574),(1889,8264848490437457002592),(1892,614090803336724210853124178064),(1893,73148720008353628869181578),(1899,8486484144393913065499),(1901,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38406282df002d 0x29344e240c58152 0x245c06242119792 0x2a407088cd0422) (w 0x37dc336836904f2 0x1fe417a8a1c8153 0x86c0d08c910152 0xc1c2b68577042e)) (q (w 0x3161f382a28153 0x2872070c9051439 0x1ca108c57f10ea 0x287201fc255007e) (w 0x1a9c5b440738c0a 0x5c29c8532848b 0x2be457580ea84f3 0x221a075cad51402))) (q (q (w 0x23fa16fc06d06a2 0xb9217ac84f0592 0x1adc54e4307848a 0x38a21b4c38b071a) (w 0x25e21b8c4a70342 0x261c4a6898108d2 0x1fc0f944179276 0x20040db8659046e)) (q (w 0x129c0d0819903fe 0xda410a8c710436 0xd1437e864113ce 0xdc457885b10d6e) (w 0x19ba03fc19f08fa 0xda621581ff846a 0x18f40fb85ff1d95 0x1fc2b68345094e)))) (q (q (q (w 0xdc40ec865a86e3 0x2fc2134c26906d2 0x2a42bb8a1d14ea 0x9a4037864103aa) (w 0xd1425381a100fe 0x28b4074816880df 0x62c6488d9d004e 0x366c08582bf042a)) (q (w 0x9e036834500de 0x10ba037c2990ccd 0x1fe23b87951522 0x2a608f8327099d) (w 0xf2a074c0051aa9 0xcfc2128d6b0a9e 0x75617683c28217 0x9142ea829505c9))) (q (q (w 0x26d210ace1514ca 0x141426e42458b86 0x160470f4269890e 0xafe4d886d8852b) (w 0x20f442881771091 0xf0e0b7887286e3 0x1aec70a8ad306ad 0x13bc21243579c46)) (q (w 0x11f619785b48797 0x852253c48f1981 0x2e7405942158d76 0x13a619b8c1489af) (w 0x5a409980890ecd 0x23bc4608a7b02ca 0x15342d445058036 0x11540bd84248a2b))))) (q (q (q (q (w 0x4a46ec8b9c8a67 0x44e25581128a73 0x8c2031c06307a1 0x146af44ab8f42) (w 0x44e25881128b63 0x24c06080bd076d 0x16da2e1c27716de 0x1e0a12ec5d504ba)) (q (w 0x20443245d59d5a 0x16d470385b28bcb 0x3dc07887b48c0b 0x4d409d8cae8c83) (w 0x2792333cc93076a 0x5ec007466d8236 0x19be07880f71852 0x1b6233bc5090b6d))) (q (q (w 0x121c35484dd0c2e 0x3c409c818e890f 0x123c3338b2101ee 0xd3400645d38ba6) (w 0x27ec4ac46178692 0x14ae29588c88ccf 0x231c13b835d0b85 0x195c5244277980a)) (q (w 0x1ade67a8c048cf7 0x59462c80511835 0x49c5f683f90f76 0x283a35dcc051176) (w 0x1b6e0b387410112 0x1a5e34b87651105 0x30623acc64d03b1 0x1de43c587d30f92)))) (q (q (q (w 0x1d427984f505b6 0x15542de816b015a 0xe8423b86970aa2 0x320a2a8c23507ce) (w 0x1d6408445558742 0x514080822a8eb3 0x1ec43d587350f3a 0x40623b8a93025a)) (q (w 0x1d640a2c64d1155 0x4dc2d08aae8e6b 0x9f453187bb0d9a 0x1d6639a8c050156) (w 0x11bc23b8e97116d 0x230a3aec2350856 0x22dc1ad84c50bfe 0x6fc55784150332))) (q (q (w 0x168412f826b034e 0x1d7415d82bd0dde 0x8d4215852702d6 0x19c460288c104fa) (w 0x1bb4317862c84d7 0x1e6c4618a5503fa 0x1a5c11583e107ce 0x306c45b83a108ee)) (q (w 0x8d438080cf184e 0x2ab460288c104fa 0x21942ac86df045e 0x19ec33885c70e6a) (w 0x22dc2a8888c8b8f 0x23042e3826b019a 0x1b7c45988bd0cf6 0x9ae39a87591086)))))) (q (q (q (q (q (w 0xedc2e281fd16b5 0x9f4463827716a6 0x149c13581fd980a 0x3932135c7350cf6) (w 0x106c0d388b70f8e 0x308c1f985bb06ba 0x1c0429388c704ee 0x219433d88c1046a)) (q (w 0x306c08d822f155a 0x1b7c602826b026e 0x40213bc73504fa 0x22da080c2350742) (w 0x46c13b8101040a 0x1d64421816f04d6 0x1b7c4328aad0ab2 0x19ec460827d045e))) (q (q (w 0xd544e541018e6a 0x22dc07c8637082a 0x301413e82350856 0x1aea135c1fd0ce2) (w 0x1cd413e85470a9a 0x19c29542778202 0x230c1fe85dd0642 0x15543cd83e714aa)) (q (w 0x9f40678c1b0456 0x11dc11a88c10742 0x40409381fd04d6 0x149c33d8735180a) (w 0x1cd408086b704ee 0x19c0368dda80cf 0xcc04a4101828a 0x1b408481008067)))) (q (q (q (w 0x1c2431c406780ce 0x1b042328bbc812b 0x51670d86f48203 0x36ca0a9c29702a5) (w 0x13bc11041fd8a3a 0x1b0c543426b8742 0x13da0e9c1d30792 0xdec00b427789ea)) (q (w 0x7c401385a6852f 0x7d60bb81f486ab 0x34ba1aecb571d91 0x12ec0b343b780da) (w 0x7fe0ff884a8793 0x210a1fec6531085 0x1934421441b8cae 0xf04680442b90b6))) (q (q (w 0x8540398a988783 0x11964c7871c80e7 0x59225dc7411085 0x35bc42144f79852) (w 0x14ae61481688a4f 0x212400b80c709b1 0xca423f85348aa3 0x1556232800088ff)) (q (w 0x107c29e858d08d9 0xafc23a85c4883f 0x1b403986a7060e 0x11e416a40739c02) (w 0x15e411584ed0b4a 0xfc43d0878f0742 0x2104067801b0022 0x49c09181690cba))))) (q (q (q (q (w 0x20fc6b88def0102 0xd8c1b8871110a6 0xafe421871710a2 0x210c6b880810a55) (w 0x1c5c15f884d05ab 0x215a15fc36306e2 0x210a15fc2bf0836 0xafc0ff43079bde)) (q (w 0x213c0948306857f 0xd8c38b8371057e 0xdc657d8078860f 0x1c3442f825110b5) (w 0x4a425d88408837 0x210223ac539151a 0x373c7568913151a 0x218223ac85108ea))) (q (q (w 0xf4440b841b8836 0x319c3d88a8f0e4a 0x98c2a783fd10b2 0x36f40ff806d108a) (w 0x1e409b88470236 0x214403d816700da 0xff6384841a83ff 0x7142378a431941)) (q (w 0x4dc08d806d1b7a 0xff40ff884102ce 0x1ec428884f0a9e 0x210a0ffc9131082) (w 0x3c429343fd9bbe 0xc1c424883d03fe 0x368c36741ff88ea 0x13a4357871e8837)))) (q (q (q (w 0x93412382410e6e 0x369223ac33d0a76 0x2e3a25dc24d067a 0x91c39b84bb044e) (w 0x7ec326841a844f 0x89c1bb84f90d3e 0x7ee23a833d00da 0x11d40fd81f10b4d)) (q (w 0x1b42c841fb80da 0x35c46f41fb83f6 0x1c34010422790b6 0x213c27a89508043) (w 0xdde110822b08ee 0x15b4325845f008d 0x2fe412d85ac808f 0x117e03688de8837))) (q (q (w 0x30944ea4475802e 0xfa25dc06d093e 0x5c56185b50af6 0x39d419c84ba89d3) (w 0xa3c00b888506fa 0x15b42a04147828e 0x149e348807889f3 0x89a26ac4d500f1)) (q (w 0x2532295c01700da 0x2aec08d811f144a 0xdec1a78e748a77 0x14f61ca8017110a) (w 0x2a2c353845b05c9 0x399a172c07914d2 0xd2c73a445b8d5e 0x39d22c6c017069e))))))) (q (q (q (q (q (q (w 0x16960d1819d0342 0x169e5a3814102cd 0xc84184811f1299 0x21ec3aa837b1402) (w 0xbc419782a9049e 0x147c1ea846d0582 0x1c042d98a810b6e 0x11d413185a5002e)) (q (w 0xb04043451f80f2 0x11d400b837d0a76 0x10fc3268aba810f 0xe7c20745ad8e02) (w 0x9041238e750ca6 0x1c0421f8297049a 0x1e546fb439f802e 0x1a72207c4e50a12))) (q (q (w 0x97c64545bb84a2 0x934123858c8b8f 0x5c1cf8701087e 0x1b4452084368bff) (w 0x18b651e85b30b6a 0x2be418485c700f1 0x47c63387b10e4a 0x151c379856d1ce6)) (q (w 0x370c1a88e530642 0x10fc32c8dc90412 0xe7c1a7834b0e02 0x18b41be4309802e) (w 0xc2600b85ff0612 0x5c18485ff1109 0x5c2ff837c8613 0x10fc326858c8c5b)))) (q (q (q (w 0x88a2c6c39f0e02 0x2d5c7648afb09a6 0x275464587230b66 0x195c2e2833d00da) (w 0x1c0421f86590412 0x310400b839f06a2 0x18b4326862109d2 0x8241cf8351069e)) (q (w 0xc242c68c2f033a 0x5c380843f0bfe 0x127c074835c8c5b 0x1a4465084e90e46) (w 0x193431086590d0e 0xcf41a8834f00da 0x195c2e2819d073e 0x82400b8701087e))) (q (q (w 0x1634617862d06fa 0xd7600b85ff0612 0x35c6fb8b191aa5 0x195c32c8087019e) (w 0xdf4326887b10b6 0xe7c19e83510642 0x1634617819d0412 0x5c380843f0612)) (q (w 0x21e1ae80790bfe 0x25e457c85bd07f5 0x21ec4c086570a76 0xc84380843f0c9a) (w 0x82400b839f06a2 0x98c184858d033a 0x21c237835d00f2 0x14f2104c5ad010f))))) (q (q (q (q (w 0xd2c043820904a2 0x21e2ff8017073e 0x343c043822908e9 0x1c0421f839f067a) (w 0x82637b8087802e 0x45a128c0170f5a 0x1474148829b1a0e 0x90412583951cea)) (q (w 0xbcc128824d048e 0x21c00b8701087e 0x1b6410441178412 0x94600b8379053a) (w 0xa46380822d087d 0x1c743f08b4f1141 0xa440b3828118d2 0x94428485130a32))) (q (q (w 0xbc46268379066e 0x92c1ca85a51cea 0x1b412682470482 0x21c00b8701087e) (w 0x351a148c1170412 0x1c0421f888500da 0x17da184c209002e 0x1e41d0851f09ca)) (q (w 0x170434889790cc2 0x3c46fb86570ca6 0x51c23a80cf017a 0x82416086591252) (w 0x65414b833911e6 0xbc41848089010a 0x1c0421f839506fa 0x2b21aec087002e)))) (q (q (q (w 0x260403c851f09ca 0x194c2e0869112f2 0x2df46fb80d70cae 0x59409a80c1129a) (w 0x224042819506ba 0xbc419c88f30612 0x51c32c837d1252 0xe5442d8475052e)) (q (w 0x21c00b8701087e 0x193414881170412 0x3982056c701087e 0xbc41be824704a2) (w 0x5c380843f0426 0x45e04385a5015a 0x45c05685a50289 0x10fc32680170412))) (q (q (w 0x338c2d341178e02 0x1b41a4833702d2 0x45c1ca851d002e 0x5520a3c0870412) (w 0x169458985190b0e 0x9341238241072a 0x21c00b8701087e 0x55608b80ad0412)) (q (w 0xaa2128c37d002d 0x94416086d10b8e 0x14ac11087a30eb6 0xe5423a83a10a3a) (w 0x196432689791252 0x10fc6fb81550cae 0x139410480870e02 0x19341ca4155822e)))))) (q (q (q (q (q (w 0x1c0421f81550a12 0x55608b8209010e 0x9441788213052d 0x8a605680870452) (w 0x51c2418d7b15ad 0x2c4c112815506f2 0x90417880ad048e 0xe5428485a5086e)) (q (w 0x8a41268209022e 0x21c00b8701087e 0x21c19b8144810f 0x91c12085a51626) (w 0x8240568229049a 0x5e3808017087e 0xa345c287970b55 0x35dc1bc8e7505da))) (q (q (w 0x10fc12382410496 0x1b407f81430212 0x27240448166810f 0x99a056c31f0e82) (w 0xc7400280ad0b92 0x45c63887b4822f 0x11a4681893e828b 0x45c3da80c3193e)) (q (w 0x1fa4056807912fa 0x51e00b825f0772 0x260c0a3899512a1 0x196408b87b50186) (w 0x18ac4a841478ca6 0x8bc19e898d00ce 0x23840a2814706be 0x19643da82750186)))) (q (q (q (w 0x1dcc2344145822e 0xd6c02f895106ee 0xe8411b83f9042e 0x33c15a80e512c2) (w 0x29ec385864d127e 0x1fac0368091010a 0x19644968bbf063a 0x45c12f807912fa)) (q (w 0x2b40a286531306 0x128202fc31f002e 0x19244c440ad8112 0x2b6056823300be) (w 0x1e208bc74500f1 0xc1c37340e981d2 0xc1c424414581ae 0x55612587ac828f))) (q (q (w 0xa8a104c01707e1 0xb0c0274225991a 0x81a027c1cf04c6 0x123c03c4207802e) (w 0x93613780788453 0x1e2128c27300f1 0x1abc03c42678d56 0x9ce344807884df)) (q (w 0x1e2148c68b00f1 0x272403c42978d1e 0xbc634280788547 0xba183c6710935) (w 0x1a9c03c402f802e 0xc7624580788613 0x1e219bc6710931 0x124c03c435b892a))))) (q (q (q (q (w 0xe5600b86e886bb 0x70a0ddc0170375 0x5c37541c3802e 0xfc63548078873f) (w 0xdaa13dc27b00f1 0x5c4fb436b802e 0xcfe00b833e87f7 0x1e21bfc01706fd)) (q (w 0x5c1c243f387e6 0x11d63108078870b 0xe721c4c0170711 0x5c1d6439d802e) (w 0xee600b83b8875b 0xffa1e8c01707a1 0x5c58643ff802e 0x122e3fd80788907))) (q (q (w 0x104a247c6710fc5 0x19c41ea44138ce2 0x124e33886c487ab 0x14a2182c0170609) (w 0x5c4ec44958ce2 0xb4600b82d08933 0x1f7224dccaf00f1 0x5c212449f8ce2)) (q (w 0x13a662b8078884b 0x1e228fc6710fd5 0x5c2184529998e 0x14ae62580788863) (w 0x1e2219c0170865 0x2a2c03c453b9a26 0x161e64580788a7b 0x1e22c6c671106d)))) (q (q (q (w 0x5c22b45a59a32 0xe0600b838088af 0x1e22d5cd9d00f1 0x328403c45ad8d62) (w 0x12fe00b84be8b8f 0x2b722e4cc9300f1 0x5c26445f78ce2 0x132e00b84ca8993)) (q (w 0x1e2049c09300f1 0x5c26745ff95ee 0x137e00b84de899f 0x14320efc01703bd) (w 0x19c4149450d802e 0x149633885248527 0x317a310c6711d95 0x183403c462d8ce2))) (q (q (w 0x18be74e80788c1b 0x1122298c0170a61 0x19c425e44498ce2 0xe600b8038897b) (w 0x1e231bc6ad00f1 0x5c39643a5874a 0x105633884148c73 0x1e22d7c6710b5d)) (q (w 0x403c464b936a 0x3b607680788003 0x1e20e2c0170389 0x19c4321461f8c3e) (w 0x9c613880788c87 0x1e230cc0170c31 0x19c40f6465396a6 0x1006338840083db)))))))) (q (q (q (q (q (q (q (w 0xda342ce6900f1 0x22a403c4037802e 0x1a2666e80788d0f 0x321a345ce0100f1) (w 0x5c186468f8ce2 0x1a4600b8706861b 0xfd22bcc0170af1 0x5c37843f5802e)) (q (w 0x134600b84d08d2f 0x195234fc0170e91 0x19c41ef4655802e 0x1656338859487bf) (w 0xb8a204c6710811 0x19c414142e3802e 0x17c633885f08507 0xb621dac3b500f1))) (q (q (w 0x5c19542d9802e 0x13602680788657 0x105a350c6a100f1 0x5c08544178ce2) (w 0x9e633882788217 0x1e20d6c0170359 0x1c3c03c412b8256 0xd1e1a380788d4f)) (q (w 0x1362054c0170151 0x5c35a44d9802e 0x1aae00b874e8d53 0x1e2079c0f300f1) (w 0x91403c4295852a 0x61600b8184848b 0x18e338801700c5 0x1e22d8c6710b61)))) (q (q (q (w 0x121c03c4215842a 0x9a61348078890f 0x1e213fc67104fd 0x5c299435786ae) (w 0x174e2e980788a67 0x1e22e1c5c300f1 0x19c41aa44a7894e 0x7d600b81f486ab)) (q (w 0xf021e5c0170795 0x119403c43c1802e 0x5e00b847e88cb 0x107a23fc55500f1) (w 0x1cc03c441f8ce2 0x15565d5807880e7 0x23ca03cc45b00f1 0x5f4318445b8f66))) (q (q (w 0x19c636483068c63 0x23fa1afc35f045d 0x307a356c9071582 0x332c3be46af8a56) (w 0x19343828167010a 0xe7c1c488028d63 0x1b9410446b58d26 0x104235bc0670ab2)) (q (w 0x1ac638286b10c9a 0xc2a35dc2c909b1 0x47c2ac832d0992 0x924121800a8617) (w 0x356c53c81888017 0x10fc03388b88313 0x66c1dd40679196 0xafe0be82be8493))))) (q (q (q (q (w 0xeee46782630811 0x3b0a204c9131131 0x98c1bf44c99226 0x216c46f82c90d83) (w 0x2040e446c39216 0x34a468887028d8b 0x1a4c1ce46e59be2 0x293417c46e78522)) (q (w 0x47c30c46e99786 0x1bb6358843e8dd7 0x3a0c0ab833311bd 0x104e5af84128de3) (w 0x237a379c51b1041 0x108c62c46f5816e 0x25c0384423872e 0xe4428084b719c6))) (q (q (w 0x16d40b381650846 0x1c6094856f16ae 0x1e5404bc79d0771 0x219c0b888d6896f) (w 0x1bde46c8c63143a 0x219c1a88ddf1159 0x5ec0b888cf1042 0x106c46f470182fa)) (q (w 0x20844138ac307b6 0x219c0b7816d119e 0xe3438088d70afe 0xf6e46c88450dee) (w 0x30cc5e18a4d1159 0x20840ba88d70082 0x235a020c3db0de2 0x23640bb81730de6)))) (q (q (q (w 0x106c02088ce8837 0x1ba4456404187b6 0x2eb461f82f305de 0x235c1ed817f119e) (w 0x1ba602088670afe 0x2c72143c2870fd9 0xa1c72780e30296 0x5320a5c8d918c6)) (q (w 0x1f3c1438e4f00fa 0x2364631803d0296 0x10443386e91042 0x1bc4467403d87b6) (w 0x10637288670836 0x52e46b8e2111bd 0x211401e886702e2 0x385c519414d8082))) (q (q (w 0xa1e1a88bad06f6 0xa1c467817d0295 0x5340208845007a 0xa6408782de8083) (w 0x16cc37d815d0da2 0x287c0ab410f86a2 0x43c46b414b908a 0x208401e814b02f6)) (q (w 0x1bea087cbad0082 0xd445ab85b309b6 0x235c0bd814a829b 0x23645d6810f029a) (w 0x43e0208821007a 0x5e446b86f51089 0x236408788cf02fe 0x22b2087c0411042)))))) (q (q (q (q (q (w 0x30cc50f8bc3084e 0x5b40b98845119e 0x104410810f10ce 0x1edc0e1403d807a) (w 0x10c04d89c08083 0xbcc2db815107b2 0x291a021c1fd0a3a 0x29642d9410f8252)) (q (w 0x15f422c8bbc8297 0x20a5c14b065e 0x18ec5c5414d8ade 0x16cc13688870dfa) (w 0x7220a8c57f06a2 0x112c0e1415783f6 0x7f608d850c8393 0x2394434817711d5))) (q (q (w 0x1f541508600850f 0xb1c39c871b0fde 0xc9c28642998586 0x21f408f89508543) (w 0x1dbc3de81ba864f 0x106e6ef843e87b7 0x213c30c8bff06fd 0x211c131806d1b7a)) (q (w 0x1b45d6803d0582 0x116642a81470146 0xdfc25b826311d1 0x377c74588ea89b7) (w 0x18ee036801b1bb6 0x23aa372c2c11759 0x1b9426d838f09e2 0x35c31d83ad0eb6)))) (q (q (q (w 0x1b41a881fb007a 0x15fc2ba8df708b2 0x41425b44db8a8e 0x6c1c782f50c77) (w 0x17bc0be89328dcb 0x1b943ad83ac8bdf 0x6c6fb829f028a 0x541d1891e828b)) (q (w 0x4b40da811b0242 0x225c3d087af0456 0x11dc38b820912aa 0x13cc27589431202) (w 0x37dc22c801b09e2 0x15fc26d85470aea 0x48404b85ee8243 0x15d46fb84590036))) (q (q (w 0x25e2bf84db0a8e 0x23ec241896f1ce1 0x166c23b83690b36 0x1b140b0412182fa) (w 0x123c5cf88990246 0x1b8448f830512b2 0x4844a189010e2e 0x342c04b80cf0206)) (q (w 0x116432e801b028a 0x136c2a385751bee 0x283204bca4b0afe 0x4866a88df11226) (w 0x15fc0a389010c62 0xd4420d4145812e 0x22620b0cbad019a 0x330c0b481b58cde))))) (q (q (q (q (w 0x2ccc66081b48747 0xc1c2c1857f0746 0x5842ba85811aa2 0x5ec41741b5812e) (w 0xf221d1c95710aa 0x494609805102a6 0x2eb40b083a3036a 0xd4404b857f1aa2)) (q (w 0xa7c6b8827c80a3 0x5860788c9882a7 0x5f40a98d510811 0x54c2fd8d0a82a7) (w 0x1440a381450e2e 0xf0a028c57f012e 0x268c480409782fa 0x241a04bc147012e))) (q (q (w 0x8bc18284830752 0x20c02e414588ee 0x37dc2a3814511f6 0x2b0c27283cf162a) (w 0x276c0b68825104e 0x2414435884901c2 0x15ec2bb859d0dbe 0xcc202ec051012e)) (q (w 0x3866b7808119c6 0x51642a816f10e9 0x210a0a9cd730661 0x54c04085e502de) (w 0x51420c83dd1586 0x51450e808b012e 0x25c2bb857b00ba 0x3840ab405d80a2)))) (q (q (q (w 0x106456183dd162a 0x1b402880e1943a 0x5162bd857700ba 0x35c220810500fd) (w 0xc8437c407f823e 0x100c08f8263097e 0x17642eb88750e6e 0xf402881a3033a)) (q (w 0x51402e8e8300da 0x4144a380e0820b 0x15dc02e806d00a2 0x213a070c57b0ada) (w 0x416415887102da 0x37dc0fd807f1045 0x1fe0b6806d007a 0x1fc0a2c4931779))) (q (q (w 0x151c0b6882f143a 0x15b4082857b00ba 0x15ec0a2407f80a2 0x84402888750ada) (w 0x18ec1bf414580fe 0x21a400d826301ae 0x1fc0a28df703f6 0x41402e806d007a)) (q (w 0x10ac028856d01c2 0xd2c6ef834280ff 0xfc2318e9081c3 0x5c443a80e11d02) (w 0x1fc741838d0716 0xd0a082c05d00a2 0x51607881690102 0x95404e81e106f9))))))) (q (q (q (q (q (q (w 0x59c02980e11d02 0x244c0a2878300f6 0xaca0a2c1711d06 0x1d6c740838f04aa) (w 0x21a43ca87a301c2 0x37dc0fd886f01ae 0x4145278871028a 0x1b401e817110ea)) (q (w 0x174028807f1d06 0xdf4160837e820b 0x384647414584aa 0x23ac00d8263028a) (w 0xf46fb81fb01ae 0x41402e8e8300da 0x2262070c05100fe 0x5164898ead151a))) (q (q (w 0x6c0c2864f1635 0x59408d80c11a9e 0x244c0b088990dc2 0xdf20a2c1451286) (w 0xd0c12581539aae 0x51403d816700b6 0x151c08280e11226 0x174028807f00da)) (q (w 0xff439281e280b7 0x11dc217811f0f62 0x1ef434181c881c3 0x1d8c12a8885007e) (w 0xc841a58af91d02 0xd0a082c06d007a 0xff4082811b1bde 0x38442785710ae6)))) (q (q (q (w 0x7fc6fb81fb108e 0x3a0c02d8851107a 0x1fc036803d0a8e 0x21ca01ec05d00a2) (w 0x373c416885102da 0xf6028807f007a 0x1466e981751ca5 0x16e0368a4d0b21)) (q (w 0x172202ec50b13a5 0x126c1b8864b0176 0x11cc254843280ff 0x224363889881c3) (w 0x92c1df4105810a 0x5161768b4106f2 0x147a0abc54709bd 0x3245064161826e))) (q (q (w 0x22640bf8a0c8193 0x1cf44164185801e 0x7267178960836b 0x283a0f1c2cb06d5) (w 0x284a0ffc1350272 0x2442108c379053a 0x16fa13ec3351656 0x19344b6409b8136)) (q (w 0x6840d1819d176e 0x3ee07d85b0833b 0x8220d0c19d0a35 0xcd447241a38872) (w 0x12b4518427d84fa 0xa760ce86050b6e 0x125c1c684af1279 0x159a159c0bd1646))))) (q (q (q (q (w 0xc1c00042ed833a 0x8360ce820c860f 0x26e2198c19d072d 0x67450d4335833a) (w 0xe360ce8a1c8687 0x10da1cbc19d1629 0x67400643a3833a 0x1e0ce8006801b)) (q (w 0x12521d4c19d0ab9 0x67454243bf833a 0xf3e0ce89a08787 0x1f121d3c19d074d) (w 0x67445343dd833a 0x10260ce8ac287fb 0x358220dc19d1429 0x6746cf4433833a))) (q (q (w 0x10e60ce85c8886f 0x37d2220c19d0bc5 0x6745894459833a 0x11ce0ce85ae88c7) (w 0x1c721d7c19d075d 0x6746c2448f833a 0xcbe0ce832e892b 0x106224bc19d0d09)) (q (w 0x6746ff4419833a 0x7060ce81c08937 0x28a256c19d0f7d 0x67405b40a3833a) (w 0x12be0ce8bbc816f 0x17c226dc19d1b1d 0x67435f44df833a 0xed60ce83b489e7)))) (q (q (q (w 0x389a1a3c19d068d 0x67430b451b833a 0x11f60ce847c8abb 0x38aa080c19d0201) (w 0x6740394567833a 0x15c60ce8e2c80e7 0xfba023c19d008d 0x67423f43ef833a)) (q (w 0x11960ce846488ff 0x108a005c19d0015 0x6740384423833a 0x52e0ce814a80e3) (w 0x542087c19d021d 0x67403f4151833a 0x6760ce8c8880ff 0xde4129828d0a75))) (q (q (w 0xe2c19783a8851b 0x19344ae438b8722 0x10b406d82208753 0x11440e2811908f2) (w 0x8243d787a10b46 0x89611282b6885b 0x67c16e84370a41 0x14ee19481e2833f)) (q (w 0x15ce48c864d1165 0x2dfa2bac0751739 0x37c450645778b1e 0x1a2c0c6111d62) (w 0x9e447e40078366 0x90e12189ee8367 0x282a2cdc1d911e5 0x1dda2d1c0f701e2)))))) (q (q (q (q (q (w 0x118a2d7cd511226 0x17f42c845b18426 0x181c2d6459180da 0x2dc41cb45ad8c1a) (w 0x17260b786908b7f 0x175e19f854f1299 0x237c4c4853b11e5 0x231229dc98b1216)) (q (w 0x376a2cdc01b0b36 0x16ca2ecc06d0c9a 0x15b431f847388e6 0x6c2ec88f28bc7) (w 0x271a084c06d0212 0x6c084822f1a1e 0x1766324859a8037 0x112600d844914dd))) (q (q (w 0x131446186470b35 0x22dc22488b908ee 0x97c11a88c1040a 0x112600185d9165a) (w 0x101445c81ed19fd 0x16f42f387cd0f42 0x33c15a85dd1186 0xc0df81990892)) (q (w 0x81445b83a10036 0x69c11a85d91182 0x7b6537801a837f 0x18f43108e5b0bed) (w 0x11dc26288c303ee 0x7b403388b9068a 0xaec2d0843704be 0x69c0df8c1b155e)))) (q (q (q (w 0x81445b801b046a 0x22ea0dfc5d91182 0x22e423784f90096 0x230c2de84690cfa) (w 0x1fdc2f588cb0c8e 0x8843cd879915aa 0x210c16b84f50b36 0x3d4072813704be)) (q (w 0x339c15c88c9019e 0x8bc0df8521057a 0x81445b83a10036 0x8d42ec81091182) (w 0x4dc1d886528097 0x12c00d85ab155e 0x12c07786ee8097 0x166a025c5d90036))) (q (q (w 0x12e02581bf8c9a 0x3b46c581ef0b35 0xfcc2e181d70b8a 0x19c02585db019a) (w 0x67c00340ed8036 0xe0c1de83bf000f 0x70440f803501a6 0x1e8c5f680270e62)) (q (w 0x155c2a983e91176 0x227c5e383c70a8e 0xe84160801b1526 0x4444088bd046a) (w 0x12c055884302de 0x462b98109045e 0x13d401380071191 0x210c066801b0c12))))) (q (q (q (q (w 0x19ca003c04b0156 0x3b4003889f0022 0x2abc03388b910ca 0x46c11a81bf1836) (w 0x49c099813b026e 0x4614580078036 0x9e07a86570a09 0x6c09981371a7d)) (q (w 0x1e0038011004e 0x22dc4f68ce11a09 0x6c09b8133000e 0x59c003c04b019a) (w 0x306c00381648023 0x460df801100ae 0x4418f82b102c9 0x1e025801b000e))) (q (q (w 0x1c084835f0d65 0x96402487a4800f 0x15cc1c184ff05b6 0x61c726889c8023) (w 0x199c49b401b8302 0xd6003843e804f 0xb8c16c84550369 0x13bc0104049800e)) (q (w 0x12e00382088043 0x109202bc0070759 0x15cc5bc4067800e 0x336003859e8157) (w 0x1c485845b09b1 0x3b60ec8bd081a7 0x42609a80f10871 0x6061488693073d)))) (q (q (q (w 0x12ec1eb89e105ed 0x1b6436a8b6904a2 0x262c19686b50522 0x13e41d1848f10f6) (w 0x15042a38b210ade 0x1c479835b026a 0x8b4222808e830f 0x242c5ce837b199a)) (q (w 0x163c1cf83210652 0x12e418482671316 0x2c8400480050d26 0x4d42a085470a8a) (w 0x2db4148419f86b6 0x141e88a55033e 0x23cc09a835b0012 0x39d20c3c187000e))) (q (q (w 0x1c1c4419f9856 0x13d41ad86e6836b 0x262449d8d0910b6 0x2ec42d82cf000e) (w 0x4d44c481651a12 0x162c41a41098212 0x237c0c38108837f 0xa8c2cf41099d76)) (q (w 0x2409a8109000a 0x195c5e84187800e 0xa8c0c385270b8a 0x4d41ad8109000a) (w 0x4d431541098012 0x1c21f80c30012 0x4d42cf818786d2 0xa9411541d7800e))))))))) (q (q (q (q (q (q (q (q (w 0x1cea0ecc0070862 0x11bc33e81d90cb2 0xf8457385451276 0xf441fa87a115aa) (w 0x195c4bc85bd0412 0x26040768bd111be 0x79c084800903ae 0x1c09a8187063e)) (q (w 0x61e00386ba81db 0x216c4ae80a50a65 0x7b62de898083af 0x7be17782eb1ce9) (w 0xb041bc82e10ab9 0x594067837f0d86 0x237c1318d09026a 0x42407688f31d76))) (q (q (w 0x1244ae41f7800e 0x182024c93b1252 0xfba019c5730066 0x124019844b18de) (w 0x91c1208e750696 0x26241bc837d0472 0xe1416082cd058a 0x24ec41a837f0d86)) (q (w 0x2a346f780cf00ea 0x228c053816502ce 0xda4494813512d6 0x342442d84990e56) (w 0x23cc75d88df04c6 0x7dc43d810901da 0x37bc41a4033800e 0x7dc43d803302da)))) (q (q (q (w 0x10fc684885b026a 0x1ccc0c14033800e 0xd0c0d0808e8093 0x34a030c009000a) (w 0x14208812300da 0x3b605f82bb0582 0x21ec0768173037d 0x2984091806d1216)) (q (w 0x892076c00701ba 0x42600382090f1e 0x142c225893b18d6 0xd0c49485b30b6a) (w 0x26ec2a9898b12ba 0x228c05385470ab2 0xcc06e894d12d6 0x60e530812310f6))) (q (q (w 0xe1a0d0c0070b15 0x296c23c873f0356 0x20d4635862708a6 0x2ac12289790342) (w 0x319c1f483e31302 0x1e3c3d787210232 0x71410483ff08e2 0x24a402e893b0dd6)) (q (w 0x25344b588a3014e 0x23cc060811b01ba 0x21ec01980050822 0x3b446f8a610246) (w 0x46600385730306 0x23608c808d0069 0x45208cc007067d 0x6fe27282a705e6))))) (q (q (q (q (w 0x1020fbc0070c31 0x6fc2eb8389085a 0x25344b588a30982 0x24a44ae887b0236) (w 0x1e3c1f24041800e 0x138c12282090732 0xcc060894d01d2 0x7ba0dfc0071252)) (q (w 0xde41bd85f70436 0x19a463383e11302 0xc343d7832103ce 0x6fc00382090a1a) (w 0x5a403a80411276 0x2d408d80dd129a 0xcc002841111e6 0x237c530812310f6))) (q (q (w 0x2344ae818301da 0x7d2020c3691252 0xe2406984e10092 0x242c22d814f0e4e) (w 0x60c046895d0082 0x104409188f310f6 0x228c0028a610236 0x15cc019894d12d6)) (q (w 0x3a440174041800e 0x1c3a6402f9376 0x15341ed85348093 0x3b632880f2811b) (w 0x47c2e489b7097d 0x1da417f887b08b6 0x1c036890b0712 0x2574052802e81e7)))) (q (q (q (w 0x1c091874c8307 0x75e00381d6837f 0x296c0f5873f0349 0x4244c0844f0156) (w 0xe6c39d84710c9e 0x1e5411082310af2 0x1e84494896b1146 0x25341ff87db0412)) (q (w 0x1162055c0070ae6 0x13ac4c481090896 0x59c03a80ab09ea 0x89c0df883503ae) (w 0x228c0538d511276 0x2534020885b12d6 0x48c1b489290066 0x184446f41a5853e))) (q (q (w 0x9946c141a5834a 0x25344ae8183005e 0x3bc079418390f6 0x25340d2804110b6) (w 0x15ec29240f38066 0xb3c22585b50002 0xe5c1cc8989056e 0x13742718b7d09ca)) (q (w 0x30403a80071252 0x8243c781650b4e 0x10442d800901e2 0xcc0d2836905fe) (w 0x6fe00380f311be 0x13ac2db844b0211 0x20441a80ab09ca 0x89c2d38075087e)))))) (q (q (q (q (q (w 0x29c00481bf1276 0x10442d896b1146 0x6941b4892905fe 0x1c0798033129a) (w 0x257405285d68157 0x1ebc0c140f3800e 0x1c1c482090f6e 0x257474880f301e2)) (q (w 0xcc0d2887b0156 0x1bb447940ab8082 0x26ea079c0070156 0x1f4419f898b0b0a) (w 0x253403682751ce2 0x257405588f30066 0x1c02080f3014a 0x262c73887d08213))) (q (q (w 0x60e0038585186e 0xa8c0c189bb0a61 0x2940848227096e 0x144ae80f31276) (w 0x104019894d0012 0x1c05588f30266 0x3bc312898881e7 0x61c26c88df05ae)) (q (w 0x216c18d83210e8e 0x2ac47981330082 0x205446f4109800e 0x216c0848e3b030e) (w 0x2ac47981330082 0x14ac19081808213 0x29ac4c58165017a 0x60605588f30266)))) (q (q (q (w 0x16dc5408d37087d 0x1e840c0879509ca 0x15641c482091006 0x332c067898b1276) (w 0x59c0b28a6b0f2e 0xcc4a681091216 0x3cc05588f30266 0x145b6800710f6)) (q (w 0x2ac47981330012 0x60444282928213 0x1fdc40182c11cea 0x15641c4837d1682) (w 0x2ec737898b010e 0x594485883503f6 0x4240b7816d1996 0x10442d8033129a))) (q (q (w 0x3cc05588f30266 0x24a2043c00710f6 0x16cc2258441044a 0x139427589890b6e) (w 0x228c05384b71b42 0x10442d894d12d6 0x24ec1fc8075019e 0x1e843c78cf501e2)) (q (w 0x23cc07980870412 0x3ce00380330156 0x242c0c3874d1051 0x3cc2958c370642) (w 0x33d407780bb11be 0x2ac4798133010e 0x106003804110b6 0xdb2043cc6d095d))))) (q (q (q (q (w 0x1c15440ab800e 0x42600382aa81e7 0x2e020c0c00706d5 0x1c1a94183800e) (w 0x6fe00387d0834b 0xe720ebc00706fd 0x1c1dc41eb800e 0x81600383d083eb)) (q (w 0x120a104c00707fd 0x15cc52d4225800e 0x8c62b98712845f 0xc1211ac5730c35) (w 0x15cc5dd4245800e 0x996003843084a3 0x1292133c0070701 0x1c2654275800e))) (q (q (w 0xa4e003852e8517 0x8a152c0070a61 0x1c0e24023800e 0xaa600385a8838b) (w 0x8f201bc007006d 0x1c2bc423d800e 0xad62b986e28557 0x1a5a15bc00707e9)) (q (w 0x1c34f42b9800e 0xb1600382d88577 0x9e2085c0070215 0x1c0d64279800e) (w 0xb3600384d8835b 0x1aaa16cc0070d51 0x1c03142db8ae6 0xb86003851480c7)))) (q (q (q (w 0x15420e9c57303a5 0x1c10342e3800e 0xbde00383c0840f 0x78a182c0070795) (w 0x1c0d141e3800e 0xc3600386c08347 0x25219fc007096d 0x1c3734095800e)) (q (w 0x38600380e08687 0x14ea0d9c0070365 0x90401a4007800e 0xd4e3588034868b) (w 0xd21afc9df0069 0x265c017436b8d5e 0xdb60b9887a805f 0xafa095c12b0069))) (q (q (w 0x17340e942bf8b3a 0xdfe1a585ba83a7 0x1602183c3071a75 0x1b4443438180da) (w 0x41e03681068707 0xd5a140c06d0501 0x1b4246435780da 0xfe0cc803e870b)) (q (w 0xf221c3c06d0875 0x92c01a43898012 0x171417881908733 0x359c39082088323) (w 0x6de0db803485e3 0xd21cdc3210599 0x22401a439d957a 0x16cc20d85b6873f))))))) (q (q (q (q (q (q (w 0x12c33a84aa875b 0xb3c06b82d903ae 0xee632680348763 0x3a607780ed01d1) (w 0x1d42076c6c9066d 0x341c3be433787d6 0x37dc42d89e5024a 0x8c405380d901a2)) (q (w 0x23cc22d83230e32 0x29e1b188a312d6 0xc9439087e90531 0x8240fa80370b7a) (w 0x260408e87290516 0x215a068c8a312d6 0x1c62145c83102f6 0x95c61743638462))) (q (q (w 0xd406e8d6e84af 0x216c39d8276877f 0xf1e35188de8783 0xd243a182530b49) (w 0xe1a129c06d1aa2 0xe0a1e4cdcf04b6 0xd4c1e48253051a 0x33ec18982a484a7)) (q (w 0x244c3be428d8b3a 0x35440e18b011be2 0x282c2a688948793 0x35446e28df11226) (w 0x13f42d788388797 0x94c14683cb0792 0x6d43db817102f6 0x1fc02c818e84a7)))) (q (q (q (w 0x2e7429c83ed0a8a 0x2a34114806d0252 0x373c48985d480b3 0x5c41298a8d00b2) (w 0x244c54685d484a7 0x41c2c38034851b 0x35343178b1887a3 0xf4400480f106ba)) (q (w 0x95419e837d03c2 0xb6474083830d26 0x3a0c14680010d4e 0x16746e78cfb10fa) (w 0x94c0368d0b02e2 0xa4402c83068013 0x41c14a826f00de 0x2eb4051835105be))) (q (q (w 0x2612980091aa2 0x1be5d6806f05bd 0x13f416c40a3807a 0xb620f0c8390b1a) (w 0x16bc50584fd0d2a 0x28c0f089131be2 0x5ec0368d0b1aa2 0x20401a40a38012)) (q (w 0xe3c06781a083c3 0x1a4c01e8b0b10d2 0x15c0f5887f0eb6 0x33ec43e82cf034a) (w 0x5c400480a31b9e 0x261b4806d1a16 0xd201ec503090d 0x28e40eb40a38966))))) (q (q (q (q (w 0x3a02129c2630a1a 0x3a344348e6f03aa 0x100c093833a84ab 0x9547018c2b08c6) (w 0x9560048e8d02e2 0xc840818bf90791 0x11bc293850d04a6 0x1edc0368d0b038a)) (q (w 0x377c01a4103836a 0x40c1e5835104df 0x12408d8129112a 0x30ac6f883fd1b16) (w 0xda40bd8e031aa2 0x2412a8e8d1226 0x93c0f08ebc8207 0x5147298de7043a))) (q (q (w 0x5c40048e8d1226 0x304c33740098206 0x356401a410382d2 0x246e78d510206) (w 0x11bc0e2400982f6 0x26004842a8207 0xd20a2cd510991 0xea401a41c59ae2)) (q (w 0x16fa004c00904ab 0x3162146c419075e 0x21ea14ac501092a 0x21fa16fc83502da) (w 0x20e219dc83b02da 0x1df219ec87d02da 0xe5c1c583af8e0a 0x124a1c5cd711aa2)))) (q (q (q (w 0x16dc0a6832f0ade 0xcbe0a5838b0b66 0x10ac197864d05bd 0xb6216fc009006a) (w 0x355a16cc4e515d2 0x8341468acb0426 0x12cc6ef824b0102 0xd435882df1226)) (q (w 0x12b2004c06d0012 0x159c6fd88270cae 0x83412583870a12 0x11fc14e8b3885bf) (w 0xa7628585b70b66 0xd20aac1550069 0x7741ba432f8b82 0x138a1c3c2ef0222))) (q (q (w 0x1ff4223800f06ba 0x21c5c0e713c6 0x1e0a1e4c08f094e 0xd7444c81750b06) (w 0x111c1c584e307ba 0x27944f180550ffa 0xe2e00480e7053a 0xf2409d85c100fd)) (q (w 0x154036838b0002 0xe2e00489e513c6 0xea411687d700a1 0x287c3538035084e) (w 0x244f1829d0716 0x30bc17787868717 0x64a1d4c0b5001a 0x178c4d3419386a2)))))) (q (q (q (q (q (w 0xea40c981411b9a 0xd43588a4d1a0e 0x278c02a80e70716 0x6840048c3313ca) (w 0x6820c9c00901ce 0x6342d2435181ce 0xe7c4f1438b831e 0xde40a487e68793)) (q (w 0x273c081829687a3 0x1442a683d105e6 0x1d4c44c83711ce6 0xea40c78a0b031a) (w 0x279408d89e300aa 0x39c1a8829d04d2 0x40e00481930792 0x187c28884b50521))) (q (q (w 0x40c0ca835d017e 0x27944f180550792 0x26205fc0090326 0x454088850f003a) (w 0x278c5a083790536 0x24175819b01ce 0xe1a04cc0bf003b 0x332c5d380b506b2)) (q (w 0x15407381990ea6 0xd6205ac9e513c6 0x52426340bf86a6 0x278c05a80bf07a2) (w 0x39c1bc837d042e 0xd141bd40b593ca 0x110c21e8428817f 0x40c33d8b188207)))) (q (q (q (w 0x344f1821f043a 0x138c00e80b505de 0x39c5b586a50662 0x2794060805d0b12) (w 0x2a340c98009174e 0x904081808e8223 0xdec6f3821b0432 0x138c19885890222)) (q (w 0x304352805d16d6 0x1545468ba7001a 0x2d417789e513c6 0x240738193003a) (w 0x40e1a98140811f 0x151c2b083171131 0x7fc131832d0026 0x46c3c181030276))) (q (q (w 0x52c05b86708027 0x39c3c2820d00ba 0x4b465e8714816f 0x137427281a48207) (w 0x22642a6810308de 0x22545078263016e 0x46c00987850512 0xbcc3da8a0b0582)) (q (w 0x64c04c801d016a 0x154047806d1a16 0x2407389e513c6 0x2600489e3073e) (w 0x5a2009cd070069 0x23e07b801d873e 0x22c412816d10d5 0x2e00580348133))))) (q (q (q (q (w 0x1c62b780710b65 0x107c19d82750679 0x40420d84650812 0x2a042db85470ad2) (w 0x283205ac42b0b66 0x6740e0853f0116 0x23c05a8501072e 0x3e403884f9151a)) (q (w 0x9f4004816501ce 0x59407380f900e2 0x68205ac00909f2 0x5bc05bc00f1852) (w 0x4a437f878302e6 0x23c00480b50272 0xa8468540b5951a 0x224437f81ff0f06))) (q (q (w 0x2408d81390252 0x2d41148a8d011e 0x1e0c0b784f68203 0x22a081ca8d011e) (w 0x40e08189e51d5a 0x10ac0b68ead1049 0x40c4358a0d13ca 0x40e546808f0012)) (q (w 0x15bc5ab842308f9 0x1214080810313ca 0x5f405b40b5816a 0x2444c8a0d02fe) (w 0x71405a8a8d011e 0x1ec0648898816f 0x25c05980e702c6 0x2a340478009016e)))) (q (q (q (w 0x3244d340b7816a 0x2d405b81390252 0x2d60478009151a 0x2ca05bc27d0a19) (w 0x326004809706a2 0x41401a4101828a 0x240b48d510207 0xafc3d441058192)) (q (w 0x41400480e7196a 0x3240e28101016a 0x2840ee80448203 0x35440c24045813e) (w 0x4040e28009011e 0x26421540a18192 0x49403482948133 0x288c50640698a16))) (q (q (w 0x16e4285842b00d2 0x23c004857d1aa2 0x24285809880d3 0x40600480988193) (w 0x12ba064c0c90b6d 0x278a034c0c900d2 0x30a428589e50136 0x65c3a981790856)) (q (w 0x23c0048a0d001e 0x3e03481c51aa2 0x1540a080c100b9 0x40407389e302ca) (w 0x3e05080b5001e 0xec157819705f1 0x12c40898489022a 0x23c004840913a6)))))))) (q (q (q (q (q (q (q (w 0x16dc073850b04ba 0x5342da403b8a16 0x1e0c35c85a3034a 0x1ea432080c702de) (w 0x23c00480f101f2 0x68428484e50856 0x11202ec03b0b6e 0x23c2838397083a)) (q (w 0x174041802d0b6e 0x126c729402d8076 0x65c0ca875302de 0x165c0478009141a) (w 0x11841cb842b03c2 0x3c050803b005a 0x195c25685b28013 0xd4230839708ce))) (q (q (w 0x112016c0a1001e 0x16dc283839700ca 0xee03d808f07a6 0x2401d845d0059) (w 0x1df2004c0a1001e 0xd9c186400f8082 0x2a3c102402d8a1a 0xb5c1db80c68077)) (q (w 0x19628f803480bb 0xe2a004c3530011 0x1fc000806f032e 0x29143da82cf061a) (w 0x8da034c18f141e 0xd426d815f0496 0x1a47018e8d0092 0x33c0738c2906d2)))) (q (q (q (w 0x35446f8818b0bf6 0x1a60d08c2b1226 0x33c3ad86290211 0x5a402b82c9086a) (w 0xd43b6808105aa 0x29140c580690242 0x244c6a881451be2 0x370a041c3530bf6)) (q (w 0x14e4301408f9862 0x59406e83028137 0x49409187c28143 0x5dc43c8d290142) (w 0x167448485ed0986 0x9601287e48143 0x2841a68349011d 0xdd412d8980811f))) (q (q (w 0x370a05ac0a1011e 0x17cc05a82eb1856 0x2602047c0a1011e 0x249c15589770c92) (w 0x16743ff8123002a 0x23740048df701ae 0x23c42c80a100da 0x5940128166802b)) (q (w 0x70c2aa8944804b 0xdcc225866b1b86 0x27404f81db049e 0x7c0b4409d8142) (w 0x4943e1807d013a 0xcfc02587bd004a 0x35c00a809b1296 0x37dc050806d11ba))))) (q (q (q (q (w 0x21642ce80090ffe 0xccc4c04015811e 0x560508015004b 0x260c12f83b10685) (w 0x35c160866303ae 0x1ac012806d11ba 0x1e84240846f002a 0x23c42c87ff0096)) (q (w 0x1b446e8df70b3a 0x28200ac0090142 0x95c4c0402586f2 0x941a4834d1b86) (w 0x20cc050817b10b2 0x2a7c4c04025802a 0x9417782eb1b86 0x54419817b10b2))) (q (q (w 0x4344c040158142 0x1ec0b3816900a6 0x21640ba88330142 0x9600a887902e2) (w 0x34a401283bf0f85 0x5d4419817110b2 0xd200ac01510f2 0x4941c440258e82)) (q (w 0x150c01a406b85da 0x23e332803480fb 0x9a04dc1f10069 0xca40c340278742) (w 0x235412288da813b 0x6e401a40a191a2 0x30618e86a0816b 0x8ba064cadb0069)))) (q (q (q (w 0x156c22881cb0f26 0x19c3ce878d050a 0x3c60fa82090232 0x1e74080c33f02b5) (w 0x28605081f501ae 0xdea082c0d70555 0x13a084c34f09aa 0xc840fe404f86ca)) (q (w 0x7e409f805e821b 0xf1c20b41118f6a 0x14d2089c20515aa 0x6d43b48729009e) (w 0x6ea027c2051402 0x262208ac44d0abe 0xcac38d412189a2 0x1dd431f4123846a))) (q (q (w 0x11e2b6804709be 0x4b60f486330c39 0xc0430e840b056d 0x1c6c3ef87f30c02) (w 0x7d43f48323064a 0x7a4107861c827f 0x7440e382f0828b 0x16f41668037027e)) (q (w 0x8e2728022806f 0xe5209fc26b12f1 0x25420a4c5d10b9e 0x37220a5c97d080a) (w 0x5366e18e7305ee 0xb9c0d784d30579 0xd410a83470d12 0x37e06f868882b7)))))) (q (q (q (q (q (w 0x16f401b81450531 0x259c0278984806f 0xde01b80d0809f 0x123a0afc6b711c5) (w 0x21b20b1c5b3104e 0x25320b6c9270616 0xfc428b41718bf2 0x5d6504892c82e7)) (q (w 0x29545478a0102d9 0x123c1d385b482db 0x14642474177875a 0x11b20b1c1630ace) (w 0x256a0bcc5b516ae 0x109c4b24015802a 0x6162138dc882f7 0x23bc474840511cd))) (q (q (w 0x24740b6892e831b 0x1a24061810682db 0x1db418741938a7a 0x216a0cbc1ad04ce) (w 0xce019877d1a0e 0x5a416284e50051 0xa629c80f71226 0x115450580951129)) (q (w 0x1b4c59883cb1aa2 0x13bc0b8898a81ef 0xeba0b8c1210392 0x5a20ccc0351af6) (w 0xc84067837b045a 0x100408d850d04a6 0x664479865b1af6 0x6661b48bf30cc2)))) (q (q (q (w 0x94a0cdc705001d 0x311c3a080cf0236 0x44c47980350336 0x6665f9806d0332) (w 0x10020cdcd7b0069 0x29343678661021a 0x35ec019410d9af6 0x66633d81988067)) (q (w 0x2a3436d870503fd 0xee40cc419d806a 0x4fc33f830e8333 0x4fe02587a1060a) (w 0x7bc0738bad0445 0x1bc01741a58082 0xbbc037402f834a 0x30cc0c241a5975a))) (q (q (w 0x5ee619817a830b 0x184c73182711109 0x63a0d6c1930c46 0xa603f8a8d0052) (w 0x39c5bf854703bd 0x8a42e283b50ba6 0x4fc01a418f80fe 0x4fe6fb89291312)) (q (w 0xc3c6948ead0ef9 0x63c33d813e835f 0x4fe036804b0f7a 0x41c09f810905c9) (w 0x2fcc03c83690cc2 0x287c017413f8332 0xbe02587bd0002 0x287c24b81a51375))))) (q (q (q (q (w 0xbc6fb81210a8e 0xbe03c804b0f7a 0x6b42f481091b69 0xba084c1930612) (w 0x2fcc0848369027e 0x55a017c2550332 0xed41fb8ead01ce 0x1fc11480290b8a)) (q (w 0x19a014c04b0f7a 0x14e43be413f854e 0x4fc1878ead1d0e 0x19840148df70242) (w 0xda4036804b0f7a 0xa60cc8bf3005e 0x8a42e285d30aed 0x1b401e805900fe))) (q (q (w 0x1eb41168034807b 0x14e4094816501fa 0x1a2a02cc06d173a 0x6bc509806709ca) (w 0xa4c43d413f85e6 0x16409f80a51316 0xda4014803d0cc2 0xa65f9802f0332)) (q (w 0x5b404a8069061d 0x814473892f123a 0x265c3368ab8807b 0x262c4a681bf07ce) (w 0x1ef40b88df7007a 0xf603e804b0f5e 0x279407383c907a1 0x1d8407b413f85e6)))) (q (q (q (w 0x13944ee813f00d6 0x1a4187806704ce 0xc2c43d40699c06 0x23cc4a6806b9316) (w 0x15c392804b0f5e 0x1eb207bc1b51006 0x277473a413f999a 0x4fc187806709ca)) (q (w 0xbcc3d68379042e 0x3a340cf40679c06 0x37dc0338655061e 0x1ef407b8e0300d2) (w 0xa401e807d0096 0x9540178bf306d2 0x3ae44f140298772 0x6fc078402f93ca))) (q (q (w 0xa40368d0a807b 0x14f470e86888053 0x279407383a880cf 0x29340bd4069805e) (w 0x1a4526806081cf 0xbe61989e3005e 0x21c02384930719 0x1a6239808680c3)) (q (w 0x1a2043cc6712ed 0x1b4023811300c2 0x39c1d0818480c3 0x148c23780190cb6) (w 0x287c6fb84e5147e 0x15b403f85b316ae 0x1b402587a10b8a 0x79c0a9406988ea))))))) (q (q (q (q (w 0x314267824700ea 0x254419389831cca 0x23cc21082d9125a 0x1c1419083970896) (w 0xe0c2d985b50856 0x1e3c000802f0cb6 0x9b403c806d0096 0xbe1b4806100d2)) (q (w 0xd452684271ce9 0x260c13b8858818b 0x206403b842e81cf 0x3c6429883d109e) (w 0x25c44a880771071 0x3c406b82770456 0x21a03bc3a101ce 0x36fa043c9491dae))) (q (q (w 0x119c01f84e5020a 0x151c0438077104e 0x23cc19883bd16ae 0x2b44494834f0036) (w 0x37dc00dc0c50706 0x1e41368069005e 0x1f241b4806108ea 0x7d43c787a10f5e)) (q (w 0xbe0148bf30096 0xa342d9841f00e5 0x16ca01fc6770a12 0x3aa021c51d0086) (w 0x20f4423884f023e 0x1b42d984e50142 0x211c06b818c80e7 0x19141eb83c280ef)))) (q (q (w 0x9b4039857b071a 0x1a4c01a8a4d040a 0x37dc03b826300c6 0x11c3d085710086) (w 0xf3c279803f0212 0xbc01fcbf30096 0xcc01a402f8052 0x98c316403381fe)) (w 0x1fa42e2807f033a 0x31c06d03ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(3,792357796619945127609552519200),(4,1761313),(5,98967925956747),(6,98967590600851),(7,16107257990),(8,17377065107396725235215872413134773559489896203139951542550534),(9,1253511),(10,128657893703713),(11,7708108006276379231926934898696224),(12,1540279456911474758),(13,80973553066023774016707333912570773679770068415522533924087601363376388366391),(14,1228935),(16,12987052816778589241376),(17,76472675635365371458289696),(18,1261707),(19,569520125813064405312535650375),(20,123158255845408),(22,34759015656392787813941270),(23,76473413563714705534935072),(24,891813343278465159),(25,16107921561),(26,174),(27,18582440458197078118141972640854048475432252595052092370206752),(28,9150666050926625734753),(29,347),(30,2535583481012140424776713698328608),(31,626472924366146536767973965879),(32,1966227),(33,1121520015226642576),(34,62871522002217068389302406),(35,1139539363686473843),(36,1261713),(37,428),(38,9187496482082192269426),(39,623992506203507668607664840736),(40,54408008319310177917214753),(43,432),(44,9187464954686448312466),(45,16980123821),(46,74961924076643762104115225),(47,74961887160650264221007992),(48,626470204061691474967816257651),(49,41875712499088505114653729510691127351),(50,842273196212314227),(51,76473745587089785239273586),(52,344406966260216787753318229531739108622450),(53,7708172398804795323961405168377915),(54,1581239),(55,9335169514963853353112),(56,1013430324896702616),(60,9335133493863415980146),(62,1917034),(63,8338914727845095194738),(65,123159732002961),(69,702645114417717281),(70,309514329630138468605683499040),(71,12953428125),(72,968374536943911051),(73,8338910223695174844530),(74,563003285842821152),(75,1008911880117485601),(76,864776900563828769),(77,12550774955),(78,4611978784842451255321),(80,569518312129322200471960215577),(81,12953518225),(82,1080987070233772121),(83,326701980344585555501182149426733207601158),(84,409863304178384925),(85,1441187618913386528),(86,1116995523670302840),(88,282280555164959807612756787240),(89,1008911880117420065),(90,15503646887),(91,623979815102064580937245974554),(95,12953551021),(96,1121520566727778418),(98,1139542660073554073),(99,1116998272919207993),(100,101167351873674),(102,129205167079578),(104,4868357695575204095682181102698528),(105,8855301948774090735648),(106,1121520016770400409),(111,9335174024062179860594),(112,517967839459205205),(116,1035946124077326450),(118,594279228830492691171216851059),(121,1396146674501828630),(125,7932937721842857205875),(128,846820508149536170096974290966),(129,1008911879446323233),(130,3800425643785434095641),(131,106115355795602),(132,76473745650166569039773810),(133,65894057930196371574030368),(134,2821376423085825163021761632374078979558563895),(135,15101288605),(136,614087780800692631159679533176),(137,594281949503914164043688362099),(138,12987070831176561827872),(139,842266599142613106),(140,53332488683552),(142,544971292731113504),(144,106394622792065170369339424),(145,306084846928036256627459973148713239285882166704406562),(149,1139513520599122034),(150,13356005718149585920045),(151,1630361895557636173),(152,986394433816969373),(158,8634062628076712550547),(162,13355924648405873598509),(163,1008911879848075288),(164,208915598712892),(165,6937198172229634782358807857717270),(166,579421832443596266813348511814),(167,1080987066340745249),(168,76473708689101886483497117),(170,136902150922385),(172,856730678146176996341057290266),(173,626472923849592661209603539058),(174,1013422628717961364),(175,623976789872637226950875914266),(176,842273197621600371),(177,136904298946705),(184,7140032177227444083076540836536352),(185,1121513417552896114),(186,9150512885652033036366),(187,1121520016971915464),(188,8855450586256848289936),(192,1441187618913452064),(193,11806479192865420607517),(195,292766964819165209),(196,7932888173449453944978),(197,94018043199622),(200,70730536237639808068935794),(202,95117554827398),(203,5030631860632250173879535805366304),(205,1794187),(208,1228945),(209,47834259308566),(212,13208413748962376736809),(216,792729753094529159),(217,579421832738861276574572347418),(218,413),(219,12282290311),(221,1585320401323032608),(222,12617998490),(224,123709823811729),(226,1286283),(233,472926894779105337),(234,136902151200949),(235,30790016974870),(236,6936868843000473018281953585455155),(240,1187983),(241,11806461178467179749408),(242,128103306305670),(245,66528238829624),(246,1080992561147732067),(249,1080981022584717456),(250,420),(251,517964540790104090),(253,16980123835),(256,12765664863547799822362),(257,1053944578930204810),(258,416),(259,83016886444082),(260,424),(264,9298262501173675622556),(266,1139547609688113266),(272,1540279456911376406),(274,481935743771099215),(275,1080963976328306711),(276,120410953375858),(280,1751918947952836614),(286,11806461178465904492561),(287,30225064172449968842620944),(289,6457139642003507781767),(290,4243215057748501389391),(292,9335174029561080242357),(294,100617462112370),(296,299613227610234533879222730786),(298,1835104),(300,1558295504352788506),(304,121510733439126),(306,517972787932479526),(307,53332488618016),(309,103367622153040725921095702),(311,12953550993),(313,134155586650226),(315,12618117929805699014681),(316,579421832443650278667359617050),(317,102816350888050),(318,1135012671697158205),(319,950359589014364275),(320,963876433331077254),(321,6899902032168378056819),(323,8265006138415385100321),(325,8486186900221437157409),(328,134154512908402),(337,842271545871089778),(338,8855139800491848597592),(339,1117024664017354841),(340,544988887400505424),(341,463919145969901590),(342,108205650081569638412247110),(345,75264487744113822135902359),(346,15052993577442018517068),(348,3948067152569081397327),(349,66194370657973198062354454),(358,35738154893344),(360,11806208973589042167833),(365,1010265462141132823407404638240),(367,623989789810154230129752211601),(368,4612231007314721300560),(369,74960485185570012391538712),(378,8043645190834743615543),(379,481935193277063238),(386,544988887064903712),(387,8154442781860782784658),(388,139104933027954),(389,940939013525403961419945697309),(391,1080987069696835665),(392,9298212941231439978587),(393,1135030266030686301),(407,227),(408,14228750536),(410,119311240405195),(411,13355924648407215857675),(415,517963990832963606),(418,12953460909),(419,76473745587108476802629746),(424,14429659281),(425,1761467),(426,9335065914029274144883),(427,76473745587108477003858034),(429,120410684416114),(431,102815814008966),(432,1121520016770629777),(433,247603725516224686323537100806),(436,207),(437,846779544618713202),(438,1080949676838232081),(439,9298086840439994327101),(443,846825948315481241548315213846),(447,1139547610627449013),(448,100615851221056),(450,1116993322700849286),(455,11437499272096421175318),(457,139103322177693),(460,12953460881),(461,103908211359776),(462,1917155),(463,1171591),(465,136904298930380),(466,1017933924591100018),(469,123709756645515),(470,123709756735695),(473,8634112159971199967296),(476,241),(477,579425458704555253046377447483),(480,846823530906807084782120001591),(490,1135044009322422387),(495,7505070978810781986962331767668786),(502,12953542813),(503,136904298856652),(504,136905641074802),(508,12550643854),(509,11806208974139200765984),(512,579422134970316159343226077299),(514,103367400792108542871592982),(515,12322888955985366491143),(516,123709286916241),(519,103372345069028722682322966),(521,8117553800061971415155),(522,569518312461471699435135221875),(527,5050914270538354700687120524247155),(529,66498742439654141279289496),(537,1121502422503882887),(555,292766414593589277),(556,136904298856605),(557,1080969476168712253),(559,16107708470),(561,98967590625448),(564,111829881547431942942285874),(565,1008911879848984609),(570,9335133493865563725938),(581,124259109585010),(583,123709890977992),(584,8486488680436113793171),(587,8043744285425212391538),(590,12349530259),(591,6863013045421294633075),(592,1116995522328051832),(606,846820507706404471567714803734),(607,32989308665882),(614,827014676889565655717609332750),(616,12987052816778924843040),(619,8265127738903054368801),(628,1121520564580032626),(637,12987052816778052313120),(646,517946946456313882),(653,136904298438801),(659,124258908258418),(660,75263971167721363864731762),(662,846820508149126327687409426454),(666,11806479192865622130720),(668,14698127495),(670,1139547610090455154),(698,14698127375),(712,16711688361),(713,12618090910408166268998),(714,7505070978810781986970028349177906),(716,8043483061248158343201),(723,981886983818297482),(726,5132066194593862289307869608345714),(728,103915929821352),(738,15705358563),(739,8338874179505261527154),(751,121510397894811),(762,96217603448967),(765,118209782194321),(766,136902151102633),(767,990912327095312498),(773,102814740168732),(775,1080992019110232232),(776,12282208403),(778,8634112177563386011744),(787,12322888959833724805134),(794,12765664862997775466522),(795,1017931725567844466),(796,1059731987518848873676346228762),(801,623997044287575774020696080499),(810,871585958027008451779867836448),(814,8265006138415116664865),(815,7018293144695921571928420030791706),(816,128657558978707),(818,106114617548957),(820,12765583798203610259485),(827,136904298914000),(829,231),(832,1558330689396105298),(833,1117015867252736089),(835,76473745587107379573063794),(836,1139547610090717298),(838,13651694059682874056754),(839,1103481976277581939),(846,9335174029561348718773),(854,7342801794834034060705374474338346),(859,4612167953620597448730),(869,1117024661869609017),(870,12282175630),(871,9335151511563211866284),(898,14429839495),(908,14315123789751604543522),(909,15089887040847405711394),(912,3481959),(913,136355885326525),(914,3547451),(919,10335953035),(925,1080990368231252039),(933,16107659447),(937,92918531571846),(939,7896134288640320413774),(941,3547447),(947,1035908187906162790),(952,3547457),(958,131951194357894),(967,3514703),(971,1135030815786868892),(974,3449175),(976,3514711),(979,3383643),(982,136902151110809),(983,3514715),(989,12282183833),(993,1053922586415644778),(996,3449191),(1004,3416427),(1005,3481963),(1012,3449203),(1026,8486466157489234174016),(1038,75264635363083714307678358),(1044,1080947483116838945),(1056,684627416971264024),(1095,927821796849270862),(1096,986406528176316550),(1098,981864992377716826),(1100,1008886590141939808),(1162,72538648572195291275821096),(1184,12550791307),(1202,1035926881885814886),(1226,8634062630277010899082),(1231,15100256345),(1253,118209782169742),(1254,11437526296992653131814),(1269,13892968602),(1272,788223404620783751),(1285,1134987379708313724),(1286,864771402066083904),(1288,837755852756664378),(1296,1121502422637977753),(1302,1116998273120706712),(1317,16980074653),(1321,7084391982655930638369),(1327,828762946549137542),(1329,12550611091),(1335,120409073827982),(1339,102814740168794),(1340,96217603424395),(1343,109412029908202684592807978),(1351,3416411),(1360,67707889381477186628796509),(1368,824241204979908742),(1380,15100256337),(1381,9298010295746184970396),(1421,8486470663288824971398),(1440,12953493680),(1450,869297544030929050),(1451,15101296841),(1486,14698127502),(1491,10537345171),(1503,102816485294234),(1529,235),(1539,981904030141407378),(1541,15101263965),(1557,106114483200145),(1564,106115422896285),(1566,963870386151424146),(1571,1228939),(1587,12765628834750780792858),(1588,981886983818403975),(1592,103366643761299),(1615,98416425255046),(1619,12282085511),(1622,8043645193034236928064),(1639,136904298659993),(1640,14698004619),(1645,120410684416142),(1649,963870386017198219),(1663,120409074057386),(1667,11745304711),(1668,14698094739),(1669,1490998),(1675,74959009283906837427200087),(1680,99517547561103),(1683,105562915332160),(1684,10268844167),(1685,968374537145409671),(1693,995415378779332754),(1701,833262149740863630),(1702,53199082445646305766228104),(1703,1008891537675518010),(1705,8633913997743332073614),(1707,55919534564749182701256838),(1710,968374534997622918),(1719,11745280145),(1720,11745337483),(1759,810742502202212376),(1766,47153494062834282639663137),(1767,702645114417979425),(1784,10537279627),(1787,1753174),(1793,136902151151773),(1796,64684246752438998931751055),(1799,47153715432770366409023521),(1816,76169411027718040785748122),(1817,62266321312731439733334087),(1820,75264635291046463315312792),(1829,113643491624268673533354039),(1847,106115422855313),(1848,1080969473886527521),(1850,131953476337832),(1856,54408008319310178454085665),(1862,136902151053457),(1867,69521167673662056447795350),(1878,14698029195),(1880,12282110087),(1886,53198934853679317580349574),(1892,614090803336724210853124178064),(1901,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x37dc039c3c11311 0xda402587a100c6 0x1b408940638066 0xc2c6b8887a80ef) (w 0x23cc4a6898b0efa 0x39e4c080878082 0x1c9402587af1a0e 0xd40da880300ae)) (q (w 0x1c1407340eb80c6 0x15c392804b0f5e 0xd403181b51006 0x3ac1b4807280c7) (w 0x12c3d080631bee 0x1ce0178bf300c7 0x20628d80810b4d 0x142433b841f0b65))) (q (q (w 0xbcc10886dc81cf 0x42d940eb8a3a 0x14640bb40f18a12 0x1b403840f7875a) (w 0x144c19a841280e3 0xfba07fc5b30b6a 0x3fc247856b07aa 0x3fe0b180f701ce)) (q (w 0x177c0b28e0902cd 0x9cc10886d10b66 0x196c33081070b8e 0x3fc2e2806d00fe) (w 0x58c02180f700e2 0xb7c671407197e6 0xd403680811ade 0x3a343cb860f01d6)))) (q (q (q (w 0x532040c0710a36 0x380c22c86650896 0x39c08940eb8bfa 0x1c41b4808100da) (w 0x38cc07540e797e6 0x3ae70185fd0cca 0x3de0b38c690501 0x260407b8089010d)) (q (w 0x3c46fb803501d6 0x1ebc040804301ce 0x200c02b87250096 0xda40388bf3036a) (w 0x19942fe89648087 0xc2c43b80351c06 0x23bc4a4897712fe 0x12c3d780710086))) (q (q (w 0x6d440180570e4a 0xbc039804397e6 0xd2017c3b90052 0x8cc01a4071810a) (w 0x2066a9803480e7 0xd2042cd570069 0xc401a408993e2 0x39e6a580348063)) (q (w 0xd2075cd2b0069 0x348401a40f1903a 0x246048803481ef 0xd207fca790069) (w 0x6c401a410793d6 0x5362fa8034827f 0xd20a9c3550069 0x2b401a405f80be))))) (q (q (q (q (w 0x55e0c48034815b 0xd20b6c9410069 0x90c01a416182c2 0x29e053803482ef) (w 0xd2088c1110069 0x37c01a417b832e 0x436086803481bf 0xd207dc0fb0069)) (q (w 0x246fb4035810e 0x3424694877c810f 0xb8450541859d5a 0xaa41898ba7112a) (w 0x39c07182fa8313 0x784051808502d2 0xbea042c06d0732 0x28c5a08081030a))) (q (q (w 0xee4036839903c2 0x189c2ba8dce830b 0x21c025878f0066 0xa2c00987668067) (w 0x24a40c2830f0066 0xda412a83b90cc2 0xce014819b17e6 0x6166e780131b99)) (q (w 0x434131868d12c9 0xee41bf810900b6 0xda40fa87e90b22 0x84c0158176821b) (w 0x4a40b48acb1c1e 0x78413780a3026a 0x4d60cd81550092 0x4d433080590309)))) (q (q (q (w 0xcc1dc88f3021a 0x95403e80090336 0xce5f9802906d2 0xd2c04084630109) (w 0x16c13781e10146 0x3140378dce80b3 0xaa42a3807700f2 0x244c48059061e)) (q (w 0xcc1b48255010e 0x1665f980290772 0xee402c81130211 0x1b401480330012) (w 0x16c4042405997e6 0x9bc0518b410102 0x253202dc39903c2 0x16c4c5830f05c2))) (q (q (w 0xda401982551312 0x2fcc02c83b9010e 0x30ac219405b8052 0x2e467180fd0282) (w 0x1240f080a302d2 0x1be004806d02aa 0x39d201ac0130069 0xd46e78e03011e)) (q (w 0xee402d859100de 0x6d4401825500fa 0x81454780570e4a 0x1640148bf30066) (w 0x2461e40298cf6 0xd634182a48067 0xa603680291a15 0x11d403481510035)))))) (q (q (q (q (q (w 0x1e3c1b4806100f2 0x1f2402587af0f42 0xa40368bf303ea 0xee401780870012) (w 0x2fcc1dc80628037 0xfa00dc67b0036 0xbe014801b0cf6 0xa4017867b0085)) (q (w 0xee422f83b90036 0xa65d380b28037 0x8e1c9857f0045 0x19e2017c0130ef9) (w 0x12201fc5d10b96 0x5fc00988231422 0x23ac472865d050e 0xf5432140438036))) (q (q (w 0x16628486770b66 0x7140098ba71415 0x5ec0908df680b7 0x13ec0a2891480c3) (w 0x34449481a90d32 0x1edc030812f1312 0x8143ec87c9036a 0x16f433c867d0946)) (q (w 0x98c0fa87e912f2 0x25e2030c98112ba 0x1f643e488a3006e 0x1fa4131803f040a) (w 0x1af44c0803783ea 0x1b7c1b4890b00c2 0x1864798bf30036 0x6c08d8129016d)))) (q (q (q (w 0xb6c1e2840680c7 0x2bc48a823f0462 0xb1c38c871b0946 0x19e419b850d0586) (w 0x14d40a281150cfa 0x34449485bd0652 0x1da445189791316 0x12c3c781b50f6e)) (q (w 0x1fa401f82050fb2 0xda4485804f03ea 0x2fcc030801b04c6 0x2832027c95d11e6) (w 0x33c04b802d1a52 0x135c0b48b9d0236 0x66c33081030802 0x46c01640618012))) (q (q (w 0xb60b48167019e 0x1d40f0830f0999 0x1e3c1ef8595005a 0x240fa87e90096) (w 0x10c1b4806104c6 0x10e5f9801b009e 0x13e0218bf3008d 0x2652030c1ed12f1)) (q (w 0x1c02c80ed0336 0xda403180490082 0xa7c00d88f3009e 0x10c5f981b50ed2) (w 0xe3c0d580a6809f 0xb2c0f189cd066e 0xdc03081450352 0x25e44c080d11252))))) (q (q (q (q (w 0x1da400d86df1216 0x1f2402b875b036a 0x2fcc10287d903ea 0xde1b488f304c6) (w 0xdc0898059000d 0x1da414f801b009e 0xde0218bf3036a 0x2fcc14f80470225)) (q (w 0x10e01b80090086 0x11ec0e681ab06c5 0x19f434d82650bc2 0xeec402812d066e) (w 0x244447d89090766 0x1f2414f8889120e 0x98c01f82050fb2 0x3a01fc1f50fd2))) (q (q (w 0xfc0cd802d073e 0x21c02188f306d2 0x6c5f980370012 0xa7c01b80090226) (w 0xa4235400f97e6 0x3a014c1e10206 0xa3c34e400f8cf6 0x2fcc14f853d00ce)) (q (w 0xde197802d801e 0x2452016c39d0059 0x152441a84fb047a 0x20c4a689290a96) (w 0x3c03f836902f6 0x34c4ae87b70b8a 0x474105829f0d96 0x1da44c481e30646)))) (q (q (q (w 0x242c4798bf3036a 0x12a4128403f8036 0x8472581eb081a 0xfc6fb82a709a2) (w 0x4740f1820b0646 0x242c4ae89890d96 0x23cc14f88a312f2 0x6d43fb87b70ed2)) (q (w 0x33c13540218036 0xa41b4816911f6 0x6c4838901121e 0x714017403f810e) (w 0x53c0208e71005f 0x1e8401f804392ba 0x19ec010801b0096 0xbe020802e8043))) (q (q (w 0x1a01bc0370041 0x6c14f81b50ed2 0xfe00d890a800f 0x25201bc0371315) (w 0x1fc1a8894d061e 0x13b42738122808f 0x37dc1d0803d056a 0xda44948115008e)) (q (w 0x228c4bc898110b6 0x14d40a482c3058e 0x200c01b8329013a 0x17140da87690f6e) (w 0x2fcc479800f053e 0x19ec01f80210d7a 0x6c01f804312ba 0xbc36580d28043))))))) (q (q (q (q (q (q (w 0x34a01bc01b053e 0xdc06389890046 0x8414f803f0036 0x1c011cbf3005a) (w 0xb604e885a800f 0x9f416682c101a9 0x16cc2a3801700b6 0x200c3b4801b0a3a)) (q (w 0xb44c54037836a 0xfc01088f3006e 0xd82003c0070046 0x14dc0e0402382e6) (w 0xcbc24585270126 0x33c05c81d704be 0x8400781a10092 0xdb2016c0070012))) (q (q (w 0xbe4148835005e 0x6c01f86cb005a 0x8a021c007053e 0xb04164885b0a3a) (w 0x84007802f005a 0xee401f8043000e 0x22646f88872800f 0x1ebc31c400f88d6)) (q (w 0x301c69d82148043 0xb61748cce8047 0x127a021c00711bd 0x11e00281b701ea) (w 0x3e4248889102ad 0x16607281a0809f 0x127c05a804f0829 0x13e1b480fb01f2)))) (q (q (q (w 0x33c07280a50555 0x9940d3849f00b7 0x25e439d8bf31302 0x13c6fb83691252) (w 0x18633d80430082 0x28b417e820301cd 0x3ac064824d0026 0xe4001839f17e6)) (q (w 0x18e33d801b01d2 0x2fcc12485c502b5 0x2fcc0c880ea80cf 0x8a474b8b1b0a52) (w 0x11bc340809080d3 0x1b607c8b1b1562 0x3c41738261068d 0x38e41a3406f8612))) (q (q (w 0x1bc07282b10b5a 0x171413980c30046 0x2fcc184824901be 0x1746f880d280df) (w 0x3ac442d877d0072 0x37dc182830f00b2 0xda400d898900c6 0x1c46f804100c2)) (q (w 0x1e9c001806c8073 0x6ec16087b70192 0x19a202cc54d011a 0x272c43d811b0042) (w 0x16418781e10bf6 0x19c1f3898b0652 0x3e40348001129a 0xab2000c9290082))))) (q (q (q (q (w 0x14d408a82e903a6 0x1dc43db80a509ce 0x6d44c5803d0e42 0x1cec02d820900ae) (w 0x25e40008df700de 0x23cc00d890b12d6 0x18400388df1252 0x2fcc4c083690072)) (q (w 0x12f2000c95d0cf6 0x14b2010c91d02ea 0x841d0814b1db6 0x10424f403986ee) (w 0x1eec1c88422807b 0x4a40bc8b570b6a 0x33444a640598ade 0x69c01e80cf080a))) (q (q (w 0x1cec038898104ca 0x37dc3d0877d17e6 0x25e4027804b008e 0x1c46f80411252) (w 0x15b41ab403d86d2 0x13e23a8686808f 0x16e0cd85390709 0x216c09c80e501fd)) (q (w 0x34c16082d70192 0x242c020898900b6 0x16e003801b11be 0x8ec2b285631229) (w 0xcc441a8017077a 0x4e41d580490746 0x73c42d80c905a2 0xb044c587711006)))) (q (q (q (w 0x15c0da8457006e 0x43c43d80d3008e 0x10c1d2890b11e6 0x6c02d832f0182) (w 0x283200bc03d0002 0x18440e28d27194e 0x11e07a801c806f 0x16e30881c5070a)) (q (w 0x2c202ec25f0125 0xb4c12c84bf03d2 0x73c1f3811f0152 0x25344c4898107f6) (w 0x34c4b588f31252 0x6c02d845b10f6 0x1ebc02b8771000e 0xda45f9803f0096))) (q (q (w 0xfe01e80170086 0xf341ec80310ef9 0x32c190815d0662 0x7cc16082e9059a) (w 0xdc0e284590192 0xda400d86110a36 0x18dc18340318002 0x37c23a8357009e)) (q (w 0x260201bcbf30b8a 0xdc479894d00d6 0x2fcc2e2804d0062 0x10c00b803d0002) (w 0x6d440180570e4a 0xfc1b4804b0f5e 0x1d9c15c8df68003 0x1f0c6ae8895111e)))))) (q (q (q (q (q (w 0x71422c844b008e 0x200bc3690c22 0x37c41c240018cf6 0x5bc42d40318c22) (w 0xc403d887b0d9a 0xbc0208eb10efa 0x4685801b1216 0x15452f402f800e)) (q (w 0xba43dd86cd093a 0xe040be800e8063 0x51c04b81430c22 0x322007ceb10062) (w 0x18443dd812505d2 0x6c00780b308d6 0x7da007c0071a16 0x9e42cc833f133e))) (q (q (w 0x5a408d80cf17e6 0x127452f807b0e5e 0x146c0b180870036 0xbc7588031001e) (w 0xda400080071a16 0x14c0058ebc806f 0x1240f080ef0282 0xdc17382dd0342)) (q (w 0xc4007851b02c6 0x1c685802f1d62 0x102404f400b8002 0x1b5c36c81e50a26) (w 0x10243cb8044806f 0x14c01b83f10612 0x127452f807b0e5e 0x3ac4018851b02c6)))) (q (q (q (w 0xfc436883608063 0xacc1588290806f 0x2c01880370342 0x1c68581630012) (w 0x19ec000802f001e 0x342c5f980168013 0x2402c800f000e 0x400780071a16)) (q (w 0x26433d802f06d2 0xbc0078009005a 0x1c0008d0b0036 0xe8476d40018772) (w 0x1e01083770a5a 0x212c427840510ad 0x12c3d081008013 0x3e01186888017))) (q (q (w 0x1b3a00bc2ff0001 0x4c4000401b8d1e 0x19413f89948043 0x8e0008bbf063e) (w 0x2016c3410001 0x4ec000402f8546 0xde09b80008063 0x201ec3150001)) (q (w 0x4cc000403f824e 0x11618c80008087 0x2023c31b0001 0x26c000404d863e) (w 0x15619c800080a7 0x202cc27b0001 0x29dc000405b94c6 0x18e5aa800080c3))))) (q (q (q (q (w 0x2032cc390001 0x45c000406787f2 0x1ae638800080d3 0x2036c4e90001) (w 0x5c6a7406f837a 0x1de5108000802f 0x203cc5ff0001 0x1284000407b9cde)) (q (w 0x1fe305800080fb 0x2040ce310001 0x334000408387da 0x21e09e8000810b) (w 0x2046c74b0001 0x54c000408f8506 0x2560ea80008123 0x202fc05f0001))) (q (q (w 0x292c0004099815a 0x27667f80008137 0x204fca530001 0xd7c00040a38256) (w 0x2a61b58000814f 0x2056c3530001 0x58400040af82da 0x2ce0fd80008163)) (q (w 0x205aca6f0001 0x29fc46840018222 0x11205bc8db11aa 0x11a00dc06b0036) (w 0xee4046404584be 0x2e60398cda80d7 0xda44ca80230802 0x2b45f980b10062)))) (q (q (q (w 0x25e412289288183 0xee44c484ef129a 0x5c2061c0ad1bee 0x11dc0ec40c58772) (w 0x256c48f83a108d2 0x30c46b89591286 0xda40fa879d0fd2 0x2b40608bf31bee)) (q (w 0x1a0c0a680008187 0x601880ad09de 0x4237873b0031 0x4842a380790a82) (w 0xc40568df70772 0x7d40da879d0f6e 0x612a80c306d2 0x1d4c0ca802100a1))) (q (q (w 0x40c07b818b1132 0x59c00cc661073e 0x40cd81070092 0x11a000c03117e6) (w 0x88412f88050736 0x1a0c06380cf040e 0x37dc1cf814d02d6 0x86056804b0f42)) (q (w 0x8405383b90081 0x32b203cc0b306d2 0x17c19084d103c6 0x8403c80a90146) (w 0x2cc00080c31bee 0x342c0da87b70ed2 0x1342010c0ad06d2 0xdc01f807d1542)))))))) (q (q (q (q (q (q (w 0x34a41e0405f8086 0x1e84277810b0772 0x153c63340798096 0x25444c1892d10fa) (w 0x46c01f805f00f2 0x1edc3d78d0b0042 0x2b46fb81b50096 0x9545f983690002)) (q (w 0x17e06e80a68043 0x6d43db80c51bed 0x95405680010042 0x4c04f80168043) (w 0x26c014809702ce 0x6246e740798166 0xbc1dc8065061e 0x9404c839f0052))) (q (q (w 0x37dc083804902ce 0x1e400080c3015a 0x1adc44740658042 0xdc08d807f00c2) (w 0xee401a407d8086 0x1ebc0ac807d0026 0xc4c08d80ad0096 0xda45f98015007e)) (q (w 0x8403c800100ca 0x5c01288988003 0x9dc428805b0026 0x247c02583a10f42) (w 0x44ac896106d2 0x1ac0568df71a16 0x29c05c89948003 0x2fcc01880230162)))) (q (q (q (w 0xc40b3401786d2 0xd6c053809c8043 0x840388995005e 0xda45f98031002e) (w 0xaec0138756802f 0x11bc0678df70346 0xe7c0a68995016a 0xda45f980170006)) (q (w 0xe12a8031015a 0x13200bc4f10141 0x33c64f800900be 0x12c3d080b102ca) (w 0x37dc0018369002e 0x1040494021815a 0xee40568c47005e 0x24c057802e8047))) (q (q (w 0x149a013c0ad01ba 0x9c07e8059017a 0x171405680210046 0x22010c00317e6) (w 0x1241874017802e 0x5c1dc800f0caa 0xe7c0a6816b019e 0x843db87a1000a)) (q (w 0x2fcc2e281b50096 0x2b46fb800106d2 0x2a8410040058006 0xdc01f811b00c2) (w 0x38c00b40218086 0x1e84011c01d019e 0xda402587af0042 0x2b46fb8003000a))))) (q (q (q (q (w 0xc3c69480a4804f 0xc4c01782670232 0x9c1dc800f0126 0x2b40008bf30b8a) (w 0x10c01b803f0006 0x42001c369000a 0x35c06c83c501c2 0x8943c787af01b6)) (q (w 0x12c30a81a305ee 0x2fcc23b824512b6 0x250c44b895511ae 0x164ac891f0742) (w 0x62001c00304a9 0x41c024816717e6 0x3e00180310336 0x164403b834500a1))) (q (q (w 0xa400b87ad012a 0x5940248167019e 0x1e8435e8df7000a 0x461b480ad0096) (w 0x1ebc00880230041 0x1af4002804b0f42 0x161b480ad1bee 0x1540368591092d)) (q (w 0x59c03785c50052 0x3c00280ad17e6 0x3a02008c0010006 0x224009802b02ee) (w 0x1b4049803d005e 0x7840b48bf30b8a 0x3c00280ad030a 0xdc01f80010006)))) (q (q (q (w 0x52000c0110086 0x258c48f8bf30d6e 0xfc00088731286 0x3c1b480110236) (w 0x6035800300f2 0x2372001c6ad1211 0x16442314005816e 0x112007c053012a)) (q (w 0x16c44740118642 0x2641cf84cd000e 0x59c22580cf00ea 0x2b401285b702ca) (w 0x1e843c783691bee 0x3040568bf30096 0x302c0fb40158002 0x37dc00080150236))) (q (q (w 0x5605680c1129a 0x54272873b0b25 0x37dc02587a1129a 0xee405680c106d2) (w 0x19841cf877c802b 0x5e018819b02ce 0x5a00cc2271bed 0x30f200bc36917e6)) (q (w 0xee400b4021815a 0x16c053804c802f 0x1e5c1cf8ec9005e 0x2cc05781670106) (w 0x1df2011c049015a 0x9e02d8013004a 0x2f45ab87230521 0x5940108ec900b2)))))) (q (q (q (q (q (w 0xa602480ad00de 0xb8c487880504ed 0x97c02383210302 0x31c00c88df01e6) (w 0x1e843b8875b004e 0x2b46fb804b00ae 0x5c00a80010046 0xae200cc3b906d2)) (q (w 0x223c3b38c671592 0x400980610f86 0xdc08d80ad1bee 0x7c14040238086) (w 0x68403d83991a9a 0x2cc3cb8ec903c2 0x4143b3401f815a 0x81a015c8411a2e))) (q (q (w 0x237c00e803580ba 0x24a401580ad018e 0x1ebc011801f11be 0x2b46fb80010096) (w 0x2fcc2e28017002a 0x10c01b803f06d2 0xec01140158032 0x8e015888e8033)) (q (w 0x9a00ac3b90029 0xee4014402b8772 0xac0198087000e 0x327c042804b0f42) (w 0x59c0678099073e 0x4083802502ca 0x1e00a80ad1bee 0x1c1b48bf30031)))) (q (q (q (w 0x7c0638034802b 0xe42e2803f0002 0x342c011801d019e 0x10c5f9804b0f42) (w 0x1c0188369006e 0xee40568df7002a 0x84031800c800f 0x3604a8591001e)) (q (w 0xb240c38011040d 0xe7c0b580cf0012 0x79c05380050006 0x12c3d08df7011e) (w 0x2b400b82090fb6 0x1c0068bf306d2 0x216a001c0270082 0x1648582070592))) (q (q (w 0x19a004c0270041 0x164034808100e6 0x1b4027800d0012 0x2b400080270006) (w 0x1c5f985c5002e 0xdbc0c3884a8007 0xe1dc80028013 0xee473a8055017d)) (q (w 0x3600380950b22 0x4c2a381f700c1 0x3e08d851d0b66 0x16cc2a381f71299) (w 0x5a4067800b09ca 0xc1b480310236 0x4600080ad1bee 0x36fc4208239027d))))) (q (q (q (q (w 0xc8401681870156 0x4e02b87710036 0x4c053839f0021 0x197c02180370122) (w 0x46c0d9804b0f5e 0xda40078031001a 0x37dc003800317e6 0xc42008c001015a)) (q (w 0x4e0fb863507ce 0x254c43882f50305 0x12c3d780090026 0x42004c0570ee2) (w 0x6cc00780090772 0x46c0008df70cbe 0x12c3d7800d007e 0x2fcc001803106d2))) (q (q (w 0x72004c0ad000e 0x640068005800a 0xbc12f83b906d2 0x2fcc2e280ad0126) (w 0xdc00480430062 0x57c46840118006 0x4446a88dd10ce 0xda400483b9009e)) (q (w 0xc08d8031007e 0x171400380ad0002 0x1334494400397e6 0x2c27285b70896) (w 0x33c025878f1bee 0x2ec05e80750a4e 0xac0b281670066 0xda40018001015a)))) (q (q (w 0x265f985c5002e 0x151c067840f0b65 0x166404581f70342 0x2b46fb800f0366) (w 0xba005c03f0236 0x64049825f000a 0xdc021800d0016 0xc68580010012)) (w 0x171400b804b0f42 0x2b45f98369000e 0x19ec1dc808d0772 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h56 h59 h61 h79 h80 h95 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3868,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1072,(R Z1901 u97 97),(R Z2673 u56 56)⟩,⟨⟨(R u79 Z334 79),(R Z3981 u23 23),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1286,Z2088,Z2947⟩,⟨⟨Z569,Z4070,Z569,Z569⟩,Z1452,Z2250,(R u63 Z3236 63)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4158 u56 56),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1663 1) 34),Z2374,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),(R u98 Z1943 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z403 u80 80),Z4008,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1343,(R u34 Z2122 34),Z2989⟩,⟨⟨Z637,Z4106,Z637,Z637⟩,Z1500,Z2271,Z3335⟩,⟨(R u82 Z912 82),Z1763,Z2448,Z3722⟩⟩,⟨⟨⟨Z187,Z3921,Z187,Z187⟩,Z1210,(R u119 Z1996 119),Z2794⟩,⟨⟨(R u65 Z450 65),(R Z4028 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1394,Z2170,Z3085⟩,⟨⟨Z669,Z4123,Z669,Z669⟩,Z1533,(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨Z967,(R u34 Z1802 34),Z2513,Z3764⟩⟩,⟨⟨⟨Z249,Z3939,Z249,Z249⟩,Z1242,Z2052,(R u119 Z2889 119)⟩,⟨⟨Z542,Z4048,Z542,Z542⟩,Z1426,(R (R Z2221 u111 111) u123 123),Z3188⟩,⟨⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z4139,(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,(R u63 Z1566 63),Z2345,Z3593⟩,⟨(R u82 Z1010 82),Z1852,(R (R Z2615 u55 55) u59 59),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R u34 Z1910 34),Z2690⟩,⟨⟨(R u79 Z343 79),Z3987,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1303 18),Z2094,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z590,Z4074,Z590,Z590⟩,(R Z1470 u61 61),Z2255,(R u63 Z3267 63)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4163 u56 56),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u34 (R Z1729 u2 2) 34),Z2378,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3907,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1161,Z1955,(R u119 Z2739 119)⟩,⟨⟨(R u1 Z417 1),Z4014,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1364 u59 59),(R u34 Z2134 34),Z2994⟩,⟨⟨(R u79 Z648 79),(R Z4110 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1504,Z2281,Z3349⟩,⟨Z926,Z1777,Z2458,Z3735⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3925,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,(R Z2006 u111 111),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z498,(R Z4032 u23 23),Z498,Z498⟩,Z1400,(R Z2191 u59 59),(R Z3094 u59 59)⟩,⟨⟨Z703,Z4127,Z703,Z703⟩,Z1538,Z2330,Z3524⟩,⟨(R u18 Z972 18),(R u34 Z1813 34),(R Z2539 u97 97),Z3787⟩⟩,⟨⟨⟨Z282,Z3945,Z282,Z282⟩,Z1260,Z2056,Z2898⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,Z1430,Z2226,(R Z3199 u61 61)⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z4144,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,Z1628,Z2356,Z3614⟩,⟨Z1032,Z1867,(R u119 Z2621 119),Z3837⟩⟩⟩,⟨⟨⟨⟨Z88,Z3883,Z88,Z88⟩,(R u82 Z1103 82),(R u34 Z1918 34),Z2697⟩,⟨⟨Z369,Z3996,Z369,Z369⟩,(R u82 Z1322 82),Z2103,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z612 u80 80),Z4078,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1479,Z2259,(R u63 Z3274 63)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R u63 Z2385 63),Z3688⟩⟩,⟨⟨⟨Z139,Z3912,Z139,Z139⟩,(R u119 Z1168 119),(R Z1982 u55 55),Z2761⟩,⟨⟨(R u1 Z426 1),(R Z4019 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1370,(R u98 Z2152 98),Z3003⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,Z1514,(R Z2300 u61 61),Z3439⟩,⟨Z949,Z1789,(R (R Z2482 u111 111) u128 128),Z3741⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3931,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1223,Z2016,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z515,Z4038,Z515,Z515⟩,Z1406,Z2198,Z3113⟩,⟨⟨Z716,Z4131,Z716,Z716⟩,Z1542,Z2335,Z3561⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),(R u34 (R u18 Z2561 18) 34),Z3795⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3951,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,Z2065,Z2912⟩,⟨⟨(R u79 Z551 79),Z4060,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1438,Z2230,Z3221⟩,⟨⟨Z790,Z4149,Z790,Z790⟩,Z1632,Z2361,Z3619⟩,⟨Z1051,Z1880,(R u119 Z2633 119),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3895,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),(R u98 Z1936 98),Z2710⟩,⟨⟨Z385,Z4000,Z385,Z385⟩,(R u82 Z1329 82),(R Z2114 u97 97),Z2969⟩,⟨⟨(R Z617 u80 80),(R Z4095 u56 56),(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1495 u95 95) u125 125),Z2266,Z3327⟩,⟨(R u82 Z906 82),Z1746,(R u63 Z2396 63),Z3716⟩⟩,⟨⟨⟨Z174,Z3916,Z174,Z174⟩,Z1182,(R u119 Z1987 119),Z2781⟩,⟨⟨(R u65 Z443 65),(R Z4024 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2160 98),Z3016⟩,⟨⟨(R u79 Z659 79),Z4119,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1528,Z2311,Z3489⟩,⟨Z961,(R Z1795 u97 97),(R (R Z2487 u80 80) u128 128),Z3759⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,Z2042,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,Z1421,(R (R Z2217 u111 111) u123 123),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z721 u80 80),Z4135,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1551,Z2339,Z3578⟩,⟨(R u82 Z1000 82),(R u98 Z1838 98),(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩,⟨⟨⟨Z307,Z3956,Z307,Z307⟩,Z1277,Z2077,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u79 Z557 79),Z4064,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1442,Z2239,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z794,(R Z4154 u56 56),Z794,Z794⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2368,Z3635⟩,⟨Z1063,Z1892,Z2647,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1074,(R Z1903 u97 97),Z2678⟩,⟨⟨(R u79 Z335 79),(R Z3982 u23 23),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1288,Z2089,Z2948⟩,⟨⟨Z572,Z4071,Z572,Z572⟩,Z1453,Z2252,(R u63 Z3246 63)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4160,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R u1 Z1666 1) 34),Z2375,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1156,(R u98 Z1944 98),(R u119 Z2727 119)⟩,⟨⟨(R Z404 u80 80),(R Z4009 u56 56),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1349,(R u34 Z2125 34),Z2990⟩,⟨⟨(R u79 Z645 79),Z4107,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1501,Z2273,Z3337⟩,⟨(R u82 Z914 82),Z1764,Z2450,Z3724⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3922 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1211,Z1997,Z2799⟩,⟨⟨(R u65 Z452 65),(R Z4029 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1395,Z2171,Z3091⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,Z1534,(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨Z969,(R u34 Z1803 34),Z2525,Z3765⟩⟩,⟨⟨⟨Z261,Z3942,Z261,Z261⟩,Z1248,Z2053,(R u119 Z2891 119)⟩,⟨⟨(R u79 Z543 79),Z4049,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1427,(R (R Z2222 u111 111) u123 123),Z3191⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z4140,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,Z1606,Z2348,Z3595⟩,⟨(R u82 Z1011 82),Z1854,(R (R Z2616 u55 55) u59 59),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1087 18),(R u34 Z1911 34),Z2691⟩,⟨⟨(R u79 Z344 79),Z3988,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1306 18),Z2096,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z594,(R Z4075 u56 56),Z594,Z594⟩,(R Z1471 u61 61),Z2256,(R u63 Z3268 63)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R Z4164 u56 56),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1735 98),Z2379,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1162 119),Z1958,Z2745⟩,⟨⟨(R u1 Z421 1),Z4016,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1366 u59 59),(R u98 Z2145 98),Z2995⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,Z1509,Z2283,Z3392⟩,⟨Z937,Z1779,Z2459,Z3737⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3928,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1216,Z2011,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R Z509 u66 66),(R Z4033 u23 23),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1401,(R Z2193 u59 59),(R Z3096 u59 59)⟩,⟨⟨Z704,Z4128,Z704,Z704⟩,Z1539,Z2331,Z3546⟩,⟨(R u18 Z973 18),Z1824,(R u34 (R u18 Z2551 18) 34),Z3789⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,Z1262,Z2057,Z2901⟩,⟨⟨Z547,Z4056,Z547,Z547⟩,Z1432,Z2227,(R Z3200 u61 61)⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z4145 u56 56),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,Z1629,Z2357,Z3615⟩,⟨Z1043,Z1868,Z2623,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1107 82),(R u34 Z1922 34),Z2699⟩,⟨⟨Z377,Z3997,Z377,Z377⟩,(R u82 Z1323 82),Z2106,Z2965⟩,⟨⟨(R Z613 u80 80),Z4079,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1481,Z2261,Z3317⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),(R u63 Z2388 63),Z3697⟩⟩,⟨⟨⟨Z146,Z3913,Z146,Z146⟩,(R u119 Z1171 119),(R Z1983 u55 55),Z2762⟩,⟨⟨(R u65 Z434 65),(R Z4020 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1375,(R u98 Z2154 98),Z3004⟩,⟨⟨(R u79 Z656 79),Z4115,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1515,(R Z2302 u61 61),Z3451⟩,⟨Z951,Z1790,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3932,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1224,Z2018,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z516,Z4039,Z516,Z516⟩,Z1407,Z2200,Z3117⟩,⟨⟨(R Z718 u80 80),Z4132,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1545,Z2336,Z3572⟩,⟨(R u18 Z985 18),(R u98 Z1829 98),(R u98 (R u82 Z2577 82) 98),Z3799⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3952,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1271,Z2067,Z2920⟩,⟨⟨Z554,(R Z4061 u56 56),Z554,Z554⟩,Z1439,Z2232,Z3222⟩,⟨⟨Z791,Z4150,Z791,Z791⟩,Z1643,Z2363,Z3620⟩,⟨Z1052,Z1881,Z2636,Z3849⟩⟩⟩,⟨⟨⟨⟨Z113,Z3896,Z113,Z113⟩,(R u82 Z1115 82),(R u98 Z1937 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z386,Z4004,Z386,Z386⟩,(R u82 Z1331 82),(R Z2115 u97 97),Z2972⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,(R (R Z1496 u95 95) u125 125),Z2267,Z3328⟩,⟨(R u82 Z907 82),Z1751,(R u63 Z2399 63),Z3718⟩⟩,⟨⟨⟨Z184,Z3917,Z184,Z184⟩,Z1196,(R u119 Z1990 119),Z2787⟩,⟨⟨(R u65 Z446 65),(R Z4025 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2161 98),Z3017⟩,⟨⟨(R u79 Z660 79),(R Z4120 u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1529,Z2320,Z3491⟩,⟨Z963,(R Z1796 u97 97),Z2488,Z3760⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3936 u56 56),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1228,Z2045,(R u119 Z2855 119)⟩,⟨⟨Z532,Z4044,Z532,Z532⟩,Z1423,(R Z2218 u111 111),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z722,Z4136,Z722,Z722⟩,Z1552,Z2341,Z3579⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),Z2594,Z3806⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z3957 u56 56),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1280,Z2080,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z558,Z4067,Z558,Z558⟩,Z1444,Z2240,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z795,Z4155,Z795,Z795⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2369,Z3637⟩,⟨Z1064,Z1893,Z2655,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R Z1904 u97 97),Z2681⟩,⟨⟨(R u79 Z340 79),Z3984,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1299 18),Z2091,Z2958⟩,⟨⟨Z584,Z4072,Z584,Z584⟩,Z1464,Z2253,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4161,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R u1 Z1668 1) 34),Z2376,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3903,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,(R u98 Z1948 98),(R u119 Z2729 119)⟩,⟨⟨(R Z405 u80 80),(R Z4010 u56 56),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1355,(R u34 Z2131 34),Z2991⟩,⟨⟨(R u79 Z646 79),Z4108,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1502,Z2275,Z3339⟩,⟨(R u82 (R Z916 u66 66) 82),Z1765,Z2453,Z3725⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3923,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1212,(R u119 Z2000 119),Z2802⟩,⟨⟨Z460,(R (R Z4030 u23 23) u56 56),Z460,Z460⟩,Z1397,Z2177,(R Z3092 u59 59)⟩,⟨⟨Z694,Z4125,Z694,Z694⟩,Z1535,(R (R Z2328 u111 111) u125 125),Z3503⟩,⟨Z970,(R u34 Z1810 34),(R Z2537 u97 97),Z3773⟩⟩,⟨⟨⟨Z277,(R Z3943 u23 23),Z277,Z277⟩,Z1251,Z2054,(R u119 Z2892 119)⟩,⟨⟨(R u79 Z544 79),Z4050,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1428,Z2223,Z3194⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z4142,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,Z1617,Z2349,Z3596⟩,⟨(R u82 Z1012 82),Z1855,(R (R Z2619 u55 55) u59 59),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),(R u34 Z1916 34),Z2693⟩,⟨⟨(R u79 Z346 79),Z3993,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1316 82),Z2097,(R Z2962 u123 123)⟩,⟨⟨Z599,Z4076,Z599,Z599⟩,(R Z1473 u61 61),Z2257,(R u63 Z3270 63)⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4167,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1736 98),Z2380,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1165 119),Z1959,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z423 1),(R Z4017 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1367 u59 59),(R u98 Z2148 98),Z2997⟩,⟨⟨Z652,Z4112,Z652,Z652⟩,Z1510,(R Z2297 u61 61),Z3432⟩,⟨(R Z938 u23 23),Z1780,Z2460,Z3738⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3929,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1217,Z2013,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R Z510 u66 66),Z4034,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1402,(R Z2195 u59 59),Z3111⟩,⟨⟨Z706,(R Z4129 u56 56),Z706,Z706⟩,Z1540,Z2332,Z3553⟩,⟨(R u18 Z974 18),(R u98 Z1826 98),(R u34 (R u18 Z2557 18) 34),Z3791⟩⟩,⟨⟨⟨Z288,Z3949,Z288,Z288⟩,Z1264,Z2060,Z2904⟩,⟨⟨Z548,Z4058,Z548,Z548⟩,Z1433,Z2228,(R Z3201 u61 61)⟩,⟨⟨Z788,(R Z4146 u56 56),Z788,Z788⟩,Z1630,Z2358,Z3616⟩,⟨(R Z1044 u23 23),Z1872,(R u119 Z2626 119),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),(R u34 Z1924 34),Z2700⟩,⟨⟨Z378,Z3998,Z378,Z378⟩,(R u82 Z1325 82),Z2109,Z2966⟩,⟨⟨(R Z614 u80 80),Z4083,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1490,Z2262,Z3318⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),(R u63 Z2390 63),Z3703⟩⟩,⟨⟨⟨Z159,(R Z3914 u56 56),Z159,Z159⟩,(R u119 Z1174 119),(R Z1984 u55 55),Z2763⟩,⟨⟨(R u65 Z437 65),(R Z4022 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1381,(R u98 Z2157 98),Z3013⟩,⟨⟨(R u79 Z657 79),Z4117,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1516,Z2307,Z3458⟩,⟨Z952,Z1792,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1225,Z2020,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z521,Z4040,Z521,Z521⟩,Z1412,Z2205,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z719 u80 80),Z4133,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1546,Z2337,Z3574⟩,⟨(R u82 Z997 82),(R u98 Z1836 98),(R u98 (R u82 Z2583 82) 98),Z3800⟩⟩,⟨⟨⟨Z300,Z3954,Z300,Z300⟩,Z1273,Z2070,Z2922⟩,⟨⟨(R u79 Z555 79),Z4062,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1440,Z2233,Z3223⟩,⟨⟨Z792,Z4152,Z792,Z792⟩,(R (R Z1653 u80 80) u95 95),Z2365,Z3632⟩,⟨Z1057,Z1886,(R u119 Z2639 119),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3899,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1119 82),(R u98 Z1938 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z400 u80 80),Z4005,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u82 Z1332 82),Z2117,Z2977⟩,⟨⟨Z625,Z4104,Z625,Z625⟩,(R (R Z1497 u95 95) u125 125),Z2268,Z3331⟩,⟨(R u82 Z909 82),Z1752,Z2435,Z3719⟩⟩,⟨⟨⟨Z185,Z3918,Z185,Z185⟩,Z1199,Z1991,Z2788⟩,⟨⟨(R u65 Z447 65),(R Z4026 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1392 u95 95) u123 123),(R u98 Z2163 98),Z3071⟩,⟨⟨Z663,Z4121,Z663,Z663⟩,Z1530,(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z964,Z1799,Z2499,Z3762⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1231,Z2046,(R u119 Z2886 119)⟩,⟨⟨(R u79 Z539 79),Z4045,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1424,(R (R Z2219 u111 111) u123 123),(R Z3123 u128 128)⟩,⟨⟨(R Z723 u80 80),(R Z4137 u56 56),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u63 Z1557 63),Z2342,Z3589⟩,⟨(R u82 Z1008 82),(R u98 Z1840 98),Z2597,Z3813⟩⟩,⟨⟨⟨(R u79 Z331 79),Z3959,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1282,Z2083,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z562,Z4068,Z562,Z562⟩,Z1446,Z2242,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z796,Z4156,Z796,Z796⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2370,Z3639⟩,⟨Z1069,Z1898,Z2656,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),Z1905,Z2682⟩,⟨⟨(R u79 Z341 79),Z3986,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1302 18),Z2093,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z588,Z4073,Z588,Z588⟩,(R Z1469 u61 61),Z2254,(R u63 Z3265 63)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4162 u56 56),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),Z2377,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u119 Z1159 119),(R u98 Z1949 98),(R u119 Z2730 119)⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,(R Z1363 u59 59),(R u34 Z2132 34),Z2992⟩,⟨⟨(R u79 Z647 79),Z4109,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1503,Z2276,Z3341⟩,⟨Z917,Z1770,Z2456,Z3733⟩⟩,⟨⟨⟨Z194,Z3924,Z194,Z194⟩,Z1213,(R u119 Z2003 119),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z472,(R Z4031 u23 23),Z472,Z472⟩,Z1399,Z2183,(R Z3093 u59 59)⟩,⟨⟨Z695,Z4126,Z695,Z695⟩,Z1536,Z2329,Z3521⟩,⟨(R u18 Z971 18),(R u34 Z1811 34),(R Z2538 u97 97),Z3786⟩⟩,⟨⟨⟨Z281,Z3944,Z281,Z281⟩,Z1259,Z2055,Z2897⟩,⟨⟨(R u79 Z545 79),Z4053,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1429,Z2224,(R Z3198 u61 61)⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z4143,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,Z1618,Z2354,Z3613⟩,⟨Z1023,Z1866,(R (R Z2620 u55 55) u59 59),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3882,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1089 18),(R u34 Z1917 34),Z2696⟩,⟨⟨Z349,Z3994,Z349,Z349⟩,(R u82 Z1319 82),Z2102,(R Z2963 u125 125)⟩,⟨⟨Z607,Z4077,Z607,Z607⟩,Z1478,Z2258,(R u63 Z3271 63)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2381,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3911,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1167,(R Z1979 u55 55),Z2753⟩,⟨⟨(R u1 Z424 1),(R Z4018 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1369,(R u98 Z2151 98),Z2998⟩,⟨⟨Z653,Z4113,Z653,Z653⟩,Z1513,(R Z2299 u61 61),Z3437⟩,⟨Z948,Z1781,Z2472,Z3739⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3930,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1222,Z2015,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,Z1404,(R Z2196 u59 59),Z3112⟩,⟨⟨Z707,Z4130,Z707,Z707⟩,Z1541,Z2333,Z3559⟩,⟨(R u18 Z981 18),(R u98 Z1827 98),(R u34 (R u18 Z2560 18) 34),Z3794⟩⟩,⟨⟨⟨Z289,Z3950,Z289,Z289⟩,Z1265,Z2064,(R Z2911 u128 128)⟩,⟨⟨(R u79 Z550 79),Z4059,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1437,Z2229,Z3220⟩,⟨⟨Z789,Z4148,Z789,Z789⟩,Z1631,Z2359,Z3618⟩,⟨(R Z1046 u23 23),Z1877,(R u119 Z2632 119),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),(R u98 Z1932 98),Z2706⟩,⟨⟨Z383,Z3999,Z383,Z383⟩,(R u82 Z1328 82),(R Z2112 u97 97),Z2968⟩,⟨⟨(R Z616 u80 80),Z4093,(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1494 u95 95),Z2265,Z3325⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2394 63),Z3706⟩⟩,⟨⟨⟨Z172,Z3915,Z172,Z172⟩,(R Z1176 u95 95),Z1985,(R Z2779 u56 56)⟩,⟨⟨(R u65 Z440 65),(R Z4023 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1388 u95 95),(R u98 Z2158 98),Z3015⟩,⟨⟨(R u79 Z658 79),Z4118,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1527,Z2309,Z3488⟩,⟨Z960,(R Z1794 u97 97),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1226,Z2039,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1413,Z2211,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z720 u80 80),Z4134,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1547,Z2338,Z3575⟩,⟨(R u82 Z998 82),(R u98 Z1837 98),(R u98 (R u82 Z2586 82) 98),Z3801⟩⟩,⟨⟨⟨Z304,Z3955,Z304,Z304⟩,Z1274,Z2076,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z556 79),Z4063,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1441,Z2235,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z793,Z4153,Z793,Z793⟩,(R (R Z1654 u95 95) u128 128),Z2367,Z3633⟩,⟨Z1058,Z1887,(R Z2644 u123 123),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3900 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),(R u98 Z1942 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z401 u80 80),Z4006,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1341,(R u34 Z2119 34),Z2978⟩,⟨⟨Z628,Z4105,Z628,Z628⟩,(R (R Z1499 u95 95) u125 125),Z2270,Z3333⟩,⟨(R u82 Z910 82),Z1754,Z2446,Z3721⟩⟩,⟨⟨⟨Z186,Z3920,Z186,Z186⟩,(R (R Z1205 u23 23) u56 56),(R u119 Z1994 119),Z2793⟩,⟨⟨(R u65 Z449 65),(R Z4027 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1393 u95 95) u123 123),Z2166,Z3082⟩,⟨⟨Z664,Z4122,Z664,Z664⟩,Z1532,(R Z2324 u111 111),Z3495⟩,⟨Z966,(R u34 Z1801 34),Z2512,Z3763⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2051,(R u119 Z2888 119)⟩,⟨⟨Z541,(R Z4046 u56 56),Z541,Z541⟩,Z1425,(R Z2220 u123 123),Z3177⟩,⟨⟨(R u79 Z761 79),Z4138,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u63 Z1560 63),Z2343,Z3591⟩,⟨(R u82 Z1009 82),(R u98 Z1841 98),Z2610,Z3817⟩⟩,⟨⟨⟨Z332,Z3960,Z332,Z332⟩,Z1285,Z2086,Z2946⟩,⟨⟨Z565,Z4069,Z565,Z565⟩,Z1447,Z2249,(R u63 Z3235 63)⟩,⟨⟨Z797,Z4157,Z797,Z797⟩,(R (R Z1658 u80 80) u128 128),Z2371,Z3641⟩,⟨Z1071,(R Z1900 u97 97),(R Z2670 u56 56),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
