import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2450130 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 126457663258823) (lf 3506539) (lf 17314168838)) (node (lf 7969822190145161576584) (lf 16443416787) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879653543) (lf 1892455) (lf 11879653543) (lf 11879653543)) (node (lf 101167352037526) (lf 3162371) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 17043571204103) (lf 50033081278475) (lf 3416479) (lf 17043571204103)) (node (lf 1286173) (lf 1777753) (lf 1286173) (lf 1286173)) (node (lf 128655344107691) (lf 1925227) (lf 128655344107691) (lf 128655344107691)) (node (lf 33539064487979) (lf 3178789) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 1269911) (lf 14832771277) (lf 113260301500446) (lf 1269911)) (node (lf 88521357582479) (lf 12765570287955624935450) (lf 88521357582479) (lf 88521357582479)) (node (lf 1450157) (lf 892973) (lf 1450157) (lf 1450157)) (node (lf 4094009373) (lf 3522875) (lf 4094009373) (lf 4094009373))) (node (node (lf 12282175639) (lf 5436448785) (lf 133056342933606) (lf 12282175639)) (node (lf 10805813401) (lf 121510263619740) (lf 10805813401) (lf 10805813401)) (node (lf 12416622771) (lf 2007157) (lf 12416622771) (lf 12416622771)) (node (lf 1515681) (lf 3359067) (lf 1515681) (lf 1515681)))) (node (node (node (lf 13745036271623) (lf 99135754527527676485877768) (lf 3408241) (lf 13745036271623)) (node (lf 50029725442059) (lf 14832803989) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416589993) (lf 1612345298024710182) (lf 12416589993) (lf 12416589993)) (node (lf 3825655861) (lf 3293443) (lf 3825655861) (lf 3825655861))) (node (node (lf 43432789794823) (lf 129207314800843) (lf 3408255) (lf 43432789794823)) (node (lf 8117414157133615939724) (lf 5973385241) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 1630362445917274154) (lf 15906218155) (lf 15906218155)) (node (lf 11584834534455804051482) (lf 3211559) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 1728667) (lf 12322848423588720623686) (lf 133051511095326) (lf 1728667)) (node (lf 87421510402190) (lf 120960977617050) (lf 87421510402190) (lf 87421510402190)) (node (lf 11879686289) (lf 202317387923504) (lf 11879686289) (lf 11879686289)) (node (lf 12685058205) (lf 3293509) (lf 12685058205) (lf 12685058205))) (node (node (lf 118209782161559) (lf 63227757764691) (lf 118209782161559) (lf 118209782161559)) (node (lf 1417385) (lf 6376054863) (lf 1417385) (lf 1417385)) (node (lf 16443220149) (lf 16443408564) (lf 16443220149) (lf 16443220149)) (node (lf 1679561) (lf 3318163) (lf 1679561) (lf 1679561)))) (node (node (node (lf 2885804043) (lf 13490512009) (lf 3252619) (lf 2885804043)) (node (lf 50031738740763) (lf 12617996333166656897046) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637749897) (lf 127558852591782) (lf 15637749897) (lf 15637749897)) (node (lf 3825639449) (lf 3482023) (lf 3825639449) (lf 3825639449))) (node (node (lf 113260302041231) (lf 128657491869899) (lf 3539327) (lf 113260302041231)) (node (lf 18144022454287) (lf 119311374647496) (lf 18144022454287) (lf 18144022454287)) (node (lf 11879669903) (lf 129758144512170) (lf 11879669903) (lf 11879669903)) (node (lf 103366643826842) (lf 3359031) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1237015) (lf 113813078204559) (lf 1523770) (lf 1237015)) (node (lf 18144022437905) (lf 6241869909) (lf 18144022437905) (lf 18144022437905)) (node (lf 63225878470707) (lf 64329148424243) (lf 63225878470707) (lf 63225878470707)) (node (lf 4228341791) (lf 3359055) (lf 4228341791) (lf 4228341791))) (node (node (lf 118209782210711) (lf 133605361361107) (lf 118209782210711) (lf 118209782210711)) (node (lf 56628540153895) (lf 63229100089443) (lf 56628540153895) (lf 56628540153895)) (node (lf 11437260579666835947558) (lf 206715971371064) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1630279) (lf 3359079) (lf 1630279) (lf 1630279)))) (node (node (node (lf 95118293082253) (lf 15638012041) (lf 3187075) (lf 95118293082253)) (node (lf 12550660251) (lf 118761685926086) (lf 12550660251) (lf 12550660251)) (node (lf 1342130966025822218) (lf 7047274537) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 12416639129) (lf 3473689) (lf 12416639129) (lf 12416639129))) (node (node (lf 1237141) (lf 6241787981) (lf 113260167282716) (lf 1237141)) (node (lf 86441664369572614550798350) (lf 51133398278171) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11812520078) (lf 893035) (lf 11812520078) (lf 11812520078)) (node (lf 4094124085) (lf 3522871) (lf 4094124085) (lf 4094124085))) (node (node (lf 30238650327047) (lf 113813011087502) (lf 1785946) (lf 30238650327047)) (node (lf 10805829789) (lf 121510733389981) (lf 10805829789) (lf 10805829789)) (node (lf 12550856883) (lf 134156727894226) (lf 12550856883) (lf 12550856883)) (node (lf 1548465) (lf 3342675) (lf 1548465) (lf 1548465))) (node (node (lf 119309428007049) (lf 16309248211) (lf 119309428007049) (lf 119309428007049)) (node (lf 15503532199) (lf 133606435250403) (lf 15503532199) (lf 15503532199)) (node (lf 101717107957927) (lf 208914994659388) (lf 101717107957927) (lf 101717107957927)) (node (lf 127007486189767) (lf 3359083) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 1543626759) (lf 126458200129735) (lf 3539307) (lf 1543626759)) (node (lf 1269787) (lf 14832836821) (lf 1269787) (lf 1269787)) (node (lf 12416524455) (lf 1612345848116297798) (lf 12416524455) (lf 12416524455)) (node (lf 100617260679318) (lf 3187075) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 43431850270727) (lf 12175328519691929477130) (lf 3473789) (lf 43431850270727)) (node (lf 33537051025429) (lf 5973401685) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009387) (lf 59930564976683) (lf 4094009387) (lf 4094009387)) (node (lf 33539064422427) (lf 3260709) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 1466519) (lf 15906611405) (lf 1294366) (lf 1466519)) (node (lf 87971601793174) (lf 12765570287405265141786) (lf 87971601793174) (lf 87971601793174)) (node (lf 11879686289) (lf 15906472108) (lf 11879686289) (lf 11879686289)) (node (lf 12685107381) (lf 3350935) (lf 12685107381) (lf 12685107381))) (node (node (lf 14429659287) (lf 114912656949392) (lf 14429659287) (lf 14429659287)) (node (lf 10805813393) (lf 6376087639) (lf 10805813393) (lf 10805813393)) (node (lf 12685058227) (lf 958579) (lf 12685058227) (lf 12685058227)) (node (lf 1450145) (lf 3391835) (lf 1450145) (lf 1450145)))) (node (node (node (lf 92919001391241) (lf 14027399367) (lf 3482023) (lf 92919001391241)) (node (lf 50031738724379) (lf 48934106587207) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637815465) (lf 127008828350631) (lf 15637815465) (lf 15637815465)) (node (lf 31339772715033) (lf 3326211) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 10671497359) (lf 119860593524939) (lf 3441023) (lf 10671497359)) (node (lf 8117414157133615890572) (lf 5973286937) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 1630361895557480490) (lf 15906250925) (lf 15906250925)) (node (lf 11584834534455803985946) (lf 3309863) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 1728691) (lf 12322848423588720623630) (lf 102266795671606) (lf 1728691)) (node (lf 1318945) (lf 120960977551514) (lf 1318945) (lf 1318945)) (node (lf 11879653521) (lf 202317119488048) (lf 11879653521) (lf 11879653521)) (node (lf 12684992669) (lf 3342661) (lf 12684992669) (lf 12684992669))) (node (node (lf 12282224791) (lf 63228026216531) (lf 12282224791) (lf 12282224791)) (node (lf 1482921) (lf 6376054815) (lf 1482921) (lf 1482921)) (node (lf 9002857885867424759956) (lf 7047159865) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745097) (lf 3514795) (lf 1745097) (lf 1745097)))) (node (node (node (lf 5033287691) (lf 14564335817) (lf 3375481) (lf 5033287691)) (node (lf 10671595675) (lf 12617996333166656798742) (lf 10671595675) (lf 10671595675)) (node (lf 1400875) (lf 127008761233574) (lf 1400875) (lf 1400875)) (node (lf 3825541145) (lf 3514795) (lf 3825541145) (lf 3825541145))) (node (node (lf 44532435656719) (lf 5436448843) (lf 1179664) (lf 44532435656719)) (node (lf 18144022421519) (lf 119311240331416) (lf 18144022421519) (lf 18144022421519)) (node (lf 11476983951) (lf 129758144315562) (lf 11476983951) (lf 11476983951)) (node (lf 103366643761306) (lf 3408183) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 30238650343447) (lf 114363102478534) (lf 119860592590926) (lf 30238650343447)) (node (lf 18143888220177) (lf 6241869901) (lf 18143888220177) (lf 18143888220177)) (node (lf 12282405043) (lf 1666395641519816754) (lf 12282405043) (lf 12282405043)) (node (lf 4228309023) (lf 3440975) (lf 4228309023) (lf 4228309023))) (node (node (lf 1253401) (lf 133605361377491) (lf 1253401) (lf 1253401)) (node (lf 56628540137479) (lf 194620672491619) (lf 56628540137479) (lf 56628540137479)) (node (lf 11437260579666835947542) (lf 206715166064696) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 56630687899719) (lf 3424615) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 112711552966797) (lf 1663051) (lf 3219847) (lf 112711552966797)) (node (lf 14698143899) (lf 118761685926038) (lf 14698143899) (lf 14698143899)) (node (lf 12550774955) (lf 860233) (lf 12550774955) (lf 12550774955)) (node (lf 12416622745) (lf 3490079) (lf 12416622745) (lf 12416622745))) (node (node (lf 1269909) (lf 14027432139) (lf 1277980) (lf 1269909)) (node (lf 86441664369572614550765582) (lf 51133398212635) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11409866894) (lf 7315742765) (lf 11409866894) (lf 11409866894)) (node (lf 4094124077) (lf 3359035) (lf 4094124077) (lf 4094124077))) (node (node (lf 47830836371463) (lf 1712209) (lf 1884262) (lf 47830836371463)) (node (lf 10805829785) (lf 121510666338508) (lf 10805829785) (lf 10805829785)) (node (lf 16308953267) (lf 134156727894194) (lf 16308953267) (lf 16308953267)) (node (lf 1548449) (lf 3424599) (lf 1548449) (lf 1548449))) (node (node (lf 6789122479188201341064) (lf 5973385299) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503646887) (lf 15705358563) (lf 15503646887) (lf 15503646887)) (node (lf 101717107859607) (lf 208914457788476) (lf 101717107859607) (lf 101717107859607)) (node (lf 127008023060679) (lf 3391851) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 2617368583) (lf 5973352521) (lf 3285391) (lf 2617368583)) (node (lf 32437673631771) (lf 16443449557) (lf 32437673631771) (lf 32437673631771)) (node (lf 11342766217) (lf 1612345848116297766) (lf 11342766217) (lf 11342766217)) (node (lf 1515577) (lf 3195139) (lf 1515577) (lf 1515577))) (node (node (lf 43432789811215) (lf 120410416455883) (lf 3359103) (lf 43432789811215)) (node (lf 6936696433977169445004) (lf 5973401673) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 1630362445917470794) (lf 4094042157) (lf 4094042157)) (node (lf 32439015923739) (lf 3309861) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 1728663) (lf 14832738445) (lf 126454441230366) (lf 1728663)) (node (lf 87971601793166) (lf 120960977617098) (lf 87971601793166) (lf 87971601793166)) (node (lf 1450153) (lf 202317388120144) (lf 1450153) (lf 1450153)) (node (lf 12685107373) (lf 3547567) (lf 12685107373) (lf 12685107373))) (node (node (lf 100615985504407) (lf 1728595) (lf 100615985504407) (lf 100615985504407)) (node (lf 10805780625) (lf 6376087631) (lf 10805780625) (lf 10805780625)) (node (lf 16443154611) (lf 958549) (lf 16443154611) (lf 16443154611)) (node (lf 103366442483872) (lf 3473755) (lf 103366442483872) (lf 103366442483872)))) (node (node (node (lf 109962438246537) (lf 14564270279) (lf 3391859) (lf 109962438246537)) (node (lf 32437673615371) (lf 48934106587159) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416524425) (lf 127558852821190) (lf 12416524425) (lf 12416524425)) (node (lf 3825655849) (lf 3350935) (lf 3825655849) (lf 3825655849))) (node (node (lf 13892722831) (lf 128656686547147) (lf 3473791) (lf 13892722831)) (node (lf 1302559) (lf 119311441764505) (lf 1302559) (lf 1302559)) (node (lf 15906349229) (lf 129207851638955) (lf 15906349229) (lf 15906349229)) (node (lf 11584834533905444192282) (lf 3244331) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 10537345173) (lf 12322848423588720590862) (lf 1490998) (lf 10537345173)) (node (lf 18144022470681) (lf 120410617757850) (lf 18144022470681) (lf 18144022470681)) (node (lf 1466419) (lf 1990771) (lf 1466419) (lf 1466419)) (node (lf 851282596235411612) (lf 3490121) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 14429708439) (lf 1522279352254496851) (lf 14429708439) (lf 14429708439)) (node (lf 12081004712) (lf 6375989279) (lf 12081004712) (lf 12081004712)) (node (lf 31339772796951) (lf 206715971502168) (lf 31339772796951) (lf 31339772796951)) (node (lf 1745101) (lf 3309923) (lf 1745101) (lf 1745101)))) (node (node (node (lf 5033385995) (lf 15638143177) (lf 3424633) (lf 5033385995)) (node (lf 12550643867) (lf 12617996332616565440534) (lf 12550643867) (lf 12550643867)) (node (lf 58827831877675) (lf 1908841) (lf 58827831877675) (lf 58827831877675)) (node (lf 12416639157) (lf 3547567) (lf 12416639157) (lf 12416639157))) (node (node (lf 114910844690577) (lf 6241755211) (lf 113259898847256) (lf 114910844690577)) (node (lf 86440483642843358226989070) (lf 1794139) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 11812552870) (lf 129207784521898) (lf 11812552870) (lf 11812552870)) (node (lf 102816283967642) (lf 3424567) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 30238247673863) (lf 114363102478478) (lf 1687630) (lf 30238247673863)) (node (lf 1297054836503805968) (lf 6241869853) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 133603213615283) (lf 1666395641519685682) (lf 133603213615283) (lf 133603213615283)) (node (lf 1548473) (lf 3457359) (lf 1548473) (lf 1548473))) (node (node (lf 31337759301641) (lf 14698602707) (lf 31337759301641) (lf 31337759301641)) (node (lf 1324114368224616454) (lf 194621209362531) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 11437260579666835849238) (lf 208914994790492) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 56630687948871) (lf 3457383) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1171471) (lf 50033081294923) (lf 3375485) (lf 1171471)) (node (lf 120409073901723) (lf 118761685827734) (lf 120409073901723) (lf 120409073901723)) (node (lf 15772000427) (lf 860201) (lf 15772000427) (lf 15772000427)) (node (lf 12416524441) (lf 3522847) (lf 12416524441) (lf 12416524441))) (node (node (lf 1466517) (lf 14832738507) (lf 100066161770526) (lf 1466517)) (node (lf 86441664369572064459407374) (lf 12765570287955625001034) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1450033) (lf 7315742765) (lf 1450033) (lf 1450033)) (node (lf 4094124061) (lf 3391803) (lf 4094124061) (lf 4094124061))) (node (node (lf 47832447049751) (lf 5436465229) (lf 1917034) (lf 47832447049751)) (node (lf 10805829777) (lf 121510666338460) (lf 10805829777) (lf 10805829777)) (node (lf 16308986035) (lf 134156727763122) (lf 16308986035) (lf 16308986035)) (node (lf 12416589985) (lf 3473751) (lf 12416589985) (lf 12416589985))) (node (node (lf 7969714099905612644488) (lf 14564368595) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 126456052383911) (lf 16242229475) (lf 126456052383911) (lf 126456052383911)) (node (lf 101167352135846) (lf 778303) (lf 101167352135846) (lf 101167352135846)) (node (lf 127008023109831) (lf 3441003) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 4764852231) (lf 7047094345) (lf 3375473) (lf 4764852231)) (node (lf 50029859676187) (lf 16443482325) (lf 50029859676187) (lf 50029859676187)) (node (lf 15637749927) (lf 1612345848116068390) (lf 15637749927) (lf 15637749927)) (node (lf 31339772813337) (lf 3227907) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 43432789794827) (lf 129207314784459) (lf 3383707) (lf 43432789794827)) (node (lf 8117414157133615939732) (lf 5973401625) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11879686315) (lf 1630362445917470762) (lf 11879686315) (lf 11879686315)) (node (lf 11584834534455804051498) (lf 3326245) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 1466523) (lf 1695823) (lf 128653464518686) (lf 1466523)) (node (lf 87971601760398) (lf 990912328639266970) (lf 87971601760398) (lf 87971601760398)) (node (lf 1450129) (lf 202317388120112) (lf 1450129) (lf 1450129)) (node (lf 12685107357) (lf 3178821) (lf 12685107357) (lf 12685107357))) (node (node (lf 118208171548823) (lf 50033618231379) (lf 118208171548823) (lf 118208171548823)) (node (lf 160532187676712) (lf 6376087583) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443187381) (lf 958517) (lf 16443187381) (lf 16443187381)) (node (lf 178126521466952) (lf 3490139) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 1812062219) (lf 15638012103) (lf 3424627) (lf 1812062219)) (node (lf 50029859659787) (lf 12617996333166656897094) (lf 50029859659787) (lf 50029859659787)) (node (lf 15637881001) (lf 127558852821158) (lf 15637881001) (lf 15637881001)) (node (lf 3825655833) (lf 3449251) (lf 3825655833) (lf 3825655833))) (node (node (lf 13892837519) (lf 128657491853515) (lf 3506559) (lf 13892837519)) (node (lf 18144022454295) (lf 119311441666201) (lf 18144022454295) (lf 18144022454295)) (node (lf 11879669927) (lf 129758144512202) (lf 11879669927) (lf 11879669927)) (node (lf 103366643826858) (lf 3309867) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 99516339658901) (lf 12322848423038629232654) (lf 113262180548666) (lf 99516339658901)) (node (lf 18144022470673) (lf 1810525) (lf 18144022470673) (lf 18144022470673)) (node (lf 32439284441139) (lf 64329148555347) (lf 32439284441139) (lf 32439284441139)) (node (lf 4228341815) (lf 3244363) (lf 4228341815) (lf 4228341815))) (node (node (lf 14429905047) (lf 133605092925651) (lf 14429905047) (lf 14429905047)) (node (lf 1368103) (lf 1859683) (lf 1368103) (lf 1368103)) (node (lf 30239992635415) (lf 206715971502136) (lf 30239992635415) (lf 30239992635415)) (node (lf 14228750536) (lf 3342691) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 5033517067) (lf 14564270217) (lf 3449251) (lf 5033517067)) (node (lf 14698127515) (lf 119311441748167) (lf 14698127515) (lf 14698127515)) (node (lf 1342104577746755594) (lf 860263) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 12416639145) (lf 3383707) (lf 12416639145) (lf 12416639145))) (node (node (lf 7674638256168252833928) (lf 7315497035) (lf 1245208) (lf 7674638256168252833928)) (node (lf 86441664369572614550798358) (lf 51133398278219) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11812552846) (lf 1941613) (lf 11812552846) (lf 11812552846)) (node (lf 1548349) (lf 3473719) (lf 1548349) (lf 1548349))) (node (node (lf 47832447000599) (lf 114363102445710) (lf 1753174) (lf 47832447000599)) (node (lf 88521357631641) (lf 121510733455517) (lf 88521357631641) (lf 88521357631641)) (node (lf 16308936883) (lf 1666395090623021106) (lf 16308936883) (lf 16308936883)) (node (lf 12685025441) (lf 3490127) (lf 12685025441) (lf 12685025441))) (node (node (lf 84626873552489231146975240) (lf 16309215443) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12282306727) (lf 194621209395299) (lf 12282306727) (lf 12282306727)) (node (lf 11437260579116744491030) (lf 208914994790460) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211393167559) (lf 3506535) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 43431850270731) (lf 58829979639883) (lf 3391869) (lf 43431850270731)) (node (lf 14698373275) (lf 118211594469526) (lf 14698373275) (lf 14698373275)) (node (lf 15772115115) (lf 15638003880) (lf 15772115115) (lf 15772115115)) (node (lf 1531963) (lf 3277089) (lf 1531963) (lf 1531963))) (node (node (lf 1728661) (lf 15906480331) (lf 102265185058846) (lf 1728661)) (node (lf 88521357615247) (lf 12765570287955625000986) (lf 88521357615247) (lf 88521357615247)) (node (lf 3288670225) (lf 893005) (lf 3288670225) (lf 3288670225)) (node (lf 4094074909) (lf 3506491) (lf 4094074909) (lf 4094074909))) (node (node (lf 10671562903) (lf 5436465169) (lf 1982578) (lf 10671562903)) (node (lf 88521223381137) (lf 121510666272924) (lf 88521223381137) (lf 88521223381137)) (node (lf 4094107701) (lf 133605831098546) (lf 4094107701) (lf 4094107701)) (node (lf 1515697) (lf 3490135) (lf 1515697) (lf 1515697))) (node (node (lf 7969822190145161576596) (lf 14832804051) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825606697) (lf 16242262243) (lf 3825606697) (lf 3825606697)) (node (lf 101167352135830) (lf 25636356158) (lf 101167352135830) (lf 101167352135830)) (node (lf 117661570236615) (lf 3457387) (lf 117661570236615) (lf 117661570236615))))))
set_option maxRecDepth 65536 in
private def p2450130 : Prog := (q (q (q (q (q (q (q (q (q (w 0x952109c21303dd 0xfc2231c2590416 0xc5c22d43f1884e 0x105620b841488cb) (w 0xc32233c09108a1 0xabc0f7446985f2 0x11b618b836c88d7 0xe4c237c42f06fd)) (q (w 0x2ec239c39b08e3 0xe5c212837e88eb 0x104a23cc41308ef 0xfc4209447b884e) (w 0xc5c236830308fb 0xeee21383ba88ff 0x39c1e483e90749 0x11e41b843a583ce))) (q (q (w 0x120e1c883f48903 0x11e423644858612 0xec623d83b0890f 0xdba23dc2290589) (w 0x41c18f447988f2 0x122e11d82128913 0x109c203448d84ae 0x5fa212c425091f)) (q (w 0xd7a248c06102b6 0x118c1014493808e 0xe541ce449584b2 0x125e08f813a873b) (w 0x126622b82e308b1 0x96224dc0910171 0xb9c221448d891a 0x59c1b4449d88b2)))) (q (q (q (w 0xd9c0dc8376893f 0x12860f080c686cf 0x312245c27d0915 0xe5c20e44a3805e) (w 0xf5620583d4872f 0xed21ebc3eb07ad 0x73c21f438f871e 0xf8621383e0876b)) (q (w 0x107221fc4210779 0x7f412943e187c2 0x10ae215837e894b 0x115a235c2ad08d5) (w 0xbc22a44a785d2 0x12ae1d881748953 0x107a1edc41707b5 0xe4c1cd44ad8842))) (q (q (w 0xe6e01781368727 0xe36073838d074d 0x26402fc05f0185 0x12be1758442874f) (w 0xeca258c02f0191 0xe5c1e844b3887e 0x12d604d80c2872f 0xd7a1f1c42107c5)) (q (w 0x120c1ee44b785f2 0xc1a1eec293060e 0x12bc22b44b9862e 0x11241788446895f) (w 0x12ee178845c8893 0x21c22c44bd88be 0xfac21744bf8876 0x10ec16a8458885f))))) (q (q (q (q (w 0x7ac0f682628983 0x109e21383f884c7 0x105c20744c38826 0x8ee11d822e881f) (w 0x8b21fcc48f07f1 0x8b616482cd047a 0x104c1b944c5805e 0xd241fc8328898f)) (q (w 0x1154172845887f3 0x106620c83808993 0x132e07380010742 0x12ba206c4210819) (w 0x3bc18444cd8952 0x133625384cc899f 0x210bc2170019 0x10221c0c3830702))) (q (q (w 0xd841bb4383895a 0x13461b183548813 0x5440d384b302ed 0xec41b944d388be) (w 0x49c09043b182ea 0xdf40a881ac824f 0xe561ca83c089ab 0x10721e0c0510191)) (q (w 0x135e0d483bb8776 0xde21c8c391076d 0x10ec0de84d789ae 0x11440a880930982) (w 0x20c24e837d0132 0x136e06d843689b3 0x8a422a44dd831e 0xdca26fc4a70932)))) (q (q (q (w 0x123c1e844e1862e 0x1154176844287a3 0x138e24e8229091f 0x139607781130275) (w 0x1152273c11f026d 0x11406144a7894e 0xffe20583fe89d3 0xfd2080c101026d)) (q (w 0xdf418481710722 0xfd621083fa8723 0xdea1fdc09908a1 0x834100440b8672) (w 0xb32275c29f0536 0xce41a444ed84e6 0xfce20b83f289df 0x7ba20bc1fd04b1))) (q (q (w 0xbc12a44f18506 0x13d6106829a89e7 0x32227bc23d0591 0x122c14e44f98136) (w 0x12ce25981728917 0x96227dc3ff0651 0x54425944fd805e 0xf1a259c37d09aa)) (q (w 0xf1e0f380010832 0xb7a20cc14f0995 0xa6a16ec2dd03da 0xa1c1ac42df84e6) (w 0x9c613882c90997 0xa7a27fc22904a5 0x13dc16644f589ea 0x54e0a9817e89ef)))))) (q (q (q (q (q (w 0x10a2240c3630901 0xdfc15e850187c6 0x87411083c68a07 0x141e19c83248a0b) (w 0x142604881d1016d 0x2da133c267078d 0xa7a285c1d1010a 0x40409d450d83fa)) (q (w 0x11c623883e68203 0x10be1bf842f07bd 0xdfa284c4730a11 0x1084214450f8852) (w 0xdd420fc37f083e 0xf2e1e581e68853 0xdfa288c41d06ed 0xfac1ef442d885a))) (q (q (w 0x6b41ca843087bf 0xf141dc41ad86fe 0xdfc0b984310773 0x144e02b818f078b) (w 0xa6228ac1bd0351 0x5941b442018402 0xbe40b2c35906be 0x146602e80b68a2f)) (q (w 0xc0a212c42506fd 0x1224189451b862e 0x10842874489861a 0x10860d583bd877a) (w 0x79a28ec0910581 0x89c16241e78792 0xf261f583e6844f 0x6a21f3c22b065d)))) (q (q (q (w 0x140415f43bd877a 0x71c0d8450186fe 0x148602180c28a3f 0xc12291c1fd0531) (w 0x9405c452581de 0x14660e985188a4f 0x21c4c3890001 0xe14000438b8716)) (q (w 0x61c38000870b 0x39a1c3c3a101cd 0xf3410440e78746 0xdfe218837e8413) (w 0xe12104c3eb0411 0x104400043858836 0x39e20280e68003 0x79a1c4c3e90711))) (q (q (w 0xf0c1c541e787d2 0xe8617585188717 0x79e15282a303cd 0xe921d1c08b0a29) (w 0x10941a44205840a 0xf0e13f84ca8693 0xa061ad828106bd 0x22c1bd83e10581)) (q (w 0xf621e6c1bd05aa 0x9941ae43e18716 0xfae077831087d3 0x5fa1ddc3bb0355) (w 0xd22202c15b00d6 0xe4c05b43498672 0xd4415f441188de 0xd0a1a8c3790746))))) (q (q (q (q (w 0x130c28341298252 0xe8e1b182f108da 0xd061a0833f0749 0xd4220dc4250689) (w 0xafa1a8c2d50116 0x140a043c08705aa 0x19c14d4425843e 0x20c13282be8863)) (q (w 0x130e17c832e88db 0x8d611c82350491 0x92400980030715 0x54426b4013849a) (w 0xc4c107830e8997 0x135e0b48368841f 0xbe4261823d07cd 0x130e02482ca87cf))) (q (q (w 0x1412281c04702fd 0x7d4147451580b6 0x97419f83448a33 0xb6416b81ee867f) (w 0xcd4121812885b3 0x9041094129865e 0x130c16242138506 0x6bc02381b2865f)) (q (w 0x10bc13585188987 0x90c11f82c4885f 0x90612081ee8a33 0xcba1a8c1bd06a1) (w 0x9f423d45298252 0x14b600c80a48a57 0x14aa294c2290a51 0xd8c1bc452b8506)))) (q (q (q (w 0x122610a84888a5f 0xc6618c80f10609 0x13c2298c05d0175 0x7412a423d847a) (w 0x9dc037829a89e3 0x14d613b829a8a67 0x7b60f481ed0561 0x148a158c15d0369)) (q (w 0x7f414e8537808a 0x124020850c8a73 0x1226244830c8a77 0x6c229ec26b051d) (w 0x1ac061453f82ba 0x10061eb84008a83 0x4e22a1c11f0369 0x44c09b4545828e))) (q (q (w 0xc6c18e83408a8f 0x152e046838a8a93 0x15360d981630369 0x153e142827d06b1) (w 0x153a2a8c11f0365 0x3f409d455385f2 0x49c09d41018202 0xbc12b41278272)) (q (w 0x5560aa81ae8aab 0xcd4198823f0455 0x72c0e480ec8457 0xdcc23e83068aaf) (w 0x2a401d80aa88fb 0x2a607c81348077 0x15660e281c301d9 0x97412482370689))))))) (q (q (q (q (q (q (w 0xfc420383f707ae 0xbbc1b0847e846f 0x132a124c35f06ba 0x6f4124845f06c6) (w 0x11ac112832f059e 0x116c023808306fa 0x123c14f81f10a76 0x9d4020829b0542)) (q (w 0x114404b843b095e 0x2d2124c49d013e 0x6a41df839309e2 0xeea05ac48f06fa) (w 0xd8419983790226 0xd7c1ae825d85f6 0x6f405a815108be 0x146419782cf0426))) (q (q (w 0x11c041837d044a 0x9d4020853b0536 0x10ec22184af091e 0x127404f8451012e) (w 0x5442728390816b 0x94422f84bd0966 0xa14197835d031e 0x2d40f782830a56)) (q (w 0x92421b8053019a 0x20c221843b08a2 0xa6c04b8047013e 0x7dc0f8853b08b6) (w 0x127413a8041053e 0x2d622684af091e 0x12ba124c041058d 0x92424e42c780de)))) (q (q (q (w 0xcce12982498426 0x10740c183f1099d 0x13fc10982988723 0x3bc1d843bb88f6) (w 0xec61868313062a 0xec417f804306b9 0xab41428437031e 0xa8402883bb06fa)) (q (w 0x7f429182c7089a 0x123c257850d093a 0xdc407784aa855b 0x7bc10a8311031e) (w 0x13b41ae822506c2 0x1134150805106fa 0x10dc021853b058e 0x7f429182ad00c6))) (q (q (w 0x123c257850d093a 0x89412484a48623 0xbfc186821503de 0x148c1dd82ad0622) (w 0x123c25781fd0a1a 0xccc14f4249893a 0xab624784af0532 0x117412483a308b5)) (q (w 0xab410d82a10776 0x12bc14c849d091e 0xab620984e08533 0xd7a14cc29908bd) (w 0xa7c17d82990086 0x127424784af0776 0x6f412e42998492 0x11c228835f06ba))))) (q (q (q (q (w 0xb3c16c843b013e 0x13dc28c82c50106 0x7dc124837d044a 0x1274257848f0532) (w 0xc46020829a84bb 0x1274271852b09da 0xa640fb825d03de 0xa6a199c4af091e)) (q (w 0xe8e2a782810086 0x9740f7833305f6 0x123c14c81f70492 0xa0c164425d895e) (w 0x10c023829b0667 0x4e40ec81b08763 0x114404284d48777 0xfcc18480ef0776))) (q (q (w 0xcac20183fd072a 0x86c12881010226 0x10416382cd089a 0xa0c16b829b0876) (w 0x1174221845f03e2 0x92422d825d097a 0x127424782990762 0xfc41564251895e)) (q (w 0x60c0c280ef0612 0xa6c156c2a102fe 0x9441648041016a 0x12f40f8849d0762) (w 0xa64124845b04ba 0xc441664251895e 0x127412884e30a56 0x11ea128c48f095e)))) (q (q (q (w 0x102a163c2250252 0x2d422881bd0722 0x10ec020809f008e 0xb3416282cf05b2) (w 0xb1c25e845d03e2 0x7dc12881ef044a 0x127417e84af0532 0x92422d825d091e)) (q (w 0x2d6257849d04ea 0x92627b833303dd 0x94614f829b041a 0x132403682750136) (w 0x97605a802f099a 0x129c14cc06d09f1 0xb1605a825d0992 0xb1e05a83fb0191))) (q (q (w 0xb5e05a83fb0189 0xb1c24c806d0169 0x10c0d842c784ba 0xc4606481db0613) (w 0x114416b82c7013a 0x902163c25d016a 0x82c16682cb04fe 0x95c01a82628417)) (q (w 0xd740de84d2806b 0xb2416c82870876 0x7ac01a81370226 0x114021805106fa) (w 0x1ac2268041018a 0x1b426f812701de 0x97416282c7033e 0x3a40904035816a)))))) (q (q (q (q (q (w 0x906093810101fa 0x2d416480d905c1 0x1040628045006a 0x2d412e82c5044a) (w 0x6f4204816a806b 0x7740a0843b01da 0x44c09b80d903ae 0xffc25683390652)) (q (w 0x5440bb83b70766 0xc2c0f7827108be 0x90407c803503f2 0x89422e812701de) (w 0x1441be821b09be 0x113401c804300da 0x67c02080c500d6 0x97405a82c5058e))) (q (q (w 0x13e40208045059a 0x124a01ac25d016a 0x2d406482fb04ee 0xe612e80350932) (w 0xa7c14d81f10559 0x117c17880470092 0x14ec22d82410072 0x2d406482c7033e)) (q (w 0xb1401a849908ba 0x8ec12b403984ba 0x5fa112c4fd033f 0x14ec023810103ba) (w 0x32401a8499058a 0x97405a8137018e 0x8ee245825683bb 0x90613180dd0169)))) (q (q (q (w 0x90405a80db0565 0xa7c0fb829b018e 0x97405a80c90092 0x7de01a8499058a) (w 0x5fc226836309b1 0xcb41af845f0942 0x11c02481f704aa 0xd401c80c903ba)) (q (w 0xe605a825d058a 0xe20eec33d06ed 0x2d401a849900da 0xe603684b4806b) (w 0xd7a05ac27509d5 0x3ec0c041f784e6 0x95e03680c28483 0x82e12c820b04a9))) (q (q (w 0x5c212ac40d06a9 0x8ec286425d82a2 0x123211dc1fd082e 0xd0a131c27d052e) (w 0x7ec124427d825a 0x3220fdc29f0536 0x10c0be4249808a 0xd72143c18104ff)) (q (w 0x6e40d342ad808a 0xcd20a7c1cf029e 0x93211fc331047e 0x17414842c583ea) (w 0xcc413e81b2858f 0xe241d7427d847e 0x2740da4117822e 0xb861da843c85af))))) (q (q (q (q (w 0x112a195c09b00bd 0x1142199c1d303a2 0xcd622681cf074e 0x130a170c33305c1) (w 0xcd417080ed0236 0x66c0ce81d503c2 0xf4412542e18332 0xdf412f821f09de)) (q (w 0xd6c140849e8667 0xcf604c80c8866b 0x7fa1aac02f018d 0x40c09a41ff841e) (w 0x1c425043918212 0xbc07d84ea874f 0x1240238183074e 0x78406143a780e2))) (q (q (w 0xe9e1d380710763 0xe9c1d9c1cf0899 0xe341f782f4874f 0xed6049825685eb) (w 0x31a1d3c3a708a1 0x95a1dbc02b00da 0x131414c42578132 0xeee08f809d04ea)) (q (w 0x7861d381e104ad 0x6d606180430369 0x99a1d3c09d0365 0x113210ec221043a) (w 0x3b21dfc44303a6 0x4c40a081450a9a 0x102c1cb824a87a3 0x14840d8439784be)))) (q (q (q (w 0x8ae08f822a87e3 0xfe21f4c36107d1 0x3121fcc21f04be 0x13a411643fd8132) (w 0xfc604c83f08807 0x1174219821f072d 0x13041be801d0952 0x71c0db802b08b2)) (q (w 0xbc08f840307e2 0x2640da809907fa 0xb3402581b0836b 0x6d41df4397813e) (w 0x57c11c8204836b 0xdd41a2812501fe 0xe4207fc34706ee 0xd1a092c0e90242))) (q (q (w 0x87c160415f862e 0x8e619c841a840b 0x85610a820d08d1 0xd1617884850859) (w 0x10da1bac2e100fd 0x7841bbc457054e 0xa6c025817e8723 0xa841c8837700e2)) (q (w 0x1c61d981d10886 0x5fc06d803d06e9 0xb84150844d00ca 0x74422181cf00e2) (w 0x42c083813880cb 0x7a4117846280e3 0xb3c16484c0820f 0x73e173851c8217)))))))) (q (q (q (q (q (q (q (w 0x21a117c2eb058d 0xbb4293408785ce 0xb86173849a858f 0x10ba173c2eb0a61) (w 0x26c20142eb85ca 0xb860e882e086eb 0xb9a171c2e30a79 0xb9421242e783a6)) (q (w 0x89601782248723 0xda6140836906b5 0x3b2105c2290415 0x54a1f8c197032a) (w 0xfbc17b440380d6 0x5fc02584ea8813 0x41c101440d83c2 0x106e0f08502882f))) (q (q (w 0xc7a1eec37d07b9 0xbfa107c30f041e 0x83c1f8811d02b6 0xecc0c08183032e) (w 0xce41934425826a 0xdc4213c413084e 0x111c032835d06c2 0x83c08e82ef05fe)) (q (w 0x6140cb819501da 0x10c0be806b008a 0x74409a8113084a 0xfc4143417d8766) (w 0xdc609a82fb023a 0x56c0c1804506bd 0xdc61d9817d06e2 0x111c18b842706e5)))) (q (q (q (w 0x1940e884450892 0x7d422b4373830a 0x60c02383b0884b 0x4741b983b300d6) (w 0xdc409a811302fa 0xecc14383b307e2 0x60e0e8844282fb 0xdc603585030a81)) (q (w 0xc5c23e842508a9 0x7840c280ef00ca 0x5f41b8817b06aa 0x3ec22d81830766) (w 0x11620bdc3b302fa 0x106c04d845705c6 0x1ac1ef845f0962 0xc1c0c283f7080a))) (q (q (w 0x11542aa81f108fa 0x119422d843304be 0x5f407d80ef00ca 0x96c0bd80dd0766) (w 0x3b41f8840283c3 0x80c08382e3823a 0x32420d809b01ee 0x3ec017813700d6)) (q (w 0x892083c3b302fa 0x32404d810705c6 0x3dc017813700d6 0x1032083c3b302fa) (w 0x9a41e5420380d6 0x82422f8013051e 0x1d420283d707be 0xf740c283f7046e))))) (q (q (q (q (w 0x115c0fa847d060e 0x119422d843708aa 0x80c1d9806506fa 0xecc0be80fb01de) (w 0x41c0f0817b01b6 0x1152032c1d10886 0x54a03ac43304be 0x5140a080ed032a)) (q (w 0xd0a032c3b300ca 0x1182083c331047e 0x514076417b862e 0x7fc189417d8282) (w 0x60c035806483a3 0x47c26140658766 0x60e1a7850680d7 0x6d20f0c31706dd))) (q (q (w 0x76c0da41ff83c6 0x102c1c184ee8407 0x41c09583308413 0x896020817e8257) (w 0x14ba11bc06f02fd 0xfa41bc423f883e 0xf2420e8269857e 0x2a2171c46f08ee)) (q (w 0xd0e08f8307828a 0xd042a482a506d9 0x5ce0a88172869f 0xd5623783d7049d) (w 0xdb622a821f08b1 0x9721b8c0510535 0x344219425d80ca 0x946139825081a3)))) (q (q (q (w 0x5d21b9c0650859 0x1941de437d80ba 0x56c156817e8707 0xab602182ac82ff) (w 0x5e60d781790269 0x130a0d7c25f0691 0x47c1988107025a 0xec601a8476825b)) (q (w 0x1c61878071041d 0xe360c681890719 0x90607d827f0481 0x79202fc09300bd) (w 0xffc1934093836e 0xece114832e84ff 0xe021dec1db0985 0x9fc1b943cb811a))) (q (q (w 0x96c27943dd8672 0xc8c160425b8436 0xf8c134432386f6 0x742a34269895a) (w 0xfc600e813887d3 0xb1a1fbc0590701 0x5a40f2440388e6 0x103617c81d0880b)) (q (w 0xa1a1abc2f106ad 0x50c09b40f781ee 0xa1e0a683828287 0x1f220dc1510705) (w 0x5d2144c2830512 0xb1a20fc0ef00a2 0x36c21d8443010a 0x10ea163c0cb01c2)))))) (q (q (q (q (q (w 0x122414e40cf819e 0x122429b442583fa 0x11dc26341fd83fa 0xa7c10682b2884f) (w 0xc5c213420d8536 0x89611281b0885f 0x10a2030c06102a5 0x3840f241538672)) (q (w 0xd8c243443d838e 0x17e06b805e888b 0x6aa06bc0650351 0x1940d341a980ca) (w 0x6ae17482c4834f 0x10820d6c0650359 0x19416342c580ca 0xba60328350858f))) (q (q (w 0x100a1a8c2e506a9 0x74c1be42ed85da 0x5ce032817286ab 0x1172102c2e50409) (w 0x9841d242e58672 0x6aa130c31d0636 0x1194213431b84be 0x3ec107437d86ee)) (q (w 0x117c222845a874b 0x109c240817a8807 0x10cc067844282f7 0x336066843a819f) (w 0x117c1b1846508f1 0xaa41a080fe8843 0x6460c981910556 0x35a0c9c1fd0849)))) (q (q (q (w 0x3da06bc1bd010a 0x44c0d341fd832e 0x48409a42a9836e 0x7c407784b88557) (w 0x1a40cc829d0302 0x1a40c8843680d3 0x6060f8851a80d3 0x3b20c8c0410611)) (q (w 0x65c0ea81790236 0x8920bcc19503be 0x3dc2ac415982b2 0x8da07bc17902b2) (w 0x184076415982b6 0xce422e8331023a 0xddc15180ff066e 0x117c201842106c6))) (q (q (w 0x101c23281fd05fa 0x11440328477083a 0xddc243406188ae 0x1840bf849106c2) (w 0x3dc228845b00ca 0xd8c150806880c3 0x119422f84030842 0xfcc23b841d080e)) (q (w 0x114422d80650856 0x904030815901ee 0xd74142820c80c3 0x9dc299815b00de) (w 0x6640c2842106fa 0x3dc228806500c2 0x4741ee845c80d3 0xe9409a82ef0226))))) (q (q (q (q (w 0x1144076806901f6 0x1840ca81df032e 0x37c03d406181ee 0x37c0524069809a) (w 0x1fc10b807a80df 0x3de150837081bf 0xd5a07dc12b026d 0x1241af415984d6)) (q (w 0xf0c16d415b808e 0x10e406b844e82f3 0x24415f417f8882 0x3442214195806a) (w 0x68c20540d1886e 0xf2420e8329040a 0xdcc237847707fe 0x65e01a833900ca))) (q (q (w 0xd4032828705c5 0x7a40f582da8333 0xbe412181788347 0x2440cc417987ce) (w 0x65e10f819683bf 0x6660de808b0331 0xb3c22a819708b9 0x3cc25c419788b2)) (q (w 0x68c13b820083d3 0x73a0cbc19702f2 0x77c22141eb88e2 0x20c1f1820483bf) (w 0xacc03380c30a1e 0x115403280d9006a 0x7ac22141fd88ba 0xa0c03282cf03fa)))) (q (q (q (w 0xd422a845d043e 0x65c0d182dd08b2 0x13ac23680c283d7 0x352033c03500ce) (w 0xfdc28480bd004a 0xc640738387073e 0x884132816505de 0x73c0ca81b90376)) (q (w 0x19c22181df0122 0x10ac1f1839307e6 0x116c226850f08de 0x1cc032845908aa) (w 0xacc070803500c2 0x68c0f581790142 0xb3c0cb828305ba 0x71c04a853e80cf))) (q (q (w 0x19e16e806708a2 0x1402039c19d0879 0xd405b4095806a 0x2ee01a80ba816f) (w 0x2e206ac035051d 0xd405e40b9806a 0x39e01a82c0817b 0xa4a0bcc0350579)) (q (w 0xd414a4195806a 0x6e601a8290832f 0x92a0e7c0350585 0xd412641df806a) (w 0x7f601a824e83d7 0x1202100c03508e9 0xd4285420d806a 0x89601a83c4842f))))))) (q (q (q (q (q (q (w 0xdfa11bc0350a25 0xd42154241806a 0x92e01a850e8487 0x10b2126c03508dd) (w 0xd4009424f806a 0x6b601a81ac8027 0xba2141c0350821 0xd41e64285806a)) (q (w 0x8d601a8234850f 0xd1211cc0350471 0xd4243428f806a 0xa4e01a84288523) (w 0xe0a11fc035047d 0xd41714295806a 0x6be01a81ae8567 0xc8a15ec03507b9))) (q (q (w 0xd41a442bf806a 0x9a601a82688583 0x106a161c0350589 0xd40bd42c5806a) (w 0xb6e01a842e82f7 0x109a0a9c03502a5 0xd403042dd806a 0xd601a850880c3)) (q (w 0x102a171c3df0329 0x21405c42e9859e 0xc6613a850c8613 0x2f4191c3930499) (w 0x1f410980368663 0xcde256824a806f 0x8b20cfc19f04b1 0xba212cc09f008a)))) (q (q (q (w 0x47c08042e9836e 0xc6c20083268683 0xd261358196868b 0x9a20ccc2d50331) (w 0x4740a1426985aa 0x95612a824a8287 0x93a166c2290599 0x714261435789f6)) (q (w 0xec428843718236 0x3f409a43738672 0xdfe1eb824c86fb 0x9321abc21f06ad) (w 0xe0e0fa82e385c6 0xe1a149c3630525 0x9320dfc1bf0382 0xb2422c41c187be))) (q (q (w 0x6c403082028593 0x117a101c0430082 0xde42978361055a 0x92c256851f0216) (w 0x11440d881b70406 0x6c602280410086 0x6b2101c36306a5 0x9ec136437982a2)) (q (w 0x110a1cfc195032e 0xebc08c41d383a6 0xebe05482fc874b 0xd221e1c4bb08b5) (w 0xc8c170434983ea 0x7ae12f81ea85c3 0x97e05681d30661 0xbc2518041018d))))) (q (q (q (q (w 0x65602b81948647 0x1142198c06d0961 0x1941fd43c580ca 0xf340d884b0879b) (w 0x6c622a844300ca 0x2b41e6c061077d 0x64406441b18362 0x52c0ce81e48193)) (q (w 0x194184414b81ca 0xf761fc81b08613 0xd2199c3330361 0x47c13e403580ca) (w 0xe861d0845684fb 0x10ea0eec1bb03b9 0xf9e22884590332 0x10da1bfc37f0635))) (q (q (w 0x14c11240cd819a 0xfde2218437031e 0x11042298091089d 0xfde1fb844c87f3) (w 0xd5a08ec11d06f9 0x116422a845d05ca 0x100e03a81de8803 0x352034c06300d1)) (q (w 0xcdc20540d583ea 0xb7615082dc866f 0x56a0efc21f03bd 0x9bc1d1440b85f2) (w 0xe8e1eb81fc84df 0x150a0e0c1c1032d 0x70c0aa441182ba 0x154c10a81ee82ab)))) (q (q (q (w 0x11741e1850683df 0xab61568534842b 0x56c13c827102c9 0xc3c087820e82cb) (w 0x864088831e821f 0xb3c19784c08223 0x26c03681fa8433 0x55417e41fb84e6)) (q (w 0x47c273817d01f6 0xf441d7855881f7 0x2fc11585510562 0x75c261417d823e) (w 0x6d408f817d09ce 0x1840d88247079a 0x5f603282b508a2 0x48c011801f022d))) (q (q (w 0x10cc104833307ba 0x5f4032845d05ca 0x1d415a80d90982 0x6d40d8824701ba) (w 0x7e1e68061078a 0x8e03081ff0789 0xffc0ef83e90651 0x91c06e807507aa)) (q (w 0x6c419c821f0046 0x1841e281b5079a 0x15400480768047 0x22405181bf0702) (w 0xf94211820506f6 0x7c09f80230732 0xce4219843b089a 0x32c0be81b108ba)))))) (q (q (q (q (q (w 0x6d406c84c101ba 0xad41e68061078a 0x7e26e844c8013 0x1841e281b50012) (w 0x136c0da4009879a 0x241e68061078a 0x2dc01083ca8013 0xfaa011c0650176)) (q (w 0xbd202ac17503e2 0x1de1a3815f063a 0x652044c18f02e9 0x107c06340a3854e) (w 0x31e01781d0816f 0x6ca08bc3d9073d 0x86c08982cb05d2 0x4fe19c8507064e))) (q (q (w 0xdca0bec1bd047d 0x454193419586c6 0x6f414a41b38676 0xb1415c8254837f) (w 0x77e1b18151047e 0x117a0fbc1f708bd 0x12c16b41ff86be 0xac422f4209845a)) (q (w 0xa0426b853e847f 0xa060ae815b06b6 0x117a153c0830a3d 0x55c22f427384e6) (w 0xac61ad845e82af 0x117a15cc35908bd 0xbe422f42d786ba 0x5760ae845e85d3)))) (q (q (q (w 0x117a17ac34d05fd 0x9dc22f427984f2 0xbe6276845e84ef 0x117a17ec34d05f9) (w 0x145c22f427184e2 0xc3e234845e85ff 0x117a18fc53f08bd 0xda422f432f866a)) (q (w 0xace159845e8667 0x117a16fc2df08bd 0xd340bd425184a2 0x56e0ad845e82f7) (w 0x117a033c06708bd 0x12dc22f41998332 0x9a6134845e866b 0x117a19dc3e708bd))) (q (q (w 0x7ec22f415582aa 0xd36205845e83f7 0x117a0f7c1ef08bd 0x104422f42ad855a) (w 0x9be137845e86b3 0x117a0b2c16508bd 0xa0422f435b881a 0xd76017823a8503)) (q (w 0x100c1ea8009049d 0xd7e22a845906da 0x44c1ff8183047d 0xd5c127845107f6) (w 0xdb414381530722 0x2422a845d05ca 0xa1419d418388b2 0xf8c21f84510142))))) (q (q (q (q (w 0x1164004824b095a 0x2422c40a18876 0xd0c17e83588013 0x2642a6837101da) (w 0xa1e0968285823e 0x85218fc1db063d 0x93c1ff845d06da 0xa1c1dd8208842b)) (q (w 0xd5c004821486af 0x85618f82870662 0xd5c26081830875 0xc7c17a82150326) (w 0x26412b828701b2 0x6f415f81a88307 0x892045c08b05aa 0xbc413f41a982a2))) (q (q (w 0xa405e41bd849e 0x95e0a381e4842b 0x7dc0ad804304a1 0x81c0f9830282b7) (w 0x7de004840083e7 0xc42063c0c700e1 0x81e01783230132 0x7da0f1c1e307f9)) (q (w 0x139c103833d04b2 0x78e0f181370226 0xd0c07c82f5018d 0xbd2063c1c301da) (w 0x4cc2614259850a 0x78c063825903a2 0x9ac12a40c7840e 0x6f619c81bc83a3)))) (q (q (q (w 0x2220f1c161065d 0x9e4116408980ae 0x7405f825d06be 0x4d41cd813701de) (w 0x1134121838f01ba 0x81e032845d00c2 0x5d41e0809b0141 0x36403280ef0266)) (q (w 0x26e030844d08a2 0x7c418982ef0579 0x26c09c801d03d6 0xf5c06e843308aa) (w 0x194121838f049a 0x115a04dc11308a2 0x5d4028805706ba 0x26c017813901de))) (q (q (w 0x90c1c780db086e 0x11440328061089a 0xbc07e81388137 0xc6c05a84568267) (w 0x4e400e80c106be 0x116c099845501fa 0x37421982070136 0x1174030824d07ae)) (q (w 0x26e074845100ca 0x86c1b682f908ad 0x5d412e840300ae 0x3bc22a801d017e) (w 0x48409a839b026e 0x90c1eb838f0136 0x36c06e8437049a 0x184226845100ca))))))))) (q (q (q (q (q (q (q (q (w 0xdd41b6409b88ba 0x7401580b58806 0x19422e824d07ae 0x49a060c45508a2) (w 0x194121838f016e 0x2de030844d08a2 0x26405b802f0181 0x2dc25180c0816f)) (q (w 0x9341eb80b48183 0x7401580c1036a 0x128c22a806108ba 0x2d605b80c5016e) (w 0x1144045829908b1 0xca205bc02f0306 0x4f408982c104b6 0x5d407781390276))) (q (q (w 0xfd405b845700ae 0xf241c78395083a 0x90c12083b10496 0x18422682e5049a) (w 0x36c21b80d90876 0x91c0d8802f016a 0x92411640b788ba 0x30609b811303ee)) (q (w 0x4bc16083a70011 0x7da062c13d03ae 0x4dc0608113013a 0x37403a845d018a) (w 0x322060c0b7016a 0x75c08981f7013a 0x2d406081390276 0x4f40d740c1816e)))) (q (q (q (w 0x26e228809b00ca 0x374219845d0182 0x30605b8455016a 0x374219809b08b9) (w 0x26e05b8455016a 0xc5422d805503d5 0x8e41bf83d7071e 0x10cc22e824d0486)) (q (w 0xf0c1a2405588aa 0x44c08d80c708b6 0x24116820904f2 0x60c22b805700aa) (w 0x117403a82e50136 0x36c21b8061089a 0x2dc22a80dd0866 0x30405a80bf003a))) (q (q (w 0x24030801e8013 0x17c1188218803f 0x6dc19b832306ea 0x1d202ac01f08ba) (w 0x4f40a382c10646 0x61422e805503ca 0x11340c78437003e 0x1142004c00900c2)) (q (w 0x7c0048065036a 0x83c22d400980c2 0x7e17a836303c2 0x51c00e80d10401) (w 0x116a02ac1350276 0x4f4098815f00e2 0xc9c17782b080cb 0xb9400f80550226))))) (q (q (q (q (w 0xe3c1fa817501de 0x14c121824b082a 0x66c0b38161086e 0x24221844d03a6) (w 0x7e0c2806108ba 0x12c0f083610571 0xbbc087832f08b6 0x61409a8113064e)) (q (w 0xbbc19940718282 0xa7a04dc113064e 0xdf4199830b04ee 0x115c0a680510136) (w 0x3bc1aa817102ea 0x5040c2844300e2 0x90c1c7841505ca 0x7c076824b07ea))) (q (q (w 0x184226800903a6 0x974228407188ba 0x116c107837101de 0x1c417a836303c2) (w 0x3b41218415071e 0x113400481d3003e 0x33200fc18500c2 0x74c100825f054e)) (q (w 0x74c1fb814d07e2 0x1134221843700a6 0x674084800900c2 0x7c092801f0206) (w 0xac42028332803f 0x44c15e82ef00ca 0x5340ba80ef00aa 0x10dc1fb818f00a6)))) (q (q (q (w 0x101c121838f0886 0x18422681d30762 0x4f403b82bc80cb 0x7741b981e50342) (w 0xac4199836102d2 0xec420e8367080e 0xa7418e82dc80e3 0x1640b684570832)) (q (w 0x7412f805100ba 0x1de09a81370616 0xd1c27782610865 0xd9403b813d028e) (w 0x68408a81a506e6 0x141c19380170226 0x110c03882ef05f6 0xd9c12583f5080e))) (q (q (w 0x11340e983b1083a 0x18400f845105ca 0x29a00bc45d0012 0xd840a982cf0082) (w 0x3b4027816b01be 0x5140a3814103b2 0x106030844d03a6 0x3b408980a905f5)) (q (w 0x7240e581a70666 0x10ec02081e5036e 0xe54221801701ae 0x19422681d30482) (w 0x18400f845105ca 0xb2200bc45d0012 0x12c02382cf0122 0x11440db8337052a)))))) (q (q (q (q (q (w 0x55c0764041829a 0x1040f281450282 0x117400f8443002e 0x184226800903a6) (w 0xc9c177820e802f 0x116c0aa8113025e 0x5140a0815f01da 0x27c09f4041827a)) (q (w 0xcdc19984c105de 0x7940db81c3038e 0xb9400b815d0082 0xfd41d8841d080e) (w 0x240e9801f0496 0x5e22e8061089a 0xd5402e836b05c5 0x64c0f880ef08ae))) (q (q (w 0xc5403a830d041e 0x57c1a384ef08b6 0x79409e8145028e 0x5c17a8195036e) (w 0x90c1d8838f080e 0x74c22e801f05ca 0x242218061089a 0x44c0de8280802f)) (q (w 0x74c17d845b077a 0x5c0048061089a 0x10941d0401f88ba 0xa4c22c81f70576) (w 0x86c0c88281072e 0xfd4193832905de 0x44c126824b0726 0x74c0ed83bd05ca)))) (q (q (q (w 0x242218061089a 0x7c22e80170196 0x10cc0128402803f 0x3bc044402588aa) (w 0x10ec0708437024e 0x8041c78085003a 0x115c02e82430506 0x110c030844d03a6)) (q (w 0x5c00f84510196 0xb9419240418012 0xbe40ad821b05de 0xbc40d9404b88ba) (w 0x62c0c380f5070e 0x12c0a8817302ee 0x8c01083850752 0x38407184370866))) (q (q (w 0x20c04684590876 0xa0c01a8201042e 0x11440658061089a 0x90c1c7824d0726) (w 0x8622e824b07ea 0x8e2288151037d 0x8c0ad808b08b1 0xc2400e823b05f6)) (q (w 0x10dc070843b010a 0x1074010805100a6 0xec41c983c9072a 0x184226824d0482) (w 0x74c228845d0196 0x7c2218061089a 0x8e0208009002e 0x10dc07282c70865))))) (q (q (q (q (w 0x934010839300a6 0x11542288061089a 0x74c00f80410046 0x242218061089a) (w 0xf841364017802e 0x7d41c181c104f6 0x804141800f0052 0x8604b80a6803f)) (q (w 0x8e29c82130949 0x106013808f0171 0xbfa025c0e90239 0x196174827704de) (w 0x1841df82870011 0x1c617481648013 0xf1a004c0090789 0x5e40e7800f046a))) (q (q (w 0xa94151850506a2 0x65a03bc00904d6 0x226004828f02de 0x792045c0090495) (w 0x2ea047c1350552 0x2405c40978012 0x2a600480bc8137 0x5da05ac00902e9)) (q (w 0x2410040b78012 0x2ee004820c8173 0x8da05ec0090449 0x241d840bf8012) (w 0x31600482408183 0x932063c0090485 0x2412740c98012 0x396004828281bb)))) (q (q (q (w 0xa42074c00905d5 0x2415940fd8012 0x42600482ec8207 0xb6a087c00902f5) (w 0x2404a41158012 0x46e0048382812b 0xb8208ec00907ed 0x240ef41218012)) (q (w 0x49e0048194824b 0x702097c00902f9 0x240d441318012 0x4ee00482148267) (w 0x7a02ac00900a9 0x24020401f8012 0x2600481d08083 0xcba066c0cd0885))) (q (q (w 0x14b4076413f85d2 0x3220a9c157008e 0xed20aac1f50746 0xedc219415d8196) (w 0x32c0ae843b01a6 0xd840f040d3886e 0x3041508413055a 0x576032845b022a)) (q (w 0x5720afc1c700d5 0x114421b818f0266 0x110c029801702be 0x10dc030844d019a) (w 0x67403440cd81a6 0xa6a034c0cd0016 0x1bc01b804900f2 0x13407680190076))))))) (q (q (q (q (q (q (w 0x3340f2819b00c6 0x1a42ab80690196 0x21c22c4019828e 0xf2414d826504ea) (w 0xde05d80c90542 0x18c01b815d002d 0x3b40a481e5030a 0xde06680cb0296)) (q (w 0xee05d80f702e5 0x110c00c80370875 0x1a60318080806f 0xa8407e834308b5) (w 0xd8c093845d00d2 0x32c00581b7039a 0xdc07680cd033a 0x21416240698032))) (q (q (w 0x1a40e2843b08a2 0x6dc00c8061089a 0x12a034c443006e 0x51c00b81cd00ca) (w 0x1a401b801900c2 0x18c04f825080df 0x1ec01e810280f3 0x116426084bf00c6)) (q (w 0x3340ce800b00f2 0x1bc0e280ed0196 0x110c01b81b70032 0x9cc22c400b80d2) (w 0x22c162826905ae 0x110c21d8451010a 0x58c0db8061089a 0x32c0a381e502d2)))) (q (q (q (w 0x64066800b0336 0x640e182568033 0x334065800b0336 0x3ac03180de8017) (w 0x334065804f0336 0x8200cc00b019e 0xc2010c0cf0196 0x41409c82ab0766)) (q (w 0x32c06f807b028a 0xde03180cc8063 0xdc0ea81c70061 0x33c06680210396) (w 0x24416140218016 0x44c221845108b2 0x1cc0f28135036e 0x37c03d8145020a))) (q (q (w 0x2c06780cd0196 0x11ac14d4031806e 0x2ac07680490036 0xc40ce81d5014e) (w 0x33c06680cb006e 0x6601080190016 0xdc03e82110539 0x33406582d9055e)) (q (w 0x6e00c800b019e 0x68c006819d0061 0x6c00c800b019a 0x11c08782d68043) (w 0x6140118253052e 0x127c11e82130542 0x9140528289055e 0x33c00c807d08d6))))) (q (q (q (q (w 0xdc010807b03aa 0x8e06580cd0016 0x6c01180bb00cd 0x6403e82a1030a) (w 0x32c01b802100f6 0x33c066804d019a 0x17c050400b8016 0x32c00581830072)) (q (w 0x98c14f400b819a 0xe241d24019853a 0x41e782228037 0x8e014854a8043) (w 0x7ca018c151016d 0xde10e838b0812 0xf603081410095 0x1407a83890755))) (q (q (w 0x1262338458808f 0xe14013808d04bd 0x2dc0c680f50752 0x3141dc815102e6) (w 0xc602e80308097 0x13e02e806508ad 0x17e174834d04e1 0x392032c059012d)) (q (w 0xe2a011c0b90046 0x82011c02300b2 0x6ac0fe8233002a 0xd2402d8076802b) (w 0xf7c1eb80e903ea 0x99a010c0c90792 0xa4013811b054a 0x115c0e781550166)))) (q (q (q (w 0xa9428a40678016 0x19c15b80d50262 0xf241ef82d305a2 0x2c22b81f50192) (w 0x87c11a806680d3 0x2c22b81f5040a 0x99c00284b880cf 0xa34152828b0152)) (q (w 0x16c01b81aa80df 0x19c08d82210166 0xfcc06483c907ae 0x1bc0058457018e) (w 0x2c22b833f0442 0xc5c1c980c1080e 0x39c04a80c707e6 0x45a01bc0c90792))) (q (q (w 0x2a409d80270716 0xe7a013c3df0726 0x541ec83d307b6 0x7d405780b10a96) (w 0x19200ac00b08ae 0x4a416540298052 0x114401a845880b7 0xd40278016806b)) (q (w 0x12a027c061089a 0x39405b83f9000a 0x31c1c780ad0172 0xc8400b400582a2) (w 0xeb416281230232 0x16409080110002 0x1422c809106f2 0x6228804f0602)))))) (q (q (q (q (q (w 0x4002c0610899 0x11ac11380168003 0x13e14d84f505b2 0x134406b82650876) (w 0x14402e845702a2 0xe54014804b08a2 0x31408e8393081e 0x11440a880c9018e)) (q (w 0x418080ad00c2 0x1344132804e8097 0x103c227815102fe 0x10d40628395018e) (w 0x14402e805308ae 0x13e0258001015a 0x2dc007818d008d 0x13c05c80e5017a))) (q (q (w 0x113c0a880c7071e 0x5a007c3010096 0x1134007800100e2 0x12404d400180c2) (w 0x8ec00e80c90726 0x402e845700a2 0x14402e84570632 0xd601a800f8002)) (q (w 0x74041820b002d 0xd400080b901ca 0x32000c005001e 0x754187815303f2) (w 0x1fc088810d027e 0x3602680e100fa 0x7fa007c1ed03dd 0x80a01ac0450086)))) (q (q (q (w 0x23c0a2820f05de 0xe540c2803101de 0x31405e838f081e 0x1740658151018e) (w 0x2c22b8061089a 0xac2023c00108a2 0x78c0ab81e502d2 0x4e40a180f901da)) (q (w 0xb6174802d028e 0xb4068800d019d 0x5c1748035001e 0x400580cb015a) (w 0x3bc047400d808e 0xe3c05e80b7030a 0xb60628395018e 0xdda01ac1850125))) (q (q (w 0x11401f822f00fe 0x5340c2833504ca 0xf7c1c780b7016a 0xd6c07780c9018e) (w 0x1740658017001e 0x2c22b8061089a 0x600680470002 0xe3c1bc84e50061)) (q (w 0x17412f801d018e 0x3e000845a801b 0x3cc05c80070971 0x1e06383f300b2) (w 0xe1c0c280f104b9 0x6dc0dd81e50796 0x69c0a380e30052 0x44c0128455029e))))) (q (q (q (q (w 0x16c083821b0452 0x544042843b0106 0xf417e8061089a 0xe3c06483d70726) (w 0xa60628395018e 0x144031832d00a9 0x2b40ad825105f2 0x7410584548063)) (q (w 0x115c02e82e7003e 0xbdc18280ef0062 0x1194003854b07de 0x31c1c983f30052) (w 0x18422680490192 0x20c00b83210002 0x6a003c00f0122 0xb141bc80110246))) (q (q (w 0x60414f40038006 0xc0ad827305de 0xfcc02884570136 0x31c072805d0726) (w 0x184226845b0192 0x1c00b83210002 0x26c001844c801f 0x18406480e50726)) (q (w 0xe00380170642 0xfbc2a282f70a49 0x10408480230866 0x26c00e80c707e6) (w 0x18422680c90726 0x12e40b781ac8023 0x6408081f10226 0x17422b801108aa)))) (q (q (q (w 0x113422d845908ca 0xfcc028809b003a 0x32406380e50726 0x4030800f0006) (w 0xe00380170642 0x1252003c2790599 0x86c012400f8452 0x20c0a3852900b6)) (q (w 0xbf40a8800d005a 0x113422b805d0196 0x18400580c907ae 0x540fa81e8801b) (w 0x1152008c00b08ae 0xc840418011000e 0x7d40134007856a 0x1152008c0c900ba))) (q (q (w 0x97c00e8011001e 0x113422b805d000e 0x31c1f9845b056a 0x5c00680610016) (w 0x2d2003c0030002 0x44c07782c3006a 0x31c1c781370272 0x10cc019834a801b)) (q (w 0x3409e814708ca 0x304203844d0196 0x12412f801d00c2 0x115c02e8001000e) (w 0x184001844d0016 0xc8c221400188a2 0x422140038002 0xd3c2188456800f)))))))) (q (q (q (q (q (w 0x6340c780ff086e 0x99413d82a10312 0xd8c26880fd06de 0x114422d815108ca) (w 0x101c209841d081e 0x3600380c1018e 0x10da007c02b0a89 0x115c05f80118656)) (q (w 0x110c22881510072 0xe3401d40158002 0x99422b82f307de 0x134400483530376) (w 0x5441808363024a 0x31c20780c50772 0x34190845108b2 0x42004c017002a))) (q (q (w 0xe422b81f50146 0xcea006c45508b6 0x4c08d4011876a 0xfb41f7807503ce) (w 0x146c07782f7001e 0x4422b81f50972 0x1154232833f001a 0xf7c20383f308b6)) (q (w 0x32406080c707ae 0x1c00483210006 0x10c02283348007 0x24001834d0186) (w 0x1842268017000e 0x1344132810a8007 0x103c0df8083025e 0x114421d8151018e)))) (q (q (q (w 0x1e001800701b2 0x66422c806d05bd 0x116c08a82a106ee 0x36421d80db08a2) (w 0x26000844309ba 0xddc13280570371 0x17c0fd82ff08ae 0x3240cc83df08b2)) (q (w 0x36c21b84510012 0x422180d90876 0x600b80070006 0x12001c00b08ad) (w 0x105c0cf40018002 0x417e812c800b 0x404f8358800f 0x47c0004007800e))) (q (q (w 0x3604e80008013 0x2007c0990001 0x8ac0004011847e 0x5624b80008027) (w 0x200cc5590001 0x9f4000401b80d6 0x8e1ac8000803f 0x2012c12d0001)) (q (w 0x60c000402781f6 0x61a080008053 0x5a003c007002d 0x5a012c2fd004a) (w 0x94008802b8012 0x7400080168023 0x20c062839d0136 0x12000c0110886))))) (q (q (q (w 0x17412f801d004e 0x20c000800b0006 0x1c221844d0022 0x7407780148003) (w 0xe74241809b060a 0x4c17780c501ba 0x119422d8083002e 0x1a401080368017)) (q (w 0x422a800b0006 0x20c221845b08b2 0x4a000c0070022 0x184000400385fa) (w 0x5c006801e8003 0xe6a003c00105fa 0xbf400480030256 0xc01780048007))) (q (q (w 0x160008029000e 0x7d40ac826b0111 0x116c22c845d08aa 0x31c1ed840f089a) (w 0x1c0018457000a 0x8a001c0010052 0x5c0018001001e 0xc1c00c400180c2)) (w 0x5c01580010036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2450130 : (runProg 5 (evenMask 217) (s2450130,get4 s2450130 0) p2450130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h23 h48 h55 h59 h61 h67 h69 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2450130 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R Z1795 u67 67) u97 97),Z3808,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z616,(R u98 Z2151 98),Z616,Z616⟩,⟨(R u82 Z997 82),Z2594,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3317,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z305,Z1867,Z3875,Z305⟩,⟨Z671,Z2223,Z671,Z671⟩,⟨(R (R Z1074 u69 69) u81 81),Z2700,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1452,Z3488,Z1452,Z1452⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u98 Z1942 98),Z3969,(R u73 (R u65 Z443 65) 73)⟩,⟨Z755,(R Z2300 u61 61),Z755,Z755⟩,⟨(R u96 (R u87 Z1210 87) 96),(R u62 (R u56 Z2768 56) 62),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u62 Z1520 62),Z3596,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩,⟨⟨(R u73 Z541 73),(R u56 Z2027 56),Z4155,(R u73 Z541 73)⟩,⟨(R u96 Z815 96),(R (R Z2381 u112 112) u126 126),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u82 Z1316 82),Z2965,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3733,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩⟩,⟨⟨⟨Z146,Z1824,Z3827,Z146⟩,⟨Z627,(R u98 Z2161 98),Z627,Z627⟩,⟨(R u82 Z1007 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u60 Z1398 60),Z3325,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩,⟨⟨Z318,Z1892,Z3882,Z318⟩,⟨Z721,(R u60 Z2239 60),Z721,Z721⟩,⟨(R u82 Z1109 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1470 u61 61),Z3500,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1979 u55 55),Z3978,(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2325 u111 111) u125 125),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 Z1222 96),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1538 96),Z3639,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z548,Z2067,Z548,Z548⟩,⟨(R u82 Z906 82),(R u63 Z2399 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1735 98),Z3756,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 Z1829 98),Z3854,(R u1 Z206 1)⟩,⟨Z634,(R Z2193 u59 59),Z634,Z634⟩,⟨(R u82 Z1012 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u60 Z1410 60),Z3335,(R u60 Z1410 60),(R u60 Z1410 60)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1904 u69 69) u97 97),Z3886,(R (R Z348 u67 67) u69 69)⟩,⟨Z726,(R (R Z2270 u112 112) u124 124),Z726,Z726⟩,⟨(R u87 Z1158 87),(R (R Z2748 u119 119) u125 125),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3572,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z512,Z1997,(R (R Z4056 u48 48) u112 112),Z512⟩,⟨Z782,(R u62 Z2335 62),Z782,Z782⟩,⟨Z1248,Z2922,Z1248,Z1248⟩,⟨(R u63 Z1569 63),Z3680,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z557,Z2096,Z557,Z557⟩,⟨Z926,Z2499,Z926,Z926⟩,⟨(R Z1363 u59 59),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1746,Z3784,Z1746,Z1746⟩⟩⟩,⟨⟨⟨Z287,(R u98 Z1841 98),Z3866,Z287⟩,⟨(R u73 Z656 73),(R (R Z2217 u111 111) u123 123),(R u73 Z656 73),(R u73 Z656 73)⟩,⟨(R (R Z1046 u17 17) u23 23),(R u60 Z2656 60),(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R u96 Z1426 96),Z3436,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u34 Z1916 34),Z3949,(R u73 (R u65 Z434 65) 73)⟩,⟨Z748,Z2283,Z748,Z748⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u62 (R u56 Z2755 56) 62),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R u62 Z1507 62),Z3579,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨Z529,(R (R Z2010 u111 111) u119 119),(R (R Z4124 u48 48) u112 112),Z529⟩,⟨(R u96 Z806 96),Z2364,(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R u73 Z1273 73),(R (R Z2959 u123 123) u125 125),(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3706,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩,⟨⟨Z611,(R u73 Z2109 73),Z611,Z611⟩,⟨(R u87 Z950 87),Z2525,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1369,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z1369,Z1369⟩,⟨Z1778,Z3801,Z1778,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1796 u67 67) u97 97),Z3809,(R u1 Z99 1)⟩,⟨Z618,(R u98 Z2154 98),Z618,Z618⟩,⟨(R u82 Z998 82),(R (R Z2615 u55 55) u59 59),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3318,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z307,(R Z1877 u33 33),Z3877,Z307⟩,⟨Z677,(R u60 Z2226 60),Z677,Z677⟩,⟨(R u18 Z1081 18),Z2710,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1455,Z3493,Z1455,Z1455⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1948 98),(R (R Z3972 u48 48) u112 112),(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2302 u61 61),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u87 Z1211 87),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u96 Z1527 96),Z3613,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u73 Z542 73),(R (R Z2063 u112 112) u120 120),(R u73 Z542 73),(R u73 Z542 73)⟩,⟨(R u96 Z817 96),(R u63 Z2394 63),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u82 Z1319 82),(R u62 (R u60 Z2966 60) 62),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3735,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩,⟨⟨⟨Z184,(R u98 Z1826 98),Z3830,Z184⟩,⟨Z628,Z2172,Z628,Z628⟩,⟨(R u82 Z1009 82),Z2636,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1402,Z3327,Z1402,Z1402⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z1900 u69 69) u97 97),Z3883,(R u87 Z334 87)⟩,⟨Z723,(R u60 Z2243 60),Z723,Z723⟩,⟨(R u82 Z1115 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1471 u61 61),Z3505,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1982 u55 55),Z4034,(R u73 (R u65 Z452 65) 73)⟩,⟨Z777,(R (R Z2326 u111 111) u125 125),Z777,Z777⟩,⟨(R u96 Z1225 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1540 96),Z3641,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u73 Z550 73),Z2076,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R u82 Z907 82),(R u63 Z2401 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1337,(R u60 Z3091 60),Z1337,Z1337⟩,⟨(R u98 Z1736 98),Z3763,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u98 Z1836 98),Z3858,(R u1 Z207 1)⟩,⟨(R u73 Z645 73),(R Z2195 u59 59),(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),Z1023,Z1023⟩,⟨(R u60 Z1414 60),Z3337,(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩,⟨⟨Z362,(R u34 Z1906 34),(R (R Z3909 u48 48) u112 112),Z362⟩,⟨Z729,(R (R Z2275 u112 112) u124 124),Z729,Z729⟩,⟨(R u87 Z1167 87),(R (R Z2750 u119 119) u125 125),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3574,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z518,(R (R Z2005 u111 111) u119 119),Z4104,Z518⟩,⟨Z788,(R u62 Z2337 62),Z788,Z788⟩,⟨(R u73 Z1264 73),(R (R Z2934 u59 59) u61 61),(R u73 Z1264 73),(R u73 Z1264 73)⟩,⟨(R u63 Z1572 63),Z3683,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z565,Z2102,Z565,Z565⟩,⟨Z937,(R (R (R Z2511 u17 17) u33 33) u50 50),Z937,Z937⟩,⟨(R Z1364 u59 59),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1754,Z3787,Z1754,Z1754⟩⟩⟩,⟨⟨⟨Z293,Z1852,Z3868,Z293⟩,⟨(R u73 Z657 73),(R (R Z2219 u111 111) u123 123),(R u73 Z657 73),(R u73 Z657 73)⟩,⟨(R u87 Z1051 87),(R u60 (R u56 Z2664 56) 60),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u96 Z1432 96),Z3465,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u98 Z1932 98),(R (R Z3952 u48 48) u112 112),(R u73 (R u65 Z437 65) 73)⟩,⟨Z749,Z2285,Z749,Z749⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u56 Z2757 56),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R u62 Z1509 62),Z3589,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩,⟨⟨Z530,Z2011,(R (R Z4135 u48 48) u112 112),Z530⟩,⟨(R u96 Z809 96),(R (R Z2376 u112 112) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u73 Z1277 73),(R (R Z2960 u123 123) u125 125),(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3719,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩,⟨⟨Z612,(R u34 Z2119 34),Z612,Z612⟩,⟨(R u87 Z961 87),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1375,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1375,Z1375⟩,⟨Z1780,Z3803,Z1780,Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u34 Z1810 34),Z3823,(R u1 Z100 1)⟩,⟨Z621,(R u98 Z2157 98),Z621,Z621⟩,⟨(R u82 Z999 82),(R (R Z2616 u55 55) u59 59),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1394,Z3319,Z1394,Z1394⟩⟩,⟨⟨Z309,Z1880,Z3880,Z309⟩,⟨Z718,(R u60 Z2231 60),Z718,Z718⟩,⟨(R u18 Z1087 18),(R (R Z2721 u55 55) u61 61),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1464,Z3495,Z1464,Z1464⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1949 98),Z3975,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2323 u111 111) u125 125),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u96 Z1528 96),Z3620,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z544,Z2064,Z544,Z544⟩,⟨(R u96 Z820 96),(R u63 Z2396 63),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u82 Z1323 82),(R u62 (R u60 Z2977 60) 62),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3738,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u98 Z1827 98),Z3835,(R (R Z190 u66 66) u67 67)⟩,⟨Z632,Z2174,Z632,Z632⟩,⟨(R u82 Z1010 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u60 Z1403 60),Z3328,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z1901 u69 69) u97 97),Z3884,(R u87 Z336 87)⟩,⟨Z724,Z2253,Z724,Z724⟩,⟨(R u82 Z1120 82),Z2745,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1473 u61 61),Z3521,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u73 Z486 73),(R Z1983 u55 55),(R (R Z4041 u48 48) u112 112),(R u73 Z486 73)⟩,⟨Z778,(R (R Z2328 u111 111) u125 125),Z778,Z778⟩,⟨Z1235,Z2912,Z1235,Z1235⟩,⟨(R Z1551 u126 126),Z3658,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨(R u73 Z551 73),(R (R Z2089 u9 9) u33 33),(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2402 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1344,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1344,Z1344⟩,⟨(R u98 Z1739 98),Z3773,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u98 Z1839 98),Z3860,(R u1 Z212 1)⟩,⟨(R u73 Z650 73),(R Z2196 u59 59),(R u73 Z650 73),(R u73 Z650 73)⟩,⟨Z1032,Z2647,Z1032,Z1032⟩,⟨(R u96 Z1421 96),Z3339,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z399,(R u34 Z1910 34),Z3928,Z399⟩,⟨Z745,Z2276,Z745,Z745⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3575,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z520,(R (R Z2008 u111 111) u119 119),(R (R Z4105 u48 48) u112 112),Z520⟩,⟨(R (R Z803 u32 32) u48 48),(R u62 Z2339 62),(R (R Z803 u32 32) u48 48),(R (R Z803 u32 32) u48 48)⟩,⟨Z1268,(R (R Z2935 u59 59) u61 61),Z1268,Z1268⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3684,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩,⟨⟨Z573,(R u73 Z2103 73),Z573,Z573⟩,⟨(R (R Z940 u17 17) u23 23),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,⟨(R Z1366 u59 59),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1763,Z3789,Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z300,Z1854,Z3873,Z300⟩,⟨Z660,(R (R Z2221 u111 111) u123 123),Z660,Z660⟩,⟨(R u87 Z1053 87),(R u60 (R u56 Z2665 56) 60),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u96 Z1437 96),Z3467,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u98 Z1936 98),Z3964,(R u73 (R u65 Z440 65) 73)⟩,⟨Z750,(R Z2297 u61 61),Z750,Z750⟩,⟨Z1182,(R u62 Z2762 62),Z1182,Z1182⟩,⟨(R u62 Z1510 62),Z3591,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z531,(R u56 Z2014 56),(R (R Z4136 u48 48) u112 112),Z531⟩,⟨(R u96 Z811 96),(R (R Z2378 u112 112) u126 126),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u73 Z1280 73),(R (R Z2961 u123 123) u125 125),(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨(R u96 Z1649 96),Z3721,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨Z613,(R u98 Z2145 98),Z613,Z613⟩,⟨(R (R Z967 u67 67) u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3246 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1789,Z3805,Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u34 Z1811 34),Z3826,(R u1 Z101 1)⟩,⟨Z622,(R u98 Z2160 98),Z622,Z622⟩,⟨(R u82 Z1000 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1397,Z3321,Z1397,Z1397⟩⟩,⟨⟨Z315,Z1886,Z3881,Z315⟩,⟨Z720,(R u60 Z2233 60),Z720,Z720⟩,⟨(R u82 Z1103 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1469 u61 61),Z3496,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1958,Z3976,(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z2324 u111 111),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u96 Z1529 96),Z3632,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z545,Z2065,Z545,Z545⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z2398 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1329 82),(R u62 (R u60 Z2978 60) 62),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3739,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 Z1828 98),Z3837,(R u1 Z205 1)⟩,⟨Z633,(R Z2191 u59 59),Z633,Z633⟩,⟨(R u82 Z1011 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u60 Z1404 60),Z3333,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z1903 u69 69) u97 97),Z3885,(R u87 Z346 87)⟩,⟨Z725,Z2258,Z725,Z725⟩,⟨(R u87 Z1156 87),(R (R Z2747 u119 119) u125 125),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3524,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z497,(R Z1984 u55 55),Z4053,Z497⟩,⟨Z779,Z2329,Z779,Z779⟩,⟨Z1236,Z2920,Z1236,Z1236⟩,⟨(R u63 Z1566 63),Z3665,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u73 Z554 73),Z2093,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨Z917,Z2488,Z917,Z917⟩,⟨Z1355,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z1355,Z1355⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3774,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u98 Z1840 98),Z3861,(R u1 Z213 1)⟩,⟨(R u73 Z651 73),Z2198,(R u73 Z651 73),(R u73 Z651 73)⟩,⟨(R (R Z1044 u17 17) u23 23),(R u60 (R u56 Z2652 56) 60),(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨(R u96 Z1425 96),Z3341,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z405,(R u34 Z1911 34),(R (R Z3931 u48 48) u112 112),Z405⟩,⟨Z747,Z2281,Z747,Z747⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2753,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1500,Z3577,Z1500,Z1500⟩⟩,⟨⟨Z522,(R (R Z2009 u111 111) u119 119),(R (R Z4115 u48 48) u112 112),Z522⟩,⟨Z804,Z2362,Z804,Z804⟩,⟨(R u73 Z1271 73),(R (R Z2938 u59 59) u61 61),(R u73 Z1271 73),(R u73 Z1271 73)⟩,⟨(R u96 Z1646 96),Z3686,(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩,⟨⟨Z586,(R u73 Z2106 73),Z586,Z586⟩,⟨(R u87 Z948 87),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1367 u59 59),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1777,Z3791,Z1777,Z1777⟩⟩⟩,⟨⟨⟨Z304,Z1866,Z3874,Z304⟩,⟨(R u73 Z663 73),(R (R Z2222 u111 111) u123 123),(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R u87 Z1064 87),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1447,Z3472,Z1447,Z1447⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u98 Z1937 98),Z3965,(R u73 (R u65 Z441 65) 73)⟩,⟨Z752,(R Z2299 u61 61),Z752,Z752⟩,⟨(R u56 Z1201 56),(R u62 (R u56 Z2767 56) 62),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u62 Z1519 62),Z3595,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨(R u73 Z539 73),(R u56 Z2021 56),(R (R Z4138 u48 48) u112 112),(R u73 Z539 73)⟩,⟨Z814,(R (R Z2379 u112 112) u126 126),Z814,Z814⟩,⟨(R u18 Z1299 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3722,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩,⟨⟨Z614,(R u98 Z2148 98),Z614,Z614⟩,⟨(R u18 Z981 18),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3806,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2450130 ok2450130)
