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
private def s2456489 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 12685025441) (lf 3522871) (lf 17314234374)) (node (lf 84122774184073) (lf 114363102478534) (lf 113259898847256) (lf 84122774184073)) (node (lf 1482925) (lf 12765570287955625000986) (lf 1482925) (lf 1482925)) (node (lf 133053390700723) (lf 15906717868) (lf 133053390700723) (lf 133053390700723))) (node (node (lf 10537279629) (lf 127008023109831) (lf 3359063) (lf 10537279629)) (node (lf 32437673615379) (lf 63228026216531) (lf 128655343566906) (lf 32437673615379)) (node (lf 12416589993) (lf 121510666272924) (lf 12416589993) (lf 12416589993)) (node (lf 11437260579666835849238) (lf 133605831098546) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 114910844559497) (lf 8560262142083443769480) (lf 3391851) (lf 114910844559497)) (node (lf 6936696433977169445004) (lf 14832836821) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906218155) (lf 16242262243) (lf 15906218155) (lf 15906218155)) (node (lf 12416639129) (lf 208914994659388) (lf 12416639129) (lf 12416639129))) (node (node (lf 47832447000599) (lf 7315497035) (lf 3219847) (lf 47832447000599)) (node (lf 87971601760398) (lf 118761685926038) (lf 87971601760398) (lf 87971601760398)) (node (lf 1450157) (lf 15638003880) (lf 1450157) (lf 1450157)) (node (lf 102816283967642) (lf 3473689) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 110511187435657) (lf 1450145) (lf 3350935) (lf 110511187435657)) (node (lf 119307280507017) (lf 113813011087502) (lf 1277980) (lf 119307280507017)) (node (lf 56628540137479) (lf 990912328639266970) (lf 56628540137479) (lf 56628540137479)) (node (lf 12148170901) (lf 202317387923504) (lf 12148170901) (lf 12148170901))) (node (node (lf 1171471) (lf 5973352521) (lf 3359067) (lf 1171471)) (node (lf 12550643867) (lf 120410953392339) (lf 1884262) (lf 12550643867)) (node (lf 58827831877675) (lf 6376087583) (lf 58827831877675) (lf 58827831877675)) (node (lf 101167352135846) (lf 958517) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7674638256168252833928) (lf 1486246157188956235) (lf 3408241) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 1761367) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8707709976289488486540) (lf 1612345848116068390) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 33539064422427) (lf 3162371) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 47830836371463) (lf 15906480331) (lf 3473789) (lf 47830836371463)) (node (lf 18144022437905) (lf 5973401685) (lf 18144022437905) (lf 18144022437905)) (node (lf 11879653521) (lf 1630362445917470762) (lf 11879653521) (lf 11879653521)) (node (lf 4094124061) (lf 3277089) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 1663117) (lf 1745097) (lf 3490121) (lf 1663117)) (node (lf 7969714099905612644488) (lf 5436448785) (lf 117658348077086) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 1810525) (lf 15503646887) (lf 15503646887)) (node (lf 12685058197) (lf 1666395641519816786) (lf 12685058197) (lf 12685058197))) (node (node (lf 43432789794823) (lf 14564270279) (lf 3318163) (lf 43432789794823)) (node (lf 120409073901723) (lf 133055269994707) (lf 120409073901723) (lf 120409073901723)) (node (lf 1417387) (lf 1859683) (lf 1417387) (lf 1417387)) (node (lf 3825655861) (lf 7852466233) (lf 3825655861) (lf 3825655861))) (node (node (lf 117108525703317) (lf 14698520779) (lf 3359091) (lf 117108525703317)) (node (lf 18144022421519) (lf 12617996333166656897046) (lf 18144022421519) (lf 18144022421519)) (node (lf 11812552870) (lf 127558852821158) (lf 11812552870) (lf 11812552870)) (node (lf 11584834534455803985946) (lf 3293443) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 118209782161559) (lf 14832738445) (lf 3408255) (lf 118209782161559)) (node (lf 10805829785) (lf 5973286937) (lf 10805829785) (lf 10805829785)) (node (lf 32439284424723) (lf 129758144315562) (lf 32439284424723) (lf 32439284424723)) (node (lf 12685107373) (lf 3309861) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1400987) (lf 56630687899719) (lf 3457359) (lf 1400987)) (node (lf 1269787) (lf 114912791167120) (lf 1490998) (lf 1269787)) (node (lf 11879653543) (lf 121510733455517) (lf 11879653543) (lf 11879653543)) (node (lf 31339772796951) (lf 134156727894226) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 13892837519) (lf 15638077641) (lf 3424615) (lf 13892837519)) (node (lf 33537051025429) (lf 7852433491) (lf 33537051025429) (lf 33537051025429)) (node (lf 1925291) (lf 194621209395299) (lf 1925291) (lf 1925291)) (node (lf 3825639449) (lf 206715971371064) (lf 3825639449) (lf 3825639449))) (node (node (lf 30238650343447) (lf 15772278987) (lf 3375481) (lf 30238650343447)) (node (lf 86441664369572064459407374) (lf 119311441748119) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11409866894) (lf 860263) (lf 11409866894) (lf 11409866894)) (node (lf 103916399583387) (lf 3482023) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 117659959279767) (lf 12322848423588720623686) (lf 3539327) (lf 117659959279767)) (node (lf 10805780625) (lf 1794139) (lf 10805780625) (lf 10805780625)) (node (lf 133603213615283) (lf 7315742765) (lf 133603213615283) (lf 133603213615283)) (node (lf 4228341815) (lf 3244331) (lf 4228341815) (lf 4228341815))))) (node (node (node (node (lf 1543626759) (lf 1548465) (lf 3359035) (lf 1543626759)) (node (lf 101715094462613) (lf 936862535504150670) (lf 117657945423896) (lf 101715094462613)) (node (lf 12081004712) (lf 12765570287955624935450) (lf 12081004712) (lf 12081004712)) (node (lf 4094107701) (lf 15906472108) (lf 4094107701) (lf 4094107701))) (node (node (lf 11611119757) (lf 117661570236615) (lf 3424599) (lf 11611119757)) (node (lf 50029859659795) (lf 50033618214931) (lf 1687630) (lf 50029859659795)) (node (lf 11879653513) (lf 121510263619740) (lf 11879653513) (lf 11879653513)) (node (lf 11437260579116744491030) (lf 2007157) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 6493974569610265067656) (lf 1663051) (lf 3457387) (lf 6493974569610265067656)) (node (lf 8117288054694580748428) (lf 16443449557) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685025453) (lf 1892455) (lf 12685025453) (lf 12685025453)) (node (lf 12416622745) (lf 208914457788476) (lf 12416622745) (lf 12416622745))) (node (node (lf 30238650327059) (lf 6241787981) (lf 3375485) (lf 30238650327059)) (node (lf 87421510402190) (lf 118761685827734) (lf 87421510402190) (lf 87421510402190)) (node (lf 1450153) (lf 1925227) (lf 1450153) (lf 1450153)) (node (lf 1548349) (lf 3408159) (lf 1548349) (lf 1548349)))) (node (node (node (lf 109962438246537) (lf 103366442483872) (lf 3547567) (lf 109962438246537)) (node (lf 119309428007063) (lf 1712209) (lf 100066161770526) (lf 119309428007063)) (node (lf 1324114368224616454) (lf 120960977617050) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 16443154611) (lf 202317119488048) (lf 16443154611) (lf 16443154611))) (node (node (lf 17043571204103) (lf 7047094345) (lf 3391835) (lf 17043571204103)) (node (lf 14698127515) (lf 133605092925651) (lf 1917034) (lf 14698127515)) (node (lf 163831125213227) (lf 6376054863) (lf 163831125213227) (lf 163831125213227)) (node (lf 101167352037526) (lf 16443654356) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 5570256915) (lf 120410416455883) (lf 3441009) (lf 5570256915)) (node (lf 1302559) (lf 48934106587207) (lf 1302559) (lf 1302559)) (node (lf 11879669927) (lf 1612345298024710182) (lf 11879669927) (lf 11879669927)) (node (lf 32439015923739) (lf 3187075) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 47832447049751) (lf 14832771277) (lf 3539325) (lf 47832447049751)) (node (lf 18143888220177) (lf 5973401673) (lf 18143888220177) (lf 18143888220177)) (node (lf 1466419) (lf 1630362445917274154) (lf 1466419) (lf 1466419)) (node (lf 4094074909) (lf 3178789) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 1269903) (lf 1745101) (lf 3244363) (lf 1269903)) (node (lf 7969822190145161576596) (lf 114912858316945) (lf 1294366) (lf 7969822190145161576596)) (node (lf 126456052383911) (lf 6241869909) (lf 126456052383911) (lf 126456052383911)) (node (lf 16443220149) (lf 1666395641519816754) (lf 16443220149) (lf 16443220149))) (node (node (lf 1187983) (lf 15638012103) (lf 3514795) (lf 1187983)) (node (lf 14698373275) (lf 133055538430163) (lf 14698373275) (lf 14698373275)) (node (lf 15772000427) (lf 63229100089443) (lf 15772000427) (lf 15772000427)) (node (lf 31339772715033) (lf 7047159865) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 116560313417877) (lf 15772262603) (lf 3391859) (lf 116560313417877)) (node (lf 86441664369572614550798358) (lf 12617996333166656798742) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96768433111182) (lf 127558852591782) (lf 96768433111182) (lf 96768433111182)) (node (lf 11584834533905444192282) (lf 3326211) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 118209782210711) (lf 8707854109071898132620) (lf 3441023) (lf 118209782210711)) (node (lf 10805829777) (lf 119311441764505) (lf 10805829777) (lf 10805829777)) (node (lf 63225878470707) (lf 129207784521898) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685107357) (lf 3326245) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1663131) (lf 56630687948871) (lf 3490127) (lf 1663131)) (node (lf 32437673631771) (lf 114912656949392) (lf 113262180548666) (lf 32437673631771)) (node (lf 12416524455) (lf 121510733389981) (lf 12416524455) (lf 12416524455)) (node (lf 30239992635415) (lf 134156727894194) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 1695887) (lf 14027399305) (lf 3457383) (lf 1695887)) (node (lf 103914386186389) (lf 14564368595) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094009387) (lf 133606435250403) (lf 4094009387) (lf 4094009387)) (node (lf 3825541145) (lf 206715166064696) (lf 3825541145) (lf 3825541145))) (node (node (lf 47830836387863) (lf 15772377291) (lf 3424633) (lf 47830836387863)) (node (lf 88521357615247) (lf 119311441649815) (lf 88521357615247) (lf 88521357615247)) (node (lf 1450033) (lf 7047274537) (lf 1450033) (lf 1450033)) (node (lf 103366643826858) (lf 3514795) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1253401) (lf 12322848423588720623630) (lf 1179664) (lf 1253401)) (node (lf 160532187676712) (lf 51133398278219) (lf 160532187676712) (lf 160532187676712)) (node (lf 133603213631667) (lf 7315742765) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228341791) (lf 3309867) (lf 4228341791) (lf 4228341791))))) (node (node (node (node (lf 2617368583) (lf 1548449) (lf 3391803) (lf 2617368583)) (node (lf 119307280507029) (lf 114363102478478) (lf 1245208) (lf 119307280507029)) (node (lf 1368103) (lf 12765570287405265141786) (lf 1368103) (lf 1368103)) (node (lf 12416622771) (lf 202317388120144) (lf 12416622771) (lf 12416622771))) (node (node (lf 13758603405) (lf 126457663258823) (lf 3473751) (lf 13758603405)) (node (lf 50031738740763) (lf 12470404365078758055954) (lf 1753174) (lf 50031738740763)) (node (lf 15637815465) (lf 6376087639) (lf 15637815465) (lf 15637815465)) (node (lf 101717107957927) (lf 958579) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 7674566190327676371080) (lf 50033081294923) (lf 3285391) (lf 7674566190327676371080)) (node (lf 8117414157133615939732) (lf 16443482325) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 1612345848116297798) (lf 15906250925) (lf 15906250925)) (node (lf 12416524441) (lf 778303) (lf 12416524441) (lf 12416524441))) (node (node (lf 47830836371475) (lf 14027432139) (lf 3391869) (lf 47830836371475)) (node (lf 1318945) (lf 118211594469526) (lf 1318945) (lf 1318945)) (node (lf 1450129) (lf 59930564976683) (lf 1450129) (lf 1450129)) (node (lf 4094124085) (lf 3490079) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 1269901) (lf 178126521466952) (lf 3178821) (lf 1269901)) (node (lf 119309428007061) (lf 5436465229) (lf 102265185058846) (lf 119309428007061)) (node (lf 12282306727) (lf 120960977551514) (lf 12282306727) (lf 12282306727)) (node (lf 12685090997) (lf 1990771) (lf 12685090997) (lf 12685090997))) (node (node (lf 43431850270727) (lf 99135754527527676485877768) (lf 3473755) (lf 43431850270727)) (node (lf 12550660251) (lf 133605361361107) (lf 1982578) (lf 12550660251)) (node (lf 163834346438699) (lf 6376054815) (lf 163834346438699) (lf 163834346438699)) (node (lf 1515577) (lf 16443408564) (lf 1515577) (lf 1515577))) (node (node (lf 5570453523) (lf 13893214411) (lf 3457393) (lf 5570453523)) (node (lf 18144022454295) (lf 48934106587159) (lf 18144022454295) (lf 18144022454295)) (node (lf 11879669903) (lf 127008828350631) (lf 11879669903) (lf 11879669903)) (node (lf 11584834534455804051498) (lf 3195139) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 100615985504407) (lf 15906513101) (lf 3359103) (lf 100615985504407)) (node (lf 1297054836503805968) (lf 5973401625) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 32439284441139) (lf 129758144512202) (lf 32439284441139) (lf 32439284441139)) (node (lf 4094009373) (lf 3227941) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 1400975) (lf 14228750536) (lf 3359055) (lf 1400975)) (node (lf 7969822190145161576584) (lf 114912858284177) (lf 102266795671606) (lf 7969822190145161576584)) (node (lf 1384489) (lf 6241869901) (lf 1384489) (lf 1384489)) (node (lf 9002857885867424759956) (lf 1666395641519685682) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13892722831) (lf 13490512009) (lf 3342691) (lf 13892722831)) (node (lf 981886983952629915) (lf 1744981) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1532075) (lf 194620672491619) (lf 1532075) (lf 1532075)) (node (lf 3825655849) (lf 206715971502168) (lf 3825655849) (lf 3825655849))) (node (node (lf 1237015) (lf 129207314800843) (lf 3424627) (lf 1237015)) (node (lf 86441664369572614550798350) (lf 12617996332616565440534) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11812552846) (lf 127008761233574) (lf 11812552846) (lf 11812552846)) (node (lf 103916399648939) (lf 3350935) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 100066162573463) (lf 1695823) (lf 3473791) (lf 100066162573463)) (node (lf 10805813401) (lf 119311441666201) (lf 10805813401) (lf 10805813401)) (node (lf 102816619602099) (lf 1941613) (lf 102816619602099) (lf 102816619602099)) (node (lf 12685058205) (lf 3211559) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 1663147) (lf 118211393167559) (lf 3162451) (lf 1663147)) (node (lf 50029859676187) (lf 1728595) (lf 1523770) (lf 50029859676187)) (node (lf 11342766217) (lf 121510666338508) (lf 11342766217) (lf 11342766217)) (node (lf 11437260579666835947558) (lf 134156727763122) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 13892837519) (lf 15638143177) (lf 3506535) (lf 13892837519)) (node (lf 103914386137229) (lf 14832804051) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094042157) (lf 15705358563) (lf 4094042157) (lf 4094042157)) (node (lf 12416639157) (lf 208914994790492) (lf 12416639157) (lf 12416639157))) (node (node (lf 30238247673863) (lf 5436448843) (lf 3449251) (lf 30238247673863)) (node (lf 87971601793174) (lf 118211661586583) (lf 87971601793174) (lf 87971601793174)) (node (lf 3288702993) (lf 860233) (lf 3288702993) (lf 3288702993)) (node (lf 103366643826842) (lf 3547567) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 31337759301641) (lf 12322848423588720590862) (lf 86871619387416) (lf 31337759301641)) (node (lf 1417385) (lf 51133398278171) (lf 1417385) (lf 1417385)) (node (lf 102266796671155) (lf 893005) (lf 102266796671155) (lf 102266796671155)) (node (lf 4228309023) (lf 3408183) (lf 4228309023) (lf 4228309023))))) (node (node (node (node (lf 13745036271623) (lf 1515697) (lf 3522875) (lf 13745036271623)) (node (lf 101715094462601) (lf 114363102445710) (lf 113260167282716) (lf 101715094462601)) (node (lf 56628540153895) (lf 120960977617098) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685058227) (lf 202317388120112) (lf 12685058227) (lf 12685058227))) (node (node (lf 112711552966797) (lf 126458200129735) (lf 3490135) (lf 112711552966797)) (node (lf 10671595675) (lf 12470512453668838203410) (lf 1785946) (lf 10671595675)) (node (lf 1400875) (lf 6376087631) (lf 1400875) (lf 1400875)) (node (lf 100617327796375) (lf 958549) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 7674638256168252850316) (lf 58829979639883) (lf 3375473) (lf 7674638256168252850316)) (node (lf 8117414157133615939724) (lf 14832803989) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 1612345848116297766) (lf 15906349229) (lf 15906349229)) (node (lf 33539064487979) (lf 25636356158) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 30238650327047) (lf 14832738507) (lf 3416479) (lf 30238650327047)) (node (lf 18144022470673) (lf 1777753) (lf 18144022470673) (lf 18144022470673)) (node (lf 11879686289) (lf 1630362445917470794) (lf 11879686289) (lf 11879686289)) (node (lf 4094124077) (lf 3522847) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 1400973) (lf 1679561) (lf 3293509) (lf 1400973)) (node (lf 6789122479188201341064) (lf 5436465169) (lf 113260301500446) (lf 6789122479188201341064)) (node (lf 15503532199) (lf 120410617757850) (lf 15503532199) (lf 15503532199)) (node (lf 16443187381) (lf 64329148555347) (lf 16443187381) (lf 16443187381))) (node (node (lf 43432789811215) (lf 14027399367) (lf 3490139) (lf 43432789811215)) (node (lf 14698143899) (lf 133605361377491) (lf 14698143899) (lf 14698143899)) (node (lf 12550774955) (lf 6375989279) (lf 12550774955) (lf 12550774955)) (node (lf 31339772813337) (lf 7852597305) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 99516339658901) (lf 129207314784459) (lf 3482023) (lf 99516339658901)) (node (lf 18144022454287) (lf 12617996333166656897094) (lf 18144022454287) (lf 18144022454287)) (node (lf 11879637135) (lf 127558852821190) (lf 11879637135) (lf 11879637135)) (node (lf 11584834534455804051482) (lf 3227907) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 118208171548823) (lf 15906611405) (lf 3383707) (lf 118208171548823)) (node (lf 10805829789) (lf 5973385241) (lf 10805829789) (lf 10805829789)) (node (lf 63225878454323) (lf 129758144512170) (lf 63225878454323) (lf 63225878454323)) (node (lf 12685107381) (lf 3260709) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1663119) (lf 1630279) (lf 3440975) (lf 1663119)) (node (lf 7969822190145161560200) (lf 114912791199888) (lf 117659958689846) (lf 7969822190145161560200)) (node (lf 3825606697) (lf 6241869853) (lf 3825606697) (lf 3825606697)) (node (lf 1499191) (lf 133605898215603) (lf 1499191) (lf 1499191))) (node (node (lf 1302671) (lf 14564335817) (lf 3359079) (lf 1302671)) (node (lf 1286173) (lf 5973385299) (lf 1286173) (lf 1286173)) (node (lf 15772115115) (lf 194621209362531) (lf 15772115115) (lf 15772115115)) (node (lf 3825655833) (lf 206715971502136) (lf 3825655833) (lf 3825655833))) (node (node (lf 47830433718291) (lf 14698537163) (lf 3252619) (lf 47830433718291)) (node (lf 86441664369572614550765582) (lf 119311441748167) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11812520078) (lf 1908841) (lf 11812520078) (lf 11812520078)) (node (lf 103916399648923) (lf 3449251) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 117659959230615) (lf 43435743043599) (lf 3506559) (lf 117659959230615)) (node (lf 10805813393) (lf 119311240331416) (lf 10805813393) (lf 10805813393)) (node (lf 133602945179827) (lf 893035) (lf 133602945179827) (lf 133602945179827)) (node (lf 12684992669) (lf 3309863) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 909820593553129612) (lf 127008023060679) (lf 3342675) (lf 909820593553129612)) (node (lf 50031738724379) (lf 50033618231379) (lf 126456320278586) (lf 50031738724379)) (node (lf 15637749927) (lf 121510666338460) (lf 15637749927) (lf 15637749927)) (node (lf 11437260579666835947542) (lf 1099011914909499570) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 44532435656719) (lf 14564270217) (lf 3359083) (lf 44532435656719)) (node (lf 121508719730837) (lf 16443416787) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684992683) (lf 16242229475) (lf 12684992683) (lf 12684992683)) (node (lf 12416639145) (lf 208914994790460) (lf 12416639145) (lf 12416639145))) (node (node (lf 47830433718279) (lf 6241755211) (lf 3187075) (lf 47830433718279)) (node (lf 87971601793166) (lf 118761685926086) (lf 87971601793166) (lf 87971601793166)) (node (lf 3288670225) (lf 860201) (lf 3288670225) (lf 3288670225)) (node (lf 103366643761306) (lf 3383707) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 84626873552489231146975240) (lf 12322848423038629232654) (lf 100065759117336) (lf 84626873552489231146975240)) (node (lf 1482921) (lf 12765570287955625001034) (lf 1482921) (lf 1482921)) (node (lf 133053122248883) (lf 892973) (lf 133053122248883) (lf 133053122248883)) (node (lf 1548473) (lf 3424567) (lf 1548473) (lf 1548473))))))
set_option maxRecDepth 65536 in
private def p2456489 : Prog := (q (q (q (q (q (q (q (q (q (w 0x852257c2af05bd 0x8bc1424237846e 0x11bc21b44b18512 0x12d61ac84a88967) (w 0x127222dc45d08b5 0xcec1a744b7814a 0x12ee17a82148973 0xf1a25ec3590769)) (q (w 0x13061ed84bf88ee 0x131606b84c387ca 0x131e1ef846d078d 0x12cc22c44c988b2) (w 0x100e23784028997 0x3ec207843107e1 0x13241dc43f1841a 0x103e1ec843a8773))) (q (q (w 0x132425e434b8696 0x12f612a83068877 0xd82264c4c9076d 0x99411b44cd823e) (w 0x111a268c287099f 0x11b623684d388de 0xa4e14982950429 0x89a14ac2730429)) (q (w 0xf9a26ac2890962 0xc9425343e787ba 0x13441444325894a 0x129c194849289a3) (w 0x136603980e289af 0xefa26dc18f0759 0x10da1d4c3a903ca 0xdc221bc38509a6)))) (q (q (q (w 0x133a26ec155002e 0x4441a844cf8576 0x13860e1810289bf 0x37a271c06f01c1) (w 0xf7c23144e5807a 0x1066227841887bf 0xffa20dc4330835 0x7e424643d787ae)) (q (w 0x10a6237842887ff 0xa02246c4670809 0x11cc1e344e78442 0x13860e284e088e7) (w 0x128a25dc2f30975 0xcac25244e98072 0x108e22e842289d7 0x1192210c46f0841))) (q (q (w 0xf6c1f244ed88ce 0xf960b0810287b7 0x832277c03d02a9 0xf541f944f1881a) (w 0xdc06f43d581f6 0x13ce196849287e7 0x13d60ee801903b5 0x13de056803701c5)) (q (w 0x38a27cc13706e1 0xcec1b744fb807a 0x13fe233842a89fb 0xb4c1a4840f0849) (w 0x140601d8286884b 0x64416380bf00a5 0x64612b830680a7 0xd22163c11102b1))))) (q (q (q (q (w 0x13cc252450386b2 0x12b419984aa8a0b 0x142618d80c28a0f 0x276244809d094d) (w 0xec285c13502a9 0x11de21984768a1b 0x143e0f7817503b5 0x129a1ecc3d90899)) (q (w 0xa6a226c489062e 0x1152288c2110426 0x134c21f445588ba 0x11be2378450887f) (w 0xf7e1e083df08a1 0xdaa228c4590775 0x77221fc389087e 0x129a289c185031a))) (q (q (w 0xf2228ac4a3064e 0x41f5851788be 0x119c229451981f6 0x8fe11f800a88a7) (w 0xf261e583c90001 0xe521e5c4ed0891 0xf742034449874a 0x101e02a80e287bb)) (q (w 0xdca201c40308c5 0x121228dc0190036 0x147e0db851d81e2 0x148600a801706e5) (w 0x124a20ac4d30829 0x954269c4a3065e 0x49c0ac452389ae 0x5406f4525820a)))) (q (q (q (w 0x13ac25145278032 0x107422f83ea89d7 0x113c221441d81f6 0x4fc0a181548887) (w 0x46608c8154827f 0x6820a1c4670881 0xddc1e14441820a 0xb841188224889f)) (q (w 0xabc187445f85ca 0x14ae1bb83888a53 0xa2221cc45d0871 0x4c142445d8442) (w 0x55400c80de8a5b 0x14c616082148a5f 0xb82299c03d0509 0x99c18545358462))) (q (q (w 0x133e26782e28a6f 0x5cc0f483df0729 0x14e609c815887bf 0xa2229dc44306d5) (w 0x145c206453d807a 0x1462106c20d0002 0xeb20b8c16d02e2 0x7dc060440d8326)) (q (w 0x7c40ef45178046 0x88e11882228a33 0xc7e18f82130641 0xe62190c01b0511) (w 0x14d4172453f858a 0x14de29b830e8a6b 0xf8a2a0c34d067d 0xe941dc43e388ce)))))) (q (q (q (q (q (w 0x150e27f84708773 0xd9a2a2c2450419 0x7ec069454786ee 0xf8c2154549814a) (w 0xa8c14f820c87c7 0x7ec04d80d2853f 0x152e11082e48857 0x14b208cc11902b1)) (q (w 0x1304217452d8036 0xf1c23b84268983 0x1536261854888ef 0x11c22a7c471078d) (w 0x11961e3846508ce 0x118c1df4471877a 0x11d623a83c68aa3 0x109a21bc4370689))) (q (q (w 0xf7423c44278866 0xf0a0e9c3c703a6 0x100e0f481cf0806 0x11e4200c40b0801) (w 0xb7a205c3c7033e 0x62c1d64225844a 0xcec2a9c3990742 0x11b623683c68aab)) (q (w 0x13361a784cd06a9 0x101620284670a9d 0x294181446783a2 0x93e12783068aaf) (w 0xc3a217c433085d 0x1ac0cf45598166 0x101620281ce8ab7 0x150e1e385430601)))) (q (q (q (w 0x13f22aec22105bd 0x13f619d836d003a 0x3522afc105068d 0xb142064561805e) (w 0x152619485488ac7 0x21e8c3d10001 0xf3400043d387a6 0x61e78000879b)) (q (w 0x3ea1e7c3eb01f5 0xfbc07d43eb87da 0x8b6208822c81f7 0x8b21e3c479078d) (w 0x11841e6422d8866 0x622b8000879b 0x3ea1f5c45707d5 0x10c41e840fb888a))) (q (q (w 0xf4e20483d287a3 0xe22114c22907e1 0xaf429f438988da 0xe6c15f83a087db) (w 0x10261e9841e87df 0xe22208c29d0739 0xf6c069438986ee 0x5041c14431897e)) (q (w 0x10ce1b683730283 0xdfe1bf837d07e1 0x10ca222c46d0709 0xacc16f443384aa) (w 0x26414e830088af 0x11b610f82e288c3 0x97e131825f04f1 0x11e6055825b0619))))) (q (q (q (q (w 0xa9229fc0170619 0xa961c98391009a 0x14a21c8c1f50205 0x8cc1a845658156) (w 0x61c0bf423386aa 0x77a2b3c1e103be 0x1a42a245698152 0x15b610d82ce8ad7)) (q (w 0xdf6146837d0709 0x15be108821f08ad 0xc6e18d83190429 0xdb41b9826f0281) (w 0xfac1fc812c8283 0xb04135823687d7 0xac61588306846f 0x15b22b8c17f03b5))) (q (q (w 0x85223bc4770542 0x84c158456d84d6 0xd3a158c4330282 0xafc25e44338442) (w 0x5c14342bf858a 0x954158457389ce 0x15d618d830c8563 0xdcc2bbc0150509)) (q (w 0x95c273457984b2 0x15ee1d283c089cf 0xd1a2bec23d0999 0x35a2bfc35b020e) (w 0x99c298458180d6 0x14c612c828484cf 0x5f22c1c01b01bd 0x15f41a74585830e)))) (q (q (q (w 0x161e09b81e08afb 0x5522c4c16502ad 0xd7c1bf458b824e 0xec142458d86ba) (w 0x164605083d28b1f 0x61e0ef818703c1 0xcec16182bb0731 0x164e01d82888587)) (q (w 0x165608c811302b1 0xe342a045978272 0x166622d83b48a83 0x76a2cdc03d050d) (w 0x7dc1c8459d82f2 0xeec26583488b3f 0xeee08781508693 0xe12265c15b0a55))) (q (q (w 0x106c146827904c2 0x9862598447087a 0xa2411b80130611 0x134c13cc2570502) (w 0xa0628282df09ae 0x15e2146c26b0535 0x141410e821504da 0x9b629184d306da)) (q (w 0x141411082790ab9 0x14b213cc4d709a6 0x92c29b830704d6 0xa6e26b84d30497) (w 0xdc424e83750805 0x12240b580190166 0xc4418c839d0132 0x148c25e82bf0a52))))))) (q (q (q (q (q (q (w 0xa6c10a84d7078a 0x14142698281043a 0xcf41f68190857f 0x135c14d8215057e) (w 0x134c140821d04f2 0x7a424441918a0a 0xa6e18883190782 0x26c18483190911)) (q (w 0x132c0aa42bf8132 0xddc1df846907b2 0xd6c20e42df83d2 0xd14152812902de) (w 0x12cc23781d1039e 0x11ac23181e907ba 0xf1418c829b0912 0xad426b82f909e6))) (q (q (w 0xa2c16f416f874a 0x64055852d0912 0xe940b783090026 0x95c2ac849d057e) (w 0x12a426b84ab0a0e 0x134c140821704f2 0x5be2498191095a 0x148c1b98019061d)) (q (w 0x64419f84d702de 0x92c10a416f84f2 0x1414140821d02de 0x134a0b7c4d309ae) (w 0x12d421b41918b26 0x12ac28384a906ee 0x884254833f04da 0x134c1458191042e)))) (q (q (q (w 0x14140b782a9055e 0x95c269858f09ae 0xdc0b7c4d709a6 0x87612885148323) (w 0x1452125c20902ad 0xf7a136c16f015e 0xc3414e8311074a 0x37c07784890a6e)) (q (w 0x126428a8529095a 0x87413680e300e6 0x9e60b784eb0322 0x4d41868271003d) (w 0x8741368279093a 0x55200fc1910a2a 0xc3c00e821d8412 0x37c00f82150552))) (q (q (w 0x5bc27581910a2a 0x7e0b78515015e 0x554191801d0619 0x7c108820f0412) (w 0x644136851501be 0x9b406f80ef02de 0x37a00fc16f0322 0x12740b7826d815a)) (q (w 0x7c104850c84f3 0x9e60c88279093a 0xc3c18682bd0ad9 0x14f4299822f845e) (w 0x7c0b78257015e 0xe640c5817c8503 0x642ca429b8742 0x38400c821c854b))))) (q (q (q (q (w 0x6440b780e30553 0xad600c815881c7 0x37a15fc4cf050d 0x5bc0ac80190496) (w 0xdec1df424b8322 0x29c07780de85bf 0x872183c19102de 0xf1424681d1024e)) (q (w 0xc1c244809f0322 0x8761408279094e 0x8741fe851f0341 0x12641258105078a) (w 0x154140832500e6 0x12240f4816f01c6 0x165210ec279060e 0x6429e824b8442))) (q (q (w 0x1cc10e80df0036 0x7c140832501c6 0xe8200fc16f0322 0x62c1d040e3855e) (w 0xe820b7c2af0732 0x5be157816f02fa 0x13620c5c1350acd 0x81c0214191806e)) (q (w 0x9e61108354843b 0x8be144822f0509 0x672140c4530729 0xafc2a5430782e6) (w 0x134215fc22108ba 0xd4a15dc2bb05ae 0x7940e642d78442 0xdca0b6c1f902da)))) (q (q (q (w 0x9f2134c36f04d2 0xf441fd427d8436 0x58c1f2412b8256 0xc8e1ff848a8633) (w 0x1252192c01302a9 0xc8e19181fd03f6 0x9ea1a9c32503bd 0xa3c123852b082a)) (q (w 0xfbc26d4355878a 0x6340ed435b8736 0x48408d8150831b 0x4bc09f81de86db) (w 0x6360c2818c827f 0xcda1bdc1f90931 0x77a19bc3d5086a 0x5fc0ee40b18162))) (q (q (w 0x5c29441dd8a26 0x916122829e872b 0xe6624981fd0931 0x9b41cc43a1806e) (w 0xe8c208426d8742 0x91c147843e8743 0xff60b1810287bf 0x45c0c182630451)) (q (w 0xefc1de8385027a 0x83c14c4117870e 0x540ab413d852e 0x46e090811b06da) (w 0xc0a090c359070d 0xddc2224183848e 0x8f411884b88453 0xccc1a584748463)))))) (q (q (q (q (q (w 0x98e11c8360847b 0xa5e25282ed0909 0xaa214cc01502a1 0xa5c0398191006e) (w 0x6461bd81fb0926 0x1b4078803701c1 0x124c0fc81910932 0x4e426e406d83f6)) (q (w 0x7e614c81568323 0xa66092811f02ad 0x1132154c0370a15 0x25a176c3110616) (w 0xca42ab430b809e 0xd2e19785608653 0x11da196c32d0b01 0x7f41964385864e))) (q (q (w 0xfbc1d6839a865b 0xfbe12a822e877b 0xc921ffc4350671 0xf1421244038032) (w 0xd4411983608823 0xd860fd84928467 0x29e01b80a701bd 0xd8420ac0370a5d)) (q (w 0x109600e8154883b 0xa3c25184e90a66 0xa2c20e80f308f6 0x12c426c8226886f) (w 0x55400e80190512 0xdec0fc8111007a 0x10fe20184d8844f 0xb3c1da82b909e1)))) (q (q (q (w 0x109c22c83c9045a 0x98402b805f00fa 0x10441a4843d0966 0x1214251821b0a06) (w 0x1b41e284b50952 0x10740788437020a 0xdec0fc82270222 0xdc21f837a80af)) (q (w 0x7ec2498057094a 0xf42c1853280af 0x41425a841080bf 0x56402a84a50952) (w 0x7427d84d9058e 0x166c299852d042e 0x59423d828f0946 0x15c1bd806d006e))) (q (q (w 0xa3c251407d8516 0x1f4249422788f6 0x2ac062407d83f6 0x8b62cc844a83f7) (w 0x9861b782690705 0x56c036822d0715 0x37a116c07d00ae 0x53c07042b98412)) (q (w 0xdec10382090356 0x12b20a7c36100ae 0xd1c198838f073e 0x12cc1bd81a7020a) (w 0x111c21082d1053a 0x1b41e2814f00aa 0x444254822d0746 0xdec08884b506f6))))) (q (q (q (q (w 0x1b425a838a80db 0x15c088807d02b6 0x53c03984a506f6 0xae2036c36106f6) (w 0x15c01b81590032 0xd4a02bc06d06c2 0x7bc081406d826e 0x5d4081407383e2)) (q (w 0x53e00d81de80fb 0xd4a0bac359076d 0x82413641a78412 0x113c1e5852a845b) (w 0x9840a2836e8573 0x4960928232828b 0xf02163c4650af5 0x10bc23183010742))) (q (q (w 0xeea1a4c4bf098e 0xdee09b836182c6 0xdfc2c682eb0769 0x67e0b9819e871f) (w 0xdb60c6836d0205 0xe7e00c801d0a51 0xe862518247094d 0x5421dac11303f1)) (q (w 0x16424143b7824e 0x15417043c180d6 0xc1e02b8306878b 0xf0423f805b092d) (w 0x3a6074847a80b7 0x6821e0c05708e9 0x15c20243cb80d6 0x76c1018324880b)))) (q (q (q (w 0x542208c1370b0e 0xe220d2c1db034a 0x51c1a9441d851e 0x4dc1b78261028a) (w 0xdbe12d8372828f 0x131a210c11103f1 0x4440924437803e 0x8ca092c42109be)) (q (w 0xf5214cc3510532 0xefa1a8c1b50362 0x5521eac387075e 0x10fe290843d8272) (w 0x153a222c1e30415 0x110c1b4444b88a6 0xdec039835288a7 0xec0aa4465826e))) (q (q (w 0x69e10281a688d7 0xf920bdc17b0821 0x5ec19f846506f6 0x51c0d3826d0a1e) (w 0x114c1e0417b826e 0xa2c299437b86ee 0xd9418143e58486 0xa42c543658786)) (q (w 0x114e03383c88823 0xa16258828d0509 0x82a146c4c30695 0x2841e444658326) (w 0x114e031845288df 0x8ba23bc05b0921 0x11fe1b985210032 0x11f2241c1350ad1)))))))) (q (q (q (q (q (q (q (w 0xb26164805b00c2 0x101223ec16b0809 0x1540d0448d82e6 0x26c1a54491820a) (w 0x3d407884890926 0x39c244434b81ca 0x3dc0b3820a81cf 0xc3c1cb8140892b)) (q (w 0x7dc24a430f861a 0x125e1a682e4892b 0x15ba184c0ab0611 0x15f4266826309ce) (w 0x1142131c2210866 0x12ce1ac8451898e 0x82a111c2db0445 0x82a25cc0f50b3e))) (q (q (w 0x10ea25ec1f301ea 0x65c164443b874a 0x73e02b81ce8593 0x7320e8c05703a1) (w 0xcac13e41cd80ae 0x74e02b81d284fb 0xd2a195c05708cd 0x3f41da434b80ae)) (q (w 0xa36197828c876b 0x67a197c1fd0795 0x7f42ad419f80ae 0x60e19381828797) (w 0xfc2193c3770955 0xa461af835d0522 0x8ca147c28f04f9 0x10ec254435d8222)))) (q (q (q (w 0x39c24943f1895a 0x12d426440e788f6 0x45a21dc4ad074a 0x6e417882ef06fe) (w 0x47c13141178376 0x73a0dcc43304f2 0x7320ddc1e90136 0x140a0e7c1e3024e)) (q (w 0xb8c0d58217020a 0x1212038c0710382 0x69a038c071022e 0x52c0ed4117826a) (w 0x4bc08141ab8352 0x81c0df81ff034a 0x1f40d541a5837a 0x82a03ec16102c6))) (q (q (w 0x7e203ec07d022e 0x1f41018073021a 0x340644073834a 0xe52064c0c500fb) (w 0x4361cf8155064a 0x12aa0d2c0330879 0xddc01d84d504b2 0x12a41c58121044e)) (q (w 0xec21284d48357 0x414281821b0946 0x12a40d5815b03f2 0x135410d84a28357) (w 0x554082801d0a06 0x6ac019816503f2 0x111c25a84a50952 0x15c2398439098e))))) (q (q (q (q (w 0x1c20d5c073093a 0xfc421d83a505ce 0x118c22384b5095a 0x15c2398439098e) (w 0x1c6039849d0952 0xddc01d85310955 0xe2c090828b044e 0xa2c28082268383)) (q (w 0xcc421f84ab0452 0x4142818347042e 0x7060e0815b03f2 0xa2c1b5858f0741) (w 0xddc1148127003a 0xcc08684ab02aa 0x111c0e08165034a 0x10e42a78143098e))) (q (q (w 0x15c0d5807108e6 0x1cc24e84a9096a 0xe94225839280e3 0x5dc24e84ad00ae) (w 0x10840b583310632 0x1c408881a9024a 0xdec255410d80e6 0x54419881270266)) (q (w 0x40c038811106ba 0x6f410381bf093a 0xdba038c073021a 0x8fc04740738272) (w 0x2402240938126 0x43617383c48013 0x552088c01d0aed 0x49609c8521028a)))) (q (q (q (w 0x126a0a2c3ed0639 0x5de24784870376 0x16520d4c2c908ed 0x148406f41ab826a) (w 0x7c0528300837b 0x12140748492837f 0x60c0e4844e8383 0x110c217846306d6)) (q (w 0x15c1e084bf098e 0xd220e4c01f06ee 0x8a600f805708fa 0x83e10782110639) (w 0x13f419d826f0289 0x8fe0528228828b 0x8a20e4c2470391 0x12aa114c1e9013e))) (q (q (w 0x129c18884a30392 0x42608485028393 0x9660da81070341 0x90c077852706e1) (w 0x13fc112829d05fe 0x124c00f80570a9e 0xaf40df831d04de 0xc7c1888225053a)) (q (w 0x5142a784ff041e 0x129c00f80570392 0x89626083288393 0x60a11fc23f0925) (w 0x3742a7809909fe 0x3bc00f82f700de 0x98e25584a300ae 0xc4413182250925)))))) (q (q (q (q (q (w 0x12ac12382c100ae 0xc7c253801f0946 0x372112c1c9041e 0x7c037845f08c2) (w 0x36401780ec84c7 0xf3c1f484530a9a 0x154c198857f01f6 0x6fc0f281e7053a)) (q (w 0x98c249823f014a 0x11cc27f83db0872 0x12a424c854f097e 0x1ec02b84a70946) (w 0xbdc07a801f00e2 0x83c1128145016e 0xc440e482c1063e 0x12740f9848280f7))) (q (q (w 0x12f203dc31f00f6 0x7c2a140b7838a 0x34e00f80d281db 0xb3a06bc01f01ad) (w 0x7c06a40fb803e 0x36600f80d881ab 0xbfa0a2c01f0605 0x7c16941bf803e)) (q (w 0x79600f82d48393 0xc12112c01f05a1 0x7c13d423f803e 0x9e600f827e84c7) (w 0xee213dc01f0989 0x7c215427f803e 0xb0600f840a857b 0x11ca164c01f078d)))) (q (q (q (w 0x7c2a742cf803e 0xb4e00f84be85a3 0x74a16ac01f08e9 0x7c21841d3803e) (w 0x97e00f825e85df 0x11c211ec01f0479 0x7c16342f1803e 0xbde00f8404858f)) (q (w 0xf0217fc01f0839 0x7c1bd4301803e 0xc1600f83648607 0xcaa18fc01f0711) (w 0x7c2464329803e 0xd2600f84b28657 0x1c21aec01f08a1 0x7c2a64071803e))) (q (q (w 0xd9621381c8803f 0x16e02d81a90915 0x113a0d4c02f01ad 0x26c06a436f8622) (w 0x30c11b809686f7 0x3641ed82d2846f 0xe2627682d086ff 0x3721cac1370231)) (q (w 0x78c1b740dd81e2 0x46409f810286df 0xf8c11f4119826a 0x6360c685708773) (w 0x8a21e0c2a103c9 0xa041684229862e 0x36413b81e48503 0x14ec16a4277847e))))) (q (q (q (q (w 0xf1e0f981de878b 0x4bc0f8816106a5 0xd4e21b855083e3 0x44c0a843e386ee) (w 0xf1612383c48227 0x86c1b2c36505a5 0xbc61d282f087d3 0x7ae0f581ed079d)) (q (w 0xe4a0f6c42705a5 0x5cc0e943ed874a 0x79415b82a687e3 0x7f424941c98392) (w 0x101612a847e83fb 0x1221fdc3fb0259 0x86c1e0404981f2 0x94e12983708783))) (q (q (w 0xdc606581fd06fd 0x1da1bfc0570939 0x3c401e81350496 0x13dc249819704da) (w 0x1de1bf84930a7a 0x1094104801b09c9 0x128c2498077007a 0xe6203bc0710932)) (q (w 0x1dc065819780e2 0xa24132828680ef 0x7660ec83248413 0x38c15784970679) (w 0x92e02b837a81c7 0x1da132c3df00ed 0x15c00f428786aa 0xdc0568118803f)))) (q (q (q (w 0xabe2b1839c8233 0xb0216fc1e705bd 0x124c24281b700b2 0x1f603e80b486ab) (w 0x44a05ac3550931 0x90414a41338266 0x12ac19383c48483 0xc8a14ac4a70946)) (q (w 0x89c131432380e2 0x3a40d4847a86f7 0x1f603e80c481d3 0x159207dc21b01f5) (w 0xe2422741a984b6 0xe66173835c8713 0x77a131c24704c5 0x14a403d43c58026))) (q (q (w 0x102e20d827887bf 0x16720f6c1ed03c9 0x8c410a441d83de 0x9bc06342318586) (w 0x6aa013c0270292 0x61c08c41498076 0xaba08cc135015a 0x1bc06e41ab8b0a)) (q (w 0x884104821480df 0x56206ec55d0556 0x3bc0534209826a 0x15c0bd849c8443) (w 0x6fc025814482f7 0x111c01684290256 0x14ac14382650276 0xc9c23d82470572))))))) (q (q (q (q (q (q (w 0x11340bd80570956 0x3cc11382f901de 0xdfc136807704ea 0xdfa016c19700e2) (w 0xdaa095c071045a 0x106422182630822 0x4ac13a80f3044e 0x65c03b8377048e)) (q (w 0x4ae038837f04da 0xf2402e800700fd 0xf0c02580b903d6 0x10b42348183037e) (w 0xb40af812b07c2 0xddc23d84890932 0x5ec03b84ab048e 0x3bc22680f301ca))) (q (q (w 0x65c038837f04da 0x147c24c400785f2 0xdfc1368007005b 0x9b2003c19700e2) (w 0x65c038837f0a3a 0xac2374007800e 0x17602b80d701a6 0xe1c090835f066d)) (q (w 0xa8c032827680ff 0x2e600e828880cb 0x722069c49101c1 0xdbc0ef40e1883e) (w 0xda41218127061a 0xb1a095c3770a8e 0xe941f1415f83d2 0xde4094836882f7)))) (q (q (q (w 0x8b60f482f683d7 0xb1c19582fd0501 0xa3a131c3a502e6 0x8ec0054265805e) (w 0x19211dc0ff0616 0xc6c18440658146 0x5e425640a384ae 0x9de1cd84ac82f3)) (q (w 0x12b2143c39d0959 0xe341d5428f8676 0xae61c68340855f 0x5fa161c3970959) (w 0xe34159417f871a 0xaae15584ac8567 0x602156c2ad0959 0x14a42564181871a))) (q (q (w 0xbde1c6833e858f 0x115a17ec5550959 0x12bc2564309871a 0xac61c682b0866f) (w 0x159a0b7c16f0959 0xe340c5433b871a 0x7761c681dc8317 0x12b219fc35b0959)) (q (w 0xa6c2564341877a 0xd6e1cf84ac8537 0x12b20dcc38d0371 0x1ec256430f861e) (w 0x8a611484ac80f7 0x15c20c6c38d0319 0x38c256436f871a 0xdde1ef84ac81c7))))) (q (q (q (q (w 0x12b20d4c1a90959 0x8c42564379883a 0x6ae0d584ac8463 0x129a06ec0dd0959) (w 0xc140e84007800e 0x74604f831703d2 0x5620f4c0370b2d 0x6840cf810506b6)) (q (w 0x127a182c0af080e 0x36211ec4a1047a 0x8641a243178062 0x4640cb42198456) (w 0x8ae0038294832f 0xc2c061820f0015 0x3c0988103009e 0xa061508280852b))) (q (q (w 0xa0e01a82930505 0xd162a480a50771 0xd6e008801b0185 0xd1625383450939) (w 0x30a1bfc07100f1 0xb742c940c381ea 0x11aa1c6c25706fe 0xd4144801d02ca)) (q (w 0xb7418485010a22 0xc261c6837f05b2 0x8e421982c303c1 0x15cc14480dd003a) (w 0x4c19040dd8076 0xc2416c814901ba 0x376038837f05ba 0xa742c982430689)))) (q (q (q (w 0x124c1c6805501ba 0xc6206ec37f05ba 0x2e41ad846b009e 0x8e6073803b0b26) (w 0xb7418482ab0526 0x374072807506fe 0x39411c428980e2 0x4400482148473)) (q (w 0x8e401a8283049a 0xb7418482ab0512 0x374072807506fe 0x93418e400980e2) (w 0xaac1c680090b26 0x261bf82dd0612 0x122424e809f047d 0x77c169842f094e))) (q (q (w 0x7406f80ef040a 0x9d403b80390036 0x2412b8243053a 0x1292004c0090a7a) (w 0x2410b82dd03da 0xa7402a827500ee 0x5fc11d81108013 0x3d427a81df03ba)) (q (w 0xd60f980a900ea 0x8f40e681730931 0x78c0b181f9020a 0x138410b80c7052a) (w 0x7409880b9050a 0xa9407a8127001e 0xec01a80750b2a 0x1dc16483dd0442)))))) (q (q (q (q (q (w 0xd6004855d04ea 0x7e4021811d0971 0x138400780f502ca 0xd414d40398262) (w 0x165409c833d0072 0x24038855d0292 0xbcc26840358076 0x28c01a403985b6)) (q (w 0x15742ca801d0962 0x24038803b0072 0x30c0d580c08013 0xeb402880f500e2) (w 0x1c42c2828703ea 0x1d40048078806b 0x1034143400980e2 0x1c403d807d0b0a))) (q (q (w 0x5a41c8807c8073 0x1254022804304d6 0x2a40558013004a 0x9cc0fb8380813f) (w 0xc9c17840a380fa 0xbdc1b980a30622 0x15f205cc13d0646 0x6413782530572)) (q (w 0x40c0878538818f 0x1f405181f503ee 0x9401c80b9018e 0x64055801b0026) (w 0x3d404f813d0152 0x8aa00dc4bb05e6 0xae42be80b9024e 0x99c03d81630322)))) (q (q (q (w 0x1424061826f05ea 0x7d40fb810303e6 0x12ec01280f50182 0xe40b480488073) (w 0x8dc0fa81f70206 0x12ec012801b0182 0xb64042808b0112 0x1d407a80790446)) (q (w 0x7e200dc00900e2 0x652012c11d0246 0xcec19b8181055e 0x441bb820f00e2) (w 0x3040058211046a 0x40c01080f5018a 0x167c0608023001e 0x3d403c8087004a))) (q (q (w 0x6c004807100ea 0x25c28b84e0801f 0x1c403a80f5001e 0x584105400f8036) (w 0x82c1fe80f50023 0x3c027808301ea 0x8f2010c07100ea 0xd041208173042e)) (q (w 0x4e400e833d0702 0xdd41d78352803b 0xb741988241068e 0x12740b980350682) (w 0x68c00e8155002e 0x15424c84a90342 0x41409e81f703c6 0xb3c21c83d7023e))))) (q (q (q (q (w 0x2f40b181f9021e 0x6c040804f00a2 0x1d42cf80790012 0x1c42c2800f017e) (w 0x5e01081f30646 0x5c0b480330085 0x204010859f017a 0x1c403a80f5001e)) (q (w 0x4740918152801f 0x167c05d84e1012e 0x6400980f503ee 0x7140b1820a802f) (w 0x83c03e401d81ea 0x40c185804f0016 0x3d40aa816109c2 0x2a400c8017003a))) (q (q (w 0x6c00780130156 0xaba010c07100ea 0x1ec0c08195058a 0x81c040810300fa) (w 0x3d4023804502ce 0x5c00e800d0026 0x6c00780ab0152 0x1c403c80750012)) (q (w 0x10418581028013 0x8e07a820b092a 0x2401180870439 0x74006801301ea) (w 0x1d400d800f002e 0x1102004c02100e2 0x100c0fc8015080e 0xe8416384a4801b)))) (q (q (q (w 0xc1c1bd80610486 0x128c01480db0342 0x5442778155020a 0xb3c20d83d7001a) (w 0x3c4079848505a6 0x1c424c849d00ae 0x34c15a400d8956 0x127402b82cf07ae)) (q (w 0x2b401b80710932 0xc14253401587e6 0x126408c849d03a2 0x9d403b803d00e2) (w 0xc7c1f2836a802f 0x55c0ac815b024e 0x129403081a1020a 0xf742318143002e))) (q (q (w 0x10dc168842f07ae 0xc9c16982cf0592 0x3bc24480710932 0xf400a80f1090a) (w 0x5e255827500ee 0x52c18f80b1000d 0x12ac154815b0402 0x5c00a80f3044e)) (q (w 0x56c17f40078412 0x1c24e800d00ae 0x54079847b0956 0x1e01b80170946) (w 0x3600380710059 0x5600682030829 0xc7c113828b00bd 0x54105815b02ca))))))))) (q (q (q (q (q (q (q (w 0x1c00681ad0956 0x15c136849c800f 0x1e038800d000e 0xe940ba82330951) (w 0x70413d400d8572 0x5440ac81650052 0x48414c84a8802b 0x9da00bc15b029a)) (q (w 0x5409383690662 0x6840828327001a 0xb4422d83d70286 0x6142428059059e) (w 0x12640fe81c3031e 0x1c425580070926 0x5f419f400d835a 0x49c09783690662))) (q (q (w 0x6e0b0807102a2 0x49c1b483310681 0x90c2c983a0803b 0xd04198834d0a8e) (w 0x154071801d0226 0x6740d084a502d6 0x124c00d8105065e 0xf5c1938161035a)) (q (w 0x40c1688143059e 0x126400381fd001a 0x127200dc4ab00e2 0x8cc0f88105060e) (w 0xae41d281750952 0xb3c22d83d70036 0x1c0fe800d0206 0x46c0d680710932)))) (q (q (q (w 0x9dc2328340801b 0x49c1818331002e 0x5ac0d08105002a 0x121405a81b700b2) (w 0x111c16783d70926 0x1c424c81fd086e 0x56c03f8302802b 0xb7c1f1820b038e)) (q (w 0x9dc1a083a30326 0x10dc23183a9088e 0xb8c1af8398802f 0x19c0cc84a502e2) (w 0xa41b8805500d6 0x6e0a88155069a 0xe1c295829108f5 0xe9c00d815b02ca))) (q (q (w 0x71c09481cb07c6 0xcc419e8369024e 0x50c2238493002e 0x10dc23183a905a2) (w 0x1274193849903fa 0x12ac0038071001a 0x41416b8078802f 0x13c04980550346)) (q (w 0x40c2548357044e 0x58409083870a56 0xf5c0ad816302ca 0x7f421b8447059e) (w 0xcf200dc0710932 0xd0408181270776 0x78c0fa81f7039a 0x6ec244801b0416))))) (q (q (q (q (w 0xb241ee8493002e 0xc9c00a849903fa 0x1c038800d093a 0x14b400740178956) (w 0xa2c113804f0126 0x5940b0852b0206 0x1614105815b02c6 0x5c0b581bb0912)) (q (w 0xc9c249849d002a 0x10dc22382c907ba 0x1c0fe84ab001a 0x1132007c0710932) (w 0xe240aa83110a7e 0x82c0f181d703aa 0x5e41aa8319097a 0x1c424c81fd02d6))) (q (q (w 0xda41988232802b 0x12a41bc81270296 0x58c0b081210206 0x764095401782b6) (w 0xe241a0844d0662 0x82c0f181ef03e6 0xc9c0078015002e 0x50c21b8463088e)) (q (w 0x1c0fe800d05a2 0x3e25580710932 0xcbc03583b306c9 0x6e410b8105094a) (w 0xd5c113834f0466 0x4841c3852b0952 0x82c0ad816302ca 0x3c15c817b03c6)))) (q (q (q (w 0xb3c21b83d7088e 0x7f4255800d064e 0x1c24980710932 0xdea007c117001b) (w 0x56251847b005e 0x3a42518257045d 0x122407a80f7090a 0x26404d84a70052)) (q (w 0xbbc00f827b07b6 0x7f4252806b05a6 0x39424980710932 0x1c006800f093a) (w 0xcc41938366802f 0x1c4163816f0486 0xccc0f5401b8956 0x6cc0d7810b079e))) (q (q (w 0x6c0b9819f0346 0x17401583cd07ea 0x3d407b848508f6 0x26405084a70912) (w 0xbbc00f827b057a 0x127407280710932 0xb3c1eb82d307b6 0x6e25582d10286)) (q (w 0x7624e81730459 0x740b781d1094d 0x92c01482bf067a 0x121407a84890136) (w 0x118c00d805500b2 0x10dc1ed842f07ba 0x1c424c82d30592 0x7f424e84ab01ca)))))) (q (q (q (q (q (w 0x3c24980710932 0x7600b8007001a 0x121407c834b08f5 0xb4c00d83db00b2) (w 0x128c24e80710932 0x7f40078017003a 0x1c24980710932 0x10241534007801a)) (q (w 0xfa40f682b70096 0x9ec17780310436 0x4fc0c38102801b 0x4ca007c137072a) (w 0x8c4236401781fa 0xaac170401b842a 0x9a200dc2310036 0x6e147801b0272))) (q (q (w 0x7602b81970939 0x15140df825f0419 0x8615082eb05d2 0x8e0a881cf0415) (w 0x352015c01d01ad 0x7406c402d803a 0xce00e81a0805f 0x9ea01ac01d0345)) (q (w 0x7413f4037803a 0xf600e82c08073 0xb22020c01d086d 0x741674043803a) (w 0x11e00e82d2808b 0xbba024c01d05a9 0x741c2404b803a 0x17600e828c80af)))) (q (q (q (w 0xd7202fc01d0691 0x740764075803a 0x1e600e825880ef 0x2d203dc01d07d1) (w 0x74131407d803a 0x19600e806480ff 0x7b2040c01d02bd 0x7418b4083803a)) (q (w 0x3600e800c810b 0xa9200ec01d0501 0x1c401d825708ba 0x21e01d8257045e) (w 0x5641a68405000d 0x21c26a85930032 0xec11782570076 0xa3c14d401984ae))) (q (q (w 0x86c20580468077 0x22607280a6810f 0x22e0b281a5000d 0x22424480eb08f6) (w 0x22c0e04089890a 0x4340cf40898112 0x2404940398072 0x39402781c301fe)) (q (w 0x13e04580e70112 0x25e07380e503f5 0x3940498025011d 0x22c00480e6804b) (w 0x240ff80248013 0x960458089012e 0x127425380a50651 0x78c0938493012f))))) (q (q (q (q (w 0x47405b820b02a2 0x394049808f02c6 0x2404580e70112 0x27c0ff80c8813f) (w 0x9404580e701ca 0x24411a82e2804b 0x39418d82f50012 0x9404580e70112)) (q (w 0x2c0e2809e8147 0x940458089041e 0x100c060409f8146 0x9404884bb04e2) (w 0x27c04781ff01ce 0x22404580e50012 0x2404f808f040e 0x15d2012c08901ca))) (q (q (w 0xedc194408f84a2 0x127425380a5093a 0x78c05d808f0926 0x48c05b811d0416) (w 0xb8c11a82150016 0x394004809500a2 0x22c0738089004a 0x40c0fb80108017)) (q (w 0x22c073804f01ca 0xf6423183d48023 0xc04020805f06ea 0x17e08784a90322) (w 0x1d404b81b107d5 0x17c25a815d08f2 0x1c1b181f9021e 0x1264249847b093a)))) (q (q (q (w 0x45400582e700e2 0x394105805303c6 0x440b184bd004a 0x2e04580e70112) (w 0x4c410f80270429 0x81c17183b50806 0x24028807101ca 0x714081808d03fe)) (q (w 0x39c04480250016 0x138a004c08b009e 0x2403780e50026 0xaec17240098112) (w 0xf441fd400b85c6 0x420982488023 0x9e0188590804b 0x862027c1730069))) (q (q (w 0x14612283d307fe 0x5e0388161002d 0x14e08583d107ed 0x12dc253405f800a) (w 0xd40da805280df 0x10c2008173033e 0x13e035804e80a7 0x154035801b0949)) (q (w 0xee156803a8037 0x12a015c0670055 0xf4a013c037004e 0x9e013806700c6) (w 0x9f413c825d0049 0xf040348020804b 0xf6c02b821b00ca 0x11c21784270836))))))) (q (q (q (q (q (q (w 0x1ec175829e8043 0x8fc04380d10062 0x15aa02bc009094a 0xbec07d808305d6) (w 0x19418a831300ae 0x11c21783db084e 0x19600484a50436 0x60c123825f00ad)) (q (w 0x15e00484a50436 0xbc14f80050a05 0xbe16682eb0596 0x344034805104f9) (w 0x10bc20d805700f6 0xa8c0228439008e 0xdf40178009094a 0x1042238009094a))) (q (q (w 0x11421c835907b6 0x11c217814500ee 0x1341e980e0805f 0x109c1ed808503ca) (w 0x105c21181c8809b 0x2842c88025083e 0x129410d80cd019e 0xc401540258012)) (q (w 0xc60a0830c8057 0x7e24e801f094d 0x126400f801b000d 0x14029401b80e2) (w 0xdc02580350142 0x160b9804507ae 0x4ec0968363000d 0x19c00083f90656)))) (q (q (q (w 0x129c05283f100c6 0x127400d8343000a 0x1603884988003 0x93c003401b8002) (w 0xb8429a831b0976 0x6ec14e8489003f 0x1ac25281730892 0x14a028c49d00aa)) (q (w 0xac028804b0142 0x1f41ed845507ba 0x5cc02380450086 0xd0c0658071093a) (w 0xa7400f40518036 0x126c0b981770892 0x10c1ee804508aa 0x1ac02c84a50902))) (q (q (w 0x14400d80cb00aa 0x2840da805e803f 0xdc025803d006a 0x5cc02283d7003e) (w 0x7e1a180510936 0x6c003828f00e5 0x640388499003e 0xfb2000c0050002)) (q (w 0x8c0b182330662 0xf740d6804f020a 0x10c01e83d708aa 0x1ac0728173008a) (w 0x2425280710932 0x492000c001093a 0x60008007051e 0xd40d681050045))))) (q (q (q (q (w 0xf7402283d7007a 0x6b4222401b8086 0xfc4292804e803f 0xdc4014804507ae) (w 0x4254402380d6 0x6b40838306806b 0x79c105846f079e 0x59407b802b03c6)) (q (w 0x54251816d039a 0x9841218255024e 0x26c24480990062 0xbdc038849902e6) (w 0x11c20d83db002e 0x10c1ee804507ae 0xa41f784a2802f 0x1294035832d001a))) (q (q (w 0x11c1ed80170352 0x1c424c806f0912 0x26c04c80070002 0x42006c035014a) (w 0xcac1f880630276 0xf6c01684990006 0x1c41b1804b008e 0x157a001c00d000e)) (q (w 0x11ec21a85890672 0x11421c805d004e 0x11c1ed802d0052 0x74a008c0710932) (w 0x85c09385030336 0x44251800b0b2a 0x12a425a806b094a 0x15401680290932)))) (q (q (q (w 0x11402583db0872 0x40388003008e 0xe006800706c6 0x52005c25509a9) (w 0x59415880310486 0x5cc011801b0132 0x129403580e505ee 0x24023841b0932)) (q (w 0x86c084400d80e2 0x4600484a5004a 0xd8c00880190945 0x59400d401185f2) (w 0x86c132804d08f6 0x56023841b00d6 0xa400a800b0945 0x1ac072801106e2))) (q (q (w 0x12a417c8499094a 0x1c400480450872 0xc0008007001a 0xca400f80328017) (w 0x5540ab8127020a 0xe2a006c04507ae 0x59425a847b007e 0x1264072800d02b6)) (q (w 0xa40388041088e 0x4005806f06e2 0x126400484a500d6 0x624e80710006) (w 0x2bc0de40038926 0x3628d81bc8017 0x46001807103d1 0xe941c983310015)))))) (q (q (q (q (q (w 0x12740b9804508aa 0xe2005c0010926 0x129419a843506a2 0x741c981e7053a) (w 0xd0c1d2807f0892 0x1154021840102e6 0xd8c24e84a7008a 0x2e003800b0022)) (q (w 0x2c008828f0019 0x1c424c80070006 0x112414e82ec8017 0x115411680990102) (w 0x12742448173008a 0xe005800301de 0xa5c14e80610449 0xec0b782fd094a))) (q (q (w 0x11c1148427094e 0x12740388011051e 0x3bc24480f1090a 0xc00580010926) (w 0x242524001800e 0x600080048007 0x1600082f7028d 0xc942c3825b061d)) (q (w 0x7c41bc810302c6 0x160028001026e 0x2004c1350001 0x7bc000400b82f2) (w 0x460598000801b 0x200ac0a90001 0x77c000401783b6 0x6e0f080008033)))) (q (q (q (w 0x200ec4f90001 0x1464000401f8316 0x960a780008047 0x2013c36d0001) (w 0x634000402b834e 0xce1b780008063 0x201ac3c70001 0xe54000403780da)) (q (w 0xee0f880008073 0x201ec3c50001 0x524000403f86f2 0x11e08c8000808b) (w 0x1a000c00f0001 0x4e41154005800a 0x274016400f824e 0x1c0008029006a))) (q (q (w 0xba41c783be8003 0x1e403d81b10762 0x4001806b0796 0x6400d81e302d6) (w 0x100422c8463001e 0x128c021804107ce 0x11424c84930952 0x540734001800a)) (q (w 0xa40828538801f 0xf9c207802d068e 0x146c19880430092 0x12d42548099000e) (w 0x194010802e802b 0x11425180150006 0x26424984a9094e 0x11c03880050002))))) (q (q (q (w 0xe004801a8003 0x40a002c0090045 0xc005800506c2 0xe0008009003e) (w 0x4c01c40058022 0xec00681028017 0x46001800b001b 0x154172809300b5)) (q (w 0x59401584930096 0x15041c182130566 0x4040c48539003a 0x5c018803d004a) (w 0x2c00880370066 0x1428d80090132 0x3a002c0070006 0x9c006820b02ca))) (q (w 0x39400083610076 0xe00280090006 0xd8401f803b0205 0x1c400480030002) (w 0x8e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2456489 : (runProg 5 (evenMask 217) (s2456489,get4 s2456489 0) p2456489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h67 h69 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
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
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2456489 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u96 Z1646 96),Z3579,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z593,(R (R Z2005 u111 111) u119 119),Z3928,Z593⟩,⟨(R u82 Z910 82),(R Z2299 u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R (R Z2801 u114 114) u120 120) u126 126),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨(R u69 Z275 69),Z1789,Z3716,(R u69 Z275 69)⟩,⟨Z630,Z2076,Z4060,Z630⟩,⟨(R u82 Z1007 82),(R (R Z2379 u112 112) u126 126),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1366 u59 59),(R (R Z2964 u123 123) u125 125),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z398,Z1850,Z3803,Z398⟩,⟨Z718,(R u98 Z2154 98),Z718,Z718⟩,⟨(R u82 Z1109 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1426 96),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z522,(R u34 Z1911 34),Z3868,Z522⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2219 u111 111) u123 123),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3436,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z185,(R u128 (R u96 Z1652 96) 128),Z3613,Z185⟩,⟨Z600,(R (R Z2010 u111 111) u119 119),(R (R Z3952 u48 48) u112 112),Z600⟩,⟨Z937,(R Z2324 u111 111),Z937,Z937⟩,⟨(R u82 Z1322 82),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z300,(R u34 Z1810 34),Z3733,Z300⟩,⟨(R u69 Z652 69),Z2091,(R (R Z4135 u48 48) u112 112),(R u69 Z652 69)⟩,⟨Z1032,(R u63 Z2398 63),Z1032,Z1032⟩,⟨(R (R Z1389 u95 95) u123 123),(R u62 (R u60 Z2978 60) 62),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z405,(R (R Z1877 u5 5) u33 33),Z3827,Z405⟩,⟨Z723,Z2170,Z723,Z723⟩,⟨Z1126,(R (R Z2619 u55 55) u59 59),Z1126,Z1126⟩,⟨Z1455,Z3317,Z1455,Z1455⟩⟩,⟨⟨Z530,(R u98 Z1937 98),Z3877,Z530⟩,⟨Z782,(R u60 Z2226 60),Z782,Z782⟩,⟨(R u96 Z1225 96),(R (R Z2722 u55 55) u61 61),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u62 Z1510 62),Z3472,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u98 Z1736 98),Z3658,(R u69 (R u65 Z227 65) 69)⟩,⟨Z613,(R u56 Z2027 56),Z3970,Z613⟩,⟨(R u87 Z961 87),Z2329,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u82 Z1331 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z318,(R u98 Z1827 98),Z3756,Z318⟩,⟨Z660,(R (R Z2114 u73 73) u97 97),Z660,Z660⟩,⟨(R u87 (R u69 Z1052 69) 87),Z2488,(R u87 (R u69 Z1052 69) 87),(R u87 (R u69 Z1052 69) 87)⟩,⟨(R u60 Z1398 60),(R u60 Z3087 60),(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩,⟨⟨Z498,(R u69 Z1887 69),Z3833,Z498⟩,⟨Z729,(R Z2193 u59 59),Z729,Z729⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R Z1471 u61 61),Z3325,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z548,(R u98 Z1949 98),Z3882,Z548⟩,⟨(R u96 Z809 96),(R u60 Z2243 60),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1247,(R (R Z2750 u119 119) u125 125),Z1247,Z1247⟩,⟨(R u96 Z1528 96),Z3495,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1754,Z3684,(R u69 (R u65 Z237 65) 69)⟩,⟨Z618,(R (R Z2062 u112 112) u120 120),(R (R Z4041 u48 48) u112 112),Z618⟩,⟨(R u82 Z997 82),Z2362,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1344,(R (R Z2959 u123 123) u125 125),Z1344,Z1344⟩⟩,⟨⟨(R u69 Z341 69),(R u98 Z1837 98),Z3787,(R u69 Z341 69)⟩,⟨Z677,(R u34 Z2125 34),Z677,Z677⟩,⟨(R u87 (R u69 Z1065 69) 87),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u87 (R u69 Z1065 69) 87),(R u87 (R u69 Z1065 69) 87)⟩,⟨(R u60 Z1410 60),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u60 Z1410 60),(R u60 Z1410 60)⟩⟩,⟨⟨Z518,(R u69 Z1894 69),Z3858,Z518⟩,⟨Z750,Z2200,Z750,Z750⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u60 (R u56 Z2652 56) 60),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1481,Z3335,Z1481,Z1481⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z1979 u55 55),Z3886,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z820 96),Z2276,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1268,(R u56 Z2757 56),Z1268,Z1268⟩,⟨(R u63 Z1566 63),Z3521,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u128 (R u96 Z1647 96) 128),Z3589,(R u1 Z99 1)⟩,⟨Z594,(R Z2006 u111 111),Z3929,Z594⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2300 u61 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1299 18),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1794 u67 67) u97 97),Z3719,(R u69 Z281 69)⟩,⟨Z631,Z2077,(R (R Z4105 u48 48) u112 112),Z631⟩,⟨(R u82 Z1008 82),(R (R Z2381 u112 112) u126 126),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1367 u59 59),Z2965,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z400,Z1852,Z3806,Z400⟩,⟨Z719,(R u98 Z2157 98),Z719,Z719⟩,⟨(R u82 Z1113 82),Z2594,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u96 Z1432 96),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z524,(R u34 Z1916 34),Z3873,Z524⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2221 u111 111) u123 123),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z2700,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z1500,Z3462,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u96 (R Z1653 u95 95) 96),Z3620,(R (R Z190 u66 66) u67 67)⟩,⟨Z601,Z2011,Z3964,Z601⟩,⟨(R (R Z940 u17 17) u23 23),(R (R Z2325 u111 111) u125 125),(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,⟨(R u82 Z1323 82),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z305,(R u34 Z1811 34),Z3735,Z305⟩,⟨(R u69 Z653 69),Z2093,(R (R Z4136 u48 48) u112 112),(R u69 Z653 69)⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R u63 Z2399 63),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z3012 u114 114) u124 124) u126 126),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z424 1),Z1880,Z3828,(R u1 Z424 1)⟩,⟨Z724,Z2172,Z724,Z724⟩,⟨(R u87 Z1156 87),(R (R Z2620 u55 55) u59 59),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1464,Z3318,Z1464,Z1464⟩⟩,⟨⟨Z531,(R u98 Z1942 98),Z3879,Z531⟩,⟨Z788,(R u60 Z2231 60),Z788,Z788⟩,⟨Z1235,(R (R Z2724 u55 55) u61 61),Z1235,Z1235⟩,⟨(R u62 Z1519 62),Z3488,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u98 Z1739 98),Z3665,(R u69 (R u65 Z231 65) 69)⟩,⟨Z614,Z2041,(R (R Z3972 u48 48) u112 112),Z614⟩,⟨(R (R Z967 u67 67) u81 81),(R u62 Z2335 62),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u82 Z1332 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u87 (R u69 Z329 69) 87),(R u98 Z1828 98),Z3763,(R u87 (R u69 Z329 69) 87)⟩,⟨(R u69 Z664 69),(R (R Z2115 u73 73) u97 97),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u87 Z1053 87),Z2499,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1402,(R u60 Z3091 60),Z1402,Z1402⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u69 Z1888 69),Z3835,(R (R Z510 u66 66) u73 73)⟩,⟨Z747,(R Z2195 u59 59),Z747,Z747⟩,⟨(R (R u87 Z1178 87) u119 119),(R (R Z2645 u119 119) u123 123),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R Z1473 u61 61),Z3327,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z557,Z1955,Z3883,Z557⟩,⟨(R u96 Z811 96),Z2253,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1248,(R (R Z2752 u119 119) u125 125),Z1248,Z1248⟩,⟨(R u96 Z1529 96),Z3496,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1763,Z3686,(R u69 (R u65 Z238 65) 69)⟩,⟨Z621,(R (R Z2063 u112 112) u120 120),Z4053,Z621⟩,⟨(R u82 Z998 82),Z2364,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1355,(R (R Z2960 u123 123) u125 125),Z1355,Z1355⟩⟩,⟨⟨(R u87 (R u69 Z342 69) 87),(R u98 Z1838 98),Z3789,(R u87 (R u69 Z342 69) 87)⟩,⟨Z703,(R u98 Z2145 98),Z703,Z703⟩,⟨(R u18 Z1081 18),Z2525,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u60 Z1414 60),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩,⟨⟨Z519,(R u69 Z1898 69),Z3860,Z519⟩,⟨Z752,Z2205,Z752,Z752⟩,⟨Z1182,(R u60 Z2656 60),Z1182,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),Z3337,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z565,(R Z1982 u55 55),(R (R Z3909 u48 48) u112 112),Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2281,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1274,(R u62 Z2762 62),Z1274,Z1274⟩,⟨(R u63 Z1569 63),Z3524,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u128 (R u96 Z1648 96) 128),Z3591,(R u1 Z100 1)⟩,⟨Z595,(R (R Z2008 u111 111) u119 119),(R (R Z3931 u48 48) u112 112),Z595⟩,⟨Z917,(R Z2302 u61 61),Z917,Z917⟩,⟨(R u82 Z1316 82),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1795 u67 67) u97 97),Z3721,(R u69 Z282 69)⟩,⟨Z634,(R Z2086 u33 33),(R (R Z4115 u48 48) u112 112),Z634⟩,⟨(R u82 Z1009 82),(R u63 Z2394 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1369,(R u62 (R u60 Z2966 60) 62),Z1369,Z1369⟩⟩,⟨⟨Z401,Z1854,Z3823,Z401⟩,⟨Z720,(R u98 Z2160 98),Z720,Z720⟩,⟨(R u82 Z1115 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 Z1437 96),(R u63 Z3246 63),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z525,(R u98 Z1932 98),Z3874,Z525⟩,⟨Z777,(R (R Z2222 u111 111) u123 123),Z777,Z777⟩,⟨(R u96 (R u87 Z1216 87) 96),Z2710,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u62 Z1507 62),Z3465,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3632,(R u69 (R u65 Z225 65) 69)⟩,⟨Z607,(R u56 Z2014 56),Z3965,Z607⟩,⟨(R u87 Z948 87),(R (R Z2326 u111 111) u125 125),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u82 Z1325 82),Z2912,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z307,Z1824,Z3738,Z307⟩,⟨(R u69 Z658 69),Z2096,(R (R Z4138 u48 48) u112 112),(R u69 Z658 69)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R u63 Z2401 63),(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨Z1394,(R (R (R Z3017 u114 114) u124 124) u126 126),Z1394,Z1394⟩⟩,⟨⟨(R u1 Z426 1),(R u69 Z1882 69),Z3829,(R u1 Z426 1)⟩,⟨Z725,Z2174,Z725,Z725⟩,⟨(R u87 Z1158 87),Z2636,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z1469 u61 61),Z3319,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z544,(R u98 Z1943 98),Z3880,Z544⟩,⟨(R (R Z803 u32 32) u48 48),(R u60 Z2233 60),(R (R Z803 u32 32) u48 48),(R (R Z803 u32 32) u48 48)⟩,⟨Z1236,(R (R Z2747 u119 119) u125 125),Z1236,Z1236⟩,⟨(R u62 Z1520 62),Z3491,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3680,(R u69 (R u65 Z232 65) 69)⟩,⟨Z616,Z2044,Z4034,Z616⟩,⟨Z970,(R u62 Z2337 62),Z970,Z970⟩,⟨Z1337,(R (R Z2935 u59 59) u61 61),Z1337,Z1337⟩⟩,⟨⟨(R u69 Z330 69),(R u98 Z1829 98),Z3774,(R u69 Z330 69)⟩,⟨(R Z667 u73 73),Z2117,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u87 (R u69 Z1063 69) 87),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u87 (R u69 Z1063 69) 87),(R u87 (R u69 Z1063 69) 87)⟩,⟨(R u60 Z1403 60),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨Z512,Z1892,Z3837,Z512⟩,⟨Z748,(R Z2196 u59 59),Z748,Z748⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1478,Z3328,Z1478,Z1478⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z1958,Z3884,(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z815 96),Z2258,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨Z1262,Z2753,Z1262,Z1262⟩,⟨(R u96 Z1538 96),Z3500,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z1777,Z3697,(R u69 (R u65 Z239 65) 69)⟩,⟨Z622,Z2064,(R (R Z4056 u48 48) u112 112),Z622⟩,⟨(R u82 Z999 82),(R (R Z2376 u112 112) u126 126),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1363 u59 59),(R (R Z2961 u123 123) u125 125),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u87 Z346 87),(R u98 Z1839 98),Z3791,(R u87 Z346 87)⟩,⟨Z714,(R u98 Z2148 98),Z714,Z714⟩,⟨(R u18 Z1087 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u96 Z1421 96),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z520,(R u34 Z1906 34),Z3861,Z520⟩,⟨(R (R Z773 u95 95) u111 111),Z2211,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u56 Z1198 56),(R u60 (R u56 Z2664 56) 60),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3339,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z573,(R Z1983 u55 55),Z3919,Z573⟩,⟨(R u82 Z906 82),Z2283,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u62 (R u56 Z2767 56) 62),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 Z1572 63),Z3574,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩⟩,⟨⟨⟨⟨Z146,(R u128 (R u96 Z1650 96) 128),Z3596,Z146⟩,⟨Z599,(R (R Z2009 u111 111) u119 119),Z3949,Z599⟩,⟨Z926,(R (R Z2323 u111 111) u125 125),Z926,Z926⟩,⟨(R u82 Z1319 82),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z293,(R (R Z1796 u67 67) u97 97),Z3722,Z293⟩,⟨(R u69 Z646 69),(R Z2089 u33 33),(R (R Z4124 u48 48) u112 112),(R u69 Z646 69)⟩,⟨Z1023,(R u63 Z2396 63),Z1023,Z1023⟩,⟨Z1381,(R u62 (R u60 Z2977 60) 62),Z1381,Z1381⟩⟩,⟨⟨Z403,Z1866,Z3826,Z403⟩,⟨Z721,(R u98 Z2161 98),Z721,Z721⟩,⟨(R u82 Z1120 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1452,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1452,Z1452⟩⟩,⟨⟨Z529,(R u98 Z1936 98),Z3875,Z529⟩,⟨Z779,Z2223,Z779,Z779⟩,⟨(R u96 Z1222 96),(R (R Z2721 u55 55) u61 61),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u62 Z1509 62),Z3467,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u98 Z1735 98),Z3639,(R u69 (R u65 Z226 65) 69)⟩,⟨Z612,(R u56 Z2021 56),Z3969,Z612⟩,⟨(R u87 Z950 87),(R (R Z2328 u111 111) u125 125),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u82 Z1329 82),Z2920,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z309,(R u98 Z1826 98),Z3739,Z309⟩,⟨(R u69 Z659 69),Z2102,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u87 Z1051 87),(R u63 Z2402 63),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1397,(R u60 Z3086 60),Z1397,Z1397⟩⟩,⟨⟨Z497,Z1886,Z3830,Z497⟩,⟨Z726,(R Z2191 u59 59),Z726,Z726⟩,⟨(R u87 Z1161 87),(R (R Z2641 u119 119) u123 123),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z1470 u61 61),Z3321,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z545,(R u98 Z1948 98),Z3881,Z545⟩,⟨(R u96 Z806 96),(R u60 Z2239 60),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨Z1242,(R (R Z2748 u119 119) u125 125),Z1242,Z1242⟩,⟨(R u96 Z1527 96),Z3493,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1746,Z3683,(R u69 (R u65 Z233 65) 69)⟩,⟨Z617,(R (R Z2061 u112 112) u120 120),Z4039,Z617⟩,⟨(R u18 Z981 18),(R u62 Z2339 62),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1341,Z2958,Z1341,Z1341⟩⟩,⟨⟨(R u87 (R u69 Z340 69) 87),(R u98 Z1836 98),Z3784,(R u87 (R u69 Z340 69) 87)⟩,⟨Z671,(R u34 Z2119 34),Z671,Z671⟩,⟨(R u87 Z1064 87),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u60 Z1404 60),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z516,(R u69 Z1893 69),Z3854,Z516⟩,⟨Z749,Z2198,Z749,Z749⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2647,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1479,Z3333,Z1479,Z1479⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1971,Z3885,(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z817 96),(R (R Z2275 u112 112) u124 124),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨Z1265,(R u62 (R u56 Z2755 56) 62),Z1265,Z1265⟩,⟨(R u96 Z1540 96),Z3505,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z1780,Z3706,(R u69 Z244 69)⟩,⟨Z628,Z2065,Z4059,Z628⟩,⟨(R u82 Z1000 82),(R (R Z2378 u112 112) u126 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1364 u59 59),(R Z2962 u123 123),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨Z362,(R u98 Z1840 98),Z3801,Z362⟩,⟨Z716,(R u98 Z2151 98),Z716,Z716⟩,⟨(R u82 Z1107 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 Z1425 96),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z521,(R u34 Z1910 34),Z3866,Z521⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u56 Z1201 56),(R u60 (R u56 Z2665 56) 60),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3341,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z586,(R Z1984 u55 55),Z3923,Z586⟩,⟨(R u82 Z907 82),(R Z2297 u61 61),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u62 (R u56 Z2768 56) 62),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3575,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456489 ok2456489)
